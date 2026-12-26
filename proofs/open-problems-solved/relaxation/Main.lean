import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
The semidefinite relaxation of Theorem 5 of Tanaka, Zinage, Ugrinovskii and Skoglund
(arXiv 2202.02880v1) is not always exact.
-/

open Matrix

namespace SdpExactness

variable {n : ℕ}

/-- A square matrix is nonnegative definite: symmetric with nonnegative quadratic form. -/
abbrev PSD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop := M.PosSemidef

/-- `A` is Hurwitz: every complex root of its characteristic polynomial has negative real part. -/
def Hurwitz (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → z.re < 0

/-- The block matrix `[[X, I], [I, Y]]`. -/
def coupling (X Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks X 1 1 Y

/-- The constraints of the semidefinite program with the rank constraint left out:
`X, Y ⪰ 0`, `A X + X Aᵀ + B Bᵀ ⪰ 0`, `[[Y A + Aᵀ Y - γ I, Y B], [Bᵀ Y, -I]] ⪯ 0`,
`[[X, I], [I, Y]] ⪰ 0`. -/
structure Feasible (A B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : Prop where
  hX : PSD X
  hY : PSD Y
  lower : PSD (A * X + X * Aᵀ + B * Bᵀ)
  upper : PSD (-(fromBlocks (Y * A + Aᵀ * Y - γ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Y * B) (Bᵀ * Y) (-1)))
  couple : PSD (coupling X Y)

/-- The objective `Tr X + α Tr (Bᵀ Y B) + 2 α Tr A`. -/
def obj (A B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  X.trace + α * (Bᵀ * Y * B).trace + 2 * α * A.trace

/-- `(X, Y)` is an optimal solution of the relaxed program. -/
def RelaxedOptimal (A B : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Feasible A B γ X Y ∧ ∀ X' Y', Feasible A B γ X' Y' → obj A B α X Y ≤ obj A B α X' Y'

/-- The relaxation is exact for the data: it admits an optimal solution that satisfies the
rank constraint. -/
def Exact (A B : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ) : Prop :=
  ∃ X Y, RelaxedOptimal A B α γ X Y ∧ (coupling X Y).rank = n

/-! ### The instance -/

noncomputable def A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-45, 60; 800/3, -450]
noncomputable def B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![30, 0; -2455/9, 5 * √263 / 9]
noncomputable def α₀ : ℝ := 450/4129
def γ₀ : ℝ := 2
noncomputable def X₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, -6; -6, 78]
noncomputable def Y₀ : Matrix (Fin 2) (Fin 2) ℝ := !![287/400, 23/400; 23/400, 7/400]

lemma sq263 : √263 * √263 = (263 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma A₀T : A₀ᵀ = !![-45, 800/3; 60, -450] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]

lemma B₀T : B₀ᵀ = !![30, -2455/9; 0, 5 * √263 / 9] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B₀]

lemma hurwitz_A₀ : Hurwitz A₀ := by
  intro z hz
  rw [Matrix.charpoly_fin_two] at hz
  simp [A₀, Matrix.trace_fin_two, Matrix.det_fin_two, Polynomial.IsRoot] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  norm_num at hre him
  by_contra h
  push Not at h
  have h2 : z.im * (2 * z.re + 495) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [h3] at hre; nlinarith
  · linarith

lemma det_B₀ : B₀.det ≠ 0 := by
  have : √263 ≠ (0 : ℝ) := by positivity
  simp [B₀, Matrix.det_fin_two, this]

/-- The quadratic form of a nonnegative definite block matrix, written out. -/
lemma quad4 {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (h : PSD M) (a b c d : ℝ) :
    0 ≤ star (Sum.elim ![a, b] ![c, d]) ⬝ᵥ (M *ᵥ Sum.elim ![a, b] ![c, d]) :=
  h.dotProduct_mulVec_nonneg _

lemma lower_quad {X Y} (h : Feasible A₀ B₀ γ₀ X Y) :
    0 ≤ -90 * X 0 0 + 60 * X 0 1 + 60 * X 1 0 + 900 := by
  have := h.lower.dotProduct_mulVec_nonneg ![1, 0]
  rw [A₀T, B₀T] at this
  simp [A₀, B₀, dotProduct, mulVec, vecMul, Fin.sum_univ_two, Matrix.mul_apply] at this
  linarith

lemma couple_quad {X Y} (h : Feasible A₀ B₀ γ₀ X Y) (a b c d : ℝ) :
    0 ≤ a * a * X 0 0 + a * b * (X 0 1 + X 1 0) + b * b * X 1 1 + 2 * (a * c + b * d)
      + c * c * Y 0 0 + c * d * (Y 0 1 + Y 1 0) + d * d * Y 1 1 := by
  have := quad4 h.couple a b c d
  simp [coupling, dotProduct, mulVec, Fin.sum_univ_two] at this
  linarith

lemma upper_quad {X Y} (h : Feasible A₀ B₀ γ₀ X Y) (c d : ℝ) :
    0 ≤ 4 - 2 * ((Y 0 0 + Y 1 0) * (15) + (Y 0 1 + Y 1 1) * (-550/3))
      - 2 * ((Y 0 0 + Y 1 0) * 30 * c
        + (Y 0 1 + Y 1 1) * (-2455/9 * c + 5 * √263 / 9 * d)) + c * c + d * d := by
  have hs : Y 0 1 = Y 1 0 := by simpa using (h.hY.isHermitian.apply 1 0)
  have := quad4 h.upper 1 1 c d
  simp [A₀, B₀, γ₀, dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply] at this
  rw [hs] at this ⊢
  linarith

lemma obj_eq (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    obj A₀ B₀ α₀ X Y = X 0 0 + X 1 1 + 450/4129 * (900 * Y 0 0 - 24550/3 * (Y 0 1 + Y 1 0)
      + 670400/9 * Y 1 1) - 445500/4129 := by
  have h := sq263
  simp [obj, A₀, B₀, α₀, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (450/4129 * 25/81 * Y 1 1) * h

/-- The identity behind the lower bound: the objective minus the value at `(X₀, Y₀)` is a
nonnegative combination of three constraints. -/
lemma gap_identity {X Y} (h : Feasible A₀ B₀ γ₀ X Y) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      p = -90 * X 0 0 + 120 * X 1 0 + 900 ∧
      r = 4 * X 0 0 - 4 * X 1 0 + X 1 1 - 220 + 100 * Y 0 0 - 1800 * Y 1 0 + 8100 * Y 1 1 ∧
      obj A₀ B₀ α₀ X Y = 338520/4129 + p / 30 + 40/4129 * q + r := by
  have hXs : X 0 1 = X 1 0 := by simpa using (h.hX.isHermitian.apply 1 0)
  have hYs : Y 0 1 = Y 1 0 := by simpa using (h.hY.isHermitian.apply 1 0)
  have h1 := lower_quad h
  have h2 := upper_quad h (67/24) (√263/24)
  have h3 := couple_quad h (-2) 1 10 (-90)
  have hs := sq263
  rw [obj_eq]
  rw [hXs] at *
  rw [hYs] at *
  refine ⟨_, _, _, h1, h2, h3, by ring, by ring, ?_⟩
  linear_combination (40/4129 * (2 * (Y 1 0 + Y 1 1) * 5 / 216 - 1/576)) * hs

lemma feasible₀ : Feasible A₀ B₀ γ₀ X₀ Y₀ := by
  have hs := sq263
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine .of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp [X₀]) ?_
    intro x
    simp [X₀, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - 3 * x 1), sq_nonneg (x 1)]
  · refine .of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀]) ?_
    intro x
    simp [Y₀, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + 23/287 * x 1), sq_nonneg (x 1)]
  · have e : A₀ * X₀ + X₀ * A₀ᵀ + B₀ * B₀ᵀ = !![0, 0; 0, 9800/9] := by
      rw [A₀T, B₀T]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A₀, B₀, X₀, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    show PosSemidef _
    rw [e]
    refine .of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp) ?_
    intro x
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 1)]
  · refine .of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [A₀, B₀, Y₀, γ₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · intro x
      have key : star x ⬝ᵥ ((-(fromBlocks (Y₀ * A₀ + A₀ᵀ * Y₀ - γ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (Y₀ * B₀) (B₀ᵀ * Y₀) (-1))) *ᵥ x)
          = 689/450 * (x (.inl 0) - x (.inl 1))^2
          + (x (.inr 0) - (30 * (287/400 * x (.inl 0) + 23/400 * x (.inl 1))
              - 2455/9 * (23/400 * x (.inl 0) + 7/400 * x (.inl 1))))^2
          + (x (.inr 1) - 5 * √263 / 9 * (23/400 * x (.inl 0) + 7/400 * x (.inl 1)))^2 := by
        simp [A₀, B₀, Y₀, γ₀, dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply]
        linear_combination (-(25/81) * (23/400 * x (.inl 0) + 7/400 * x (.inl 1))^2) * hs
      rw [key]; positivity
  · refine .of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [coupling, X₀, Y₀]
    · intro x
      have key : star x ⬝ᵥ (coupling X₀ Y₀ *ᵥ x)
          = 2 * ((x (.inl 0) + 13/20 * x (.inr 0) + 1/20 * x (.inr 1))
              - 3 * (x (.inl 1) + 1/20 * x (.inr 0) + 1/60 * x (.inr 1)))^2
          + 60 * (x (.inl 1) + 1/20 * x (.inr 0) + 1/60 * x (.inr 1))^2
          + 27/400 * (x (.inr 0) + 1/9 * x (.inr 1))^2 := by
        simp [coupling, X₀, Y₀, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      rw [key]; positivity

lemma obj₀ : obj A₀ B₀ α₀ X₀ Y₀ = 338520/4129 := by
  rw [obj_eq]; simp [X₀, Y₀]; norm_num

/-- `(X₀, Y₀)` is an optimal solution of the relaxed program. -/
theorem optimal₀ : RelaxedOptimal A₀ B₀ α₀ γ₀ X₀ Y₀ := by
  refine ⟨feasible₀, fun X Y h => ?_⟩
  obtain ⟨p, q, r, hp, hq, hr, -, -, e⟩ := gap_identity h
  rw [obj₀, e]; linarith

/-- The rank constraint forces `Y X = I`. -/
lemma mul_eq_one_of_rank {X Y : Matrix (Fin 2) (Fin 2) ℝ} (h : (coupling X Y).rank = 2) :
    Y * X = 1 := by
  have key : ∀ i j : Fin 2,
      ((coupling X Y).submatrix ![.inl 0, .inl 1, .inr i] ![.inr 0, .inr 1, .inl j]).det = 0 := by
    intro i j
    by_contra hd
    have h1 := rank_of_det_ne_zero hd
    have h2 := rank_submatrix_le (coupling X Y) ![.inl 0, .inl 1, .inr i] ![.inr 0, .inr 1, .inl j]
    rw [h1, h] at h2
    simp at h2
  ext i j
  have hk := key i j
  rw [Matrix.det_fin_three] at hk
  fin_cases i <;> fin_cases j <;>
    simp [coupling, Matrix.mul_apply, Fin.sum_univ_two] at hk ⊢ <;> linarith

/-- The arithmetic at the end of `rank_gap`: near `X₀` the upper constraint fails at `Y = X⁻¹`. -/
lemma box_contra {x z y D : ℝ} (x1 : x ≤ 2 + 1/200) (x2 : 2 - 1/200 ≤ x)
    (A1u : -2 * x + z + 10 ≤ 5/1000) (A1l : -5/1000 ≤ -2 * x + z + 10)
    (A2u : -2 * z + y - 90 ≤ 3/100) (A2l : -3/100 ≤ -2 * z + y - 90)
    (hD : D = x * y - z * z)
    (fin : 30 * (y - z) * D - 550/3 * 2 * (x - z) * D
      + (30 * (y - z) - 2455/9 * (x - z))^2 + 6575/81 * (x - z)^2 ≤ 4 * D^2) : False := by
  have P1l : 83.95 ≤ y - z := by linarith
  have P2l : 7.98 ≤ x - z := by linarith
  have P2u : x - z ≤ 8.02 := by linarith
  have zl : -6.02 ≤ z := by linarith
  have zu : z ≤ -5.98 := by linarith
  have yl : 77.92 ≤ y := by linarith
  have yu : y ≤ 78.08 := by linarith
  have Dl : 0 < D := by rw [hD]; nlinarith
  have Du : D ≤ 120.8 := by rw [hD]; nlinarith
  have m1 : 331 ≤ 30 * (y - z) - 2455/9 * (x - z) := by linarith
  have m2 : 331^2 ≤ (30 * (y - z) - 2455/9 * (x - z))^2 := by nlinarith
  have m3 : 7.98^2 ≤ (x - z)^2 := by nlinarith
  have m4 : -423 ≤ 30 * (y - z) - 1100/3 * (x - z) := by linarith
  have m5 : -423 * D ≤ (30 * (y - z) - 1100/3 * (x - z)) * D :=
    mul_le_mul_of_nonneg_right m4 Dl.le
  have m6 : D^2 ≤ 120.8 * D := by nlinarith
  have m7 : 30 * (y - z) * D - 550/3 * 2 * (x - z) * D
      = (30 * (y - z) - 1100/3 * (x - z)) * D := by ring
  rw [m7] at fin
  have m8 : (331:ℝ)^2 + 6575/81 * 7.98^2 ≤ (4 * 120.8 + 423) * D := by linarith
  norm_num at m8
  linarith

/-- Every feasible pair that satisfies the rank constraint has an objective above the relaxed
optimal value by at least `1/100000`. -/
theorem rank_gap {X Y} (h : Feasible A₀ B₀ γ₀ X Y) (hr : (coupling X Y).rank = 2) :
    obj A₀ B₀ α₀ X₀ Y₀ + 1/100000 ≤ obj A₀ B₀ α₀ X Y := by
  by_contra hlt
  push Not at hlt
  have hXs : X 0 1 = X 1 0 := by simpa using (h.hX.isHermitian.apply 1 0)
  have hYs : Y 0 1 = Y 1 0 := by simpa using (h.hY.isHermitian.apply 1 0)
  have hYX := mul_eq_one_of_rank hr
  obtain ⟨p, q, r, hp, hq, hr0, ep, er, e⟩ := gap_identity h
  rw [obj₀, e] at hlt
  have hp' : p < 30/100000 := by linarith
  have hr' : r < 1/100000 := by linarith
  have a1 := couple_quad h (-2 + 1/450) 1 10 (-90)
  have a2 := couple_quad h (-2 - 1/450) 1 10 (-90)
  have a3 := couple_quad h (-2) (1 + 1/2800) 10 (-90)
  have a4 := couple_quad h (-2) (1 - 1/2800) 10 (-90)
  have up := upper_quad h (30 * (Y 0 0 + Y 1 0) - 2455/9 * (Y 1 0 + Y 1 1))
    (5 * √263 / 9 * (Y 1 0 + Y 1 1))
  have i00 := congrFun (congrFun hYX 0) 0
  have i01 := congrFun (congrFun hYX 0) 1
  have i10 := congrFun (congrFun hYX 1) 0
  have i11 := congrFun (congrFun hYX 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at i00 i01 i10 i11
  rw [hXs] at *
  rw [hYs] at *
  generalize X 0 0 = x at *
  generalize X 1 0 = z at *
  generalize X 1 1 = y at *
  generalize Y 0 0 = a at *
  generalize Y 1 0 = b at *
  generalize Y 1 1 = c at *
  -- the entries of `X` are close to those of `X₀`
  have x1 : x ≤ 2 + 1/200 := by linarith
  have x2 : 2 - 1/200 ≤ x := by linarith
  have A1u : -2 * x + z + 10 ≤ 5/1000 := by linarith
  have A1l : -5/1000 ≤ -2 * x + z + 10 := by linarith
  have A2u : -2 * z + y - 90 ≤ 3/100 := by linarith
  have A2l : -3/100 ≤ -2 * z + y - 90 := by linarith
  -- `Y (1,1)ᵀ` through the inverse
  set D := x * y - z * z with hD
  have e1 : (a + b) * D = y - z := by
    rw [hD]; linear_combination y * i00 - z * i01 + y * i10 - z * i11
  have e2 : (b + c) * D = x - z := by
    rw [hD]; linear_combination x * i01 - z * i00 + x * i11 - z * i10
  have up2 : 30 * (a + b) - 550/3 * 2 * (b + c)
      + (30 * (a + b) - 2455/9 * (b + c))^2 + 6575/81 * (b + c)^2 ≤ 4 := by
    have hs := sq263
    nlinarith [up, hs, congrArg (fun t => t * (b + c)^2) hs]
  have fin : 30 * (y - z) * D - 550/3 * 2 * (x - z) * D
      + (30 * (y - z) - 2455/9 * (x - z))^2 + 6575/81 * (x - z)^2 ≤ 4 * D^2 := by
    have := mul_le_mul_of_nonneg_right up2 (sq_nonneg D)
    rw [← e1, ← e2]; linarith
  exact box_contra x1 x2 A1u A1l A2u A2l hD fin

/-- The counterexample with its data: `A₀` Hurwitz, `B₀` nonsingular, `α₀, γ₀ > 0`, the relaxed
program attains its optimum at `(X₀, Y₀)`, and every pair that satisfies the rank constraint is
worse by at least `1/100000`. -/
theorem counterexample : Hurwitz A₀ ∧ B₀.det ≠ 0 ∧ 0 < α₀ ∧ 0 < γ₀ ∧
    RelaxedOptimal A₀ B₀ α₀ γ₀ X₀ Y₀ ∧
    ∀ X Y, Feasible A₀ B₀ γ₀ X Y → (coupling X Y).rank = 2 →
      obj A₀ B₀ α₀ X₀ Y₀ + 1/100000 ≤ obj A₀ B₀ α₀ X Y :=
  ⟨hurwitz_A₀, det_B₀, by norm_num [α₀], by norm_num [γ₀], optimal₀, fun _ _ => rank_gap⟩

/-- The relaxation of Theorem 5 is not always exact. -/
theorem relaxation_not_always_exact :
    ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ),
      Hurwitz A → B.det ≠ 0 → 0 < α → 0 < γ → Exact A B α γ := by
  intro H
  obtain ⟨X, Y, ⟨hf, ho⟩, hr⟩ := H 2 A₀ B₀ α₀ γ₀ hurwitz_A₀ det_B₀ (by norm_num [α₀])
    (by norm_num [γ₀])
  have h1 := rank_gap hf hr
  have h2 := ho X₀ Y₀ feasible₀
  linarith

end SdpExactness

#print axioms SdpExactness.counterexample
#print axioms SdpExactness.relaxation_not_always_exact
