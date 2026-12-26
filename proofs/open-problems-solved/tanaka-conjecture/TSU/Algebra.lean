import TSU.Statement

/-!
# Layer (a): the matrix programme

`rate A B P = tr A + (1/2) tr (Bᵀ P⁻¹ B)` is the objective of the programme and
`drift A B P = A P + P Aᵀ + B Bᵀ`. `ell A B P S` is an affine function of `S`; for every test
matrix `P ≻ 0` it bounds the information rate from below.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace TSU

variable {n : ℕ}

def drift (A B P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * P + P * Aᵀ + B * Bᵀ

noncomputable def rate (A B P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  A.trace + (1 / 2) * (Bᵀ * P⁻¹ * B).trace

noncomputable def ell (A B P S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  A.trace + (P⁻¹ * (B * Bᵀ)).trace - (1 / 2) * (P⁻¹ * (B * Bᵀ) * P⁻¹ * S).trace

variable {A B : Matrix (Fin n) (Fin n) ℝ}

theorem Controllable.eq_zero (h : Controllable A B) {v : Fin n → ℝ}
    (hv : ∀ k : ℕ, Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ v) = 0) : v = 0 := by
  set K := (Matrix.of fun (i : Fin n) (p : Fin n × Fin n) => (A ^ (p.1 : ℕ) * B) i p.2) with hK
  have h1 : Kᵀ.rank = n := by rw [rank_transpose]; exact h
  have h2 : LinearMap.ker Kᵀ.mulVecLin = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker Kᵀ.mulVecLin
    rw [Matrix.rank] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact Submodule.finrank_eq_zero.mp (by omega)
  have h3 : Kᵀ.mulVecLin v = 0 := by
    ext p
    have := congrFun (hv p.1) p.2
    rw [mulVec_mulVec, ← transpose_pow, ← transpose_mul] at this
    simpa [hK, mulVec, dotProduct] using this
  exact (LinearMap.ker_eq_bot'.mp h2) v h3

theorem ell_self {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ell A B P P = rate A B P := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have e : (Bᵀ * P⁻¹ * B).trace = (P⁻¹ * (B * Bᵀ)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, ]
  rw [ell, rate, Matrix.nonsing_inv_mul_cancel_right _ _ hu, e]
  ring

/-- completing the square: `2 t b·v - t² v·Pv ≤ b·P⁻¹b`. -/
theorem square_bound {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (b v : Fin n → ℝ) (t : ℝ) :
    2 * t * (b ⬝ᵥ v) - t ^ 2 * (v ⬝ᵥ P *ᵥ v) ≤ b ⬝ᵥ P⁻¹ *ᵥ b := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have h := hP.posSemidef.dotProduct_mulVec_nonneg (P⁻¹ *ᵥ b - t • v)
  have hs : ∀ x y : Fin n → ℝ, x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
    intro x y
    have hT : Pᵀ = P := hP.isHermitian
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have e1 : P *ᵥ (P⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  simp only [star_trivial, mulVec_sub, mulVec_smul, e1, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  have e2 : (P⁻¹ *ᵥ b) ⬝ᵥ P *ᵥ v = b ⬝ᵥ v := by rw [hs, e1, dotProduct_comm]
  rw [e2, dotProduct_comm (P⁻¹ *ᵥ b) b, dotProduct_comm v b] at h
  nlinarith

theorem trace_col (B M : Matrix (Fin n) (Fin n) ℝ) :
    (Bᵀ * M * B).trace = ∑ k, (B.col k) ⬝ᵥ M *ᵥ (B.col k) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [dotProduct, Matrix.mul_apply, mulVec, Matrix.col]

/-- **Limit points are nonsingular.** If `S ⪰ 0` satisfies the constraint and every affine bound
`ell A B P S` is at most `r`, then `S ≻ 0` and the objective at `S` is at most `r`. -/
theorem posDef_of_ell_le (hc : Controllable A B) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hL : (drift A B S).PosSemidef) {r : ℝ}
    (h : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef → ell A B P S ≤ r) :
    S.PosDef ∧ rate A B S ≤ r := by
  have hST : Sᵀ = S := hS.isHermitian
  -- step 1: `S v = 0` implies `Bᵀ v = 0`
  have key : ∀ v, S *ᵥ v = 0 → Bᵀ *ᵥ v = 0 := by
    intro v hv
    have hb : ∀ ε : ℝ, 0 < ε → ∀ k, ∀ t : ℝ,
        2 * t * (B.col k ⬝ᵥ v) - t ^ 2 * (ε * (v ⬝ᵥ v)) ≤ 2 * (r - A.trace) := by
      intro ε hε k t
      have hP : (S + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
        Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul hε)
      set P := S + ε • (1 : Matrix (Fin n) (Fin n) ℝ) with hPdef
      have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
      have h1 := h P hP
      have hSe : S = P - ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hPdef]; abel
      have h2 : (P⁻¹ * (B * Bᵀ) * P⁻¹ * S).trace
          = (P⁻¹ * (B * Bᵀ)).trace - ε * (P⁻¹ * (B * Bᵀ) * P⁻¹).trace := by
        rw [hSe, Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_right _ _ hu, trace_sub]
        simp
      have h3 : 0 ≤ (P⁻¹ * (B * Bᵀ) * P⁻¹).trace := by
        have := (Matrix.posSemidef_self_mul_conjTranspose B).mul_mul_conjTranspose_same P⁻¹
        rw [hP.inv.isHermitian] at this
        simpa using this.trace_nonneg
      have e : (P⁻¹ * (B * Bᵀ)).trace = (Bᵀ * P⁻¹ * B).trace := by
        rw [Matrix.trace_mul_cycle Bᵀ, Matrix.trace_mul_comm]
      have h4 : (Bᵀ * P⁻¹ * B).trace ≤ 2 * (r - A.trace) := by
        rw [ell, h2, e] at h1
        nlinarith [mul_nonneg hε.le h3]
      rw [trace_col] at h4
      have h5 : B.col k ⬝ᵥ P⁻¹ *ᵥ B.col k ≤ ∑ k, (B.col k) ⬝ᵥ P⁻¹ *ᵥ (B.col k) :=
        Finset.single_le_sum (f := fun k => (B.col k) ⬝ᵥ P⁻¹ *ᵥ (B.col k))
          (fun i _ => by simpa using hP.inv.posSemidef.dotProduct_mulVec_nonneg (B.col i))
          (Finset.mem_univ k)
      have h6 := square_bound hP (B.col k) v t
      have h7 : v ⬝ᵥ P *ᵥ v = ε * (v ⬝ᵥ v) := by
        rw [hPdef, add_mulVec, hv, smul_mulVec, one_mulVec]; simp
      rw [h7] at h6
      linarith
    have hb2 : ∀ k, ∀ t : ℝ, 2 * t * (B.col k ⬝ᵥ v) ≤ 2 * (r - A.trace) := by
      intro k t
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hd : 0 < t ^ 2 * (v ⬝ᵥ v) + 1 := by
        have : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
        positivity
      have := hb (η / (t ^ 2 * (v ⬝ᵥ v) + 1)) (by positivity) k t
      have h8 : t ^ 2 * (η / (t ^ 2 * (v ⬝ᵥ v) + 1) * (v ⬝ᵥ v)) ≤ η := by
        rw [show t ^ 2 * (η / (t ^ 2 * (v ⬝ᵥ v) + 1) * (v ⬝ᵥ v))
          = η * (t ^ 2 * (v ⬝ᵥ v)) / (t ^ 2 * (v ⬝ᵥ v) + 1) by ring, div_le_iff₀ hd]
        nlinarith
      linarith
    ext k
    have e : (Bᵀ *ᵥ v) k = B.col k ⬝ᵥ v := by simp [mulVec, dotProduct, Matrix.col]
    rw [e, Pi.zero_apply]
    by_contra hne
    have := hb2 k ((|r - A.trace| + 1) / (B.col k ⬝ᵥ v))
    rw [mul_assoc, div_mul_cancel₀ _ hne] at this
    linarith [le_abs_self (r - A.trace)]
  -- step 2: the kernel is invariant under `Aᵀ`
  have inv : ∀ v, S *ᵥ v = 0 → S *ᵥ (Aᵀ *ᵥ v) = 0 := by
    intro v hv
    have hBv := key v hv
    have e : (drift A B S) *ᵥ v = S *ᵥ (Aᵀ *ᵥ v) := by
      rw [drift, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv,
        hBv]
      simp
    have h0 : star v ⬝ᵥ (drift A B S) *ᵥ v = 0 := by
      rw [e, star_trivial, dotProduct_mulVec, ← mulVec_transpose, hST, hv, zero_dotProduct]
    rw [← e]
    exact (hL.dotProduct_mulVec_zero_iff).1 h0
  have hker : ∀ v, S *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hk : ∀ k : ℕ, S *ᵥ ((Aᵀ ^ k) *ᵥ v) = 0 := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact inv _ ih
    exact hc.eq_zero fun k => key _ (hk k)
  have hSd : S.PosDef := by
    refine hS.posDef_iff_mulVec_injective.2 fun x y hxy => ?_
    have : S *ᵥ (x - y) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (hker _ this)
  exact ⟨hSd, ell_self (A := A) (B := B) hSd ▸ h S hSd⟩

/-- For every solution `C` of the Riccati equation the rate of the linear sensor is the objective. -/
theorem half_trace_sensor {P C : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hC : P * Cᵀ * C * P = drift A B P) : (1 / 2) * (C * P * Cᵀ).trace = rate A B P := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have e1 : (C * P * Cᵀ).trace = (P⁻¹ * (P * Cᵀ * C * P)).trace := by
    rw [show P * Cᵀ * C * P = P * (Cᵀ * C * P) by simp only [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.trace_mul_cycle]
  have e2 : (P⁻¹ * (A * P)).trace = A.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  have e3 : (P⁻¹ * (P * Aᵀ)).trace = A.trace := by
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu, trace_transpose]
  have e : (P⁻¹ * (B * Bᵀ)).trace = (Bᵀ * P⁻¹ * B).trace := by
    rw [Matrix.trace_mul_cycle Bᵀ, Matrix.trace_mul_comm]
  rw [e1, hC, drift, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, e2, e3, e, rate]
  ring

theorem exists_sensor {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hL : (drift A B P).PosSemidef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, P * Cᵀ * C * P = drift A B P := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
  have hPT : Pᵀ = P := hP.isHermitian
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin n) (Fin n) ℝ, drift A B P = Rᴴ * R := by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hL)
    exact ⟨R, hR⟩
  refine ⟨R * P⁻¹, ?_⟩
  rw [hR, transpose_mul, transpose_nonsing_inv, hPT, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mul_assoc P, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_right _ _ hu]

/-- Lemma 1 of the paper: such a `C` makes `(A, C)` detectable. -/
theorem detectable_of_riccati (hc : Controllable A B) {P C : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hC : P * Cᵀ * C * P = drift A B P) : Detectable A C := by
  have hPT : Pᵀ = P := hP.isHermitian
  refine ⟨-(P * Cᵀ), fun z hz => ?_⟩
  set F := A + -(P * Cᵀ) * C with hF
  have hFT : Fᵀ = Aᵀ - Cᵀ * (C * P) := by
    rw [hF, transpose_add, transpose_mul, transpose_neg, transpose_mul, transpose_transpose, hPT]
    simp [sub_eq_add_neg]
  -- a left eigenvector
  have hdet : (Matrix.scalar (Fin n) z - F.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hz
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  set u : Fin n → ℝ := fun i => (x i).re with hu
  set w : Fin n → ℝ := fun i => (x i).im with hw
  have hxe : ∀ j, ∑ i, x i * ((F i j : ℝ) : ℂ) = z * x j := by
    intro j
    have := congrFun hx j
    rw [Matrix.vecMul_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    simp only [Matrix.scalar_apply, Matrix.vecMul_diagonal] at this
    rw [mul_comm z, this]
    simp [vecMul, dotProduct]
  have hFu : Fᵀ *ᵥ u = z.re • u - z.im • w := by
    ext j
    have := congrArg Complex.re (hxe j)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at this
    simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hFw : Fᵀ *ᵥ w = z.im • u + z.re • w := by
    ext j
    have := congrArg Complex.im (hxe j)
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add] at this
    simp only [mulVec, dotProduct, transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm, ← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hs : ∀ x y : Fin n → ℝ, x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hPT, dotProduct_comm]
  -- the Lyapunov identity
  have lyap : ∀ y : Fin n → ℝ, 2 * (y ⬝ᵥ P *ᵥ (Fᵀ *ᵥ y))
      = -((C *ᵥ (P *ᵥ y)) ⬝ᵥ (C *ᵥ (P *ᵥ y))) - (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
    intro y
    have a1 : y ⬝ᵥ (P * Cᵀ * C * P) *ᵥ y = (C *ᵥ (P *ᵥ y)) ⬝ᵥ (C *ᵥ (P *ᵥ y)) := by
      rw [show P * Cᵀ * C * P = (C * P)ᵀ * (C * P) by
        rw [transpose_mul, hPT]; simp only [Matrix.mul_assoc]]
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        ← mulVec_mulVec]
    have a2 : y ⬝ᵥ (B * Bᵀ) *ᵥ y = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have a3 : y ⬝ᵥ (P * Aᵀ) *ᵥ y = y ⬝ᵥ P *ᵥ (Aᵀ *ᵥ y) := by rw [← mulVec_mulVec]
    have a4 : y ⬝ᵥ (A * P) *ᵥ y = y ⬝ᵥ P *ᵥ (Aᵀ *ᵥ y) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm,
        dotProduct_comm]
    have a5 := congrArg (fun M => y ⬝ᵥ M *ᵥ y) hC
    simp only [drift, add_mulVec, dotProduct_add] at a5
    rw [a1, a2, a3, a4] at a5
    have a6 : y ⬝ᵥ P *ᵥ (Fᵀ *ᵥ y)
        = y ⬝ᵥ P *ᵥ (Aᵀ *ᵥ y) - (C *ᵥ (P *ᵥ y)) ⬝ᵥ (C *ᵥ (P *ᵥ y)) := by
      rw [hFT, sub_mulVec, mulVec_sub, dotProduct_sub, ← a1]
      congr 2
      rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
    rw [a6]; linarith
  have hsum : 2 * z.re * (u ⬝ᵥ P *ᵥ u + w ⬝ᵥ P *ᵥ w)
      = -((C *ᵥ (P *ᵥ u)) ⬝ᵥ (C *ᵥ (P *ᵥ u))) - (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u)
        - ((C *ᵥ (P *ᵥ w)) ⬝ᵥ (C *ᵥ (P *ᵥ w))) - (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
    have l1 := lyap u
    have l2 := lyap w
    rw [hFu] at l1
    rw [hFw] at l2
    simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at l1 l2
    rw [hs w u] at l2
    linarith
  have nn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ y := fun y => by simpa using dotProduct_star_self_nonneg y
  by_contra hre
  push Not at hre
  have pu : 0 ≤ u ⬝ᵥ P *ᵥ u := by simpa using hP.posSemidef.dotProduct_mulVec_nonneg u
  have pw : 0 ≤ w ⬝ᵥ P *ᵥ w := by simpa using hP.posSemidef.dotProduct_mulVec_nonneg w
  have hge : 0 ≤ 2 * z.re * (u ⬝ᵥ P *ᵥ u + w ⬝ᵥ P *ᵥ w) := by positivity
  have z1 : C *ᵥ (P *ᵥ u) = 0 := dotProduct_self_eq_zero.1 (by
    linarith [nn (C *ᵥ (P *ᵥ u)), nn (Bᵀ *ᵥ u), nn (C *ᵥ (P *ᵥ w)), nn (Bᵀ *ᵥ w)])
  have z2 : Bᵀ *ᵥ u = 0 := dotProduct_self_eq_zero.1 (by
    linarith [nn (C *ᵥ (P *ᵥ u)), nn (Bᵀ *ᵥ u), nn (C *ᵥ (P *ᵥ w)), nn (Bᵀ *ᵥ w)])
  have z3 : C *ᵥ (P *ᵥ w) = 0 := dotProduct_self_eq_zero.1 (by
    linarith [nn (C *ᵥ (P *ᵥ u)), nn (Bᵀ *ᵥ u), nn (C *ᵥ (P *ᵥ w)), nn (Bᵀ *ᵥ w)])
  have z4 : Bᵀ *ᵥ w = 0 := dotProduct_self_eq_zero.1 (by
    linarith [nn (C *ᵥ (P *ᵥ u)), nn (Bᵀ *ᵥ u), nn (C *ᵥ (P *ᵥ w)), nn (Bᵀ *ᵥ w)])
  have hAu : Aᵀ *ᵥ u = z.re • u - z.im • w := by
    rw [← hFu, hFT, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z1]; simp
  have hAw : Aᵀ *ᵥ w = z.im • u + z.re • w := by
    rw [← hFw, hFT, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z3]; simp
  have hk : ∀ k : ℕ, ∃ a b : ℝ, ∃ c d : ℝ, (Aᵀ ^ k) *ᵥ u = a • u + b • w ∧
      (Aᵀ ^ k) *ᵥ w = c • u + d • w := by
    intro k
    induction k with
    | zero => exact ⟨1, 0, 0, 1, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, c, d, h1, h2⟩ := ih
      refine ⟨a * z.re + b * z.im, b * z.re - a * z.im, c * z.re + d * z.im,
        d * z.re - c * z.im, ?_, ?_⟩
      · rw [pow_succ', ← mulVec_mulVec, h1, mulVec_add, mulVec_smul, mulVec_smul, hAu, hAw]
        module
      · rw [pow_succ', ← mulVec_mulVec, h2, mulVec_add, mulVec_smul, mulVec_smul, hAu, hAw]
        module
  have hu0 : u = 0 := hc.eq_zero fun k => by
    obtain ⟨a, b, c, d, h1, -⟩ := hk k
    rw [h1, mulVec_add, mulVec_smul, mulVec_smul, z2, z4]; simp
  have hw0 : w = 0 := hc.eq_zero fun k => by
    obtain ⟨a, b, c, d, -, h2⟩ := hk k
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, z2, z4]; simp
  apply hx0
  ext i
  exact Complex.ext (congrFun hu0 i) (congrFun hw0 i)

end TSU
