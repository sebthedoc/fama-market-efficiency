import Mathlib

/-!
# G2 hedging-floor cancellation: the sandwich `ρ²_gen ≤ N_max ≤ ρ²_sup`

Algebraic core of Theorem B (sandwich part).

Model data (`Econ`): `Σ = σ_f² ββ′ + diag σ_u²`, `D = diag Σ`, `A = I + D⁻¹Σ`,
`a` the CARA vector, `S = σ_v²`.  For a diagonal `P = diag p ⪰ 0`,
`q(P) = (A+P)⁻¹ a = (D+Σ+DP)⁻¹ D a`, `f(P) = S q′Σq`;
`ρ²_gen = f(0) = S w′Σw`, `ρ²_sup = sup_{P⪰0} f(P)`.

An *equilibrium* at `N` is `(y, ε)` with `(A + ε Λ(y)) y = t a`, `t² = S/N`, `y′Σy = 1`
(scaled hedger FOCs + normalisation of the doc, §1).

* `equilibrium_value_eq` : equilibrium ⇒ `N = f(εΛ(y))`  (the doc's (★★)).
* `f_le`, `f_le_decay`   : `f ≤ S·ΣD a²/4`, and `f ≤ S ΣDa²/(4(1+m))` when `P ≥ m`.
* `upper_bound`          : every equilibrium value `N ≤ ρ²_sup`.
* `lower_bound`          : under the (explicitly stated) branch hypothesis `Branch`,
                           every `N < ρ²_gen` is an equilibrium value (IVT).
* `sandwich`             : `ρ²_gen ≤ N_max ≤ ρ²_sup`.
-/

open Matrix Finset

namespace Fama.M5.G2Sandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Economy data. -/
structure Econ (ι : Type*) where
  sf2 : ℝ
  β : ι → ℝ
  su : ι → ℝ
  a : ι → ℝ
  S : ℝ
  sf2_nonneg : 0 ≤ sf2
  su_pos : ∀ i, 0 < su i
  a_pos : ∀ i, 0 < a i
  S_pos : 0 < S

variable (E : Econ ι)

namespace Econ

/-- `Σ = σ_f² ββ′ + diag σ_u²`. -/
def Sig : Matrix ι ι ℝ := fun i j => E.sf2 * E.β i * E.β j + if i = j then E.su i else 0

/-- `D_i = Σ_ii`. -/
def Dv (i : ι) : ℝ := E.Sig i i

/-- `G(p) = D + Σ + D·diag p`. -/
def Gm (p : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal E.Dv + E.Sig + diagonal (fun i => E.Dv i * p i)

/-- `q(P) = (A+P)⁻¹ a = G(p)⁻¹ (D a)`. -/
noncomputable def qv (p : ι → ℝ) : ι → ℝ := (E.Gm p)⁻¹ *ᵥ (fun i => E.Dv i * E.a i)

/-- `f(P) = S q′Σq`. -/
noncomputable def f (p : ι → ℝ) : ℝ := E.S * (E.qv p ⬝ᵥ E.Sig *ᵥ E.qv p)

/-- `ρ²_gen = f(0)`. -/
noncomputable def rhoGen : ℝ := E.f 0

/-- `ρ²_sup = sup_{P ⪰ 0 diagonal} f(P)`. -/
noncomputable def rhoSup : ℝ := ⨆ p : {p : ι → ℝ // ∀ i, 0 ≤ p i}, E.f p.1

/-- the constant `Σ_h D_h a_h²`. -/
def A0 : ℝ := ∑ i, E.Dv i * E.a i ^ 2

/-! ### Basic algebra -/

lemma sig_quad (x : ι → ℝ) :
    x ⬝ᵥ E.Sig *ᵥ x = E.sf2 * (∑ i, E.β i * x i) ^ 2 + ∑ i, E.su i * x i ^ 2 := by
  set B := ∑ j, E.β j * x j with hB
  have key : ∀ i, x i * (E.Sig *ᵥ x) i
      = E.sf2 * E.β i * x i * B + E.su i * x i ^ 2 := by
    intro i
    have e1 : (E.Sig *ᵥ x) i = E.sf2 * E.β i * B + E.su i * x i := by
      simp only [mulVec, dotProduct, Sig, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, hB, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]; ring
  have e2 : x ⬝ᵥ E.Sig *ᵥ x = ∑ i, x i * (E.Sig *ᵥ x) i := rfl
  rw [e2]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_mul]
  have : ∑ i, E.sf2 * E.β i * x i = E.sf2 * B := by
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

lemma sig_quad_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ E.Sig *ᵥ x := by
  rw [sig_quad]
  have := E.sf2_nonneg
  have h2 : 0 ≤ ∑ i, E.su i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (E.su_pos i).le (sq_nonneg _)
  positivity

lemma Dv_pos (i : ι) : 0 < E.Dv i := by
  have h := E.sf2_nonneg
  have := E.su_pos i
  simp only [Dv, Sig, ite_true]
  nlinarith [mul_nonneg h (mul_self_nonneg (E.β i))]

lemma Gm_quad (p x : ι → ℝ) :
    x ⬝ᵥ E.Gm p *ᵥ x
      = ∑ i, E.Dv i * x i ^ 2 + x ⬝ᵥ E.Sig *ᵥ x + ∑ i, E.Dv i * p i * x i ^ 2 := by
  have h1 : ∀ i, (E.Gm p *ᵥ x) i
      = E.Dv i * x i + (E.Sig *ᵥ x) i + E.Dv i * p i * x i := by
    intro i
    simp [Gm, add_mulVec, mulVec_diagonal]
  have h2 : ∀ i, x i * (E.Gm p *ᵥ x) i
      = E.Dv i * x i ^ 2 + x i * (E.Sig *ᵥ x) i + E.Dv i * p i * x i ^ 2 := by
    intro i; rw [h1 i]; ring
  have e : x ⬝ᵥ E.Gm p *ᵥ x = ∑ i, x i * (E.Gm p *ᵥ x) i := rfl
  have e' : x ⬝ᵥ E.Sig *ᵥ x = ∑ i, x i * (E.Sig *ᵥ x) i := rfl
  rw [e, e']
  simp only [h2, Finset.sum_add_distrib]

lemma Gm_det_ne {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : (E.Gm p).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq := E.Gm_quad p x
  rw [hx, dotProduct_zero] at hq
  have h1 := E.sig_quad_nonneg x
  have h2 : 0 ≤ ∑ i, E.Dv i * p i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (E.Dv_pos i).le (hp i)) (sq_nonneg _)
  have h3 : ∑ i, E.Dv i * x i ^ 2 = 0 := by
    have : 0 ≤ ∑ i, E.Dv i * x i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
    linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (E.Dv_pos i).le (sq_nonneg (x i)))).mp h3
  apply hx0
  funext i
  have := h4 i (Finset.mem_univ i)
  have hd := (E.Dv_pos i).ne'
  simpa [hd] using this

/-- `G(p) q = D a`. -/
lemma Gm_qv {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    E.Gm p *ᵥ E.qv p = fun i => E.Dv i * E.a i := by
  unfold qv
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.Gm_det_ne hp)),
    Matrix.one_mulVec]

/-- `ρ²_gen = S w′Σw`, `w = (D+Σ)⁻¹ D a`. -/
lemma rhoGen_eq :
    E.rhoGen = E.S * (((diagonal E.Dv + E.Sig)⁻¹ *ᵥ (fun i => E.Dv i * E.a i)) ⬝ᵥ
      E.Sig *ᵥ ((diagonal E.Dv + E.Sig)⁻¹ *ᵥ (fun i => E.Dv i * E.a i))) := by
  have : E.Gm 0 = diagonal E.Dv + E.Sig := by simp [Gm]
  simp [rhoGen, f, qv, this]

lemma dot_Da (q : ι → ℝ) :
    q ⬝ᵥ (fun i => E.Dv i * E.a i) = ∑ i, E.Dv i * E.a i * q i := by
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pt_ineq {k D q a : ℝ} (hk : 0 < k) (hD : 0 ≤ D) :
    D * a * q ≤ k * (D * q ^ 2) + D * a ^ 2 / (4 * k) := by
  have h : 0 ≤ D * (2 * k * q - a) ^ 2 / (4 * k) := by positivity
  have e : k * (D * q ^ 2) + D * a ^ 2 / (4 * k) - D * a * q
      = D * (2 * k * q - a) ^ 2 / (4 * k) := by
    field_simp
    ring
  linarith

/-- Key quadratic bound: if `P ≥ m·I`, `m ≥ 0`, then `q′Σq ≤ Σ D a² / (4(1+m))`. -/
lemma quad_bound {p : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) (hp : ∀ i, m ≤ p i) :
    E.qv p ⬝ᵥ E.Sig *ᵥ E.qv p ≤ E.A0 / (4 * (1 + m)) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hm.trans (hp i)
  set q := E.qv p with hq
  have h1 := E.Gm_quad p q
  rw [E.Gm_qv hp0, dot_Da] at h1
  have hk : (0 : ℝ) < 1 + m := by linarith
  have h2 : m * ∑ i, E.Dv i * q i ^ 2 ≤ ∑ i, E.Dv i * p i * q i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hp i) (mul_nonneg (E.Dv_pos i).le (sq_nonneg (q i)))
      nlinarith
  have h3 : ∑ i, E.Dv i * E.a i * q i ≤
      (1 + m) * ∑ i, E.Dv i * q i ^ 2 + E.A0 / (4 * (1 + m)) := by
    have : ∑ i, E.Dv i * E.a i * q i ≤
        ∑ i, ((1 + m) * (E.Dv i * q i ^ 2) + E.Dv i * E.a i ^ 2 / (4 * (1 + m))) :=
      Finset.sum_le_sum fun i _ => pt_ineq hk (E.Dv_pos i).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at this
    simpa [A0] using this
  linarith

lemma f_nonneg (p : ι → ℝ) : 0 ≤ E.f p :=
  mul_nonneg E.S_pos.le (E.sig_quad_nonneg _)

lemma f_le_decay {p : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) (hp : ∀ i, m ≤ p i) :
    E.f p ≤ E.S * (E.A0 / (4 * (1 + m))) :=
  mul_le_mul_of_nonneg_left (E.quad_bound hm hp) E.S_pos.le

lemma f_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : E.f p ≤ E.S * (E.A0 / 4) := by
  simpa using E.f_le_decay (le_refl (0 : ℝ)) hp

lemma bddAbove_f : BddAbove (Set.range fun p : {p : ι → ℝ // ∀ i, 0 ≤ p i} => E.f p.1) :=
  ⟨E.S * (E.A0 / 4), by rintro _ ⟨p, rfl⟩; exact E.f_le p.2⟩

lemma f_le_rhoSup {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : E.f p ≤ E.rhoSup :=
  le_ciSup E.bddAbove_f (⟨p, hp⟩ : {p : ι → ℝ // ∀ i, 0 ≤ p i})

lemma rhoGen_le_rhoSup : E.rhoGen ≤ E.rhoSup := E.f_le_rhoSup (fun _ => le_refl _)

lemma rhoSup_nonneg : 0 ≤ E.rhoSup := (E.f_nonneg 0).trans E.rhoGen_le_rhoSup

/-! ### Equilibrium and the reduction (★★) -/

/-- Loading data `Λ(y)`: a diagonal `⪰ 0` matrix depending continuously on `y`, bounded
above and away from zero (`Λ_h ≥ a_h S c² > 0` in the doc). -/
structure Load (ι : Type*) [Fintype ι] where
  Λ : (ι → ℝ) → ι → ℝ
  cont : Continuous Λ
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  lo_le : ∀ y i, lo ≤ Λ y i
  le_hi : ∀ y i, Λ y i ≤ hi

variable {E}

/-- Scaled hedger FOCs `(A + εΛ(y)) y = t a`, `t² = S/N`. -/
def FOC (L : Load ι) (N : ℝ) (y : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i, y i + (E.Sig *ᵥ y) i / E.Dv i + ε * L.Λ y i * y i = Real.sqrt (E.S / N) * E.a i

/-- Equilibrium at `N`: FOCs plus normalisation `y′Σy = 1`, `ε > 0`. -/
def IsEq (L : Load ι) (N : ℝ) (y : ι → ℝ) (ε : ℝ) : Prop :=
  0 < N ∧ 0 < ε ∧ FOC (E := E) L N y ε ∧ y ⬝ᵥ E.Sig *ᵥ y = 1

/-- Equilibrium values. -/
def EqSet (L : Load ι) : Set ℝ := {N | ∃ y ε, IsEq (E := E) L N y ε}

/-- `N_max = sup` of the equilibrium values. -/
noncomputable def Nmax (L : Load ι) : ℝ := sSup (EqSet (E := E) L)

lemma foc_quad (L : Load ι) {N : ℝ} (hN : 0 < N) {y : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : FOC (E := E) L N y ε) :
    y ⬝ᵥ E.Sig *ᵥ y = E.f (fun i => ε * L.Λ y i) / N := by
  set p : ι → ℝ := fun i => ε * L.Λ y i with hpdef
  have hp : ∀ i, 0 ≤ p i := fun i => mul_nonneg hε ((L.lo_pos.le).trans (L.lo_le y i))
  set t := Real.sqrt (E.S / N) with ht
  have ht2 : t ^ 2 = E.S / N := Real.sq_sqrt (div_nonneg E.S_pos.le hN.le)
  have hG : E.Gm p *ᵥ y = t • (fun i => E.Dv i * E.a i) := by
    funext i
    have hi := h i
    have hd := (E.Dv_pos i).ne'
    simp only [Gm, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    have : E.Dv i * (y i + (E.Sig *ᵥ y) i / E.Dv i + ε * L.Λ y i * y i)
        = E.Dv i * (t * E.a i) := by rw [hi]
    field_simp at this
    simp only [hpdef]
    linarith
  have hy : y = t • E.qv p := by
    have := congrArg (fun v => (E.Gm p)⁻¹ *ᵥ v) hG
    simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (E.Gm_det_ne hp)),
      Matrix.one_mulVec, mulVec_smul] at this
    simpa [qv] using this
  rw [hy]
  simp only [f, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have : t * (t * (E.qv p ⬝ᵥ E.Sig *ᵥ E.qv p)) = t ^ 2 * (E.qv p ⬝ᵥ E.Sig *ᵥ E.qv p) := by ring
  rw [this, ht2]
  field_simp

/-- (★★): every equilibrium value is `f(P)` for the diagonal `P = εΛ(y) ⪰ 0`. -/
theorem equilibrium_value_eq (L : Load ι) {N : ℝ} {y : ι → ℝ} {ε : ℝ}
    (h : IsEq (E := E) L N y ε) :
    N = E.f (fun i => ε * L.Λ y i) := by
  obtain ⟨hN, hε, hfoc, hnorm⟩ := h
  have := foc_quad L hN hε.le hfoc
  rw [hnorm] at this
  field_simp at this
  linarith

/-- Upper bound: no equilibrium above `ρ²_sup`. -/
theorem upper_bound (L : Load ι) {N : ℝ} (hN : N ∈ EqSet (E := E) L) : N ≤ E.rhoSup := by
  obtain ⟨y, ε, h⟩ := hN
  rw [equilibrium_value_eq L h]
  exact E.f_le_rhoSup fun i => mul_nonneg h.2.1.le (L.lo_pos.le.trans (L.lo_le y i))

/-! ### Lower bound (IVT) -/

lemma contAt_mulVec {F : (ι → ℝ) → Matrix ι ι ℝ} {v : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hF : ContinuousAt F p) (hv : ContinuousAt v p) :
    ContinuousAt (fun p => F p *ᵥ v p) p := by
  rw [continuousAt_pi]
  intro i
  simp only [mulVec, dotProduct]
  refine tendsto_finsetSum _ fun j _ => ?_
  have h1 : ContinuousAt (fun p => F p i j) p :=
    (continuousAt_apply j _).comp ((continuousAt_apply i _).comp hF)
  have h2 : ContinuousAt (fun p => v p j) p := (continuousAt_apply j _).comp hv
  exact h1.mul h2

lemma contAt_dot {u v : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (fun p => u p ⬝ᵥ v p) p := by
  simp only [dotProduct]
  refine tendsto_finsetSum _ fun j _ => ?_
  exact ((continuousAt_apply j _).comp hu).mul ((continuousAt_apply j _).comp hv)

lemma continuousAt_qv {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : ContinuousAt E.qv p := by
  have hG : Continuous fun p : ι → ℝ => E.Gm p := by
    unfold Gm
    refine continuous_const.add ?_
    exact Continuous.matrix_diagonal (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have hinv : ContinuousAt (fun p : ι → ℝ => (E.Gm p)⁻¹) p := by
    have h0 : ContinuousAt Ring.inverse (E.Gm p).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (E.Gm_det_ne hp)
    exact (continuousAt_matrix_inv _ h0).comp hG.continuousAt
  unfold qv
  exact contAt_mulVec hinv continuousAt_const

lemma continuousAt_f {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : ContinuousAt E.f p := by
  have hq := continuousAt_qv (E := E) hp
  unfold f
  refine continuousAt_const.mul ?_
  exact contAt_dot hq (contAt_mulVec continuousAt_const hq)

/-- The branch hypothesis (the non-algebraic input of the doc's IVT step): for each `N > 0`
the scaled FOCs have a solution `Y(ε)` depending continuously on `ε > 0`
(existence/continuation of the solution branch, a degree-theoretic fact). -/
def Branch (E : Econ ι) (L : Load ι) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ Y : ℝ → ι → ℝ, ContinuousOn Y (Set.Ioi 0) ∧
    ∀ ε, 0 < ε → FOC (E := E) L N (Y ε) ε

/-- Lower bound: under `Branch`, every `0 < N < ρ²_gen` is an equilibrium value. -/
theorem lower_bound {L : Load ι} (hB : Branch E L) {N : ℝ} (hN : 0 < N) (hlt : N < E.rhoGen) :
    N ∈ EqSet (E := E) L := by
  obtain ⟨Y, hYc, hY⟩ := hB N hN
  set P : ℝ → ι → ℝ := fun ε i => ε * L.Λ (Y ε) i with hP
  set g : ℝ → ℝ := fun ε => E.f (P ε) with hg
  have hPnn : ∀ ε, 0 ≤ ε → ∀ i, 0 ≤ P ε i := fun ε hε i =>
    mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ i))
  have hPc : ContinuousOn P (Set.Ioi 0) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact continuousOn_id.mul ((continuous_apply i).comp_continuousOn
      (L.cont.comp_continuousOn hYc))
  have hgc : ContinuousOn g (Set.Ioi 0) := fun ε hε =>
    (continuousAt_f (E := E) (hPnn ε (le_of_lt hε))).comp_continuousWithinAt (hPc ε hε)
  -- small ε : g ε > N
  have hf0 := continuousAt_f (E := E) (p := (0 : ι → ℝ)) (fun _ => le_refl _)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hf0 (E.rhoGen - N) (by linarith)
  set H : ℝ := max L.hi 1 with hH
  have hHpos : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛH : ∀ y i, L.Λ y i ≤ H := fun y i => (L.le_hi y i).trans (le_max_left _ _)
  set ε1 : ℝ := min 1 (δ / (2 * H)) with hε1
  have hε1pos : 0 < ε1 := lt_min one_pos (by positivity)
  have hε1H : ε1 * H ≤ δ / 2 := by
    have : ε1 ≤ δ / (2 * H) := min_le_right _ _
    calc ε1 * H ≤ δ / (2 * H) * H := by gcongr
      _ = δ / 2 := by field_simp
  have hg1 : N ≤ g ε1 := by
    have hd : dist (P ε1) 0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have h0 : 0 ≤ P ε1 i := hPnn ε1 hε1pos.le i
      have h1 : P ε1 i ≤ ε1 * H := mul_le_mul_of_nonneg_left (hΛH _ i) hε1pos.le
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg h0]
      linarith
    have := hδ' hd
    rw [Real.dist_eq, abs_lt] at this
    have e : E.f 0 = E.rhoGen := rfl
    simp only [hg]
    linarith [this.1]
  set ε2 : ℝ := max ε1 (E.S * E.A0 / (N * L.lo)) with hε2
  have hA0 : 0 ≤ E.A0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hε12 : ε1 ≤ ε2 := le_max_left _ _
  have hε2pos : 0 < ε2 := lt_of_lt_of_le hε1pos hε12
  have hg2 : g ε2 ≤ N := by
    have hm : 0 ≤ ε2 * L.lo := by have := L.lo_pos; positivity
    have h1 := E.f_le_decay hm (p := P ε2) (fun i =>
      mul_le_mul_of_nonneg_left (L.lo_le _ i) hε2pos.le)
    have h2 : E.S * E.A0 / (N * L.lo) ≤ ε2 := le_max_right _ _
    have h3 : E.S * E.A0 ≤ N * (ε2 * L.lo) := by
      have := L.lo_pos
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    have h4 : E.S * (E.A0 / (4 * (1 + ε2 * L.lo))) ≤ N := by
      have hk : 0 < 4 * (1 + ε2 * L.lo) := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hk]
      nlinarith
    exact h1.trans h4
  have hcont : ContinuousOn g (Set.Icc ε1 ε2) :=
    hgc.mono fun x hx => lt_of_lt_of_le hε1pos hx.1
  obtain ⟨ε, hε, hgε⟩ := intermediate_value_Icc' hε12 hcont ⟨hg2, hg1⟩
  have hεpos : 0 < ε := lt_of_lt_of_le hε1pos hε.1
  refine ⟨Y ε, ε, hN, hεpos, hY ε hεpos, ?_⟩
  rw [foc_quad L hN hεpos.le (hY ε hεpos)]
  have : E.f (fun i => ε * L.Λ (Y ε) i) = N := hgε
  rw [this]
  exact div_self hN.ne'

/-- **Sandwich.** Under `Branch`: `ρ²_gen ≤ N_max ≤ ρ²_sup`. -/
theorem sandwich {L : Load ι} (hB : Branch E L) :
    E.rhoGen ≤ Nmax (E := E) L ∧ Nmax (E := E) L ≤ E.rhoSup := by
  have hbdd : BddAbove (EqSet (E := E) L) := ⟨E.rhoSup, fun N hN => upper_bound L hN⟩
  have hpos : ∀ N ∈ EqSet (E := E) L, 0 ≤ N := by
    rintro N ⟨y, ε, h⟩; exact h.1.le
  refine ⟨?_, Real.sSup_le (fun N hN => upper_bound L hN) E.rhoSup_nonneg⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨N', h1, h2⟩ := exists_between hcon
  have h0 : 0 ≤ Nmax (E := E) L := Real.sSup_nonneg hpos
  have hN' : 0 < N' := lt_of_le_of_lt h0 h1
  exact absurd (le_csSup hbdd (lower_bound hB hN' h2)) (not_le.mpr h1)

end Econ

end Fama.M5.G2Sandwich

open Fama.M5.G2Sandwich in
#print axioms Econ.rhoGen_eq
open Fama.M5.G2Sandwich in
#print axioms Econ.equilibrium_value_eq
open Fama.M5.G2Sandwich in
#print axioms Econ.upper_bound
open Fama.M5.G2Sandwich in
#print axioms Econ.lower_bound
open Fama.M5.G2Sandwich in
#print axioms Econ.sandwich
open Fama.M5.G2Sandwich in
#print axioms Econ.quad_bound
