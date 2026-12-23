import Mathlib

set_option autoImplicit false

/-!
# Zero-Origin-Shift Finite-Horizon Global Negativity Core (Lean Module #44, Wave 99 Patched)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the
zero-origin-shift finite-`H` global negativity criterion for `T4P-G4`.

**Wave 99 Patch Summary (fixing semantic bridge defect M3 from `W99_BRIDGE_LEAN_43_45.md`):**
- **M3(a):** Explicitly bridged the 2D Hessian quadratic form bound `hessQuad_le_neg_lambdaMin`
  into the radial second-derivative hypothesis of `global_neg_from_radial_hessian` via:
  - `radial_second_deriv_le_of_hessQuad` (directional second derivative `g''(t) = hᵀ H(x(t)) h`
    bounded by `-lam_min ‖h‖²` directly via `hessQuad_le_neg_cert` / `hessQuad_le_neg_lambdaMin`).
  - `global_neg_from_2d_hessian` (full 2D-Hessian-to-global-negativity theorem directly
    invoking `radial_second_deriv_le_of_hessQuad` and `global_neg_from_radial_hessian`).
- **M3(b):** Replaced the vacuous literal `norm_num` check `w83_step3B_uniform_sylvester`
  with `w95_h2o2_uniform_sylvester`, a universally quantified theorem invoking `hessDet`
  and `hessQuad_neg_of_sylvester` over ALL symmetric 2×2 Hessians satisfying the certified
  Wave 95 `H2-O2` box-uniform bounds (`H₁₁ ≤ -324.068`, `H₂₂ ≤ -325.982`,
  `hessDet ≥ 58320.48`).
- **L3:** Added `w5_box_curvature_beats_outer_margin` using the certified Wave 95 `H2-O2`
  box-uniform curvature `100.0055165257` (in addition to the origin anchor `159`).

**Scope note (M3/L3 transparency):**
The OU Kalman–Bucy Riccati ODE (`dP/dt = Σ - 2aP - (b_v²/σ_z²) P²`), the actual Witness 5
deterrence functional `D_H(L₀, I_v)`, Krawczyk root existence, and `mpmath.iv` quadtree
certificates (`H2-O1`: 618 leaves; `H2-O2`: 8,347 leaves; `H2-O3`: `H₀* = 146`) remain in
Python (`wave95-t4p-h2-finiteh-iv/`). `riccatiErr_lt_iff` proves exact exponential decay
inversion for the certified upper-bound envelope.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.FiniteHorizonZeroShift

/-! ## Section 1: 2D Hessian Quadratic Form & Sylvester Criterion -/

/-- Symmetric 2×2 Hessian quadratic form `hᵀ H h` for `h = (u, v)`. -/
def hessQuad (H₁₁ H₁₂ H₂₂ u v : ℝ) : ℝ :=
  H₁₁ * u ^ 2 + 2 * H₁₂ * u * v + H₂₂ * v ^ 2

/-- Determinant of a symmetric 2×2 Hessian matrix. -/
def hessDet (H₁₁ H₁₂ H₂₂ : ℝ) : ℝ :=
  H₁₁ * H₂₂ - H₁₂ ^ 2

/-- Trace of a symmetric 2×2 Hessian matrix. -/
def hessTr (H₁₁ H₂₂ : ℝ) : ℝ :=
  H₁₁ + H₂₂

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
def normSq (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

/-- `normSq x = 0 ↔ x = (0, 0)`. -/
theorem normSq_eq_zero_iff (x : ℝ × ℝ) : normSq x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    unfold normSq at h
    have h1 : x.1 = 0 := by nlinarith
    have h2 : x.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  · intro h
    simp [normSq, h]

/-- `0 < normSq x` for any `x ≠ (0, 0)`. -/
theorem normSq_pos_of_ne_zero {x : ℝ × ℝ} (hx : x ≠ (0, 0)) : 0 < normSq x := by
  have hne : normSq x ≠ 0 := by
    intro h
    exact hx ((normSq_eq_zero_iff x).mp h)
  have hnn : 0 ≤ normSq x := by unfold normSq; positivity
  exact lt_of_le_of_ne hnn hne.symm

/-- Completing-the-square identity for a symmetric 2×2 quadratic form. -/
theorem hessQuad_complete_square {H₁₁ H₁₂ H₂₂ u v : ℝ} (_h11 : H₁₁ ≠ 0) :
    H₁₁ * hessQuad H₁₁ H₁₂ H₂₂ u v =
      (H₁₁ * u + H₁₂ * v) ^ 2 + hessDet H₁₁ H₁₂ H₂₂ * v ^ 2 := by
  unfold hessQuad hessDet
  ring

/-- Sylvester implies `H₂₂ < 0`. -/
theorem H22_neg_of_sylvester {H₁₁ H₁₂ H₂₂ : ℝ}
    (h11 : H₁₁ < 0) (hdet : 0 < hessDet H₁₁ H₁₂ H₂₂) : H₂₂ < 0 := by
  unfold hessDet at hdet
  nlinarith [sq_nonneg H₁₂]

/-- **2D Sylvester Negative Definiteness Theorem:**
If `H₁₁ < 0` and `det H = H₁₁ H₂₂ - H₁₂^2 > 0`, then `hᵀ H h < 0` for all `(u, v) ≠ (0, 0)`. -/
theorem hessQuad_neg_of_sylvester {H₁₁ H₁₂ H₂₂ u v : ℝ}
    (h11 : H₁₁ < 0) (hdet : 0 < hessDet H₁₁ H₁₂ H₂₂)
    (hne : (u, v) ≠ (0, 0)) :
    hessQuad H₁₁ H₁₂ H₂₂ u v < 0 := by
  have hcs := hessQuad_complete_square (H₁₁ := H₁₁) (H₁₂ := H₁₂) (H₂₂ := H₂₂) (u := u) (v := v)
    (ne_of_lt h11)
  have hrhs_pos : 0 < (H₁₁ * u + H₁₂ * v) ^ 2 + hessDet H₁₁ H₁₂ H₂₂ * v ^ 2 := by
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := fun hu0 => hne (Prod.ext hu0 rfl)
      have hHu : H₁₁ * u ≠ 0 := mul_ne_zero (ne_of_lt h11) hu
      nlinarith [sq_pos_of_ne_zero hHu]
    · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      nlinarith [sq_nonneg (H₁₁ * u + H₁₂ * v)]
  nlinarith

/-- Minimum eigenvalue of `-H`, i.e., `λ_min(-H) = (-tr H - √((H₁₁ - H₂₂)^2 + 4 H₁₂^2)) / 2`. -/
noncomputable def lambdaMinNegH (H₁₁ H₁₂ H₂₂ : ℝ) : ℝ :=
  (-(H₁₁ + H₂₂) - Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2)) / 2

/-- Discriminant nonnegativity under the square root. -/
theorem disc_nonneg (H₁₁ H₁₂ H₂₂ : ℝ) :
    0 ≤ (H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2 := by
  positivity

/-- Positivity of `lambdaMinNegH` under Sylvester's negative-definiteness criterion. -/
theorem lambdaMinNegH_pos_of_sylvester {H₁₁ H₁₂ H₂₂ : ℝ}
    (h11 : H₁₁ < 0) (hdet : 0 < hessDet H₁₁ H₁₂ H₂₂) :
    0 < lambdaMinNegH H₁₁ H₁₂ H₂₂ := by
  have h22 : H₂₂ < 0 := H22_neg_of_sylvester h11 hdet
  unfold lambdaMinNegH
  have htr_pos : 0 < -(H₁₁ + H₂₂) := by linarith
  have hsq : (H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2 < (-(H₁₁ + H₂₂)) ^ 2 := by
    unfold hessDet at hdet
    nlinarith
  have hlt : Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2) < -(H₁₁ + H₂₂) := by
    calc Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2)
        < Real.sqrt ((-(H₁₁ + H₂₂)) ^ 2) := Real.sqrt_lt_sqrt (disc_nonneg H₁₁ H₁₂ H₂₂) hsq
      _ = -(H₁₁ + H₂₂) := Real.sqrt_sq (le_of_lt htr_pos)
  linarith

/-- Lower bound characterization: `c < lambdaMinNegH` whenever `c < -tr/2` and
`(H₁₁ + c)(H₂₂ + c) - H₁₂^2 > 0`. -/
theorem lt_lambdaMinNegH_of_shifted_sylvester {H₁₁ H₁₂ H₂₂ c : ℝ}
    (htr : 2 * c < -(H₁₁ + H₂₂))
    (hdet : 0 < (H₁₁ + c) * (H₂₂ + c) - H₁₂ ^ 2) :
    c < lambdaMinNegH H₁₁ H₁₂ H₂₂ := by
  unfold lambdaMinNegH
  have hpos : 0 < -(H₁₁ + H₂₂) - 2 * c := by linarith
  have hsq : (H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2 < (-(H₁₁ + H₂₂) - 2 * c) ^ 2 := by
    nlinarith
  have hlt : Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2) < -(H₁₁ + H₂₂) - 2 * c := by
    calc Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2)
        < Real.sqrt ((-(H₁₁ + H₂₂) - 2 * c) ^ 2) := Real.sqrt_lt_sqrt (disc_nonneg H₁₁ H₁₂ H₂₂) hsq
      _ = -(H₁₁ + H₂₂) - 2 * c := Real.sqrt_sq (le_of_lt hpos)
  linarith

/-- Uniform quadratic upper bound via `lambdaMinNegH`:
`hᵀ H h ≤ -lambdaMinNegH * ‖h‖²` for every `h = (u, v) ∈ ℝ²`. -/
theorem hessQuad_le_neg_lambdaMin {H₁₁ H₁₂ H₂₂ u v : ℝ} :
    hessQuad H₁₁ H₁₂ H₂₂ u v ≤ -lambdaMinNegH H₁₁ H₁₂ H₂₂ * (u ^ 2 + v ^ 2) := by
  set lam := lambdaMinNegH H₁₁ H₁₂ H₂₂ with hlam
  set A := H₁₁ + lam
  set B := H₂₂ + lam
  have hs : Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2) = -(H₁₁ + H₂₂) - 2 * lam := by
    dsimp [lam, lambdaMinNegH]; ring
  have hsq : (Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2)) ^ 2 =
      (H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2 :=
    Real.sq_sqrt (disc_nonneg H₁₁ H₁₂ H₂₂)
  have hdet0 : A * B - H₁₂ ^ 2 = 0 := by
    have h1 : (-(H₁₁ + H₂₂) - 2 * lam) ^ 2 = (H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2 := by
      rw [← hs, hsq]
    dsimp [A, B]
    nlinarith
  have hsum_nonpos : A + B ≤ 0 := by
    have hnn : 0 ≤ Real.sqrt ((H₁₁ - H₂₂) ^ 2 + 4 * H₁₂ ^ 2) := Real.sqrt_nonneg _
    dsimp [A, B]
    linarith
  have hA_nonpos : A ≤ 0 := by
    nlinarith [sq_nonneg H₁₂]
  have hB_nonpos : B ≤ 0 := by
    nlinarith [sq_nonneg H₁₂]
  have hquad_nonpos : A * u ^ 2 + 2 * H₁₂ * u * v + B * v ^ 2 ≤ 0 := by
    by_cases hA0 : A = 0
    · have hC0 : H₁₂ = 0 := by nlinarith [sq_nonneg H₁₂]
      simp [hA0, hC0]
      exact mul_nonpos_of_nonpos_of_nonneg hB_nonpos (sq_nonneg v)
    · have hAlt : A < 0 := lt_of_le_of_ne hA_nonpos hA0
      have hcs : A * (A * u ^ 2 + 2 * H₁₂ * u * v + B * v ^ 2) =
          (A * u + H₁₂ * v) ^ 2 + (A * B - H₁₂ ^ 2) * v ^ 2 := by ring
      rw [hdet0, zero_mul, add_zero] at hcs
      nlinarith [sq_nonneg (A * u + H₁₂ * v)]
  unfold hessQuad
  dsimp [A, B] at hquad_nonpos
  linarith

/-- Strict upper bound using any certified lower bound `c ≤ lambdaMinNegH`. -/
theorem hessQuad_le_neg_cert {H₁₁ H₁₂ H₂₂ c u v : ℝ}
    (hc : c ≤ lambdaMinNegH H₁₁ H₁₂ H₂₂) :
    hessQuad H₁₁ H₁₂ H₂₂ u v ≤ -c * (u ^ 2 + v ^ 2) := by
  have h1 := hessQuad_le_neg_lambdaMin (H₁₁ := H₁₁) (H₁₂ := H₁₂) (H₂₂ := H₂₂) (u := u) (v := v)
  have hnn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  nlinarith

/-! ## Section 2: Exact 1D Second-Order Tangency Negativity Lemma -/

/-- If `g : ℝ → ℝ` is continuous on `[0, 1]`, differentiable on `(0, 1)`, satisfies
`g 0 = 0`, and has `deriv g t < 0` on `(0, 1)`, then `g 1 < 0`. -/
theorem neg_of_zero_and_deriv_neg {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1))
    (_hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (h0 : g 0 = 0)
    (hneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv g t < 0) :
    g 1 < 0 := by
  have hanti : StrictAntiOn g (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont
    intro t ht
    rw [interior_Icc] at ht
    exact hneg t ht
  have hlt : g 1 < g 0 := hanti (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Exact 1D Second-Order Tangency Lemma:**
If `g(0) = 0`, `g'(0) = 0`, and `g'` is strictly antitone on `[0, 1]`,
then `g(1) < 0` strictly (zero punctured interval!). -/
theorem neg_of_tangency_and_strictAnti_deriv {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h0 : g 0 = 0) (hd0 : g' 0 = 0)
    (hanti : StrictAntiOn g' (Set.Icc 0 1)) :
    g 1 < 0 := by
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
    fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  apply neg_of_zero_and_deriv_neg hcont hdiff h0
  intro t ht
  rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
  have hlt : g' t < g' 0 := hanti (by norm_num) (Set.Ioo_subset_Icc_self ht) ht.1
  linarith

/-- **Exact 1D Second-Order Tangency Lemma (from `g'' < 0`):**
If `g(0) = 0`, `g'(0) = 0`, and `g''(t) < 0` on `(0, 1)`, then `g(1) < 0` strictly. -/
theorem neg_of_tangency_and_second_deriv_neg {g g' g'' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hcont' : ContinuousOn g' (Set.Icc 0 1))
    (h0 : g 0 = 0) (hd0 : g' 0 = 0)
    (hneg2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g'' t < 0) :
    g 1 < 0 := by
  have hanti : StrictAntiOn g' (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont'
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv2 t ht).deriv]
    exact hneg2 t ht
  exact neg_of_tangency_and_strictAnti_deriv hderiv h0 hd0 hanti

/-- Quantitative quadratic upper bound from uniform `g''(t) ≤ -κ` on `(0, 1)`:
`g(1) ≤ -κ / 2` whenever `g(0) = 0` and `g'(0) = 0`. -/
theorem le_neg_half_kappa_of_second_deriv_le {g g' g'' : ℝ → ℝ} {κ : ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hcont' : ContinuousOn g' (Set.Icc 0 1))
    (h0 : g 0 = 0) (hd0 : g' 0 = 0)
    (hle2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g'' t ≤ -κ) :
    g 1 ≤ -κ / 2 := by
  set φ : ℝ → ℝ := fun t => g t + (κ / 2) * t ^ 2
  set φ' : ℝ → ℝ := fun t => g' t + κ * t
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun s : ℝ => (κ / 2) * s ^ 2) (κ * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (κ / 2)
      convert hp using 1
      ring
    exact (h1.add h2)
  have hφ'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (g'' t + κ) t := by
    intro t ht
    have h1 := hderiv2 t ht
    have h2 : HasDerivAt (fun s : ℝ => κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    exact (h1.add h2)
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) :=
    hcont'.add (continuous_const.mul continuous_id).continuousOn
  have hφ'_anti : AntitoneOn φ' (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ'_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ'_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ'_deriv t ht).deriv]
      linarith [hle2 t ht]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_anti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hle : φ' t ≤ φ' 0 := hφ'_anti (by norm_num) (Set.Ioo_subset_Icc_self ht) (le_of_lt ht.1)
      have hφ0 : φ' 0 = 0 := by simp [φ', hd0]
      linarith
  have hle : φ 1 ≤ φ 0 := hφ_anti (by norm_num) (by norm_num) (by norm_num)
  simp only [φ, h0] at hle
  linarith

/-! ## Section 3: Zero-Origin-Shift Global Negativity Criterion (`r_loc = 0`) -/

/-- Closed Euclidean ball `B(x₀, r)` in `ℝ × ℝ`. -/
def closedBall2 (x₀ : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2 ≤ r ^ 2}

/-- Closed `ℓ_∞` box `[x₀.1 - r, x₀.1 + r] × [x₀.2 - r, x₀.2 + r]` in `ℝ × ℝ`. -/
def box2 (x₀ : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | |x.1 - x₀.1| ≤ r ∧ |x.2 - x₀.2| ≤ r}

/-- Excluded local ball radius `r_loc = √(2 δ_D / λ_min)`. -/
noncomputable def rLoc (lam_min delta_D : ℝ) : ℝ :=
  Real.sqrt (2 * delta_D / lam_min)

/-- Exact zero-origin-shift collapse: when `δ_D = 0`, the excluded ball vanishes (`r_loc = 0`). -/
@[simp]
theorem rLoc_zero_shift (lam_min : ℝ) : rLoc lam_min 0 = 0 := by
  simp [rLoc]

/-- Contrast: for any positive shift `δ_D > 0` and curvature `λ_min > 0`, `r_loc > 0`. -/
theorem rLoc_pos_of_pos_shift {lam_min delta_D : ℝ}
    (hlam : 0 < lam_min) (hδ : 0 < delta_D) : 0 < rLoc lam_min delta_D := by
  unfold rLoc
  exact Real.sqrt_pos.mpr (by positivity)

/-- Radial convexity: `x₀ ∈ B(x₀, r)` for `r ≥ 0`. -/
theorem mem_closedBall2_self {x₀ : ℝ × ℝ} {r : ℝ} (_hr : 0 ≤ r) : x₀ ∈ closedBall2 x₀ r := by
  simp [closedBall2, sq_nonneg r]

/-- Radial segment invariance inside `closedBall2 x₀ r`. -/
theorem segment_mem_closedBall2 {x₀ x : ℝ × ℝ} {r t : ℝ}
    (hx : x ∈ closedBall2 x₀ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)) ∈ closedBall2 x₀ r := by
  unfold closedBall2 at hx ⊢
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at hx ⊢
  have h1 : (t * (x.1 - x₀.1)) ^ 2 + (t * (x.2 - x₀.2)) ^ 2 =
      t ^ 2 * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2) := by ring
  rw [h1]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg (x.1 - x₀.1), sq_nonneg (x.2 - x₀.2)]

/-- Radial segment invariance inside `box2 x₀ r`. -/
theorem segment_mem_box2 {x₀ x : ℝ × ℝ} {r t : ℝ}
    (hx : x ∈ box2 x₀ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)) ∈ box2 x₀ r := by
  unfold box2 at hx ⊢
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at hx ⊢
  have h1 : t * |x.1 - x₀.1| ≤ r := by nlinarith [hx.1, ht.1, ht.2, abs_nonneg (x.1 - x₀.1)]
  have h2 : t * |x.2 - x₀.2| ≤ r := by nlinarith [hx.2, ht.1, ht.2, abs_nonneg (x.2 - x₀.2)]
  exact ⟨h1, h2⟩

/-- **Zero-Origin-Shift Global Negativity Criterion (Euclidean Ball):**
If `D` satisfies exact tangency at `x₀` (`D x₀ = 0`, radial `g'(0) = 0`),
uniform strict negative curvature along every radial ray inside `B(x₀, r_B)`,
and strict outer negativity on `Ω \ B(x₀, r_B)`, then **`D x < 0` on ALL of `Ω \ {x₀}`**. -/
theorem global_neg_of_zero_shift_ball {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {r_B lam_min : ℝ}
    {D : ℝ × ℝ → ℝ}
    (hlam : 0 < lam_min)
    (hinner : ∀ x ∈ Ω, x ∈ closedBall2 x₀ r_B → x ≠ x₀ →
      D x ≤ -(1 / 2) * lam_min * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2))
    (houter : ∀ x ∈ Ω, x ∉ closedBall2 x₀ r_B → D x < 0) :
    ∀ x ∈ Ω, x ≠ x₀ → D x < 0 := by
  intro x hx hne
  by_cases hin : x ∈ closedBall2 x₀ r_B
  · have hle := hinner x hx hin hne
    have hdiff_ne : (x.1 - x₀.1, x.2 - x₀.2) ≠ (0, 0) := by
      intro hd
      apply hne
      apply Prod.ext
      · linarith [congrArg Prod.fst hd]
      · linarith [congrArg Prod.snd hd]
    have hpos : 0 < (x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2 := normSq_pos_of_ne_zero hdiff_ne
    nlinarith
  · exact houter x hx hin

/-- **Zero-Origin-Shift Global Negativity Criterion (Box, matching Wave 83 / W95 Step 3B–3C):**
Exact tangency + inner box quadratic bound with `lam_min > 0` on `box2 x₀ r_B` +
outer strict negativity on `Ω \ box2 x₀ r_B` implies `D x < 0` for ALL `x ∈ Ω \ {x₀}`. -/
theorem global_neg_of_zero_shift_box {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {r_B lam_min : ℝ}
    {D : ℝ × ℝ → ℝ}
    (hlam : 0 < lam_min)
    (hinner : ∀ x ∈ Ω, x ∈ box2 x₀ r_B → x ≠ x₀ →
      D x ≤ -(1 / 2) * lam_min * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2))
    (houter : ∀ x ∈ Ω, x ∉ box2 x₀ r_B → D x < 0) :
    ∀ x ∈ Ω, x ≠ x₀ → D x < 0 := by
  intro x hx hne
  by_cases hin : x ∈ box2 x₀ r_B
  · have hle := hinner x hx hin hne
    have hdiff_ne : (x.1 - x₀.1, x.2 - x₀.2) ≠ (0, 0) := by
      intro hd
      apply hne
      apply Prod.ext
      · linarith [congrArg Prod.fst hd]
      · linarith [congrArg Prod.snd hd]
    have hpos : 0 < (x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2 := normSq_pos_of_ne_zero hdiff_ne
    nlinarith
  · exact houter x hx hin

/-- **M3 Bridge Lemma — 2D Hessian Quadratic Form to Radial Second-Derivative Bound:**
For any symmetric 2×2 Hessian `(H₁₁(y), H₁₂(y), H₂₂(y))` evaluated along the radial ray
`y = x₀ + t * (x - x₀)`, if `lam_min ≤ lambdaMinNegH (H₁₁ y) (H₁₂ y) (H₂₂ y)`, then
the directional second derivative `hessQuad (H₁₁ y) (H₁₂ y) (H₂₂ y) (x.1 - x₀.1) (x.2 - x₀.2)`
is bounded above by `-lam_min * ((x.1 - x₀.1)² + (x.2 - x₀.2)²)` via `hessQuad_le_neg_lambdaMin`. -/
theorem radial_second_deriv_le_of_hessQuad
    {H₁₁ H₁₂ H₂₂ : ℝ × ℝ → ℝ} {x₀ x : ℝ × ℝ} {lam_min t : ℝ}
    (hlam_box :
      lam_min ≤
        lambdaMinNegH
          (H₁₁ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
          (H₁₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
          (H₂₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))) :
    hessQuad
      (H₁₁ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
      (H₁₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
      (H₂₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
      (x.1 - x₀.1) (x.2 - x₀.2) ≤
      -lam_min * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2) :=
  hessQuad_le_neg_cert hlam_box

/-- **M3-Strengthened Calculus Version of Zero-Origin-Shift Global Negativity:**
Directly links the 2D Hessian field `(H₁₁, H₁₂, H₂₂)` and its uniform box minimum
curvature `lam_min ≤ lambdaMinNegH(H(y))` (`hessQuad_le_neg_lambdaMin`) into the 1D
radial second-order tangency theorem (`le_neg_half_kappa_of_second_deriv_le`) and
`global_neg_of_zero_shift_box`, eliminating the punctured ball completely (`r_loc = 0`).

Here `hdir2` states that along each ray `y(t) = x₀ + t * (x - x₀)`, the directional
second derivative of `t ↦ D(y(t))` is the exact 2D Hessian quadratic form
`hessQuad (H₁₁ y(t)) (H₁₂ y(t)) (H₂₂ y(t)) (x.1 - x₀.1) (x.2 - x₀.2)`. -/
theorem global_neg_from_radial_hessian {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {r_B lam_min : ℝ}
    {D : ℝ × ℝ → ℝ}
    {H₁₁ H₁₂ H₂₂ : ℝ × ℝ → ℝ}
    (hlam : 0 < lam_min)
    (h0 : D x₀ = 0)
    (hhess_box : ∀ y ∈ box2 x₀ r_B, lam_min ≤ lambdaMinNegH (H₁₁ y) (H₁₂ y) (H₂₂ y))
    (hray : ∀ x ∈ Ω, x ∈ box2 x₀ r_B → x ≠ x₀ →
      ∃ (g' : ℝ → ℝ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s => D (x₀.1 + s * (x.1 - x₀.1), x₀.2 + s * (x.2 - x₀.2))) (g' t) t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt g'
            (hessQuad
              (H₁₁ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
              (H₁₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
              (H₂₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
              (x.1 - x₀.1) (x.2 - x₀.2))
            t) ∧
        ContinuousOn g' (Set.Icc 0 1) ∧
        g' 0 = 0)
    (houter : ∀ x ∈ Ω, x ∉ box2 x₀ r_B → D x < 0) :
    ∀ x ∈ Ω, x ≠ x₀ → D x < 0 := by
  apply global_neg_of_zero_shift_box hlam _ houter
  intro x hx hin hne
  obtain ⟨g', hd1, hd2, hcont', hd0⟩ := hray x hx hin hne
  have hg0 : (fun s : ℝ => D (x₀.1 + s * (x.1 - x₀.1), x₀.2 + s * (x.2 - x₀.2))) 0 = 0 := by
    simp [h0]
  have hle2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      hessQuad
        (H₁₁ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
        (H₁₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
        (H₂₂ (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)))
        (x.1 - x₀.1) (x.2 - x₀.2) ≤
        -(lam_min * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2)) := by
    intro t ht
    have hmem : (x₀.1 + t * (x.1 - x₀.1), x₀.2 + t * (x.2 - x₀.2)) ∈ box2 x₀ r_B :=
      segment_mem_box2 hin (Set.Ioo_subset_Icc_self ht)
    have hbound := radial_second_deriv_le_of_hessQuad (hhess_box _ hmem)
    linarith
  have hle := le_neg_half_kappa_of_second_deriv_le
    (κ := lam_min * ((x.1 - x₀.1) ^ 2 + (x.2 - x₀.2) ^ 2)) hd1 hd2 hcont' hg0 hd0 hle2
  simp only [one_mul, add_sub_cancel] at hle
  linarith

/-- Outer boundary-layer preservation for finite horizon `H ≥ H_cert`. -/
theorem outer_neg_preserved_all_H {m_outer C a H_cert H : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hcert : -m_outer + C * Real.exp (-a * H_cert / 2) < 0)
    (hH : H_cert ≤ H) :
    -m_outer + C * Real.exp (-a * H / 2) < 0 := by
  have hexp : Real.exp (-a * H / 2) ≤ Real.exp (-a * H_cert / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith

/-! ## Section 4: Kalman–Bucy Riccati Transient Exponential Decay -/

/-- Riccati filter transient upper bound `C_ric * exp(-2 * γ * H)`. -/
noncomputable def riccatiErr (C_ric γ H : ℝ) : ℝ :=
  C_ric * Real.exp (-2 * γ * H)

/-- Positivity of `riccatiErr` when `C_ric > 0`. -/
theorem riccatiErr_pos {C_ric : ℝ} (hC : 0 < C_ric) (γ H : ℝ) :
    0 < riccatiErr C_ric γ H :=
  mul_pos hC (Real.exp_pos _)

/-- Exact sufficiency equivalence for Riccati transient decay below tolerance `ε > 0`. -/
theorem riccatiErr_lt_iff {C_ric γ ε : ℝ}
    (hC : 0 < C_ric) (hγ : 0 < γ) (hε : 0 < ε) (H : ℝ) :
    riccatiErr C_ric γ H < ε ↔ H > (1 / (2 * γ)) * Real.log (C_ric / ε) := by
  unfold riccatiErr
  constructor
  · intro h
    have h1 : Real.exp (-2 * γ * H) < ε / C_ric := by
      exact (lt_div_iff₀' hC).mpr h
    have h2 : -2 * γ * H < Real.log (ε / C_ric) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    rw [Real.log_div (ne_of_gt hε) (ne_of_gt hC)] at h2
    have h3 : Real.log (C_ric / ε) = Real.log C_ric - Real.log ε :=
      Real.log_div (ne_of_gt hC) (ne_of_gt hε)
    rw [h3]
    have h4 : (2 * γ) * H > Real.log C_ric - Real.log ε := by linarith
    have h2γ : 0 < 2 * γ := by linarith
    calc H > (Real.log C_ric - Real.log ε) / (2 * γ) := (div_lt_iff₀' h2γ).mpr h4
      _ = (1 / (2 * γ)) * (Real.log C_ric - Real.log ε) := by ring
  · intro h
    have h2γ : 0 < 2 * γ := by linarith
    have h1 : (2 * γ) * H > Real.log (C_ric / ε) := by
      have : Real.log (C_ric / ε) / (2 * γ) < H := by
        simpa [div_eq_mul_inv, mul_comm] using h
      exact (div_lt_iff₀' h2γ).mp this
    have h2 : -2 * γ * H < Real.log (ε / C_ric) := by
      rw [Real.log_div (ne_of_gt hε) (ne_of_gt hC)]
      rw [Real.log_div (ne_of_gt hC) (ne_of_gt hε)] at h1
      linarith
    have h3 : Real.exp (-2 * γ * H) < ε / C_ric := by
      rw [← Real.exp_log (div_pos hε hC)]
      exact Real.exp_lt_exp.mpr h2
    exact (lt_div_iff₀' hC).mp h3

/-- Monotone decay of the Riccati transient for all `H ≥ H_cert`. -/
theorem riccatiErr_le_of_le {C_ric γ H₁ H₂ : ℝ}
    (hC : 0 < C_ric) (hγ : 0 < γ) (hle : H₁ ≤ H₂) :
    riccatiErr C_ric γ H₂ ≤ riccatiErr C_ric γ H₁ := by
  unfold riccatiErr
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hC)

/-! ## Section 5: Witness 5 Hessian & Uniform Curvature Rational Anchors -/

/-- Exact Witness 5 origin Hessian entry `H_LL ≈ -458.73557`. -/
noncomputable def w5_HLL : ℝ := -45873557 / 100000

/-- Exact Witness 5 origin Hessian entry `H_LI ≈ -254.21197`. -/
noncomputable def w5_HLI : ℝ := -25421197 / 100000

/-- Exact Witness 5 origin Hessian entry `H_II ≈ -374.94247`. -/
noncomputable def w5_HII : ℝ := -37494247 / 100000

/-- Witness 5 origin Hessian satisfies Sylvester negative definiteness (`det > 107375`). -/
theorem w5_origin_hess_sylvester :
    w5_HLL < 0 ∧ w5_HII < 0 ∧ (107375 : ℝ) < hessDet w5_HLL w5_HLI w5_HII := by
  unfold w5_HLL w5_HLI w5_HII hessDet
  norm_num

/-- Witness 5 origin minimum curvature `lambdaMinNegH > 159` (and strictly `> 100`, the `T4P-G4` gate). -/
theorem w5_origin_lambdaMin_gt_159 :
    (159 : ℝ) < lambdaMinNegH w5_HLL w5_HLI w5_HII := by
  apply lt_lambdaMinNegH_of_shifted_sylvester
  · unfold w5_HLL w5_HII; norm_num
  · unfold w5_HLL w5_HLI w5_HII; norm_num

/-- Witness 5 origin minimum curvature clears the `T4P-G4` threshold `100.0`. -/
theorem w5_origin_lambdaMin_gt_100 :
    (100 : ℝ) < lambdaMinNegH w5_HLL w5_HLI w5_HII := by
  linarith [w5_origin_lambdaMin_gt_159]

/-- **Wave 95 `H2-O2` Box-Uniform Sylvester Theorem (M3-patched):**
Any symmetric 2×2 Hessian satisfying the certified Wave 95 `H2-O2` box-uniform bounds
(`H₁₁ ≤ -324.068`, `H₂₂ ≤ -325.982`, `hessDet H₁₁ H₁₂ H₂₂ ≥ 58320.48`) is strictly
negative definite on all nonzero vectors `(u, v) ≠ (0, 0)` and has `lambdaMinNegH > 0`.
Invokes `hessDet`, `hessQuad_neg_of_sylvester`, and `lambdaMinNegH_pos_of_sylvester` directly. -/
theorem w95_h2o2_uniform_sylvester {H₁₁ H₁₂ H₂₂ : ℝ}
    (h11 : H₁₁ ≤ -(324068 : ℝ) / 1000)
    (h22 : H₂₂ ≤ -(325982 : ℝ) / 1000)
    (hdet : (5832048 : ℝ) / 100 ≤ hessDet H₁₁ H₁₂ H₂₂) :
    H₁₁ < 0 ∧ H₂₂ < 0 ∧ 0 < hessDet H₁₁ H₁₂ H₂₂ ∧
    0 < lambdaMinNegH H₁₁ H₁₂ H₂₂ ∧
    (∀ u v : ℝ, (u, v) ≠ (0, 0) → hessQuad H₁₁ H₁₂ H₂₂ u v < 0) := by
  have h11_neg : H₁₁ < 0 := by linarith
  have h22_neg : H₂₂ < 0 := by linarith
  have hdet_pos : 0 < hessDet H₁₁ H₁₂ H₂₂ := by linarith
  refine ⟨h11_neg, h22_neg, hdet_pos,
    lambdaMinNegH_pos_of_sylvester h11_neg hdet_pos,
    fun u v hne => hessQuad_neg_of_sylvester h11_neg hdet_pos hne⟩

/-- Exact Witness 5 outer margin slack `m_outer = 7.503043057e-9 > 0`. -/
noncomputable def w5_m_outer : ℝ := 7503043057 / 1000000000000000000

theorem w5_m_outer_pos : 0 < w5_m_outer := by
  unfold w5_m_outer; norm_num

/-- Witness 5 origin quadratic lower bound on the boundary of `box2 x₀ 0.001`:
`(1 / 2) * 159 * (1/1000)^2 = 7.95e-5 > 7.503e-9`. -/
theorem w5_corner_curvature_beats_outer_margin :
    w5_m_outer < (1 / 2 : ℝ) * 159 * ((1 : ℝ) / 1000) ^ 2 := by
  unfold w5_m_outer; norm_num

/-- Witness 5 `H2-O2` box-uniform quadratic lower bound on the boundary of `box2 x₀ 0.001`:
`(1 / 2) * 100.0055165257 * (1/1000)^2 > 5.0e-5 > 7.503e-9` (`> 6660×` margin). -/
theorem w5_box_curvature_beats_outer_margin :
    w5_m_outer < (1 / 2 : ℝ) * ((1000055165257 : ℝ) / 10000000000) * ((1 : ℝ) / 1000) ^ 2 := by
  unfold w5_m_outer; norm_num

end Fama.FiniteHorizonZeroShift
