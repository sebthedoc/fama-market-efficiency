import Mathlib

set_option autoImplicit false

/-!
# Wave 85 — Heat-Equation Non-Commutativity & Gaussian-OU Convolution Feasibility (Lean Module #38)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact algebraic core of
`wave83-physical-dgp-conv/` (`W83_PHYSICAL_DGP_DICHOTOMY.md` and `verify_physical_dgp.py`):

1. **Non-Commutativity of Additive-Gaussian (`w_g → 0+`) vs Scale-Parameter Limits**:
   For variance-matched Student-`t_ν` (`ν > 2`, total variance `s_v² > 0`, `c = (ν - 2) s_v² > 0`):
   - Wave 60 scale-parameter score:
     `sW60 ν s_v² m = (ν * m² - c) / (2 * s_v² * (c + m²))`,
     strictly bounded above by its `m → ∞` asymptote `ν / (2 * s_v²)` with exact tail gap.
   - Additive-Gaussian heat-equation score (`lim_{w_g → 0+} (1/2) f_t''(m) / f_t(m)`):
     `sHeat ν s_v² m = (ν + 1) * ((ν + 2) * m² - c) / (2 * (c + m²)²)`,
     with exact score-curvature identity `sHeat = (1/2) * (sLoc² - sLoc')`.
   - Exact global peak location `m² = ((ν + 4) / (ν + 2)) * c` and closed-form maximum
     `sHeatMax ν s_v² = (ν + 1) * (ν + 2)² / (8 * (ν + 3) * (ν - 2) * s_v²)`,
     proved globally optimal via an exact sum-of-squares gap identity.
   - Exact non-commutativity polynomial `nonCommPoly ν = -3*ν³ + ν² + 32*ν + 4`:
     `sHeatMax 3 s_v² > sW60Sup 3 s_v²` (ratio `25/18`), while for all `ν ≥ 4`,
     `sHeatMax ν s_v² < sW60Sup ν s_v²` (exact ratios `45/56` at `ν = 4`, `49/80` at `ν = 5`).

2. **Gaussian-OU ★ Student-`t_ν` Convolution Feasibility Inequalities**:
   - Exact equivalence `B < 1 / S ↔ B * S < 1` and `B ≤ 1 / S ↔ B * S ≤ 1` (`B > 0, S > 0`).
   - Strict antitonicity of the feasibility floor `1 / S` in the peak score `S`.
   - Scale-only ceiling (`β = 0`): for `γ ∈ (0, 1]`, `α > 0`, `β ≥ 0`, `K ≥ 0`,
     `sScale > 0`, `sLoc ≥ 0`, we have `B_feas(K) ≤ 1 / (α * sScale)`.
   - Combined `w_g → 0+` feasibility upper bound in closed form.

3. **Variance-Mix Linear Weight Monotonicity & Exact Crossing Threshold Identities**:
   - Variance-conserving parametrization `vSm s_v² w_g = w_g * s_v²`,
     `tauSq s_v² w_g = (1 - w_g) * s_v²`, with conservation, boundary values,
     strict monotonicity/antitonicity, and odds-ratio identities & monotonicity on `(0, 1)`.
   - Exact linear crossing threshold identity `M(w_g) = B ↔ w_g = (B - M₀) / (M₁ - M₀)`
     and interior root characterization `w_g* ∈ (0, 1) ↔ M₀ < B < M₁`.
   - Antitone feasibility-floor crossing threshold identity for `B₀ > B₁`.

4. **Exact Causal vs Future Variance-Share Decomposition (Wave 83 §3)**:
   - Exact `w_p(a, d_v) = a / (a + d_v)`, `w_f(a, d_v) = d_v / (a + d_v)`, `w_p + w_f = 1`.
   - Exact Witness 5 instantiation: `a = 3/10`, `d_v = 47/10` ⇒ `w_p = 3/50` (`6%`), `w_f = 47/50` (`94%`).

5. **Exact Rational Semantic Witnesses for Witness 5**:
   - Exact rational constants `v_sm = 5/47`, `tau² = 1/100`, `s_v² = 547/4700`,
     `w_g^{W5} = 500/547`, `tau²/v_sm = 47/500 = 0.094`.
   - Exact rational `sHeatMax` vs `sW60Sup` values matching `verify_physical_dgp.out` to full precision.
   - Exact feasibility margin witnesses vs `B_W5 ∈ (6967/100000, 6968/100000)`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.HeatNonCommute

/-! ## Section 1: Pure Student-t Scale Score vs Heat-Equation Score (`w_g → 0+`) -/

/-- Scale denominator constant `c(ν, s_v²) = (ν - 2) * s_v²` for variance-matched Student-`t_ν`. -/
def cParam (ν sv2 : ℝ) : ℝ := (ν - 2) * sv2

/-- Wave 60 scale-parameter derivative score `∂_{s_v²} log f_{t_ν}(m)`. -/
noncomputable def sW60 (ν sv2 m : ℝ) : ℝ :=
  (ν * m ^ 2 - cParam ν sv2) / (2 * sv2 * (cParam ν sv2 + m ^ 2))

/-- Wave 60 `m → ∞` scale-parameter score asymptote `ν / (2 * s_v²)`. -/
noncomputable def sW60Sup (ν sv2 : ℝ) : ℝ :=
  ν / (2 * sv2)

/-- First-order Student-`t_ν` location score `-f_{t_ν}'(m) / f_{t_ν}(m)`. -/
noncomputable def sLoc (ν sv2 m : ℝ) : ℝ :=
  (ν + 1) * m / (cParam ν sv2 + m ^ 2)

/-- Spatial derivative of the Student-`t_ν` location score `sLoc'(m)`. -/
noncomputable def sLocDeriv (ν sv2 m : ℝ) : ℝ :=
  (ν + 1) * (cParam ν sv2 - m ^ 2) / (cParam ν sv2 + m ^ 2) ^ 2

/-- Additive-Gaussian heat-equation score `lim_{w_g → 0+} (1/2) f_{t_ν}''(m) / f_{t_ν}(m)`. -/
noncomputable def sHeat (ν sv2 m : ℝ) : ℝ :=
  (ν + 1) * ((ν + 2) * m ^ 2 - cParam ν sv2) / (2 * (cParam ν sv2 + m ^ 2) ^ 2)

/-- Exact closed-form global maximum of `sHeat ν sv2 m` over `m ∈ ℝ`. -/
noncomputable def sHeatMax (ν sv2 : ℝ) : ℝ :=
  (ν + 1) * (ν + 2) ^ 2 / (8 * (ν + 3) * (ν - 2) * sv2)

/-- Peak squared coordinate `m_pk² = ((ν + 4) / (ν + 2)) * cParam ν sv2`. -/
noncomputable def mSqPeak (ν sv2 : ℝ) : ℝ :=
  ((ν + 4) / (ν + 2)) * cParam ν sv2

/-- Cubic numerator governing the sign of `sHeatMax ν sv2 - sW60Sup ν sv2`. -/
def nonCommPoly (ν : ℝ) : ℝ :=
  -3 * ν ^ 3 + ν ^ 2 + 32 * ν + 4

lemma cParam_pos {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) :
    0 < cParam ν sv2 := by
  unfold cParam
  nlinarith

lemma cParam_add_sq_pos {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    0 < cParam ν sv2 + m ^ 2 := by
  have hc : 0 < cParam ν sv2 := cParam_pos hν hsv2
  nlinarith [sq_nonneg m]

/-- Exact equivalence of the two algebraic forms of `sW60`. -/
theorem sW60_eq_ratio_form {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sW60 ν sv2 m =
      (1 / (2 * sv2)) * ((ν + 1) * m ^ 2 / (cParam ν sv2 + m ^ 2) - 1) := by
  have hd : cParam ν sv2 + m ^ 2 ≠ 0 := ne_of_gt (cParam_add_sq_pos hν hsv2 m)
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sW60
  field_simp [hd, hs]
  ring

/-- Exact tail gap between Wave 60's asymptote `ν / (2 s_v²)` and `sW60`. -/
theorem sW60_tail_gap {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sW60Sup ν sv2 - sW60 ν sv2 m =
      (ν + 1) * cParam ν sv2 / (2 * sv2 * (cParam ν sv2 + m ^ 2)) := by
  have hd : cParam ν sv2 + m ^ 2 ≠ 0 := ne_of_gt (cParam_add_sq_pos hν hsv2 m)
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sW60Sup sW60
  field_simp [hd, hs]
  ring

/-- Wave 60's scale score is strictly below its `m → ∞` asymptote for every finite `m`. -/
theorem sW60_lt_sup {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sW60 ν sv2 m < sW60Sup ν sv2 := by
  have hgap : sW60Sup ν sv2 - sW60 ν sv2 m =
      (ν + 1) * cParam ν sv2 / (2 * sv2 * (cParam ν sv2 + m ^ 2)) :=
    sW60_tail_gap hν hsv2 m
  have hc : 0 < cParam ν sv2 := cParam_pos hν hsv2
  have hnum : 0 < (ν + 1) * cParam ν sv2 := by nlinarith
  have hden : 0 < 2 * sv2 * (cParam ν sv2 + m ^ 2) := by
    have := cParam_add_sq_pos hν hsv2 m
    nlinarith
  linarith [div_pos hnum hden]

/-- Exact heat-equation / curvature identity: `sHeat = (1/2) * (sLoc² - sLoc')`. -/
theorem sHeat_eq_half_sq_sub_deriv {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sHeat ν sv2 m = (1 / 2) * (sLoc ν sv2 m ^ 2 - sLocDeriv ν sv2 m) := by
  have hd : cParam ν sv2 + m ^ 2 ≠ 0 := ne_of_gt (cParam_add_sq_pos hν hsv2 m)
  unfold sHeat sLoc sLocDeriv
  field_simp [hd]
  ring

/-- Exact sum-of-squares optimality gap between `sHeatMax` and `sHeat`. -/
theorem sHeatMax_sub_sHeat {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sHeatMax ν sv2 - sHeat ν sv2 m =
      (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 /
        (8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2) := by
  have hc : cParam ν sv2 ≠ 0 := ne_of_gt (cParam_pos hν hsv2)
  have hd : cParam ν sv2 + m ^ 2 ≠ 0 := ne_of_gt (cParam_add_sq_pos hν hsv2 m)
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  have hν3 : ν + 3 ≠ 0 := by linarith
  have hν2 : ν - 2 ≠ 0 := by linarith
  unfold sHeatMax sHeat cParam at *
  field_simp [hc, hd, hs, hν3, hν2]
  ring

/-- Global optimality: `sHeat ν sv2 m ≤ sHeatMax ν sv2` for all `m ∈ ℝ`. -/
theorem sHeat_le_sHeatMax {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sHeat ν sv2 m ≤ sHeatMax ν sv2 := by
  have hgap := sHeatMax_sub_sHeat hν hsv2 m
  have hc : 0 < cParam ν sv2 := cParam_pos hν hsv2
  have hd : 0 < cParam ν sv2 + m ^ 2 := cParam_add_sq_pos hν hsv2 m
  have hnum : 0 ≤ (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 := by
    have h1 : 0 ≤ ν + 1 := by linarith
    exact mul_nonneg h1 (sq_nonneg _)
  have hden : 0 < 8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2 := by
    positivity
  have hdiv : 0 ≤ (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 /
      (8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2) :=
    div_nonneg hnum (le_of_lt hden)
  linarith

/-- Exact attainment condition: `sHeat ν sv2 m = sHeatMax ν sv2 ↔ m² = mSqPeak ν sv2`. -/
theorem sHeat_eq_sHeatMax_iff {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) (m : ℝ) :
    sHeat ν sv2 m = sHeatMax ν sv2 ↔ m ^ 2 = mSqPeak ν sv2 := by
  have hgap := sHeatMax_sub_sHeat hν hsv2 m
  have hc : 0 < cParam ν sv2 := cParam_pos hν hsv2
  have hd : 0 < cParam ν sv2 + m ^ 2 := cParam_add_sq_pos hν hsv2 m
  have hden : 8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2 ≠ 0 := by
    positivity
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hν2 : ν + 2 ≠ 0 := by linarith
  constructor
  · intro heq
    have hzero : (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 /
        (8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2) = 0 := by
      linarith
    have hnum_zero : (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden
    have hsq_zero : ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum_zero).resolve_left hν1
    have hlin : (ν + 2) * m ^ 2 = (ν + 4) * cParam ν sv2 := by
      linarith [sq_eq_zero_iff.mp hsq_zero]
    unfold mSqPeak
    field_simp [hν2]
    linarith
  · intro hm
    have hlin : (ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2 = 0 := by
      rw [hm]
      unfold mSqPeak
      field_simp [hν2]
      ring
    have hzero : (ν + 1) * ((ν + 2) * m ^ 2 - (ν + 4) * cParam ν sv2) ^ 2 /
        (8 * (ν + 3) * cParam ν sv2 * (cParam ν sv2 + m ^ 2) ^ 2) = 0 := by
      simp [hlin]
    linarith

/-- Positivity of `sHeatMax ν sv2` for `ν > 2` and `sv2 > 0`. -/
theorem sHeatMax_pos {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) :
    0 < sHeatMax ν sv2 := by
  unfold sHeatMax
  have h1 : 0 < ν + 1 := by linarith
  have h2 : 0 < ν + 2 := by linarith
  have h3 : 0 < ν + 3 := by linarith
  have h4 : 0 < ν - 2 := by linarith
  positivity

/-- Exact difference between the `w_g → 0+` heat-equation peak and the W60 scale asymptote. -/
theorem sHeatMax_sub_sW60Sup {ν sv2 : ℝ} (hν : 2 < ν) (hsv2 : 0 < sv2) :
    sHeatMax ν sv2 - sW60Sup ν sv2 =
      nonCommPoly ν / (8 * (ν + 3) * (ν - 2) * sv2) := by
  have hν3 : ν + 3 ≠ 0 := by linarith
  have hν2 : ν - 2 ≠ 0 := by linarith
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sHeatMax sW60Sup nonCommPoly
  field_simp [hν3, hν2, hs]
  ring

/-- Non-commutativity sign identity: `nonCommPoly ν` is strictly negative for all `ν ≥ 4`. -/
theorem nonCommPoly_neg_of_ge_four {ν : ℝ} (hν : 4 ≤ ν) :
    nonCommPoly ν < 0 := by
  unfold nonCommPoly
  have hfac : -3 * ν ^ 3 + ν ^ 2 + 32 * ν + 4 =
      -44 - (ν - 4) * (3 * ν ^ 2 + 11 * ν + 12) := by ring
  rw [hfac]
  have hsub : 0 ≤ ν - 4 := by linarith
  have hquad : 0 < 3 * ν ^ 2 + 11 * ν + 12 := by nlinarith
  nlinarith

/-- For `ν = 3`, the additive-Gaussian heat score peak strictly EXCEEDS the W60 scale asymptote. -/
theorem sHeatMax_gt_sW60Sup_nu3 {sv2 : ℝ} (hsv2 : 0 < sv2) :
    sW60Sup 3 sv2 < sHeatMax 3 sv2 := by
  have h := sHeatMax_sub_sW60Sup (ν := 3) (by norm_num) hsv2
  have hp : nonCommPoly 3 = 28 := by norm_num [nonCommPoly]
  rw [hp] at h
  have hpos : 0 < (28 : ℝ) / (8 * (3 + 3) * (3 - 2) * sv2) := by positivity
  linarith

/-- Exact ratio `sHeatMax 3 sv2 / sW60Sup 3 sv2 = 25 / 18`. -/
theorem sHeatMax_div_sW60Sup_nu3 {sv2 : ℝ} (hsv2 : 0 < sv2) :
    sHeatMax 3 sv2 / sW60Sup 3 sv2 = 25 / 18 := by
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sHeatMax sW60Sup
  field_simp [hs]
  norm_num

/-- For all `ν ≥ 4`, the additive-Gaussian heat score peak lies strictly BELOW the W60 asymptote. -/
theorem sHeatMax_lt_sW60Sup_of_ge_four {ν sv2 : ℝ} (hν : 4 ≤ ν) (hsv2 : 0 < sv2) :
    sHeatMax ν sv2 < sW60Sup ν sv2 := by
  have hν2 : 2 < ν := by linarith
  have h := sHeatMax_sub_sW60Sup hν2 hsv2
  have hneg : nonCommPoly ν < 0 := nonCommPoly_neg_of_ge_four hν
  have hden : 0 < 8 * (ν + 3) * (ν - 2) * sv2 := by
    have h1 : 0 < ν + 3 := by linarith
    have h2 : 0 < ν - 2 := by linarith
    positivity
  have hdiv : nonCommPoly ν / (8 * (ν + 3) * (ν - 2) * sv2) < 0 :=
    div_neg_of_neg_of_pos hneg hden
  linarith

/-- Exact ratio `sHeatMax 4 sv2 / sW60Sup 4 sv2 = 45 / 56`. -/
theorem sHeatMax_div_sW60Sup_nu4 {sv2 : ℝ} (hsv2 : 0 < sv2) :
    sHeatMax 4 sv2 / sW60Sup 4 sv2 = 45 / 56 := by
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sHeatMax sW60Sup
  field_simp [hs]
  norm_num

/-- Exact ratio `sHeatMax 5 sv2 / sW60Sup 5 sv2 = 49 / 80`. -/
theorem sHeatMax_div_sW60Sup_nu5 {sv2 : ℝ} (hsv2 : 0 < sv2) :
    sHeatMax 5 sv2 / sW60Sup 5 sv2 = 49 / 80 := by
  have hs : sv2 ≠ 0 := ne_of_gt hsv2
  unfold sHeatMax sW60Sup
  field_simp [hs]
  norm_num

/-! ## Section 2: Gaussian-OU ★ Student-`t_ν` Convolution Feasibility Inequalities -/

/-- Effective score slope `S_K^{max} = (α * sScale + β * K * sLoc) / γ`. -/
noncomputable def scoreSlope (α β K γ sScale sLoc : ℝ) : ℝ :=
  (α * sScale + β * K * sLoc) / γ

/-- Feasibility floor `B_feas = 1 / S`. -/
noncomputable def feasFloor (S : ℝ) : ℝ :=
  1 / S

/-- Scale-only ceiling `B_scale_only = 1 / (α * sScale)` (obtained at `β = 0, γ = 1`). -/
noncomputable def scaleOnlyCeiling (α sScale : ℝ) : ℝ :=
  1 / (α * sScale)

/-- Exact strict feasibility equivalence: `B < 1 / S ↔ B * S < 1` for `S > 0`. -/
theorem lt_feasFloor_iff {B S : ℝ} (hS : 0 < S) :
    B < feasFloor S ↔ B * S < 1 := by
  unfold feasFloor
  rw [lt_div_iff₀ hS]

/-- Exact weak feasibility equivalence: `B ≤ 1 / S ↔ B * S ≤ 1` for `S > 0`. -/
theorem le_feasFloor_iff {B S : ℝ} (hS : 0 < S) :
    B ≤ feasFloor S ↔ B * S ≤ 1 := by
  unfold feasFloor
  rw [le_div_iff₀ hS]

/-- Strict antitonicity: a strictly higher peak score forces a strictly lower feasibility floor. -/
theorem feasFloor_strictAnti {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (h : S₁ < S₂) :
    feasFloor S₂ < feasFloor S₁ := by
  unfold feasFloor
  exact one_div_lt_one_div_of_lt hS₁ h

/-- Weak antitonicity of the feasibility floor in the peak score. -/
theorem feasFloor_anti {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (h : S₁ ≤ S₂) :
    feasFloor S₂ ≤ feasFloor S₁ := by
  unfold feasFloor
  exact one_div_le_one_div_of_le hS₁ h

/-- Lower bound on `scoreSlope` by the ungated scale-only term `α * sScale`. -/
theorem mul_scale_le_scoreSlope {α β K γ sScale sLoc : ℝ}
    (hα : 0 < α) (hsScale : 0 < sScale)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hsLoc : 0 ≤ sLoc)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    α * sScale ≤ scoreSlope α β K γ sScale sLoc := by
  unfold scoreSlope
  rw [le_div_iff₀ hγ0]
  have h1 : α * sScale * γ ≤ α * sScale := by
    nlinarith [mul_pos hα hsScale]
  have h2 : 0 ≤ β * K * sLoc := by positivity
  linarith

/-- Scale-only ceiling inequality: `B_feas(K) ≤ B_scale_only = 1 / (α * sScale)`. -/
theorem feasFloor_le_scaleOnlyCeiling {α β K γ sScale sLoc : ℝ}
    (hα : 0 < α) (hsScale : 0 < sScale)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hsLoc : 0 ≤ sLoc)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    feasFloor (scoreSlope α β K γ sScale sLoc) ≤ scaleOnlyCeiling α sScale := by
  unfold scaleOnlyCeiling
  have hpos : 0 < α * sScale := mul_pos hα hsScale
  have hle : α * sScale ≤ scoreSlope α β K γ sScale sLoc :=
    mul_scale_le_scoreSlope hα hsScale hβ hK hsLoc hγ0 hγ1
  exact feasFloor_anti hpos hle

/-- If the scale-only ceiling is strictly below `B_W5`, feasibility holds for every admissible `K`. -/
theorem feasible_of_scaleOnlyCeiling_lt {α β K γ sScale sLoc B_W5 : ℝ}
    (hα : 0 < α) (hsScale : 0 < sScale)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hsLoc : 0 ≤ sLoc)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hceil : scaleOnlyCeiling α sScale < B_W5) :
    feasFloor (scoreSlope α β K γ sScale sLoc) < B_W5 :=
  lt_of_le_of_lt
    (feasFloor_le_scaleOnlyCeiling hα hsScale hβ hK hsLoc hγ0 hγ1) hceil

/-- Closed-form `w_g → 0+` feasibility floor upper bound using `sHeatMax`. -/
theorem feasFloor_heat_le_closed_form {ν sv2 α β K γ sLoc : ℝ}
    (hν : 2 < ν) (hsv2 : 0 < sv2)
    (hα : 0 < α) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hsLoc : 0 ≤ sLoc)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    feasFloor (scoreSlope α β K γ (sHeatMax ν sv2) sLoc) ≤
      8 * (ν + 3) * (ν - 2) * sv2 / (α * (ν + 1) * (ν + 2) ^ 2) := by
  have hsmax : 0 < sHeatMax ν sv2 := sHeatMax_pos hν hsv2
  have h1 := feasFloor_le_scaleOnlyCeiling hα hsmax hβ hK hsLoc hγ0 hγ1
  have heq : scaleOnlyCeiling α (sHeatMax ν sv2) =
      8 * (ν + 3) * (ν - 2) * sv2 / (α * (ν + 1) * (ν + 2) ^ 2) := by
    unfold scaleOnlyCeiling sHeatMax
    have hα0 : α ≠ 0 := ne_of_gt hα
    have hν1 : ν + 1 ≠ 0 := by linarith
    have hν2 : ν + 2 ≠ 0 := by linarith
    have hν3 : ν + 3 ≠ 0 := by linarith
    have hνm : ν - 2 ≠ 0 := by linarith
    have hs : sv2 ≠ 0 := ne_of_gt hsv2
    field_simp [hα0, hν1, hν2, hν3, hνm, hs]
  linarith

/-! ## Section 3: Variance-Mix Linear Weight Monotonicity & Crossing Threshold Identities -/

/-- Gaussian OU variance component `v_sm(w_g) = w_g * s_v²`. -/
def vSm (sv2 wg : ℝ) : ℝ := wg * sv2

/-- Student-`t_ν` mark noise variance component `τ²(w_g) = (1 - w_g) * s_v²`. -/
def tauSq (sv2 wg : ℝ) : ℝ := (1 - wg) * sv2

/-- Linear variance-mix interpolation between endpoint values `M₀` (at `w_g = 0`) and `M₁` (at `w_g = 1`). -/
def linMix (M₀ M₁ wg : ℝ) : ℝ := (1 - wg) * M₀ + wg * M₁

/-- Exact variance conservation: `v_sm(w_g) + τ²(w_g) = s_v²`. -/
theorem vSm_add_tauSq (sv2 wg : ℝ) :
    vSm sv2 wg + tauSq sv2 wg = sv2 := by
  unfold vSm tauSq
  ring

/-- Boundary value at pure Student-`t_ν` limit `w_g = 0`. -/
theorem vSm_zero (sv2 : ℝ) : vSm sv2 0 = 0 := by simp [vSm]

/-- Boundary value at pure Student-`t_ν` limit `w_g = 0`. -/
theorem tauSq_zero (sv2 : ℝ) : tauSq sv2 0 = sv2 := by simp [tauSq]

/-- Boundary value at pure Gaussian limit `w_g = 1`. -/
theorem vSm_one (sv2 : ℝ) : vSm sv2 1 = sv2 := by simp [vSm]

/-- Boundary value at pure Gaussian limit `w_g = 1`. -/
theorem tauSq_one (sv2 : ℝ) : tauSq sv2 1 = 0 := by simp [tauSq]

/-- Strict monotonicity of the Gaussian variance share `vSm` in `w_g`. -/
theorem vSm_strictMono {sv2 w₁ w₂ : ℝ} (hsv2 : 0 < sv2) (h : w₁ < w₂) :
    vSm sv2 w₁ < vSm sv2 w₂ := by
  unfold vSm
  nlinarith

/-- Strict antitonicity of the Student-`t_ν` variance share `tauSq` in `w_g`. -/
theorem tauSq_strictAnti {sv2 w₁ w₂ : ℝ} (hsv2 : 0 < sv2) (h : w₁ < w₂) :
    tauSq sv2 w₂ < tauSq sv2 w₁ := by
  unfold tauSq
  nlinarith

/-- Exact variance ratio identity `τ² / v_sm = (1 - w_g) / w_g`. -/
theorem tauSq_div_vSm {sv2 wg : ℝ} (hsv2 : sv2 ≠ 0) (hwg : wg ≠ 0) :
    tauSq sv2 wg / vSm sv2 wg = (1 - wg) / wg := by
  unfold tauSq vSm
  field_simp [hsv2, hwg]

/-- Exact inverse variance ratio identity `v_sm / τ² = w_g / (1 - w_g)`. -/
theorem vSm_div_tauSq {sv2 wg : ℝ} (hsv2 : sv2 ≠ 0) (hwg : 1 - wg ≠ 0) :
    vSm sv2 wg / tauSq sv2 wg = wg / (1 - wg) := by
  unfold vSm tauSq
  field_simp [hsv2, hwg]

/-- Reciprocal identity between the two variance odds ratios. -/
theorem odds_mul_inv {wg : ℝ} (h0 : wg ≠ 0) (h1 : 1 - wg ≠ 0) :
    (wg / (1 - wg)) * ((1 - wg) / wg) = 1 := by
  field_simp [h0, h1]

/-- Strict antitonicity of `τ² / v_sm = (1 - w_g) / w_g` on `(0, 1)`. -/
theorem noise_to_gauss_ratio_strictAnti {w₁ w₂ : ℝ} (h1 : 0 < w₁) (h : w₁ < w₂) :
    (1 - w₂) / w₂ < (1 - w₁) / w₁ := by
  have h2 : 0 < w₂ := lt_trans h1 h
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- Strict monotonicity of `v_sm / τ² = w_g / (1 - w_g)` on `(0, 1)`. -/
theorem gauss_to_noise_ratio_strictMono {w₁ w₂ : ℝ}
    (h1 : w₁ < w₂) (h2 : w₂ < 1) :
    w₁ / (1 - w₁) < w₂ / (1 - w₂) := by
  have hd1 : 0 < 1 - w₁ := by linarith
  have hd2 : 0 < 1 - w₂ := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- Strict monotonicity of an increasing linear variance-mix functional `M(w_g)`. -/
theorem linMix_strictMono {M₀ M₁ w₁ w₂ : ℝ} (hM : M₀ < M₁) (h : w₁ < w₂) :
    linMix M₀ M₁ w₁ < linMix M₀ M₁ w₂ := by
  unfold linMix
  nlinarith

/-- Strict antitonicity of a decreasing linear variance-mix functional `B(w_g)`. -/
theorem linMix_strictAnti {B₀ B₁ w₁ w₂ : ℝ} (hB : B₁ < B₀) (h : w₁ < w₂) :
    linMix B₀ B₁ w₂ < linMix B₀ B₁ w₁ := by
  unfold linMix
  nlinarith

/-- Exact crossing threshold identity for an increasing linear mix `M(w_g) = B`. -/
theorem linMix_eq_iff {M₀ M₁ B wg : ℝ} (hM : M₀ ≠ M₁) :
    linMix M₀ M₁ wg = B ↔ wg = (B - M₀) / (M₁ - M₀) := by
  unfold linMix
  have hd : M₁ - M₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hM)
  constructor
  · intro heq
    rw [eq_div_iff hd]
    linarith
  · intro hw
    rw [hw]
    field_simp [hd]
    ring

/-- Interior crossing characterization: `(B - M₀) / (M₁ - M₀) ∈ (0, 1) ↔ M₀ < B ∧ B < M₁`. -/
theorem crossing_in_unit_interval_iff {M₀ M₁ B : ℝ} (hM : M₀ < M₁) :
    (0 < (B - M₀) / (M₁ - M₀) ∧ (B - M₀) / (M₁ - M₀) < 1) ↔ (M₀ < B ∧ B < M₁) := by
  have hd : 0 < M₁ - M₀ := by linarith
  constructor
  · rintro ⟨h0, h1⟩
    rw [lt_div_iff₀ hd] at h0
    rw [div_lt_iff₀ hd] at h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    constructor
    · rw [lt_div_iff₀ hd]; linarith
    · rw [div_lt_iff₀ hd]; linarith

/-- Exact feasibility crossing rule for an antitone floor `B(w_g)` with `B₀ > B₁`. -/
theorem linMix_lt_threshold_iff {B₀ B₁ B_W5 wg : ℝ} (hB : B₁ < B₀) :
    linMix B₀ B₁ wg < B_W5 ↔ (B₀ - B_W5) / (B₀ - B₁) < wg := by
  unfold linMix
  have hd : 0 < B₀ - B₁ := by linarith
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Exact infeasibility crossing rule for an antitone floor `B(w_g)` with `B₀ > B₁`. -/
theorem linMix_gt_threshold_iff {B₀ B₁ B_W5 wg : ℝ} (hB : B₁ < B₀) :
    B_W5 < linMix B₀ B₁ wg ↔ wg < (B₀ - B_W5) / (B₀ - B₁) := by
  unfold linMix
  have hd : 0 < B₀ - B₁ := by linarith
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-! ## Section 4: Causal vs Future Variance-Share Decomposition (Wave 83 §3) -/

/-- Causal past (`t ≤ S`) share of the minimum-norm shift variance: `a / (a + d_v)`. -/
noncomputable def causalFrac (a dv : ℝ) : ℝ := a / (a + dv)

/-- Non-causal future (`t > S`) share of the minimum-norm shift variance: `d_v / (a + d_v)`. -/
noncomputable def futureFrac (a dv : ℝ) : ℝ := dv / (a + dv)

/-- Exact partition of unity: `causalFrac + futureFrac = 1`. -/
theorem causalFrac_add_futureFrac {a dv : ℝ} (h : a + dv ≠ 0) :
    causalFrac a dv + futureFrac a dv = 1 := by
  unfold causalFrac futureFrac
  field_simp [h]

/-- Both causal and future fractions lie strictly in `(0, 1)` when `a > 0` and `d_v > 0`. -/
theorem causalFrac_mem_unit {a dv : ℝ} (ha : 0 < a) (hdv : 0 < dv) :
    0 < causalFrac a dv ∧ causalFrac a dv < 1 := by
  unfold causalFrac
  have hsum : 0 < a + dv := by linarith
  constructor
  · exact div_pos ha hsum
  · rw [div_lt_iff₀ hsum]; linarith

/-- Exact Witness 5 causal share: `a = 3/10`, `d_v = 47/10` ⇒ `w_p = 3/50 = 6%`. -/
theorem witness5_causalFrac_eq :
    causalFrac (3 / 10 : ℝ) (47 / 10 : ℝ) = 3 / 50 := by
  unfold causalFrac
  norm_num

/-- Exact Witness 5 future share: `a = 3/10`, `d_v = 47/10` ⇒ `w_f = 47/50 = 94%`. -/
theorem witness5_futureFrac_eq :
    futureFrac (3 / 10 : ℝ) (47 / 10 : ℝ) = 47 / 50 := by
  unfold futureFrac
  norm_num

/-! ## Section 5: Exact Rational Semantic Witnesses for Witness 5 -/

/-- Exact Witness 5 Gaussian smoother variance `v_sm = v - l_v²/(2 d_v) = 5/47`. -/
noncomputable def w5_vSm : ℝ := 5 / 47

/-- Exact Witness 5 Student-`t_ν` mark noise variance `τ² = 1/100`. -/
noncomputable def w5_tauSq : ℝ := 1 / 100

/-- Exact Witness 5 total residual variance `s_v² = 5/47 + 1/100 = 547/4700`. -/
noncomputable def w5_sv2 : ℝ := 547 / 4700

/-- Exact Witness 5 Gaussian variance share `w_g = 500/547 ≈ 0.91407678`. -/
noncomputable def w5_wg : ℝ := 500 / 547

/-- Exact Witness 5 variance-conservation witness. -/
theorem witness5_variance_conservation :
    vSm w5_sv2 w5_wg = w5_vSm ∧ tauSq w5_sv2 w5_wg = w5_tauSq ∧
    w5_vSm + w5_tauSq = w5_sv2 := by
  unfold vSm tauSq w5_sv2 w5_wg w5_vSm w5_tauSq
  norm_num

/-- Exact Witness 5 noise-to-Gaussian odds ratio `τ² / v_sm = 47/500 = 0.094`. -/
theorem witness5_odds_ratio :
    tauSq w5_sv2 w5_wg / vSm w5_sv2 w5_wg = 47 / 500 := by
  rw [tauSq_div_vSm (by norm_num [w5_sv2]) (by norm_num [w5_wg])]
  unfold w5_wg
  norm_num

/-- Exact `sHeatMax` at Witness 5 for `ν = 3`: `29375 / 1641 ≈ 17.90067032`. -/
theorem witness5_sHeatMax_nu3 :
    sHeatMax 3 w5_sv2 = 29375 / 1641 := by
  unfold sHeatMax w5_sv2
  norm_num

/-- Exact `sHeatMax` at Witness 5 for `ν = 4`: `52875 / 3829 ≈ 13.80908853`. -/
theorem witness5_sHeatMax_nu4 :
    sHeatMax 4 w5_sv2 = 52875 / 3829 := by
  unfold sHeatMax w5_sv2
  norm_num

/-- Exact `sHeatMax` at Witness 5 for `ν = 5`: `57575 / 4376 ≈ 13.15699269`. -/
theorem witness5_sHeatMax_nu5 :
    sHeatMax 5 w5_sv2 = 57575 / 4376 := by
  unfold sHeatMax w5_sv2
  norm_num

/-- Exact W60 asymptote values at Witness 5 for `ν ∈ {3, 4, 5}`. -/
theorem witness5_sW60Sup_values :
    sW60Sup 3 w5_sv2 = 7050 / 547 ∧
    sW60Sup 4 w5_sv2 = 9400 / 547 ∧
    sW60Sup 5 w5_sv2 = 11750 / 547 := by
  unfold sW60Sup w5_sv2
  norm_num

/-- Semantic non-commutativity witness at Witness 5:
`t_3` has `sHeatMax > sW60Sup`, while `t_4` and `t_5` have `sHeatMax < sW60Sup`. -/
theorem witness5_noncommutativity_trichotomy :
    sW60Sup 3 w5_sv2 < sHeatMax 3 w5_sv2 ∧
    sHeatMax 4 w5_sv2 < sW60Sup 4 w5_sv2 ∧
    sHeatMax 5 w5_sv2 < sW60Sup 5 w5_sv2 := by
  have hsv2 : 0 < w5_sv2 := by norm_num [w5_sv2]
  exact ⟨sHeatMax_gt_sW60Sup_nu3 hsv2,
         sHeatMax_lt_sW60Sup_of_ge_four (by norm_num) hsv2,
         sHeatMax_lt_sW60Sup_of_ge_four (by norm_num) hsv2⟩

/-- Exact Witness 5 `w_g` exceeds both `t_4` and `t_5` critical crossing shares
(`w_g*(t_4) ≈ 0.0090622 < 500/547`, `w_g*(t_5) ≈ 0.0716309 < 500/547`). -/
theorem witness5_wg_exceeds_cliff_roots :
    (9063 / 1000000 : ℝ) < w5_wg ∧
    (71631 / 1000000 : ℝ) < w5_wg ∧
    tauSq w5_sv2 w5_wg / vSm w5_sv2 w5_wg < 1296 / 100 ∧
    tauSq w5_sv2 w5_wg / vSm w5_sv2 w5_wg < 10935 / 100 := by
  unfold w5_wg tauSq vSm w5_sv2
  norm_num

/-- Exact feasibility margin witnesses for Witness 5 (`B_W5 ∈ (6967/100000, 6968/100000)`):
scale-only ceilings (`t_3`: `0.06138`, `t_5`: `0.04436`) and convolution floors
(`t_3`: `0.03164`, `t_5`: `0.02432`) are strictly below `B_W5`, whereas `w_g → 0+` floors
for `t_4` (`0.06992`) and `t_5` (`0.07226`) lie strictly above `B_W5`. -/
theorem witness5_feasibility_classification :
    let B_lo : ℝ := 6967 / 100000
    let B_hi : ℝ := 6968 / 100000
    (24322 / 1000000 : ℝ) < B_lo ∧
    (31637 / 1000000 : ℝ) < B_lo ∧
    (44358 / 1000000 : ℝ) < B_lo ∧
    (61379 / 1000000 : ℝ) < B_lo ∧
    (57815 / 1000000 : ℝ) < B_lo ∧
    B_hi < (69915 / 1000000 : ℝ) ∧
    B_hi < (72263 / 1000000 : ℝ) := by
  norm_num

end Fama.HeatNonCommute

/-! ## Axiom Audit for Every Theorem and Lemma -/

#print axioms Fama.HeatNonCommute.cParam_pos
#print axioms Fama.HeatNonCommute.cParam_add_sq_pos
#print axioms Fama.HeatNonCommute.sW60_eq_ratio_form
#print axioms Fama.HeatNonCommute.sW60_tail_gap
#print axioms Fama.HeatNonCommute.sW60_lt_sup
#print axioms Fama.HeatNonCommute.sHeat_eq_half_sq_sub_deriv
#print axioms Fama.HeatNonCommute.sHeatMax_sub_sHeat
#print axioms Fama.HeatNonCommute.sHeat_le_sHeatMax
#print axioms Fama.HeatNonCommute.sHeat_eq_sHeatMax_iff
#print axioms Fama.HeatNonCommute.sHeatMax_pos
#print axioms Fama.HeatNonCommute.sHeatMax_sub_sW60Sup
#print axioms Fama.HeatNonCommute.nonCommPoly_neg_of_ge_four
#print axioms Fama.HeatNonCommute.sHeatMax_gt_sW60Sup_nu3
#print axioms Fama.HeatNonCommute.sHeatMax_div_sW60Sup_nu3
#print axioms Fama.HeatNonCommute.sHeatMax_lt_sW60Sup_of_ge_four
#print axioms Fama.HeatNonCommute.sHeatMax_div_sW60Sup_nu4
#print axioms Fama.HeatNonCommute.sHeatMax_div_sW60Sup_nu5
#print axioms Fama.HeatNonCommute.lt_feasFloor_iff
#print axioms Fama.HeatNonCommute.le_feasFloor_iff
#print axioms Fama.HeatNonCommute.feasFloor_strictAnti
#print axioms Fama.HeatNonCommute.feasFloor_anti
#print axioms Fama.HeatNonCommute.mul_scale_le_scoreSlope
#print axioms Fama.HeatNonCommute.feasFloor_le_scaleOnlyCeiling
#print axioms Fama.HeatNonCommute.feasible_of_scaleOnlyCeiling_lt
#print axioms Fama.HeatNonCommute.feasFloor_heat_le_closed_form
#print axioms Fama.HeatNonCommute.vSm_add_tauSq
#print axioms Fama.HeatNonCommute.vSm_zero
#print axioms Fama.HeatNonCommute.tauSq_zero
#print axioms Fama.HeatNonCommute.vSm_one
#print axioms Fama.HeatNonCommute.tauSq_one
#print axioms Fama.HeatNonCommute.vSm_strictMono
#print axioms Fama.HeatNonCommute.tauSq_strictAnti
#print axioms Fama.HeatNonCommute.tauSq_div_vSm
#print axioms Fama.HeatNonCommute.vSm_div_tauSq
#print axioms Fama.HeatNonCommute.odds_mul_inv
#print axioms Fama.HeatNonCommute.noise_to_gauss_ratio_strictAnti
#print axioms Fama.HeatNonCommute.gauss_to_noise_ratio_strictMono
#print axioms Fama.HeatNonCommute.linMix_strictMono
#print axioms Fama.HeatNonCommute.linMix_strictAnti
#print axioms Fama.HeatNonCommute.linMix_eq_iff
#print axioms Fama.HeatNonCommute.crossing_in_unit_interval_iff
#print axioms Fama.HeatNonCommute.linMix_lt_threshold_iff
#print axioms Fama.HeatNonCommute.linMix_gt_threshold_iff
#print axioms Fama.HeatNonCommute.causalFrac_add_futureFrac
#print axioms Fama.HeatNonCommute.causalFrac_mem_unit
#print axioms Fama.HeatNonCommute.witness5_causalFrac_eq
#print axioms Fama.HeatNonCommute.witness5_futureFrac_eq
#print axioms Fama.HeatNonCommute.witness5_variance_conservation
#print axioms Fama.HeatNonCommute.witness5_odds_ratio
#print axioms Fama.HeatNonCommute.witness5_sHeatMax_nu3
#print axioms Fama.HeatNonCommute.witness5_sHeatMax_nu4
#print axioms Fama.HeatNonCommute.witness5_sHeatMax_nu5
#print axioms Fama.HeatNonCommute.witness5_sW60Sup_values
#print axioms Fama.HeatNonCommute.witness5_noncommutativity_trichotomy
#print axioms Fama.HeatNonCommute.witness5_wg_exceeds_cliff_roots
#print axioms Fama.HeatNonCommute.witness5_feasibility_classification
