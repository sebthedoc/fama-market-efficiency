import Mathlib

set_option autoImplicit false

namespace ConverseEnvelopeCore

/-!
# Converse Envelope & Quadratic Maximization Core (Gates 5 & 6)

Standalone Lean 4 formalization of:
1. Gate 5 square completion & scalar envelope:
   - `√(δ + ε) ≤ √δ + √ε` for `δ, ε ≥ 0`
   - `δ - C₁ * z * √(δ + ε) ≥ -C₁^2 * z^2 / 4 - C₁ * z * √ε`
   - Tightness at `ε = 0, δ = (C₁ * z / 2)^2`
   - Envelope bound before taking the infimum over `δ ≥ 0`
2. Gate 6 quadratic maximization:
   - Exact deficit identity:
     `T * z^2 * L^2 / 2 - (-e / (2 * T) + z * L * √e) = (√e - T * z * L)^2 / (2 * T)`
   - Global upper bound `-e / (2 * T) + z * L * √e ≤ T * z^2 * L^2 / 2`
   - Equality attained at `e = (T * z * L)^2`
3. Uniform epsilon-delta limit implication lemmas for both the Gate 5 lower-bound
   envelope and the Gate 6 upper-bound coupling premium.
4. Concrete semantic witnesses.
-/

section Gate5Envelope

/-- Subadditivity of square root on nonnegatives: `√(δ + ε) ≤ √δ + √ε`. -/
lemma sqrt_add_le_add_sqrt {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    Real.sqrt (δ + ε) ≤ Real.sqrt δ + Real.sqrt ε := by
  have hrhs_nn : 0 ≤ Real.sqrt δ + Real.sqrt ε :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have h1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
  have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  have hcross : 0 ≤ Real.sqrt δ * Real.sqrt ε := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Exact Gate 5 square completion lower bound:
for all `δ ≥ 0`, `z ≥ 0`, `C₁ ≥ 0`, `ε ≥ 0`,
`δ - C₁ * z * √(δ + ε) ≥ -C₁^2 * z^2 / 4 - C₁ * z * √ε`. -/
theorem gate5_square_completion {δ z C₁ ε : ℝ}
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hC : 0 ≤ C₁) (hε : 0 ≤ ε) :
    δ - C₁ * z * Real.sqrt (δ + ε) ≥ -C₁ ^ 2 * z ^ 2 / 4 - C₁ * z * Real.sqrt ε := by
  have hsub := sqrt_add_le_add_sqrt hδ hε
  have hmul : C₁ * z * Real.sqrt (δ + ε) ≤ C₁ * z * (Real.sqrt δ + Real.sqrt ε) :=
    mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hz)
  have hsq_id :
      δ - C₁ * z * Real.sqrt δ = (Real.sqrt δ - C₁ * z / 2) ^ 2 - C₁ ^ 2 * z ^ 2 / 4 := by
    have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
    nlinarith
  have hsq_nn : 0 ≤ (Real.sqrt δ - C₁ * z / 2) ^ 2 := sq_nonneg _
  linarith

/-- Sharpness of the Gate 5 square completion at `ε = 0` and `δ = (C₁ * z / 2)^2`. -/
theorem gate5_square_completion_tight {z C₁ : ℝ} (hz : 0 ≤ z) (hC : 0 ≤ C₁) :
    (C₁ * z / 2) ^ 2 - C₁ * z * Real.sqrt ((C₁ * z / 2) ^ 2 + 0) =
      -C₁ ^ 2 * z ^ 2 / 4 - C₁ * z * Real.sqrt 0 := by
  have hnn : 0 ≤ C₁ * z / 2 := by positivity
  rw [add_zero, Real.sqrt_sq hnn, Real.sqrt_zero]
  ring

/-- Gate 5 converse envelope bound (holds before taking the infimum over `δ ≥ 0`):
if `R ≥ G + δ - z * M - C₁ * z * √(δ + ε) - rem`, then
`(G - R) / z - M ≤ C₁^2 * z / 4 + C₁ * √ε + rem / z`. -/
theorem gate5_converse_envelope_bound {R G δ z M C₁ ε rem : ℝ}
    (hδ : 0 ≤ δ) (hz : 0 < z) (hC : 0 ≤ C₁) (hε : 0 ≤ ε)
    (hR : R ≥ G + δ - z * M - C₁ * z * Real.sqrt (δ + ε) - rem) :
    (G - R) / z - M ≤ C₁ ^ 2 * z / 4 + C₁ * Real.sqrt ε + rem / z := by
  have hsq := gate5_square_completion hδ (le_of_lt hz) hC hε
  have hnum : G - R - z * M ≤ C₁ ^ 2 * z ^ 2 / 4 + C₁ * z * Real.sqrt ε + rem := by
    linarith
  have hdiv : (G - R - z * M) / z ≤
      (C₁ ^ 2 * z ^ 2 / 4 + C₁ * z * Real.sqrt ε + rem) / z :=
    div_le_div_of_nonneg_right hnum (le_of_lt hz)
  have hleft : (G - R - z * M) / z = (G - R) / z - M := by
    field_simp [ne_of_gt hz]
  have hright : (C₁ ^ 2 * z ^ 2 / 4 + C₁ * z * Real.sqrt ε + rem) / z =
      C₁ ^ 2 * z / 4 + C₁ * Real.sqrt ε + rem / z := by
    field_simp [ne_of_gt hz]
  rw [hleft, hright] at hdiv
  exact hdiv

end Gate5Envelope

section Gate6QuadraticMax

/-- Exact algebraic completion-of-squares identity for Gate 6:
`T * z^2 * L^2 / 2 - (-e / (2 * T) + z * L * √e) = (√e - T * z * L)^2 / (2 * T)`. -/
theorem gate6_quad_deficit_eq {e T z L : ℝ} (he : 0 ≤ e) (hT : 0 < T) :
    T * z ^ 2 * L ^ 2 / 2 - (-e / (2 * T) + z * L * Real.sqrt e) =
      (Real.sqrt e - T * z * L) ^ 2 / (2 * T) := by
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  field_simp [ne_of_gt hT]
  nlinarith [hs]

/-- Gate 6 quadratic maximization upper bound:
for all `e ≥ 0`, `T > 0`, `z ≥ 0`, `L ≥ 0`,
`-e / (2 * T) + z * L * √e ≤ T * z^2 * L^2 / 2`. -/
theorem gate6_quad_max_le {e T z L : ℝ}
    (he : 0 ≤ e) (hT : 0 < T) (_hz : 0 ≤ z) (_hL : 0 ≤ L) :
    -e / (2 * T) + z * L * Real.sqrt e ≤ T * z ^ 2 * L ^ 2 / 2 := by
  have hid := gate6_quad_deficit_eq (z := z) (L := L) he hT
  have hnn : 0 ≤ (Real.sqrt e - T * z * L) ^ 2 / (2 * T) := by positivity
  linarith

/-- Gate 6 quadratic maximization equality attained at `e = (T * z * L)^2`. -/
theorem gate6_quad_max_eq_at_opt {T z L : ℝ}
    (hT : 0 < T) (hz : 0 ≤ z) (hL : 0 ≤ L) :
    -((T * z * L) ^ 2) / (2 * T) + z * L * Real.sqrt ((T * z * L) ^ 2) =
      T * z ^ 2 * L ^ 2 / 2 := by
  have hnn : 0 ≤ T * z * L := by positivity
  rw [Real.sqrt_sq hnn]
  field_simp [ne_of_gt hT]
  ring

end Gate6QuadraticMax

section UniformLimitImplications

/-- Uniform ε-δ implication for Gate 5:
if for all `H ≥ H₀`, `z > 0`, and `v ∈ I`,
`(G v - R H v z) / z - M v ≤ C₁^2 * z / 4 + C₁ / √H + C₂ / (H * z)`,
then for every `η > 0` there exists `z₀ > 0` such that for all `0 < z < z₀`,
there exists `H₁ ≥ H₀` such that for all `H ≥ H₁` and `v ∈ I`,
`(G v - R H v z) / z - M v ≤ η`. -/
theorem gate5_uniform_upper_eps_delta {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {C₁ C₂ H₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hbound : ∀ H ≥ H₀, ∀ z > 0, ∀ v ∈ I,
      (G v - R H v z) / z - M v ≤ C₁ ^ 2 * z / 4 + C₁ / Real.sqrt H + C₂ / (H * z)) :
    ∀ η > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁ ≥ H₀, ∀ H ≥ H₁, ∀ v ∈ I, (G v - R H v z) / z - M v ≤ η := by
  intro η hη
  refine ⟨4 * η / (3 * (C₁ ^ 2 + 1)), by positivity, ?_⟩
  intro z hz hzl
  have hz_term : C₁ ^ 2 * z / 4 ≤ η / 3 := by
    have h1 : C₁ ^ 2 * z ≤ C₁ ^ 2 * (4 * η / (3 * (C₁ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hzl) (sq_nonneg C₁)
    have h2 : C₁ ^ 2 * (4 * η / (3 * (C₁ ^ 2 + 1))) ≤ 4 * η / 3 := by
      have hden : 0 < C₁ ^ 2 + 1 := by positivity
      have hfrac : C₁ ^ 2 / (C₁ ^ 2 + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      calc C₁ ^ 2 * (4 * η / (3 * (C₁ ^ 2 + 1)))
          = (C₁ ^ 2 / (C₁ ^ 2 + 1)) * (4 * η / 3) := by field_simp [ne_of_gt hden]
        _ ≤ 1 * (4 * η / 3) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = 4 * η / 3 := by ring
    linarith
  set H₁ := max (max H₀ 1) (max ((3 * C₁ / η) ^ 2) (3 * C₂ / (η * z)))
  refine ⟨H₁, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro H hH v hv
  have hH0 : H ≥ H₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH)
  have hsqrt_ge : 3 * C₁ / η ≤ Real.sqrt H := by
    have hsq_le : (3 * C₁ / η) ^ 2 ≤ H :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * C₁ / η)]
    exact Real.sqrt_le_sqrt hsq_le
  have hterm2 : C₁ / Real.sqrt H ≤ η / 3 := by
    have hs_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
    rw [div_le_iff₀ hs_pos]
    have hmul : 3 * C₁ ≤ η * Real.sqrt H := by
      have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hη)
      field_simp [ne_of_gt hη] at this
      exact this
    linarith
  have hterm3 : C₂ / (H * z) ≤ η / 3 := by
    have hHz_pos : 0 < H * z := mul_pos hHpos hz
    have hH_ge : 3 * C₂ / (η * z) ≤ H :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
    rw [div_le_iff₀ hHz_pos]
    have hmul : 3 * C₂ ≤ η * z * H := by
      have := mul_le_mul_of_nonneg_left hH_ge (mul_nonneg (le_of_lt hη) (le_of_lt hz))
      field_simp [ne_of_gt hη, ne_of_gt hz] at this
      exact this
    linarith
  have hb := hbound H hH0 z hz v hv
  linarith

/-- Symmetric uniform ε-δ absolute value bound combining Gate 5 upper and Gate 6 lower bounds. -/
theorem uniform_two_sided_eps_delta {α : Type*} {I : Set α}
    {ratio : ℝ → α → ℝ → ℝ} {M : α → ℝ}
    (hupper : ∀ η > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, ratio H v z - M v ≤ η)
    (hlower : ∀ η > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, -η ≤ ratio H v z - M v) :
    ∀ η > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, |ratio H v z - M v| ≤ η := by
  intro η hη
  rcases hupper η hη with ⟨zu, hzu, hu⟩
  rcases hlower η hη with ⟨zl, hzl, hl⟩
  refine ⟨min zu zl, lt_min hzu hzl, ?_⟩
  intro z hz hlt
  rcases hu z hz (lt_of_lt_of_le hlt (min_le_left _ _)) with ⟨Hu, hHu⟩
  rcases hl z hz (lt_of_lt_of_le hlt (min_le_right _ _)) with ⟨Hl, hHl⟩
  refine ⟨max Hu Hl, ?_⟩
  intro H hH v hv
  exact abs_le.mpr ⟨hHl H (le_trans (le_max_right _ _) hH) v hv,
    hHu H (le_trans (le_max_left _ _) hH) v hv⟩

end UniformLimitImplications

section SemanticWitnesses

/-- Concrete witness for Gate 5 square completion tightness: `C₁ = 2, z = 1, δ = 1, ε = 0`. -/
theorem witness_gate5_tight :
    (1 : ℝ) - 2 * 1 * Real.sqrt (1 + 0) = -1 := by
  have h := gate5_square_completion_tight (z := 1) (C₁ := 2) (by norm_num) (by norm_num)
  norm_num at h ⊢

/-- Concrete witness for Gate 6 quadratic maximization equality:
`T = 2, z = 1/2, L = 3 → e* = 9, max value = 9/4`. -/
theorem witness_gate6_opt :
    -(9 : ℝ) / (2 * 2) + (1 / 2) * 3 * Real.sqrt 9 = (9 : ℝ) / 4 := by
  have h := gate6_quad_max_eq_at_opt (T := 2) (z := 1 / 2) (L := 3)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢

end SemanticWitnesses

end ConverseEnvelopeCore
