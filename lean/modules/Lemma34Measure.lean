/-
  Lemma34Measure.lean — Wave 41 (Carbon §7.2)

  Standalone, zero-sorry Lean 4 (v4.36.0) measure-theoretic formalization of
  Lemma 34.1 (Exact No-Cancellation / Effective-FKK Inequality) over Mathlib's
  `MeasureTheory.condExp`, using `abs_condExp_le_condExp_abs`.

  Given a sub-σ-algebra `m ≤ m0`, a finite measure `μ` on `(Ω, m0)`, a
  threshold `κ ≥ 0`, and measurable functions `e, x : Ω → ℝ` with
  `Integrable (e * x) μ` and `Integrable |x| μ`:
    - `N := {ω | |e ω| ≤ κ}`  (dead / unprofitable zone, measurable)
    - `F := Nᶜ`                (profitable zone, measurable)
    - `A := μ[F.indicator (e * x) | m]`
    - `B := -μ[N.indicator (e * x) | m]`
    - `c := μ[e * x | m]`
    - `cNet := μ[e * x - κ * |x| | m]`

  Proves (all pointwise `μ`-almost everywhere, no stationarity required):
    1. `lemma34_part1`: `|B| ≤ᵐ[μ] fun ω => κ * μ[N.indicator (|x|) | m] ω`
    2. `lemma34_part2`: `cNet ≤ᵐ[μ] fun ω => A ω - 2 * max (B ω) 0`
    3. `lemma34_part3`: `∀ᵐ ω ∂μ, 0 < cNet ω → cNet ω ≤ c ω ∧ A ω < 2 * c ω`
    4. `lemma34_part3_sq`: `∀ᵐ ω ∂μ, 0 < cNet ω → (A ω)^2 < 4 * (c ω)^2`
    5. `lemma34_part3_integral_sq`:
       `∫ ω, ({ω | 0 < cNet ω}.indicator (fun ω => (A ω)^2)) ω ∂μ ≤ 4 * ∫ ω, (c ω)^2 ∂μ`

  All declarations are strictly in `namespace Wave41.Lemma34Measure`.
-/

import Mathlib

set_option autoImplicit false

open MeasureTheory Set

namespace Wave41.Lemma34Measure

/-- Dead / unprofitable zone `N = {|e| ≤ κ}`. -/
def deadZone {Ω : Type*} (e : Ω → ℝ) (κ : ℝ) : Set Ω :=
  {ω | |e ω| ≤ κ}

/-- Profitable zone `F = Nᶜ = {|e| > κ}`. -/
def profZone {Ω : Type*} (e : Ω → ℝ) (κ : ℝ) : Set Ω :=
  (deadZone e κ)ᶜ

/-- Profitable-zone conditional covariance `A = E[e x 1_F | m]`. -/
noncomputable def condA {Ω : Type*} {m0 : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω m0) (e x : Ω → ℝ) (κ : ℝ) : Ω → ℝ :=
  condExp m μ ((profZone e κ).indicator (fun ω => e ω * x ω))

/-- Negated dead-zone conditional covariance `B = -E[e x 1_N | m]`. -/
noncomputable def condB {Ω : Type*} {m0 : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω m0) (e x : Ω → ℝ) (κ : ℝ) : Ω → ℝ :=
  -condExp m μ ((deadZone e κ).indicator (fun ω => e ω * x ω))

/-- Total conditional covariance `c = E[e x | m]`. -/
noncomputable def condC {Ω : Type*} {m0 : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω m0) (e x : Ω → ℝ) : Ω → ℝ :=
  condExp m μ (fun ω => e ω * x ω)

/-- Conditional net profit rate `c_net = E[e x - κ |x| | m]`. -/
noncomputable def condCNet {Ω : Type*} {m0 : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω m0) (e x : Ω → ℝ) (κ : ℝ) : Ω → ℝ :=
  condExp m μ (fun ω => e ω * x ω - κ * |x ω|)

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_deadZone {e : Ω → ℝ} (he : Measurable e) (κ : ℝ) :
    MeasurableSet (deadZone e κ) := by
  exact measurableSet_le he.abs measurable_const

theorem measurableSet_profZone {e : Ω → ℝ} (he : Measurable e) (κ : ℝ) :
    MeasurableSet (profZone e κ) :=
  (measurableSet_deadZone he κ).compl

omit [MeasurableSpace Ω] in
theorem mem_deadZone_iff {e : Ω → ℝ} {κ : ℝ} {ω : Ω} :
    ω ∈ deadZone e κ ↔ |e ω| ≤ κ :=
  Iff.rfl

omit [MeasurableSpace Ω] in
theorem mem_profZone_iff {e : Ω → ℝ} {κ : ℝ} {ω : Ω} :
    ω ∈ profZone e κ ↔ κ < |e ω| := by
  simp [profZone, deadZone]

end Measurability

section CoreInequalities

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Pointwise decomposition `A - B =ᵐ[μ] c`. -/
theorem condA_sub_condB_ae_eq_condC
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ) :
    (fun ω => condA m μ e x κ ω - condB m μ e x κ ω) =ᵐ[μ] condC m μ e x := by
  have hN : MeasurableSet (deadZone e κ) := measurableSet_deadZone he κ
  have hF : MeasurableSet (profZone e κ) := measurableSet_profZone he κ
  have hIntF : Integrable ((profZone e κ).indicator (fun ω => e ω * x ω)) μ :=
    hex.indicator hF
  have hIntN : Integrable ((deadZone e κ).indicator (fun ω => e ω * x ω)) μ :=
    hex.indicator hN
  have hAdd := condExp_add hIntF hIntN m
  have hSum :
      ((profZone e κ).indicator (fun ω => e ω * x ω) +
        (deadZone e κ).indicator (fun ω => e ω * x ω)) =
      (fun ω => e ω * x ω) := by
    ext ω
    by_cases h : ω ∈ deadZone e κ
    · simp [profZone, h]
    · simp [profZone, h]
  rw [hSum] at hAdd
  filter_upwards [hAdd] with ω hω
  simp only [condA, condB, condC, Pi.neg_apply, sub_neg_eq_add]
  exact hω.symm

/-- Decomposition `c_net =ᵐ[μ] c - κ * E[|x| | m]`. -/
theorem condCNet_ae_eq_sub
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ) :
    condCNet m μ e x κ =ᵐ[μ]
      fun ω => condC m μ e x ω - κ * μ[fun ω => |x ω| | m] ω := by
  have hIntK : Integrable (fun ω => κ * |x ω|) μ := hx_abs.const_mul κ
  have hSub := condExp_sub hex hIntK m
  have hSmul := condExp_smul (μ := μ) κ (fun ω => |x ω|) m
  filter_upwards [hSub, hSmul] with ω hωsub hωsmul
  have hSub' : μ[fun ω => e ω * x ω - κ * |x ω| | m] ω =
      μ[fun ω => e ω * x ω | m] ω - μ[fun ω => κ * |x ω| | m] ω := by
    exact hωsub
  have hSmul' : μ[fun ω => κ * |x ω| | m] ω = κ * μ[fun ω => |x ω| | m] ω := by
    exact hωsmul
  simp only [condCNet, condC, hSub', hSmul']

/-- **Lemma 34.1 (Part 1):** `|B| ≤ᵐ[μ] κ * E[|x| 1_N | m]`.
    Directly applies `abs_condExp_le_condExp_abs`. -/
theorem lemma34_part1
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ) :
    (fun ω => |condB m μ e x κ ω|) ≤ᵐ[μ]
      fun ω => κ * μ[(deadZone e κ).indicator (fun ω => |x ω|) | m] ω := by
  have hN : MeasurableSet (deadZone e κ) := measurableSet_deadZone he κ
  have hIntN_ex : Integrable ((deadZone e κ).indicator (fun ω => e ω * x ω)) μ :=
    hex.indicator hN
  have hIntN_abs_ex : Integrable (fun ω => |(deadZone e κ).indicator (fun ω => e ω * x ω) ω|) μ :=
    hIntN_ex.abs
  have hIntN_abs_x : Integrable ((deadZone e κ).indicator (fun ω => |x ω|)) μ :=
    hx_abs.indicator hN
  have hIntN_kabs_x : Integrable (fun ω => κ * (deadZone e κ).indicator (fun ω => |x ω|) ω) μ :=
    hIntN_abs_x.const_mul κ
  have hAbs := abs_condExp_ae_le_condExp_abs (μ := μ) (m := m)
    ((deadZone e κ).indicator (fun ω => e ω * x ω))
  have hPt : (fun ω => |(deadZone e κ).indicator (fun ω => e ω * x ω) ω|) ≤ᵐ[μ]
      fun ω => κ * (deadZone e κ).indicator (fun ω => |x ω|) ω := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ deadZone e κ
    · simp only [Set.indicator_of_mem h, abs_mul]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg (x ω))
    · simp only [Set.indicator_of_notMem h, abs_zero, mul_zero, le_refl]
  have hMono := condExp_mono hIntN_abs_ex hIntN_kabs_x hPt (m := m)
  have hSmul := condExp_smul (μ := μ) κ ((deadZone e κ).indicator (fun ω => |x ω|)) m
  filter_upwards [hAbs, hMono, hSmul] with ω hωabs hωmono hωsmul
  simp only [condB, Pi.neg_apply, abs_neg]
  calc |μ[(deadZone e κ).indicator (fun ω => e ω * x ω) | m] ω|
      ≤ μ[fun ω => |(deadZone e κ).indicator (fun ω => e ω * x ω) ω| | m] ω := hωabs
    _ ≤ μ[fun ω => κ * (deadZone e κ).indicator (fun ω => |x ω|) ω | m] ω := hωmono
    _ = κ * μ[(deadZone e κ).indicator (fun ω => |x ω|) | m] ω := by
        exact hωsmul

/-- **Lemma 34.1 (Part 2):** `c_net ≤ᵐ[μ] A - 2 * max(B, 0)`. -/
theorem lemma34_part2
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ) :
    condCNet m μ e x κ ≤ᵐ[μ]
      fun ω => condA m μ e x κ ω - 2 * max (condB m μ e x κ ω) 0 := by
  have hN : MeasurableSet (deadZone e κ) := measurableSet_deadZone he κ
  have hIntN_abs_x : Integrable ((deadZone e κ).indicator (fun ω => |x ω|)) μ :=
    hx_abs.indicator hN
  have hPart1 := lemma34_part1 (m := m) (κ := κ) he hex hx_abs
  have hAB := condA_sub_condB_ae_eq_condC (m := m) (κ := κ) he hex
  have hNet := condCNet_ae_eq_sub (m := m) (κ := κ) hex hx_abs
  have hIndLe : (deadZone e κ).indicator (fun ω => |x ω|) ≤ᵐ[μ] fun ω => |x ω| := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ deadZone e κ
    · simp only [Set.indicator_of_mem h, le_refl]
    · simp only [Set.indicator_of_notMem h, abs_nonneg]
  have hMono := condExp_mono hIntN_abs_x hx_abs hIndLe (m := m)
  filter_upwards [hPart1, hAB, hNet, hMono] with ω hω1 hωAB hωNet hωMono
  have hB_abs_le : |condB m μ e x κ ω| ≤ κ * μ[fun ω => |x ω| | m] ω :=
    le_trans hω1 (mul_le_mul_of_nonneg_left hωMono hκ)
  have hTwoMax : condB m μ e x κ ω + |condB m μ e x κ ω| = 2 * max (condB m μ e x κ ω) 0 := by
    cases le_total (condB m μ e x κ ω) 0 with
    | inl h =>
      rw [abs_of_nonpos h, max_eq_right h]
      ring
    | inr h =>
      rw [abs_of_nonneg h, max_eq_left h]
      ring
  linarith

/-- **Lemma 34.1 (Part 3):** On `{c_net > 0}`, `c_net ≤ c` and `A < 2 * c` a.e. -/
theorem lemma34_part3
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ) :
    ∀ᵐ ω ∂μ, 0 < condCNet m μ e x κ ω →
      condCNet m μ e x κ ω ≤ condC m μ e x ω ∧
      condA m μ e x κ ω < 2 * condC m μ e x ω := by
  have hAB := condA_sub_condB_ae_eq_condC (m := m) (κ := κ) he hex
  have hNet := condCNet_ae_eq_sub (m := m) (κ := κ) hex hx_abs
  have hPart2 := lemma34_part2 (m := m) hκ he hex hx_abs
  have hAbsNonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω => |x ω| | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg (x ω))
  filter_upwards [hAB, hNet, hPart2, hAbsNonneg] with ω hωAB hωNet hω2 hωNonneg hpos
  constructor
  · have hTermNonneg : 0 ≤ κ * μ[fun ω => |x ω| | m] ω :=
      mul_nonneg hκ hωNonneg
    linarith
  · have hB_le_max : condB m μ e x κ ω ≤ max (condB m μ e x κ ω) 0 :=
      le_max_left _ _
    linarith

/-- **Lemma 34.1 (Part 3, squared):** On `{c_net > 0}`, `A^2 < 4 * c^2` a.e. -/
theorem lemma34_part3_sq
    [IsFiniteMeasure μ]
    {e x : Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ) :
    ∀ᵐ ω ∂μ, 0 < condCNet m μ e x κ ω →
      (condA m μ e x κ ω) ^ 2 < 4 * (condC m μ e x ω) ^ 2 := by
  have hPart2 := lemma34_part2 (m := m) hκ he hex hx_abs
  have hPart3 := lemma34_part3 (m := m) hκ he hex hx_abs
  filter_upwards [hPart2, hPart3] with ω hω2 hω3 hpos
  have hA_pos : 0 < condA m μ e x κ ω := by
    have h0_le : 0 ≤ max (condB m μ e x κ ω) 0 := le_max_right _ _
    linarith
  have hA_lt : condA m μ e x κ ω < 2 * condC m μ e x ω := (hω3 hpos).2
  nlinarith

/-- **Lemma 34.1 (Part 3, integrated `L²` effective-FKK bound):**
    `E[A^2 1_{c_net > 0}] ≤ 4 * E[c^2]`. -/
theorem lemma34_part3_integral_sq
    [IsFiniteMeasure μ]
    (hm : m ≤ m0)
    {e x : Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ)
    (he : Measurable e)
    (hex : Integrable (fun ω => e ω * x ω) μ)
    (hx_abs : Integrable (fun ω => |x ω|) μ)
    (hc_sq_int : Integrable (fun ω => (condC m μ e x ω) ^ 2) μ) :
    ∫ ω, ({ω | 0 < condCNet m μ e x κ ω}.indicator
            (fun ω => (condA m μ e x κ ω) ^ 2)) ω ∂μ ≤
      4 * ∫ ω, (condC m μ e x ω) ^ 2 ∂μ := by
  have hSq := lemma34_part3_sq (m := m) hκ he hex hx_abs
  have hA_meas : Measurable (condA m μ e x κ) :=
    (stronglyMeasurable_condExp.mono hm).measurable
  have hNet_meas : Measurable (condCNet m μ e x κ) :=
    (stronglyMeasurable_condExp.mono hm).measurable
  have hSet_meas : MeasurableSet {ω | 0 < condCNet m μ e x κ ω} :=
    measurableSet_lt measurable_const hNet_meas
  have hLHS_le_RHS :
      ({ω | 0 < condCNet m μ e x κ ω}.indicator
        (fun ω => (condA m μ e x κ ω) ^ 2)) ≤ᵐ[μ]
      fun ω => 4 * (condC m μ e x ω) ^ 2 := by
    filter_upwards [hSq] with ω hω
    by_cases h : 0 < condCNet m μ e x κ ω
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | 0 < condCNet m μ e x κ ω} from h)]
      exact (hω h).le
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | 0 < condCNet m μ e x κ ω} from h)]
      positivity
  have hLHS_int :
      Integrable ({ω | 0 < condCNet m μ e x κ ω}.indicator
        (fun ω => (condA m μ e x κ ω) ^ 2)) μ := by
    refine (hc_sq_int.const_mul 4).mono' ?_ ?_
    · exact ((hA_meas.pow_const 2).indicator hSet_meas).aestronglyMeasurable
    · filter_upwards [hLHS_le_RHS] with ω hω
      have hnn : 0 ≤ ({ω | 0 < condCNet m μ e x κ ω}.indicator
          (fun ω => (condA m μ e x κ ω) ^ 2)) ω := by
        by_cases h : 0 < condCNet m μ e x κ ω
        · simp only [Set.indicator_of_mem (show ω ∈ {ω | 0 < condCNet m μ e x κ ω} from h)]
          positivity
        · simp only [Set.indicator_of_notMem (show ω ∉ {ω | 0 < condCNet m μ e x κ ω} from h), le_refl]
      rw [Real.norm_of_nonneg hnn]
      exact hω
  calc ∫ ω, ({ω | 0 < condCNet m μ e x κ ω}.indicator
            (fun ω => (condA m μ e x κ ω) ^ 2)) ω ∂μ
      ≤ ∫ ω, 4 * (condC m μ e x ω) ^ 2 ∂μ :=
        integral_mono_ae hLHS_int (hc_sq_int.const_mul 4) hLHS_le_RHS
    _ = 4 * ∫ ω, (condC m μ e x ω) ^ 2 ∂μ :=
        integral_const_mul 4 _

end CoreInequalities

-- Axiom audit
#print axioms Wave41.Lemma34Measure.measurableSet_deadZone
#print axioms Wave41.Lemma34Measure.measurableSet_profZone
#print axioms Wave41.Lemma34Measure.condA_sub_condB_ae_eq_condC
#print axioms Wave41.Lemma34Measure.condCNet_ae_eq_sub
#print axioms Wave41.Lemma34Measure.lemma34_part1
#print axioms Wave41.Lemma34Measure.lemma34_part2
#print axioms Wave41.Lemma34Measure.lemma34_part3
#print axioms Wave41.Lemma34Measure.lemma34_part3_sq
#print axioms Wave41.Lemma34Measure.lemma34_part3_integral_sq

end Wave41.Lemma34Measure
