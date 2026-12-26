import TSU.AttainInfo

/-! # Section 8: `R(D)` is at most the rate of a sensor that has good causal filters -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Matrix
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C : Mat n}

/-- the sensor output -/
noncomputable def sensor (C : Mat n) (X V : ℝ → Ω → Vec n) (t : ℝ) (ω : Ω) : Vec n :=
  if 0 ≤ t then (∫ s in (0 : ℝ)..t, act C (X s ω)) + (V t ω - V 0 ω) else 0

theorem sensor_observes : Observes C X V (sensor C X V) := fun _ _ ht => ite_eq_left ht

theorem measurable_sensor (hV : IsWiener F P V) (hX : IsSource P A B W X) (t : ℝ) :
    Measurable (sensor C X V t) := by
  by_cases ht : 0 ≤ t
  · have e : sensor C X V t = fun ω => (∫ s in (0 : ℝ)..t, act C (X s ω)) + (V t ω - V 0 ω) :=
      funext fun ω => ite_eq_left ht
    rw [e]
    exact (meas_drift ht hX.continuous fun s _ => hX.measurable s).add
      ((hV.meas ht).sub (hV.meas le_rfl))
  · have e : sensor C X V t = fun _ => 0 := funext fun ω => ite_eq_right ht
    rw [e]; exact measurable_const

theorem sensor_isSensor (hV : IsWiener F P V) (hX : IsSource P A B W X) :
    IsSensor P C X V (sensor C X V) where
  measurable := measurable_sensor hV hX
  equation := by
    filter_upwards [hV.zero] with ω h0 t ht
    rw [sensor_observes ω t ht, h0, sub_zero]

theorem limsup_div_le {f : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ T : ℝ, 0 < T → f T ≤ ENNReal.ofReal (T * c)) :
    limsup (fun T : ℝ => f T / ENNReal.ofReal T) atTop ≤ ENNReal.ofReal c := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hc, mul_comm c T]
  exact h T hT

/-- the distortion is at most a uniform bound on the mean square error -/
theorem distortion_le {Z : ℝ → Ω → Vec n} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t, 0 ≤ t → ∫⁻ ω, ‖X t ω - Z t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal D) :
    distortion P X Z ≤ ENNReal.ofReal D := by
  refine limsup_div_le (f := fun T => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ ω, ‖X t ω - Z t ω‖ₑ ^ 2 ∂P) hD
    fun T hT => ?_
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) T, ENNReal.ofReal D :=
        setLIntegral_mono measurable_const fun t ht => h t ht.1
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hD, mul_comm]

/-- `R(D)` from a sensor with good filters -/
theorem R_le_of_filter (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hC : Detectable A C) {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (H : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℕ → ℝ, Monotone t → t 0 = 0 →
      (∀ j, t j ≤ T) → (∀ j, t (j + 1) - t j ≤ d) →
        ∃ z, GridFilter P C X (sensor C X V) T t (τ + ε) z)
    (Hd : ∀ t, 0 ≤ t →
      ∫⁻ ω, ‖X t ω - estimate P X (sensor C X V) t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal D) :
    R P A X V D ≤ ENNReal.ofReal (τ / 2) := by
  refine iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le (sensor C X V)
    (iInf_le_of_le (sensor_isSensor hV hX) (iInf_le_of_le (distortion_le hD Hd) ?_))))
  refine limsup_div_le (f := fun T => info P X (estimate P X (sensor C X V)) T) (by positivity)
    fun T hT => ?_
  refine (info_estimate_le hX.measurable (measurable_sensor hV hX) T).trans ?_
  rw [← mul_div_assoc]
  exact klDiv_paths hW hV hI hX (measurable_sensor hV hX) sensor_observes hT.le hτ (H T hT)

end TSU
