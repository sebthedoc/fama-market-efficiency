import TSU.AttainRate
import TSU.AttainFilter
import TSU.Scheme
import TSU.Algebra

/-! # Section 8, theorem 2: `R(D)` is at most the value of the matrix programme -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Matrix
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C S : Mat n}

theorem small_step {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ c * r ≤ ε := by
  refine ⟨min 1 (ε / (c + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  calc c * min 1 (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
    _ = ε := by field_simp

theorem integral_norm_sq {u : Ω → Vec n} (hu : MemLp u 2 P) :
    ∫ ω, ‖u ω‖ ^ 2 ∂P = (sec P u).trace := by
  have h := integral_quad (1 : Mat n) hu
  rw [Matrix.one_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [quad, one_mulVec]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- (ii): the mean square error of the estimate is at most `tr S` at every time -/
theorem error_le (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hY : IsSensor P C X V Y) (hS : S.PosSemidef)
    (hR : S * Cᵀ * C * S = drift A B S) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ‖X t ω - estimate P X Y t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal S.trace := by
  have hXt := memLp_X hW hX ht
  have hE : MemLp (fun ω => X t ω - estimate P X Y t ω) 2 P := hXt.sub (estimate_memLp hXt)
  have e : ∫⁻ ω, ‖X t ω - estimate P X Y t ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∫ ω, ‖X t ω - estimate P X Y t ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hE.integrable_norm_pow'
      (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨c, hc, H⟩ := filter_norm hW hV hI hX hY hS hR t 1
  obtain ⟨r, r0, r1, hr⟩ := small_step hc hε
  obtain ⟨m, g, mono, g0, gT, gm, step, -⟩ := exists_grid ht (pow_pos r0 2) ∅
  have hp : ∀ j, 0 ≤ g j := fun j => g0.ge.trans (mono (Nat.zero_le j))
  have hb := (H g r g0 mono gT r0 r1 step m t ⟨gm.le, gm.ge.trans (mono (Nat.le_succ m))⟩).2
  set Z : Ω → Vec n := fun ω => filt A C (S * Cᵀ) g (fun i => Y (g i) ω) m with hZ
  have mZ : Measurable[past Y t] Z := by
    refine @filt_meas n A C (S * Cᵀ) g Ω (past Y t) (fun ω i => Y (g i) ω) m fun i _ => ?_
    exact Measurable.mono (comap_measurable (Y (g i)))
      (le_iSup₂_of_le (f := fun s (_ : s ∈ Icc 0 t) => MeasurableSpace.comap (Y s) inferInstance)
        (g i) ⟨hp i, gT i⟩ le_rfl) le_rfl
  have LZ : MemLp Z 2 P := filt_memLp (y := fun i => Y (g i))
    (fun j => Y_memLp hW hV hX hY (hp j)) m
  have hXZ : MemLp (fun ω => X t ω - Z ω) 2 P := hXt.sub LZ
  have h1 := (errMat_le (P := P) hY.measurable hXt mZ LZ).trace_nonneg
  rw [trace_sub, errMat, ← integral_norm_sq hE, ← integral_norm_sq hXZ] at h1
  simp only [act_one, Matrix.one_mul, transpose_one, Matrix.mul_one] at hb
  linarith

/-- **Section 8, theorem 2**: every feasible matrix gives a sensor. -/
theorem R_le_rate (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hc : Controllable A B) (hX : IsSource P A B W X) {D : ℝ} (hS : S.PosDef)
    (hL : (drift A B S).PosSemidef) (hD : S.trace ≤ D) :
    R P A X V D ≤ ENNReal.ofReal (rate A B S) := by
  obtain ⟨C, hC⟩ := exists_sensor hS hL
  have hY : IsSensor P C X V (sensor C X V) := sensor_isSensor hV hX
  have hτ : 0 ≤ (C * S * Cᵀ).trace := by
    have := hS.posSemidef.mul_mul_conjTranspose_same C
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.trace_nonneg
  have hr : rate A B S = (C * S * Cᵀ).trace / 2 := by rw [← half_trace_sensor hS hC]; ring
  rw [hr]
  refine R_le_of_filter hW hV hI hX (detectable_of_riccati hc hS hC)
    (hS.posSemidef.trace_nonneg.trans hD) hτ (fun T _ ε hε => ?_) fun t ht =>
      (error_le hW hV hI hX hY hS.posSemidef hC ht).trans (ENNReal.ofReal_le_ofReal hD)
  obtain ⟨c, hc0, H⟩ := filter_norm hW hV hI hX hY hS.posSemidef hC T C
  obtain ⟨r, r0, r1, hr⟩ := small_step hc0 hε
  refine ⟨r ^ 2, pow_pos r0 2, fun t mono t0 tT step => ⟨fun j y => filt A C (S * Cᵀ) t y j,
    fun j => filt_measurable _ t j, fun j y y' h => filt_congr h, fun j s hs => ?_⟩⟩
  obtain ⟨h1, h2⟩ := H t r t0 mono tT r0 r1 step j s hs
  exact ⟨h1, h2.trans (by linarith)⟩

end TSU

#print axioms TSU.R_le_rate
#print axioms TSU.Rstar_le_R
