import TSU.Average
import TSU.Algebra
import TSUM.Main

/-!
# Layer (d5): the converse. No reproduction in the class GCR beats the matrix programme.
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B : Mat n}

theorem Controllable.ctrb (h : Controllable A B) : Ctrb A (B * Bᵀ) :=
  ctrb_of_input fun _ hv => h.eq_zero hv

theorem lintegral_sq {u : Ω → Vec n} (hu : MemLp u 2 P) :
    ∫⁻ ω, ‖u ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (sec P u).trace := by
  have e : ∀ ω, ‖u ω‖ₑ ^ 2 = ENNReal.ofReal (quad 1 (u ω)) := by
    intro ω
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [quad, dotProduct, sq]
  have q0 : ∀ ω, 0 ≤ quad (1 : Mat n) (u ω) := fun ω => by
    simp only [quad, one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_quad 1 hu) (Eventually.of_forall q0),
    integral_quad 1 hu, Matrix.one_mul]

/-- the distortion on `[0, T]` is the trace of the averaged error matrix -/
theorem distortion_eq (hW : IsWiener F P W) (hX : IsSource P A B W X) (hY : Causal F P Y) {T : ℝ}
    (hT : 0 < T) :
    (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ ω, ‖X t ω - estimate P X Y t ω‖ₑ ^ 2 ∂P) / ENNReal.ofReal T
      = ENNReal.ofReal (avg (errMat P X Y) T).trace := by
  have hE := errorFamily (P := P) (Y := Y) hW hX hY
  have hI := hE.mInt hT.le
  have h1 := ii_trace hI 1
  simp only [Matrix.one_mul] at h1
  have e1 : ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ ω, ‖X t ω - estimate P X Y t ω‖ₑ ^ 2 ∂P
      = ∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (errMat P X Y t).trace :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht =>
      lintegral_sq ((memLp_X hW hX ht.1).sub (estimate_memLp (memLp_X hW hX ht.1)))
  have h2 : IntegrableOn (fun t => (errMat P X Y t).trace) (Icc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 h1
  have e2 := trace_mul_mint hI 1
  simp only [Matrix.one_mul] at e2
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal h2
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht =>
      (hE.nonneg t ht.1).trace_nonneg)), ← ENNReal.ofReal_div_of_pos hT, avg_eq, trace_smul, e2,
    intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc, smul_eq_mul,
    div_eq_inv_mul]

/-- **The converse for one causal scheme.** -/
theorem value_le_infoRate (hW : IsWiener F P W) (hX : IsSource P A B W X) (hc : Controllable A B)
    (hY : Causal F P Y) {D : ℝ} (hD : 0 < D)
    (hd : distortion P X (estimate P X Y) ≤ ENNReal.ofReal D) :
    ENNReal.ofReal (value A (B * Bᵀ) D) ≤ infoRate P X (estimate P X Y) := by
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hE := errorFamily (P := P) (Y := Y) hW hX hY
  have hd' : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, (avg (errMat P X Y) T).trace ≤ D + ε := by
    intro ε hε
    have h1 : distortion P X (estimate P X Y) < ENNReal.ofReal (D + ε) :=
      hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt h1, eventually_gt_atTop 0] with T h2 hT
    rw [distortion_eq hW hX hY hT] at h2
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h2).le
  have main := value_le_liminf hG hc.ctrb hD hE
    (fun T => ((info P X (estimate P X Y) T : ℝ≥0∞) : EReal))
    (fun S δ T hS hδ hT => bound53 hW hX hc.ctrb hY hS hδ hT) hd'
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hc3 : (c : ℝ) < value A (B * Bᵀ) D := by
    rw [← ENNReal.ofReal_coe_nnreal] at hc2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.2).1 hc2
  have h3 : liminf (fun T : ℝ => ((info P X (estimate P X Y) T : ℝ≥0∞) : EReal) / (T : EReal)) atTop
      ≤ ((c : ℝ) : EReal) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_lt_of_limsup_lt hc1, eventually_gt_atTop 0] with T h4 hT
    have h5 : info P X (estimate P X Y) T ≤ ENNReal.ofReal (c * T) := by
      rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.div_le_iff (by simpa using hT) ENNReal.ofReal_ne_top).1 h4.le
    rw [EReal.div_le_iff_le_mul (by exact_mod_cast hT) (EReal.coe_ne_top _)]
    have h6 : ((info P X (estimate P X Y) T : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal (c * T) : ℝ≥0∞) : EReal) := by exact_mod_cast h5
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)] at h6
    refine h6.trans (le_of_eq ?_)
    rw [← EReal.coe_mul]; congr 1; first | rfl | ring
  have h7 := main.trans h3
  have : value A (B * Bᵀ) D ≤ c := by exact_mod_cast h7
  linarith

/-- **The converse**: `R*(D)` is at least the value of the matrix programme of the paper's
Theorem 2, for every controllable pair and every `D > 0`. -/
theorem value_le_Rstar (hW : IsWiener F P W) (hV : IsWiener F P V) (hX : IsSource P A B W X)
    (hc : Controllable A B) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (value A (B * Bᵀ) D) ≤ Rstar F P X V D := by
  refine le_iInf fun Y => le_iInf fun ⟨M, N, J, h⟩ => le_iInf fun hd => ?_
  exact value_le_infoRate hW hX hc (h.causal hW hV hX) hD hd

end TSU
#print axioms TSU.value_le_Rstar
