import TSUM.Ell

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # 6.3 -/

/-- 6.3: every lower limit of `l_δ(S)/δ` is at least the right side of (6.3) -/
theorem elld_limit (A : Matrix ι ι ℝ) {G P : Matrix ι ι ℝ} (hG : G.PosSemidef) (hP : P.PosDef)
    (S : Matrix ι ι ℝ) {c : ℝ} (h : ∀ δ : ℝ, 0 < δ → elld A G P δ S ≤ c * δ) :
    A.trace + (P⁻¹ * G).trace - (1 / 2) * (P⁻¹ * G * P⁻¹ * S).trace ≤ c := by
  have uP := pd_unit hP
  set DP : ℝ → Matrix ι ι ℝ := fun δ => δ⁻¹ • (Phi A δ * P * (Phi A δ)ᵀ + Gram A G δ - P) with hDP
  set DS : ℝ → Matrix ι ι ℝ := fun δ => δ⁻¹ • (Phi A δ * S * (Phi A δ)ᵀ + Gram A G δ - S) with hDS
  have lP : Tendsto DP (𝓝[>] 0) (𝓝 (driftG A G P)) := flow_tendsto A G P
  have lS : Tendsto DS (𝓝[>] 0) (𝓝 (driftG A G S)) := flow_tendsto A G S
  have V0 : Vmat A G P 0 = P := by simp [Vmat, Phi_zero, Gram_zero]
  have cV : Continuous (Vmat A G P) := (continuous_conj A P).add (continuous_Gram A G)
  have lV : Tendsto (fun δ => (Vmat A G P δ)⁻¹) (𝓝[>] 0) (𝓝 P⁻¹) := by
    have hd : Tendsto (fun δ => (Vmat A G P δ).det) (𝓝[>] 0) (𝓝 P.det) := by
      have := cV.matrix_det.tendsto 0
      rw [V0] at this; exact this.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun δ => (Vmat A G P δ).adjugate) (𝓝[>] 0) (𝓝 P.adjugate) := by
      have := cV.matrix_adjugate.tendsto 0
      rw [V0] at this; exact this.mono_left nhdsWithin_le_nhds
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hd.inv₀ hP.det_pos.ne').smul ha
  have ct : Continuous fun N : Matrix ι ι ℝ => N.trace := continuous_id.matrix_trace
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 / 2) * (((Vmat A G P δ)⁻¹ * DP δ).trace
      + ((Vmat A G P δ)⁻¹ * DS δ).trace - ((Vmat A G P δ)⁻¹ * DP δ * P⁻¹ * S).trace) ≤ c := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    have hV := Vmat_posDef A hG hP hδ.le
    have uV := pd_unit hV
    have h1 := h δ hδ
    have h2 := log_det_sub_ge hP hV
    have f1 : Phi A δ * P * (Phi A δ)ᵀ + Gram A G δ = Vmat A G P δ := rfl
    have e1 : ((Vmat A G P δ)⁻¹ * DP δ).trace
        = δ⁻¹ * (Fintype.card ι - ((Vmat A G P δ)⁻¹ * P).trace) := by
      simp only [hDP]
      rw [f1, Matrix.mul_smul, trace_smul, Matrix.mul_sub, nonsing_inv_mul _ uV, trace_sub,
        trace_one, smul_eq_mul]
    have e2 : ((Vmat A G P δ)⁻¹ * DS δ).trace
        = δ⁻¹ * (((Vmat A G P δ)⁻¹ * (Phi A δ * S * (Phi A δ)ᵀ + Gram A G δ)).trace
          - ((Vmat A G P δ)⁻¹ * S).trace) := by
      simp only [hDS]
      rw [Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, smul_eq_mul]
    have e3 : ((Vmat A G P δ)⁻¹ * DP δ * P⁻¹ * S).trace
        = δ⁻¹ * ((P⁻¹ * S).trace - ((Vmat A G P δ)⁻¹ * S).trace) := by
      simp only [hDP]
      rw [f1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, Matrix.mul_sub,
        nonsing_inv_mul _ uV, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
        mul_nonsing_inv_cancel_right _ _ uP, trace_sub, smul_eq_mul]
    rw [e1, e2, e3]
    rw [elld] at h1
    have h3 : (1 / 2) * (((Fintype.card ι : ℝ) - ((Vmat A G P δ)⁻¹ * P).trace)
        + ((Vmat A G P δ)⁻¹ * (Phi A δ * S * (Phi A δ)ᵀ + Gram A G δ)).trace
        - (P⁻¹ * S).trace) ≤ c * δ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hδ.le)
    rw [show δ⁻¹ * (c * δ) = c by field_simp] at h4
    refine le_trans (le_of_eq ?_) h4
    ring
  have L1 := (ct.tendsto _).comp (lV.mul lP)
  have L2 := (ct.tendsto _).comp (lV.mul lS)
  have L3 := (ct.tendsto _).comp (((lV.mul lP).mul
    (tendsto_const_nhds (x := P⁻¹))).mul (tendsto_const_nhds (x := S)))
  have lim := le_of_tendsto (((L1.add L2).sub L3).const_mul (1 / 2)) key
  refine le_trans (le_of_eq ?_) lim
  have t1 : (P⁻¹ * (A * P)).trace = A.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_right _ _ uP]
  have t2 : (P⁻¹ * (P * Aᵀ)).trace = A.trace := by
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ uP, trace_transpose]
  have t3 : (P⁻¹ * (A * P) * P⁻¹ * S).trace = (P⁻¹ * (A * S)).trace := by
    rw [← Matrix.mul_assoc P⁻¹ A P, mul_nonsing_inv_cancel_right _ _ uP, Matrix.mul_assoc]
  have t4 : (P⁻¹ * (P * Aᵀ) * P⁻¹ * S).trace = (P⁻¹ * (S * Aᵀ)).trace := by
    rw [nonsing_inv_mul_cancel_left _ _ uP, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  simp only [driftG, Matrix.mul_add, Matrix.add_mul, trace_add, t1, t2, t3, t4]
  ring

end TSUM
