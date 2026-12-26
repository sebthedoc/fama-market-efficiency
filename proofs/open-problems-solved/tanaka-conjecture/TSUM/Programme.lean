import TSUM.Ell

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # Section 7: the choice of `P` -/

variable {A G : Matrix ι ι ℝ}

theorem rateG_ge (hG : G.PosSemidef) {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    A.trace ≤ rateG A G P := by
  have := trace_mul_nonneg hP.inv.posSemidef hG
  rw [rateG]; linarith

theorem value_le (hG : G.PosSemidef) {D : ℝ} {P : Matrix ι ι ℝ} (hP : Feasible A G D P) :
    value A G D ≤ rateG A G P := by
  refine csInf_le ⟨A.trace, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨R, hR, rfl⟩
  exact rateG_ge hG hR.1

/-- small `u` gives a strictly feasible `Q_u` -/
theorem exists_gram (hG : G.PosSemidef) (hc : Ctrb A G) {D : ℝ} (hD : 0 < D) :
    ∃ u, 0 < u ∧ Feasible A G D (Gram A G u) := by
  have h1 : Tendsto (fun u => (Gram A G u).trace) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_Gram A G).matrix_trace.tendsto 0
    rw [Gram_zero, trace_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, hu0⟩ := ((h1.eventually (gt_mem_nhds hD)).and self_mem_nhdsWithin).exists
  exact ⟨u, hu0, Gram_posDef hG hc hu0, lyap_Gram_psd A hG u, hu.le⟩

/-- the programme is feasible, so its value is a true infimum -/
theorem feasible_nonempty (hG : G.PosSemidef) (hc : Ctrb A G) {D : ℝ} (hD : 0 < D) :
    {P | Feasible A G D P}.Nonempty :=
  let ⟨_, _, h⟩ := exists_gram hG hc hD
  ⟨_, h⟩

/-- 7.1 - 7.3: if (6.3) bounds `c` from below for every `P ≻ 0`, then `value ≤ c`. -/
theorem value_le_of_bounds (hG : G.PosSemidef) (hc : Ctrb A G) {D : ℝ} (hD : 0 < D)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hL : (driftG A G S).PosSemidef) (hSD : S.trace ≤ D)
    {c : ℝ} (h : ∀ P : Matrix ι ι ℝ, P.PosDef →
      A.trace + (P⁻¹ * G).trace - (1 / 2) * (P⁻¹ * G * P⁻¹ * S).trace ≤ c) :
    value A G D ≤ c := by
  obtain ⟨u, -, hQ, hQL, hQD⟩ := exists_gram hG hc hD
  set Q := Gram A G u
  have key : ∀ l ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (1 - 2 * l) * (value A G D - A.trace) ≤ (1 - l) * (c - A.trace) := by
    rintro l ⟨l0, l1⟩
    have l2 : 0 ≤ 1 - l := by linarith
    set P := (1 - l) • S + l • Q with hPd
    have hP : P.PosDef := Matrix.PosDef.posSemidef_add (hS.smul l2) (hQ.smul l0)
    have hPL : driftG A G P = (1 - l) • driftG A G S + l • driftG A G Q := by
      simp only [driftG, hPd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      module
    have hf : Feasible A G D P := by
      refine ⟨hP, ?_, ?_⟩
      · rw [hPL]; exact (hL.smul l2).add (hQL.smul l0.le)
      · rw [hPd, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
        nlinarith
    have h1 := value_le hG hf
    rw [rateG] at h1
    have h2 := h P hP
    have uP := pd_unit hP
    have hN : (P⁻¹ * G * P⁻¹).PosSemidef := by
      have := PSD_conj hG P⁻¹
      rwa [pd_symm hP.inv] at this
    have h3 := trace_mul_nonneg hN (hQ.posSemidef.smul l0.le)
    have h4 : l • Q = P - (1 - l) • S := by rw [hPd]; abel
    rw [h4, Matrix.mul_sub, nonsing_inv_mul_cancel_right _ _ uP, trace_sub, Matrix.mul_smul,
      trace_smul, smul_eq_mul] at h3
    have h5 := mul_le_mul_of_nonneg_left h2 l2
    have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - 2 * l by linarith)
    nlinarith
  have t1 : Tendsto (fun l : ℝ => (1 - 2 * l) * (value A G D - A.trace)) (𝓝[>] 0)
      (𝓝 (value A G D - A.trace)) := by
    have : Continuous fun l : ℝ => (1 - 2 * l) * (value A G D - A.trace) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun l : ℝ => (1 - l) * (c - A.trace)) (𝓝[>] 0) (𝓝 (c - A.trace)) := by
    have : Continuous fun l : ℝ => (1 - l) * (c - A.trace) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto t1 t2 (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with l hl using key l hl)
  linarith

end TSUM
