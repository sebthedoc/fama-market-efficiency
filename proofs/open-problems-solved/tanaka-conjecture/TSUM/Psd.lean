import TSUM.Defs

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # Loewner order: inverse, trace, log-determinant -/

omit [DecidableEq ι] in
theorem PSD_conj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : Matrix ι ι ℝ) :
    (L * S * Lᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same L

omit [DecidableEq ι] in
theorem symm_of_psd {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : Sᵀ = S := by
  have := hS.isHermitian
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq ι] in
theorem psd_iff {S : Matrix ι ι ℝ} (hS : Sᵀ = S) :
    S.PosSemidef ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ S *ᵥ x := by
  constructor
  · intro h x; simpa using h.dotProduct_mulVec_nonneg x
  · intro h
    exact .of_dotProduct_mulVec_nonneg (by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial])
      (fun x => by simpa using h x)

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem psd_factor {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : ∃ R : Matrix ι ι ℝ, S = Rᵀ * R := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  exact ⟨R, by rw [hR, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

theorem pd_unit {P : Matrix ι ι ℝ} (hP : P.PosDef) : IsUnit P.det :=
  (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit

theorem pd_symm {P : Matrix ι ι ℝ} (hP : P.PosDef) : Pᵀ = P := symm_of_psd hP.posSemidef

omit [DecidableEq ι] in
/-- `tr (S N) ≥ 0` for `S, N ⪰ 0` -/
theorem trace_mul_nonneg {S N : Matrix ι ι ℝ} (hS : S.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (S * N).trace := by
  classical
  obtain ⟨R, hR⟩ := psd_factor hS
  rw [hR, ← Matrix.trace_mul_cycle]
  exact (PSD_conj hN R).trace_nonneg

/-- the inverse is antitone: `0 ≺ P ⪯ W` gives `W⁻¹ ⪯ P⁻¹` -/
theorem inv_antitone {P W : Matrix ι ι ℝ} (hP : P.PosDef) (hW : W.PosDef)
    (h : (W - P).PosSemidef) : (P⁻¹ - W⁻¹).PosSemidef := by
  have uP := pd_unit hP
  have uW := pd_unit hW
  have hWi : (W⁻¹)ᵀ = W⁻¹ := pd_symm hW.inv
  -- `P⁻¹ - W⁻¹ = (P⁻¹ - W⁻¹) P (P⁻¹ - W⁻¹) + W⁻¹ (W - P) W⁻¹`
  have hs : (P⁻¹ - W⁻¹)ᵀ = P⁻¹ - W⁻¹ := by rw [transpose_sub, pd_symm hP.inv, hWi]
  have e : P⁻¹ - W⁻¹ = (P⁻¹ - W⁻¹) * P * (P⁻¹ - W⁻¹)ᵀ + W⁻¹ * (W - P) * (W⁻¹)ᵀ := by
    rw [hs, hWi]
    have a1 : P⁻¹ * P = 1 := nonsing_inv_mul _ uP
    have a2 : W⁻¹ * W = 1 := nonsing_inv_mul _ uW
    have a3 : P * P⁻¹ = 1 := mul_nonsing_inv _ uP
    calc P⁻¹ - W⁻¹ = P⁻¹ - W⁻¹ - (1 * W⁻¹ - W⁻¹ * P * W⁻¹) + (1 * W⁻¹ - W⁻¹ * P * W⁻¹) := by abel
      _ = _ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, a1, a2, Matrix.one_mul]
        rw [Matrix.mul_assoc W⁻¹ P P⁻¹, a3, Matrix.mul_one]
  rw [e]
  exact (PSD_conj hP.posSemidef _).add (PSD_conj h _)

/-- `log det X ≤ tr X - d` -/
theorem log_det_le {X : Matrix ι ι ℝ} (hX : X.PosDef) :
    Real.log X.det ≤ X.trace - Fintype.card ι := by
  have h1 : X.det = ∏ i, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.det_eq_prod_eigenvalues
  have h2 : X.trace = ∑ i, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.trace_eq_sum_eigenvalues
  have hp : ∀ i, 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos
  rw [h1, h2, Real.log_prod (fun i _ => (hp i).ne')]
  calc ∑ i, Real.log (hX.isHermitian.eigenvalues i)
      ≤ ∑ i, (hX.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hp i)
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- `log det W - log det P ≥ d - tr (W⁻¹ P)` -/
theorem log_det_sub_ge {P W : Matrix ι ι ℝ} (hP : P.PosDef) (hW : W.PosDef) :
    (Fintype.card ι : ℝ) - (W⁻¹ * P).trace ≤ Real.log W.det - Real.log P.det := by
  obtain ⟨R, hR⟩ := psd_factor hW.inv.posSemidef
  have hdR : W⁻¹.det = R.det * R.det := by rw [hR, det_mul, det_transpose]
  have hWd : W⁻¹.det = (W.det)⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hRu : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have := hW.inv.det_pos
    rw [hdR, h0] at this; simp at this
  have hX : (R * P * Rᵀ).PosDef := by
    have := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := P) hRu).2 hP
    simpa [star_eq_conjTranspose] using this
  have h := log_det_le hX
  have e1 : (R * P * Rᵀ).det = (W.det)⁻¹ * P.det := by
    rw [det_mul, det_mul, det_transpose, ← hWd, hdR]; ring
  have e2 : (R * P * Rᵀ).trace = (W⁻¹ * P).trace := by rw [Matrix.trace_mul_cycle, ← hR]
  rw [e1, e2, Real.log_mul (inv_ne_zero hW.det_pos.ne') hP.det_pos.ne', Real.log_inv] at h
  linarith

/-- the log-determinant is monotone -/
theorem log_det_mono {P W : Matrix ι ι ℝ} (hP : P.PosDef) (hW : W.PosDef)
    (h : (W - P).PosSemidef) : Real.log P.det ≤ Real.log W.det := by
  have h1 := log_det_sub_ge hP hW
  have h2 := trace_mul_nonneg hW.inv.posSemidef h
  rw [Matrix.mul_sub, nonsing_inv_mul _ (pd_unit hW), trace_sub, trace_one] at h2
  linarith

end TSUM
