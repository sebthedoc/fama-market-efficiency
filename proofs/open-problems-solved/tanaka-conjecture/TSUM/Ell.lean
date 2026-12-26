import TSUM.Gram

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # 5.2 and the affine form of `l_δ` -/

theorem Phi_isUnit (A : Matrix ι ι ℝ) (t : ℝ) : IsUnit (Phi A t) := Matrix.isUnit_exp _

theorem conj_posDef (A : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) (δ : ℝ) :
    (Phi A δ * P * (Phi A δ)ᵀ).PosDef := by
  have := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := P) (Phi_isUnit A δ)).2 hP
  simpa [star_eq_conjTranspose] using this

theorem Vmat_posDef (A : Matrix ι ι ℝ) {G P : Matrix ι ι ℝ} (hG : G.PosSemidef) (hP : P.PosDef)
    {δ : ℝ} (hδ : 0 ≤ δ) : (Vmat A G P δ).PosDef :=
  (conj_posDef A hP δ).add_posSemidef (Gram_psd A hG hδ)

/-- 5.2: `M ⪰ 0` -/
theorem Mmat_psd (A : Matrix ι ι ℝ) {G P : Matrix ι ι ℝ} (hG : G.PosSemidef) (hP : P.PosDef)
    {δ : ℝ} (hδ : 0 ≤ δ) : (Mmat A G P δ).PosSemidef := by
  have h := inv_antitone (conj_posDef A hP δ) (Vmat_posDef A hG hP hδ)
    (by rw [Vmat, add_sub_cancel_left]; exact Gram_psd A hG hδ)
  have h2 := PSD_conj h (Phi A δ)ᵀ
  have uΦ : IsUnit (Phi A δ).det := (Matrix.isUnit_iff_isUnit_det _).1 (Phi_isUnit A δ)
  have uΦ' : IsUnit ((Phi A δ)ᵀ).det := by rwa [det_transpose]
  have e : (Phi A δ)ᵀ * (Phi A δ * P * (Phi A δ)ᵀ)⁻¹ * Phi A δ = P⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ uΦ', Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ uΦ, Matrix.mul_one]
  rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, e] at h2
  exact h2

/-- `l_δ` is affine: `l_δ(E) = l_δ(0) - (1/2) tr (M E)` -/
theorem elld_affine (A G P : Matrix ι ι ℝ) (δ : ℝ) (E : Matrix ι ι ℝ) :
    elld A G P δ E = elld A G P δ 0 - (1 / 2) * (Mmat A G P δ * E).trace := by
  have e : ((Vmat A G P δ)⁻¹ * (Phi A δ * E * (Phi A δ)ᵀ)).trace
      = ((Phi A δ)ᵀ * (Vmat A G P δ)⁻¹ * Phi A δ * E).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [elld, Mmat, Matrix.mul_add, trace_add, Matrix.sub_mul, trace_sub, e, Matrix.mul_zero,
    Matrix.zero_mul, trace_zero]
  ring

end TSUM
