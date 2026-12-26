import TSUM.MInt

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The exponential -/

theorem Phi_zero (A : Matrix ι ι ℝ) : Phi A 0 = 1 := by simp [Phi]

theorem Phi_add (A : Matrix ι ι ℝ) (s t : ℝ) : Phi A (s + t) = Phi A s * Phi A t := by
  rw [Phi, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

theorem Phi_transpose (A : Matrix ι ι ℝ) (s : ℝ) : (Phi A s)ᵀ = Phi Aᵀ s := by
  rw [Phi, Phi, ← Matrix.exp_transpose, transpose_smul]

theorem Phi_neg_mul (A : Matrix ι ι ℝ) (s : ℝ) : Phi A (-s) * Phi A s = 1 := by
  rw [← Phi_add, neg_add_cancel, Phi_zero]

theorem Phi_mul_neg (A : Matrix ι ι ℝ) (s : ℝ) : Phi A s * Phi A (-s) = 1 := by
  rw [← Phi_add, add_neg_cancel, Phi_zero]

section Deriv
open scoped Matrix.Norms.Operator

theorem hasDerivAt_Phi (A : Matrix ι ι ℝ) (t : ℝ) : HasDerivAt (Phi A) (A * Phi A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem hasDerivAt_Phi' (A : Matrix ι ι ℝ) (t : ℝ) : HasDerivAt (Phi A) (Phi A t * A) t :=
  hasDerivAt_exp_smul_const A t

theorem hasDerivAt_entry {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t : ℝ}
    (h : HasDerivAt F F' t) (i j : ι) : HasDerivAt (fun s => F s i j) (F' i j) t :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt (x := F t)).comp_hasDerivAt t h

/-- derivative of `e^{sA} S e^{sAᵀ}` -/
theorem hasDerivAt_conj (A S : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => (Phi A s * S * (Phi A s)ᵀ) i j)
      ((A * (Phi A t * S * (Phi A t)ᵀ) + (Phi A t * S * (Phi A t)ᵀ) * Aᵀ) i j) t := by
  have h1 := ((hasDerivAt_Phi A t).mul_const S).mul (hasDerivAt_Phi' Aᵀ t)
  have h2 := hasDerivAt_entry h1 i j
  simp only [Phi_transpose]
  have e : A * (Phi A t * S * Phi Aᵀ t) + Phi A t * S * Phi Aᵀ t * Aᵀ
      = A * Phi A t * S * Phi Aᵀ t + Phi A t * S * (Phi Aᵀ t * Aᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  exact h2

end Deriv

theorem continuous_Phi (A : Matrix ι ι ℝ) : Continuous (Phi A) := by
  open scoped Matrix.Norms.Operator in
  exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_Phi A t).continuousAt

theorem continuous_conj (A S : Matrix ι ι ℝ) :
    Continuous fun s => Phi A s * S * (Phi A s)ᵀ :=
  ((continuous_Phi A).matrix_mul continuous_const).matrix_mul (continuous_Phi A).matrix_transpose

omit [DecidableEq ι] in
theorem _root_.Continuous.mInt {F : ℝ → Matrix ι ι ℝ} (h : Continuous F) (a b : ℝ) : MInt F a b :=
  fun i j => (h.matrix_elem i j).intervalIntegrable a b

end TSUM
