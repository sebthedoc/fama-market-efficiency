import TSUM.Main

/-! # Small lemmas for joining with the probability layer -/

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the distortion bound as an upper limit gives hypothesis `hd` of `value_le_liminf` -/
theorem hd_of_limsup {f : ℝ → ℝ} {D : ℝ}
    (h : limsup (fun T : ℝ => ((f T : ℝ) : EReal)) atTop ≤ (D : EReal)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, f T ≤ D + ε := by
  intro ε hε
  have h1 : limsup (fun T : ℝ => ((f T : ℝ) : EReal)) atTop < ((D + ε : ℝ) : EReal) :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.2 (by linarith))
  filter_upwards [eventually_lt_of_limsup_lt h1] with T hT
  exact (EReal.coe_lt_coe_iff.1 hT).le

/-- the objective in the form with `B` -/
theorem rateG_input {κ : Type*} [Fintype κ] (A P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    rateG A (B * Bᵀ) P = A.trace + (1 / 2) * (Bᵀ * P⁻¹ * B).trace := by
  rw [rateG, Matrix.trace_mul_cycle Bᵀ, Matrix.trace_mul_comm]

/-- the hypotheses on `E` are not empty: `E_t = Q_t` (no observation at all) satisfies them -/
theorem errorFamily_gram (A : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    ErrorFamily A G (Gram A G) where
  nonneg _ ht := Gram_psd A hG ht
  le_gram t _ := by rw [sub_self]; exact .zero
  step s h _ _ := by rw [Gram_add, sub_self]; exact .zero

end TSUM

#print axioms TSUM.hd_of_limsup
#print axioms TSUM.rateG_input
#print axioms TSUM.errorFamily_gram
