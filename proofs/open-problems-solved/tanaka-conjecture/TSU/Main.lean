import TSU.Converse
import TSU.AttainMain
import TSUM.Bridge

/-!
# Conjecture 1 of Tanaka, Skoglund, Ugrinovskii (arXiv 1709.03026v1): `R*(D) = R(D)`

The statement is `TSU.Conjecture1` in `TSU/Statement.lean`; read that file to see what is claimed.
The theorem `TSU.conjecture1` below has that statement as its type and has no hypotheses.

In plain words: for a linear Gaussian source `dX = A X dt + B dW`, `X_0 = 0`, with `(A, B)`
controllable, no reproduction of the general causal class (GCR in the paper, an Itô equation driven by an
independent Wiener process) has a smaller information rate at distortion `D` than the linear
sensors `dY = C X dt + dV`.

The proof: both quantities equal the value of the matrix programme
`inf { tr A + (1/2) tr (P⁻¹ B Bᵀ) : P ≻ 0, A P + P Aᵀ + B Bᵀ ⪰ 0, tr P ≤ D }`.
-/

open MeasureTheory Matrix Set TSUM
open scoped ENNReal

namespace TSU

universe u

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X : ℝ → Ω → Vec n} {A B : Mat n}

/-- `R(D)` is at most the value of the matrix programme. -/
theorem R_le_value (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hc : Controllable A B) (hX : IsSource P A B W X) {D : ℝ} (hD : 0 < D) :
    R P A X V D ≤ ENNReal.ofReal (value A (B * Bᵀ) D) := by
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨S₀, h₀⟩ := feasible_nonempty hG hc.ctrb hD
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hlt : value A (B * Bᵀ) D < value A (B * Bᵀ) D + ε :=
    lt_add_of_pos_right _ (by exact_mod_cast hε)
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ h₀⟩ hlt
  have h1 := R_le_rate hW hV hI hc hX hS.1 hS.2.1 hS.2.2
  rw [rate, ← rateG_input] at h1
  calc R P A X V D ≤ ENNReal.ofReal (rateG A (B * Bᵀ) S) := h1
    _ ≤ ENNReal.ofReal (value A (B * Bᵀ) D + ε) := ENNReal.ofReal_le_ofReal h.le
    _ ≤ ENNReal.ofReal (value A (B * Bᵀ) D) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ = _ := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Conjecture 1 is true.** -/
theorem conjecture1 : Conjecture1.{u} := by
  intro n Ω mΩ P hP F W V X A B hW hV hI hc hX D hD
  exact le_antisymm (Rstar_le_R hV hX D)
    ((R_le_value hW hV hI hc hX hD).trans (value_le_Rstar hW hV hX hc hD))

/-- Both rates are the value of the matrix programme (the formula of the paper's Theorem 2). -/
theorem R_eq_value (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hc : Controllable A B) (hX : IsSource P A B W X) {D : ℝ} (hD : 0 < D) :
    R P A X V D = ENNReal.ofReal (value A (B * Bᵀ) D) :=
  le_antisymm (R_le_value hW hV hI hc hX hD)
    ((value_le_Rstar hW hV hX hc hD).trans (Rstar_le_R hV hX D))

end TSU

#check (TSU.conjecture1 : TSU.Conjecture1)
#print axioms TSU.conjecture1
#print axioms TSU.R_eq_value
