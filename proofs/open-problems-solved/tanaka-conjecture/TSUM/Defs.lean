import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Matrix layer: definitions

`A`, `G` are real square matrices, `G` positive semidefinite (`G = B Bᵀ` in the paper).
All integrals of matrices are taken entry by entry, so no norm on matrices occurs in a statement.
-/

open Matrix MeasureTheory

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Φ_h = e^{hA}`. -/
noncomputable def Phi (A : Matrix ι ι ℝ) (h : ℝ) : Matrix ι ι ℝ := NormedSpace.exp (h • A)

/-- `Q_h = ∫₀ʰ e^{sA} G e^{sAᵀ} ds`, entry by entry. -/
noncomputable def Gram (A G : Matrix ι ι ℝ) (h : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ s in (0 : ℝ)..h, (Phi A s * G * (Phi A s)ᵀ) i j

/-- `A P + P Aᵀ + G`. -/
def driftG (A G P : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * P + P * Aᵀ + G

/-- `r(P) = tr A + (1/2) tr (P⁻¹ G)`. -/
noncomputable def rateG (A G P : Matrix ι ι ℝ) : ℝ := A.trace + (1 / 2) * (P⁻¹ * G).trace

/-- Feasible set of the programme: `P ≻ 0`, `A P + P Aᵀ + G ⪰ 0`, `tr P ≤ D`. -/
def Feasible (A G : Matrix ι ι ℝ) (D : ℝ) (P : Matrix ι ι ℝ) : Prop :=
  P.PosDef ∧ (driftG A G P).PosSemidef ∧ P.trace ≤ D

/-- Value of the programme: infimum of `r(P)` over the feasible `P`. -/
noncomputable def value (A G : Matrix ι ι ℝ) (D : ℝ) : ℝ := sInf (rateG A G '' {P | Feasible A G D P})

/-- `(A, G)` is controllable: `G (Aᵀ)ᵏ v = 0` for all `k` only for `v = 0`. -/
def Ctrb (A G : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ k : ℕ, G *ᵥ ((Aᵀ ^ k) *ᵥ v) = 0) → v = 0

/-- `Ē_T = (1/T) ∫₀ᵀ E_t dt`, entry by entry. -/
noncomputable def avg (E : ℝ → Matrix ι ι ℝ) (T : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => T⁻¹ * ∫ t in (0 : ℝ)..T, E t i j

/-- `V = Φ_δ P Φ_δᵀ + Q_δ`. -/
noncomputable def Vmat (A G P : Matrix ι ι ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  Phi A δ * P * (Phi A δ)ᵀ + Gram A G δ

/-- `M = P⁻¹ - Φ_δᵀ V⁻¹ Φ_δ`. -/
noncomputable def Mmat (A G P : Matrix ι ι ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  P⁻¹ - (Phi A δ)ᵀ * (Vmat A G P δ)⁻¹ * Phi A δ

/-- `l_δ(E)` of section 5. -/
noncomputable def elld (A G P : Matrix ι ι ℝ) (δ : ℝ) (E : Matrix ι ι ℝ) : ℝ :=
  (1 / 2) * Real.log (Vmat A G P δ).det - (1 / 2) * Real.log P.det
    + (1 / 2) * ((Vmat A G P δ)⁻¹ * (Phi A δ * E * (Phi A δ)ᵀ + Gram A G δ)).trace
    - (1 / 2) * (P⁻¹ * E).trace

/-- The right side of (5.3), with `n = ⌊T/δ⌋ - 1` and `d` the dimension. -/
noncomputable def rhs53 (A G P : Matrix ι ι ℝ) (δ T : ℝ) (Ebar : Matrix ι ι ℝ) : ℝ :=
  ((⌊T / δ⌋₊ : ℝ) - 2) * elld A G P δ 0 - T / (2 * δ) * (Mmat A G P δ * Ebar).trace
    + (1 / 2) * Real.log (Gram A G δ).det + (Fintype.card ι : ℝ) / 2
    - (Fintype.card ι : ℝ) / 2 * Real.log T - Ebar.trace / (2 * δ)

/-- What the probability layer must give on the error matrices: 2.4 and 2.2. -/
structure ErrorFamily (A G : Matrix ι ι ℝ) (E : ℝ → Matrix ι ι ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → (E t).PosSemidef
  le_gram : ∀ t, 0 ≤ t → (Gram A G t - E t).PosSemidef
  step : ∀ s h, 0 ≤ s → 0 ≤ h →
    (Phi A h * E s * (Phi A h)ᵀ + Gram A G h - E (s + h)).PosSemidef

end TSUM
