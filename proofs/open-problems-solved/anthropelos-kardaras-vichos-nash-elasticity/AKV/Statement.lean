import Mathlib

/-!
M. Anthropelos, C. Kardaras, G. Vichos, Effective risk aversion in thin risk-sharing markets,
Mathematical Finance 30 (2020), arXiv:1707.05096v2: the game of submitted elasticities.

Footnote 3, p. 16: "We conjecture that Theorem 3.4 is true in all cases", that is, there is exactly one
Nash equilibrium without the condition (3.3) that at most one beta is above one.
Numbers in brackets and pages are those of the arXiv version.
-/

open Matrix
open scoped ENNReal

noncomputable section

namespace AKV

/-- A market (Section 1.2): traders `I`, securities `K`, the covariance matrix `C` of the payoffs, of
full rank; `a i = C⁻¹ Cov(E_i, S)`; the risk tolerances `δ i > 0`; `a_I ≠ 0` (p. 10, the case `a_I = 0`
is Remark 3.2). The Gaussian laws enter only through the certainty equivalent `util`. -/
structure Market (I K : Type*) [Fintype I] [Fintype K] where
  C : Matrix K K ℝ
  C_pos : C.PosDef
  a : I → K → ℝ
  δ : I → ℝ
  δ_pos : ∀ i, 0 < δ i
  aI_ne : ∑ i, a i ≠ 0

variable {I K : Type*} [Fintype I] [Fintype K] (M : Market I K)

namespace Market

/-- `⟨x, C y⟩`. -/
def ip (x y : K → ℝ) : ℝ := x ⬝ᵥ M.C *ᵥ y

/-- `a_I`. -/
def aI : K → ℝ := ∑ i, M.a i

/-- (1.5): the beta of trader `i`. -/
def β (i : I) : ℝ := M.ip M.aI (M.a i)/M.ip M.aI M.aI

/-- `U_i(E_i + ⟨q, S - p⟩) - u_i` (p. 8): the gain in certainty equivalent from the position `q` bought
at the prices `p`. -/
def util (i : I) (q p : K → ℝ) : ℝ :=
  -(M.ip q (M.a i)/M.δ i) - M.ip q q/(2*M.δ i) - p ⬝ᵥ q

/-- The share `θ_i/θ_I`, with the convention under (3.1): it is 1 if `θ_i = ∞`. (It is 0 if only
`θ_{-i}` is infinite.) -/
def share (y x : ℝ≥0∞) : ℝ := if y = ⊤ then 1 else (y/(y+x)).toReal

/-- Prices `-(1/θ_I) C a_I` for the total elasticity `z = θ_I`; `1/∞ = 0`. -/
def price (z : ℝ≥0∞) : K → ℝ := -((z⁻¹).toReal • M.C *ᵥ M.aI)

/-- The allocation `(θ_i/θ_I) a_I - a_i`. -/
def alloc (i : I) (y x : ℝ≥0∞) : K → ℝ := share y x • M.aI - M.a i

/-- `V_i(y; x) - u_i`: the payoff of trader `i` who submits the elasticity `y ∈ [0, ∞]` when the
elasticities of the others add up to `x ∈ [0, ∞]` (pp. 11, 12, 15).

If `y = x = 0`, the total elasticity is zero, the constant demands do not add up to zero and no price
clears the market. The print does not say what the payoff is; here there is no trade then, so the gain
is 0. It only occurs as a deviation. -/
def V (i : I) (y x : ℝ≥0∞) : ℝ :=
  if y + x = 0 then 0 else M.util i (M.alloc i y x) (M.price (y+x))

/-- `y` is a best choice of trader `i` against `x`: (2.2). -/
def IsMax (i : I) (x y : ℝ≥0∞) : Prop := ∀ z : ℝ≥0∞, M.V i z x ≤ M.V i y x

/-- Best response to `x`, `θ_i^r(x)` of the print. For `x < ∞` it is (2.2). For `x = ∞` all finite
`y` give the same payoff (price 0, position `-a_i`), so the payoffs alone do not determine it; the
print sets `θ_i^r(∞) = δ_i (1 + β_i)⁺`, "taking the limit as `θ_{-i} → ∞`" (2.6), and so do we. With
the payoffs alone Theorem 3.4 itself would fail (`ineq_not_unique` in Reader.lean). -/
def IsBR (i : I) (x y : ℝ≥0∞) : Prop :=
  if x = ⊤ then y = ENNReal.ofReal (M.δ i*max 0 (1 + M.β i)) else M.IsMax i x y

/-- Definition 3.1: a vector of elasticities in `[0, ∞]`, not all zero, each a best response to the
sum of the others ("fixed points of these responses", p. 15). -/
def IsNash [DecidableEq I] (θ : I → ℝ≥0∞) : Prop :=
  0 < ∑ i, θ i ∧ ∀ i, M.IsBR i (∑ j ∈ Finset.univ.erase i, θ j) (θ i)

end Market

/-- The conjecture: for any finite number `n ≥ 2` of traders and any data there is exactly one Nash
equilibrium. -/
def Conjecture : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [Nontrivial I] (M : Market I K),
    ∃! θ : I → ℝ≥0∞, M.IsNash θ

end AKV
