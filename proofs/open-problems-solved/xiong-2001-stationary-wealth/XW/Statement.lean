import Mathlib

/-!
W. Xiong, Convergence trading with wealth effects, JFE 62 (2001): an equilibrium and a stationary
distribution of positive wealth. One asset, mean of noise trading `ybar = 0`.

A point of the state space is `p = (y, W)`: noise trading `y = p.1`, wealth `W = p.2 > 0`.
-/

open MeasureTheory Filter Topology

namespace XW

/-- The parameters: volatility of fundamentals, volatility and mean reversion of noise trading,
slope of the long-term investors' demand, interest rate, time preference. -/
structure Par where
  (σF σy lam k r ρ : ℝ)

/-- All parameters are positive and `ρ > r` (p. 261). -/
structure Par.Admissible (P : Par) : Prop where
  σF : 0 < P.σF
  σy : 0 < P.σy
  lam : 0 < P.lam
  k : 0 < P.k
  r : 0 < P.r
  ρ : P.r < P.ρ

/-- Partial derivatives in `y` and in `W`. -/
noncomputable def Dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)
noncomputable def DW (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- The states with positive wealth. -/
def pos : Set (ℝ × ℝ) := {p | 0 < p.2}

section
variable (P : Par) (X : ℝ × ℝ → ℝ)

/-- The amplification factor (14), `A = 1/(1 - k X X_W)`. -/
noncomputable def amp (p : ℝ × ℝ) : ℝ := 1/(1 - P.k*X p*DW X p)

/-- The left side of (C.4), p. 285, with `ybar = 0`. -/
noncomputable def C4 (p : ℝ × ℝ) : ℝ :=
  P.k*P.lam*p.1*(1 - Dy X p) + P.k*(P.r - P.ρ)*p.2*DW X p + P.r*P.k*(p.1 - X p)
    + P.k*P.σy^2/2*Dy (Dy X) p
    + P.k/2*(X p)^2*DW (DW X) p*((P.σF^2 + P.k^2*P.σy^2*(1 - Dy X p)^2)/(1 - P.k*X p*DW X p)^2)
    - P.k^2*P.σy^2*(X p*DW (Dy X) p*(1 - Dy X p)/(1 - P.k*X p*DW X p))
    - X p/p.2*((P.σF^2 + P.k^2*P.σy^2*(1 - Dy X p)^2)/(1 - P.k*X p*DW X p))

/-- An equilibrium: aggregate demand `X(y, W)` of the convergence traders.
* `eq` is (C.4), `amp_pos` says that the amplification is finite and positive;
* `zero` and `infinity` are the boundary conditions (26) and (28), locally uniformly in `y`;
* `growth` and the local uniformity of the limits are not in the print. Both follow from the
  sentence on p. 259 that `1 - X_y` is always between zero and one: see `PrintEquilibrium`.
The transversality condition is not used. -/
structure Equilibrium : Prop where
  smooth : ContDiffOn ℝ 2 X pos
  eq : ∀ p ∈ pos, C4 P X p = 0
  amp_pos : ∀ p ∈ pos, 0 < 1 - P.k*X p*DW X p
  zero : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → |X p| < ε
  infinity : ∀ R ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p ∈ pos, |p.1| ≤ R → M < p.2 → |X p - p.1| < ε
  growth : ∃ (C : ℝ) (m : ℕ), ∀ p ∈ pos, |X p| ≤ C*(1 + p.1^2)^m

/-- The print's own class: (26) and (28) as they stand, pointwise in `y`, and `0 ≤ X_y ≤ 1`, that is
"`1 - X_y` is always between zero and one" (p. 259). No condition is added to the print. -/
structure PrintEquilibrium : Prop where
  smooth : ContDiffOn ℝ 2 X pos
  eq : ∀ p ∈ pos, C4 P X p = 0
  amp_pos : ∀ p ∈ pos, 0 < 1 - P.k*X p*DW X p
  zero : ∀ y : ℝ, Tendsto (fun W => X (y, W)) (𝓝[>] 0) (𝓝 0)
  infinity : ∀ y : ℝ, Tendsto (fun W => X (y, W)) atTop (𝓝 y)
  slope : ∀ p ∈ pos, 0 ≤ Dy X p ∧ Dy X p ≤ 1

/-- Return volatility: the loadings on `dz_D` (A.7) and on `dz_y` (A.8). A rise of supply lowers
the price, hence the sign of the second. -/
noncomputable def sD (p : ℝ × ℝ) : ℝ := P.σF*amp P X p
noncomputable def sy (p : ℝ × ℝ) : ℝ := -(P.k*P.σy*(1 - Dy X p)*amp P X p)

/-- The squared Sharpe ratio, `(X/W)² (σ^Q)²` by (C.3). -/
noncomputable def sharpe2 (p : ℝ × ℝ) : ℝ := (X p/p.2)^2*((sD P X p)^2 + (sy P X p)^2)

/-- The generator of `(y, W)`:
`dy = -λ y dt + σ_y dz_y`,
`dW = (X μ^Q + (r - ρ) W) dt + X (s_D dz_D + s_y dz_y)`, (A.10) to (A.13), where
`μ^Q = (X/W) (σ^Q)²` by (C.3), so that the drift of `W` is `W (r - ρ + sharpe2)`, (22). -/
noncomputable def gen (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(P.lam*p.1)*Dy f p + p.2*(P.r - P.ρ + sharpe2 P X p)*DW f p
    + P.σy^2/2*Dy (Dy f) p
    + ((X p*sD P X p)^2 + (X p*sy P X p)^2)/2*DW (DW f) p
    + P.σy*(X p*sy P X p)*DW (Dy f) p

/-- A stationary law of `(y, W)` with positive wealth, without stochastic calculus: a probability
measure on the states with `W > 0` such that `∫ L f dμ = 0` for every `C²` function `f` with compact
support in `ℝ × (0, ∞)`.

Every law of a stationary solution has this property: if a process with values in `ℝ × (0, ∞)`
solves the model and has the law `μ` at all times, Ito's formula gives `E ∫_0^T L f dt = 0`, since
`L f` and the integrand of `dZ` are bounded on the support of `f`. So "no measure with this
property" says at least as much as "no stationary law". The converse is not claimed.

A stationary law with some mass at `W = 0`, restricted to `W > 0` and normalised, still has the
property, because the test functions vanish near `W = 0`. So it is enough to exclude measures on
the states with `W > 0`. The definition is not void for a trivial reason: `y` alone has the
stationary law `N(0, σ_y²/(2λ))`; only the wealth coordinate is refused below. -/
structure Stationary (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  positive : ∀ᵐ p ∂μ, p ∈ pos
  invariant : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ pos →
    ∫ p, gen P X f p ∂μ = 0

end

/-- The concrete claim: for these parameters no equilibrium has a stationary distribution of
positive wealth. -/
def NoStationaryWealth (P : Par) : Prop :=
  ∀ X : ℝ × ℝ → ℝ, Equilibrium P X → ¬ ∃ μ : Measure (ℝ × ℝ), Stationary P X μ

/-- The same for the print's own class. -/
def NoStationaryWealthPrint (P : Par) : Prop :=
  ∀ X : ℝ × ℝ → ℝ, PrintEquilibrium P X → ¬ ∃ μ : Measure (ℝ × ℝ), Stationary P X μ

end XW
