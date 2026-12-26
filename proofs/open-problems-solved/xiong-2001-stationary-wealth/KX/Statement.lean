import XW.Statement

/-!
A. S. Kyle and W. Xiong, Contagion as a wealth effect, JF 56 (2001): an equilibrium and a stationary
distribution of positive wealth. Two risky assets A and B, noise trading in A only.

A point of the state space is `p = (θ, W)`: noise trading `θ = p.1`, wealth `W = p.2 > 0`. From the
one-asset file we take only `Dy`, `DW` (partial derivatives in the first and the second variable) and
`pos` (the states with `W > 0`). Numbers in brackets are those of the print.
-/

open MeasureTheory Filter Topology XW

namespace KX

/-- The parameters: volatility of fundamentals `σ_F`, of noise trading `σ_θ`; mean reversion `λ_θ` and
mean `θbar` of noise trading; the fixed supply `θbar_B` of asset B; slopes `k_A`, `k_B` of the long-term
investors' demand; interest rate, time preference. Fundamentals are independent (p. 1406): `φ_F = 0`. -/
structure Par where
  (σF σ lam θbar θB kA kB r ρ : ℝ)

/-- What is assumed: no condition on the means `θbar` and `θbar_B`; `ρ > r` (p. 1415). -/
structure Par.Admissible (P : Par) : Prop where
  σF : 0 < P.σF
  σ : 0 < P.σ
  lam : 0 < P.lam
  kA : 0 < P.kA
  kB : 0 < P.kB
  r : 0 < P.r
  ρ : P.r < P.ρ

noncomputable section
variable (P : Par) (XA XB : ℝ × ℝ → ℝ)

/-- (23), (A20): the wealth amplification factor. -/
def amp (p : ℝ × ℝ) : ℝ := 1/(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p)

/-! Loadings of the returns. `sAB` is the loading of asset B on the shock `dz_A`, as in the print. -/

/-- (A11) -/
def sAA (p : ℝ × ℝ) : ℝ := P.σF*(1 - P.kB*XB p*DW XB p)*amp P XA XB p
/-- (A12) -/
def sBA (p : ℝ × ℝ) : ℝ := P.σF*P.kA*XB p*DW XA p*amp P XA XB p
/-- (A13) -/
def suA (p : ℝ × ℝ) : ℝ :=
  -(P.kA*P.σ*((1 - Dy XA p)*(1 - P.kB*XB p*DW XB p) - P.kB*DW XA p*XB p*Dy XB p)*amp P XA XB p)
/-- (A16) -/
def sAB (p : ℝ × ℝ) : ℝ := P.σF*P.kB*XA p*DW XB p*amp P XA XB p
/-- (A17) -/
def sBB (p : ℝ × ℝ) : ℝ := P.σF*(1 - P.kA*XA p*DW XA p)*amp P XA XB p
/-- (A18) -/
def suB (p : ℝ × ℝ) : ℝ :=
  P.kB*P.σ*(Dy XB p*(1 - P.kA*XA p*DW XA p) - P.kA*XA p*DW XB p*(1 - Dy XA p))*amp P XA XB p

/-- (A26) to (A28): loadings of wealth. -/
def sAW (p : ℝ × ℝ) : ℝ := XA p*sAA P XA XB p + XB p*sAB P XA XB p
def sBW (p : ℝ × ℝ) : ℝ := XA p*sBA P XA XB p + XB p*sBB P XA XB p
def suW (p : ℝ × ℝ) : ℝ := XA p*suA P XA XB p + XB p*suB P XA XB p
/-- The square of (A29), `φ_F = 0`. -/
def varW (p : ℝ × ℝ) : ℝ := (sAW P XA XB p)^2 + (sBW P XA XB p)^2 + (suW P XA XB p)^2

/-- (A14) with `C = ρ W` (C3). -/
def mA (p : ℝ × ℝ) : ℝ :=
  amp P XA XB p*(P.kA*P.lam*(p.1 - P.θbar)
        *((1 - Dy XA p)*(1 - P.kB*XB p*DW XB p) - P.kB*DW XA p*XB p*Dy XB p)
      + P.kA*DW XA p*(P.r*p.2 - P.ρ*p.2)
      + P.r*P.kA*(1 - P.kB*XB p*DW XB p)*(p.1 - XA p)
      + P.r*P.kA*P.kB*DW XA p*XB p*(P.θB - XB p))
    + P.kA*P.σ^2/2*(Dy (Dy XA) p*(1 - P.kB*XB p*DW XB p)
        + P.kB*DW XA p*XB p*Dy (Dy XB) p)*amp P XA XB p
    + P.kA*varW P XA XB p/2*(DW (DW XA) p*(1 - P.kB*XB p*DW XB p)
        + P.kB*DW XA p*XB p*DW (DW XB) p)*amp P XA XB p
    + P.kA*P.σ*suW P XA XB p*(DW (Dy XA) p*(1 - P.kB*XB p*DW XB p)
        + P.kB*DW XA p*XB p*DW (Dy XB) p)*amp P XA XB p

/-- (A19) with `C = ρ W` (C3). -/
def mB (p : ℝ × ℝ) : ℝ :=
  amp P XA XB p*(-(P.kB*P.lam*(p.1 - P.θbar)
        *(Dy XB p*(1 - P.kA*XA p*DW XA p) - P.kA*XA p*DW XB p*(1 - Dy XA p)))
      + P.kB*DW XB p*(P.r*p.2 - P.ρ*p.2)
      + P.r*P.kB*(1 - P.kA*XA p*DW XA p)*(P.θB - XB p)
      + P.r*P.kA*P.kB*XA p*DW XB p*(p.1 - XA p))
    + P.kB*P.σ^2/2*(Dy (Dy XB) p*(1 - P.kA*XA p*DW XA p)
        + P.kA*XA p*Dy (Dy XA) p*DW XB p)*amp P XA XB p
    + P.kB*varW P XA XB p/2*(DW (DW XB) p*(1 - P.kA*XA p*DW XA p)
        + P.kA*XA p*DW (DW XA) p*DW XB p)*amp P XA XB p
    + P.kB*P.σ*suW P XA XB p*(DW (Dy XB) p*(1 - P.kA*XA p*DW XA p)
        + P.kA*XA p*DW (Dy XA) p*DW XB p)*amp P XA XB p

/-- (A21), (A22): volatilities of the returns. -/
def volA (p : ℝ × ℝ) : ℝ := √((sAA P XA XB p)^2 + (sBA P XA XB p)^2 + (suA P XA XB p)^2)
def volB (p : ℝ × ℝ) : ℝ := √((sAB P XA XB p)^2 + (sBB P XA XB p)^2 + (suB P XA XB p)^2)
/-- (A23): the correlation of the returns. The print has `s_BA s_AB` for the second product, a
misprint for `s_BA s_BB`: the covariance on the shock `dz_B` is the product of the two loadings on it.
The corrected formula is used here; the printed one gives other numbers. -/
def corr (p : ℝ × ℝ) : ℝ :=
  1/(volA P XA XB p*volB P XA XB p)
    *(sAA P XA XB p*sAB P XA XB p + sBA P XA XB p*sBB P XA XB p + suA P XA XB p*suB P XA XB p)

/-- An equilibrium with the properties the paper describes, and none besides. That the amplification
factor is at least one is the paper's observation on its equilibrium, not a condition in its definition.
* `eqA`, `eqB` are (C4), (C5), the optimal rules (34), (35) at the fixed point (37), (38);
* `amp_ge`: the amplification factor "is always larger than 1" (p. 1413), "equals one when
  convergence traders have either zero or infinite wealth" (p. 1421); `1 ≤` instead of `1 <` makes
  the class larger. It contains that the factor is finite, since `1/0 = 0` here;
* the four limits are (40) to (43), for each `θ`.
The transversality condition is not used. -/
structure PrintEquilibrium : Prop where
  smoothA : ContDiffOn ℝ 2 XA pos
  smoothB : ContDiffOn ℝ 2 XB pos
  eqA : ∀ p ∈ pos, XA p = p.2/(1 - (corr P XA XB p)^2)
    *(mA P XA XB p/(volA P XA XB p)^2
      - corr P XA XB p*(mB P XA XB p/(volA P XA XB p*volB P XA XB p)))
  eqB : ∀ p ∈ pos, XB p = p.2/(1 - (corr P XA XB p)^2)
    *(mB P XA XB p/(volB P XA XB p)^2
      - corr P XA XB p*(mA P XA XB p/(volA P XA XB p*volB P XA XB p)))
  amp_ge : ∀ p ∈ pos, 1 ≤ amp P XA XB p
  zeroA : ∀ θ : ℝ, Tendsto (fun W => XA (θ, W)) (𝓝[>] 0) (𝓝 0)
  zeroB : ∀ θ : ℝ, Tendsto (fun W => XB (θ, W)) (𝓝[>] 0) (𝓝 0)
  infinityA : ∀ θ : ℝ, Tendsto (fun W => XA (θ, W)) atTop (𝓝 θ)
  infinityB : ∀ θ : ℝ, Tendsto (fun W => XB (θ, W)) atTop (𝓝 P.θB)

/-- The generator of `(θ, W)`: `dθ = -λ (θ - θbar) dt + σ dz_θ` (9),
`dW = m_W dt + s_AW dz_A + s_BW dz_B + s_uW dz_θ` (A24), `m_W = X_A m_A + X_B m_B + r W - ρ W` (A25). -/
def gen (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(P.lam*(p.1 - P.θbar))*Dy f p
    + (XA p*mA P XA XB p + XB p*mB P XA XB p + P.r*p.2 - P.ρ*p.2)*DW f p
    + P.σ^2/2*Dy (Dy f) p + varW P XA XB p/2*DW (DW f) p + P.σ*suW P XA XB p*DW (Dy f) p

/-- A stationary law of `(θ, W)` with positive wealth: a probability measure on the states with
`W > 0` such that `∫ L f dμ = 0` for every `C²` function `f` with compact support in `ℝ × (0, ∞)`.
Every law of a stationary solution has this property (Ito's formula, bounded integrands); the
converse is not claimed. See `XW.Stationary`. -/
structure Stationary (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  positive : ∀ᵐ p ∂μ, p ∈ pos
  invariant : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ pos →
    ∫ p, gen P XA XB f p ∂μ = 0

end

/-- For these parameters no equilibrium has a stationary distribution of positive wealth. -/
def NoStationaryWealth (P : Par) : Prop :=
  ∀ XA XB : ℝ × ℝ → ℝ, PrintEquilibrium P XA XB →
    ¬ ∃ μ : Measure (ℝ × ℝ), Stationary P XA XB μ

end KX
