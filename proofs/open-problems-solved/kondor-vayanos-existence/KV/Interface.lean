import KV.Statement

/-!
# Shared interface for the `(X, W)` split of Kondor–Vayanos (2019)

Definitions only. Both parallel tracks import this file:
- Track A (`Dictionary`, `ExistX1–X3`, `Main`) constructs `IsX` and maps `(IsX, IsW)` to `KV.Params.IsSolution`.
- Track B (`TwoPoint`, `Bounds`, `ADecreasing`, `ExistW1–W2`) proves the two-point lemmas, constructs `IsW` from `IsX`, and establishes `w' < 0`, `w'' > 0`, `R` bounds, and monotonicity of `q`.
-/

open Filter Topology Set

namespace KV

namespace Params
variable (p : Params)

/-- `s = √(uᵀ Σ u) > 0`. -/
noncomputable def s : ℝ := Real.sqrt p.S

lemma s_pos : 0 < p.s := Real.sqrt_pos.mpr p.S_pos

/-- `Q_∞ = r + (ρ - r)/γ > 0`. -/
noncomputable def QInf : ℝ := p.r + (p.ρ - p.r) / p.γ

/-- `Q_0 = r + (ρ - r)/γ + (α² S / 2)(γ - 1)/γ²`. -/
noncomputable def Q0 : ℝ :=
  p.r + (p.ρ - p.r) / p.γ + p.α ^ 2 * p.S / 2 * (p.γ - 1) / p.γ ^ 2

/-- Constant `c_0` matching printed equation (27): `α c_0 = -r log r - α m + ρ - ρbar`. -/
noncomputable def c0 : ℝ :=
  (-p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / p.α

/-- Constant shift `b_∞ = c_0 / r - (ρ - r)/(α r)`. -/
noncomputable def bInf : ℝ := p.c0 / p.r - (p.ρ - p.r) / (p.α * p.r)

/-- `Z_∞ = α S / (2 r) = z (ρ - r)/(α r) > 0`. -/
noncomputable def ZInf : ℝ := p.α * p.S / (2 * p.r)

/-- Source `C(y) = e^{-y/γ} - (r/α) y + c_0` in equation (X). -/
noncomputable def Csrc (y : ℝ) : ℝ := Real.exp (-y / p.γ) - p.r / p.α * y + p.c0

/-- Reference function `X_0(y) = e^{-y/γ}/Q_∞ - y/α + b_∞`. -/
noncomputable def X0 (y : ℝ) : ℝ := Real.exp (-y / p.γ) / p.QInf - y / p.α + p.bInf

/-- Reference derivative `P_0(y) = -X_0'(y) = e^{-y/γ}/(γ Q_∞) + 1/α`. -/
noncomputable def P0 (y : ℝ) : ℝ := Real.exp (-y / p.γ) / (p.γ * p.QInf) + 1 / p.α

/-- Market price of risk `η(y) = s / (-X'(y))`. -/
noncomputable def eta (X : ℝ → ℝ) (y : ℝ) : ℝ := p.s / (-deriv X y)

/-- `b(y) = η(y)² / 2 = S / (2 (-X'(y))²)`. -/
noncomputable def bfun (X : ℝ → ℝ) (y : ℝ) : ℝ := p.S / (2 * (-deriv X y) ^ 2)

/-- Equation (X) at `y`: `(S/2)(X'' - X')/(X')² + (ρ - r) X' - r X + C(y) = 0`. -/
def EqX (X : ℝ → ℝ) (y : ℝ) : Prop :=
  p.S / 2 * (deriv (deriv X) y - deriv X y) / (deriv X y) ^ 2
    + (p.ρ - p.r) * deriv X y - p.r * X y + p.Csrc y = 0

/-- Equation (W) at `y`: `(η²/2)(w'' + w') + (ρ - r) w' - r w + e^{-y/γ} = 0`. -/
def EqW (X w : ℝ → ℝ) (y : ℝ) : Prop :=
  p.bfun X y * (deriv (deriv w) y + deriv w y)
    + (p.ρ - p.r) * deriv w y - p.r * w y + Real.exp (-y / p.γ) = 0

/-- `T(y) = e^{y/γ} w(y) = 1 / Q(y)`. -/
noncomputable def Tfun (w : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (y / p.γ) * w y

/-- `W_t(y) = e^y w(y)`. -/
noncomputable def Wtfun (w : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp y * w y

/-- `R(y) = -w(y) / w'(y) = A(w(y)) w(y)`. -/
noncomputable def Rfun (w : ℝ → ℝ) (y : ℝ) : ℝ := -w y / deriv w y

/-- `κ(y) = r + (ρ - r)/γ + b(y)(γ - 1)/γ²`, the zero-order coefficient in the `T`-equation. -/
noncomputable def kappa (X : ℝ → ℝ) (y : ℝ) : ℝ :=
  p.r + (p.ρ - p.r) / p.γ + p.bfun X y * (p.γ - 1) / p.γ ^ 2

/-- Solution of `(X)` with all properties used by Track B (`ExistW`, `Bounds`, `ADecreasing`)
and `Dictionary` / `Ends`. -/
structure IsX (X : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 X
  X'_neg : ∀ y, deriv X y < 0
  X''_pos : ∀ y, 0 < deriv (deriv X) y
  eqX : ∀ y, p.EqX X y
  X'_bot : Tendsto (fun y => -deriv X y) atBot atTop
  X'_top : Tendsto (fun y => -deriv X y) atTop (𝓝 (1 / p.α))
  Z_bot : Tendsto (fun y => X y - p.X0 y) atBot (𝓝 0)
  Z_top : Tendsto (fun y => X y - p.X0 y) atTop (𝓝 p.ZInf)
  Z'_bot : Tendsto (fun y => deriv X y - (-p.P0 y)) atBot (𝓝 0)
  b_rate : ∃ C > 0, ∀ᶠ y in atBot, p.bfun X y ≤ C * Real.exp (2 * y / p.γ)

/-- Solution of `(W)` for a given `X`, with all properties used by `Dictionary`, `Bounds`,
`ADecreasing`, and `Ends`. -/
structure IsW (X w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 w
  w_pos : ∀ y, 0 < w y
  w'_neg : ∀ y, deriv w y < 0
  eqW : ∀ y, p.EqW X w y
  w_bot : Tendsto w atBot atTop
  w_top : Tendsto w atTop (𝓝 0)
  T_bot : Tendsto (p.Tfun w) atBot (𝓝 (1 / p.QInf))
  T_top_large : ∀ K, 0 < K → p.G K = 0 → K < p.γ →
    Tendsto (p.Tfun w) atTop (𝓝 (1 / p.Q0))
  T_top_le : ∀ K, 0 < K → p.G K = 0 → p.γ ≤ K →
    Tendsto (p.Tfun w) atTop atTop
  R_bot : Tendsto (Rfun w) atBot (𝓝 p.γ)
  R_top_small : ∀ K, 0 < K → p.G K = 0 → p.γ < K →
    Tendsto (Rfun w) atTop (𝓝 K)
  R_top_ge : ∀ K, 0 < K → p.G K = 0 → K ≤ p.γ →
    Tendsto (Rfun w) atTop (𝓝 p.γ)

end Params

end KV
