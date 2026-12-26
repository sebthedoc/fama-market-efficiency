import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Kondor and Vayanos (2019), long-lived hedgers: what is to be proved

Print: Journal of Finance 74(3), 2019, equations (26), (27), (28) and Theorem 1; the same in the
draft of 29 March 2018, equations (3.21), (3.22), (3.23) and Theorem 3.1, pp. 14-16.
This file has definitions and the statement only. It is fixed: change it only with the lead's word.
See LEAN_STATEMENT.md for the comparison with the print.
-/

open Filter Topology Set

namespace KV

/-- The parameters of the print. `S` is `uᵀ Σ u` and `m` is `uᵀ D̄`; nothing else of `u, Σ, D̄` enters. -/
structure Params where
  r : ℝ
  ρ : ℝ
  ρbar : ℝ
  α : ℝ
  γ : ℝ
  S : ℝ
  m : ℝ
  r_pos : 0 < r
  r_lt_ρ : r < ρ
  α_pos : 0 < α
  γ_pos : 0 < γ
  S_pos : 0 < S

namespace Params
variable (p : Params)

/-- `z = α² uᵀΣu / (2(ρ - r))`, equation (3.20) of the draft. -/
noncomputable def z : ℝ := p.α ^ 2 * p.S / (2 * (p.ρ - p.r))

/-- `G(x) = 1 - x - (x/z)(r x/(ρ - r) + 1)`, equation (28). -/
noncomputable def G (x : ℝ) : ℝ := 1 - x - x / p.z * (p.r * x / (p.ρ - p.r) + 1)

/-- `A(w) = γ/w - q'(w)/q(w)`, equation (19). -/
noncomputable def A (q : ℝ → ℝ) (w : ℝ) : ℝ := p.γ / w - deriv q w / q w

/-- Equation (26) at `w`. -/
def Eq26 (q F : ℝ → ℝ) (w : ℝ) : Prop :=
  1 = ((q w) ^ (-1 / p.γ) - p.r) / (p.ρ - p.r) * p.A q w * w
      - p.z * (deriv (p.A q) w + p.A q w ^ 2) / (p.α + p.A q w - deriv F w) ^ 2

/-- Equation (27) at `w`. -/
def Eq27 (q F : ℝ → ℝ) (w : ℝ) : Prop :=
  1 = (p.r * F w - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / (p.ρ - p.r)
      + ((q w) ^ (-1 / p.γ) - p.r) / (p.ρ - p.r) * deriv F w * w
      - p.z * (deriv (deriv F) w - p.A q w * (2 * p.α + p.A q w - 2 * deriv F w))
        / (p.α + p.A q w - deriv F w) ^ 2

/-- A solution over `(0, ∞)` with the boundary conditions of the print: positive limits of `A(w) w`
at zero and of `q` at infinity, finite limits of `F` at zero and at infinity.
`den_ne` is needed because Lean puts `x / 0 = 0`. -/
structure IsSolution (q F : ℝ → ℝ) : Prop where
  q_pos : ∀ w, 0 < w → 0 < q w
  q_smooth : ContDiffOn ℝ 2 q (Ioi 0)
  F_smooth : ContDiffOn ℝ 2 F (Ioi 0)
  den_ne : ∀ w, 0 < w → p.α + p.A q w - deriv F w ≠ 0
  eq26 : ∀ w, 0 < w → p.Eq26 q F w
  eq27 : ∀ w, 0 < w → p.Eq27 q F w
  A_zero : ∃ a, 0 < a ∧ Tendsto (fun w => p.A q w * w) (𝓝[>] 0) (𝓝 a)
  q_top : ∃ b, 0 < b ∧ Tendsto q atTop (𝓝 b)
  F_zero : ∃ c, Tendsto F (𝓝[>] 0) (𝓝 c)
  F_top : ∃ c, Tendsto F atTop (𝓝 c)

/-- The monotonicity properties that Theorem 1 states for short-lived hedgers. `A` decreasing is
asked for `γ ≤ 1` only: for `γ > 1` it fails at some parameters, see `NotMonotoneStatement`. -/
structure Monotone' (q : ℝ → ℝ) : Prop where
  A_anti : p.γ ≤ 1 → StrictAntiOn (p.A q) (Ioi 0)
  lt_one : p.γ < 1 → (∀ w, 0 < w → p.γ / w < p.A q w ∧ p.A q w < 1 / w) ∧ StrictAntiOn q (Ioi 0)
  gt_one : 1 < p.γ → (∀ w, 0 < w → 1 / w < p.A q w ∧ p.A q w < p.γ / w) ∧ StrictMonoOn q (Ioi 0)
  /-- The print sets `q = 1/ρ` when `γ = 1`. -/
  eq_one : p.γ = 1 → ∀ w, 0 < w → q w = 1 / p.ρ ∧ p.A q w = 1 / w

/-- The limits that Theorem 1 lists, for both kinds of hedgers. -/
structure Limits (q F : ℝ → ℝ) : Prop where
  A_top : Tendsto (fun w => p.A q w * w) atTop (𝓝 p.γ)
  q_top : Tendsto q atTop (𝓝 ((1 / (p.r + (p.ρ - p.r) / p.γ)) ^ p.γ))
  small : ∀ K, 0 < K → p.G K = 0 → p.γ < K →
    Tendsto (fun w => p.A q w * w) (𝓝[>] 0) (𝓝 K) ∧ Tendsto q (𝓝[>] 0) atTop
  large : ∀ K, 0 < K → p.G K = 0 → K < p.γ →
    Tendsto (fun w => p.A q w * w) (𝓝[>] 0) (𝓝 p.γ) ∧ ∃ b, 0 < b ∧ Tendsto q (𝓝[>] 0) (𝓝 b)
  F_zero : Tendsto F (𝓝[>] 0)
    (𝓝 (Real.log p.r + (p.α * p.m + p.ρbar - p.r - p.z * (p.ρ - p.r)) / p.r))
  F_top : Tendsto F atTop (𝓝 (Real.log p.r + (p.α * p.m + p.ρbar - p.r) / p.r))

/-- The further condition of the print: `F'(w) w` and `F''(w) w²` have limits at both ends.
We ask for the limit 0, which the print derives when a limit exists. -/
structure DerivLimits (F : ℝ → ℝ) : Prop where
  F'_zero : Tendsto (fun w => deriv F w * w) (𝓝[>] 0) (𝓝 0)
  F'_top : Tendsto (fun w => deriv F w * w) atTop (𝓝 0)
  F''_zero : Tendsto (fun w => deriv (deriv F) w * w ^ 2) (𝓝[>] 0) (𝓝 0)
  F''_top : Tendsto (fun w => deriv (deriv F) w * w ^ 2) atTop (𝓝 0)

end Params

/-- THE MAIN STATEMENT: for all parameters a solution exists, with the limits and the monotonicity
properties of the print, except that `A` decreasing is claimed for `γ ≤ 1` only. The authors
"have not been able to show existence and monotonicity properties". -/
def MainStatement : Prop :=
  ∀ p : Params, ∃ q F : ℝ → ℝ, p.IsSolution q F ∧ p.Monotone' q ∧ p.Limits q F

/-- The full form: the same solution also meets the further condition of the print. -/
def FullStatement : Prop :=
  ∀ p : Params, ∃ q F : ℝ → ℝ,
    p.IsSolution q F ∧ p.Monotone' q ∧ p.Limits q F ∧ Params.DerivLimits F

/-- The other half: at some parameters no solution has `A` decreasing. -/
def NotMonotoneStatement : Prop :=
  ∃ p : Params, ∀ q F : ℝ → ℝ, p.IsSolution q F → ¬ AntitoneOn (p.A q) (Ioi 0)

/-- One concrete parameter set: `r = 1/50, ρ = 1/25, α = 2, γ = 2, z = 9/4`. -/
noncomputable def fig1 : Params where
  r := 1 / 50
  ρ := 1 / 25
  ρbar := 1 / 25
  α := 2
  γ := 2
  S := 9 / 400
  m := 0
  r_pos := by norm_num
  r_lt_ρ := by norm_num
  α_pos := by norm_num
  γ_pos := by norm_num
  S_pos := by norm_num

example : fig1.z = 9 / 4 := by norm_num [Params.z, fig1]

end KV
