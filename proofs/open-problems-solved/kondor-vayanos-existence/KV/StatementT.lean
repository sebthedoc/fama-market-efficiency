import KV.Statement

/-!
# The exact line `γ = ρ/r`: what is to be proved

Definitions only. `p.withS S hS` is `p` with `uᵀΣu` replaced by `S`; as `z = α² S / (2(ρ - r))`, to vary
`S` is to vary `z` with everything else fixed.
-/

open Filter Topology Set

namespace KV

/-- `p` with another value of `S`. -/
def Params.withS (p : Params) (S : ℝ) (hS : 0 < S) : Params := { p with S := S, S_pos := hS }

/-- For `γ > ρ/r`: when `S` is large, no solution has `A` nonincreasing. -/
def LargeSStatement : Prop :=
  ∀ p : Params, p.ρ < p.γ * p.r → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ (S : ℝ) (hS : 0 < S), S₀ ≤ S →
    ∀ q F : ℝ → ℝ, (p.withS S hS).IsSolution q F →
      ¬ AntitoneOn ((p.withS S hS).A q) (Ioi 0)

/-- `A` is strictly decreasing for every `S`, in every solution, if and only if `γ ≤ ρ/r`. -/
def ThresholdStatement : Prop :=
  ∀ p : Params, (∀ (S : ℝ) (hS : 0 < S), ∀ q F : ℝ → ℝ, (p.withS S hS).IsSolution q F →
      StrictAntiOn ((p.withS S hS).A q) (Ioi 0)) ↔ p.γ * p.r ≤ p.ρ

end KV
