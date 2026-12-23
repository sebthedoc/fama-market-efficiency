import Mathlib

/-!
# Theorem J: shared definitions (lead-owned; members import, never edit)

Notation of the paper: `Σ = Sig`, `σ_z = sz`, `a ≥ 0`, `k > 0`.
`c(V) = σ_z √(Σ − 2aV)`, `Φ(V) = c(V) (1 − √(2k/V))`, `V_max = Σ/(2a)` (a>0).
`q(V) = (Σ − 2aV)/V`, `h_N(V) = √(V/2k) − 1 − q/(2(N a + (N−1) q))`.
-/
namespace Fama.ThmJ

noncomputable section

/-- `c(V) = σ_z √(Σ − 2aV)`. -/
def cfun (Sig a sz V : ℝ) : ℝ := sz * Real.sqrt (Sig - 2 * a * V)

/-- `Φ(V) = c(V) (1 − √(2k/V))`. -/
def Phi (Sig a sz k V : ℝ) : ℝ := cfun Sig a sz V * (1 - Real.sqrt (2 * k / V))

/-- `q(V) = (Σ − 2aV)/V`. -/
def qfun (Sig a V : ℝ) : ℝ := (Sig - 2 * a * V) / V

/-- `h_N(V)` of E1 (N as a real number ≥ 1). -/
def hN (Sig a k : ℝ) (N : ℝ) (V : ℝ) : ℝ :=
  Real.sqrt (V / (2 * k)) - 1 - qfun Sig a V / (2 * (N * a + (N - 1) * qfun Sig a V))

end
end Fama.ThmJ
