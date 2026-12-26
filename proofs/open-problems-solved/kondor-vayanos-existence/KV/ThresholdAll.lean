import KV.Threshold
import KV.Unique3

/-! Written by the statement reader: `full_of_ratio` and `uniqueStatement` joined. `A` is strictly
decreasing for EVERY solution when `γ r ≤ ρ`, not only for the constructed one. -/

open Set

namespace KV

theorem A_strictAnti_all (p : Params) (hr : p.γ * p.r ≤ p.ρ) (q F : ℝ → ℝ) (h : p.IsSolution q F) :
    StrictAntiOn (p.A q) (Ioi 0) := by
  obtain ⟨q', F', h1, -, -, -, h2⟩ := full_of_ratio p hr
  exact h2.congr (A_congr (uniqueStatement p q' F' q F h1 h).1)

end KV
#print axioms KV.A_strictAnti_all
