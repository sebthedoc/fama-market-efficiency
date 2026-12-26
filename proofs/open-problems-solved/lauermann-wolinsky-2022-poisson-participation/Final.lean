import K1
import K2
import I3
import C1
import Ex

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace LW

/-- **Lauermann and Wolinsky (2022), p. 856 conjecture (Poisson state-dependent participation)**:
Theorem 1 (items 1, 2a, 3) and Corollary 1 hold with `μ_h / μ_l` in place of `n_h / n_l`. -/
theorem item1 : ItemOne := by
  intro E r S hr
  exact ⟨fun hrt θ p => item1_fin S hrt hr θ p, fun hrt => by subst hrt; exact item1_top S⟩

theorem conjecture : Conjecture :=
  ⟨item1, item2a, item3, corollary1 item1 item2a⟩

end LW

#print axioms LW.item1
#print axioms LW.item2a
#print axioms LW.item3
#print axioms LW.conjecture
#print axioms LW.exampleSeq
