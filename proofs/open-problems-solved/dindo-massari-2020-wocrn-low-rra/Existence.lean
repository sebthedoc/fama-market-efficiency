import Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option linter.deprecated false
set_option maxRecDepth 2000

/-!
# Existence of a Consensus Equilibrium for `ceEconomy abar`

Proves, with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), that for every `abar ∈ (0, 8/100000]` there exists `(c, q, r)` satisfying
`IsConsensusEquilibrium (ceEconomy abar) c q r`.

## Proof outline
1. **2D KKM lemma (`kkm_fin3`)** on `stdSimplex ℝ (Fin 3)`, proved directly and
   self-containedly via 2D Sperner's lemma (parity in `ZMod 2` on the subdivided
   triangle) and compactness of the 3-simplex.
2. **Unique risk-neutral price `rStar : Δ³ → [1/10, 9/10]`** solving the CRRA
   market-clearing equation `Ψ(φ, r) = 0`, with strict monotonicity and continuity
   on all of `Δ³` (including boundary points).
3. **One-step state prices `qOne` and share update `nextShare`**:
   `1/100 ≤ qOne φ s ≤ 9/100` (so `qOne φ true + qOne φ false ≤ 18/100`),
   `rStar φ = qOne φ true / (qOne φ true + qOne φ false)`, continuity on `Δ³`,
   and the exact one-step Euler identity.
4. **History recursion, summability, and uniform-convergence continuity** of the
   date-0 present values `PV_i(φ₀)` and `PV_{e,i}(φ₀)` on `Δ³`.
5. **Date-0 budget fixed point**: apply `kkm_fin3` to
   `F i = {φ₀ ∈ Δ³ | PV_i(φ₀) ≥ PV_{e,i}(φ₀)}`; Walras's law forces equality for all
   `i`, and `E.e i > 0` forces `φ₀ i > 0` for all `i`.
6. **Optimality from concavity**: tangent-line inequality for `crraUtility (1/100)`
   combined with the telescoping FOC identity and date-0 budget equality.
-/

namespace DindoMassariLowRRA

open scoped BigOperators Topology
open Set Filter

/-! ## Section 1: Self-contained 2D KKM lemma on `stdSimplex ℝ (Fin 3)` -/

section KKM2D

/-- Indicator of whether an edge connects colors `0` and `1`, in `ZMod 2`. -/
private def edge01 (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

private lemma edge01_symm (a b : Fin 3) : edge01 a b = edge01 b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma edge01_self (a : Fin 3) : edge01 a a = 0 := by
  fin_cases a <;> decide

/-- Number of `{0,1}`-edges of a triangle, mod 2. -/
private def tri01 (a b c : Fin 3) : ZMod 2 :=
  edge01 a b + edge01 b c + edge01 c a

/-- A triangle has an odd number of `{0,1}`-edges iff it carries all three colors `{0,1,2}`. -/
private lemma tri01_eq_one_iff (a b c : Fin 3) :
    tri01 a b c = 1 ↔ (a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- On `{0, 1}` (i.e. avoiding color `2`), `edge01 a b` is the difference mod 2. -/
private lemma edge01_of_ne_two {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) :
    edge01 a b = (a.val : ZMod 2) - (b.val : ZMod 2) := by
  fin_cases a <;> fin_cases b <;> simp_all [edge01]

/-- 2D Sperner's lemma on the grid `{(i, j) ∈ ℕ² : i + j ≤ N}` (`N ≥ 1`). -/
private lemma sperner_2d {N : ℕ} (hN : 0 < N) (lab : ℕ → ℕ → Fin 3)
    (hi0 : ∀ j, j ≤ N → lab 0 j ≠ 0)
    (hj0 : ∀ i, i ≤ N → lab i 0 ≠ 1)
    (hdiag : ∀ i, i ≤ N → lab i (N - i) ≠ 2) :
    ∃ a b c : ℕ × ℕ,
      a.1 + a.2 ≤ N ∧ b.1 + b.2 ≤ N ∧ c.1 + c.2 ≤ N ∧
      lab a.1 a.2 ≠ lab b.1 b.2 ∧
      lab b.1 b.2 ≠ lab c.1 c.2 ∧
      lab c.1 c.2 ≠ lab a.1 a.2 ∧
      (a.1 - b.1 : ℤ).natAbs ≤ 1 ∧ (a.2 - b.2 : ℤ).natAbs ≤ 1 ∧
      (b.1 - c.1 : ℤ).natAbs ≤ 1 ∧ (b.2 - c.2 : ℤ).natAbs ≤ 1 ∧
      (c.1 - a.1 : ℤ).natAbs ≤ 1 ∧ (c.2 - a.2 : ℤ).natAbs ≤ 1 := by
  -- Define row-indexed edge sums for cleaner telescoping in ZMod 2.
  let H : ℕ → ℕ → ZMod 2 := fun i j => edge01 (lab i j) (lab (i + 1) j)
  let V : ℕ → ℕ → ZMod 2 := fun i j => edge01 (lab i j) (lab i (j + 1))
  let D : ℕ → ℕ → ZMod 2 := fun i j => edge01 (lab (i + 1) j) (lab i (j + 1))
  let up : ℕ → ℕ → ZMod 2 := fun i j =>
    tri01 (lab i j) (lab (i + 1) j) (lab i (j + 1))
  let down : ℕ → ℕ → ZMod 2 := fun i j =>
    tri01 (lab (i + 1) j) (lab i (j + 1)) (lab (i + 1) (j + 1))
  -- Total sum of tri01 over all upward + downward triangles equals 1 in ZMod 2.
  have hsum :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), up i j) +
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), down i j) = 1 := by
    have hup_exp : ∀ i j, up i j = H i j + D i j + V i j := by
      intro i j
      simp only [up, tri01, H, D, V]
      rw [edge01_symm (lab i (j + 1)) (lab i j)]
    have hdn_exp : ∀ i j, down i j = D i j + V (i + 1) j + H i (j + 1) := by
      intro i j
      simp only [down, tri01, H, D, V]
      rw [edge01_symm (lab (i + 1) (j + 1)) (lab (i + 1) j),
          edge01_symm (lab i (j + 1)) (lab (i + 1) (j + 1))]
      ring
    simp_rw [hup_exp, hdn_exp, Finset.sum_add_distrib]
    -- Split the upward sums into interior (j < N-i-1) + diagonal (j = N-i-1)
    have hsplit_H :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), H i j) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), H i (j + 1)) =
        ∑ i ∈ Finset.range N, H i 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < N - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk, Finset.sum_range_succ', Nat.succ_sub_one]
      have hz : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [add_comm _ (H i 0), add_assoc, hz, add_zero]
    have hsplit_V :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), V i j) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), V (i + 1) j) =
        ∑ j ∈ Finset.range N, V 0 j := by
      have hreindex :
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), V (i + 1) j) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), V i j -
            ∑ j ∈ Finset.range N, V 0 j := by
        have hstep :
            (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), V i j) =
            (∑ j ∈ Finset.range N, V 0 j) +
            (∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.range (N - (i + 1)), V (i + 1) j) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
          rw [hk, Finset.sum_range_succ', Nat.succ_sub_one]
          simp only [Nat.sub_zero]
          rw [add_comm]
        have hlast :
            (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), V (i + 1) j) =
            (∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.range (N - (i + 1)), V (i + 1) j) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
          rw [hk, Finset.sum_range_succ]
          simp [Nat.sub_sub]
        rw [hlast, hstep]
        abel
      rw [hreindex]
      have hneg : ∀ x y : ZMod 2, x + (x - y) = y := by decide
      exact hneg _ _
    have hsplit_D :
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), D i j) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), D i j) =
        ∑ i ∈ Finset.range N, D i (N - i - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < N - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk, Finset.sum_range_succ, Nat.succ_sub_one]
      have hz : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [add_assoc, add_comm (D i k), ← add_assoc, hz, zero_add]
    have hrearr :
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), H i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), D i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), V i j)) +
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), D i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), V (i + 1) j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), H i (j + 1))) =
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), H i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), H i (j + 1))) +
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), V i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), V (i + 1) j)) +
        ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), D i j) +
         (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), D i j)) := by ring
    rw [hrearr, hsplit_H, hsplit_V, hsplit_D]
    -- Bottom boundary H i 0 = 0
    have hH0 : ∑ i ∈ Finset.range N, H i 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have h1 := hj0 i (Nat.le_of_lt hiN)
      have h2 := hj0 (i + 1) hiN
      dsimp [H, edge01]
      split_ifs with h <;> first | rfl | (rcases h with ⟨_, hb⟩ | ⟨ha, _⟩ <;> contradiction)
    -- Left boundary V 0 j = 0
    have hV0 : ∑ j ∈ Finset.range N, V 0 j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have h1 := hi0 j (Nat.le_of_lt hjN)
      have h2 := hi0 (j + 1) hjN
      dsimp [V, edge01]
      split_ifs with h <;> first | rfl | (rcases h with ⟨ha, _⟩ | ⟨_, hb⟩ <;> contradiction)
    rw [hH0, hV0, zero_add, zero_add]
    -- Diagonal boundary telescopes to lab 0 N - lab N 0 = 1 - 0 = 1
    have hdiag_eq :
        ∑ i ∈ Finset.range N, D i (N - i - 1) =
        ∑ i ∈ Finset.range N, ((lab (i + 1) (N - (i + 1))).val - (lab i (N - i)).val : ZMod 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hsub : N - i - 1 + 1 = N - i := by omega
      have hsub2 : N - i - 1 = N - (i + 1) := by omega
      have ha : lab (i + 1) (N - (i + 1)) ≠ 2 := hdiag (i + 1) hiN
      have hb : lab i (N - i) ≠ 2 := hdiag i (Nat.le_of_lt hiN)
      dsimp [D]
      rw [hsub, hsub2]
      exact edge01_of_ne_two ha hb
    rw [hdiag_eq]
    have htel :
        ∀ m : ℕ,
          ∑ i ∈ Finset.range m, ((lab (i + 1) (N - (i + 1))).val - (lab i (N - i)).val : ZMod 2) =
          (lab m (N - m)).val - (lab 0 N).val := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel N, Nat.sub_self]
    have hN0 : lab N 0 = 0 := by
      have h1 := hj0 N le_rfl
      have h2 := hdiag N le_rfl
      rw [Nat.sub_self] at h2
      have : ∀ x : Fin 3, x ≠ 1 → x ≠ 2 → x = 0 := by decide
      exact this _ h1 h2
    have h0N : lab 0 N = 1 := by
      have h1 := hi0 N le_rfl
      have h2 := hdiag 0 (Nat.zero_le N)
      rw [Nat.sub_zero] at h2
      have : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
      exact this _ h1 h2
    rw [hN0, h0N]
    decide
  -- At least one triangle has tri01 = 1
  by_cases hup_ex : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range (N - i), up i j = 1
  · obtain ⟨i, hi, j, hj, h1⟩ := hup_ex
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N - i := Finset.mem_range.mp hj
    obtain ⟨h12, h23, h31⟩ := (tri01_eq_one_iff _ _ _).mp h1
    refine ⟨(i, j), (i + 1, j), (i, j + 1), by omega, by omega, by omega,
            h12, h23, h31, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hup0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), up i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hne : up i j ≠ 1 := fun h => hup_ex ⟨i, hi, j, hj, h⟩
      have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      exact this _ hne
    rw [hup0, zero_add] at hsum
    have hdn_ex : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range (N - i - 1), down i j = 1 := by
      by_contra hno
      have hdn0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i - 1), down i j = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hne : down i j ≠ 1 := fun h => hno ⟨i, hi, j, hj, h⟩
        have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
        exact this _ hne
      rw [hdn0] at hsum
      exact zero_ne_one hsum
    obtain ⟨i, hi, j, hj, h1⟩ := hdn_ex
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N - i - 1 := Finset.mem_range.mp hj
    obtain ⟨h12, h23, h31⟩ := (tri01_eq_one_iff _ _ _).mp h1
    refine ⟨(i + 1, j), (i, j + 1), (i + 1, j + 1), by omega, by omega, by omega,
            h12, h23, h31, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Grid point on `stdSimplex ℝ (Fin 3)` corresponding to `(i, j)` with `i + j ≤ N`. -/
private noncomputable def gridPt (N i j : ℕ) : Fin 3 → ℝ :=
  ![(i : ℝ) / N, (j : ℝ) / N, ((N - i - j : ℕ) : ℝ) / N]

private lemma gridPt_mem_simplex {N i j : ℕ} (hN : 0 < N) (hij : i + j ≤ N) :
    gridPt N i j ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> dsimp [gridPt] <;> positivity
  · simp [Fin.sum_univ_three, gridPt]
    have hNR : (N : ℝ) ≠ 0 := by positivity
    have hsum : (i : ℝ) + (j : ℝ) + ((N - i - j : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : i + j + (N - i - j) = N)
    field_simp [hNR]
    linarith

private lemma dist_gridPt_le {N : ℕ} (hN : 0 < N) {a b : ℕ × ℕ}
    (ha : a.1 + a.2 ≤ N) (hb : b.1 + b.2 ≤ N)
    (h1 : (a.1 - b.1 : ℤ).natAbs ≤ 1) (h2 : (a.2 - b.2 : ℤ).natAbs ≤ 1) :
    dist (gridPt N a.1 a.2) (gridPt N b.1 b.2) ≤ 2 / (N : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  have hNR : (0 : ℝ) < (N : ℝ) := by positivity
  intro k
  rw [Real.dist_eq]
  have h1R : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ 1 := by
    have hZ : |(a.1 : ℤ) - (b.1 : ℤ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by omega, by omega⟩
    exact_mod_cast hZ
  have h2R : |(a.2 : ℝ) - (b.2 : ℝ)| ≤ 1 := by
    have hZ : |(a.2 : ℤ) - (b.2 : ℤ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by omega, by omega⟩
    exact_mod_cast hZ
  fin_cases k
  · dsimp [gridPt]
    rw [← sub_div, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNR)
  · dsimp [gridPt]
    rw [← sub_div, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNR)
  · dsimp [gridPt]
    rw [← sub_div, abs_div, abs_of_pos hNR]
    have hsub : ((N - a.1 - a.2 : ℕ) : ℝ) - ((N - b.1 - b.2 : ℕ) : ℝ) =
        -((a.1 : ℝ) - (b.1 : ℝ)) - ((a.2 : ℝ) - (b.2 : ℝ)) := by
      have hA : (a.1 : ℝ) + (a.2 : ℝ) + ((N - a.1 - a.2 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega : a.1 + a.2 + (N - a.1 - a.2) = N)
      have hB : (b.1 : ℝ) + (b.2 : ℝ) + ((N - b.1 - b.2 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega : b.1 + b.2 + (N - b.1 - b.2) = N)
      linarith
    rw [hsub]
    have htri : |-((a.1 : ℝ) - (b.1 : ℝ)) - ((a.2 : ℝ) - (b.2 : ℝ))| ≤ 2 := by
      calc |-((a.1 : ℝ) - (b.1 : ℝ)) - ((a.2 : ℝ) - (b.2 : ℝ))|
          ≤ |-((a.1 : ℝ) - (b.1 : ℝ))| + |((a.2 : ℝ) - (b.2 : ℝ))| := abs_sub _ _
        _ = |(a.1 : ℝ) - (b.1 : ℝ)| + |(a.2 : ℝ) - (b.2 : ℝ)| := by rw [abs_neg]
        _ ≤ 2 := by linarith
    exact div_le_div_of_nonneg_right htri (le_of_lt hNR)

/-- **2D KKM lemma on `stdSimplex ℝ (Fin 3)`** (self-contained, via 2D Sperner's lemma). -/
theorem kkm_fin3 {F : Fin 3 → Set (Fin 3 → ℝ)}
    (hclosed : ∀ i, IsClosed (F i))
    (hface : ∀ x ∈ stdSimplex ℝ (Fin 3), ∃ i : Fin 3, x i ≠ 0 ∧ x ∈ F i) :
    ∃ x ∈ stdSimplex ℝ (Fin 3), ∀ i : Fin 3, x ∈ F i := by
  classical
  -- For each N = n + 1, pick a Sperner labeling and extract a panchromatic triangle
  have hex : ∀ n : ℕ, ∃ w : Fin 3 → (Fin 3 → ℝ),
      (∀ k, w k ∈ stdSimplex ℝ (Fin 3)) ∧
      (∀ k, w k ∈ F k) ∧
      (∀ k, dist (w k) (w 0) ≤ 2 / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    let N := n + 1
    have hN : 0 < N := Nat.succ_pos n
    let lab : ℕ → ℕ → Fin 3 := fun i j =>
      if h : i + j ≤ N then
        Classical.choose (hface (gridPt N i j) (gridPt_mem_simplex hN h))
      else 0
    have hlab : ∀ i j, i + j ≤ N →
        gridPt N i j (lab i j) ≠ 0 ∧ gridPt N i j ∈ F (lab i j) := by
      intro i j hij
      simp only [lab, hij, ↓reduceDIte]
      exact Classical.choose_spec (hface (gridPt N i j) (gridPt_mem_simplex hN hij))
    have hi0 : ∀ j, j ≤ N → lab 0 j ≠ 0 := fun j hj heq => by
      have hne := (hlab 0 j (by omega)).1
      rw [heq] at hne
      simp [gridPt] at hne
    have hj0 : ∀ i, i ≤ N → lab i 0 ≠ 1 := fun i hi heq => by
      have hne := (hlab i 0 (by omega)).1
      rw [heq] at hne
      simp [gridPt] at hne
    have hdiag : ∀ i, i ≤ N → lab i (N - i) ≠ 2 := fun i hi heq => by
      have hne := (hlab i (N - i) (by omega)).1
      rw [heq] at hne
      simp [gridPt] at hne
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hca, hab1, hab2, hbc1, hbc2, hca1, hca2⟩ :=
      sperner_2d hN lab hi0 hj0 hdiag
    let pts : Fin 3 → ℕ × ℕ := ![a, b, c]
    have hpts_le : ∀ m : Fin 3, (pts m).1 + (pts m).2 ≤ N := by
      intro m; fin_cases m <;> assumption
    have hpts_bij : ∀ k : Fin 3, ∃ m : Fin 3, lab (pts m).1 (pts m).2 = k := by
      intro k
      have hfin : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
          ∀ k : Fin 3, k = x ∨ k = y ∨ k = z := by decide
      rcases hfin _ _ _ hab hbc hca k with hk | hk | hk
      · exact ⟨0, hk.symm⟩
      · exact ⟨1, hk.symm⟩
      · exact ⟨2, hk.symm⟩
    choose idx hidx using hpts_bij
    refine ⟨fun k => gridPt N (pts (idx k)).1 (pts (idx k)).2, ?_, ?_, ?_⟩
    · intro k; exact gridPt_mem_simplex hN (hpts_le (idx k))
    · intro k
      have hm := (hlab (pts (idx k)).1 (pts (idx k)).2 (hpts_le (idx k))).2
      rwa [hidx k] at hm
    · intro k
      have hdist_pair : ∀ m₁ m₂ : Fin 3,
          ((pts m₁).1 - (pts m₂).1 : ℤ).natAbs ≤ 1 ∧
          ((pts m₁).2 - (pts m₂).2 : ℤ).natAbs ≤ 1 := by
        intro m₁ m₂
        fin_cases m₁ <;> fin_cases m₂ <;> dsimp [pts] <;> omega
      exact dist_gridPt_le hN (hpts_le (idx k)) (hpts_le (idx 0))
        (hdist_pair (idx k) (idx 0)).1 (hdist_pair (idx k) (idx 0)).2
  choose w hwmem hwF hwdist using hex
  -- Extract a convergent subsequence of w n 0 on compact stdSimplex ℝ (Fin 3)
  obtain ⟨x, hx, φ, hφ, hlim0⟩ := (isCompact_stdSimplex ℝ (Fin 3)).tendsto_subseq
    (x := fun n => w n 0) (fun n => hwmem n 0)
  have hδ : Tendsto (fun m => 2 / ((φ m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      exact (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.comp hφ.tendsto_atTop
  refine ⟨x, hx, fun k => ?_⟩
  have hlimk : Tendsto (fun m => w (φ m) k) atTop (𝓝 x) :=
    hlim0.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun m => by rw [Function.comp_apply, dist_comm]; exact hwdist (φ m) k) hδ)
  exact (hclosed k).mem_of_tendsto hlimk (Eventually.of_forall fun m => hwF (φ m) k)

end KKM2D

/-! ## Section 2: Unique risk-neutral price `rStar` and continuity on `Δ³` -/

section EquilibriumExistence

variable {abar : ℝ}

/-- The price-clearing function `Ψ(φ, r)` for `ceEconomy abar` (`m = 1/γ = 100`). -/
private noncomputable def psi (abar : ℝ) (φ : Fin 3 → ℝ) (r : ℝ) : ℝ :=
  let E := ceEconomy abar
  ∑ i : Fin 3, φ i *
    ((beliefU E r i / r) ^ (100 : ℕ) - ((1 - beliefU E r i) / (1 - r)) ^ (100 : ℕ))

private lemma beliefU_bounds (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {r : ℝ} (hr0 : 1 / 10 ≤ r) (hr1 : r ≤ 9 / 10) (i : Fin 3) :
    1 / 10 ≤ beliefU (ceEconomy abar) r i ∧ beliefU (ceEconomy abar) r i ≤ 9 / 10 := by
  have hα : 0 < (ceEconomy abar).α i ∧ (ceEconomy abar).α i ≤ 1 := by
    fin_cases i <;> simp [ceEconomy] <;> constructor <;> linarith
  have hπ : 1 / 10 ≤ (ceEconomy abar).π i ∧ (ceEconomy abar).π i ≤ 9 / 10 := by
    fin_cases i <;> simp [ceEconomy] <;> norm_num
  unfold beliefU
  constructor <;> nlinarith

private lemma beliefOfBool_bounds (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {r : ℝ} (hr0 : 1 / 10 ≤ r) (hr1 : r ≤ 9 / 10) (i : Fin 3) (s : Bool) :
    1 / 10 ≤ beliefOfBool (ceEconomy abar) r i s ∧
    beliefOfBool (ceEconomy abar) r i s ≤ 9 / 10 := by
  have hb := beliefU_bounds h0 h1 hr0 hr1 i
  cases s <;> simp only [beliefOfBool, ↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith

private lemma psi_strictAntiOn (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    StrictAntiOn (psi abar φ) (Icc (1 / 10 : ℝ) (9 / 10)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hterm_le : ∀ i : Fin 3,
      ((beliefU (ceEconomy abar) r₂ i / r₂) ^ (100 : ℕ) -
       ((1 - beliefU (ceEconomy abar) r₂ i) / (1 - r₂)) ^ (100 : ℕ)) <
      ((beliefU (ceEconomy abar) r₁ i / r₁) ^ (100 : ℕ) -
       ((1 - beliefU (ceEconomy abar) r₁ i) / (1 - r₁)) ^ (100 : ℕ)) := by
    intro i
    have hα : 0 < (ceEconomy abar).α i ∧ (ceEconomy abar).α i ≤ 1 := by
      fin_cases i <;> simp [ceEconomy] <;> constructor <;> linarith
    have hπ : 0 < (ceEconomy abar).π i ∧ (ceEconomy abar).π i < 1 := by
      fin_cases i <;> simp [ceEconomy] <;> norm_num
    have h1_lt : beliefU (ceEconomy abar) r₂ i / r₂ < beliefU (ceEconomy abar) r₁ i / r₁ := by
      unfold beliefU
      have hr₁pos : 0 < r₁ := by linarith [hr₁.1]
      have hr₂pos : 0 < r₂ := by linarith [hr₂.1]
      have ha : ((1 - (ceEconomy abar).α i) * r₂ + (ceEconomy abar).α i * (ceEconomy abar).π i) / r₂ =
          (1 - (ceEconomy abar).α i) + (ceEconomy abar).α i * (ceEconomy abar).π i / r₂ := by
        field_simp
      have hb : ((1 - (ceEconomy abar).α i) * r₁ + (ceEconomy abar).α i * (ceEconomy abar).π i) / r₁ =
          (1 - (ceEconomy abar).α i) + (ceEconomy abar).α i * (ceEconomy abar).π i / r₁ := by
        field_simp
      rw [ha, hb]
      have : (ceEconomy abar).α i * (ceEconomy abar).π i / r₂ <
             (ceEconomy abar).α i * (ceEconomy abar).π i / r₁ :=
        div_lt_div_of_pos_left (mul_pos hα.1 hπ.1) hr₁pos hlt
      linarith
    have h2_lt : (1 - beliefU (ceEconomy abar) r₁ i) / (1 - r₁) <
                 (1 - beliefU (ceEconomy abar) r₂ i) / (1 - r₂) := by
      unfold beliefU
      have hr₁pos : 0 < 1 - r₁ := by linarith [hr₁.2]
      have hr₂pos : 0 < 1 - r₂ := by linarith [hr₂.2]
      have ha : (1 - ((1 - (ceEconomy abar).α i) * r₁ + (ceEconomy abar).α i * (ceEconomy abar).π i)) / (1 - r₁) =
          (1 - (ceEconomy abar).α i) + (ceEconomy abar).α i * (1 - (ceEconomy abar).π i) / (1 - r₁) := by
        field_simp; ring
      have hb : (1 - ((1 - (ceEconomy abar).α i) * r₂ + (ceEconomy abar).α i * (ceEconomy abar).π i)) / (1 - r₂) =
          (1 - (ceEconomy abar).α i) + (ceEconomy abar).α i * (1 - (ceEconomy abar).π i) / (1 - r₂) := by
        field_simp; ring
      rw [ha, hb]
      have hpos : 0 < (ceEconomy abar).α i * (1 - (ceEconomy abar).π i) :=
        mul_pos hα.1 (by linarith [hπ.2])
      have : (ceEconomy abar).α i * (1 - (ceEconomy abar).π i) / (1 - r₁) <
             (ceEconomy abar).α i * (1 - (ceEconomy abar).π i) / (1 - r₂) :=
        div_lt_div_of_pos_left hpos hr₂pos (by linarith)
      linarith
    have hb₁ := beliefU_bounds h0 h1 hr₁.1 hr₁.2 i
    have hb₂ := beliefU_bounds h0 h1 hr₂.1 hr₂.2 i
    have hp1 : (beliefU (ceEconomy abar) r₂ i / r₂) ^ (100 : ℕ) <
               (beliefU (ceEconomy abar) r₁ i / r₁) ^ (100 : ℕ) :=
      pow_lt_pow_left₀ h1_lt (div_nonneg (by linarith [hb₂.1]) (by linarith [hr₂.1]))
        (by decide : (100 : ℕ) ≠ 0)
    have hp2 : ((1 - beliefU (ceEconomy abar) r₁ i) / (1 - r₁)) ^ (100 : ℕ) <
               ((1 - beliefU (ceEconomy abar) r₂ i) / (1 - r₂)) ^ (100 : ℕ) :=
      pow_lt_pow_left₀ h2_lt (div_nonneg (by linarith [hb₁.2]) (by linarith [hr₁.2]))
        (by decide : (100 : ℕ) ≠ 0)
    linarith
  have hpos_i : ∃ i : Fin 3, 0 < φ i := by
    by_contra hno
    push Not at hno
    have hsum0 : ∑ i : Fin 3, φ i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (hφ.1 i)
    linarith [hφ.2]
  obtain ⟨i₀, hi₀⟩ := hpos_i
  unfold psi
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hterm_le i)) (hφ.1 i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hterm_le i₀) hi₀⟩

private lemma psi_left_nonneg (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ psi abar φ (1 / 10) := by
  unfold psi
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hφ.1 i) ?_
  have hb := beliefU_bounds h0 h1 (le_refl (1 / 10 : ℝ)) (by norm_num) i
  have hle : (1 - beliefU (ceEconomy abar) (1 / 10) i) / (1 - 1 / 10) ≤
             beliefU (ceEconomy abar) (1 / 10) i / (1 / 10) := by
    have h1 := hb.1
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hp := pow_le_pow_left₀ (div_nonneg (by linarith [hb.2]) (by norm_num)) hle 100
  linarith

private lemma psi_right_nonpos (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    psi abar φ (9 / 10) ≤ 0 := by
  unfold psi
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hφ.1 i) ?_
  have hb := beliefU_bounds h0 h1 (by norm_num) (le_refl (9 / 10 : ℝ)) i
  have hle : beliefU (ceEconomy abar) (9 / 10) i / (9 / 10) ≤
             (1 - beliefU (ceEconomy abar) (9 / 10) i) / (1 - 9 / 10) := by
    have h2 := hb.2
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hp := pow_le_pow_left₀ (div_nonneg (by linarith [hb.1]) (by norm_num)) hle 100
  linarith

private lemma continuousOn_sum_fin3 {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : Fin 3 → X → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i : Fin 3, f i x) s := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma continuousOn_psi_r (abar : ℝ) (φ : Fin 3 → ℝ) :
    ContinuousOn (psi abar φ) (Icc (1 / 10 : ℝ) (9 / 10)) := by
  unfold psi beliefU
  refine continuousOn_sum_fin3 fun i => continuousOn_const.mul ?_
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.pow (ContinuousOn.div ?_ continuousOn_id
      (fun r hr => by change r ≠ 0; linarith [hr.1])) 100
    exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  · refine ContinuousOn.pow (ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
      (fun r hr => by change 1 - r ≠ 0; linarith [hr.2])) 100
    exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).add continuousOn_const)

private lemma continuousOn_psi_joint (abar : ℝ) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => psi abar p.1 p.2)
      (univ ×ˢ Icc (1 / 10 : ℝ) (9 / 10)) := by
  unfold psi beliefU
  refine continuousOn_sum_fin3 fun i => ?_
  refine ((continuous_apply i).comp continuous_fst).continuousOn.mul ?_
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.pow (ContinuousOn.div ?_ continuous_snd.continuousOn
      (fun p hp => by change p.2 ≠ 0; linarith [hp.2.1])) 100
    exact (continuousOn_const.mul continuous_snd.continuousOn).add continuousOn_const
  · refine ContinuousOn.pow (ContinuousOn.div ?_ (continuousOn_const.sub continuous_snd.continuousOn)
      (fun p hp => by change 1 - p.2 ≠ 0; linarith [hp.2.2])) 100
    exact continuousOn_const.sub ((continuousOn_const.mul continuous_snd.continuousOn).add continuousOn_const)

private lemma exists_unique_root (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    ∃ r ∈ Icc (1 / 10 : ℝ) (9 / 10), psi abar φ r = 0 ∧
      ∀ r' ∈ Icc (1 / 10 : ℝ) (9 / 10), psi abar φ r' = 0 → r' = r := by
  have hmem : (0 : ℝ) ∈ Icc (psi abar φ (9 / 10)) (psi abar φ (1 / 10)) :=
    ⟨psi_right_nonpos h0 h1 hφ, psi_left_nonneg h0 h1 hφ⟩
  obtain ⟨r, hr, hzr⟩ := intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 9 / 10)
    (continuousOn_psi_r abar φ) hmem
  refine ⟨r, hr, hzr, fun r' hr' hzr' => ?_⟩
  exact (psi_strictAntiOn h0 h1 hφ).injOn hr' hr (by rw [hzr', hzr])

/-- Unique risk-neutral probability `rStar(φ) ∈ [1/10, 9/10]` for `φ ∈ stdSimplex ℝ (Fin 3)`. -/
private noncomputable def rStar (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ : Fin 3 → ℝ) : ℝ :=
  open Classical in
  if hφ : φ ∈ stdSimplex ℝ (Fin 3) then
    Classical.choose (exists_unique_root h0 h1 hφ)
  else 1 / 2

private lemma rStar_spec (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    rStar h0 h1 φ ∈ Icc (1 / 10 : ℝ) (9 / 10) ∧ psi abar φ (rStar h0 h1 φ) = 0 := by
  have heq : rStar h0 h1 φ = Classical.choose (exists_unique_root h0 h1 hφ) := by
    unfold rStar; classical simp [hφ]
  rw [heq]
  have h := Classical.choose_spec (exists_unique_root h0 h1 hφ)
  exact ⟨h.1, h.2.1⟩

private lemma rStar_unique (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3))
    {r' : ℝ} (hr' : r' ∈ Icc (1 / 10 : ℝ) (9 / 10)) (hz : psi abar φ r' = 0) :
    r' = rStar h0 h1 φ := by
  have heq : rStar h0 h1 φ = Classical.choose (exists_unique_root h0 h1 hφ) := by
    unfold rStar; classical simp [hφ]
  rw [heq]
  exact (Classical.choose_spec (exists_unique_root h0 h1 hφ)).2.2 r' hr' hz

private lemma tendsto_psi_joint (abar : ℝ) {α : Type*} {l : Filter α}
    {f : α → Fin 3 → ℝ} {g : α → ℝ} {φ : Fin 3 → ℝ} {r : ℝ}
    (hr : r ∈ Icc (1 / 10 : ℝ) (9 / 10))
    (_hmem : ∀ᶠ x in l, g x ∈ Icc (1 / 10 : ℝ) (9 / 10))
    (hf : Tendsto f l (𝓝 φ)) (hg : Tendsto g l (𝓝 r)) :
    Tendsto (fun x => psi abar (f x) (g x)) l (𝓝 (psi abar φ r)) := by
  have hterm : ∀ i : Fin 3,
      Tendsto (fun x => f x i *
        ((beliefU (ceEconomy abar) (g x) i / g x) ^ (100 : ℕ) -
         ((1 - beliefU (ceEconomy abar) (g x) i) / (1 - g x)) ^ (100 : ℕ)))
        l
        (𝓝 (φ i *
          ((beliefU (ceEconomy abar) r i / r) ^ (100 : ℕ) -
           ((1 - beliefU (ceEconomy abar) r i) / (1 - r)) ^ (100 : ℕ)))) := by
    intro i
    have hfi : Tendsto (fun x => f x i) l (𝓝 (φ i)) := (continuous_apply i).tendsto φ |>.comp hf
    have hbu : Tendsto (fun x => beliefU (ceEconomy abar) (g x) i) l
        (𝓝 (beliefU (ceEconomy abar) r i)) := by
      unfold beliefU
      exact (tendsto_const_nhds.mul hg).add tendsto_const_nhds
    have h1 : Tendsto (fun x => (beliefU (ceEconomy abar) (g x) i / g x) ^ (100 : ℕ)) l
        (𝓝 ((beliefU (ceEconomy abar) r i / r) ^ (100 : ℕ))) :=
      (hbu.div hg (by linarith [hr.1])).pow 100
    have h2 : Tendsto (fun x => ((1 - beliefU (ceEconomy abar) (g x) i) / (1 - g x)) ^ (100 : ℕ)) l
        (𝓝 (((1 - beliefU (ceEconomy abar) r i) / (1 - r)) ^ (100 : ℕ))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hbu).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hg)
        (by linarith [hr.2])).pow 100
    exact hfi.mul (h1.sub h2)
  unfold psi
  simp only [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma continuousOn_rStar (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) :
    ContinuousOn (rStar h0 h1) (stdSimplex ℝ (Fin 3)) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_seqContinuous.mpr fun u φ hu => ?_
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (rStar h0 h1 (u n)) (rStar h0 h1 φ) :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨g, hg_mono, hg_dist⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨r', hr', σ, hσ, hrlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k => rStar h0 h1 (u (g k)))
      (fun k => (rStar_spec h0 h1 (u (g k)).2).1)
  have hφlim : Tendsto (fun k => (u (g (σ k)) : Fin 3 → ℝ)) atTop (𝓝 (φ : Fin 3 → ℝ)) :=
    (continuous_subtype_val.tendsto φ).comp ((hu.comp hg_mono.tendsto_atTop).comp hσ.tendsto_atTop)
  have hpsi_lim : Tendsto (fun k => psi abar (u (g (σ k))) (rStar h0 h1 (u (g (σ k)))))
      atTop (𝓝 (psi abar φ r')) :=
    tendsto_psi_joint abar hr'
      (Eventually.of_forall fun k => (rStar_spec h0 h1 (u (g (σ k))).2).1)
      hφlim hrlim
  have hpsi_zero : Tendsto (fun k => psi abar (u (g (σ k))) (rStar h0 h1 (u (g (σ k)))))
      atTop (𝓝 0) := by
    have : (fun k => psi abar (u (g (σ k))) (rStar h0 h1 (u (g (σ k))))) = fun _ => 0 := by
      ext k; exact (rStar_spec h0 h1 (u (g (σ k))).2).2
    rw [this]; exact tendsto_const_nhds
  have hroot : psi abar φ r' = 0 := tendsto_nhds_unique hpsi_lim hpsi_zero
  have heq : r' = rStar h0 h1 φ := rStar_unique h0 h1 φ.2 hr' hroot
  have hdist_lim : Tendsto (fun k => dist (rStar h0 h1 (u (g (σ k)))) (rStar h0 h1 φ))
      atTop (𝓝 0) := by
    rw [heq] at hrlim
    simpa [dist_self] using hrlim.dist (tendsto_const_nhds (x := rStar h0 h1 φ))
  have hge : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hg_dist (σ k))
  linarith

/-! ## Section 3: One-step state prices `qOne` and share update `nextShare` -/

/-- Weighted 100th moment `S(φ, s) = ∑_i φ_i p_i(r, s)^100`. -/
private noncomputable def momentSum (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    (φ : Fin 3 → ℝ) (s : Bool) : ℝ :=
  ∑ i : Fin 3, φ i * (beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s) ^ (100 : ℕ)

private lemma momentSum_bounds (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) (s : Bool) :
    (1 / 10 : ℝ) ^ (100 : ℕ) ≤ momentSum h0 h1 φ s ∧
    momentSum h0 h1 φ s ≤ (9 / 10 : ℝ) ^ (100 : ℕ) := by
  have hr := (rStar_spec h0 h1 hφ).1
  unfold momentSum
  constructor
  · calc (1 / 10 : ℝ) ^ (100 : ℕ)
        = ∑ i : Fin 3, φ i * (1 / 10 : ℝ) ^ (100 : ℕ) := by
            rw [← Finset.sum_mul, hφ.2, one_mul]
      _ ≤ ∑ i : Fin 3, φ i * (beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s) ^ (100 : ℕ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by norm_num) (beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1 100)
              (hφ.1 i)
  · calc ∑ i : Fin 3, φ i * (beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s) ^ (100 : ℕ)
        ≤ ∑ i : Fin 3, φ i * (9 / 10 : ℝ) ^ (100 : ℕ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith [(beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1])
                (beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).2 100) (hφ.1 i)
      _ = (9 / 10 : ℝ) ^ (100 : ℕ) := by rw [← Finset.sum_mul, hφ.2, one_mul]

/-- One-step state price `q(φ, s) = β * S(φ, s)^{1/100}`. -/
private noncomputable def qOne (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    (φ : Fin 3 → ℝ) (s : Bool) : ℝ :=
  (ceEconomy abar).β * (momentSum h0 h1 φ s) ^ ((1 : ℝ) / 100)

private lemma qOne_bounds (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) (s : Bool) :
    1 / 100 ≤ qOne h0 h1 φ s ∧ qOne h0 h1 φ s ≤ 9 / 100 := by
  have hm := momentSum_bounds h0 h1 hφ s
  unfold qOne
  have hβ : (ceEconomy abar).β = 1 / 10 := rfl
  rw [hβ]
  have hlo : (1 / 10 : ℝ) ≤ (momentSum h0 h1 φ s) ^ ((1 : ℝ) / 100) := by
    have := Real.rpow_le_rpow (by positivity) hm.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10),
         show ((100 : ℕ) : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one] at this
  have hhi : (momentSum h0 h1 φ s) ^ ((1 : ℝ) / 100) ≤ (9 / 10 : ℝ) := by
    have := Real.rpow_le_rpow (by linarith [hm.1, show (0 : ℝ) < (1/10)^100 by positivity])
      hm.2 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9 / 10),
         show ((100 : ℕ) : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one] at this
  constructor <;> linarith

private lemma rStar_eq_qOne_ratio (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) :
    rStar h0 h1 φ = qOne h0 h1 φ true / (qOne h0 h1 φ true + qOne h0 h1 φ false) := by
  set r := rStar h0 h1 φ
  have hr := (rStar_spec h0 h1 hφ).1
  have hz := (rStar_spec h0 h1 hφ).2
  have hm_eq : momentSum h0 h1 φ true / r ^ (100 : ℕ) =
               momentSum h0 h1 φ false / (1 - r) ^ (100 : ℕ) := by
    have hsub : momentSum h0 h1 φ true / r ^ (100 : ℕ) -
                momentSum h0 h1 φ false / (1 - r) ^ (100 : ℕ) = psi abar φ r := by
      unfold momentSum psi beliefOfBool
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [↓reduceIte, Bool.false_eq_true, div_pow, mul_div_assoc]
      ring
    linarith
  have hqt : 0 < qOne h0 h1 φ true := by linarith [(qOne_bounds h0 h1 hφ true).1]
  have hqf : 0 < qOne h0 h1 φ false := by linarith [(qOne_bounds h0 h1 hφ false).1]
  have hratio : qOne h0 h1 φ true / r = qOne h0 h1 φ false / (1 - r) := by
    have hpow := congrArg (fun x : ℝ => x ^ ((1 : ℝ) / 100)) hm_eq
    have hmt : 0 < momentSum h0 h1 φ true := lt_of_lt_of_le (by positivity) (momentSum_bounds h0 h1 hφ true).1
    have hmf : 0 < momentSum h0 h1 φ false := lt_of_lt_of_le (by positivity) (momentSum_bounds h0 h1 hφ false).1
    have hrp : 0 < r := by linarith [hr.1]
    have h1rp : 0 < 1 - r := by linarith [hr.2]
    rw [Real.div_rpow (le_of_lt hmt) (by positivity),
        Real.div_rpow (le_of_lt hmf) (by positivity),
        ← Real.rpow_natCast r 100, ← Real.rpow_natCast (1 - r) 100,
        ← Real.rpow_mul (le_of_lt hrp), ← Real.rpow_mul (le_of_lt h1rp),
        show ((100 : ℕ) : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hpow
    unfold qOne
    rw [mul_div_assoc, mul_div_assoc, hpow]
  have hsum_pos : 0 < qOne h0 h1 φ true + qOne h0 h1 φ false := by linarith
  have hrp : r ≠ 0 := by linarith [hr.1]
  have h1rp : 1 - r ≠ 0 := by linarith [hr.2]
  field_simp [hrp, h1rp, ne_of_gt hsum_pos] at hratio ⊢
  linarith

/-- One-step recursive share update `nextShare(φ, s)_i`. -/
private noncomputable def nextShare (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    (φ : Fin 3 → ℝ) (s : Bool) : Fin 3 → ℝ :=
  fun i => φ i * (beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s) ^ (100 : ℕ) /
           momentSum h0 h1 φ s

private lemma nextShare_mem_simplex (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) (s : Bool) :
    nextShare h0 h1 φ s ∈ stdSimplex ℝ (Fin 3) := by
  have hm := momentSum_bounds h0 h1 hφ s
  have hm_pos : 0 < momentSum h0 h1 φ s := lt_of_lt_of_le (by positivity) hm.1
  have hr := (rStar_spec h0 h1 hφ).1
  refine ⟨fun i => ?_, ?_⟩
  · unfold nextShare
    refine div_nonneg (mul_nonneg (hφ.1 i) ?_) (le_of_lt hm_pos)
    exact pow_nonneg (by linarith [(beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1]) 100
  · unfold nextShare
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hm_pos)

private lemma nextShare_eq_zero (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} {i : Fin 3} (hi : φ i = 0) (s : Bool) :
    nextShare h0 h1 φ s i = 0 := by
  simp [nextShare, hi]

private lemma nextShare_pos (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) {i : Fin 3} (hi : 0 < φ i) (s : Bool) :
    0 < nextShare h0 h1 φ s i := by
  have hm := momentSum_bounds h0 h1 hφ s
  have hm_pos : 0 < momentSum h0 h1 φ s := lt_of_lt_of_le (by positivity) hm.1
  have hr := (rStar_spec h0 h1 hφ).1
  have hb := (beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1
  unfold nextShare
  exact div_pos (mul_pos hi (pow_pos (by linarith) 100)) hm_pos

private lemma continuousOn_momentSum (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (s : Bool) :
    ContinuousOn (fun φ => momentSum h0 h1 φ s) (stdSimplex ℝ (Fin 3)) := by
  unfold momentSum
  refine continuousOn_sum_fin3 fun i => ?_
  refine (continuous_apply i).continuousOn.mul (ContinuousOn.pow ?_ 100)
  have hcont_r := continuousOn_rStar h0 h1
  cases s <;> simp only [beliefU]
  · exact continuousOn_const.sub ((continuousOn_const.mul hcont_r).add continuousOn_const)
  · exact (continuousOn_const.mul hcont_r).add continuousOn_const

private lemma continuousOn_qOne (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (s : Bool) :
    ContinuousOn (fun φ => qOne h0 h1 φ s) (stdSimplex ℝ (Fin 3)) := by
  unfold qOne
  refine continuousOn_const.mul ?_
  refine (continuousOn_momentSum h0 h1 s).rpow_const fun φ hφ => Or.inl ?_
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (momentSum_bounds h0 h1 hφ s).1)

private lemma continuousOn_nextShare (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (s : Bool) :
    ContinuousOn (fun φ => nextShare h0 h1 φ s) (stdSimplex ℝ (Fin 3)) := by
  refine continuousOn_pi.mpr fun i => ?_
  unfold nextShare
  refine ContinuousOn.div ?_ (continuousOn_momentSum h0 h1 s) fun φ hφ =>
    ne_of_gt (lt_of_lt_of_le (by positivity) (momentSum_bounds h0 h1 hφ s).1)
  refine (continuous_apply i).continuousOn.mul (ContinuousOn.pow ?_ 100)
  have hcont_r := continuousOn_rStar h0 h1
  cases s <;> simp only [beliefU]
  · exact continuousOn_const.sub ((continuousOn_const.mul hcont_r).add continuousOn_const)
  · exact (continuousOn_const.mul hcont_r).add continuousOn_const

/-- Exact one-step CRRA Euler identity for `γ = 1/100`. -/
private lemma one_step_euler (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} (hφ : φ ∈ stdSimplex ℝ (Fin 3)) {i : Fin 3} (hi : 0 < φ i) (s : Bool) :
    (ceEconomy abar).β * beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s *
      (nextShare h0 h1 φ s i) ^ (-(1 / 100 : ℝ)) =
    (φ i) ^ (-(1 / 100 : ℝ)) * qOne h0 h1 φ s := by
  set p := beliefOfBool (ceEconomy abar) (rStar h0 h1 φ) i s
  set S := momentSum h0 h1 φ s
  have hr := (rStar_spec h0 h1 hφ).1
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) (beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (momentSum_bounds h0 h1 hφ s).1
  have hns : nextShare h0 h1 φ s i = φ i * p ^ (100 : ℕ) / S := rfl
  rw [hns, Real.div_rpow (mul_nonneg (le_of_lt hi) (by positivity)) (le_of_lt hS),
      Real.mul_rpow (le_of_lt hi) (by positivity),
      ← Real.rpow_natCast p 100, ← Real.rpow_mul (le_of_lt hp),
      show ((100 : ℕ) : ℝ) * (-(1 / 100 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_neg (le_of_lt hS)]
  unfold qOne
  change (ceEconomy abar).β * p * ((φ i) ^ (-(1 / 100 : ℝ)) * p⁻¹ / (S ^ ((1 : ℝ) / 100))⁻¹) =
         (φ i) ^ (-(1 / 100 : ℝ)) * ((ceEconomy abar).β * S ^ ((1 : ℝ) / 100))
  rw [div_inv_eq_mul]
  field_simp [ne_of_gt hp]

/-! ## Section 4: History recursion, summability, and continuity -/

/-- Recursive consumption share vector at history `h` starting from `φ₀`. -/
private noncomputable def shareAt (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) :
    (Fin 3 → ℝ) → History → (Fin 3 → ℝ)
  | φ₀, [] => φ₀
  | φ₀, s :: rest => shareAt h0 h1 (nextShare h0 h1 φ₀ s) rest

private lemma shareAt_mem_simplex (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (h : History) :
    shareAt h0 h1 φ₀ h ∈ stdSimplex ℝ (Fin 3) := by
  induction h generalizing φ₀ with
  | nil => exact hφ₀
  | cons s rest ih => exact ih (nextShare_mem_simplex h0 h1 hφ₀ s)

private lemma shareAt_eq_zero (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} {i : Fin 3} (hi : φ₀ i = 0) (h : History) :
    shareAt h0 h1 φ₀ h i = 0 := by
  induction h generalizing φ₀ with
  | nil => exact hi
  | cons s rest ih => exact ih (nextShare_eq_zero h0 h1 hi s)

private lemma shareAt_pos (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) {i : Fin 3} (hi : 0 < φ₀ i) (h : History) :
    0 < shareAt h0 h1 φ₀ h i := by
  induction h generalizing φ₀ with
  | nil => exact hi
  | cons s rest ih => exact ih (nextShare_mem_simplex h0 h1 hφ₀ s) (nextShare_pos h0 h1 hφ₀ hi s)

private lemma continuousOn_shareAt (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (h : History) :
    ContinuousOn (fun φ₀ => shareAt h0 h1 φ₀ h) (stdSimplex ℝ (Fin 3)) := by
  induction h with
  | nil => exact continuousOn_id
  | cons s rest ih =>
    exact ih.comp (continuousOn_nextShare h0 h1 s) fun φ₀ hφ₀ => nextShare_mem_simplex h0 h1 hφ₀ s

private noncomputable def rOf (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ₀ : Fin 3 → ℝ)
    (h : History) : ℝ :=
  rStar h0 h1 (shareAt h0 h1 φ₀ h)

private noncomputable def qOf (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ₀ : Fin 3 → ℝ)
    (h : History) (s : Bool) : ℝ :=
  qOne h0 h1 (shareAt h0 h1 φ₀ h) s

private noncomputable def cOf (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ₀ : Fin 3 → ℝ)
    (i : Fin 3) (h : History) : ℝ :=
  shareAt h0 h1 φ₀ h i

private lemma rOf_cons (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ₀ : Fin 3 → ℝ)
    (s : Bool) (h' : History) :
    rOf h0 h1 φ₀ (s :: h') = rOf h0 h1 (nextShare h0 h1 φ₀ s) h' := rfl

private lemma qOf_cons (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (φ₀ : Fin 3 → ℝ)
    (s : Bool) (h' : History) (s' : Bool) :
    qOf h0 h1 φ₀ (s :: h') s' = qOf h0 h1 (nextShare h0 h1 φ₀ s) h' s' := rfl

/-- Telescoping CRRA FOC identity along every history `h`. -/
private lemma foc_telescope (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) {i : Fin 3} (hi : 0 < φ₀ i) (h : History) :
    (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
      (cOf h0 h1 φ₀ i h) ^ (-(1 / 100 : ℝ)) =
    (φ₀ i) ^ (-(1 / 100 : ℝ)) * statePrice (qOf h0 h1 φ₀) h := by
  induction h generalizing φ₀ with
  | nil => simp [pathProb, statePrice, cOf, shareAt]
  | cons s rest ih =>
    have hns_mem := nextShare_mem_simplex h0 h1 hφ₀ s
    have hns_pos := nextShare_pos h0 h1 hφ₀ hi s
    have hih := ih hns_mem hns_pos
    have hstep := one_step_euler h0 h1 hφ₀ hi s
    simp only [List.length_cons, pow_succ', pathProb, statePrice, cOf, shareAt]
    have h1eq : (fun h' => rOf h0 h1 φ₀ (s :: h')) = rOf h0 h1 (nextShare h0 h1 φ₀ s) := rfl
    have h2eq : (fun h' => qOf h0 h1 φ₀ (s :: h')) = qOf h0 h1 (nextShare h0 h1 φ₀ s) := rfl
    rw [h1eq, h2eq]
    calc (ceEconomy abar).β * (ceEconomy abar).β ^ rest.length *
           (beliefOfBool (ceEconomy abar) (rOf h0 h1 φ₀ []) i s *
            pathProb (ceEconomy abar) (rOf h0 h1 (nextShare h0 h1 φ₀ s)) i rest) *
           (shareAt h0 h1 (nextShare h0 h1 φ₀ s) rest i) ^ (-(1 / 100 : ℝ))
        = (ceEconomy abar).β * beliefOfBool (ceEconomy abar) (rStar h0 h1 φ₀) i s *
            ((ceEconomy abar).β ^ rest.length *
             pathProb (ceEconomy abar) (rOf h0 h1 (nextShare h0 h1 φ₀ s)) i rest *
             (cOf h0 h1 (nextShare h0 h1 φ₀ s) i rest) ^ (-(1 / 100 : ℝ))) := by
            simp only [rOf, shareAt, cOf]; ring
      _ = (ceEconomy abar).β * beliefOfBool (ceEconomy abar) (rStar h0 h1 φ₀) i s *
            ((nextShare h0 h1 φ₀ s i) ^ (-(1 / 100 : ℝ)) *
             statePrice (qOf h0 h1 (nextShare h0 h1 φ₀ s)) rest) := by rw [hih]
      _ = ((ceEconomy abar).β * beliefOfBool (ceEconomy abar) (rStar h0 h1 φ₀) i s *
            (nextShare h0 h1 φ₀ s i) ^ (-(1 / 100 : ℝ))) *
            statePrice (qOf h0 h1 (nextShare h0 h1 φ₀ s)) rest := by ring
      _ = ((φ₀ i) ^ (-(1 / 100 : ℝ)) * qOne h0 h1 φ₀ s) *
            statePrice (qOf h0 h1 (nextShare h0 h1 φ₀ s)) rest := by rw [hstep]
      _ = (φ₀ i) ^ (-(1 / 100 : ℝ)) *
            (qOf h0 h1 φ₀ [] s * statePrice (qOf h0 h1 (nextShare h0 h1 φ₀ s)) rest) := by
            simp only [qOf, shareAt]; ring

private lemma statePrice_nonneg (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (h : History) :
    0 ≤ statePrice (qOf h0 h1 φ₀) h := by
  induction h generalizing φ₀ with
  | nil => simp [statePrice]
  | cons s rest ih =>
    simp only [statePrice]
    have hq : 0 ≤ qOf h0 h1 φ₀ [] s := by
      have := (qOne_bounds h0 h1 hφ₀ s).1
      show 0 ≤ qOne h0 h1 φ₀ s; linarith
    exact mul_nonneg hq (ih (nextShare_mem_simplex h0 h1 hφ₀ s))

private lemma statePrice_le_pow (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (h : History) :
    statePrice (qOf h0 h1 φ₀) h ≤ (9 / 100 : ℝ) ^ h.length := by
  induction h generalizing φ₀ with
  | nil => simp [statePrice]
  | cons s rest ih =>
    simp only [statePrice, List.length_cons, pow_succ']
    have hq : qOf h0 h1 φ₀ [] s ≤ 9 / 100 := (qOne_bounds h0 h1 hφ₀ s).2
    have hqnn : 0 ≤ qOf h0 h1 φ₀ [] s := by
      have := (qOne_bounds h0 h1 hφ₀ s).1
      show 0 ≤ qOne h0 h1 φ₀ s; linarith
    exact mul_le_mul hq (ih (nextShare_mem_simplex h0 h1 hφ₀ s))
      (statePrice_nonneg h0 h1 (nextShare_mem_simplex h0 h1 hφ₀ s) rest) (by norm_num)

private lemma pathProb_nonneg (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (i : Fin 3) (h : History) :
    0 ≤ pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h := by
  induction h generalizing φ₀ with
  | nil => simp [pathProb]
  | cons s rest ih =>
    simp only [pathProb]
    have hr := (rStar_spec h0 h1 hφ₀).1
    have hb : 0 ≤ beliefOfBool (ceEconomy abar) (rOf h0 h1 φ₀ []) i s := by
      have := (beliefOfBool_bounds h0 h1 hr.1 hr.2 i s).1
      show 0 ≤ beliefOfBool (ceEconomy abar) (rStar h0 h1 φ₀) i s; linarith
    exact mul_nonneg hb (ih (nextShare_mem_simplex h0 h1 hφ₀ s))

private lemma pathProb_le_one (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (i : Fin 3) (h : History) :
    pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h ≤ 1 := by
  induction h generalizing φ₀ with
  | nil => simp [pathProb]
  | cons s rest ih =>
    simp only [pathProb]
    have hr := (rStar_spec h0 h1 hφ₀).1
    have hb := beliefOfBool_bounds h0 h1 hr.1 hr.2 i s
    have h1r := ih (nextShare_mem_simplex h0 h1 hφ₀ s)
    have hnn := pathProb_nonneg h0 h1 (nextShare_mem_simplex h0 h1 hφ₀ s) i rest
    have hb_eq : rOf h0 h1 φ₀ [] = rStar h0 h1 φ₀ := rfl
    have hsub_eq : (fun h' => rOf h0 h1 φ₀ (s :: h')) = rOf h0 h1 (nextShare h0 h1 φ₀ s) := rfl
    rw [hb_eq, hsub_eq]
    nlinarith

/-- Enumeration of all histories of exact length `t`. -/
private def historiesOfLen : ℕ → Finset History
  | 0 => {[]}
  | t + 1 =>
    (historiesOfLen t).image (List.cons false) ∪
    (historiesOfLen t).image (List.cons true)

private lemma mem_historiesOfLen (t : ℕ) (h : History) :
    h ∈ historiesOfLen t ↔ h.length = t := by
  induction t generalizing h with
  | zero => simp [historiesOfLen]
  | succ t ih =>
    cases h with
    | nil => simp [historiesOfLen]
    | cons s rest =>
      cases s <;> simp [historiesOfLen, ih]

private lemma card_historiesOfLen (t : ℕ) : (historiesOfLen t).card = 2 ^ t := by
  induction t with
  | zero => simp [historiesOfLen]
  | succ t ih =>
    unfold historiesOfLen
    have hdisj : Disjoint ((historiesOfLen t).image (List.cons false))
                          ((historiesOfLen t).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      intro h hf ht
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp ht
      simp at heq
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih, pow_succ]
    ring

/-- Uniform geometric bound on a single time slice of any history function. -/
private lemma sum_statePrice_len_le (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (t : ℕ) :
    ∑ h ∈ historiesOfLen t, statePrice (qOf h0 h1 φ₀) h ≤ (18 / 100 : ℝ) ^ t := by
  calc ∑ h ∈ historiesOfLen t, statePrice (qOf h0 h1 φ₀) h
      ≤ ∑ _h ∈ historiesOfLen t, (9 / 100 : ℝ) ^ t :=
        Finset.sum_le_sum fun h hh => by
          have hl := (mem_historiesOfLen t h).mp hh
          rw [← hl]
          exact statePrice_le_pow h0 h1 hφ₀ h
    _ = ((historiesOfLen t).card : ℝ) * (9 / 100 : ℝ) ^ t := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ t * (9 / 100 : ℝ) ^ t := by rw [card_historiesOfLen]; push_cast; rfl
    _ = (18 / 100 : ℝ) ^ t := by rw [← mul_pow]; norm_num

/-- Uniform majorant `M(h) = (9/100)^{|h|}` is summable over `History`. -/
private lemma summable_geom_history :
    Summable (fun h : History => (9 / 100 : ℝ) ^ h.length) := by
  refine summable_of_sum_le (c := 50 / 41) (fun h => by positivity) fun s => ?_
  let T := (s.sup List.length) + 1
  have hsub : s ⊆ (Finset.range T).biUnion historiesOfLen := by
    intro h hh
    refine Finset.mem_biUnion.mpr ⟨h.length, Finset.mem_range.mpr ?_, (mem_historiesOfLen _ _).mpr rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hh)
  have hpw_disj : Set.PairwiseDisjoint (Finset.range T : Set ℕ) historiesOfLen := by
    intro t₁ _ t₂ _ hne
    change Disjoint (historiesOfLen t₁) (historiesOfLen t₂)
    rw [Finset.disjoint_left]
    intro h h1 h2
    exact hne (by rw [← (mem_historiesOfLen t₁ h).mp h1, (mem_historiesOfLen t₂ h).mp h2])
  calc ∑ h ∈ s, (9 / 100 : ℝ) ^ h.length
      ≤ ∑ h ∈ (Finset.range T).biUnion historiesOfLen, (9 / 100 : ℝ) ^ h.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ t ∈ Finset.range T, ∑ h ∈ historiesOfLen t, (9 / 100 : ℝ) ^ h.length :=
        Finset.sum_biUnion hpw_disj
    _ = ∑ t ∈ Finset.range T, (18 / 100 : ℝ) ^ t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        calc ∑ h ∈ historiesOfLen t, (9 / 100 : ℝ) ^ h.length
            = ∑ _h ∈ historiesOfLen t, (9 / 100 : ℝ) ^ t :=
              Finset.sum_congr rfl fun h hh => by rw [(mem_historiesOfLen t h).mp hh]
          _ = (2 : ℝ) ^ t * (9 / 100 : ℝ) ^ t := by
              simp [Finset.sum_const, nsmul_eq_mul, card_historiesOfLen]
          _ = (18 / 100 : ℝ) ^ t := by rw [← mul_pow]; norm_num
    _ ≤ ∑' t : ℕ, (18 / 100 : ℝ) ^ t :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          fun _ _ => by positivity
    _ = 50 / 41 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private lemma summable_statePrice (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) :
    Summable (fun h : History => statePrice (qOf h0 h1 φ₀) h) :=
  Summable.of_nonneg_of_le (statePrice_nonneg h0 h1 hφ₀)
    (statePrice_le_pow h0 h1 hφ₀) summable_geom_history

private lemma summable_budget (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    Summable (fun h : History => statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h) := by
  refine Summable.of_nonneg_of_le ?_ ?_ summable_geom_history
  · intro h
    exact mul_nonneg (statePrice_nonneg h0 h1 hφ₀ h) ((shareAt_mem_simplex h0 h1 hφ₀ h).1 i)
  · intro h
    have hc_le : cOf h0 h1 φ₀ i h ≤ 1 := by
      have hm := shareAt_mem_simplex h0 h1 hφ₀ h
      have := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i)
      rwa [hm.2] at this
    calc statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h
        ≤ statePrice (qOf h0 h1 φ₀) h * 1 :=
          mul_le_mul_of_nonneg_left hc_le (statePrice_nonneg h0 h1 hφ₀ h)
      _ = statePrice (qOf h0 h1 φ₀) h := mul_one _
      _ ≤ (9 / 100 : ℝ) ^ h.length := statePrice_le_pow h0 h1 hφ₀ h

private lemma summable_utility (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {φ₀ : Fin 3 → ℝ} (hφ₀ : φ₀ ∈ stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    Summable (fun h : History =>
      (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
        crraUtility (ceEconomy abar).γ (cOf h0 h1 φ₀ i h)) := by
  have hsum_maj : Summable (fun h : History => (100 / 99 : ℝ) * (1 / 10 : ℝ) ^ h.length) := by
    refine Summable.mul_left _ (summable_of_sum_le (c := 5 / 4) (fun h => by positivity) fun s => ?_)
    let T := (s.sup List.length) + 1
    have hsub : s ⊆ (Finset.range T).biUnion historiesOfLen := fun h hh =>
      Finset.mem_biUnion.mpr ⟨h.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := List.length) hh)), (mem_historiesOfLen _ _).mpr rfl⟩
    have hpw_disj : Set.PairwiseDisjoint (Finset.range T : Set ℕ) historiesOfLen := by
      intro t₁ _ t₂ _ hne
      change Disjoint (historiesOfLen t₁) (historiesOfLen t₂)
      rw [Finset.disjoint_left]
      intro h h1 h2
      exact hne (by rw [← (mem_historiesOfLen t₁ h).mp h1, (mem_historiesOfLen t₂ h).mp h2])
    calc ∑ h ∈ s, (1 / 10 : ℝ) ^ h.length
        ≤ ∑ h ∈ (Finset.range T).biUnion historiesOfLen, (1 / 10 : ℝ) ^ h.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ t ∈ Finset.range T, (1 / 5 : ℝ) ^ t := by
          rw [Finset.sum_biUnion hpw_disj]
          refine Finset.sum_congr rfl fun t _ => ?_
          calc ∑ h ∈ historiesOfLen t, (1 / 10 : ℝ) ^ h.length
              = ∑ _h ∈ historiesOfLen t, (1 / 10 : ℝ) ^ t :=
                Finset.sum_congr rfl fun h hh => by rw [(mem_historiesOfLen t h).mp hh]
            _ = (2 : ℝ) ^ t * (1 / 10 : ℝ) ^ t := by
                simp [Finset.sum_const, nsmul_eq_mul, card_historiesOfLen]
            _ = (1 / 5 : ℝ) ^ t := by rw [← mul_pow]; norm_num
      _ ≤ ∑' t : ℕ, (1 / 5 : ℝ) ^ t :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            fun _ _ => by positivity
      _ = 5 / 4 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  refine Summable.of_nonneg_of_le ?_ ?_ hsum_maj
  · intro h
    have hc := (shareAt_mem_simplex h0 h1 hφ₀ h).1 i
    have hu : 0 ≤ crraUtility (ceEconomy abar).γ (cOf h0 h1 φ₀ i h) := by
      unfold crraUtility
      have : (ceEconomy abar).γ = 1 / 100 := rfl
      rw [this]
      exact div_nonneg (Real.rpow_nonneg hc _) (by norm_num)
    exact mul_nonneg (mul_nonneg (by dsimp [ceEconomy]; positivity)
      (pathProb_nonneg h0 h1 hφ₀ i h)) hu
  · intro h
    have hm := shareAt_mem_simplex h0 h1 hφ₀ h
    have hc_le : cOf h0 h1 φ₀ i h ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i)
      rwa [hm.2] at this
    have hu_le : crraUtility (ceEconomy abar).γ (cOf h0 h1 φ₀ i h) ≤ 100 / 99 := by
      unfold crraUtility
      have : (ceEconomy abar).γ = 1 / 100 := rfl
      rw [this]
      have hpow : (cOf h0 h1 φ₀ i h) ^ (1 - (1 : ℝ) / 100) ≤ 1 :=
        Real.rpow_le_one (hm.1 i) hc_le (by norm_num)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hp_le := pathProb_le_one h0 h1 hφ₀ i h
    have hβ : (ceEconomy abar).β = 1 / 10 := rfl
    rw [hβ]
    have hprod : (1 / 10 : ℝ) ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h ≤
        (1 / 10 : ℝ) ^ h.length := by
      calc (1 / 10 : ℝ) ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h
          ≤ (1 / 10 : ℝ) ^ h.length * 1 := mul_le_mul_of_nonneg_left hp_le (by positivity)
        _ = (1 / 10 : ℝ) ^ h.length := mul_one _
    calc (1 / 10 : ℝ) ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
           crraUtility (ceEconomy abar).γ (cOf h0 h1 φ₀ i h)
        ≤ (1 / 10 : ℝ) ^ h.length * (100 / 99) :=
          mul_le_mul hprod hu_le (by
            unfold crraUtility
            have : (ceEconomy abar).γ = 1 / 100 := rfl
            rw [this]
            exact div_nonneg (Real.rpow_nonneg (hm.1 i) _) (by norm_num)) (by positivity)
      _ = (100 / 99 : ℝ) * (1 / 10 : ℝ) ^ h.length := mul_comm _ _

private lemma continuousOn_statePrice (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (h : History) :
    ContinuousOn (fun φ₀ => statePrice (qOf h0 h1 φ₀) h) (stdSimplex ℝ (Fin 3)) := by
  induction h with
  | nil => exact continuousOn_const
  | cons s rest ih =>
    simp only [statePrice]
    have hq : ContinuousOn (fun φ₀ => qOf h0 h1 φ₀ [] s) (stdSimplex ℝ (Fin 3)) :=
      continuousOn_qOne h0 h1 s
    have hrest : ContinuousOn (fun φ₀ => statePrice (fun h' => qOf h0 h1 φ₀ (s :: h')) rest)
        (stdSimplex ℝ (Fin 3)) :=
      ih.comp (continuousOn_nextShare h0 h1 s) fun φ₀ hφ₀ => nextShare_mem_simplex h0 h1 hφ₀ s
    exact hq.mul hrest

/-- Continuity of a `tsum` over `History` dominated uniformly on `Δ³` by `(9/100)^{|h|}`. -/
private lemma continuousOn_tsum_history {f : (Fin 3 → ℝ) → History → ℝ}
    (hf_cont : ∀ h, ContinuousOn (fun φ => f φ h) (stdSimplex ℝ (Fin 3)))
    (hf_bound : ∀ φ ∈ stdSimplex ℝ (Fin 3), ∀ h, ‖f φ h‖ ≤ (9 / 100 : ℝ) ^ h.length) :
    ContinuousOn (fun φ => ∑' h : History, f φ h) (stdSimplex ℝ (Fin 3)) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_tsum (fun h => continuousOn_iff_continuous_restrict.mp (hf_cont h))
    summable_geom_history fun h φ => hf_bound φ φ.2 h

private lemma continuousOn_pv_statePrice (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (i : Fin 3) :
    ContinuousOn (fun φ₀ => presentValue (qOf h0 h1 φ₀) (fun _ => (ceEconomy abar).e i))
      (stdSimplex ℝ (Fin 3)) := by
  unfold presentValue
  refine continuousOn_tsum_history
    (fun h => (continuousOn_statePrice h0 h1 h).mul continuousOn_const) fun φ₀ hφ₀ h => ?_
  have he_nn : 0 ≤ (ceEconomy abar).e i := by fin_cases i <;> simp [ceEconomy] <;> norm_num
  have he_le : (ceEconomy abar).e i ≤ 1 := by fin_cases i <;> simp [ceEconomy] <;> norm_num
  rw [Real.norm_of_nonneg (mul_nonneg (statePrice_nonneg h0 h1 hφ₀ h) he_nn)]
  calc statePrice (qOf h0 h1 φ₀) h * (ceEconomy abar).e i
      ≤ statePrice (qOf h0 h1 φ₀) h * 1 :=
        mul_le_mul_of_nonneg_left he_le (statePrice_nonneg h0 h1 hφ₀ h)
    _ = statePrice (qOf h0 h1 φ₀) h := mul_one _
    _ ≤ (9 / 100 : ℝ) ^ h.length := statePrice_le_pow h0 h1 hφ₀ h

private lemma continuousOn_pv_cons (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) (i : Fin 3) :
    ContinuousOn (fun φ₀ => presentValue (qOf h0 h1 φ₀) (cOf h0 h1 φ₀ i))
      (stdSimplex ℝ (Fin 3)) := by
  unfold presentValue
  refine continuousOn_tsum_history
    (fun h => (continuousOn_statePrice h0 h1 h).mul
      ((continuous_apply i).continuousOn.comp (continuousOn_shareAt h0 h1 h) (fun _ _ => mem_univ _)))
    fun φ₀ hφ₀ h => ?_
  have hm := shareAt_mem_simplex h0 h1 hφ₀ h
  have hc_le : cOf h0 h1 φ₀ i h ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i)
    rwa [hm.2] at this
  have hc_nn : 0 ≤ cOf h0 h1 φ₀ i h := hm.1 i
  rw [Real.norm_of_nonneg (mul_nonneg (statePrice_nonneg h0 h1 hφ₀ h) hc_nn)]
  calc statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h
      ≤ statePrice (qOf h0 h1 φ₀) h * 1 :=
        mul_le_mul_of_nonneg_left hc_le (statePrice_nonneg h0 h1 hφ₀ h)
    _ = statePrice (qOf h0 h1 φ₀) h := mul_one _
    _ ≤ (9 / 100 : ℝ) ^ h.length := statePrice_le_pow h0 h1 hφ₀ h

/-! ## Section 5: Solving the three date-0 budget equations via `kkm_fin3` -/

private lemma exists_budget_fixed_point (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) :
    ∃ φ₀ ∈ stdSimplex ℝ (Fin 3),
      (∀ i : Fin 3, 0 < φ₀ i) ∧
      (∀ i : Fin 3,
        presentValue (qOf h0 h1 φ₀) (cOf h0 h1 φ₀ i) =
        presentValue (qOf h0 h1 φ₀) (fun _ => (ceEconomy abar).e i)) := by
  let pvC : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i φ₀ => presentValue (qOf h0 h1 φ₀) (cOf h0 h1 φ₀ i)
  let pvE : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i φ₀ => presentValue (qOf h0 h1 φ₀) (fun _ => (ceEconomy abar).e i)
  let F : Fin 3 → Set (Fin 3 → ℝ) := fun i => stdSimplex ℝ (Fin 3) ∩ {φ₀ | pvE i φ₀ ≤ pvC i φ₀}
  have hclosed : ∀ i : Fin 3, IsClosed (F i) := fun i => by
    have hle : IsClosed {φ₀ ∈ stdSimplex ℝ (Fin 3) | pvE i φ₀ - pvC i φ₀ ≤ 0} :=
      ((continuousOn_pv_statePrice h0 h1 i).sub (continuousOn_pv_cons h0 h1 i)).preimage_isClosed_of_isClosed
        (isClosed_stdSimplex ℝ (Fin 3)) isClosed_Iic
    convert hle using 1
    ext φ₀; simp [F]
  -- Walras's law: ∑ i, (pvC i φ₀ - pvE i φ₀) = 0 for all φ₀ ∈ Δ³
  have hwalras : ∀ φ₀ ∈ stdSimplex ℝ (Fin 3),
      ∑ i : Fin 3, (pvC i φ₀ - pvE i φ₀) = 0 := by
    intro φ₀ hφ₀
    have hsumC : ∑ i : Fin 3, pvC i φ₀ = ∑' h : History, statePrice (qOf h0 h1 φ₀) h := by
      unfold pvC presentValue
      rw [← Summable.tsum_finsetSum (fun i _ => summable_budget h0 h1 hφ₀ i)]
      congr 1; ext h
      rw [← Finset.mul_sum]
      change statePrice (qOf h0 h1 φ₀) h * ∑ i : Fin 3, shareAt h0 h1 φ₀ h i = _
      rw [(shareAt_mem_simplex h0 h1 hφ₀ h).2, mul_one]
    have hsumE : ∑ i : Fin 3, pvE i φ₀ = ∑' h : History, statePrice (qOf h0 h1 φ₀) h := by
      unfold pvE presentValue
      have hEsumm : ∀ i : Fin 3, Summable (fun h : History => statePrice (qOf h0 h1 φ₀) h * (ceEconomy abar).e i) :=
        fun i => (summable_statePrice h0 h1 hφ₀).mul_right _
      rw [← Summable.tsum_finsetSum (fun i _ => hEsumm i)]
      congr 1; ext h
      rw [← Finset.mul_sum]
      have hEsum : ∑ i : Fin 3, (ceEconomy abar).e i = 1 := by
        simp [Fin.sum_univ_three, ceEconomy]; norm_num
      rw [hEsum, mul_one]
    rw [Finset.sum_sub_distrib, hsumC, hsumE, sub_self]
  -- Face condition: for every φ₀ ∈ Δ³, some i with φ₀ i ≠ 0 has pvE i φ₀ ≤ pvC i φ₀
  have hface : ∀ φ₀ ∈ stdSimplex ℝ (Fin 3), ∃ i : Fin 3, φ₀ i ≠ 0 ∧ φ₀ ∈ F i := by
    intro φ₀ hφ₀
    by_contra hno
    push Not at hno
    have hlt_all : ∀ i : Fin 3, pvC i φ₀ < pvE i φ₀ := by
      intro i
      by_cases hi : φ₀ i = 0
      · have hc0 : pvC i φ₀ = 0 := by
          unfold pvC presentValue
          simp_rw [show ∀ h, cOf h0 h1 φ₀ i h = 0 from fun h => shareAt_eq_zero h0 h1 hi h]
          simp
        have he_pos : 0 < pvE i φ₀ := by
          unfold pvE presentValue
          have hterm_pos : 0 < statePrice (qOf h0 h1 φ₀) [] * (ceEconomy abar).e i := by
            simp only [statePrice, one_mul]
            fin_cases i <;> simp [ceEconomy] <;> norm_num
          exact lt_of_lt_of_le hterm_pos
            (((summable_statePrice h0 h1 hφ₀).mul_right _).le_tsum []
              fun h _ => mul_nonneg (statePrice_nonneg h0 h1 hφ₀ h)
                (by fin_cases i <;> simp [ceEconomy] <;> norm_num))
        linarith
      · have hnotF : φ₀ ∉ F i := hno i hi
        have : ¬ (pvE i φ₀ ≤ pvC i φ₀) := fun h => hnotF ⟨hφ₀, h⟩
        exact lt_of_not_ge this
    have hsum_neg : ∑ i : Fin 3, (pvC i φ₀ - pvE i φ₀) < 0 :=
      Finset.sum_neg (fun i _ => sub_neg.mpr (hlt_all i)) Finset.univ_nonempty
    linarith [hwalras φ₀ hφ₀]
  obtain ⟨φ₀, hφ₀, hmem⟩ := kkm_fin3 hclosed hface
  have heq : ∀ i : Fin 3, pvC i φ₀ = pvE i φ₀ := by
    intro i
    have hge_all : ∀ j : Fin 3, 0 ≤ pvC j φ₀ - pvE j φ₀ := fun j => sub_nonneg.mpr (hmem j).2
    have hz : pvC i φ₀ - pvE i φ₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hge_all j)).mp (hwalras φ₀ hφ₀) i (Finset.mem_univ i)
    linarith
  have hpos : ∀ i : Fin 3, 0 < φ₀ i := by
    intro i
    by_contra hnp
    have hi0 : φ₀ i = 0 := le_antisymm (not_lt.mp hnp) (hφ₀.1 i)
    have hc0 : pvC i φ₀ = 0 := by
      unfold pvC presentValue
      simp_rw [show ∀ h, cOf h0 h1 φ₀ i h = 0 from fun h => shareAt_eq_zero h0 h1 hi0 h]
      simp
    have he_pos : 0 < pvE i φ₀ := by
      unfold pvE presentValue
      have hterm_pos : 0 < statePrice (qOf h0 h1 φ₀) [] * (ceEconomy abar).e i := by
        simp only [statePrice, one_mul]
        fin_cases i <;> simp [ceEconomy] <;> norm_num
      exact lt_of_lt_of_le hterm_pos
        (((summable_statePrice h0 h1 hφ₀).mul_right _).le_tsum []
          fun h _ => mul_nonneg (statePrice_nonneg h0 h1 hφ₀ h)
            (by fin_cases i <;> simp [ceEconomy] <;> norm_num))
    linarith [heq i]
  exact ⟨φ₀, hφ₀, hpos, heq⟩

/-! ## Section 6: CRRA concavity ⇒ optimality ⇒ `IsConsensusEquilibrium` -/

/-- Tangent-line inequality for `crraUtility γ` with `0 < γ < 1`:
    for all `c > 0` and `c' ≥ 0`, `u(c') ≤ u(c) + c^{-γ} (c' - c)`. -/
private lemma crraUtility_le_tangent {γ c c' : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hc' : 0 ≤ c') :
    crraUtility γ c' ≤ crraUtility γ c + c ^ (-γ) * (c' - c) := by
  have hpos1 : 0 < 1 - γ := by linarith
  by_cases hcmp : c' = c
  · subst hcmp; simp
  · rcases lt_or_gt_of_ne hcmp with hlt | hgt
    · -- c' < c: MVT gives ξ ∈ (c', c) with (u(c) - u(c'))/(c - c') = ξ^{-γ} ≥ c^{-γ}
      have hcont : ContinuousOn (crraUtility γ) (Icc c' c) := by
        unfold crraUtility
        exact (continuousOn_id.rpow_const fun _ _ => Or.inr (le_of_lt hpos1)).div_const _
      have hdiff : DifferentiableOn ℝ (crraUtility γ) (Ioo c' c) := fun t ht =>
        ((Real.hasDerivAt_rpow_const (p := 1 - γ) (x := t)
          (Or.inl (ne_of_gt (lt_of_le_of_lt hc' ht.1)))).div_const (1 - γ)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (crraUtility γ) hlt hcont hdiff
      have hξpos : 0 < ξ := lt_of_le_of_lt hc' hξ.1
      have hdξ : deriv (crraUtility γ) ξ = ξ ^ (-γ) := by
        unfold crraUtility
        rw [((Real.hasDerivAt_rpow_const (p := 1 - γ) (x := ξ) (Or.inl (ne_of_gt hξpos))).div_const (1 - γ)).deriv]
        rw [show 1 - γ - 1 = -γ by ring]
        field_simp [ne_of_gt hpos1]
      have hsec : c ^ (-γ) ≤ (crraUtility γ c - crraUtility γ c') / (c - c') := by
        rw [← hmv, hdξ]
        exact Real.rpow_le_rpow_of_nonpos hξpos (le_of_lt hξ.2) (by linarith)
      have hpos : 0 < c - c' := by linarith
      rw [le_div_iff₀ hpos] at hsec
      linarith
    · -- c' > c: secant slope ≤ derivative at c
      have hcont : ContinuousOn (crraUtility γ) (Icc c c') := by
        unfold crraUtility
        exact (continuousOn_id.rpow_const fun _ _ => Or.inr (le_of_lt hpos1)).div_const _
      have hdiff : DifferentiableOn ℝ (crraUtility γ) (Ioo c c') := fun t ht =>
        ((Real.hasDerivAt_rpow_const (p := 1 - γ) (x := t)
          (Or.inl (ne_of_gt (lt_trans hc ht.1)))).div_const (1 - γ)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (crraUtility γ) hgt hcont hdiff
      have hξpos : 0 < ξ := lt_trans hc hξ.1
      have hdξ : deriv (crraUtility γ) ξ = ξ ^ (-γ) := by
        unfold crraUtility
        rw [((Real.hasDerivAt_rpow_const (p := 1 - γ) (x := ξ) (Or.inl (ne_of_gt hξpos))).div_const (1 - γ)).deriv]
        rw [show 1 - γ - 1 = -γ by ring]
        field_simp [ne_of_gt hpos1]
      have hle : (crraUtility γ c' - crraUtility γ c) / (c' - c) ≤ c ^ (-γ) := by
        rw [← hmv, hdξ]
        exact Real.rpow_le_rpow_of_nonpos hc (le_of_lt hξ.1) (by linarith)
      have hpos : 0 < c' - c := by linarith
      rw [div_le_iff₀ hpos] at hle
      linarith

/-- **Main theorem:** For every `abar ∈ (0, 8/100000]`, a consensus equilibrium
    of `ceEconomy abar` exists. -/
theorem exists_consensus_equilibrium (abar : ℝ) (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) :
    ∃ (c : Fin 3 → History → ℝ) (q : History → Bool → ℝ) (r : History → ℝ),
      IsConsensusEquilibrium (ceEconomy abar) c q r := by
  obtain ⟨φ₀, hφ₀, hφ₀_pos, hbudget⟩ := exists_budget_fixed_point h0 h1
  refine ⟨cOf h0 h1 φ₀, qOf h0 h1 φ₀, rOf h0 h1 φ₀, ?_⟩
  refine {
    q_pos := fun h s => by
      have := (qOne_bounds h0 h1 (shareAt_mem_simplex h0 h1 hφ₀ h) s).1
      show 0 < qOne h0 h1 (shareAt h0 h1 φ₀ h) s; linarith
    r_eq := fun h => rStar_eq_qOne_ratio h0 h1 (shareAt_mem_simplex h0 h1 hφ₀ h)
    c_nonneg := fun i h => (shareAt_mem_simplex h0 h1 hφ₀ h).1 i
    market_clearing := fun h => by
      have hm := shareAt_mem_simplex h0 h1 hφ₀ h
      calc ∑ i : Fin 3, cOf h0 h1 φ₀ i h
          = ∑ i : Fin 3, shareAt h0 h1 φ₀ h i := rfl
        _ = 1 := hm.2
        _ = ∑ i : Fin 3, (ceEconomy abar).e i := by
            simp [Fin.sum_univ_three, ceEconomy]; norm_num
    endowment_pv_summable := fun i => (summable_statePrice h0 h1 hφ₀).mul_right _
    budget_summable := fun i => summable_budget h0 h1 hφ₀ i
    utility_summable := fun i => summable_utility h0 h1 hφ₀ i
    budget_eq := hbudget
    optimal := fun i c' hc'_nn hc'_bsum hc'_usum hc'_bud => by
      have hlam_nn : 0 ≤ (φ₀ i) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg (le_of_lt (hφ₀_pos i)) _
      have hpw : ∀ h : History,
          (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
            crraUtility (ceEconomy abar).γ (c' h) ≤
          (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
            crraUtility (ceEconomy abar).γ (cOf h0 h1 φ₀ i h) +
          (φ₀ i) ^ (-(1 / 100 : ℝ)) *
            (statePrice (qOf h0 h1 φ₀) h * c' h -
             statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h) := by
        intro h
        have hch_pos : 0 < cOf h0 h1 φ₀ i h := shareAt_pos h0 h1 hφ₀ (hφ₀_pos i) h
        have htang := crraUtility_le_tangent (γ := (ceEconomy abar).γ)
          (by dsimp [ceEconomy]; norm_num) (by dsimp [ceEconomy]; norm_num) hch_pos (hc'_nn h)
        have hwt_nn : 0 ≤ (ceEconomy abar).β ^ h.length *
            pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h :=
          mul_nonneg (by dsimp [ceEconomy]; positivity) (pathProb_nonneg h0 h1 hφ₀ i h)
        have hmul := mul_le_mul_of_nonneg_left htang hwt_nn
        have hfoc := foc_telescope h0 h1 hφ₀ (hφ₀_pos i) h
        have hγ : (ceEconomy abar).γ = 1 / 100 := rfl
        rw [hγ] at hmul ⊢
        calc (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
               crraUtility (1 / 100) (c' h)
            ≤ (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
               crraUtility (1 / 100) (cOf h0 h1 φ₀ i h) +
              ((ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
               (cOf h0 h1 φ₀ i h) ^ (-(1 / 100 : ℝ))) * (c' h - cOf h0 h1 φ₀ i h) := by linarith
          _ = (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
               crraUtility (1 / 100) (cOf h0 h1 φ₀ i h) +
              ((φ₀ i) ^ (-(1 / 100 : ℝ)) * statePrice (qOf h0 h1 φ₀) h) *
                (c' h - cOf h0 h1 φ₀ i h) := by rw [hfoc]
          _ = (ceEconomy abar).β ^ h.length * pathProb (ceEconomy abar) (rOf h0 h1 φ₀) i h *
               crraUtility (1 / 100) (cOf h0 h1 φ₀ i h) +
              (φ₀ i) ^ (-(1 / 100 : ℝ)) *
                (statePrice (qOf h0 h1 φ₀) h * c' h -
                 statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h) := by ring
      have hdiff_sum : Summable (fun h : History =>
          (φ₀ i) ^ (-(1 / 100 : ℝ)) *
            (statePrice (qOf h0 h1 φ₀) h * c' h -
             statePrice (qOf h0 h1 φ₀) h * cOf h0 h1 φ₀ i h)) :=
        (hc'_bsum.sub (summable_budget h0 h1 hφ₀ i)).mul_left _
      have hrhs_sum := (summable_utility h0 h1 hφ₀ i).add hdiff_sum
      have htsum_le := Summable.tsum_le_tsum hpw hc'_usum hrhs_sum
      rw [Summable.tsum_add (summable_utility h0 h1 hφ₀ i) hdiff_sum,
          tsum_mul_left,
          Summable.tsum_sub hc'_bsum (summable_budget h0 h1 hφ₀ i)] at htsum_le
      have hbud_le :
          presentValue (qOf h0 h1 φ₀) c' - presentValue (qOf h0 h1 φ₀) (cOf h0 h1 φ₀ i) ≤ 0 := by
        linarith [hc'_bud, hbudget i]
      have hnonpos : (φ₀ i) ^ (-(1 / 100 : ℝ)) *
          (presentValue (qOf h0 h1 φ₀) c' - presentValue (qOf h0 h1 φ₀) (cOf h0 h1 φ₀ i)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_nn hbud_le
      unfold expectedUtility presentValue at *
      linarith
  }

end EquilibriumExistence

#print axioms exists_consensus_equilibrium

end DindoMassariLowRRA
