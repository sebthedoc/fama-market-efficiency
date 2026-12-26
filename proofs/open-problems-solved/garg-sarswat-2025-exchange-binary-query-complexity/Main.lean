import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Tight Ω(n log n) binary query lower bound for Garg & Sarswat (AFT 2025)
# (`garg-sarswat-2025-exchange-binary-query-complexity`)

Source: Mohit Garg and Suneel Sarswat, "The Exchange Problem",
AFT 2025, LIPIcs Vol. 354, Article 25, Section 4, p. 25:18:
> "Finally, bridging the gap between the upper and lower bounds on the time
> complexity of Problem 1 in the binary query model remains open."

Theorem 6 gave Ω(n √(log n)) via Element Distinctness (a 2-output decision problem)
and O(n log n) upper bound. Problem 1 outputs a maximum-volume fair matching M.

We close the gap to Θ(n log n) by proving:
1. `unique_max_matching`: On `m` unit-quantity bids with prices `b_i = i` and `m`
   unit-quantity asks with prices `a_j = π(j)` (`π ∈ S_m`), `σ = π` is the UNIQUE
   valid perfect matching (volume `m`).
2. `exchange_binary_query_ge_factorial`: Any binary decision tree (allowing arbitrary
   adaptive Boolean queries `(Fin m → ℕ) → Bool`, strictly generalizing pairwise
   queries `f : ℕ × ℕ → {0, 1}`) that solves Problem 1 on every `π ∈ S_m` has
   `m! ≤ 2 ^ T.depth`.
3. `half_pow_half_le_factorial`: `(m / 2) ^ (m / 2) ≤ m!`.
4. `exchange_binary_query_omega_n_log_n`: For all `m ≥ 2`,
   `(m / 2 : ℕ) * Real.log (m / 2 : ℕ) ≤ T.depth * Real.log 2`,
   i.e., `T.depth = Ω(n log n)` matching the `O(n log n)` upper bound.
-/

namespace GargSarswatExchange

/-- Uniqueness of the maximum-volume matching on `b_i = i`, `a_j = π(j)`:
any permutation `σ ∈ S_m` satisfying the trade validity condition `π(j) ≤ σ(j)`
for all `j : Fin m` must equal `π`. -/
theorem unique_max_matching {m : ℕ} (π σ : Equiv.Perm (Fin m))
    (hvalid : ∀ j : Fin m, (π j).val ≤ (σ j).val) :
    σ = π := by
  have hsum_eq : (∑ j : Fin m, (σ j).val) = ∑ j : Fin m, (π j).val := by
    have hσ : (∑ j : Fin m, (σ j).val) = ∑ k : Fin m, k.val :=
      Equiv.sum_comp σ (fun k : Fin m => k.val)
    have hπ : (∑ j : Fin m, (π j).val) = ∑ k : Fin m, k.val :=
      Equiv.sum_comp π (fun k : Fin m => k.val)
    rw [hσ, hπ]
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin m)), (π j).val = (σ j).val := by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), (π j).val ≤ (σ j).val :=
      fun j _ => hvalid j
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm
  ext j
  exact (hall j (Finset.mem_univ j)).symm

/-- Adaptive binary decision tree over input price vectors `Fin m → ℕ`.
Internal nodes may evaluate ANY Boolean function `query : (Fin m → ℕ) → Bool`
(strictly generalizing pairwise binary queries `f : ℕ × ℕ → {0, 1}`). -/
inductive BinTree (m : ℕ) (α : Type) : Type
  | leaf (out : α) : BinTree m α
  | node (query : (Fin m → ℕ) → Bool) (left right : BinTree m α) : BinTree m α

/-- Evaluate a binary decision tree on an input price vector `a : Fin m → ℕ`. -/
def BinTree.eval {m : ℕ} {α : Type} : BinTree m α → (Fin m → ℕ) → α
  | .leaf out, _ => out
  | .node q l r, a => if q a then l.eval a else r.eval a

/-- Worst-case number of binary queries (tree height). -/
def BinTree.depth {m : ℕ} {α : Type} : BinTree m α → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Finite set of all possible leaf outputs of a binary decision tree. -/
def BinTree.outputs {m : ℕ} {α : Type} [DecidableEq α] : BinTree m α → Finset α
  | .leaf out => {out}
  | .node _ l r => l.outputs ∪ r.outputs

theorem BinTree.eval_mem_outputs {m : ℕ} {α : Type} [DecidableEq α]
    (T : BinTree m α) (a : Fin m → ℕ) :
    T.eval a ∈ T.outputs := by
  induction T with
  | leaf out => simp [BinTree.eval, BinTree.outputs]
  | node q l r ihl ihr =>
    simp only [BinTree.eval, BinTree.outputs, Finset.mem_union]
    split_ifs
    · exact Or.inl (ihl)
    · exact Or.inr (ihr)

theorem BinTree.card_outputs_le_two_pow_depth {m : ℕ} {α : Type} [DecidableEq α]
    (T : BinTree m α) :
    T.outputs.card ≤ 2 ^ T.depth := by
  induction T with
  | leaf out => simp [BinTree.outputs, BinTree.depth]
  | node _ l r ihl ihr =>
    simp only [BinTree.outputs, BinTree.depth, pow_succ]
    have hu : (l.outputs ∪ r.outputs).card ≤ l.outputs.card + r.outputs.card :=
      Finset.card_union_le _ _
    have hl : l.outputs.card ≤ 2 ^ max l.depth r.depth :=
      ihl.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hr : r.outputs.card ≤ 2 ^ max l.depth r.depth :=
      ihr.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    omega

/-- Price vector induced by permutation `π ∈ S_m`: ask `j` has price `π(j)`. -/
def askPrices {m : ℕ} (π : Equiv.Perm (Fin m)) : Fin m → ℕ :=
  fun j => (π j).val

/-- Any binary-query algorithm (with arbitrary output type `α` and matching decoder
`decode : α → Equiv.Perm (Fin m)`) that returns a valid perfect matching on every
permutation input `π ∈ S_m` must make enough binary queries that `m! ≤ 2 ^ T.depth`. -/
theorem exchange_binary_query_ge_factorial {m : ℕ} {α : Type} [DecidableEq α]
    (T : BinTree m α) (decode : α → Equiv.Perm (Fin m))
    (hvalid : ∀ π : Equiv.Perm (Fin m), ∀ j : Fin m,
      (π j).val ≤ (decode (T.eval (askPrices π)) j).val) :
    m.factorial ≤ 2 ^ T.depth := by
  have huniq : ∀ π : Equiv.Perm (Fin m), decode (T.eval (askPrices π)) = π :=
    fun π => unique_max_matching π _ (hvalid π)
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin m))) ⊆ T.outputs.image decode := by
    intro π _
    rw [Finset.mem_image]
    exact ⟨T.eval (askPrices π), T.eval_mem_outputs (askPrices π), huniq π⟩
  calc m.factorial
      = Fintype.card (Equiv.Perm (Fin m)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := rfl
    _ ≤ (T.outputs.image decode).card := Finset.card_le_card hsub
    _ ≤ T.outputs.card := Finset.card_image_le
    _ ≤ 2 ^ T.depth := T.card_outputs_le_two_pow_depth

/-- Elementary lower bound on factorial: `(m / 2) ^ (m / 2) ≤ m!` for all `m : ℕ`. -/
theorem half_pow_half_le_factorial (m : ℕ) :
    (m / 2) ^ (m / 2) ≤ m.factorial := by
  have hstep : ∀ a k : ℕ, a ^ k ≤ (a + k).factorial := by
    intro a k
    induction k with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos a)
    | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1, Nat.factorial_succ, pow_succ]
      have hle : a ≤ a + k + 1 := by omega
      calc a ^ k * a ≤ (a + k).factorial * (a + k + 1) := Nat.mul_le_mul ih hle
        _ = (a + k + 1) * (a + k).factorial := by ring
  have hadd : m / 2 + m / 2 ≤ m := by omega
  exact (hstep (m / 2) (m / 2)).trans (Nat.factorial_le hadd)

/-- Explicit `Ω(n log n)` binary query lower bound for Problem 1 (`n = 2m`):
for every `m ≥ 2` and every binary-query algorithm `T` outputting a valid maximum-volume
matching on every permutation instance `π ∈ S_m`,
`(m / 2) * log (m / 2) ≤ T.depth * log 2`. -/
theorem exchange_binary_query_omega_n_log_n {m : ℕ} (hm : 2 ≤ m)
    {α : Type} [DecidableEq α]
    (T : BinTree m α) (decode : α → Equiv.Perm (Fin m))
    (hvalid : ∀ π : Equiv.Perm (Fin m), ∀ j : Fin m,
      (π j).val ≤ (decode (T.eval (askPrices π)) j).val) :
    ((m / 2 : ℕ) : ℝ) * Real.log ((m / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ) * Real.log 2 := by
  have hpow : (m / 2) ^ (m / 2) ≤ 2 ^ T.depth :=
    (half_pow_half_le_factorial m).trans (exchange_binary_query_ge_factorial T decode hvalid)
  have hpos_lhs : (0 : ℝ) < (((m / 2) ^ (m / 2) : ℕ) : ℝ) := by
    have : 1 ≤ m / 2 := by omega
    have : 0 < (m / 2) ^ (m / 2) := pow_pos (by omega) _
    exact_mod_cast this
  have hle_real : (((m / 2) ^ (m / 2) : ℕ) : ℝ) ≤ ((2 ^ T.depth : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log hpos_lhs hle_real
  push_cast at hlog
  rwa [Real.log_pow, Real.log_pow] at hlog

#print axioms unique_max_matching
#print axioms exchange_binary_query_ge_factorial
#print axioms half_pow_half_le_factorial
#print axioms exchange_binary_query_omega_n_log_n

end GargSarswatExchange
