import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Full Solution to Ferreira & Parkes (STOC 2023) Two-User-Transaction Open Question

Resolving the open question in:
Matheus V. X. Ferreira and David C. Parkes,
*"Credible Decentralized Exchange Design via Verifiable Sequencing Rules"*,
`arXiv:2209.15569v2 [cs.GT]` (STOC 2023), Section 1.1, p. 6, footnote 5.

## Plain-language statement
Consider a constant-product AMM with initial reserves `X₀ = (14, 14)` (invariant `k = 196`)
and the 7-order block `B` consisting of:
- 3 identical buy orders `Buy(3)` (encoded as `true`),
- 4 identical sell orders `Sell(2)` (encoded as `false`).

Every valid execution ordering `T` of `B` executes all 7 orders sequentially with strictly
positive reserves throughout (`x₁ ≥ 5` at every step). For **every** deterministic sequencing rule `S`
(one that does not see who owns what) returning any permutation `T` of `B`, there exists
a miner-ownership assignment `M` (choosing 2 of the 3 `Buy(3)` orders and 3 of the 4 `Sell(2)`
orders as the miner's, leaving **exactly 2 user transactions**: 1 `Buy(3)` and 1 `Sell(2)`)
such that:
1. `minerDelta1 T M = 0` (the miner pays nothing net in token 1),
2. `minerDelta2 196 14 T M ≥ 217 / 1020 > 0` (strictly positive risk-free profit in token 2).

No `sorry`, no `native_decide`, no new axioms: every one of the 35 permutations is checked
by exact rational arithmetic in the Lean kernel.
-/

namespace FerreiraParkesTwoTxFull

/-- Next token-1 reserve after executing `true = Buy(3)` or `false = Sell(2)`. -/
def nextRes (x : ℚ) (b : Bool) : ℚ := if b then x - 3 else x + 2

/-- Token-1 gain to the trader of order `b`. -/
def orderD1 (b : Bool) : ℚ := if b then 3 else -2

/-- Token-2 gain to the trader of order `b` at token-1 reserve `x` with invariant `k`. -/
def orderD2 (k x : ℚ) (b : Bool) : ℚ :=
  if b then -(k / (x - 3) - k / x) else k / x - k / (x + 2)

/-- Total token-1 gain of the miner under ordering `T` and ownership mask `M`. -/
def minerDelta1 : List Bool → List Bool → ℚ
  | [], _ => 0
  | _, [] => 0
  | b :: bs, m :: ms => (if m then orderD1 b else 0) + minerDelta1 bs ms

/-- Total token-2 gain of the miner under ordering `T` and ownership mask `M`. -/
def minerDelta2 (k : ℚ) : ℚ → List Bool → List Bool → ℚ
  | _, [], _ => 0
  | _, _, [] => 0
  | x, b :: bs, m :: ms =>
      (if m then orderD2 k x b else 0) + minerDelta2 k (nextRes x b) bs ms

/-- Every order executes with strictly positive token-1 reserves throughout. -/
def allResPos : ℚ → List Bool → Prop
  | x, [] => 0 < x
  | x, b :: bs => 0 < x ∧ 0 < nextRes x b ∧ allResPos (nextRes x b) bs

/-- Number of miner-owned `Buy(3)` and `Sell(2)` orders in `(T, M)`. -/
def userCount : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | _ :: bs, m :: ms => (if m then 0 else 1) + userCount bs ms

/-- Count of user buys (`b = true, m = false`). -/
def userBuyCount : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, m :: ms => (if b && !m then 1 else 0) + userBuyCount bs ms

/-- Count of user sells (`b = false, m = false`). -/
def userSellCount : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, m :: ms => (if !b && !m then 1 else 0) + userSellCount bs ms

/-- All 35 distinct permutations of `[Buy, Buy, Buy, Sell, Sell, Sell, Sell]`,
encoded as `List Bool` (`true = Buy(3)`, `false = Sell(2)`). -/
def allPerms : List (List Bool) := [
  [false, false, false, false, true, true, true],
  [false, false, false, true, false, true, true],
  [false, false, false, true, true, false, true],
  [false, false, false, true, true, true, false],
  [false, false, true, false, false, true, true],
  [false, false, true, false, true, false, true],
  [false, false, true, false, true, true, false],
  [false, false, true, true, false, false, true],
  [false, false, true, true, false, true, false],
  [false, false, true, true, true, false, false],
  [false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true],
  [false, true, false, false, true, true, false],
  [false, true, false, true, false, false, true],
  [false, true, false, true, false, true, false],
  [false, true, false, true, true, false, false],
  [false, true, true, false, false, false, true],
  [false, true, true, false, false, true, false],
  [false, true, true, false, true, false, false],
  [false, true, true, true, false, false, false],
  [true, false, false, false, false, true, true],
  [true, false, false, false, true, false, true],
  [true, false, false, false, true, true, false],
  [true, false, false, true, false, false, true],
  [true, false, false, true, false, true, false],
  [true, false, false, true, true, false, false],
  [true, false, true, false, false, false, true],
  [true, false, true, false, false, true, false],
  [true, false, true, false, true, false, false],
  [true, false, true, true, false, false, false],
  [true, true, false, false, false, false, true],
  [true, true, false, false, false, true, false],
  [true, true, false, false, true, false, false],
  [true, true, false, true, false, false, false],
  [true, true, true, false, false, false, false],
]

/-- For each of the 35 permutations, the explicit miner-ownership mask choosing
2 of the 3 `Buy(3)` orders and 3 of the 4 `Sell(2)` orders. -/
def witnessMask : List Bool → List Bool
  | [false, false, false, false, true, true, true] => [true, true, true, false, true, true, false]
  | [false, false, false, true, false, true, true] => [true, true, false, true, true, true, false]
  | [false, false, false, true, true, false, true] => [true, true, false, true, true, true, false]
  | [false, false, false, true, true, true, false] => [true, true, false, true, true, false, true]
  | [false, false, true, false, false, true, true] => [true, true, true, true, false, true, false]
  | [false, false, true, false, true, false, true] => [true, false, true, true, true, true, false]
  | [false, false, true, false, true, true, false] => [true, false, true, true, true, false, true]
  | [false, false, true, true, false, false, true] => [true, false, true, false, true, true, true]
  | [false, false, true, true, false, true, false] => [true, false, true, true, true, false, true]
  | [false, false, true, true, true, false, false] => [true, false, true, true, false, true, true]
  | [false, true, false, false, false, true, true] => [true, false, true, true, false, true, true]
  | [false, true, false, false, true, false, true] => [true, false, true, false, true, true, true]
  | [false, true, false, false, true, true, false] => [true, true, true, false, true, false, true]
  | [false, true, false, true, false, false, true] => [false, true, true, false, true, true, true]
  | [false, true, false, true, false, true, false] => [false, true, true, true, true, false, true]
  | [false, true, false, true, true, false, false] => [false, true, true, true, false, true, true]
  | [false, true, true, false, false, false, true] => [false, true, false, true, true, true, true]
  | [false, true, true, false, false, true, false] => [false, true, false, true, true, true, true]
  | [false, true, true, false, true, false, false] => [false, true, true, true, false, true, true]
  | [false, true, true, true, false, false, false] => [false, true, true, false, true, true, true]
  | [true, false, false, false, false, true, true] => [false, true, true, true, false, true, true]
  | [true, false, false, false, true, false, true] => [false, true, true, false, true, true, true]
  | [true, false, false, false, true, true, false] => [false, true, true, false, true, true, true]
  | [true, false, false, true, false, false, true] => [false, true, true, true, true, false, true]
  | [true, false, false, true, false, true, false] => [false, true, false, true, true, true, true]
  | [true, false, false, true, true, false, false] => [true, true, false, true, false, true, true]
  | [true, false, true, false, false, false, true] => [true, true, false, true, true, false, true]
  | [true, false, true, false, false, true, false] => [true, true, false, true, false, true, true]
  | [true, false, true, false, true, false, false] => [true, false, true, true, false, true, true]
  | [true, false, true, true, false, false, false] => [true, false, true, false, true, true, true]
  | [true, true, false, false, false, false, true] => [true, false, true, true, true, false, true]
  | [true, true, false, false, false, true, false] => [true, false, true, true, false, true, true]
  | [true, true, false, false, true, false, false] => [true, false, true, true, true, true, false]
  | [true, true, false, true, false, false, false] => [true, true, true, false, true, true, false]
  | [true, true, true, false, false, false, false] => [true, true, false, true, true, true, false]
  | _ => []

/-- Exhaustiveness: every length-7 list with 3 `true` and 4 `false` is in `allPerms`. -/
theorem mem_allPerms_of_counts (T : List Bool)
    (hlen : T.length = 7) (ht : T.count true = 3) (hf : T.count false = 4) :
    T ∈ allPerms := by
  match T with
  | [b0, b1, b2, b3, b4, b5, b6] =>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
        first | exact absurd ht (by decide) | exact absurd hf (by decide) | decide

/-- Check every single one of the 35 permutations by exact rational arithmetic. -/
theorem allPerms_have_profit :
    ∀ T ∈ allPerms,
      allResPos 14 T ∧
      userCount T (witnessMask T) = 2 ∧
      userBuyCount T (witnessMask T) = 1 ∧
      userSellCount T (witnessMask T) = 1 ∧
      minerDelta1 T (witnessMask T) = 0 ∧
      (217 : ℚ) / 1020 ≤ minerDelta2 196 14 T (witnessMask T) := by
  intro T hT
  simp only [allPerms, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩
  · refine ⟨by simp [allResPos, nextRes]; norm_num, by decide, by decide, by decide,
      by simp [minerDelta1, orderD1, witnessMask]; norm_num,
      by simp [minerDelta2, orderD2, nextRes, witnessMask]; norm_num⟩

/-- **Main Impossibility Theorem (Ferreira & Parkes 2023, Footnote 5):**
For the initial constant-product AMM state `X₀ = (14, 14)` and the 7-order block
`B = {3 · Buy(3), 4 · Sell(2)}`, **every** execution ordering `T` of `B` executes
with strictly positive reserves and admits a miner-ownership mask `M` leaving
**exactly 2 user transactions** (1 `Buy(3)` and 1 `Sell(2)`) such that the miner
nets `0` of token 1 and at least `217 / 1020 > 0` of token 2. -/
theorem impossibility_two_user_tx (T : List Bool)
    (hlen : T.length = 7) (ht : T.count true = 3) (hf : T.count false = 4) :
    ∃ M : List Bool,
      M.length = 7 ∧
      allResPos 14 T ∧
      userCount T M = 2 ∧
      userBuyCount T M = 1 ∧
      userSellCount T M = 1 ∧
      minerDelta1 T M = 0 ∧
      0 < minerDelta2 196 14 T M := by
  have hmem := mem_allPerms_of_counts T hlen ht hf
  obtain ⟨hpos, huc, hub, hus, hd1, hd2⟩ := allPerms_have_profit T hmem
  have hmlen : (witnessMask T).length = 7 := by
    simp only [allPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨witnessMask T, hmlen, hpos, huc, hub, hus, hd1, lt_of_lt_of_le (by norm_num) hd2⟩

#print axioms mem_allPerms_of_counts
#print axioms allPerms_have_profit
#print axioms impossibility_two_user_tx

end FerreiraParkesTwoTxFull
