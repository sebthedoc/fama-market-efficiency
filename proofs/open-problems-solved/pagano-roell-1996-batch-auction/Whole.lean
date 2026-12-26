import Mathlib

/-!
# The batch auction conjecture of Pagano and Röell (1996) is false

Marco Pagano and Ailsa Röell, "Transparency and Liquidity: A Comparison of Auction and Dealer
Markets with Informed Trading", The Journal of Finance 51(2), 1996, p. 586:
"We conjecture that the batch auction cannot provide lower expected transaction costs to uninformed
traders at all trade sizes, but have been able to show this only for some special cases. It remains
an open question whether it is always true under the general distributional assumptions used in
Theorem 1."

Theorem 1 (p. 585): one insider who knows the value `v`, `m` uninformed traders with independent
orders from one law `F`, `F` and the law of `v` symmetric, the insider's order symmetric and weakly
increasing in `v`. Here the laws have finite support and the insider's order is a function of `v`;
both are inside Theorem 1 (p. 600: "the proof carries over directly to the case in which these
distributions are discrete"), so a counterexample here is a counterexample there.
-/

namespace PaganoRoell

open Finset

/-- A finite market. `s : S` is the insider's information, `t : N` an uninformed trader's type. -/
structure Market (S N : Type) [Fintype S] [Fintype N] (m : ℕ) where
  p : S → ℚ
  value : S → ℚ
  /-- the insider's order as a function of the value -/
  X : ℚ → ℚ
  f : N → ℚ
  order : N → ℚ
  p_pos : ∀ s, 0 < p s
  p_sum : ∑ s, p s = 1
  f_pos : ∀ t, 0 < f t
  f_sum : ∑ t, f t = 1
  value_inj : Function.Injective value
  order_inj : Function.Injective order
  /-- the law of the value is symmetric about zero (the normalisation on p. 599) -/
  value_symm : ∀ s, ∃ s', value s' = -value s ∧ p s' = p s
  /-- the law `F` of the uninformed orders is symmetric about zero -/
  order_symm : ∀ t, ∃ t', order t' = -order t ∧ f t' = f t
  X_odd : ∀ v, X (-v) = -X v
  X_mono : Monotone X

variable {S N : Type} [Fintype S] [Fintype N] {m : ℕ}

/-- `E[g | info = b]` on a finite probability space with weights `w`. -/
def condExp {Ω β : Type} [Fintype Ω] [DecidableEq β] (w g : Ω → ℚ) (info : Ω → β) (b : β) : ℚ :=
  (∑ ω, if info ω = b then w ω * g ω else 0) / (∑ ω, if info ω = b then w ω else 0)

namespace Market

/-- Probability of the insider's information `ω.1` and the uninformed traders' types `ω.2`. -/
def weight (M : Market S N m) (ω : S × (Fin m → N)) : ℚ := M.p ω.1 * ∏ i, M.f (ω.2 i)

/-- Transparent auction: the market makers see every single order, without names. -/
def allOrders (M : Market S N m) (ω : S × (Fin m → N)) : Multiset ℚ :=
  M.X (M.value ω.1) ::ₘ (univ.val.map fun i => M.order (ω.2 i))

/-- Batch auction: the market makers see only the sum of the orders. -/
def totalOrder (M : Market S N m) (ω : S × (Fin m → N)) : ℚ :=
  M.X (M.value ω.1) + ∑ i, M.order (ω.2 i)

/-- The price: expected value given what the market makers see. -/
def price [DecidableEq N] {β : Type} [DecidableEq β] (M : Market S N m)
    (info : S × (Fin m → N) → β) (ω : S × (Fin m → N)) : ℚ :=
  condExp M.weight (fun ω => M.value ω.1) info (info ω)

/-- Expected transaction cost of uninformed trader `i` who places an order of size `u`. -/
def cost [DecidableEq N] {β : Type} [DecidableEq β] (M : Market S N m)
    (info : S × (Fin m → N) → β) (i : Fin m) (u : ℚ) : ℚ :=
  u * condExp M.weight (M.price info) (fun ω => M.order (ω.2 i)) u

end Market

/-- The conjecture for `m` uninformed traders: the batch auction is never cheaper at every
trade size (every nonzero order that the uninformed traders place). -/
def Conjecture (m : ℕ) : Prop :=
  ∀ (S N : Type) [Fintype S] [Fintype N] [DecidableEq N] (M : Market S N m) (i : Fin m),
    (∃ t, M.order t ≠ 0) →
    ¬ ∀ t, M.order t ≠ 0 → M.cost M.totalOrder i (M.order t) < M.cost M.allOrders i (M.order t)

/-- The insider's order in the example. -/
def exX (v : ℚ) : ℚ :=
  if 1 ≤ v then 2 else if 0 < v then 1 else if v ≤ -1 then -2 else if v < 0 then -1 else 0

/-- Value `0, ±1/20, ±1` with weights `15, 10, 1` over 37; insider's orders `0, ±1, ±2`;
uninformed orders `0, ±1, ±2` with weights `3, 4, 5` over 21. -/
def ex : Market (Fin 5) (Fin 5) 1 where
  p := ![1/37, 10/37, 15/37, 10/37, 1/37]
  value := ![-1, -1/20, 0, 1/20, 1]
  X := exX
  f := ![5/21, 4/21, 3/21, 4/21, 5/21]
  order := ![-2, -1, 0, 1, 2]
  p_pos := by decide +kernel
  p_sum := by decide +kernel
  f_pos := by decide +kernel
  f_sum := by decide +kernel
  value_inj := by unfold Function.Injective; decide +kernel
  order_inj := by unfold Function.Injective; decide +kernel
  value_symm := by decide +kernel
  order_symm := by decide +kernel
  X_odd := by intro v; unfold exX; split_ifs <;> first | (exfalso; linarith) | norm_num
  X_mono := by intro a b h; unfold exX; split_ifs <;> first | (exfalso; linarith) | norm_num

theorem ex_costs :
    ex.cost ex.totalOrder 0 1 = 10651/471528 ∧ ex.cost ex.allOrders 0 1 = 91/3996 ∧
    ex.cost ex.totalOrder 0 2 = 2 * (38839/471528) ∧ ex.cost ex.allOrders 0 2 = 2 * (2147/25974) := by
  decide +kernel

theorem ex_cheaper : ∀ t, ex.order t ≠ 0 →
    ex.cost ex.totalOrder 0 (ex.order t) < ex.cost ex.allOrders 0 (ex.order t) := by
  decide +kernel

/-- The conjecture of Pagano and Röell (1996, p. 586) is false. -/
theorem conjecture_false : ¬ Conjecture 1 := fun h =>
  h (Fin 5) (Fin 5) ex 0 ⟨0, by decide +kernel⟩ ex_cheaper

/-- Two uninformed traders. Value `0, ±55/61, ±1`; insider's orders `0, ±1, ±2` with
probabilities `±1 : 1/100`, `±2 : 1/300`; uninformed orders `±1 : 1/150`, `±2 : 1/1200`. -/
def ex2 : Market (Fin 5) (Fin 5) 2 where
  p := ![1/300, 1/100, 292/300, 1/100, 1/300]
  value := ![-1, -55/61, 0, 55/61, 1]
  X := exX
  f := ![1/1200, 1/150, 1182/1200, 1/150, 1/1200]
  order := ![-2, -1, 0, 1, 2]
  p_pos := by decide +kernel
  p_sum := by decide +kernel
  f_pos := by decide +kernel
  f_sum := by decide +kernel
  value_inj := by unfold Function.Injective; decide +kernel
  order_inj := by unfold Function.Injective; decide +kernel
  value_symm := by decide +kernel
  order_symm := by decide +kernel
  X_odd := ex.X_odd
  X_mono := ex.X_mono

theorem ex2_cheaper : ∀ t, ex2.order t ≠ 0 →
    ex2.cost ex2.totalOrder 0 (ex2.order t) < ex2.cost ex2.allOrders 0 (ex2.order t) := by
  decide +kernel

/-- The conjecture is false for two uninformed traders as well. -/
theorem conjecture_false_two : ¬ Conjecture 2 := fun h =>
  h (Fin 5) (Fin 5) ex2 0 ⟨0, by decide +kernel⟩ ex2_cheaper

theorem whole : ¬ Conjecture 1 ∧ ¬ Conjecture 2 := ⟨conjecture_false, conjecture_false_two⟩

end PaganoRoell

#print axioms PaganoRoell.whole
