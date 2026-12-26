import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geanakoplos (2010): S - 1 endogenously traded collateral rates on an open set

Formalizes a counterexample family to Geanakoplos's conjecture in *The Leverage Cycle*
(Cowles Foundation DP 1715, July 2009, p. 22):

> "More generally I conjecture that the number of collateral rates traded endogenously
> will not be unique, but it will robustly be much less than the dimension of the state
> space, or the dimension of agent types."

For every integer `S ≥ 2`, we construct an explicit economy with `S` states and `S` types
(0-indexed `0, ..., S - 1`) and prove that:
1. It has a collateral equilibrium in which `S - 1` distinct collateral rates `p / q(j)`
   are actively traded between distinct types with a strictly positive margin
   (`0 < j < d_{S-1}` and `0 < q(j) < p`).
2. There exists `δ > 0` such that every valid economy whose payoffs, beliefs, and
   endowments are within `δ` of the example (including economies where beliefs assign
   strictly positive probability to every state) also has a collateral equilibrium with
   `S - 1` distinct traded collateral rates.

In addition, `example_lender_unique_loan` shows that in the example economy every optimal
portfolio of lender types `1, ..., S - 2` puts zero lending on every positive promise
`j > 0` other than its own loan `d_l`.
-/

namespace GeanakoplosCollateralRates

/-- Nonnegative real numbers, used to index loan promises `j ≥ 0`. -/
abbrev Promise := {j : ℝ // 0 ≤ j}

/-- A two-date Geanakoplos economy with `S` states and `H` agent types. -/
structure Econ (S H : ℕ) where
  /-- Asset payoff in each state `s`. -/
  d : Fin S → ℝ
  /-- Payoffs are strictly positive. -/
  d_pos : ∀ s, 0 < d s
  /-- Payoffs are strictly increasing in the state index. -/
  d_strictMono : StrictMono d
  /-- Beliefs of each type `h` over states `s`. -/
  b : Fin H → Fin S → ℝ
  /-- Beliefs are nonnegative. -/
  b_nonneg : ∀ h s, 0 ≤ b h s
  /-- Beliefs sum to 1 for each type. -/
  b_sum_one : ∀ h, ∑ s, b h s = 1
  /-- Date-0 endowment of the consumption good. -/
  w0 : Fin H → ℝ
  /-- Good endowments are nonnegative. -/
  w0_nonneg : ∀ h, 0 ≤ w0 h
  /-- Date-0 endowment of the asset `Y`. -/
  eY : Fin H → ℝ
  /-- Asset endowments are nonnegative. -/
  eY_nonneg : ∀ h, 0 ≤ eY h
  /-- Total asset supply is 1. -/
  eY_sum_one : ∑ h, eY h = 1

/-- Expected payoff of the asset under type `h`'s beliefs. -/
def expD {S H : ℕ} (E : Econ S H) (h : Fin H) : ℝ :=
  ∑ s, E.b h s * E.d s

/-- Expected delivery `m_h(j) = E_h[min(j, d)]` of loan promise `j`. -/
def loanDeliv {S H : ℕ} (E : Econ S H) (h : Fin H) (j : ℝ) : ℝ :=
  ∑ s, E.b h s * min j (E.d s)

/-- Expected equity payoff `v_h(j) = E_h[max(d - j, 0)]` behind loan promise `j`. -/
def leverPayoff {S H : ℕ} (E : Econ S H) (h : Fin H) (j : ℝ) : ℝ :=
  ∑ s, E.b h s * max (E.d s - j) 0

lemma min_add_max_sub (d j : ℝ) : min j d + max (d - j) 0 = d := by
  by_cases h : j ≤ d
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · push Not at h
    rw [min_eq_right h.le, max_eq_right (sub_nonpos.mpr h.le)]; ring

lemma loanDeliv_add_leverPayoff {S H : ℕ} (E : Econ S H) (h : Fin H) (j : ℝ) :
    loanDeliv E h j + leverPayoff E h j = expD E h := by
  unfold loanDeliv leverPayoff expD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_add, min_add_max_sub]

/-- A portfolio of an agent type at date 0. -/
structure Portfolio where
  /-- Date-0 consumption. -/
  c0 : ℝ
  c0_nonneg : 0 ≤ c0
  /-- Date-0 storage of the consumption good. -/
  store : ℝ
  store_nonneg : 0 ≤ store
  /-- Units of the asset bought without a loan. -/
  yUnlev : ℝ
  yUnlev_nonneg : 0 ≤ yUnlev
  /-- Nonnegative amounts lent on each loan promise `j ≥ 0`. -/
  lend : Promise →₀ ℝ
  lend_nonneg : ∀ j, 0 ≤ lend j
  /-- Nonnegative amounts of the asset bought with loan promise `j ≥ 0` behind it. -/
  borrow : Promise →₀ ℝ
  borrow_nonneg : ∀ j, 0 ≤ borrow j

/-- Date-0 expenditure of a portfolio at asset price `p` and loan prices `q`. -/
def Portfolio.cost (p : ℝ) (q : Promise → ℝ) (x : Portfolio) : ℝ :=
  x.c0 + x.store + p * x.yUnlev +
    x.lend.sum (fun j a => q j * a) +
    x.borrow.sum (fun j a => (p - q j) * a)

/-- Total date-0 wealth of type `h`. -/
def wealth {S H : ℕ} (E : Econ S H) (p : ℝ) (h : Fin H) : ℝ :=
  E.w0 h + p * E.eY h

/-- Budget feasibility for type `h`. -/
def Portfolio.feasible {S H : ℕ} (E : Econ S H) (p : ℝ) (q : Promise → ℝ)
    (h : Fin H) (x : Portfolio) : Prop :=
  x.cost p q ≤ wealth E p h

/-- Expected utility `c0 + E_h[c_s]` of a portfolio under type `h`'s beliefs. -/
def Portfolio.utility {S H : ℕ} (E : Econ S H) (h : Fin H) (x : Portfolio) : ℝ :=
  x.c0 + x.store + expD E h * x.yUnlev +
    x.lend.sum (fun j a => loanDeliv E h j.val * a) +
    x.borrow.sum (fun j a => leverPayoff E h j.val * a)

/-- Optimality of a portfolio among all budget-feasible portfolios. -/
def Portfolio.optimal {S H : ℕ} (E : Econ S H) (p : ℝ) (q : Promise → ℝ)
    (h : Fin H) (x : Portfolio) : Prop :=
  x.feasible E p q h ∧ ∀ y : Portfolio, y.feasible E p q h → y.utility E h ≤ x.utility E h

/-- A Geanakoplos collateral equilibrium. -/
structure Equilibrium {S H : ℕ} (E : Econ S H) where
  p : ℝ
  p_pos : 0 < p
  q : Promise → ℝ
  port : Fin H → Portfolio
  opt : ∀ h, (port h).optimal E p q h
  /-- Asset market clears: total asset held (unlevered + collateralized) equals 1. -/
  asset_clear : ∑ h, ((port h).yUnlev + (port h).borrow.sum (fun _ a => a)) = 1
  /-- Every loan promise market clears: total lent equals total borrowed. -/
  loan_clear : ∀ j : Promise, ∑ h, (port h).lend j = ∑ h, (port h).borrow j
  /-- Date-0 consumption good market clears. -/
  good_clear : ∑ h, ((port h).c0 + (port h).store) = ∑ h, E.w0 h

/-- The collateral rate `p / q(j)` of loan promise `j`. -/
noncomputable def collateralRate {S H : ℕ} {E : Econ S H} (eq : Equilibrium E) (j : Promise) : ℝ :=
  eq.p / eq.q j

/-- Promises actively traded between distinct types with a strictly positive margin.
We exclude:
- `j = 0`, where `q(0) = 0` (so `p / q(0)` would be Lean's junk value `0`);
- no-margin loans `j ≥ d_{S-1}` (we require `∃ s, j < d_s` and `0 < q(j) < p`, so the
  collateral rate `p / q(j)` is well-defined and strictly greater than `1`);
- self-lending by a single type: we require one type `h₁` that lends `j` in a strictly
  positive amount while borrowing nothing on `j`, and a distinct type `h₂ ≠ h₁` that
  borrows on `j` in a strictly positive amount. -/
def activePromises {S H : ℕ} {E : Econ S H} (eq : Equilibrium E) : Set Promise :=
  {j | 0 < j.val ∧
       (∃ s : Fin S, j.val < E.d s) ∧
       0 < eq.q j ∧
       eq.q j < eq.p ∧
       ∃ h₁ h₂ : Fin H, h₁ ≠ h₂ ∧
         0 < (eq.port h₁).lend j ∧
         (eq.port h₁).borrow j = 0 ∧
         0 < (eq.port h₂).borrow j}

/-- The set of distinct collateral rates `p / q(j)` actively traded between distinct types
with a strictly positive margin (`0 < j < d_{S-1}` and `0 < q(j) < p`). -/
noncomputable def tradedRates {S H : ℕ} {E : Econ S H} (eq : Equilibrium E) : Set ℝ :=
  collateralRate eq '' activePromises eq

/-! ### Linearity optimality lemma -/

/-- If `R ≥ 1` upper-bounds the return of every activity of type `h` (written without division
to handle `q(0) = 0` and `p - q(j) = 0`), then any portfolio attaining return `R` on its entire
wealth is optimal among all budget-feasible portfolios. -/
lemma optimal_of_max_return {S H : ℕ} (E : Econ S H) (p : ℝ) (q : Promise → ℝ)
    (h : Fin H) (R : ℝ) (x : Portfolio)
    (hR_ge_one : 1 ≤ R)
    (hR_d : expD E h ≤ R * p)
    (hR_lend : ∀ j : Promise, loanDeliv E h j.val ≤ R * q j)
    (hR_bor : ∀ j : Promise, leverPayoff E h j.val ≤ R * (p - q j))
    (hcost : x.cost p q = wealth E p h)
    (hutil : x.utility E h = R * wealth E p h) :
    x.optimal E p q h := by
  have hR_nonneg : 0 ≤ R := by linarith
  refine ⟨hcost.le, fun y hy => ?_⟩
  rw [hutil]
  have h_le_cost : y.utility E h ≤ R * y.cost p q := by
    unfold Portfolio.utility Portfolio.cost
    have h1 : y.c0 ≤ R * y.c0 := by nlinarith [y.c0_nonneg]
    have h2 : y.store ≤ R * y.store := by nlinarith [y.store_nonneg]
    have h3 : expD E h * y.yUnlev ≤ R * (p * y.yUnlev) := by
      have := mul_le_mul_of_nonneg_right hR_d y.yUnlev_nonneg
      linarith
    have h4 : y.lend.sum (fun j a => loanDeliv E h j.val * a) ≤
        R * y.lend.sum (fun j a => q j * a) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (hR_lend j) (y.lend_nonneg j)
      linarith
    have h5 : y.borrow.sum (fun j a => leverPayoff E h j.val * a) ≤
        R * y.borrow.sum (fun j a => (p - q j) * a) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (hR_bor j) (y.borrow_nonneg j)
      linarith
    linarith
  exact h_le_cost.trans (mul_le_mul_of_nonneg_left hy hR_nonneg)

/-! ### Piecewise-affine helper lemmas -/

/-- An affine function bounded above by 0 at both endpoints of `[a, b]` is `≤ 0` on `[a, b]`. -/
lemma le_zero_of_affine_endpoints {f : ℝ → ℝ} {a b j : ℝ}
    (haff : ∀ t : ℝ, f (a + t * (b - a)) = (1 - t) * f a + t * f b)
    (ha : f a ≤ 0) (hb : f b ≤ 0) (hj_lo : a ≤ j) (hj_hi : j ≤ b) : f j ≤ 0 := by
  by_cases hab : a = b
  · have : j = a := le_antisymm (hab ▸ hj_hi) hj_lo
    rwa [this]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hj_lo.trans hj_hi) hab)
    let t := (j - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_lo) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hj_hi a)
    have hj_eq : a + t * (b - a) = j := by
      dsimp [t]; field_simp [hpos.ne']; ring
    rw [← hj_eq, haff t]
    nlinarith

/-- On `[a, b]`, `min j d` is affine when `b ≤ d` or `d ≤ a`. -/
lemma min_affine_of_le {d a b t : ℝ} (h : b ≤ d) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hab : a ≤ b) :
    min (a + t * (b - a)) d = (1 - t) * min a d + t * min b d := by
  have hj_le : a + t * (b - a) ≤ b := by nlinarith
  rw [min_eq_left (hj_le.trans h), min_eq_left (hab.trans h), min_eq_left h]; ring

lemma min_affine_of_ge {d a b t : ℝ} (h : d ≤ a) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (hab : a ≤ b) :
    min (a + t * (b - a)) d = (1 - t) * min a d + t * min b d := by
  have ha_le : a ≤ a + t * (b - a) := by nlinarith
  rw [min_eq_right (h.trans ha_le), min_eq_right h, min_eq_right (h.trans hab)]; ring

/-- On `[a, b]`, `max (d - j) 0` is affine when `b ≤ d` or `d ≤ a`. -/
lemma max_sub_affine_of_le {d a b t : ℝ} (h : b ≤ d) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hab : a ≤ b) :
    max (d - (a + t * (b - a))) 0 = (1 - t) * max (d - a) 0 + t * max (d - b) 0 := by
  have hj_le : a + t * (b - a) ≤ b := by nlinarith
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma max_sub_affine_of_ge {d a b t : ℝ} (h : d ≤ a) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (hab : a ≤ b) :
    max (d - (a + t * (b - a))) 0 = (1 - t) * max (d - a) 0 + t * max (d - b) 0 := by
  have ha_le : a ≤ a + t * (b - a) := by nlinarith
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- If no payoff `E.d s` lies strictly inside `(a, b)`, then `loanDeliv E h` is affine on `[a, b]`. -/
lemma loanDeliv_affine_on {S H : ℕ} (E : Econ S H) (h : Fin H) {a b j : ℝ}
    (hno : ∀ s, E.d s ≤ a ∨ b ≤ E.d s) (hj_lo : a ≤ j) (hj_hi : j ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      j = a + t * (b - a) ∧ loanDeliv E h j = (1 - t) * loanDeliv E h a + t * loanDeliv E h b := by
  by_cases hab : a = b
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · linarith
    · have : j = a := le_antisymm (hab ▸ hj_hi) hj_lo
      simp [this]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hj_lo.trans hj_hi) hab)
    let t := (j - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_lo) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hj_hi a)
    have hj_eq : j = a + t * (b - a) := by dsimp [t]; field_simp [hpos.ne']; ring
    refine ⟨t, ⟨ht0, ht1⟩, hj_eq, ?_⟩
    unfold loanDeliv
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hj_eq]
    rcases hno s with hs | hs
    · rw [min_affine_of_ge hs ht0 ht1 (hj_lo.trans hj_hi)]; ring
    · rw [min_affine_of_le hs ht0 ht1 (hj_lo.trans hj_hi)]; ring

/-- If no payoff `E.d s` lies strictly inside `(a, b)`, then `leverPayoff E h` is affine on `[a, b]`. -/
lemma leverPayoff_affine_on {S H : ℕ} (E : Econ S H) (h : Fin H) {a b j : ℝ}
    (hno : ∀ s, E.d s ≤ a ∨ b ≤ E.d s) (hj_lo : a ≤ j) (hj_hi : j ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      j = a + t * (b - a) ∧
        leverPayoff E h j = (1 - t) * leverPayoff E h a + t * leverPayoff E h b := by
  by_cases hab : a = b
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · linarith
    · have : j = a := le_antisymm (hab ▸ hj_hi) hj_lo
      simp [this]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hj_lo.trans hj_hi) hab)
    let t := (j - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_lo) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hj_hi a)
    have hj_eq : j = a + t * (b - a) := by dsimp [t]; field_simp [hpos.ne']; ring
    refine ⟨t, ⟨ht0, ht1⟩, hj_eq, ?_⟩
    unfold leverPayoff
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hj_eq]
    rcases hno s with hs | hs
    · rw [max_sub_affine_of_ge hs ht0 ht1 (hj_lo.trans hj_hi)]; ring
    · rw [max_sub_affine_of_le hs ht0 ht1 (hj_lo.trans hj_hi)]; ring

/-- General piecewise-linear comparison on `[0, d_{S-1}]` and `[d_{S-1}, ∞)`:
given any `j ≥ 0`, either `j ∈ [0, d 0]`, or `j ∈ [d k, d (k+1)]` for some `k`, or `d (S-1) ≤ j`. -/
lemma promise_interval_cover {S : ℕ} (hS : 1 ≤ S) {d : Fin S → ℝ}
    (hd_pos : ∀ s, 0 < d s) (hd_mono : StrictMono d) (j : ℝ) (hj : 0 ≤ j) :
    (0 ≤ j ∧ j ≤ d ⟨0, by omega⟩) ∨
    (∃ k : Fin (S - 1), d ⟨k.val, by omega⟩ ≤ j ∧ j ≤ d ⟨k.val + 1, by omega⟩) ∨
    (d ⟨S - 1, by omega⟩ ≤ j) := by
  by_cases h0 : j ≤ d ⟨0, by omega⟩
  · exact Or.inl ⟨hj, h0⟩
  · by_cases htop : d ⟨S - 1, by omega⟩ ≤ j
    · exact Or.inr (Or.inr htop)
    · push Not at h0 htop
      right; left
      -- Find largest index with d i ≤ j
      have hex : ∃ n : ℕ, ∃ hn : n < S, j < d ⟨n, hn⟩ := ⟨S - 1, by omega, htop⟩
      let n := Nat.find hex
      have hn : ∃ hn : n < S, j < d ⟨n, hn⟩ := Nat.find_spec hex
      obtain ⟨hn_lt, hn_gt⟩ := hn
      have hn_pos : 0 < n := by
        by_contra hzero
        have hn0 : n = 0 := by omega
        have hlt : j < d ⟨0, by omega⟩ := by
          have : (⟨n, hn_lt⟩ : Fin S) = ⟨0, by omega⟩ := Fin.ext hn0
          exact this ▸ hn_gt
        linarith
      have hprev : d ⟨n - 1, by omega⟩ ≤ j := by
        by_contra hlt
        push Not at hlt
        have := Nat.find_min hex (show n - 1 < n by omega)
        exact this ⟨by omega, hlt⟩
      refine ⟨⟨n - 1, by omega⟩, hprev, ?_⟩
      have heq : (⟨n - 1 + 1, by omega⟩ : Fin S) = ⟨n, hn_lt⟩ := Fin.ext (show n - 1 + 1 = n by omega)
      rw [heq]
      exact hn_gt.le

/-! ### The perturbed pricing scheme (used for both the example and the open set) -/

/-- Asset price `p = d_0 + x * v_{S-1}(d_0)`. -/
def priceP {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) : ℝ :=
  E.d ⟨0, by omega⟩ + x * leverPayoff E ⟨S - 1, by omega⟩ (E.d ⟨0, by omega⟩)

/-- Loan price `q(j) = j` for `j ≤ d_0`, and `q(j) = p - x * v_{S-1}(j)` for `j ≥ d_0`. -/
noncomputable def priceQ {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (j : ℝ) : ℝ :=
  if j ≤ E.d ⟨0, by omega⟩ then j
  else priceP E hS x - x * leverPayoff E ⟨S - 1, by omega⟩ j

lemma priceQ_eq_of_le {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x j : ℝ)
    (hj : j ≤ E.d ⟨0, by omega⟩) : priceQ E hS x j = j := by
  simp [priceQ, hj]

lemma priceQ_eq_of_ge {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x j : ℝ)
    (hj : E.d ⟨0, by omega⟩ ≤ j) :
    priceQ E hS x j = priceP E hS x - x * leverPayoff E ⟨S - 1, by omega⟩ j := by
  unfold priceQ
  split_ifs with h
  · have : j = E.d ⟨0, by omega⟩ := le_antisymm h hj
    rw [this]; unfold priceP; ring
  · rfl

lemma priceQ_d0 {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) :
    priceQ E hS x (E.d ⟨0, by omega⟩) = E.d ⟨0, by omega⟩ := by
  exact priceQ_eq_of_le E hS x _ le_rfl

lemma priceQ_ge_dtop {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x j : ℝ)
    (hj : E.d ⟨S - 1, by omega⟩ ≤ j) :
    priceQ E hS x j = priceP E hS x := by
  have hd0_le : E.d ⟨0, by omega⟩ ≤ E.d ⟨S - 1, by omega⟩ :=
    E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
  rw [priceQ_eq_of_ge E hS x j (hd0_le.trans hj)]
  have hv : leverPayoff E ⟨S - 1, by omega⟩ j = 0 := by
    unfold leverPayoff
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs : E.d s ≤ E.d ⟨S - 1, by omega⟩ :=
      E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [max_eq_right (by linarith), mul_zero]
  rw [hv, mul_zero, sub_zero]

lemma priceP_sub_priceQ_of_ge {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x j : ℝ)
    (hj : E.d ⟨0, by omega⟩ ≤ j) :
    priceP E hS x - priceQ E hS x j = x * leverPayoff E ⟨S - 1, by omega⟩ j := by
  rw [priceQ_eq_of_ge E hS x j hj]; ring

lemma priceQ_affine_on {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) {a b j : ℝ}
    (hno : ∀ s, E.d s ≤ a ∨ b ≤ E.d s) (hj_lo : a ≤ j) (hj_hi : j ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      j = a + t * (b - a) ∧
        priceQ E hS x j = (1 - t) * priceQ E hS x a + t * priceQ E hS x b := by
  by_cases h_le : b ≤ E.d ⟨0, by omega⟩
  · by_cases hab : a = b
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith, by simp [show j = a by linarith]⟩
    · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hj_lo.trans hj_hi) hab)
      let t := (j - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_lo) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hj_hi a)
      have hj_eq : j = a + t * (b - a) := by dsimp [t]; field_simp [hpos.ne']; ring
      refine ⟨t, ⟨ht0, ht1⟩, hj_eq, ?_⟩
      rw [priceQ_eq_of_le E hS x j (hj_hi.trans h_le),
          priceQ_eq_of_le E hS x a ((hj_lo.trans hj_hi).trans h_le),
          priceQ_eq_of_le E hS x b h_le, hj_eq]
      ring
  · have h_ge : E.d ⟨0, by omega⟩ ≤ a := by
      rcases hno ⟨0, by omega⟩ with h1 | h1
      · exact h1
      · exact absurd h1 h_le
    obtain ⟨t, ht, hj_eq, hv⟩ :=
      leverPayoff_affine_on E ⟨S - 1, by omega⟩ hno hj_lo hj_hi
    refine ⟨t, ht, hj_eq, ?_⟩
    rw [priceQ_eq_of_ge E hS x j (h_ge.trans hj_lo),
        priceQ_eq_of_ge E hS x a h_ge,
        priceQ_eq_of_ge E hS x b (h_ge.trans (hj_lo.trans hj_hi)), hv]
    ring

/-! ### Constructing the equilibrium portfolio profile for a given `(E, x)` -/

/-- Amount lent by intermediate lender `l ∈ {1, ..., S - 2}` on promise `d_l`. -/
noncomputable def lenderAmt {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (l : Fin S) : ℝ :=
  wealth E (priceP E hS x) l / priceQ E hS x (E.d l)

/-- Amount lent by pessimist type `0` on safe promise `d_0`. -/
noncomputable def n0Amt {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) : ℝ :=
  1 - ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
        lenderAmt E hS x l

/-- Cash stored by type `0`. -/
noncomputable def store0Amt {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) : ℝ :=
  wealth E (priceP E hS x) ⟨0, by omega⟩ - n0Amt E hS x * priceQ E hS x (E.d ⟨0, by omega⟩)

/-- Asset/loan promise bundle bought by buyer type `S - 1` on promise `d_l` (`0 ≤ l ≤ S - 2`). -/
noncomputable def buyerAmt {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (l : Fin S) : ℝ :=
  if l.val = 0 then n0Amt E hS x
  else if l.val ≤ S - 2 then lenderAmt E hS x l
  else 0

lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

lemma finsupp_sum_finset_sum_index {α β γ ι : Type*} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset ι) (f : ι → α →₀ β) (h : α → β → γ)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ i ∈ s, f i).sum h = ∑ i ∈ s, (f i).sum h := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Finsupp.sum_add_index' h0 hadd, ih]

/-- Promise `d_l` as a nonnegative real. -/
def promiseOf {S H : ℕ} (E : Econ S H) (l : Fin S) : Promise :=
  ⟨E.d l, (E.d_pos l).le⟩

/-- Portfolio profile for a given economy `E` and slope parameter `x`. -/
noncomputable def mkPort {S : ℕ} (E : Econ S S) (hS : 2 ≤ S) (x : ℝ)
    (hn0 : 0 ≤ n0Amt E (by omega) x)
    (hstore0 : 0 ≤ store0Amt E (by omega) x)
    (hlender : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 → 0 ≤ lenderAmt E (by omega) x l)
    (h : Fin S) : Portfolio :=
  if h0 : h.val = 0 then
    { c0 := 0, c0_nonneg := le_rfl
      store := store0Amt E (by omega) x, store_nonneg := hstore0
      yUnlev := 0, yUnlev_nonneg := le_rfl
      lend := Finsupp.single (promiseOf E ⟨0, by omega⟩) (n0Amt E (by omega) x)
      lend_nonneg := fun j => by
        by_cases hj : promiseOf E ⟨0, by omega⟩ = j
        · rw [← hj, Finsupp.single_eq_same]; exact hn0
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
      borrow := 0, borrow_nonneg := fun _ => le_rfl }
  else if htop : h.val = S - 1 then
    { c0 := 0, c0_nonneg := le_rfl
      store := 0, store_nonneg := le_rfl
      yUnlev := 0, yUnlev_nonneg := le_rfl
      lend := 0, lend_nonneg := fun _ => le_rfl
      borrow := ∑ l ∈ Finset.univ.filter (fun l : Fin S => l.val ≤ S - 2),
                  Finsupp.single (promiseOf E l) (buyerAmt E (by omega) x l)
      borrow_nonneg := fun j => by
        rw [finsupp_finset_sum_apply]
        refine Finset.sum_nonneg fun l hl => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        by_cases hj : promiseOf E l = j
        · rw [← hj, Finsupp.single_eq_same]
          unfold buyerAmt
          split_ifs with hz
          · exact hn0
          · exact hlender l (by omega) hl
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj)] }
  else
    { c0 := 0, c0_nonneg := le_rfl
      store := 0, store_nonneg := le_rfl
      yUnlev := 0, yUnlev_nonneg := le_rfl
      lend := Finsupp.single (promiseOf E h) (lenderAmt E (by omega) x h)
      lend_nonneg := fun j => by
        by_cases hj : promiseOf E h = j
        · rw [← hj, Finsupp.single_eq_same]; exact hlender h (by omega) (by omega)
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
      borrow := 0, borrow_nonneg := fun _ => le_rfl }

lemma promiseOf_injective {S H : ℕ} (E : Econ S H) : Function.Injective (promiseOf E) := by
  intro i j hij
  exact E.d_strictMono.injective (congrArg Subtype.val hij)

/-- The budget residual equation for buyer type `S - 1` (equals 0 at equilibrium). -/
noncomputable def budgetRes {S : ℕ} (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) : ℝ :=
  priceP E hS x -
    n0Amt E hS x * priceQ E hS x (E.d ⟨0, by omega⟩) -
    (∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
      lenderAmt E hS x l * priceQ E hS x (E.d l)) -
    wealth E (priceP E hS x) ⟨S - 1, by omega⟩

/-- General equilibrium builder: once the budget residual is 0, positivity holds, and the
finite knot return inequalities hold, `(priceP, priceQ, mkPort)` is an equilibrium with
`S - 1` distinct traded collateral rates. -/
theorem equilibrium_of_conditions {S : ℕ} (E : Econ S S) (hS : 2 ≤ S) (x : ℝ)
    (hx_pos : 0 < x) (hx_lt_one : x < 1)
    (hp_pos : 0 < priceP E (by omega) x)
    (hq_pos : ∀ l : Fin S, 0 < priceQ E (by omega) x (E.d l))
    (hq_mono : ∀ i j : Fin S, i < j → i.val ≤ S - 2 →
      priceQ E (by omega) x (E.d i) < priceQ E (by omega) x (E.d j))
    (hn0_pos : 0 < n0Amt E (by omega) x)
    (hstore0_nonneg : 0 ≤ store0Amt E (by omega) x)
    (hlender_pos : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      0 < lenderAmt E (by omega) x l)
    (hres : budgetRes E (by omega) x = 0)
    -- Return inequalities at all knots for every type:
    (h0_d : expD E ⟨0, by omega⟩ ≤ priceP E (by omega) x)
    (h0_lend_knot : ∀ k : Fin S,
      loanDeliv E ⟨0, by omega⟩ (E.d k) ≤ priceQ E (by omega) x (E.d k))
    (h0_bor_0 : leverPayoff E ⟨0, by omega⟩ 0 ≤ priceP E (by omega) x)
    (h0_bor_knot : ∀ k : Fin S,
      leverPayoff E ⟨0, by omega⟩ (E.d k) ≤ priceP E (by omega) x - priceQ E (by omega) x (E.d k))
    (hl_d : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      expD E l ≤ (loanDeliv E l (E.d l) / priceQ E (by omega) x (E.d l)) * priceP E (by omega) x)
    (hl_R_ge_one : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      1 ≤ loanDeliv E l (E.d l) / priceQ E (by omega) x (E.d l))
    (hl_lend_knot : ∀ l k : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      loanDeliv E l (E.d k) ≤
        (loanDeliv E l (E.d l) / priceQ E (by omega) x (E.d l)) * priceQ E (by omega) x (E.d k))
    (hl_bor_0 : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      leverPayoff E l 0 ≤ (loanDeliv E l (E.d l) / priceQ E (by omega) x (E.d l)) * priceP E (by omega) x)
    (hl_bor_knot : ∀ l k : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      leverPayoff E l (E.d k) ≤
        (loanDeliv E l (E.d l) / priceQ E (by omega) x (E.d l)) *
          (priceP E (by omega) x - priceQ E (by omega) x (E.d k)))
    (hS_d : expD E ⟨S - 1, by omega⟩ ≤ (1 / x) * priceP E (by omega) x)
    (hS_lend_knot : ∀ k : Fin S,
      loanDeliv E ⟨S - 1, by omega⟩ (E.d k) ≤ (1 / x) * priceQ E (by omega) x (E.d k))
    (hS_bor_0 : leverPayoff E ⟨S - 1, by omega⟩ 0 ≤ (1 / x) * priceP E (by omega) x) :
    ∃ eq : Equilibrium E, ∃ s : Finset ℝ, s.card = S - 1 ∧ (s : Set ℝ) ⊆ tradedRates eq := by
  have hS1 : 1 ≤ S := by omega
  let p := priceP E hS1 x
  let q : Promise → ℝ := fun j => priceQ E hS1 x j.val
  let mid : Finset (Fin S) := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2)
  let act : Finset (Fin S) := Finset.univ.filter (fun l : Fin S => l.val ≤ S - 2)
  let port := mkPort E hS x hn0_pos.le hstore0_nonneg
    (fun l hl1 hl2 => (hlender_pos l hl1 hl2).le)
  -- Helper: no payoff strictly inside (0, d_0) or (d_k, d_{k+1})
  have hno0 : ∀ s : Fin S, E.d s ≤ 0 ∨ E.d ⟨0, by omega⟩ ≤ E.d s := fun s =>
    Or.inr (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hnok : ∀ k : Fin (S - 1), ∀ s : Fin S,
      E.d s ≤ E.d ⟨k.val, by omega⟩ ∨ E.d ⟨k.val + 1, by omega⟩ ≤ E.d s := fun k s => by
    by_cases hs : s.val ≤ k.val
    · exact Or.inl (E.d_strictMono.monotone (Fin.mk_le_mk.mpr hs))
    · exact Or.inr (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  -- Helper: extend knot inequalities to all promises j ≥ 0
  have ext_lend : ∀ h : Fin S, ∀ R : ℝ, 0 ≤ R →
      (∀ k : Fin S, loanDeliv E h (E.d k) ≤ R * priceQ E hS1 x (E.d k)) →
      ∀ j : Promise, loanDeliv E h j.val ≤ R * q j := by
    intro h R hR hknot j
    have h0_ineq : loanDeliv E h 0 ≤ R * priceQ E hS1 x 0 := by
      have hd : loanDeliv E h 0 = 0 := by
        unfold loanDeliv
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [min_eq_left (E.d_pos s).le, mul_zero]
      have hq0 : priceQ E hS1 x 0 = 0 := priceQ_eq_of_le E hS1 x 0 (E.d_pos _).le
      simp [hd, hq0]
    rcases promise_interval_cover hS1 E.d_pos E.d_strictMono j.val j.property with
      ⟨hj0, hj1⟩ | ⟨k, hkj1, hkj2⟩ | htop
    · obtain ⟨t, ⟨ht0, ht1⟩, hjt, hl⟩ := loanDeliv_affine_on E h hno0 hj0 hj1
      obtain ⟨t', _, hjt', hq'⟩ := priceQ_affine_on E hS1 x hno0 hj0 hj1
      have hd0_pos : 0 < E.d ⟨0, by omega⟩ := E.d_pos _
      have htt' : t = t' := by nlinarith only [hjt, hjt', hd0_pos]
      subst htt'
      change loanDeliv E h j.val ≤ R * priceQ E hS1 x j.val
      rw [hl, hq']
      nlinarith only [h0_ineq, hknot ⟨0, by omega⟩, ht0, ht1]
    · have hgap : 0 < E.d ⟨k.val + 1, by omega⟩ - E.d ⟨k.val, by omega⟩ :=
        sub_pos.mpr (E.d_strictMono (Fin.mk_lt_mk.mpr (by omega)))
      obtain ⟨t, ⟨ht0, ht1⟩, hjt, hl⟩ := loanDeliv_affine_on E h (hnok k) hkj1 hkj2
      obtain ⟨t', _, hjt', hq'⟩ := priceQ_affine_on E hS1 x (hnok k) hkj1 hkj2
      have htt' : t = t' := by nlinarith only [hjt, hjt', hgap]
      subst htt'
      change loanDeliv E h j.val ≤ R * priceQ E hS1 x j.val
      rw [hl, hq']
      nlinarith only [hknot ⟨k.val, by omega⟩, hknot ⟨k.val + 1, by omega⟩, ht0, ht1]
    · have hld : loanDeliv E h j.val = loanDeliv E h (E.d ⟨S - 1, by omega⟩) := by
        unfold loanDeliv
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs : E.d s ≤ E.d ⟨S - 1, by omega⟩ :=
          E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [min_eq_right (hs.trans htop), min_eq_right hs]
      have hqd : priceQ E hS1 x j.val = priceQ E hS1 x (E.d ⟨S - 1, by omega⟩) := by
        rw [priceQ_ge_dtop E hS1 x j.val htop, priceQ_ge_dtop E hS1 x _ le_rfl]
      change loanDeliv E h j.val ≤ R * priceQ E hS1 x j.val
      rw [hld, hqd]
      exact hknot ⟨S - 1, by omega⟩
  have ext_bor : ∀ h : Fin S, ∀ R : ℝ, 0 ≤ R →
      leverPayoff E h 0 ≤ R * priceP E hS1 x →
      (∀ k : Fin S, leverPayoff E h (E.d k) ≤
        R * (priceP E hS1 x - priceQ E hS1 x (E.d k))) →
      ∀ j : Promise, leverPayoff E h j.val ≤ R * (p - q j) := by
    intro h R hR h0_ineq hknot j
    have hq0 : priceQ E hS1 x 0 = 0 := priceQ_eq_of_le E hS1 x 0 (E.d_pos _).le
    rcases promise_interval_cover hS1 E.d_pos E.d_strictMono j.val j.property with
      ⟨hj0, hj1⟩ | ⟨k, hkj1, hkj2⟩ | htop
    · obtain ⟨t, ⟨ht0, ht1⟩, hjt, hv⟩ := leverPayoff_affine_on E h hno0 hj0 hj1
      obtain ⟨t', _, hjt', hq'⟩ := priceQ_affine_on E hS1 x hno0 hj0 hj1
      have hd0_pos : 0 < E.d ⟨0, by omega⟩ := E.d_pos _
      have htt' : t = t' := by nlinarith only [hjt, hjt', hd0_pos]
      subst htt'
      change leverPayoff E h j.val ≤ R * (priceP E hS1 x - priceQ E hS1 x j.val)
      rw [hv, hq', hq0]
      nlinarith only [h0_ineq, hknot ⟨0, by omega⟩, ht0, ht1]
    · obtain ⟨t, ⟨ht0, ht1⟩, hjt, hv⟩ := leverPayoff_affine_on E h (hnok k) hkj1 hkj2
      obtain ⟨t', _, hjt', hq'⟩ := priceQ_affine_on E hS1 x (hnok k) hkj1 hkj2
      have hgap : 0 < E.d ⟨k.val + 1, by omega⟩ - E.d ⟨k.val, by omega⟩ :=
        sub_pos.mpr (E.d_strictMono (Fin.mk_lt_mk.mpr (by omega)))
      have htt' : t = t' := by nlinarith only [hjt, hjt', hgap]
      subst htt'
      change leverPayoff E h j.val ≤ R * (priceP E hS1 x - priceQ E hS1 x j.val)
      rw [hv, hq']
      nlinarith only [hknot ⟨k.val, by omega⟩, hknot ⟨k.val + 1, by omega⟩, ht0, ht1]
    · have hv : leverPayoff E h j.val = 0 := by
        unfold leverPayoff
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : E.d s ≤ E.d ⟨S - 1, by omega⟩ :=
          E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [max_eq_right (by linarith), mul_zero]
      have hqd : priceQ E hS1 x j.val = priceP E hS1 x := priceQ_ge_dtop E hS1 x j.val htop
      change leverPayoff E h j.val ≤ R * (priceP E hS1 x - priceQ E hS1 x j.val)
      rw [hv, hqd, sub_self, mul_zero]
  -- Helper lemmas evaluating `port` fields on the three roles
  have hport0_c0 : (port ⟨0, by omega⟩).c0 = 0 := by simp [port, mkPort]
  have hport0_store : (port ⟨0, by omega⟩).store = store0Amt E hS1 x := by simp [port, mkPort]
  have hport0_y : (port ⟨0, by omega⟩).yUnlev = 0 := by simp [port, mkPort]
  have hport0_lend : (port ⟨0, by omega⟩).lend =
      Finsupp.single (promiseOf E ⟨0, by omega⟩) (n0Amt E hS1 x) := by simp [port, mkPort]
  have hport0_bor : (port ⟨0, by omega⟩).borrow = 0 := by simp [port, mkPort]
  have hportTop_c0 : (port ⟨S - 1, by omega⟩).c0 = 0 := by
    have hne : S - 1 ≠ 0 := by omega
    simp [port, mkPort, hne]
  have hportTop_store : (port ⟨S - 1, by omega⟩).store = 0 := by
    have hne : S - 1 ≠ 0 := by omega
    simp [port, mkPort, hne]
  have hportTop_y : (port ⟨S - 1, by omega⟩).yUnlev = 0 := by
    have hne : S - 1 ≠ 0 := by omega
    simp [port, mkPort, hne]
  have hportTop_lend : (port ⟨S - 1, by omega⟩).lend = 0 := by
    have hne : S - 1 ≠ 0 := by omega
    simp [port, mkPort, hne]
  have hportTop_bor : (port ⟨S - 1, by omega⟩).borrow =
      ∑ l ∈ act, Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l) := by
    have hne : S - 1 ≠ 0 := by omega
    simp [port, mkPort, hne, act]
  have hportMid_c0 : ∀ h : Fin S, h.val ≠ 0 → h.val ≠ S - 1 → (port h).c0 = 0 := fun h h0 htop => by
    simp [port, mkPort, h0, htop]
  have hportMid_store : ∀ h : Fin S, h.val ≠ 0 → h.val ≠ S - 1 → (port h).store = 0 :=
    fun h h0 htop => by simp [port, mkPort, h0, htop]
  have hportMid_y : ∀ h : Fin S, h.val ≠ 0 → h.val ≠ S - 1 → (port h).yUnlev = 0 :=
    fun h h0 htop => by simp [port, mkPort, h0, htop]
  have hportMid_lend : ∀ h : Fin S, h.val ≠ 0 → h.val ≠ S - 1 →
      (port h).lend = Finsupp.single (promiseOf E h) (lenderAmt E hS1 x h) :=
    fun h h0 htop => by simp [port, mkPort, h0, htop]
  have hportMid_bor : ∀ h : Fin S, h.val ≠ 0 → h.val ≠ S - 1 → (port h).borrow = 0 :=
    fun h h0 htop => by simp [port, mkPort, h0, htop]
  -- Optimality of each type
  have hopt : ∀ h : Fin S, (port h).optimal E p q h := by
    intro h
    by_cases h0 : h.val = 0
    · have hh : h = ⟨0, by omega⟩ := Fin.ext h0
      rw [hh]
      refine optimal_of_max_return E p q ⟨0, by omega⟩ 1 _ le_rfl (by linarith)
        (ext_lend _ 1 zero_le_one (fun k => by simpa using h0_lend_knot k))
        (ext_bor _ 1 zero_le_one (by simpa using h0_bor_0) (fun k => by simpa using h0_bor_knot k))
        ?_ ?_
      · unfold Portfolio.cost
        rw [hport0_c0, hport0_store, hport0_y, hport0_lend, hport0_bor]
        simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
        rw [Finsupp.sum_single_index (by ring)]
        unfold store0Amt; dsimp [p, q, promiseOf]; ring
      · unfold Portfolio.utility
        rw [hport0_c0, hport0_store, hport0_y, hport0_lend, hport0_bor]
        simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add, one_mul]
        rw [Finsupp.sum_single_index (by ring)]
        have hm0 : loanDeliv E ⟨0, by omega⟩ (E.d ⟨0, by omega⟩) = E.d ⟨0, by omega⟩ := by
          unfold loanDeliv
          have : ∀ s : Fin S, min (E.d ⟨0, by omega⟩) (E.d s) = E.d ⟨0, by omega⟩ := fun s =>
            min_eq_left (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
          simp_rw [this, ← Finset.sum_mul, E.b_sum_one, one_mul]
        change store0Amt E hS1 x + loanDeliv E ⟨0, by omega⟩ (E.d ⟨0, by omega⟩) * n0Amt E hS1 x = _
        rw [hm0]; unfold store0Amt; rw [priceQ_d0]; ring
    · by_cases htop : h.val = S - 1
      · have hh : h = ⟨S - 1, by omega⟩ := Fin.ext htop
        rw [hh]
        have hR_ge : 1 ≤ 1 / x := (one_le_div hx_pos).mpr hx_lt_one.le
        have hS_bor_knot : ∀ k : Fin S,
            leverPayoff E ⟨S - 1, by omega⟩ (E.d k) ≤
              (1 / x) * (priceP E hS1 x - priceQ E hS1 x (E.d k)) := fun k => by
          rw [priceP_sub_priceQ_of_ge E hS1 x (E.d k)
            (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))]
          have : (1 / x) * (x * leverPayoff E ⟨S - 1, by omega⟩ (E.d k)) =
              leverPayoff E ⟨S - 1, by omega⟩ (E.d k) := by field_simp [hx_pos.ne']
          rw [this]
        have hsum_cost : (∑ l ∈ act, Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)).sum
            (fun j a => (p - q j) * a) =
            ∑ l ∈ act, (p - q (promiseOf E l)) * buyerAmt E hS1 x l := by
          rw [finsupp_sum_finset_sum_index _ _ _ (by intro j; ring) (by intro j a b; ring)]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finsupp.sum_single_index (by ring)]
        have hsum_util : (∑ l ∈ act, Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)).sum
            (fun j a => leverPayoff E ⟨S - 1, by omega⟩ j.val * a) =
            ∑ l ∈ act, leverPayoff E ⟨S - 1, by omega⟩ (E.d l) * buyerAmt E hS1 x l := by
          rw [finsupp_sum_finset_sum_index _ _ _ (by intro j; ring) (by intro j a b; ring)]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finsupp.sum_single_index (by ring)]; rfl
        have hact_split : act = insert ⟨0, by omega⟩ mid := by
          ext l; simp only [act, mid, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]; omega
        have h0_not_mid : (⟨0, by omega⟩ : Fin S) ∉ mid := by
          simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hsum_buyer_eq : ∑ l ∈ act, buyerAmt E hS1 x l = 1 := by
          rw [hact_split, Finset.sum_insert h0_not_mid]
          simp only [buyerAmt, ↓reduceIte]
          have : ∑ l ∈ mid, (if l.val = 0 then n0Amt E hS1 x
              else if l.val ≤ S - 2 then lenderAmt E hS1 x l else 0) =
              ∑ l ∈ mid, lenderAmt E hS1 x l :=
            Finset.sum_congr rfl fun l hl => by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              rw [if_neg (by omega), if_pos hl.2]
          rw [this]; unfold n0Amt; ring
        have hsum_q_eq : ∑ l ∈ act, q (promiseOf E l) * buyerAmt E hS1 x l =
            n0Amt E hS1 x * priceQ E hS1 x (E.d ⟨0, by omega⟩) +
            ∑ l ∈ mid, lenderAmt E hS1 x l * priceQ E hS1 x (E.d l) := by
          rw [hact_split, Finset.sum_insert h0_not_mid]
          simp only [buyerAmt, ↓reduceIte]
          congr 1
          · change priceQ E hS1 x (E.d ⟨0, by omega⟩) * n0Amt E hS1 x = _; ring
          · refine Finset.sum_congr rfl fun l hl => by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              rw [if_neg (by omega), if_pos hl.2]
              change priceQ E hS1 x (E.d l) * lenderAmt E hS1 x l = _; ring
        have hcost_eq : (port ⟨S - 1, by omega⟩).cost p q = wealth E p ⟨S - 1, by omega⟩ := by
          unfold Portfolio.cost
          rw [hportTop_c0, hportTop_store, hportTop_y, hportTop_lend, hportTop_bor]
          simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
          rw [hsum_cost]
          have hsub : ∑ l ∈ act, (p - q (promiseOf E l)) * buyerAmt E hS1 x l =
              p * (∑ l ∈ act, buyerAmt E hS1 x l) -
              ∑ l ∈ act, q (promiseOf E l) * buyerAmt E hS1 x l := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsub, hsum_buyer_eq, mul_one, hsum_q_eq]
          unfold budgetRes at hres; linarith
        refine optimal_of_max_return E p q ⟨S - 1, by omega⟩ (1 / x) _ hR_ge hS_d
          (ext_lend _ (1 / x) (by positivity) hS_lend_knot)
          (ext_bor _ (1 / x) (by positivity) hS_bor_0 hS_bor_knot)
          hcost_eq ?_
        rw [← hcost_eq]; unfold Portfolio.utility Portfolio.cost
        rw [hportTop_c0, hportTop_store, hportTop_y, hportTop_lend, hportTop_bor]
        simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
        rw [hsum_util, hsum_cost, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        change leverPayoff E ⟨S - 1, by omega⟩ (E.d l) * buyerAmt E hS1 x l =
          (1 / x) * ((priceP E hS1 x - priceQ E hS1 x (E.d l)) * buyerAmt E hS1 x l)
        rw [priceP_sub_priceQ_of_ge E hS1 x (E.d l)
          (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))]
        field_simp [hx_pos.ne']
      · have hl1 : 1 ≤ h.val := by omega
        have hl2 : h.val ≤ S - 2 := by omega
        let R := loanDeliv E h (E.d h) / priceQ E hS1 x (E.d h)
        have hR_nonneg : 0 ≤ R := by linarith [hl_R_ge_one h hl1 hl2]
        refine optimal_of_max_return E p q h R _ (hl_R_ge_one h hl1 hl2)
          (hl_d h hl1 hl2)
          (ext_lend h R hR_nonneg (fun k => hl_lend_knot h k hl1 hl2))
          (ext_bor h R hR_nonneg (hl_bor_0 h hl1 hl2) (fun k => hl_bor_knot h k hl1 hl2))
          ?_ ?_
        · unfold Portfolio.cost
          rw [hportMid_c0 h h0 htop, hportMid_store h h0 htop, hportMid_y h h0 htop,
              hportMid_lend h h0 htop, hportMid_bor h h0 htop]
          simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
          rw [Finsupp.sum_single_index (by ring)]
          unfold lenderAmt
          change priceQ E hS1 x (E.d h) * (wealth E (priceP E hS1 x) h / priceQ E hS1 x (E.d h)) =
            wealth E (priceP E hS1 x) h
          exact mul_div_cancel₀ _ (hq_pos h).ne'
        · unfold Portfolio.utility
          rw [hportMid_c0 h h0 htop, hportMid_store h h0 htop, hportMid_y h h0 htop,
              hportMid_lend h h0 htop, hportMid_bor h h0 htop]
          simp only [Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
          rw [Finsupp.sum_single_index (by ring)]
          change loanDeliv E h (E.d h) * lenderAmt E hS1 x h = R * wealth E p h
          unfold lenderAmt; dsimp [R]
          field_simp [(hq_pos h).ne']; rfl
  -- Market clearing
  have hact_split : act = insert ⟨0, by omega⟩ mid := by
    ext l; simp only [act, mid, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]; omega
  have h0_not_mid : (⟨0, by omega⟩ : Fin S) ∉ mid := by
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsum_buyer_eq : ∑ l ∈ act, buyerAmt E hS1 x l = 1 := by
    rw [hact_split, Finset.sum_insert h0_not_mid]
    simp only [buyerAmt, ↓reduceIte]
    have : ∑ l ∈ mid, (if l.val = 0 then n0Amt E hS1 x
        else if l.val ≤ S - 2 then lenderAmt E hS1 x l else 0) =
        ∑ l ∈ mid, lenderAmt E hS1 x l :=
      Finset.sum_congr rfl fun l hl => by
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [if_neg (by omega), if_pos hl.2]
    rw [this]; unfold n0Amt; ring
  have hasset_clear : ∑ h : Fin S, ((port h).yUnlev + (port h).borrow.sum (fun _ a => a)) = 1 := by
    have : ∀ h : Fin S, (port h).yUnlev + (port h).borrow.sum (fun _ a => a) =
        if h = ⟨S - 1, by omega⟩ then 1 else 0 := fun h => by
      by_cases h0 : h.val = 0
      · have hh : h = ⟨0, by omega⟩ := Fin.ext h0
        have hne : h ≠ ⟨S - 1, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        rw [hh, hport0_y, hport0_bor, if_neg (by rw [← hh]; exact hne)]; simp
      · by_cases htop : h.val = S - 1
        · have hh : h = ⟨S - 1, by omega⟩ := Fin.ext htop
          rw [hh, hportTop_y, hportTop_bor, if_pos rfl]; simp only [zero_add]
          rw [finsupp_sum_finset_sum_index _ _ _ (by intro _; rfl) (by intro _ _ _; rfl)]
          calc ∑ l ∈ act, (Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)).sum (fun _ a => a)
              = ∑ l ∈ act, buyerAmt E hS1 x l :=
                Finset.sum_congr rfl fun l _ => Finsupp.sum_single_index rfl
            _ = 1 := hsum_buyer_eq
        · have hne : h ≠ ⟨S - 1, by omega⟩ := fun heq => htop (congrArg Fin.val heq)
          rw [hportMid_y h h0 htop, hportMid_bor h h0 htop, if_neg hne]; simp
    simp_rw [this]; simp
  have hloan_clear : ∀ j : Promise, ∑ h : Fin S, (port h).lend j = ∑ h : Fin S, (port h).borrow j := by
    intro j
    have hL : ∑ h : Fin S, (port h).lend j =
        ∑ l ∈ act, (Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)) j := by
      have hterm : ∀ h : Fin S, (port h).lend j =
          if h.val ≤ S - 2 then (Finsupp.single (promiseOf E h) (buyerAmt E hS1 x h)) j else 0 := by
        intro h
        by_cases h0 : h.val = 0
        · have hh : h = ⟨0, by omega⟩ := Fin.ext h0
          rw [hh, hport0_lend]; simp [buyerAmt, show (0 : ℕ) ≤ S - 2 by omega]
        · by_cases htop : h.val = S - 1
          · have hh : h = ⟨S - 1, by omega⟩ := Fin.ext htop
            rw [hh, hportTop_lend]; simp [show ¬ (S - 1 ≤ S - 2) by omega]
          · rw [hportMid_lend h h0 htop]; simp [buyerAmt, h0, show h.val ≤ S - 2 by omega]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
    have hB : ∑ h : Fin S, (port h).borrow j =
        ∑ l ∈ act, (Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)) j := by
      have hterm : ∀ h : Fin S, (port h).borrow j =
          if h = ⟨S - 1, by omega⟩ then
            ∑ l ∈ act, (Finsupp.single (promiseOf E l) (buyerAmt E hS1 x l)) j
          else 0 := fun h => by
        by_cases h0 : h.val = 0
        · have hh : h = ⟨0, by omega⟩ := Fin.ext h0
          have hne : h ≠ ⟨S - 1, by omega⟩ := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          rw [hh, hport0_bor, if_neg (by rw [← hh]; exact hne)]; simp
        · by_cases htop : h.val = S - 1
          · have hh : h = ⟨S - 1, by omega⟩ := Fin.ext htop
            rw [hh, hportTop_bor, if_pos rfl]; exact finsupp_finset_sum_apply _ _ _
          · have hne : h ≠ ⟨S - 1, by omega⟩ := fun heq => htop (congrArg Fin.val heq)
            rw [hportMid_bor h h0 htop, if_neg hne]; simp
      simp_rw [hterm]; simp
    rw [hL, hB]
  have hgood_clear : ∑ h : Fin S, ((port h).c0 + (port h).store) = ∑ h : Fin S, E.w0 h := by
    have hL : ∑ h : Fin S, ((port h).c0 + (port h).store) = store0Amt E hS1 x := by
      have hterm : ∀ h : Fin S, (port h).c0 + (port h).store =
          if h = ⟨0, by omega⟩ then store0Amt E hS1 x else 0 := fun h => by
        by_cases h0 : h.val = 0
        · have hh : h = ⟨0, by omega⟩ := Fin.ext h0
          rw [hh, hport0_c0, hport0_store, if_pos rfl]; simp
        · have hne : h ≠ ⟨0, by omega⟩ := fun heq => h0 (congrArg Fin.val heq)
          by_cases htop : h.val = S - 1
          · have hh : h = ⟨S - 1, by omega⟩ := Fin.ext htop
            rw [hh, hportTop_c0, hportTop_store, if_neg (by rw [← hh]; exact hne)]; simp
          · rw [hportMid_c0 h h0 htop, hportMid_store h h0 htop, if_neg hne]; simp
      simp_rw [hterm]; simp
    rw [hL]
    have hsum_w : ∑ h : Fin S, wealth E p h = (∑ h : Fin S, E.w0 h) + p := by
      unfold wealth
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, E.eY_sum_one, mul_one]
    have huniv : (Finset.univ : Finset (Fin S)) =
        insert ⟨0, by omega⟩ (insert ⟨S - 1, by omega⟩ mid) := by
      ext h; simp only [Finset.mem_univ, Finset.mem_insert, mid, Finset.mem_filter, true_and,
        Fin.ext_iff]
      exact ⟨fun _ => by have := h.isLt; omega, fun _ => trivial⟩
    have h0_not : (⟨0, by omega⟩ : Fin S) ∉ insert (⟨S - 1, by omega⟩ : Fin S) mid := by
      simp only [Finset.mem_insert, mid, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]; omega
    have hS_not : (⟨S - 1, by omega⟩ : Fin S) ∉ mid := by
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hmid_w : ∑ l ∈ mid, wealth E p l =
        ∑ l ∈ mid, lenderAmt E hS1 x l * priceQ E hS1 x (E.d l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold lenderAmt; change wealth E p l = (wealth E p l / priceQ E hS1 x (E.d l)) * priceQ E hS1 x (E.d l)
      field_simp [(hq_pos l).ne']
    conv_lhs at hsum_w => rw [huniv]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hS_not, hmid_w] at hsum_w
    unfold store0Amt; unfold budgetRes at hres; dsimp [p] at hsum_w; linarith
  -- Assemble the Equilibrium and prove S - 1 distinct traded collateral rates
  let eq : Equilibrium E :=
    { p := p, p_pos := hp_pos, q := q, port := port, opt := hopt
      asset_clear := hasset_clear, loan_clear := hloan_clear, good_clear := hgood_clear }
  refine ⟨eq, act.image (fun l => collateralRate eq (promiseOf E l)), ?_, ?_⟩
  · have hinj : Set.InjOn (fun l : Fin S => collateralRate eq (promiseOf E l)) (act : Set (Fin S)) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, act, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hqlt := hq_mono i j hlt hi
        have hcr : eq.p / eq.q (promiseOf E j) < eq.p / eq.q (promiseOf E i) :=
          div_lt_div_of_pos_left eq.p_pos (hq_pos i) hqlt
        exact absurd hij hcr.ne'
      · have hqlt := hq_mono j i hgt hj
        have hcr : eq.p / eq.q (promiseOf E i) < eq.p / eq.q (promiseOf E j) :=
          div_lt_div_of_pos_left eq.p_pos (hq_pos j) hqlt
        exact absurd hij hcr.ne
    rw [Finset.card_image_of_injOn hinj]
    have hcard : act.card = (Finset.range (S - 1)).card := by
      refine Finset.card_bij (fun l _ => l.val) ?_ ?_ ?_
      · intro l hl; simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact Finset.mem_range.mpr (by omega)
      · intro i _ j _ hij; exact Fin.ext hij
      · intro n hn; simp only [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp [act]; omega, rfl⟩
    rw [hcard, Finset.card_range]
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_image] at hr
    rcases hr with ⟨l, hl, rfl⟩
    refine ⟨promiseOf E l, ?_, rfl⟩
    have hl_le : l.val ≤ S - 2 := (Finset.mem_filter.mp hl).2
    have hq_lt_p : eq.q (promiseOf E l) < eq.p := by
      change priceQ E hS1 x (E.d l) < priceP E hS1 x
      have hlt := hq_mono l ⟨S - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) hl_le
      rwa [priceQ_ge_dtop E hS1 x (E.d ⟨S - 1, by omega⟩) le_rfl] at hlt
    have hamt_pos : 0 < buyerAmt E hS1 x l := by
      unfold buyerAmt
      split_ifs with hz
      · exact hn0_pos
      · exact hlender_pos l (by omega) hl_le
    have hne_top : l ≠ ⟨S - 1, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    have h_l_lend : (eq.port l).lend (promiseOf E l) = buyerAmt E hS1 x l := by
      by_cases h0 : l.val = 0
      · have hh : l = ⟨0, by omega⟩ := Fin.ext h0
        rw [hh]; change (port ⟨0, by omega⟩).lend _ = _
        rw [hport0_lend]; simp [buyerAmt]
      · change (port l).lend _ = _
        rw [hportMid_lend l h0 (fun heq => by omega)]
        simp [buyerAmt, h0, hl_le]
    have h_l_bor : (eq.port l).borrow (promiseOf E l) = 0 := by
      by_cases h0 : l.val = 0
      · have hh : l = ⟨0, by omega⟩ := Fin.ext h0
        rw [hh]; change (port ⟨0, by omega⟩).borrow _ = _
        rw [hport0_bor]; simp
      · change (port l).borrow _ = _
        rw [hportMid_bor l h0 (fun heq => by omega)]; simp
    have h_top_bor : (eq.port ⟨S - 1, by omega⟩).borrow (promiseOf E l) = buyerAmt E hS1 x l := by
      change (port ⟨S - 1, by omega⟩).borrow _ = _
      rw [hportTop_bor, finsupp_finset_sum_apply, Finset.sum_eq_single l]
      · simp
      · intro m _ hm
        rw [Finsupp.single_eq_of_ne (fun heq => hm (promiseOf_injective E heq.symm))]
      · intro hnot; exact absurd hl hnot
    exact ⟨E.d_pos l,
      ⟨⟨S - 1, by omega⟩, E.d_strictMono (Fin.mk_lt_mk.mpr (by omega))⟩,
      hq_pos l, hq_lt_p,
      l, ⟨S - 1, by omega⟩, hne_top,
      h_l_lend.symm ▸ hamt_pos, h_l_bor, h_top_bor.symm ▸ hamt_pos⟩

/-! ### The example economy for every `S ≥ 2` -/

/-- The goods endowment of the buyer type `S - 1` in the example economy. -/
noncomputable def exampleWS (S : ℕ) : ℝ :=
  ((S : ℝ) - 1) / 2 -
    ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
      (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2))

lemma exampleWS_pos {S : ℕ} (hS : 2 ≤ S) : 0 < exampleWS S := by
  unfold exampleWS
  have hS_pos : (0 : ℝ) < S := by positivity
  have hS1_pos : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  let mid : Finset (Fin S) := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2)
  have hbound : ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2)) ≤
      ((mid.card : ℝ) / ((S : ℝ) ^ 2)) * (((S : ℝ) - 1) / 2) := by
    calc ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2))
        ≤ ∑ _l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((S : ℝ) - 1) / 2) := by
          refine Finset.sum_le_sum fun l hl => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hden : (1 : ℝ) ≤ 1 + (l.val : ℝ) / 2 := by
            linarith [show (0 : ℝ) ≤ (l.val : ℝ) / 2 by positivity]
          have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 1 := by
            have := (Finset.mem_filter.mp hl).2.2
            have : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast this
            linarith
          calc ((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2)
              ≤ (l.val : ℝ) / 2 := div_le_self (by positivity) hden
            _ ≤ ((S : ℝ) - 1) / 2 := by linarith
      _ = ((mid.card : ℝ) / ((S : ℝ) ^ 2)) * (((S : ℝ) - 1) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_lt : (mid.card : ℝ) < (S : ℝ) ^ 2 := by
    have hcard_le : mid.card ≤ S := by
      calc mid.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ _
        _ = S := by simp
    have hle : (mid.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcard_le
    have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith
  have hfrac_lt : (mid.card : ℝ) / ((S : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr hcard_lt
  nlinarith

/-- The example economy for `S ≥ 2`: payoffs `d_s = s + 1`, point beliefs `b_h = δ_h`,
type 0 owns the asset, goods endowments `S`, `1/S^2`, and `exampleWS S`. -/
noncomputable def exampleEcon (S : ℕ) (hS : 2 ≤ S) : Econ S S where
  d s := (s.val : ℝ) + 1
  d_pos s := by positivity
  d_strictMono i j hij := by
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  b h s := if s = h then 1 else 0
  b_nonneg h s := by split_ifs <;> norm_num
  b_sum_one h := by simp
  w0 h :=
    if h.val = 0 then (S : ℝ)
    else if h.val ≤ S - 2 then 1 / ((S : ℝ) ^ 2)
    else exampleWS S
  w0_nonneg h := by
    split_ifs
    · positivity
    · positivity
    · exact (exampleWS_pos hS).le
  eY h := if h.val = 0 then 1 else 0
  eY_nonneg h := by split_ifs <;> norm_num
  eY_sum_one := by
    have : ∀ h : Fin S, (if h.val = 0 then (1 : ℝ) else 0) =
        if h = ⟨0, by omega⟩ then 1 else 0 := fun h => by
      simp [Fin.ext_iff]
    simp_rw [this]; simp

lemma example_loanDeliv {S : ℕ} (hS : 2 ≤ S) (h : Fin S) (j : ℝ) :
    loanDeliv (exampleEcon S hS) h j = min j ((h.val : ℝ) + 1) := by
  simp [loanDeliv, exampleEcon]

lemma example_loanDeliv_self {S : ℕ} (hS : 2 ≤ S) (l : Fin S) :
    loanDeliv (exampleEcon S hS) l ((exampleEcon S hS).d l) = (l.val : ℝ) + 1 := by
  rw [example_loanDeliv]; exact min_self _

lemma example_leverPayoff {S : ℕ} (hS : 2 ≤ S) (h : Fin S) (j : ℝ) :
    leverPayoff (exampleEcon S hS) h j = max (((h.val : ℝ) + 1) - j) 0 := by
  simp [leverPayoff, exampleEcon]

lemma example_expD {S : ℕ} (hS : 2 ≤ S) (h : Fin S) :
    expD (exampleEcon S hS) h = (h.val : ℝ) + 1 := by
  simp [expD, exampleEcon]

lemma example_priceP {S : ℕ} (hS : 2 ≤ S) (x : ℝ) :
    priceP (exampleEcon S hS) (by omega) x = 1 + ((S : ℝ) - 1) * x := by
  unfold priceP
  rw [example_leverPayoff]
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [exampleEcon, Nat.cast_zero, zero_add, hcast]
  rw [max_eq_left (by linarith)]; ring

lemma example_priceQ_of_le {S : ℕ} (hS : 2 ≤ S) (x j : ℝ) (hj : j ≤ 1) :
    priceQ (exampleEcon S hS) (by omega) x j = j := by
  exact priceQ_eq_of_le _ _ _ _ (by simp [exampleEcon]; exact hj)

lemma example_priceQ_mid {S : ℕ} (hS : 2 ≤ S) (x j : ℝ) (hj1 : 1 ≤ j) (hj2 : j ≤ (S : ℝ)) :
    priceQ (exampleEcon S hS) (by omega) x j = 1 + (j - 1) * x := by
  rw [priceQ_eq_of_ge _ _ _ _ (by simp [exampleEcon]; exact hj1), example_priceP,
      example_leverPayoff]
  have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, max_eq_left (by linarith)]; ring

lemma example_priceQ_d {S : ℕ} (hS : 2 ≤ S) (x : ℝ) (k : Fin S) :
    priceQ (exampleEcon S hS) (by omega) x ((exampleEcon S hS).d k) = 1 + (k.val : ℝ) * x := by
  have hk1 : (1 : ℝ) ≤ (k.val : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (k.val : ℝ) by positivity]
  have hk2 : (k.val : ℝ) + 1 ≤ (S : ℝ) := by
    have : (k.val : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact_mod_cast (show k.val + 1 ≤ S by omega)
  change priceQ (exampleEcon S hS) (by omega) x ((k.val : ℝ) + 1) = _
  rw [example_priceQ_mid hS x _ hk1 hk2]; ring

lemma example_n0_pos {S : ℕ} (hS : 2 ≤ S) {x : ℝ} (hx : 0 < x) :
    0 < n0Amt (exampleEcon S hS) (by omega) x := by
  unfold n0Amt
  have hS_pos : (0 : ℝ) < S := by positivity
  let mid : Finset (Fin S) := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2)
  have hbound : ∑ l ∈ mid, lenderAmt (exampleEcon S hS) (by omega) x l ≤
      (mid.card : ℝ) / ((S : ℝ) ^ 2) := by
    calc ∑ l ∈ mid, lenderAmt (exampleEcon S hS) (by omega) x l
        ≤ ∑ _l ∈ mid, (1 : ℝ) / ((S : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l hl => ?_
          simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          unfold lenderAmt wealth
          rw [example_priceQ_d]
          have hw : (exampleEcon S hS).w0 l = 1 / ((S : ℝ) ^ 2) := by
            simp [exampleEcon, show l.val ≠ 0 by omega, hl.2]
          have he : (exampleEcon S hS).eY l = 0 := by
            simp [exampleEcon, show l.val ≠ 0 by omega]
          rw [hw, he, mul_zero, add_zero]
          exact div_le_self (by positivity) (by nlinarith)
      _ = (mid.card : ℝ) / ((S : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_lt : (mid.card : ℝ) < (S : ℝ) ^ 2 := by
    have hcard_le : mid.card ≤ S := by
      calc mid.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ _
        _ = S := by simp
    have hle : (mid.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcard_le
    have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith
  have hfrac_lt : (mid.card : ℝ) / ((S : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr hcard_lt
  linarith

/-- For every `S ≥ 2`, the example economy has a collateral equilibrium with `S - 1`
distinct traded collateral rates. -/
theorem example_equilibrium {S : ℕ} (hS : 2 ≤ S) :
    ∃ eq : Equilibrium (exampleEcon S hS),
      ∃ s : Finset ℝ, s.card = S - 1 ∧ (s : Set ℝ) ⊆ tradedRates eq := by
  let E := exampleEcon S hS
  have hS1 : 1 ≤ S := by omega
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hp_val : priceP E hS1 (1 / 2) = 1 + ((S : ℝ) - 1) / 2 := by
    rw [example_priceP]; ring
  have hq_val : ∀ k : Fin S, priceQ E hS1 (1 / 2) (E.d k) = 1 + (k.val : ℝ) / 2 := fun k => by
    rw [example_priceQ_d]; ring
  have hp_pos : 0 < priceP E hS1 (1 / 2) := by rw [hp_val]; linarith
  have hq_pos : ∀ k : Fin S, 0 < priceQ E hS1 (1 / 2) (E.d k) := fun k => by
    rw [hq_val]; positivity
  have hq_mono : ∀ i j : Fin S, i < j → i.val ≤ S - 2 →
      priceQ E hS1 (1 / 2) (E.d i) < priceQ E hS1 (1 / 2) (E.d j) := fun i j hij _ => by
    rw [hq_val, hq_val]
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have hn0_pos : 0 < n0Amt E hS1 (1 / 2) := example_n0_pos hS (by norm_num)
  have hstore0_nonneg : 0 ≤ store0Amt E hS1 (1 / 2) := by
    unfold store0Amt wealth
    rw [hq_val]
    have hw0 : E.w0 ⟨0, by omega⟩ = (S : ℝ) := by simp [E, exampleEcon]
    have he0 : E.eY ⟨0, by omega⟩ = 1 := by simp [E, exampleEcon]
    have hn0_le : n0Amt E hS1 (1 / 2) ≤ 1 := by
      unfold n0Amt
      have : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
          lenderAmt E hS1 (1 / 2) l := by
        refine Finset.sum_nonneg fun l hl => ?_
        have hl' := (Finset.mem_filter.mp hl).2
        unfold lenderAmt wealth
        rw [hq_val]
        have hw : E.w0 l = 1 / ((S : ℝ) ^ 2) := by
          simp [E, exampleEcon, show l.val ≠ 0 by omega, hl'.2]
        have he : E.eY l = 0 := by simp [E, exampleEcon, show l.val ≠ 0 by omega]
        rw [hw, he, mul_zero, add_zero]; positivity
      linarith
    rw [hw0, he0, mul_one, Nat.cast_zero, zero_div, add_zero, mul_one]
    linarith
  have hlender_pos : ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      0 < lenderAmt E hS1 (1 / 2) l := fun l hl1 hl2 => by
    unfold lenderAmt wealth
    rw [hq_val]
    have hw : E.w0 l = 1 / ((S : ℝ) ^ 2) := by
      simp [E, exampleEcon, show l.val ≠ 0 by omega, hl2]
    have he : E.eY l = 0 := by simp [E, exampleEcon, show l.val ≠ 0 by omega]
    rw [hw, he, mul_zero, add_zero]; positivity
  have hres : budgetRes E hS1 (1 / 2) = 0 := by
    unfold budgetRes n0Amt
    have hwS : wealth E (priceP E hS1 (1 / 2)) ⟨S - 1, by omega⟩ = exampleWS S := by
      unfold wealth
      have hw : E.w0 ⟨S - 1, by omega⟩ = exampleWS S := by
        simp [E, exampleEcon, show S - 1 ≠ 0 by omega, show ¬ (S - 1 ≤ S - 2) by omega]
      have he : E.eY ⟨S - 1, by omega⟩ = 0 := by
        simp [E, exampleEcon, show S - 1 ≠ 0 by omega]
      rw [hw, he, mul_zero, add_zero]
    rw [hwS, hp_val, hq_val]; unfold exampleWS
    have hsum_eq : ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
        lenderAmt E hS1 (1 / 2) l * priceQ E hS1 (1 / 2) (E.d l) -
        ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
        lenderAmt E hS1 (1 / 2) l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
        (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := (Finset.mem_filter.mp hl).2
      unfold lenderAmt wealth
      rw [hq_val]
      have hw : E.w0 l = 1 / ((S : ℝ) ^ 2) := by
        simp [E, exampleEcon, show l.val ≠ 0 by omega, hl'.2]
      have he : E.eY l = 0 := by simp [E, exampleEcon, show l.val ≠ 0 by omega]
      rw [hw, he, mul_zero, add_zero]
      have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
      field_simp [hden.ne']; ring
    simp only [Nat.cast_zero, zero_div, add_zero, mul_one]
    linarith
  refine equilibrium_of_conditions E hS (1 / 2) (by norm_num) (by norm_num)
    hp_pos hq_pos hq_mono hn0_pos hstore0_nonneg hlender_pos hres
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- h0_d
    rw [example_expD, hp_val]; simp; linarith
  · -- h0_lend_knot
    intro k; rw [example_loanDeliv, hq_val]
    simp only [Nat.cast_zero, zero_add]
    linarith [min_le_right (E.d k) 1, (show (0 : ℝ) ≤ (k.val : ℝ) / 2 by positivity)]
  · -- h0_bor_0
    rw [example_leverPayoff, hp_val]; simp; linarith
  · -- h0_bor_knot
    intro k; rw [example_leverPayoff, hp_val, hq_val]
    have hd : E.d k = (k.val : ℝ) + 1 := rfl
    rw [hd]; simp only [Nat.cast_zero, zero_add]
    rw [max_eq_right (by linarith)]
    have : (k.val : ℝ) ≤ (S : ℝ) - 1 := by
      have : (k.val : ℝ) + 1 ≤ (S : ℝ) := by
        have : (k.val : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact_mod_cast (show k.val + 1 ≤ S by omega)
      linarith
    linarith
  · -- hl_d
    intro l hl1 hl2
    rw [example_expD, example_loanDeliv_self, hp_val, hq_val]
    have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have : (l.val : ℝ) ≤ (S : ℝ) - 1 := by
      have : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl2
      linarith
    nlinarith
  · -- hl_R_ge_one
    intro l hl1 hl2
    rw [example_loanDeliv_self, hq_val]
    rw [one_le_div (by positivity)]
    linarith
  · -- hl_lend_knot
    intro l k hl1 hl2
    rw [example_loanDeliv_self, example_loanDeliv, hq_val, hq_val]
    have hd_k : E.d k = (k.val : ℝ) + 1 := rfl
    rw [hd_k]
    have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    by_cases hkl : k.val ≤ l.val
    · have hle : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hkl
      rw [min_eq_left (by linarith)]
      nlinarith
    · push_neg at hkl
      have hgt : (l.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkl.le
      rw [min_eq_right (by linarith)]
      nlinarith
  · -- hl_bor_0
    intro l hl1 hl2
    rw [example_leverPayoff, example_loanDeliv_self, hp_val, hq_val]
    rw [sub_zero, max_eq_left (by positivity)]
    have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have : (l.val : ℝ) ≤ (S : ℝ) - 1 := by
      have : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl2
      linarith
    nlinarith
  · -- hl_bor_knot
    intro l k hl1 hl2
    rw [example_leverPayoff, example_loanDeliv_self, hp_val, hq_val, hq_val]
    have hd_k : E.d k = (k.val : ℝ) + 1 := rfl
    rw [hd_k]
    have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    by_cases hkl : k.val ≤ l.val
    · have hle : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hkl
      have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl2
      rw [max_eq_left (by linarith)]
      have hkl_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
      have hdiff : ((l.val : ℝ) + 1) * (1 + ((S : ℝ) - 1) / 2 - (1 + (k.val : ℝ) / 2)) -
          ((l.val : ℝ) + 1 - ((k.val : ℝ) + 1)) * (1 + (l.val : ℝ) / 2) =
          (((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) +
            1 + (k.val : ℝ)) / 2 := by ring
      have hnonneg : 0 ≤ ((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · push_neg at hkl
      have hgt : (l.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkl.le
      have hk_le : (k.val : ℝ) ≤ (S : ℝ) - 1 := by
        have : (k.val : ℝ) + 1 ≤ (S : ℝ) := by
          have : (k.val : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; exact_mod_cast (show k.val + 1 ≤ S by omega)
        linarith
      rw [max_eq_right (by linarith)]
      nlinarith
  · -- hS_d
    rw [example_expD, hp_val]
    have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; linarith
  · -- hS_lend_knot
    intro k; rw [example_loanDeliv, hq_val]
    have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have : E.d k = (k.val : ℝ) + 1 := rfl
    rw [this]
    have hle : min ((k.val : ℝ) + 1) (S : ℝ) ≤ (k.val : ℝ) + 1 := min_le_left _ _
    linarith
  · -- hS_bor_0
    rw [example_leverPayoff, hp_val]
    have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, sub_zero, max_eq_left (by positivity)]
    linarith

/-! ### Part 2: An open set of economies with `S - 1` traded collateral rates -/

/-- The raw data tuple `(d, b, w0, eY)` of an `S`-state, `S`-type economy. -/
abbrev EconData (S : ℕ) := (Fin S → ℝ) × (Fin S → Fin S → ℝ) × (Fin S → ℝ) × (Fin S → ℝ)

/-- Extract the raw data tuple of an economy. -/
def Econ.data {S : ℕ} (E : Econ S S) : EconData S := (E.d, E.b, E.w0, E.eY)

/-- Sup-norm proximity of two economies: every payoff, belief, and endowment differs by `< δ`. -/
def closeEcon {S : ℕ} (E E' : Econ S S) (δ : ℝ) : Prop :=
  (∀ s, |E'.d s - E.d s| < δ) ∧
  (∀ h s, |E'.b h s - E.b h s| < δ) ∧
  (∀ h, |E'.w0 h - E.w0 h| < δ) ∧
  (∀ h, |E'.eY h - E.eY h| < δ)

lemma dist_data_lt_of_closeEcon {S : ℕ} {E E' : Econ S S} {δ : ℝ} (hδ : 0 < δ)
    (hclose : closeEcon E E' δ) : dist E'.data E.data < δ := by
  rcases hclose with ⟨hd, hb, hw, he⟩
  refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
  · exact (dist_pi_lt_iff hδ).mpr (fun s => by rw [Real.dist_eq]; exact hd s)
  · exact (dist_pi_lt_iff hδ).mpr (fun h =>
      (dist_pi_lt_iff hδ).mpr (fun s => by rw [Real.dist_eq]; exact hb h s))
  · exact (dist_pi_lt_iff hδ).mpr (fun h => by rw [Real.dist_eq]; exact hw h)
  · exact (dist_pi_lt_iff hδ).mpr (fun h => by rw [Real.dist_eq]; exact he h)

-- Raw continuous functions of `(z.1, z.2) = ((d, b, w0, eY), x)`
section RawFns

variable {S : ℕ}

def rawExpD (z : EconData S × ℝ) (h : Fin S) : ℝ :=
  ∑ s, z.1.2.1 h s * z.1.1 s

def rawLoanDeliv (z : EconData S × ℝ) (h : Fin S) (j : ℝ) : ℝ :=
  ∑ s, z.1.2.1 h s * min j (z.1.1 s)

def rawLeverPayoff (z : EconData S × ℝ) (h : Fin S) (j : ℝ) : ℝ :=
  ∑ s, z.1.2.1 h s * max (z.1.1 s - j) 0

def rawP (hS : 1 ≤ S) (z : EconData S × ℝ) : ℝ :=
  z.1.1 ⟨0, by omega⟩ + z.2 * rawLeverPayoff z ⟨S - 1, by omega⟩ (z.1.1 ⟨0, by omega⟩)

def rawQKnot (hS : 1 ≤ S) (z : EconData S × ℝ) (k : Fin S) : ℝ :=
  rawP hS z - z.2 * rawLeverPayoff z ⟨S - 1, by omega⟩ (z.1.1 k)

def rawWealth (hS : 1 ≤ S) (z : EconData S × ℝ) (h : Fin S) : ℝ :=
  z.1.2.2.1 h + rawP hS z * z.1.2.2.2 h

noncomputable def rawLenderAmt (hS : 1 ≤ S) (z : EconData S × ℝ) (l : Fin S) : ℝ :=
  rawWealth hS z l / rawQKnot hS z l

noncomputable def rawN0Amt (hS : 1 ≤ S) (z : EconData S × ℝ) : ℝ :=
  1 - ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
        rawLenderAmt hS z l

noncomputable def rawStore0Amt (hS : 1 ≤ S) (z : EconData S × ℝ) : ℝ :=
  rawWealth hS z ⟨0, by omega⟩ - rawN0Amt hS z * rawQKnot hS z ⟨0, by omega⟩

noncomputable def rawBudgetRes (hS : 1 ≤ S) (z : EconData S × ℝ) : ℝ :=
  rawP hS z - rawN0Amt hS z * rawQKnot hS z ⟨0, by omega⟩ -
    (∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
      rawLenderAmt hS z l * rawQKnot hS z l) -
    rawWealth hS z ⟨S - 1, by omega⟩

-- Agreement with the bundled functions on `(E.data, x)`
lemma rawExpD_eq (E : Econ S S) (x : ℝ) (h : Fin S) :
    rawExpD (E.data, x) h = expD E h := rfl

lemma rawLoanDeliv_eq (E : Econ S S) (x : ℝ) (h : Fin S) (j : ℝ) :
    rawLoanDeliv (E.data, x) h j = loanDeliv E h j := rfl

lemma rawLeverPayoff_eq (E : Econ S S) (x : ℝ) (h : Fin S) (j : ℝ) :
    rawLeverPayoff (E.data, x) h j = leverPayoff E h j := rfl

lemma rawP_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) :
    rawP hS (E.data, x) = priceP E hS x := rfl

lemma rawQKnot_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (k : Fin S) :
    rawQKnot hS (E.data, x) k = priceQ E hS x (E.d k) := by
  unfold rawQKnot
  rw [rawP_eq, rawLeverPayoff_eq]
  exact (priceQ_eq_of_ge E hS x (E.d k)
    (E.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))).symm

lemma rawWealth_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (h : Fin S) :
    rawWealth hS (E.data, x) h = wealth E (priceP E hS x) h := rfl

lemma rawLenderAmt_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) (l : Fin S) :
    rawLenderAmt hS (E.data, x) l = lenderAmt E hS x l := by
  unfold rawLenderAmt lenderAmt; rw [rawWealth_eq, rawQKnot_eq]

lemma rawN0Amt_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) :
    rawN0Amt hS (E.data, x) = n0Amt E hS x := by
  unfold rawN0Amt n0Amt; congr 1
  exact Finset.sum_congr rfl fun l _ => rawLenderAmt_eq E hS x l

lemma rawStore0Amt_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) :
    rawStore0Amt hS (E.data, x) = store0Amt E hS x := by
  unfold rawStore0Amt store0Amt; rw [rawWealth_eq, rawN0Amt_eq, rawQKnot_eq]

lemma rawBudgetRes_eq (E : Econ S S) (hS : 1 ≤ S) (x : ℝ) :
    rawBudgetRes hS (E.data, x) = budgetRes E hS x := by
  unfold rawBudgetRes budgetRes
  rw [rawP_eq, rawN0Amt_eq, rawQKnot_eq, rawWealth_eq]; congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [rawLenderAmt_eq, rawQKnot_eq]

-- Continuity of all raw functions
lemma continuous_rawExpD (h : Fin S) : Continuous (fun z : EconData S × ℝ => rawExpD z h) := by
  unfold rawExpD; fun_prop

lemma continuous_rawLoanDeliv (h : Fin S) (j : EconData S × ℝ → ℝ) (hj : Continuous j) :
    Continuous (fun z : EconData S × ℝ => rawLoanDeliv z h (j z)) := by
  unfold rawLoanDeliv; fun_prop

lemma continuous_rawLeverPayoff (h : Fin S) (j : EconData S × ℝ → ℝ) (hj : Continuous j) :
    Continuous (fun z : EconData S × ℝ => rawLeverPayoff z h (j z)) := by
  unfold rawLeverPayoff; fun_prop

lemma continuous_rawD (k : Fin S) : Continuous (fun z : EconData S × ℝ => z.1.1 k) :=
  (continuous_apply k).comp (continuous_fst.comp continuous_fst)

lemma continuous_rawP (hS : 1 ≤ S) : Continuous (rawP hS) := by
  unfold rawP
  exact (continuous_rawD ⟨0, by omega⟩).add
    (continuous_snd.mul (continuous_rawLeverPayoff _ _ (continuous_rawD ⟨0, by omega⟩)))

lemma continuous_rawQKnot (hS : 1 ≤ S) (k : Fin S) :
    Continuous (fun z : EconData S × ℝ => rawQKnot hS z k) := by
  unfold rawQKnot
  exact (continuous_rawP hS).sub
    (continuous_snd.mul (continuous_rawLeverPayoff _ _ (continuous_rawD k)))

lemma continuous_rawWealth (hS : 1 ≤ S) (h : Fin S) :
    Continuous (fun z : EconData S × ℝ => rawWealth hS z h) := by
  unfold rawWealth
  have h1 : Continuous (fun z : EconData S × ℝ => z.1.2.2.1 h) := by fun_prop
  have h2 : Continuous (fun z : EconData S × ℝ => z.1.2.2.2 h) := by fun_prop
  exact h1.add ((continuous_rawP hS).mul h2)

lemma continuousAt_rawLenderAmt (hS : 1 ≤ S) (l : Fin S) {z : EconData S × ℝ}
    (hq : rawQKnot hS z l ≠ 0) : ContinuousAt (fun w => rawLenderAmt hS w l) z := by
  unfold rawLenderAmt
  exact (continuous_rawWealth hS l).continuousAt.div
    (continuous_rawQKnot hS l).continuousAt hq

lemma continuousAt_finset_sum {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {x : X} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma continuousAt_rawN0Amt (hS : 1 ≤ S) {z : EconData S × ℝ}
    (hq : ∀ l : Fin S, rawQKnot hS z l ≠ 0) : ContinuousAt (rawN0Amt hS) z := by
  unfold rawN0Amt
  refine continuousAt_const.sub ?_
  exact continuousAt_finset_sum
    (s := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2))
    fun l _ => continuousAt_rawLenderAmt hS l (hq l)

lemma continuousAt_rawStore0Amt (hS : 1 ≤ S) {z : EconData S × ℝ}
    (hq : ∀ l : Fin S, rawQKnot hS z l ≠ 0) : ContinuousAt (rawStore0Amt hS) z := by
  unfold rawStore0Amt
  exact (continuous_rawWealth hS _).continuousAt.sub
    ((continuousAt_rawN0Amt hS hq).mul (continuous_rawQKnot hS _).continuousAt)

lemma continuousAt_rawBudgetRes (hS : 1 ≤ S) {z : EconData S × ℝ}
    (hq : ∀ l : Fin S, rawQKnot hS z l ≠ 0) : ContinuousAt (rawBudgetRes hS) z := by
  unfold rawBudgetRes
  refine (((continuous_rawP hS).continuousAt.sub
    ((continuousAt_rawN0Amt hS hq).mul (continuous_rawQKnot hS _).continuousAt)).sub ?_).sub
    (continuous_rawWealth hS _).continuousAt
  exact continuousAt_finset_sum
    (s := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2))
    fun l _ => (continuousAt_rawLenderAmt hS l (hq l)).mul (continuous_rawQKnot hS l).continuousAt

end RawFns

/-- In the unperturbed example economy, `budgetRes` is strictly increasing on `(0, 1)`
and vanishes at `x = 1/2`. -/
lemma example_budgetRes_sign {S : ℕ} (hS : 2 ≤ S) {x : ℝ} (hx_pos : 0 < x) :
    (x < 1 / 2 → budgetRes (exampleEcon S hS) (by omega) x < 0) ∧
    (1 / 2 < x → 0 < budgetRes (exampleEcon S hS) (by omega) x) := by
  let E := exampleEcon S hS
  have hS1 : 1 ≤ S := by omega
  let mid : Finset (Fin S) := Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2)
  have hform : ∀ y : ℝ, 0 < y →
      budgetRes E hS1 y =
        ((S : ℝ) - 1) * y -
        ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) * y) / (1 + (l.val : ℝ) * y)) -
        exampleWS S := fun y hy => by
    unfold budgetRes n0Amt
    have hwS : wealth E (priceP E hS1 y) ⟨S - 1, by omega⟩ = exampleWS S := by
      unfold wealth
      have hw : E.w0 ⟨S - 1, by omega⟩ = exampleWS S := by
        simp [E, exampleEcon, show S - 1 ≠ 0 by omega, show ¬ (S - 1 ≤ S - 2) by omega]
      have he : E.eY ⟨S - 1, by omega⟩ = 0 := by simp [E, exampleEcon, show S - 1 ≠ 0 by omega]
      rw [hw, he, mul_zero, add_zero]
    rw [hwS, example_priceP, example_priceQ_d]
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_one]
    have hsum : ∑ l ∈ mid, lenderAmt E hS1 y l * priceQ E hS1 y (E.d l) -
        ∑ l ∈ mid, lenderAmt E hS1 y l =
        ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) * y) / (1 + (l.val : ℝ) * y)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := (Finset.mem_filter.mp hl).2
      unfold lenderAmt wealth
      rw [example_priceQ_d]
      have hw : E.w0 l = 1 / ((S : ℝ) ^ 2) := by
        simp [E, exampleEcon, show l.val ≠ 0 by omega, hl'.2]
      have he : E.eY l = 0 := by simp [E, exampleEcon, show l.val ≠ 0 by omega]
      rw [hw, he, mul_zero, add_zero]
      have hden : (0 : ℝ) < 1 + (l.val : ℝ) * y := by positivity
      field_simp [hden.ne']; ring
    linarith
  have hdiff_eq : budgetRes E hS1 x - budgetRes E hS1 (1 / 2) =
      (x - 1 / 2) * (((S : ℝ) - 1) -
        ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
          ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2)))) := by
    rw [hform x hx_pos, hform (1 / 2) (by norm_num)]
    have hterm : ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) * x) / (1 + (l.val : ℝ) * x)) -
        ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) * (1 / 2)) / (1 + (l.val : ℝ) * (1 / 2))) =
        (x - 1 / 2) * ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
          ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hd1 : (0 : ℝ) < 1 + (l.val : ℝ) * x := by positivity
      have hd2 : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
      field_simp [hd1.ne', hd2.ne']; ring
    linarith
  have hzero : budgetRes E hS1 (1 / 2) = 0 := by
    rw [hform (1 / 2) (by norm_num)]; unfold exampleWS
    have : ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) * (1 / 2)) / (1 + (l.val : ℝ) * (1 / 2))) =
        ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (((l.val : ℝ) / 2) / (1 + (l.val : ℝ) / 2)) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [this]; ring
  have hcoef_pos : 0 < ((S : ℝ) - 1) -
      ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
        ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2))) := by
    have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    have hsum_le : ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
        ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2))) ≤ 1 := by
      calc ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
            ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2)))
          ≤ ∑ _l ∈ mid, (1 / ((S : ℝ) ^ 2)) * (S : ℝ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hden1 : (1 : ℝ) ≤ 1 + (l.val : ℝ) * x := by
              linarith [show (0 : ℝ) ≤ (l.val : ℝ) * x by positivity]
            have hden2 : (1 : ℝ) ≤ 1 + (l.val : ℝ) / 2 := by
              linarith [show (0 : ℝ) ≤ (l.val : ℝ) / 2 by positivity]
            have hden : (1 : ℝ) ≤ (1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2) := by nlinarith
            have hl_le : (l.val : ℝ) ≤ (S : ℝ) := by exact_mod_cast l.isLt.le
            exact (div_le_self (by positivity) hden).trans hl_le
        _ = (mid.card : ℝ) * ((1 / ((S : ℝ) ^ 2)) * (S : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S : ℝ) * ((1 / ((S : ℝ) ^ 2)) * (S : ℝ)) := by
            have hcard : (mid.card : ℝ) ≤ (S : ℝ) := by
              have : mid.card ≤ S := (Finset.card_le_univ mid).trans (by simp)
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := by
            have hS_ne : (S : ℝ) ≠ 0 := (show (0 : ℝ) < S by positivity).ne'
            field_simp [hS_ne]
    have hsum_lt : ∑ l ∈ mid, (1 / ((S : ℝ) ^ 2)) *
        ((l.val : ℝ) / ((1 + (l.val : ℝ) * x) * (1 + (l.val : ℝ) / 2))) < (S : ℝ) - 1 := by
      by_cases hS_eq : S = 2
      · subst hS_eq
        have hmid_empty : mid = ∅ := by
          ext l; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; omega
        rw [hmid_empty, Finset.sum_empty]; norm_num
      · have hS3 : (3 : ℝ) ≤ S := by exact_mod_cast (show 3 ≤ S by omega)
        linarith
    linarith
  rw [hzero, sub_zero] at hdiff_eq
  constructor
  · intro hlt; rw [hdiff_eq]; exact mul_neg_of_neg_of_pos (by linarith) hcoef_pos
  · intro hgt; rw [hdiff_eq]; exact mul_pos (by linarith) hcoef_pos

set_option maxHeartbeats 800000 in
/-- Main theorem: for every `S ≥ 2`, there exists `δ > 0` such that every valid `S`-state,
`S`-type economy whose payoffs, beliefs, and endowments are within `δ` of `exampleEcon S`
(including economies assigning strictly positive probability to every state) has a
collateral equilibrium in which at least `S - 1` distinct collateral rates are traded. -/
theorem main_theorem {S : ℕ} (hS : 2 ≤ S) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E' : Econ S S, closeEcon (exampleEcon S hS) E' δ →
        ∃ eq : Equilibrium E',
          ∃ s : Finset ℝ, s.card = S - 1 ∧ (s : Set ℝ) ⊆ tradedRates eq := by
  let E0 := exampleEcon S hS
  have hS1 : 1 ≤ S := by omega
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  let z0 : EconData S × ℝ := (E0.data, (1 / 2 : ℝ))
  -- Exact values at z0
  have hp0 : rawP hS1 z0 = 1 + ((S : ℝ) - 1) / 2 := by
    rw [rawP_eq, example_priceP]; ring
  have hq0 : ∀ k : Fin S, rawQKnot hS1 z0 k = 1 + (k.val : ℝ) / 2 := fun k => by
    rw [rawQKnot_eq, example_priceQ_d]; ring
  have hq0_pos : ∀ k : Fin S, 0 < rawQKnot hS1 z0 k := fun k => by rw [hq0]; positivity
  have hq0_ne : ∀ k : Fin S, rawQKnot hS1 z0 k ≠ 0 := fun k => (hq0_pos k).ne'
  -- Helper: any continuous function strictly positive at `z0` stays positive near `z0`
  have ev_pos : ∀ {f : EconData S × ℝ → ℝ}, ContinuousAt f z0 → 0 < f z0 →
      ∀ᶠ z in nhds z0, 0 < f z := fun hf hpos => hf.eventually (isOpen_Ioi.mem_nhds hpos)
  -- Step 1: Collect every strict inequality holding in a neighborhood of `z0` in `EconData S × ℝ`
  have ev_x : ∀ᶠ z in nhds z0, (0 : ℝ) < z.2 ∧ z.2 < 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num))
  have ev_p_pos : ∀ᶠ z in nhds z0, 0 < rawP hS1 z :=
    ev_pos (continuous_rawP hS1).continuousAt (by rw [hp0]; linarith)
  have ev_q_pos : ∀ᶠ z in nhds z0, ∀ k : Fin S, 0 < rawQKnot hS1 z k :=
    Filter.eventually_all.mpr fun k =>
      ev_pos (continuous_rawQKnot hS1 k).continuousAt (hq0_pos k)
  have ev_q_mono : ∀ᶠ z in nhds z0, ∀ i j : Fin S, i < j →
      rawQKnot hS1 z i < rawQKnot hS1 z j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      if hij : i < j then
        (ev_pos (f := fun z => rawQKnot hS1 z j - rawQKnot hS1 z i)
          ((continuous_rawQKnot hS1 j).continuousAt.sub (continuous_rawQKnot hS1 i).continuousAt)
          (by
            rw [hq0, hq0]
            have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
            linarith))
          |>.mono fun _ h _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h => absurd h hij
  have ev_n0_pos : ∀ᶠ z in nhds z0, 0 < rawN0Amt hS1 z :=
    ev_pos (continuousAt_rawN0Amt hS1 hq0_ne)
      (by rw [rawN0Amt_eq]; exact example_n0_pos hS (by norm_num))
  have ev_store0_pos : ∀ᶠ z in nhds z0, 0 < rawStore0Amt hS1 z := by
    refine ev_pos (continuousAt_rawStore0Amt hS1 hq0_ne) ?_
    rw [rawStore0Amt_eq]; unfold store0Amt wealth
    rw [example_priceQ_d]
    have hw0 : E0.w0 ⟨0, by omega⟩ = (S : ℝ) := by simp [E0, exampleEcon]
    have he0 : E0.eY ⟨0, by omega⟩ = 1 := by simp [E0, exampleEcon]
    have hn0_le : n0Amt E0 hS1 (1 / 2) ≤ 1 := by
      unfold n0Amt
      have : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin S => 1 ≤ l.val ∧ l.val ≤ S - 2),
          lenderAmt E0 hS1 (1 / 2) l := by
        refine Finset.sum_nonneg fun l hl => ?_
        have hl' := (Finset.mem_filter.mp hl).2
        unfold lenderAmt wealth; rw [example_priceQ_d]
        have hw : E0.w0 l = 1 / ((S : ℝ) ^ 2) := by
          simp [E0, exampleEcon, show l.val ≠ 0 by omega, hl'.2]
        have he : E0.eY l = 0 := by simp [E0, exampleEcon, show l.val ≠ 0 by omega]
        rw [hw, he, mul_zero, add_zero]; positivity
      linarith
    rw [hw0, he0, mul_one, Nat.cast_zero, zero_mul, add_zero, mul_one]
    have hp_pos : 0 < priceP E0 hS1 (1 / 2) := by rw [← rawP_eq, hp0]; linarith
    linarith
  have ev_lender_pos : ∀ᶠ z in nhds z0, ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      0 < rawLenderAmt hS1 z l :=
    Filter.eventually_all.mpr fun l =>
      if hl : 1 ≤ l.val ∧ l.val ≤ S - 2 then
        (ev_pos (continuousAt_rawLenderAmt hS1 l (hq0_ne l)) (by
            rw [rawLenderAmt_eq]; unfold lenderAmt wealth; rw [example_priceQ_d]
            have hw : E0.w0 l = 1 / ((S : ℝ) ^ 2) := by
              simp [E0, exampleEcon, show l.val ≠ 0 by omega, hl.2]
            have he : E0.eY l = 0 := by simp [E0, exampleEcon, show l.val ≠ 0 by omega]
            rw [hw, he, mul_zero, add_zero]; positivity))
          |>.mono fun _ h _ _ => h
      else Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
  have ev_0_d : ∀ᶠ z in nhds z0, rawExpD z ⟨0, by omega⟩ < rawP hS1 z :=
    (ev_pos (f := fun z => rawP hS1 z - rawExpD z ⟨0, by omega⟩)
      ((continuous_rawP hS1).continuousAt.sub (continuous_rawExpD _).continuousAt)
      (by rw [hp0, rawExpD_eq, example_expD]; simp; linarith))
      |>.mono fun _ h => by linarith
  have ev_0_lend : ∀ᶠ z in nhds z0, ∀ k : Fin S, 1 ≤ k.val →
      rawLoanDeliv z ⟨0, by omega⟩ (z.1.1 k) < rawQKnot hS1 z k :=
    Filter.eventually_all.mpr fun k =>
      if hk : 1 ≤ k.val then
        (ev_pos (f := fun z => rawQKnot hS1 z k - rawLoanDeliv z ⟨0, by omega⟩ (z.1.1 k))
          ((continuous_rawQKnot hS1 k).continuousAt.sub
            (continuous_rawLoanDeliv _ _ (continuous_rawD k)).continuousAt)
          (by
            rw [hq0, show z0.1.1 k = E0.d k from rfl, rawLoanDeliv_eq, example_loanDeliv]
            have hk_pos : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk
            simp only [Nat.cast_zero, zero_add]
            have hd_eq : E0.d k = (k.val : ℝ) + 1 := rfl
            rw [hd_eq]
            linarith [min_le_right ((k.val : ℝ) + 1) 1]))
          |>.mono fun _ h _ => by linarith
      else Filter.Eventually.of_forall fun _ h => absurd h hk
  have ev_0_bor0 : ∀ᶠ z in nhds z0, rawLeverPayoff z ⟨0, by omega⟩ 0 < rawP hS1 z :=
    (ev_pos (f := fun z => rawP hS1 z - rawLeverPayoff z ⟨0, by omega⟩ 0)
      ((continuous_rawP hS1).continuousAt.sub
        (continuous_rawLeverPayoff _ _ continuous_const).continuousAt)
      (by rw [hp0, rawLeverPayoff_eq, example_leverPayoff]; simp; linarith))
      |>.mono fun _ h => by linarith
  have ev_0_bor : ∀ᶠ z in nhds z0, ∀ k : Fin S, k.val ≤ S - 2 →
      rawLeverPayoff z ⟨0, by omega⟩ (z.1.1 k) < rawP hS1 z - rawQKnot hS1 z k :=
    Filter.eventually_all.mpr fun k =>
      if hk : k.val ≤ S - 2 then
        (ev_pos (f := fun z => rawP hS1 z - rawQKnot hS1 z k -
            rawLeverPayoff z ⟨0, by omega⟩ (z.1.1 k))
          (((continuous_rawP hS1).continuousAt.sub (continuous_rawQKnot hS1 k).continuousAt).sub
            (continuous_rawLeverPayoff _ _ (continuous_rawD k)).continuousAt)
          (by
            rw [hp0, hq0, rawLeverPayoff_eq, example_leverPayoff]
            change 0 < (1 + ((S : ℝ) - 1) / 2 - (1 + (k.val : ℝ) / 2)) -
              max (((0 : ℝ) + 1) - ((k.val : ℝ) + 1)) 0
            rw [max_eq_right (by linarith [show (0 : ℝ) ≤ (k.val : ℝ) by positivity])]
            have hk_le : (k.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hk
            linarith))
          |>.mono fun _ h _ => by linarith
      else Filter.Eventually.of_forall fun _ h => absurd h hk
  have ev_l_d : ∀ᶠ z in nhds z0, ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      rawExpD z l < (rawLoanDeliv z l (z.1.1 l) / rawQKnot hS1 z l) * rawP hS1 z :=
    Filter.eventually_all.mpr fun l =>
      if hl : 1 ≤ l.val ∧ l.val ≤ S - 2 then
        have hcont : ContinuousAt (fun w : EconData S × ℝ =>
            (rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l) * rawP hS1 w - rawExpD w l) z0 :=
          (((continuous_rawLoanDeliv l _ (continuous_rawD l)).continuousAt.div
            (continuous_rawQKnot hS1 l).continuousAt (hq0_ne l)).mul
            (continuous_rawP hS1).continuousAt).sub (continuous_rawExpD l).continuousAt
        (ev_pos hcont (by
          rw [show z0.1.1 l = E0.d l from rfl,
              rawExpD_eq, rawLoanDeliv_eq, example_expD, example_loanDeliv_self, hp0, hq0]
          change 0 < (((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2)) * (1 + ((S : ℝ) - 1) / 2) -
            ((l.val : ℝ) + 1)
          have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
          have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl.2
          rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hden]; nlinarith))
          |>.mono fun _ h _ _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
  have ev_l_R : ∀ᶠ z in nhds z0, ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      1 < rawLoanDeliv z l (z.1.1 l) / rawQKnot hS1 z l :=
    Filter.eventually_all.mpr fun l =>
      if hl : 1 ≤ l.val ∧ l.val ≤ S - 2 then
        have hcont : ContinuousAt (fun w : EconData S × ℝ =>
            rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l) z0 :=
          (continuous_rawLoanDeliv l _ (continuous_rawD l)).continuousAt.div
            (continuous_rawQKnot hS1 l).continuousAt (hq0_ne l)
        (ev_pos (f := fun w : EconData S × ℝ =>
            rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l - 1)
          (hcont.sub continuousAt_const) (by
            rw [show z0.1.1 l = E0.d l from rfl, rawLoanDeliv_eq, example_loanDeliv_self, hq0]
            change 0 < ((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2) - 1
            rw [sub_pos, one_lt_div (by positivity)]
            have hl_pos : (1 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hl.1
            linarith))
          |>.mono fun _ h _ _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
  have ev_l_lend : ∀ᶠ z in nhds z0, ∀ l k : Fin S, 1 ≤ l.val → l.val ≤ S - 2 → k ≠ l →
      rawLoanDeliv z l (z.1.1 k) <
        (rawLoanDeliv z l (z.1.1 l) / rawQKnot hS1 z l) * rawQKnot hS1 z k :=
    Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr fun k =>
      if hlk : 1 ≤ l.val ∧ l.val ≤ S - 2 ∧ k ≠ l then
        have hcont : ContinuousAt (fun w : EconData S × ℝ =>
            (rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l) * rawQKnot hS1 w k -
            rawLoanDeliv w l (w.1.1 k)) z0 :=
          (((continuous_rawLoanDeliv l _ (continuous_rawD l)).continuousAt.div
            (continuous_rawQKnot hS1 l).continuousAt (hq0_ne l)).mul
            (continuous_rawQKnot hS1 k).continuousAt).sub
            (continuous_rawLoanDeliv l _ (continuous_rawD k)).continuousAt
        (ev_pos hcont (by
          rw [show z0.1.1 l = E0.d l from rfl, show z0.1.1 k = E0.d k from rfl,
              rawLoanDeliv_eq, rawLoanDeliv_eq, example_loanDeliv_self, example_loanDeliv,
              hq0, hq0]
          change 0 < (((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2)) * (1 + (k.val : ℝ) / 2) -
            min ((k.val : ℝ) + 1) ((l.val : ℝ) + 1)
          have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
          rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hden]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hlk.2.2) with hlt | hgt
          · have : (k.val : ℝ) < (l.val : ℝ) := by exact_mod_cast hlt
            rw [min_eq_left (by linarith)]; nlinarith
          · have : (l.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hgt
            rw [min_eq_right (by linarith)]; nlinarith))
          |>.mono fun _ h _ _ _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hlk
  have ev_l_bor0 : ∀ᶠ z in nhds z0, ∀ l : Fin S, 1 ≤ l.val → l.val ≤ S - 2 →
      rawLeverPayoff z l 0 < (rawLoanDeliv z l (z.1.1 l) / rawQKnot hS1 z l) * rawP hS1 z :=
    Filter.eventually_all.mpr fun l =>
      if hl : 1 ≤ l.val ∧ l.val ≤ S - 2 then
        have hcont : ContinuousAt (fun w : EconData S × ℝ =>
            (rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l) * rawP hS1 w -
            rawLeverPayoff w l 0) z0 :=
          (((continuous_rawLoanDeliv l _ (continuous_rawD l)).continuousAt.div
            (continuous_rawQKnot hS1 l).continuousAt (hq0_ne l)).mul
            (continuous_rawP hS1).continuousAt).sub
            (continuous_rawLeverPayoff l _ continuous_const).continuousAt
        (ev_pos hcont (by
          rw [show z0.1.1 l = E0.d l from rfl,
              rawLeverPayoff_eq, rawLoanDeliv_eq, example_leverPayoff, example_loanDeliv_self,
              hp0, hq0]
          change 0 < (((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2)) * (1 + ((S : ℝ) - 1) / 2) -
            max (((l.val : ℝ) + 1) - 0) 0
          rw [sub_zero, max_eq_left (by positivity)]
          have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
          have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl.2
          rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hden]; nlinarith))
          |>.mono fun _ h _ _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
  have ev_l_bor : ∀ᶠ z in nhds z0, ∀ l k : Fin S, 1 ≤ l.val → l.val ≤ S - 2 → k.val ≤ S - 2 →
      rawLeverPayoff z l (z.1.1 k) <
        (rawLoanDeliv z l (z.1.1 l) / rawQKnot hS1 z l) * (rawP hS1 z - rawQKnot hS1 z k) :=
    Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr fun k =>
      if hlk : 1 ≤ l.val ∧ l.val ≤ S - 2 ∧ k.val ≤ S - 2 then
        have hcont : ContinuousAt (fun w : EconData S × ℝ =>
            (rawLoanDeliv w l (w.1.1 l) / rawQKnot hS1 w l) * (rawP hS1 w - rawQKnot hS1 w k) -
            rawLeverPayoff w l (w.1.1 k)) z0 :=
          (((continuous_rawLoanDeliv l _ (continuous_rawD l)).continuousAt.div
            (continuous_rawQKnot hS1 l).continuousAt (hq0_ne l)).mul
            ((continuous_rawP hS1).sub (continuous_rawQKnot hS1 k)).continuousAt).sub
            (continuous_rawLeverPayoff l _ (continuous_rawD k)).continuousAt
        (ev_pos hcont (by
          rw [show z0.1.1 l = E0.d l from rfl, show z0.1.1 k = E0.d k from rfl,
              rawLeverPayoff_eq, rawLoanDeliv_eq, example_leverPayoff, example_loanDeliv_self,
              hp0, hq0, hq0]
          change 0 < (((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2)) *
              (1 + ((S : ℝ) - 1) / 2 - (1 + (k.val : ℝ) / 2)) -
            max (((l.val : ℝ) + 1) - ((k.val : ℝ) + 1)) 0
          have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
          rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hden]
          by_cases hkl : k.val ≤ l.val
          · have hle : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hkl
            have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hlk.2.1
            have hkl_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
            rw [max_eq_left (by linarith)]
            have hdiff : ((l.val : ℝ) + 1) * (1 + ((S : ℝ) - 1) / 2 - (1 + (k.val : ℝ) / 2)) -
                ((l.val : ℝ) + 1 - ((k.val : ℝ) + 1)) * (1 + (l.val : ℝ) / 2) =
                (((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) +
                  1 + (k.val : ℝ)) / 2 := by ring
            have hnonneg : 0 ≤ ((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          · push_neg at hkl
            have hgt : (l.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkl.le
            have hk_le : (k.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hlk.2.2
            rw [max_eq_right (by linarith)]; nlinarith))
          |>.mono fun _ h _ _ _ => sub_pos.mp h
      else Filter.Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hlk
  have ev_S_d : ∀ᶠ z in nhds z0, rawExpD z ⟨S - 1, by omega⟩ < (1 / z.2) * rawP hS1 z := by
    have hcont : ContinuousAt (fun w : EconData S × ℝ =>
        (1 / w.2) * rawP hS1 w - rawExpD w ⟨S - 1, by omega⟩) z0 :=
      ((continuousAt_const.div continuous_snd.continuousAt (by norm_num)).mul
        (continuous_rawP hS1).continuousAt).sub (continuous_rawExpD _).continuousAt
    refine (ev_pos hcont ?_).mono fun _ h => sub_pos.mp h
    rw [hp0, rawExpD_eq, example_expD]
    have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; dsimp [z0]; linarith
  have ev_S_lend : ∀ᶠ z in nhds z0, ∀ k : Fin S,
      rawLoanDeliv z ⟨S - 1, by omega⟩ (z.1.1 k) < (1 / z.2) * rawQKnot hS1 z k :=
    Filter.eventually_all.mpr fun k => by
      have hcont : ContinuousAt (fun w : EconData S × ℝ =>
          (1 / w.2) * rawQKnot hS1 w k - rawLoanDeliv w ⟨S - 1, by omega⟩ (w.1.1 k)) z0 :=
        ((continuousAt_const.div continuous_snd.continuousAt (by norm_num)).mul
          (continuous_rawQKnot hS1 k).continuousAt).sub
          (continuous_rawLoanDeliv _ _ (continuous_rawD k)).continuousAt
      refine (ev_pos hcont ?_).mono fun _ h => sub_pos.mp h
      rw [hq0, rawLoanDeliv_eq, example_loanDeliv]
      have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; dsimp [z0]
      change 0 < 1 / (1 / 2) * (1 + (k.val : ℝ) / 2) - min (E0.d k) (S : ℝ)
      have hle : min (E0.d k) (S : ℝ) ≤ (k.val : ℝ) + 1 := min_le_left _ _
      linarith
  have ev_S_bor0 : ∀ᶠ z in nhds z0, rawLeverPayoff z ⟨S - 1, by omega⟩ 0 < (1 / z.2) * rawP hS1 z := by
    have hcont : ContinuousAt (fun w : EconData S × ℝ =>
        (1 / w.2) * rawP hS1 w - rawLeverPayoff w ⟨S - 1, by omega⟩ 0) z0 :=
      ((continuousAt_const.div continuous_snd.continuousAt (by norm_num)).mul
        (continuous_rawP hS1).continuousAt).sub
        (continuous_rawLeverPayoff _ _ continuous_const).continuousAt
    refine (ev_pos hcont ?_).mono fun _ h => sub_pos.mp h
    rw [hp0, rawLeverPayoff_eq, example_leverPayoff]
    have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, sub_zero, max_eq_left (by positivity)]; dsimp [z0]; linarith
  -- Combine all strict inequalities into one radius δ₁ > 0
  have ev_all := ev_x.and (ev_p_pos.and (ev_q_pos.and (ev_q_mono.and (ev_n0_pos.and
    (ev_store0_pos.and (ev_lender_pos.and (ev_0_d.and (ev_0_lend.and (ev_0_bor0.and
    (ev_0_bor.and (ev_l_d.and (ev_l_R.and (ev_l_lend.and (ev_l_bor0.and (ev_l_bor.and
    (ev_S_d.and (ev_S_lend.and ev_S_bor0)))))))))))))))))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp ev_all
  -- Step 2: Pick η = min (δ₁ / 2) (1 / 4) and apply continuity of budgetRes at x_lo and x_hi
  let η : ℝ := min (δ₁ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_lt_δ₁ : η < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  let x_lo : ℝ := 1 / 2 - η
  let x_hi : ℝ := 1 / 2 + η
  have hx_lo_pos : 0 < x_lo := by dsimp [x_lo]; linarith
  have hx_hi_pos : 0 < x_hi := by dsimp [x_hi]; linarith
  have hres_lo0 : rawBudgetRes hS1 (E0.data, x_lo) < 0 := by
    rw [rawBudgetRes_eq]; exact (example_budgetRes_sign hS hx_lo_pos).1 (by dsimp [x_lo]; linarith)
  have hres_hi0 : 0 < rawBudgetRes hS1 (E0.data, x_hi) := by
    rw [rawBudgetRes_eq]; exact (example_budgetRes_sign hS hx_hi_pos).2 (by dsimp [x_hi]; linarith)
  have hq_lo_ne : ∀ k : Fin S, rawQKnot hS1 (E0.data, x_lo) k ≠ 0 := fun k => by
    rw [rawQKnot_eq, example_priceQ_d]; positivity
  have hq_hi_ne : ∀ k : Fin S, rawQKnot hS1 (E0.data, x_hi) k ≠ 0 := fun k => by
    rw [rawQKnot_eq, example_priceQ_d]; positivity
  have hcont_lo : ContinuousAt (fun d : EconData S => rawBudgetRes hS1 (d, x_lo)) E0.data :=
    ContinuousAt.comp (f := fun d : EconData S => (d, x_lo)) (g := rawBudgetRes hS1)
      (continuousAt_rawBudgetRes hS1 hq_lo_ne) (continuousAt_id.prodMk continuousAt_const)
  have hcont_hi : ContinuousAt (fun d : EconData S => rawBudgetRes hS1 (d, x_hi)) E0.data :=
    ContinuousAt.comp (f := fun d : EconData S => (d, x_hi)) (g := rawBudgetRes hS1)
      (continuousAt_rawBudgetRes hS1 hq_hi_ne) (continuousAt_id.prodMk continuousAt_const)
  have ev_res : ∀ᶠ d in nhds E0.data,
      rawBudgetRes hS1 (d, x_lo) < 0 ∧ 0 < rawBudgetRes hS1 (d, x_hi) :=
    (hcont_lo.eventually (isOpen_Iio.mem_nhds hres_lo0)).and
      (hcont_hi.eventually (isOpen_Ioi.mem_nhds hres_hi0))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp ev_res
  -- Step 3: For any economy E' within δ = min δ₁ δ₂, solve budgetRes E' x = 0 by IVT
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun E' hclose => ?_⟩
  have hdist1 : dist E'.data E0.data < δ₁ :=
    lt_of_lt_of_le (dist_data_lt_of_closeEcon (lt_min hδ₁_pos hδ₂_pos) hclose) (min_le_left _ _)
  have hdist2 : dist E'.data E0.data < δ₂ :=
    lt_of_lt_of_le (dist_data_lt_of_closeEcon (lt_min hδ₁_pos hδ₂_pos) hclose) (min_le_right _ _)
  have hsign := hδ₂ hdist2
  have hcont_x : ContinuousOn (fun x : ℝ => budgetRes E' hS1 x) (Set.Icc x_lo x_hi) := by
    intro x hx
    have hx_dist : dist (E'.data, x) z0 < δ₁ := by
      refine max_lt hdist1 ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hη_lt_δ₁]
    have hq_ne : ∀ k : Fin S, rawQKnot hS1 (E'.data, x) k ≠ 0 :=
      fun k => ((hδ₁ hx_dist).2.2.1 k).ne'
    have hcx : ContinuousAt (fun y : ℝ => rawBudgetRes hS1 (E'.data, y)) x :=
      ContinuousAt.comp (f := fun y : ℝ => (E'.data, y)) (g := rawBudgetRes hS1)
        (continuousAt_rawBudgetRes hS1 hq_ne) (continuousAt_const.prodMk continuousAt_id)
    have hcx' : ContinuousAt (fun y : ℝ => budgetRes E' hS1 y) x := by
      simpa only [rawBudgetRes_eq] using hcx
    exact hcx'.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (budgetRes E' hS1 x_lo) (budgetRes E' hS1 x_hi) := by
    rw [← rawBudgetRes_eq, ← rawBudgetRes_eq]; exact ⟨hsign.1.le, hsign.2.le⟩
  obtain ⟨x, hx_mem, hx_res⟩ :=
    intermediate_value_Icc (show x_lo ≤ x_hi by dsimp [x_lo, x_hi]; linarith) hcont_x h0_mem
  have hz_dist : dist (E'.data, x) z0 < δ₁ := by
    refine max_lt hdist1 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx_mem.1, hx_mem.2, hη_lt_δ₁]
  obtain ⟨hx_b, hp_pos, hq_pos, hq_mono, hn0_pos, hstore0_pos, hlender_pos,
    h0_d, h0_lend, h0_bor0, h0_bor, hl_d, hl_R, hl_lend, hl_bor0, hl_bor,
    hS_d, hS_lend, hS_bor0⟩ := hδ₁ hz_dist
  -- Feed the verified conditions into `equilibrium_of_conditions`
  refine equilibrium_of_conditions E' hS x hx_b.1 hx_b.2
    (by rwa [← rawP_eq])
    (fun k => by rw [← rawQKnot_eq]; exact hq_pos k)
    (fun i j hij _ => by rw [← rawQKnot_eq, ← rawQKnot_eq]; exact hq_mono i j hij)
    (by rwa [← rawN0Amt_eq])
    (by rw [← rawStore0Amt_eq]; exact hstore0_pos.le)
    (fun l hl1 hl2 => by rw [← rawLenderAmt_eq]; exact hlender_pos l hl1 hl2)
    hx_res
    (by rw [← rawExpD_eq, ← rawP_eq]; exact h0_d.le)
    (fun k => by
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk, priceQ_d0]; unfold loanDeliv
        have hmin : ∀ s : Fin S, min (E'.d ⟨0, by omega⟩) (E'.d s) = E'.d ⟨0, by omega⟩ :=
          fun s => min_eq_left (E'.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
        simp_rw [hmin, ← Finset.sum_mul, E'.b_sum_one, one_mul]; exact le_rfl
      · rw [← rawLoanDeliv_eq, ← rawQKnot_eq]; exact (h0_lend k (by omega)).le)
    (by rw [← rawLeverPayoff_eq, ← rawP_eq]; exact h0_bor0.le)
    (fun k => by
      by_cases hktop : k.val = S - 1
      · have hk : k = ⟨S - 1, by omega⟩ := Fin.ext hktop
        rw [hk, priceQ_ge_dtop E' hS1 x _ le_rfl, sub_self]
        unfold leverPayoff
        refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
        have hs : E'.d s ≤ E'.d ⟨S - 1, by omega⟩ :=
          E'.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [max_eq_right (by linarith), mul_zero]
      · rw [← rawLeverPayoff_eq, ← rawP_eq, ← rawQKnot_eq]; exact (h0_bor k (by omega)).le)
    (fun l hl1 hl2 => by
      rw [← rawExpD_eq, ← rawLoanDeliv_eq, ← rawQKnot_eq, ← rawP_eq]; exact (hl_d l hl1 hl2).le)
    (fun l hl1 hl2 => by
      rw [← rawLoanDeliv_eq, ← rawQKnot_eq]; exact (hl_R l hl1 hl2).le)
    (fun l k hl1 hl2 => by
      by_cases hkl : k = l
      · subst hkl
        rw [div_mul_cancel₀ _ (by rw [← rawQKnot_eq]; exact (hq_pos k).ne')]
      · rw [← rawLoanDeliv_eq, ← rawQKnot_eq, ← rawQKnot_eq]
        exact (hl_lend l k hl1 hl2 hkl).le)
    (fun l hl1 hl2 => by
      rw [← rawLeverPayoff_eq, ← rawLoanDeliv_eq, ← rawQKnot_eq, ← rawP_eq]
      exact (hl_bor0 l hl1 hl2).le)
    (fun l k hl1 hl2 => by
      by_cases hktop : k.val = S - 1
      · have hk : k = ⟨S - 1, by omega⟩ := Fin.ext hktop
        rw [hk, priceQ_ge_dtop E' hS1 x _ le_rfl, sub_self, mul_zero]
        unfold leverPayoff
        refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
        have hs : E'.d s ≤ E'.d ⟨S - 1, by omega⟩ :=
          E'.d_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [max_eq_right (by linarith), mul_zero]
      · rw [← rawLeverPayoff_eq, ← rawLoanDeliv_eq, ← rawQKnot_eq, ← rawP_eq, ← rawQKnot_eq]
        exact (hl_bor l k hl1 hl2 (by omega)).le)
    (by rw [← rawExpD_eq, ← rawP_eq]; exact hS_d.le)
    (fun k => by rw [← rawLoanDeliv_eq, ← rawQKnot_eq]; exact (hS_lend k).le)
    (by rw [← rawLeverPayoff_eq, ← rawP_eq]; exact hS_bor0.le)

/-- In the example economy with equilibrium prices at `x = 1/2`, every optimal portfolio
of a lender type `l ∈ {1, ..., S - 2}` lends zero on every positive promise `j > 0`
other than its own loan `d_l = l + 1`. -/
theorem example_lender_unique_loan {S : ℕ} (hS : 2 ≤ S) (l : Fin S)
    (hl1 : 1 ≤ l.val) (hl2 : l.val ≤ S - 2) (y : Portfolio)
    (hy : y.optimal (exampleEcon S hS)
      (priceP (exampleEcon S hS) (by omega) (1 / 2))
      (fun j => priceQ (exampleEcon S hS) (by omega) (1 / 2) j.val) l)
    (j : Promise) (hj_pos : 0 < j.val) (hj_ne : j.val ≠ (exampleEcon S hS).d l) :
    y.lend j = 0 := by
  let E := exampleEcon S hS
  have hS1 : 1 ≤ S := by omega
  let p := priceP E hS1 (1 / 2)
  let q : Promise → ℝ := fun k => priceQ E hS1 (1 / 2) k.val
  let R := ((l.val : ℝ) + 1) / (1 + (l.val : ℝ) / 2)
  have hden : (0 : ℝ) < 1 + (l.val : ℝ) / 2 := by positivity
  have hR_ge_one : 1 ≤ R := by
    dsimp [R]; rw [one_le_div hden]; linarith
  have hR_nonneg : 0 ≤ R := by linarith
  have hR_gt_one : 1 < R := by
    dsimp [R]; rw [one_lt_div hden]
    have : (1 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hl1
    linarith
  have hp_val : p = 1 + ((S : ℝ) - 1) / 2 := by dsimp [p]; rw [example_priceP]; ring
  have hq_d : q (promiseOf E l) = 1 + (l.val : ℝ) / 2 := by
    dsimp [q, promiseOf]; rw [example_priceQ_d]; ring
  have hl_le : (l.val : ℝ) ≤ (S : ℝ) - 2 := by exact_mod_cast hl2
  -- Strict inequality for lending on every `k > 0` with `k ≠ d_l`
  have hstrict_lend : ∀ k : Promise, 0 < k.val → k.val ≠ E.d l →
      loanDeliv E l k.val < R * q k := by
    intro k hk_pos hk_ne
    rw [example_loanDeliv]
    change min k.val ((l.val : ℝ) + 1) < R * priceQ E hS1 (1 / 2) k.val
    by_cases h1 : k.val ≤ 1
    · rw [example_priceQ_of_le hS (1 / 2) k.val h1]
      have hmin : min k.val ((l.val : ℝ) + 1) = k.val :=
        min_eq_left (by linarith [show (0 : ℝ) ≤ (l.val : ℝ) by positivity])
      rw [hmin]; nlinarith
    · push Not at h1
      by_cases htop : k.val ≤ (S : ℝ)
      · rw [example_priceQ_mid hS (1 / 2) k.val h1.le htop]
        dsimp [R]; rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · change k.val < (l.val : ℝ) + 1 at hlt
          rw [min_eq_left hlt.le]; nlinarith
        · change (l.val : ℝ) + 1 < k.val at hgt
          rw [min_eq_right hgt.le]; nlinarith
      · push Not at htop
        rw [priceQ_ge_dtop E hS1 (1 / 2) k.val (by
          change ((S - 1 : ℕ) : ℝ) + 1 ≤ k.val
          have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          linarith)]
        rw [example_priceP]
        have hmin : min k.val ((l.val : ℝ) + 1) = (l.val : ℝ) + 1 :=
          min_eq_right (by linarith)
        rw [hmin]; dsimp [R]; rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
        nlinarith
  have hle_lend : ∀ k : Promise, loanDeliv E l k.val ≤ R * q k := fun k => by
    by_cases hk0 : k.val = 0
    · have hq0 : q k = 0 := by
        dsimp [q]; rw [example_priceQ_of_le hS (1 / 2) k.val (by linarith)]; exact hk0
      rw [example_loanDeliv, hk0, hq0, min_eq_left (by positivity), mul_zero]
    · by_cases hkl : k.val = E.d l
      · have hq_eq : q k = 1 + (l.val : ℝ) / 2 := by
          dsimp [q]; rw [hkl, example_priceQ_d]; ring
        rw [example_loanDeliv, hkl, hq_eq]
        change min ((l.val : ℝ) + 1) ((l.val : ℝ) + 1) ≤ R * (1 + (l.val : ℝ) / 2)
        rw [min_self]; dsimp [R]; field_simp [hden.ne']; exact le_rfl
      · exact (hstrict_lend k (lt_of_le_of_ne k.property (Ne.symm hk0)) hkl).le
  have hR_d : expD E l ≤ R * p := by
    rw [example_expD, hp_val]; dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ hden]; nlinarith
  have hR_bor : ∀ k : Promise, leverPayoff E l k.val ≤ R * (p - q k) := by
    intro k
    rw [example_leverPayoff, hp_val]
    by_cases h1 : k.val ≤ 1
    · change max (((l.val : ℝ) + 1) - k.val) 0 ≤ R * ((1 + ((S : ℝ) - 1) / 2) - priceQ E hS1 (1 / 2) k.val)
      rw [example_priceQ_of_le hS (1 / 2) k.val h1, max_eq_left (by linarith [show (0 : ℝ) ≤ (l.val : ℝ) by positivity])]
      dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hdiff : ((l.val : ℝ) + 1) * (1 + ((S : ℝ) - 1) / 2 - k.val) -
          ((l.val : ℝ) + 1 - k.val) * (1 + (l.val : ℝ) / 2) =
          (((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) + 1) / 2 +
            (1 - k.val) * ((l.val : ℝ) / 2) := by ring
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (l.val : ℝ) + 1 by positivity)
                            (show (0 : ℝ) ≤ (S : ℝ) - 1 - ((l.val : ℝ) + 1) by linarith),
                 mul_nonneg (show (0 : ℝ) ≤ 1 - k.val by linarith)
                            (show (0 : ℝ) ≤ (l.val : ℝ) / 2 by positivity)]
    · push Not at h1
      by_cases htop : k.val ≤ (S : ℝ)
      · change max (((l.val : ℝ) + 1) - k.val) 0 ≤ R * ((1 + ((S : ℝ) - 1) / 2) - priceQ E hS1 (1 / 2) k.val)
        rw [example_priceQ_mid hS (1 / 2) k.val h1.le htop]
        by_cases hkl : k.val ≤ (l.val : ℝ) + 1
        · rw [max_eq_left (by linarith)]
          dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ hden]
          have hdiff : ((l.val : ℝ) + 1) * (1 + ((S : ℝ) - 1) / 2 - (1 + (k.val - 1) * (1 / 2))) -
              ((l.val : ℝ) + 1 - k.val) * (1 + (l.val : ℝ) / 2) =
              (((l.val : ℝ) + 1) * ((S : ℝ) - 1 - ((l.val : ℝ) + 1)) + k.val) / 2 := by ring
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ (l.val : ℝ) + 1 by positivity)
                                (show (0 : ℝ) ≤ (S : ℝ) - 1 - ((l.val : ℝ) + 1) by linarith)]
        · rw [max_eq_right (by linarith)]
          exact mul_nonneg hR_nonneg (by linarith)
      · push Not at htop
        change max (((l.val : ℝ) + 1) - k.val) 0 ≤ R * ((1 + ((S : ℝ) - 1) / 2) - priceQ E hS1 (1 / 2) k.val)
        rw [priceQ_ge_dtop E hS1 (1 / 2) k.val (by
          change ((S - 1 : ℕ) : ℝ) + 1 ≤ k.val
          have hcast : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          linarith), example_priceP]
        rw [max_eq_right (by linarith)]; linarith
  -- Construct a feasible portfolio putting all wealth in loan `d_l`
  have hw_nonneg : 0 ≤ wealth E p l := by
    unfold wealth
    have : 0 ≤ p := by rw [hp_val]; linarith [show (2 : ℝ) ≤ S by exact_mod_cast hS]
    nlinarith [E.w0_nonneg l, E.eY_nonneg l]
  let xstar : Portfolio :=
    { c0 := 0, c0_nonneg := le_rfl
      store := 0, store_nonneg := le_rfl
      yUnlev := 0, yUnlev_nonneg := le_rfl
      lend := Finsupp.single (promiseOf E l) (wealth E p l / (1 + (l.val : ℝ) / 2))
      lend_nonneg := fun k => by
        by_cases hk : promiseOf E l = k
        · rw [← hk, Finsupp.single_eq_same]; positivity
        · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]
      borrow := 0, borrow_nonneg := fun _ => le_rfl }
  have hxstar_feas : xstar.feasible E p q l := by
    unfold Portfolio.feasible Portfolio.cost
    simp only [xstar, Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
    rw [Finsupp.sum_single_index (by ring), hq_d]
    have : (1 + (l.val : ℝ) / 2) * (wealth E p l / (1 + (l.val : ℝ) / 2)) = wealth E p l :=
      mul_div_cancel₀ _ hden.ne'
    exact this.le
  have hxstar_util : xstar.utility E l = R * wealth E p l := by
    unfold Portfolio.utility
    simp only [xstar, Finsupp.sum_zero_index, mul_zero, add_zero, zero_add]
    rw [Finsupp.sum_single_index (by ring)]
    change loanDeliv E l (E.d l) * (wealth E p l / (1 + (l.val : ℝ) / 2)) = R * wealth E p l
    rw [example_loanDeliv_self]; dsimp [R]; ring
  have hge : R * wealth E p l ≤ y.utility E l := by
    rw [← hxstar_util]; exact hy.2 xstar hxstar_feas
  -- Suppose for contradiction that `y.lend j > 0`
  by_contra hne
  have hj_pos_amt : 0 < y.lend j := lt_of_le_of_ne (y.lend_nonneg j) (Ne.symm hne)
  have hstrict_j : loanDeliv E l j.val * y.lend j < R * (q j * y.lend j) := by
    have := mul_lt_mul_of_pos_right (hstrict_lend j hj_pos hj_ne) hj_pos_amt
    linarith
  have h_lend_lt : y.lend.sum (fun k a => loanDeliv E l k.val * a) <
      R * y.lend.sum (fun k a => q k * a) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    have hj_mem : j ∈ y.lend.support := Finsupp.mem_support_iff.mpr hne
    exact Finset.sum_lt_sum (fun k _ => by
      have := mul_le_mul_of_nonneg_right (hle_lend k) (y.lend_nonneg k); linarith)
      ⟨j, hj_mem, hstrict_j⟩
  have h_util_lt : y.utility E l < R * y.cost p q := by
    unfold Portfolio.utility Portfolio.cost
    have h1 : y.c0 ≤ R * y.c0 := by nlinarith [y.c0_nonneg]
    have h2 : y.store ≤ R * y.store := by nlinarith [y.store_nonneg]
    have h3 : expD E l * y.yUnlev ≤ R * (p * y.yUnlev) := by
      have := mul_le_mul_of_nonneg_right hR_d y.yUnlev_nonneg; linarith
    have h5 : y.borrow.sum (fun k a => leverPayoff E l k.val * a) ≤
        R * y.borrow.sum (fun k a => (p - q k) * a) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_right (hR_bor k) (y.borrow_nonneg k); linarith
    linarith
  have hcost_le : R * y.cost p q ≤ R * wealth E p l :=
    mul_le_mul_of_nonneg_left hy.1 hR_nonneg
  linarith

#print axioms example_equilibrium
#print axioms example_lender_unique_loan
#print axioms main_theorem

end GeanakoplosCollateralRates
