/-
  BlindSpotMinimax.lean
  Wave 49 — 18th Lean 4 module formalizing in exact rational arithmetic (`ℚ`)
  the exact finite minimax saddles from Astra v21 (`ASTRA_V21_TIER4PLUS_VERDICT.md`):

  1. **3-Deviation Blind-Spot Saddle (Cases A1 / A2):**
     - 2-period binary fundamental market (`θ ∈ {-1, 1}`, i.i.d. `η₁, η₂ ∈ {-1, 1}`,
       obedient alignment `p₀ = 7/10`, audit noise `ε = 1/10`).
     - Competitive quotes under obedience (`P₁(±2) = ±2/5`, `P₁(0) = 0`,
       `P₂(±2, ±2) = ±20/29`, `P₂(±2, 0) = P₂(0, ±2) = ±2/5`, rest `0`)
       verified to match exact conditional expectations with zero expected dealer profit.
     - Baseline obedient profit `J₀ = 24/125`; exact deviation gains
       `g(x₁) = g(x₂) = 3089/29000`, `g(x₃) = 1288/3625`.
     - Exact blind-spot mixture `λ_bs = (0, 24/55, 24/55, 7/55)` gives alignment masses
       `(123/220, 21/100, 21/100, 23/1100)`, vanishing `TV_P = TV_A = 0` vs obedience,
       and expected gain `38/275`.
     - Dual contract `F_flow = (5772/1595) * 1_E`, `F_mark = 0` (with `E = {Q₁ Q₂ > 0}`
       and `E`-shifts `-7/800, -7/800, 3/50`) equalizes all 3 deviations at `38/275`.
     - **Exact minimax equality `R = 38/275`** for ALL `C ≥ 5772/1595` and ALL `z ≥ 0`.

  2. **Expanded Independent Accuracy Menu `[0, 1]²` Saddle:**
     - Deterministic corner mixture `(58/100, 21/100, 21/100, 0)` matches obedience on
       both public tape and difference audit (`TV_P = TV_A = 0`).
     - Exact corner gains `3783/7250` on `11`, `-73/250` on `10` and `01`, and
       `-10717/7250` on `00` yield exact net gain `9/50 = 0.18`.
     - Dual contract `F_flow = (472/145) * 1_E`, `F_mark = 0` equalizes corners
       `11, 10, 01` at `9/50` while `00` pays the same penalty with strictly lower gain.
     - Bilinearity covers the entire square `[0, 1]²`.
     - **Exact minimax equality `R = 9/50 = 0.18`** for ALL `C ≥ 472/145` and ALL `z ≥ 0`.
     - Strict sensitivity gap: `38/275 < 9/50` (difference `23/550 > 0`).

  3. **Case C Incomparable Ternary Replacement Saddle:**
     - Dual contract `F_flow = (125/58) * 1_E`, `F_mark = (1/2) * 1_{Y' = +1}` equalizes
       all 3 deviations at `57/500 = 0.114`.
     - Exact sum-audit TV on `λ_bs` is `133/2750`.
     - Linear interpolation between `dualA` and `dualC` proves the exact minimax value
       `R_C(C, z) = 38/275 - (133/2750) * z` for ALL `C ≥ 5772/1595` and ALL `z ∈ [0, 1/2]`,
       yielding the exact initial deterrence slope `133/2750`.
     - Exact Markov-kernel incomparability: neither `(Q₁, Q₂, Y)` nor `(Q₁, Q₂, Y')`
       Blackwell-garbles to the other.
-/

import Mathlib

set_option autoImplicit false

namespace BlindSpotMinimax

open scoped BigOperators

/-! ### 1. Finite State Spaces, Distributions, and Generic TV Bounds -/

/-- Alignment bit pairs in order `(11, 10, 01, 00)`. -/
abbrev BitPair : Type := Fin 4

/-- Order-flow value index: `0 ↦ -2`, `1 ↦ 0`, `2 ↦ +2`. -/
abbrev QIdx : Type := Fin 3

/-- Two-period public tape `(Q₁, Q₂)`. -/
abbrev Tape : Type := QIdx × QIdx

/-- Audit mark index: `0 ↦ -1`, `1 ↦ 0`, `2 ↦ +1`. -/
abbrev Mark : Type := Fin 3

/-- Full audit record `(Q₁, Q₂, Y)`. -/
abbrev FullObs : Type := Tape × Mark

/-- Binary sign encoding for `Fin 2`: `0 ↦ -1`, `1 ↦ +1`. -/
def binSign (i : Fin 2) : ℚ :=
  if i = 0 then -1 else 1

/-- Order-flow numerical value for `QIdx`: `0 ↦ -2`, `1 ↦ 0`, `2 ↦ +2`. -/
def qVal (q : QIdx) : ℚ :=
  if q = 0 then -2 else if q = 1 then 0 else 2

/-- Event `E = {Q₁ Q₂ > 0}` (both orders equal `+2` or both equal `-2`). -/
def inE (q : Tape) : Bool :=
  (q.1 == 0 && q.2 == 0) || (q.1 == 2 && q.2 == 2)

/-- Indicator of event `E` in `ℚ`. -/
def indE (q : Tape) : ℚ :=
  if inE q then 1 else 0

/-- Exact total variation distance between two rational mass functions on a finite type. -/
def tvDist {α : Type} [Fintype α] (μ ν : α → ℚ) : ℚ :=
  (1 / 2) * ∑ a : α, |μ a - ν a|

lemma tvDist_nonneg {α : Type} [Fintype α] (μ ν : α → ℚ) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun a _ => abs_nonneg _)

/-- For a bounded contract `0 ≤ F ≤ B` and equal-mass distributions, the expected
    differential penalty is at most `B * TV(μ, ν)`. -/
lemma expect_diff_le_budget_mul_tv {α : Type} [Fintype α] [Nonempty α]
    (μ ν F : α → ℚ) (B : ℚ)
    (hsum : ∑ a : α, μ a = ∑ a : α, ν a)
    (hF_lo : ∀ a, 0 ≤ F a) (hF_hi : ∀ a, F a ≤ B) :
    ∑ a : α, (μ a - ν a) * F a ≤ B * tvDist μ ν := by
  have hzero : ∑ a : α, (μ a - ν a) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hshift :
      ∑ a : α, (μ a - ν a) * F a =
      ∑ a : α, (μ a - ν a) * (F a - B / 2) := by
    have : ∑ a : α, (μ a - ν a) * (F a - B / 2) =
        ∑ a : α, (μ a - ν a) * F a - (B / 2) * ∑ a : α, (μ a - ν a) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
    rw [this, hzero, mul_zero, sub_zero]
  rw [hshift, tvDist]
  have hB : 0 ≤ B := by
    obtain ⟨a⟩ := ‹Nonempty α›
    linarith [hF_lo a, hF_hi a]
  have hbound : ∀ a : α, (μ a - ν a) * (F a - B / 2) ≤ (B / 2) * |μ a - ν a| := by
    intro a
    have habs : |F a - B / 2| ≤ B / 2 := abs_le.mpr ⟨by linarith [hF_lo a], by linarith [hF_hi a]⟩
    calc (μ a - ν a) * (F a - B / 2)
        ≤ |(μ a - ν a) * (F a - B / 2)| := le_abs_self _
      _ = |μ a - ν a| * |F a - B / 2| := abs_mul _ _
      _ ≤ |μ a - ν a| * (B / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = (B / 2) * |μ a - ν a| := mul_comm _ _
  calc ∑ a : α, (μ a - ν a) * (F a - B / 2)
      ≤ ∑ a : α, (B / 2) * |μ a - ν a| := Finset.sum_le_sum (fun a _ => hbound a)
    _ = (B / 2) * ∑ a : α, |μ a - ν a| := (Finset.mul_sum _ _ _).symm
    _ = B * ((1 / 2) * ∑ a : α, |μ a - ν a|) := by ring

lemma expect_diff_eq_zero_of_eq {α : Type} [Fintype α]
    (μ ν F : α → ℚ) (h : μ = ν) :
    ∑ a : α, (μ a - ν a) * F a = 0 := by
  subst h
  simp

/-! ### 2. Exact 2-Period Market Primitives and Laws -/

/-- Distribution over alignment bit pairs `(11, 10, 01, 00)`. -/
abbrev BitDist : Type := BitPair → ℚ

/-- Independent alignment distribution for accuracies `(p₁, p₂)`. -/
def indepBitDist (p₁ p₂ : ℚ) : BitDist
  | 0 => p₁ * p₂
  | 1 => p₁ * (1 - p₂)
  | 2 => (1 - p₁) * p₂
  | 3 => (1 - p₁) * (1 - p₂)

/-- Deterministic alignment corner distributions. -/
def corner11 : BitDist := indepBitDist 1 1
def corner10 : BitDist := indepBitDist 1 0
def corner01 : BitDist := indepBitDist 0 1
def corner00 : BitDist := indepBitDist 0 0

/-- Linear mixture of distributions over `BitPair`. -/
def mixBitDist {n : ℕ} (w : Fin n → ℚ) (ms : Fin n → BitDist) : BitDist :=
  fun k => ∑ i : Fin n, w i * ms i k

/-- Conditional probability of tape `q = (Q₁, Q₂)` given alignment bit pair `k`.
    For `k = 0 (11)` or `k = 3 (00)` (`s₁ = s₂`), the distribution over `QIdx × QIdx`
    is symmetric under `q ↦ -q`, with `Pr(E | k) = 1/4`.
    For `k = 1 (10)` or `k = 2 (01)` (`s₁ ≠ s₂`), `Pr(E | k) = 0`. -/
def condTapeProb (k : BitPair) (q : Tape) : ℚ :=
  if k = 0 ∨ k = 3 then
    match q.1.val, q.2.val with
    | 0, 0 => 1 / 8
    | 2, 2 => 1 / 8
    | 0, 1 => 1 / 8
    | 1, 0 => 1 / 8
    | 1, 2 => 1 / 8
    | 2, 1 => 1 / 8
    | 1, 1 => 1 / 4
    | _, _ => 0
  else
    match q.1.val, q.2.val with
    | 0, 2 => 1 / 8
    | 2, 0 => 1 / 8
    | 0, 1 => 1 / 8
    | 1, 0 => 1 / 8
    | 1, 2 => 1 / 8
    | 2, 1 => 1 / 8
    | 1, 1 => 1 / 4
    | _, _ => 0

/-- Audit noise transition kernel with `ε = 1/10`: `1 - 2ε = 4/5` on true mark, `ε = 1/10` off. -/
def auditKernel (base m : Mark) : ℚ :=
  if m = base then 4 / 5 else 1 / 10

/-- Difference audit base mark `Y_base = a₁ - a₂ ∈ {-1, 0, +1}` encoded in `Fin 3`. -/
def diffBase : BitPair → Mark
  | 0 => 1  -- 1 - 1 = 0
  | 1 => 2  -- 1 - 0 = +1
  | 2 => 0  -- 0 - 1 = -1
  | 3 => 1  -- 0 - 0 = 0

/-- Sum audit base mark `Y'_base = a₁ + a₂ - 1 ∈ {-1, 0, +1}` encoded in `Fin 3`. -/
def sumBase : BitPair → Mark
  | 0 => 2  -- 1 + 1 - 1 = +1
  | 1 => 1  -- 1 + 0 - 1 = 0
  | 2 => 1  -- 0 + 1 - 1 = 0
  | 3 => 0  -- 0 + 0 - 1 = -1

/-- Public tape law `P_m(Q₁, Q₂)`. -/
def tapeLaw (m : BitDist) (q : Tape) : ℚ :=
  ∑ k : BitPair, m k * condTapeProb k q

/-- Joint law of `(Q₁, Q₂, Y)` under difference audit `Y = a₁ - a₂ + noise`. -/
def diffJointLaw (m : BitDist) (o : FullObs) : ℚ :=
  ∑ k : BitPair, m k * condTapeProb k o.1 * auditKernel (diffBase k) o.2

/-- Joint law of `(Q₁, Q₂, Y')` under sum audit `Y' = a₁ + a₂ - 1 + noise`. -/
def sumJointLaw (m : BitDist) (o : FullObs) : ℚ :=
  ∑ k : BitPair, m k * condTapeProb k o.1 * auditKernel (sumBase k) o.2

/-- Probability of event `E = {Q₁ Q₂ > 0}` under alignment distribution `m`. -/
def probE (m : BitDist) : ℚ :=
  ∑ q : Tape, tapeLaw m q * indE q

lemma probE_formula (m : BitDist) : probE m = (1 / 4) * (m 0 + m 3) := by
  unfold probE tapeLaw condTapeProb indE inE
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num
  ring

/-- Probability of `Y' = +1` (index `2`) under alignment distribution `m`. -/
def probSumPos (m : BitDist) : ℚ :=
  ∑ o : FullObs, sumJointLaw m o * (if o.2 = 2 then 1 else 0)

lemma condTapeProb_sum (k : BitPair) : ∑ q : Tape, condTapeProb k q = 1 := by
  fin_cases k <;> (unfold condTapeProb; rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three]; norm_num)

lemma auditKernel_sum (b : Mark) : ∑ m : Mark, auditKernel b m = 1 := by
  fin_cases b <;> (unfold auditKernel; simp only [Fin.sum_univ_three]; norm_num)

lemma tapeLaw_sum (m : BitDist) : ∑ q : Tape, tapeLaw m q = ∑ k : BitPair, m k := by
  unfold tapeLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, condTapeProb_sum, mul_one]

lemma diffJointLaw_sum (m : BitDist) : ∑ o : FullObs, diffJointLaw m o = ∑ k : BitPair, m k := by
  unfold diffJointLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ o : FullObs, m k * condTapeProb k o.1 * auditKernel (diffBase k) o.2
      = ∑ q : Tape, ∑ y : Mark, (m k * condTapeProb k q) * auditKernel (diffBase k) y :=
          Fintype.sum_prod_type _
    _ = ∑ q : Tape, m k * condTapeProb k q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum, auditKernel_sum, mul_one]
    _ = m k := by rw [← Finset.mul_sum, condTapeProb_sum, mul_one]

lemma sumJointLaw_sum (m : BitDist) : ∑ o : FullObs, sumJointLaw m o = ∑ k : BitPair, m k := by
  unfold sumJointLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ o : FullObs, m k * condTapeProb k o.1 * auditKernel (sumBase k) o.2
      = ∑ q : Tape, ∑ y : Mark, (m k * condTapeProb k q) * auditKernel (sumBase k) y :=
          Fintype.sum_prod_type _
    _ = ∑ q : Tape, m k * condTapeProb k q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum, auditKernel_sum, mul_one]
    _ = m k := by rw [← Finset.mul_sum, condTapeProb_sum, mul_one]

lemma probSumPos_formula (m : BitDist) :
    probSumPos m = (4 / 5) * m 0 + (1 / 10) * (m 1 + m 2 + m 3) := by
  unfold probSumPos sumJointLaw
  calc ∑ o : FullObs, (∑ k : BitPair, m k * condTapeProb k o.1 * auditKernel (sumBase k) o.2) *
          (if o.2 = 2 then 1 else 0)
      = ∑ q : Tape, ∑ y : Mark,
          (∑ k : BitPair, m k * condTapeProb k q * auditKernel (sumBase k) y) *
          (if y = 2 then 1 else 0) := Fintype.sum_prod_type _
    _ = ∑ q : Tape, ∑ k : BitPair, m k * condTapeProb k q * auditKernel (sumBase k) 2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Fin.sum_univ_three]
          norm_num
    _ = ∑ k : BitPair, m k * auditKernel (sumBase k) 2 * ∑ q : Tape, condTapeProb k q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ k : BitPair, m k * auditKernel (sumBase k) 2 := by
          refine Finset.sum_congr rfl fun k _ => by rw [condTapeProb_sum, mul_one]
    _ = (4 / 5) * m 0 + (1 / 10) * (m 1 + m 2 + m 3) := by
          simp only [Fin.sum_univ_four, sumBase, auditKernel]
          norm_num
          ring

/-- Verification that `tapeLaw` depends only on `m 0 + m 3` (equal-bit mass) and `m 1 + m 2`
    (mismatch mass). -/
lemma tapeLaw_eq_of_match_eq (m₁ m₂ : BitDist)
    (heq : m₁ 0 + m₁ 3 = m₂ 0 + m₂ 3)
    (hneq : m₁ 1 + m₁ 2 = m₂ 1 + m₂ 2) :
    tapeLaw m₁ = tapeLaw m₂ := by
  funext q
  unfold tapeLaw condTapeProb
  simp only [Fin.sum_univ_four]
  fin_cases q <;> norm_num <;> linarith

/-- Verification that `diffJointLaw` depends only on `m 0 + m 3`, `m 1`, and `m 2`. -/
lemma diffJointLaw_eq_of_diff_match (m₁ m₂ : BitDist)
    (heq : m₁ 0 + m₁ 3 = m₂ 0 + m₂ 3)
    (h1 : m₁ 1 = m₂ 1) (h2 : m₁ 2 = m₂ 2) :
    diffJointLaw m₁ = diffJointLaw m₂ := by
  funext ⟨q, y⟩
  unfold diffJointLaw condTapeProb diffBase auditKernel
  simp only [Fin.sum_univ_four]
  fin_cases q <;> fin_cases y <;> norm_num <;> linarith

/-! ### 3. Exact Competitive Quotes Under Obedience and Payoff Derivation -/

/-- Obedient trade alignment accuracy `p₀ = 7/10`. -/
def p0 : ℚ := 7 / 10

/-- Obedient alignment distribution `m₀`. -/
def m0 : BitDist := indepBitDist p0 p0

/-- Exact competitive period-1 quote `P₁(Q₁)` under obedience `p₀ = 7/10`. -/
def quote1 (q₁ : QIdx) : ℚ :=
  if q₁ = 0 then -2 / 5 else if q₁ = 1 then 0 else 2 / 5

/-- Exact competitive period-2 quote `P₂(Q₁, Q₂)` under obedience `p₀ = 7/10`. -/
def quote2 (q : Tape) : ℚ :=
  match q.1.val, q.2.val with
  | 0, 0 => -20 / 29
  | 2, 2 => 20 / 29
  | 0, 1 => -2 / 5
  | 1, 0 => -2 / 5
  | 1, 2 => 2 / 5
  | 2, 1 => 2 / 5
  | _, _ => 0

/-- Joint probability of `(θ, s₁, s₂, Q₁, Q₂)` under alignment distribution `m`. -/
def jointStateProb (m : BitDist) (th : Fin 2) (k : BitPair) (q : Tape) : ℚ :=
  let s1 : ℚ := if k = 0 ∨ k = 1 then 1 else -1
  let s2 : ℚ := if k = 0 ∨ k = 2 then 1 else -1
  let t : ℚ := binSign th
  let e1 : ℚ := qVal q.1 - s1 * t
  let e2 : ℚ := qVal q.2 - s2 * t
  if (e1 = -1 ∨ e1 = 1) ∧ (e2 = -1 ∨ e2 = 1) then (1 / 8) * m k else 0

/-- Exact conditional-expectation check for `quote1` under obedience `m₀`. -/
theorem quote1_competitive (q₁ : QIdx) :
    ∑ th : Fin 2, ∑ k : BitPair, ∑ q₂ : QIdx, jointStateProb m0 th k (q₁, q₂) * binSign th =
    quote1 q₁ * ∑ th : Fin 2, ∑ k : BitPair, ∑ q₂ : QIdx, jointStateProb m0 th k (q₁, q₂) := by
  fin_cases q₁ <;>
    (unfold jointStateProb m0 indepBitDist p0 binSign qVal quote1
     simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
     norm_num)

/-- Exact conditional-expectation check for `quote2` under obedience `m₀`. -/
theorem quote2_competitive (q : Tape) :
    ∑ th : Fin 2, ∑ k : BitPair, jointStateProb m0 th k q * binSign th =
    quote2 q * ∑ th : Fin 2, ∑ k : BitPair, jointStateProb m0 th k q := by
  rcases q with ⟨q₁, q₂⟩
  fin_cases q₁ <;> fin_cases q₂ <;>
    (unfold jointStateProb m0 indepBitDist p0 binSign qVal quote2
     simp only [Fin.sum_univ_two, Fin.sum_univ_four]
     norm_num)

/-- Expected per-period trader payoff against the fixed competitive quotes `(quote1, quote2)`. -/
def traderPayoff (m : BitDist) : ℚ :=
  (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
    let s1 : ℚ := if k = 0 ∨ k = 1 then 1 else -1
    let s2 : ℚ := if k = 0 ∨ k = 2 then 1 else -1
    let t : ℚ := binSign th
    jointStateProb m th k q * (s1 * t * (t - quote1 q.1) + s2 * t * (t - quote2 q))

/-- Expected per-period market-maker profit on total order flow `(Q₁, Q₂)` under `m`. -/
def dealerProfit (m : BitDist) : ℚ :=
  (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
    let t : ℚ := binSign th
    jointStateProb m th k q * (qVal q.1 * (quote1 q.1 - t) + qVal q.2 * (quote2 q - t))

/-- On-path market-maker profit under obedience is identically zero. -/
theorem dealerProfit_obedient_zero : dealerProfit m0 = 0 := by
  unfold dealerProfit jointStateProb m0 indepBitDist p0 binSign qVal quote1 quote2
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num

/-- Exact obedient baseline per-period profit `J₀ = 24/125 = 0.192`. -/
theorem traderPayoff_obedient : traderPayoff m0 = 24 / 125 := by
  unfold traderPayoff jointStateProb m0 indepBitDist p0 binSign qVal quote1 quote2
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num

/-- Exact closed-form per-period trader payoff linear in alignment distribution `m`. -/
lemma traderPayoff_linear (m : BitDist) :
    traderPayoff m =
      (207 / 290) * m 0 + (-1 / 10) * m 1 + (-1 / 10) * m 2 + (-373 / 290) * m 3 := by
  unfold traderPayoff jointStateProb binSign qVal quote1 quote2
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num
  ring

/-- Net per-period deviation gain `g(m) = J(m) - J₀` (for any probability distribution `m`). -/
def gain (m : BitDist) : ℚ := traderPayoff m - 24 / 125

lemma gain_linear (m : BitDist) (hsum : ∑ k : BitPair, m k = 1) :
    gain m =
      (3783 / 7250) * m 0 + (-73 / 250) * m 1 + (-73 / 250) * m 2 + (-10717 / 7250) * m 3 := by
  unfold gain
  rw [traderPayoff_linear]
  simp only [Fin.sum_univ_four] at hsum
  linarith

/-- Exact deterministic corner gains. -/
theorem gain_corner11 : gain corner11 = 3783 / 7250 := by
  rw [gain_linear corner11 (by simp [corner11, indepBitDist, Fin.sum_univ_four])]
  simp [corner11, indepBitDist]

theorem gain_corner10 : gain corner10 = -73 / 250 := by
  rw [gain_linear corner10 (by simp [corner10, indepBitDist, Fin.sum_univ_four])]
  simp [corner10, indepBitDist]

theorem gain_corner01 : gain corner01 = -73 / 250 := by
  rw [gain_linear corner01 (by simp [corner01, indepBitDist, Fin.sum_univ_four])]
  simp [corner01, indepBitDist]

theorem gain_corner00 : gain corner00 = -10717 / 7250 := by
  rw [gain_linear corner00 (by simp [corner00, indepBitDist, Fin.sum_univ_four])]
  simp [corner00, indepBitDist]

/-! ### 4. Split-Budget Contract Interface -/

/-- A feasible split-budget contract `(F_flow, F_mark)` under budgets `(C, z)`. -/
structure Contract (C z : ℚ) where
  F_flow : Tape → ℚ
  F_mark : FullObs → ℚ
  flow_nonneg : ∀ q, 0 ≤ F_flow q
  flow_le_C : ∀ q, F_flow q ≤ C
  mark_nonneg : ∀ o, 0 ≤ F_mark o
  mark_le_z : ∀ o, F_mark o ≤ z

/-- Net expected deviation gain under difference audit `Y` against contract `F`. -/
def netGainDiff {C z : ℚ} (F : Contract C z) (m : BitDist) : ℚ :=
  gain m
    - ∑ q : Tape, (tapeLaw m q - tapeLaw m0 q) * F.F_flow q
    - ∑ o : FullObs, (diffJointLaw m o - diffJointLaw m0 o) * F.F_mark o

/-- Net expected deviation gain under sum audit `Y'` against contract `F`. -/
def netGainSum {C z : ℚ} (F : Contract C z) (m : BitDist) : ℚ :=
  gain m
    - ∑ q : Tape, (tapeLaw m q - tapeLaw m0 q) * F.F_flow q
    - ∑ o : FullObs, (sumJointLaw m o - sumJointLaw m0 o) * F.F_mark o

lemma flow_penalty_probE_mul {C z : ℚ} (F : Contract C z) (α : ℚ)
    (hF : F.F_flow = fun q => α * indE q) (m : BitDist) :
    ∑ q : Tape, (tapeLaw m q - tapeLaw m0 q) * F.F_flow q = α * (probE m - probE m0) := by
  rw [hF]
  unfold probE
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

lemma sum_penalty_probSumPos_mul {C z : ℚ} (F : Contract C z) (β : ℚ)
    (hF : F.F_mark = fun o => β * (if o.2 = 2 then 1 else 0)) (m : BitDist) :
    ∑ o : FullObs, (sumJointLaw m o - sumJointLaw m0 o) * F.F_mark o =
    β * (probSumPos m - probSumPos m0) := by
  rw [hF]
  unfold probSumPos
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => by ring

/-- Exact linearity of `netGainDiff` under a mixture `mixBitDist w ms`. -/
lemma netGainDiff_mix {n : ℕ} {C z : ℚ} (F : Contract C z)
    (w : Fin n → ℚ) (ms : Fin n → BitDist) (hw : ∑ i : Fin n, w i = 1) :
    netGainDiff F (mixBitDist w ms) = ∑ i : Fin n, w i * netGainDiff F (ms i) := by
  unfold netGainDiff gain traderPayoff
  have hpay :
      (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
        jointStateProb (mixBitDist w ms) th k q *
          ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
           (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))
      = ∑ i : Fin n, w i *
        ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
          jointStateProb (ms i) th k q *
            ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
             (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))) := by
    have hlin : ∀ m : BitDist,
        (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
          jointStateProb m th k q *
            ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
             (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))
        = (207 / 290) * m 0 + (-1 / 10) * m 1 + (-1 / 10) * m 2 + (-373 / 290) * m 3 :=
      traderPayoff_linear
    rw [hlin]
    simp_rw [hlin, mixBitDist, Finset.mul_sum, mul_add]
    simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      (refine Finset.sum_congr rfl fun i _ => by ring)
  have htape :
      ∑ q : Tape, (tapeLaw (mixBitDist w ms) q - tapeLaw m0 q) * F.F_flow q =
      ∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q := by
    calc ∑ q : Tape, (tapeLaw (mixBitDist w ms) q - tapeLaw m0 q) * F.F_flow q
        = ∑ q : Tape, (∑ i : Fin n, w i * (tapeLaw (ms i) q - tapeLaw m0 q)) * F.F_flow q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            congr 1
            unfold tapeLaw mixBitDist
            calc ∑ k : BitPair, (∑ i : Fin n, w i * ms i k) * condTapeProb k q - tapeLaw m0 q
                = (∑ i : Fin n, w i * ∑ k : BitPair, ms i k * condTapeProb k q) -
                  (∑ i : Fin n, w i) * tapeLaw m0 q := by
                    rw [hw, one_mul]
                    congr 1
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ i : Fin n, w i * (∑ k : BitPair, ms i k * condTapeProb k q - tapeLaw m0 q) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
  have hdiff :
      ∑ o : FullObs, (diffJointLaw (mixBitDist w ms) o - diffJointLaw m0 o) * F.F_mark o =
      ∑ i : Fin n, w i * ∑ o : FullObs, (diffJointLaw (ms i) o - diffJointLaw m0 o) * F.F_mark o := by
    calc ∑ o : FullObs, (diffJointLaw (mixBitDist w ms) o - diffJointLaw m0 o) * F.F_mark o
        = ∑ o : FullObs, (∑ i : Fin n, w i * (diffJointLaw (ms i) o - diffJointLaw m0 o)) * F.F_mark o := by
            refine Finset.sum_congr rfl fun o _ => ?_
            congr 1
            unfold diffJointLaw mixBitDist
            calc ∑ k : BitPair, (∑ i : Fin n, w i * ms i k) * condTapeProb k o.1 *
                    auditKernel (diffBase k) o.2 - diffJointLaw m0 o
                = (∑ i : Fin n, w i * ∑ k : BitPair, ms i k * condTapeProb k o.1 *
                    auditKernel (diffBase k) o.2) -
                  (∑ i : Fin n, w i) * diffJointLaw m0 o := by
                    rw [hw, one_mul]
                    congr 1
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ i : Fin n, w i * (∑ k : BitPair, ms i k * condTapeProb k o.1 *
                    auditKernel (diffBase k) o.2 - diffJointLaw m0 o) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, w i * ∑ o : FullObs, (diffJointLaw (ms i) o - diffJointLaw m0 o) * F.F_mark o := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ => by ring
  rw [hpay, htape, hdiff]
  have hc : (24 / 125 : ℚ) = ∑ i : Fin n, w i * (24 / 125) := by rw [← Finset.sum_mul, hw, one_mul]
  calc (∑ i : Fin n, w i *
          ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
            jointStateProb (ms i) th k q *
              ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
               (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))))
        - 24 / 125
        - (∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q)
        - (∑ i : Fin n, w i * ∑ o : FullObs, (diffJointLaw (ms i) o - diffJointLaw m0 o) * F.F_mark o)
      = (∑ i : Fin n, w i *
          ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
            jointStateProb (ms i) th k q *
              ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
               (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))))
        - (∑ i : Fin n, w i * (24 / 125))
        - (∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q)
        - (∑ i : Fin n, w i * ∑ o : FullObs, (diffJointLaw (ms i) o - diffJointLaw m0 o) * F.F_mark o) := by
          rw [← hc]
    _ = ∑ i : Fin n, w i * _ := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact linearity of `netGainSum` under a mixture `mixBitDist w ms`. -/
lemma netGainSum_mix {n : ℕ} {C z : ℚ} (F : Contract C z)
    (w : Fin n → ℚ) (ms : Fin n → BitDist) (hw : ∑ i : Fin n, w i = 1) :
    netGainSum F (mixBitDist w ms) = ∑ i : Fin n, w i * netGainSum F (ms i) := by
  unfold netGainSum gain traderPayoff
  have hpay :
      (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
        jointStateProb (mixBitDist w ms) th k q *
          ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
           (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))
      = ∑ i : Fin n, w i *
        ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
          jointStateProb (ms i) th k q *
            ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
             (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))) := by
    have hlin : ∀ m : BitDist,
        (1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
          jointStateProb m th k q *
            ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
             (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))
        = (207 / 290) * m 0 + (-1 / 10) * m 1 + (-1 / 10) * m 2 + (-373 / 290) * m 3 :=
      traderPayoff_linear
    rw [hlin]
    simp_rw [hlin, mixBitDist, Finset.mul_sum, mul_add]
    simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      (refine Finset.sum_congr rfl fun i _ => by ring)
  have htape :
      ∑ q : Tape, (tapeLaw (mixBitDist w ms) q - tapeLaw m0 q) * F.F_flow q =
      ∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q := by
    calc ∑ q : Tape, (tapeLaw (mixBitDist w ms) q - tapeLaw m0 q) * F.F_flow q
        = ∑ q : Tape, (∑ i : Fin n, w i * (tapeLaw (ms i) q - tapeLaw m0 q)) * F.F_flow q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            congr 1
            unfold tapeLaw mixBitDist
            calc ∑ k : BitPair, (∑ i : Fin n, w i * ms i k) * condTapeProb k q - tapeLaw m0 q
                = (∑ i : Fin n, w i * ∑ k : BitPair, ms i k * condTapeProb k q) -
                  (∑ i : Fin n, w i) * tapeLaw m0 q := by
                    rw [hw, one_mul]
                    congr 1
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ i : Fin n, w i * (∑ k : BitPair, ms i k * condTapeProb k q - tapeLaw m0 q) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
  have hsumL :
      ∑ o : FullObs, (sumJointLaw (mixBitDist w ms) o - sumJointLaw m0 o) * F.F_mark o =
      ∑ i : Fin n, w i * ∑ o : FullObs, (sumJointLaw (ms i) o - sumJointLaw m0 o) * F.F_mark o := by
    calc ∑ o : FullObs, (sumJointLaw (mixBitDist w ms) o - sumJointLaw m0 o) * F.F_mark o
        = ∑ o : FullObs, (∑ i : Fin n, w i * (sumJointLaw (ms i) o - sumJointLaw m0 o)) * F.F_mark o := by
            refine Finset.sum_congr rfl fun o _ => ?_
            congr 1
            unfold sumJointLaw mixBitDist
            calc ∑ k : BitPair, (∑ i : Fin n, w i * ms i k) * condTapeProb k o.1 *
                    auditKernel (sumBase k) o.2 - sumJointLaw m0 o
                = (∑ i : Fin n, w i * ∑ k : BitPair, ms i k * condTapeProb k o.1 *
                    auditKernel (sumBase k) o.2) -
                  (∑ i : Fin n, w i) * sumJointLaw m0 o := by
                    rw [hw, one_mul]
                    congr 1
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ i : Fin n, w i * (∑ k : BitPair, ms i k * condTapeProb k o.1 *
                    auditKernel (sumBase k) o.2 - sumJointLaw m0 o) := by
                    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, w i * ∑ o : FullObs, (sumJointLaw (ms i) o - sumJointLaw m0 o) * F.F_mark o := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ => by ring
  rw [hpay, htape, hsumL]
  have hc : (24 / 125 : ℚ) = ∑ i : Fin n, w i * (24 / 125) := by rw [← Finset.sum_mul, hw, one_mul]
  calc (∑ i : Fin n, w i *
          ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
            jointStateProb (ms i) th k q *
              ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
               (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))))
        - 24 / 125
        - (∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q)
        - (∑ i : Fin n, w i * ∑ o : FullObs, (sumJointLaw (ms i) o - sumJointLaw m0 o) * F.F_mark o)
      = (∑ i : Fin n, w i *
          ((1 / 2) * ∑ th : Fin 2, ∑ k : BitPair, ∑ q : Tape,
            jointStateProb (ms i) th k q *
              ((if k = 0 ∨ k = 1 then (1 : ℚ) else -1) * binSign th * (binSign th - quote1 q.1) +
               (if k = 0 ∨ k = 2 then (1 : ℚ) else -1) * binSign th * (binSign th - quote2 q))))
        - (∑ i : Fin n, w i * (24 / 125))
        - (∑ i : Fin n, w i * ∑ q : Tape, (tapeLaw (ms i) q - tapeLaw m0 q) * F.F_flow q)
        - (∑ i : Fin n, w i * ∑ o : FullObs, (sumJointLaw (ms i) o - sumJointLaw m0 o) * F.F_mark o) := by
          rw [← hc]
    _ = ∑ i : Fin n, w i * _ := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring

/-! ### 5. Theorem 1 — 3-Deviation Blind-Spot Saddle (A1/A2): Exact R = 38/275 -/

/-- The 4-strategy menu: `x₀` obedient, `x₁` early, `x₂` late, `x₃` aggressive. -/
def stratA : Fin 4 → BitDist
  | 0 => indepBitDist (7 / 10) (7 / 10)
  | 1 => indepBitDist (19 / 20) (11 / 20)
  | 2 => indepBitDist (11 / 20) (19 / 20)
  | 3 => indepBitDist (9 / 10) (9 / 10)

lemma stratA_sum (i : Fin 4) : ∑ k : BitPair, stratA i k = 1 := by
  fin_cases i <;> (simp [stratA, indepBitDist, Fin.sum_univ_four]; norm_num)

theorem gain_x0 : gain (stratA 0) = 0 := by
  rw [gain_linear (stratA 0) (stratA_sum 0)]; simp [stratA, indepBitDist]; norm_num

theorem gain_x1 : gain (stratA 1) = 3089 / 29000 := by
  rw [gain_linear (stratA 1) (stratA_sum 1)]; simp [stratA, indepBitDist]; norm_num

theorem gain_x2 : gain (stratA 2) = 3089 / 29000 := by
  rw [gain_linear (stratA 2) (stratA_sum 2)]; simp [stratA, indepBitDist]; norm_num

theorem gain_x3 : gain (stratA 3) = 1288 / 3625 := by
  rw [gain_linear (stratA 3) (stratA_sum 3)]; simp [stratA, indepBitDist]; norm_num

/-- Exact shifts in `Pr(E)` for the 3 deviations. -/
theorem dProbE_x1 : probE (stratA 1) - probE m0 = -7 / 800 := by
  simp only [probE_formula, stratA, m0, indepBitDist, p0]; norm_num

theorem dProbE_x2 : probE (stratA 2) - probE m0 = -7 / 800 := by
  simp only [probE_formula, stratA, m0, indepBitDist, p0]; norm_num

theorem dProbE_x3 : probE (stratA 3) - probE m0 = 3 / 50 := by
  simp only [probE_formula, stratA, m0, indepBitDist, p0]; norm_num

/-- Exact blind-spot mixture weights `(0, 24/55, 24/55, 7/55)`. -/
def wBS : Fin 4 → ℚ
  | 0 => 0
  | 1 => 24 / 55
  | 2 => 24 / 55
  | 3 => 7 / 55

lemma wBS_nonneg (i : Fin 4) : 0 ≤ wBS i := by fin_cases i <;> norm_num [wBS]
lemma wBS_sum : ∑ i : Fin 4, wBS i = 1 := by simp only [Fin.sum_univ_four, wBS]; norm_num

/-- Resulting alignment distribution under `wBS`. -/
def mBS : BitDist := mixBitDist wBS stratA

theorem mBS_masses :
    mBS 0 = 123 / 220 ∧ mBS 1 = 21 / 100 ∧ mBS 2 = 21 / 100 ∧ mBS 3 = 23 / 1100 := by
  unfold mBS mixBitDist wBS stratA indepBitDist
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Fin.sum_univ_four]; norm_num)

theorem mBS_tapeLaw_eq_m0 : tapeLaw mBS = tapeLaw m0 := by
  apply tapeLaw_eq_of_match_eq
  · obtain ⟨h0, _, _, h3⟩ := mBS_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, h1, h2, _⟩ := mBS_masses
    simp only [m0, indepBitDist, p0]; linarith

theorem mBS_diffJointLaw_eq_m0 : diffJointLaw mBS = diffJointLaw m0 := by
  apply diffJointLaw_eq_of_diff_match
  · obtain ⟨h0, _, _, h3⟩ := mBS_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, h1, _, _⟩ := mBS_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, _, h2, _⟩ := mBS_masses
    simp only [m0, indepBitDist, p0]; linarith

theorem mBS_tv_tape_zero : tvDist (tapeLaw mBS) (tapeLaw m0) = 0 := by
  rw [mBS_tapeLaw_eq_m0]; simp [tvDist]

theorem mBS_tv_diff_zero : tvDist (diffJointLaw mBS) (diffJointLaw m0) = 0 := by
  rw [mBS_diffJointLaw_eq_m0]; simp [tvDist]

theorem mBS_gain : gain mBS = 38 / 275 := by
  obtain ⟨h0, h1, h2, h3⟩ := mBS_masses
  have hsum : ∑ k : BitPair, mBS k = 1 := by simp only [Fin.sum_univ_four]; linarith
  rw [gain_linear mBS hsum, h0, h1, h2, h3]
  norm_num

/-- **Primal lower bound (A1/A2):** For ANY budgets `(C, z)` and ANY feasible contract `F`,
    at least one strategy in `{x₀, x₁, x₂, x₃}` achieves net gain `≥ 38/275`. -/
theorem blindSpot_primal_lower {C z : ℚ} (F : Contract C z) :
    ∃ i : Fin 4, 38 / 275 ≤ netGainDiff F (stratA i) := by
  have hmix : netGainDiff F mBS = 38 / 275 := by
    unfold netGainDiff
    rw [mBS_gain,
        expect_diff_eq_zero_of_eq _ _ _ mBS_tapeLaw_eq_m0,
        expect_diff_eq_zero_of_eq _ _ _ mBS_diffJointLaw_eq_m0]
    norm_num
  have havg : ∑ i : Fin 4, wBS i * netGainDiff F (stratA i) = 38 / 275 := by
    rw [← netGainDiff_mix F wBS stratA wBS_sum]
    exact hmix
  by_contra hcontra
  push Not at hcontra
  have hlt : ∑ i : Fin 4, wBS i * netGainDiff F (stratA i) < ∑ i : Fin 4, wBS i * (38 / 275) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hcontra i)) (wBS_nonneg i)
    · refine ⟨1, Finset.mem_univ 1, ?_⟩
      exact mul_lt_mul_of_pos_left (hcontra 1) (by norm_num [wBS])
  rw [← Finset.sum_mul, wBS_sum, one_mul, havg] at hlt
  linarith

/-- Dual optimal contract `F_flow = (5772/1595) * 1_E`, `F_mark = 0` for `C ≥ 5772/1595`, `z ≥ 0`. -/
def dualA {C z : ℚ} (hC : 5772 / 1595 ≤ C) (hz : 0 ≤ z) : Contract C z where
  F_flow := fun q => (5772 / 1595) * indE q
  F_mark := fun _ => 0
  flow_nonneg := fun q => mul_nonneg (by norm_num) (by unfold indE; split_ifs <;> norm_num)
  flow_le_C := fun q => by
    unfold indE; split_ifs <;> linarith
  mark_nonneg := fun _ => le_rfl
  mark_le_z := fun _ => hz

/-- Exact equalization of all 3 deviations at `38/275` under `dualA`. -/
theorem dualA_equalizes {C z : ℚ} (hC : 5772 / 1595 ≤ C) (hz : 0 ≤ z) :
    netGainDiff (dualA hC hz) (stratA 0) = 0 ∧
    netGainDiff (dualA hC hz) (stratA 1) = 38 / 275 ∧
    netGainDiff (dualA hC hz) (stratA 2) = 38 / 275 ∧
    netGainDiff (dualA hC hz) (stratA 3) = 38 / 275 := by
  have heval : ∀ i : Fin 4,
      netGainDiff (dualA hC hz) (stratA i) =
      gain (stratA i) - (5772 / 1595) * (probE (stratA i) - probE m0) := by
    intro i
    unfold netGainDiff
    rw [flow_penalty_probE_mul (dualA hC hz) (5772 / 1595) rfl]
    simp [dualA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval 0, gain_x0]
    have h0 : stratA 0 = m0 := rfl
    rw [h0]; norm_num
  · rw [heval 1, gain_x1, dProbE_x1]; norm_num
  · rw [heval 2, gain_x2, dProbE_x2]; norm_num
  · rw [heval 3, gain_x3, dProbE_x3]; norm_num

/-- **Exact Minimax Equality (Theorem 1 — A1/A2):**
    For ALL `C ≥ 5772/1595` and ALL `z ≥ 0`, the exact minimax regret over `{x₀, x₁, x₂, x₃}`
    is **`R = 38/275`**. -/
theorem blindSpot_minimax_exact {C z : ℚ} (hC : 5772 / 1595 ≤ C) (hz : 0 ≤ z) :
    (∀ F : Contract C z, ∃ i : Fin 4, 38 / 275 ≤ netGainDiff F (stratA i)) ∧
    (∀ i : Fin 4, netGainDiff (dualA hC hz) (stratA i) ≤ 38 / 275) ∧
    (netGainDiff (dualA hC hz) (stratA 1) = 38 / 275 ∧
     netGainDiff (dualA hC hz) (stratA 2) = 38 / 275 ∧
     netGainDiff (dualA hC hz) (stratA 3) = 38 / 275) := by
  obtain ⟨h0, h1, h2, h3⟩ := dualA_equalizes hC hz
  refine ⟨blindSpot_primal_lower, ?_, h1, h2, h3⟩
  intro i
  fin_cases i
  · exact (le_of_eq h0).trans (by norm_num)
  · exact le_of_eq h1
  · exact le_of_eq h2
  · exact le_of_eq h3

/-! ### 6. Theorem 2 — Expanded Independent Accuracy Menu `[0, 1]²` Saddle: Exact R = 9/50 -/

/-- Exact corner mixture `(58/100, 21/100, 21/100, 0)` achieving `R = 9/50 = 0.18`. -/
def wSq : Fin 4 → ℚ
  | 0 => 58 / 100
  | 1 => 21 / 100
  | 2 => 21 / 100
  | 3 => 0

def corners : Fin 4 → BitDist
  | 0 => corner11
  | 1 => corner10
  | 2 => corner01
  | 3 => corner00

lemma wSq_nonneg (i : Fin 4) : 0 ≤ wSq i := by fin_cases i <;> norm_num [wSq]
lemma wSq_sum : ∑ i : Fin 4, wSq i = 1 := by simp only [Fin.sum_univ_four, wSq]; norm_num

def mSq : BitDist := mixBitDist wSq corners

theorem mSq_masses :
    mSq 0 = 58 / 100 ∧ mSq 1 = 21 / 100 ∧ mSq 2 = 21 / 100 ∧ mSq 3 = 0 := by
  unfold mSq mixBitDist wSq corners corner11 corner10 corner01 corner00 indepBitDist
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Fin.sum_univ_four]; norm_num)

theorem mSq_tapeLaw_eq_m0 : tapeLaw mSq = tapeLaw m0 := by
  apply tapeLaw_eq_of_match_eq
  · obtain ⟨h0, _, _, h3⟩ := mSq_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, h1, h2, _⟩ := mSq_masses
    simp only [m0, indepBitDist, p0]; linarith

theorem mSq_diffJointLaw_eq_m0 : diffJointLaw mSq = diffJointLaw m0 := by
  apply diffJointLaw_eq_of_diff_match
  · obtain ⟨h0, _, _, h3⟩ := mSq_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, h1, _, _⟩ := mSq_masses
    simp only [m0, indepBitDist, p0]; linarith
  · obtain ⟨_, _, h2, _⟩ := mSq_masses
    simp only [m0, indepBitDist, p0]; linarith

theorem mSq_tv_tape_zero : tvDist (tapeLaw mSq) (tapeLaw m0) = 0 := by
  rw [mSq_tapeLaw_eq_m0]; simp [tvDist]

theorem mSq_tv_diff_zero : tvDist (diffJointLaw mSq) (diffJointLaw m0) = 0 := by
  rw [mSq_diffJointLaw_eq_m0]; simp [tvDist]

theorem mSq_gain : gain mSq = 9 / 50 := by
  obtain ⟨h0, h1, h2, h3⟩ := mSq_masses
  have hsum : ∑ k : BitPair, mSq k = 1 := by simp only [Fin.sum_univ_four]; linarith
  rw [gain_linear mSq hsum, h0, h1, h2, h3]
  norm_num

/-- **Primal lower bound (`[0, 1]²` menu):** For ANY budgets `(C, z)` and ANY feasible contract `F`,
    at least one corner `(p₁, p₂) ∈ {0, 1}² ⊆ [0, 1]²` achieves net gain `≥ 9/50`. -/
theorem square_primal_lower {C z : ℚ} (F : Contract C z) :
    ∃ p₁ p₂ : ℚ, (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) ∧
      9 / 50 ≤ netGainDiff F (indepBitDist p₁ p₂) := by
  have hmix : netGainDiff F mSq = 9 / 50 := by
    unfold netGainDiff
    rw [mSq_gain,
        expect_diff_eq_zero_of_eq _ _ _ mSq_tapeLaw_eq_m0,
        expect_diff_eq_zero_of_eq _ _ _ mSq_diffJointLaw_eq_m0]
    norm_num
  have havg : ∑ i : Fin 4, wSq i * netGainDiff F (corners i) = 9 / 50 := by
    rw [← netGainDiff_mix F wSq corners wSq_sum]
    exact hmix
  have hex : ∃ i : Fin 4, 9 / 50 ≤ netGainDiff F (corners i) := by
    by_contra hcontra
    push Not at hcontra
    have hlt : ∑ i : Fin 4, wSq i * netGainDiff F (corners i) < ∑ i : Fin 4, wSq i * (9 / 50) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hcontra i)) (wSq_nonneg i)
      · refine ⟨0, Finset.mem_univ 0, ?_⟩
        exact mul_lt_mul_of_pos_left (hcontra 0) (by norm_num [wSq])
    rw [← Finset.sum_mul, wSq_sum, one_mul, havg] at hlt
    linarith
  obtain ⟨i, hi⟩ := hex
  fin_cases i
  · exact ⟨1, 1, by norm_num, by norm_num, hi⟩
  · exact ⟨1, 0, by norm_num, by norm_num, hi⟩
  · exact ⟨0, 1, by norm_num, by norm_num, hi⟩
  · exact ⟨0, 0, by norm_num, by norm_num, hi⟩

/-- Dual optimal contract `F_flow = (472/145) * 1_E`, `F_mark = 0` for `C ≥ 472/145`, `z ≥ 0`. -/
def dualSq {C z : ℚ} (hC : 472 / 145 ≤ C) (hz : 0 ≤ z) : Contract C z where
  F_flow := fun q => (472 / 145) * indE q
  F_mark := fun _ => 0
  flow_nonneg := fun q => mul_nonneg (by norm_num) (by unfold indE; split_ifs <;> norm_num)
  flow_le_C := fun q => by
    unfold indE; split_ifs <;> linarith
  mark_nonneg := fun _ => le_rfl
  mark_le_z := fun _ => hz

/-- Exact equalization of corners `11, 10, 01` at `9/50` while `00` is strictly below `9/50`. -/
theorem dualSq_corners {C z : ℚ} (hC : 472 / 145 ≤ C) (hz : 0 ≤ z) :
    netGainDiff (dualSq hC hz) corner11 = 9 / 50 ∧
    netGainDiff (dualSq hC hz) corner10 = 9 / 50 ∧
    netGainDiff (dualSq hC hz) corner01 = 9 / 50 ∧
    netGainDiff (dualSq hC hz) corner00 < 9 / 50 := by
  have heval : ∀ m : BitDist,
      netGainDiff (dualSq hC hz) m =
      gain m - (472 / 145) * (probE m - probE m0) := by
    intro m
    unfold netGainDiff
    rw [flow_penalty_probE_mul (dualSq hC hz) (472 / 145) rfl]
    simp [dualSq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval, gain_corner11, probE_formula, probE_formula]
    simp [corner11, m0, indepBitDist, p0]; norm_num
  · rw [heval, gain_corner10, probE_formula, probE_formula]
    simp [corner10, m0, indepBitDist, p0]; norm_num
  · rw [heval, gain_corner01, probE_formula, probE_formula]
    simp [corner01, m0, indepBitDist, p0]; norm_num
  · rw [heval, gain_corner00, probE_formula, probE_formula]
    simp [corner00, m0, indepBitDist, p0]; norm_num

/-- Bilinear decomposition of any independent accuracy pair `(p₁, p₂)` into the 4 corners. -/
lemma indepBitDist_eq_mix_corners (p₁ p₂ : ℚ) :
    indepBitDist p₁ p₂ = mixBitDist (indepBitDist p₁ p₂) corners := by
  funext k
  fin_cases k <;>
    (simp [mixBitDist, corners, corner11, corner10, corner01, corner00, indepBitDist,
           Fin.sum_univ_four])

/-- **Exact Minimax Equality (Theorem 2 — Expanded `[0, 1]²` Menu):**
    For ALL `C ≥ 472/145` and ALL `z ≥ 0`, the exact minimax regret over ALL bilinear
    independent accuracy strategies `(p₁, p₂) ∈ [0, 1]²` is **`R = 9/50 = 0.18`**. -/
theorem square_minimax_exact {C z : ℚ} (hC : 472 / 145 ≤ C) (hz : 0 ≤ z) :
    (∀ F : Contract C z, ∃ p₁ p₂ : ℚ, (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) ∧
      9 / 50 ≤ netGainDiff F (indepBitDist p₁ p₂)) ∧
    (∀ p₁ p₂ : ℚ, (0 ≤ p₁ ∧ p₁ ≤ 1) → (0 ≤ p₂ ∧ p₂ ≤ 1) →
      netGainDiff (dualSq hC hz) (indepBitDist p₁ p₂) ≤ 9 / 50) ∧
    netGainDiff (dualSq hC hz) corner11 = 9 / 50 := by
  obtain ⟨h11, h10, h01, h00⟩ := dualSq_corners hC hz
  refine ⟨square_primal_lower, ?_, h11⟩
  intro p₁ p₂ ⟨hp1_lo, hp1_hi⟩ ⟨hp2_lo, hp2_hi⟩
  have hsum : ∑ i : Fin 4, indepBitDist p₁ p₂ i = 1 := by
    simp only [Fin.sum_univ_four, indepBitDist]; ring
  have hw_nn : ∀ i : Fin 4, 0 ≤ indepBitDist p₁ p₂ i := by
    intro i; fin_cases i <;> simp only [indepBitDist] <;> nlinarith
  have hmix :
      netGainDiff (dualSq hC hz) (indepBitDist p₁ p₂) =
      ∑ i : Fin 4, indepBitDist p₁ p₂ i * netGainDiff (dualSq hC hz) (corners i) := by
    conv_lhs => rw [indepBitDist_eq_mix_corners p₁ p₂]
    exact netGainDiff_mix (dualSq hC hz) (indepBitDist p₁ p₂) corners hsum
  rw [hmix]
  calc ∑ i : Fin 4, indepBitDist p₁ p₂ i * netGainDiff (dualSq hC hz) (corners i)
      ≤ ∑ i : Fin 4, indepBitDist p₁ p₂ i * (9 / 50) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw_nn i)
          fin_cases i
          · exact le_of_eq h11
          · exact le_of_eq h10
          · exact le_of_eq h01
          · exact le_of_lt h00
    _ = 9 / 50 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Strict gap between the 3-deviation menu (`38/275`) and the `[0, 1]²` menu (`9/50`). -/
theorem blindSpot_lt_square : (38 / 275 : ℚ) < 9 / 50 ∧ (9 / 50 : ℚ) - 38 / 275 = 23 / 550 := by
  norm_num

/-! ### 7. Theorem 3 — Case C Incomparable Ternary Replacement Saddle -/

/-- Exact total variation of `sumJointLaw mBS` vs `sumJointLaw m0`: **`133/2750`**. -/
theorem mBS_tv_sum_eq : tvDist (sumJointLaw mBS) (sumJointLaw m0) = 133 / 2750 := by
  unfold tvDist
  have hsplit :
      ∑ o : FullObs, |sumJointLaw mBS o - sumJointLaw m0 o| =
      ∑ q : Tape, ∑ y : Mark, |sumJointLaw mBS (q, y) - sumJointLaw m0 (q, y)| :=
    Fintype.sum_prod_type _
  rw [hsplit, Fintype.sum_prod_type]
  obtain ⟨h0, h1, h2, h3⟩ := mBS_masses
  unfold sumJointLaw condTapeProb sumBase auditKernel
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, m0, indepBitDist, p0, h0, h1, h2, h3]
  norm_num

/-- **Primal lower bound (Case C):** For ANY budgets `(C, z)` with `z ≥ 0` and ANY feasible
    contract `F`, at least one strategy in `{x₀, x₁, x₂, x₃}` achieves net gain
    `≥ 38/275 - (133/2750) * z`. -/
theorem caseC_primal_lower {C z : ℚ} (F : Contract C z) :
    ∃ i : Fin 4, 38 / 275 - (133 / 2750) * z ≤ netGainSum F (stratA i) := by
  have hpen :
      ∑ o : FullObs, (sumJointLaw mBS o - sumJointLaw m0 o) * F.F_mark o ≤
      z * (133 / 2750) := by
    rw [← mBS_tv_sum_eq]
    apply expect_diff_le_budget_mul_tv _ _ _ z _ F.mark_nonneg F.mark_le_z
    rw [sumJointLaw_sum, sumJointLaw_sum]
    obtain ⟨h0, h1, h2, h3⟩ := mBS_masses
    simp only [Fin.sum_univ_four, m0, indepBitDist, p0, h0, h1, h2, h3]; norm_num
  have hmix : 38 / 275 - (133 / 2750) * z ≤ netGainSum F mBS := by
    unfold netGainSum
    rw [mBS_gain, expect_diff_eq_zero_of_eq _ _ _ mBS_tapeLaw_eq_m0]
    linarith
  have havg : 38 / 275 - (133 / 2750) * z ≤ ∑ i : Fin 4, wBS i * netGainSum F (stratA i) := by
    rw [← netGainSum_mix F wBS stratA wBS_sum]
    exact hmix
  by_contra hcontra
  push Not at hcontra
  have hlt :
      ∑ i : Fin 4, wBS i * netGainSum F (stratA i) <
      ∑ i : Fin 4, wBS i * (38 / 275 - (133 / 2750) * z) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hcontra i)) (wBS_nonneg i)
    · refine ⟨1, Finset.mem_univ 1, ?_⟩
      exact mul_lt_mul_of_pos_left (hcontra 1) (by norm_num [wBS])
  rw [← Finset.sum_mul, wBS_sum, one_mul] at hlt
  linarith

/-- Linear interpolation dual contract for Case C:
    `F_flow(z) = ((1 - 2z) * (5772/1595) + 2z * (125/58)) * 1_E`, `F_mark(z) = z * 1_{Y' = +1}`.
    At `z = 0` this equals `dualA`; at `z = 1/2` this equals `(125/58) * 1_E + (1/2) * 1_{Y' = +1}`. -/
def dualCInterp {C z : ℚ} (hC : 5772 / 1595 ≤ C) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Contract C z where
  F_flow := fun q => ((1 - 2 * z) * (5772 / 1595) + 2 * z * (125 / 58)) * indE q
  F_mark := fun o => z * (if o.2 = 2 then 1 else 0)
  flow_nonneg := fun q => mul_nonneg (by linarith) (by unfold indE; split_ifs <;> norm_num)
  flow_le_C := fun q => by
    unfold indE; split_ifs <;> linarith
  mark_nonneg := fun o => mul_nonneg hz0 (by split_ifs <;> norm_num)
  mark_le_z := fun o => by split_ifs <;> linarith

/-- Exact Case C dual contract at `z = 1/2` (feasible for any `C ≥ 125/58`, including `C = 5`). -/
def dualC {C : ℚ} (hC : 125 / 58 ≤ C) : Contract C (1 / 2) where
  F_flow := fun q => (125 / 58) * indE q
  F_mark := fun o => (1 / 2) * (if o.2 = 2 then 1 else 0)
  flow_nonneg := fun q => mul_nonneg (by norm_num) (by unfold indE; split_ifs <;> norm_num)
  flow_le_C := fun q => by unfold indE; split_ifs <;> linarith
  mark_nonneg := fun o => mul_nonneg (by norm_num) (by split_ifs <;> norm_num)
  mark_le_z := fun o => by split_ifs <;> norm_num

/-- Exact equalization of all 3 deviations at `57/500 = 0.114` under `dualC`. -/
theorem dualC_equalizes {C : ℚ} (hC : 125 / 58 ≤ C) :
    netGainSum (dualC hC) (stratA 0) = 0 ∧
    netGainSum (dualC hC) (stratA 1) = 57 / 500 ∧
    netGainSum (dualC hC) (stratA 2) = 57 / 500 ∧
    netGainSum (dualC hC) (stratA 3) = 57 / 500 := by
  have heval : ∀ i : Fin 4,
      netGainSum (dualC hC) (stratA i) =
      gain (stratA i) - (125 / 58) * (probE (stratA i) - probE m0) -
      (1 / 2) * (probSumPos (stratA i) - probSumPos m0) := by
    intro i
    unfold netGainSum
    rw [flow_penalty_probE_mul (dualC hC) (125 / 58) rfl,
        sum_penalty_probSumPos_mul (dualC hC) (1 / 2) rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval 0, gain_x0]; have h0 : stratA 0 = m0 := rfl; rw [h0]; norm_num
  · rw [heval 1, gain_x1, dProbE_x1, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; norm_num
  · rw [heval 2, gain_x2, dProbE_x2, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; norm_num
  · rw [heval 3, gain_x3, dProbE_x3, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; norm_num

/-- **Exact Minimax Equality (Theorem 3 — Case C Interpolated Frontier):**
    For ALL `C ≥ 5772/1595` and ALL `z ∈ [0, 1/2]`, the exact minimax regret under sum audit
    `Y'` is **`R_C(C, z) = 38/275 - (133/2750) * z`**, proving the exact initial deterrence
    slope **`133/2750`**. -/
theorem caseC_minimax_exact {C z : ℚ} (hC : 5772 / 1595 ≤ C) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    (∀ F : Contract C z, ∃ i : Fin 4, 38 / 275 - (133 / 2750) * z ≤ netGainSum F (stratA i)) ∧
    (∀ i : Fin 4, netGainSum (dualCInterp hC hz0 hz1) (stratA i) ≤ 38 / 275 - (133 / 2750) * z) ∧
    (netGainSum (dualCInterp hC hz0 hz1) (stratA 1) = 38 / 275 - (133 / 2750) * z ∧
     netGainSum (dualCInterp hC hz0 hz1) (stratA 2) = 38 / 275 - (133 / 2750) * z ∧
     netGainSum (dualCInterp hC hz0 hz1) (stratA 3) = 38 / 275 - (133 / 2750) * z) := by
  have heval : ∀ i : Fin 4,
      netGainSum (dualCInterp hC hz0 hz1) (stratA i) =
      gain (stratA i) - ((1 - 2 * z) * (5772 / 1595) + 2 * z * (125 / 58)) *
        (probE (stratA i) - probE m0) -
      z * (probSumPos (stratA i) - probSumPos m0) := by
    intro i
    unfold netGainSum
    rw [flow_penalty_probE_mul (dualCInterp hC hz0 hz1) _ rfl,
        sum_penalty_probSumPos_mul (dualCInterp hC hz0 hz1) z rfl]
  have h0 : netGainSum (dualCInterp hC hz0 hz1) (stratA 0) = 0 := by
    rw [heval 0, gain_x0]; have hx : stratA 0 = m0 := rfl; rw [hx]; norm_num
  have h1 : netGainSum (dualCInterp hC hz0 hz1) (stratA 1) = 38 / 275 - (133 / 2750) * z := by
    rw [heval 1, gain_x1, dProbE_x1, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; ring
  have h2 : netGainSum (dualCInterp hC hz0 hz1) (stratA 2) = 38 / 275 - (133 / 2750) * z := by
    rw [heval 2, gain_x2, dProbE_x2, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; ring
  have h3 : netGainSum (dualCInterp hC hz0 hz1) (stratA 3) = 38 / 275 - (133 / 2750) * z := by
    rw [heval 3, gain_x3, dProbE_x3, probSumPos_formula, probSumPos_formula]
    simp [stratA, m0, indepBitDist, p0]; ring
  refine ⟨caseC_primal_lower, ?_, h1, h2, h3⟩
  intro i
  fin_cases i
  · exact (le_of_eq h0).trans (by linarith)
  · exact le_of_eq h1
  · exact le_of_eq h2
  · exact le_of_eq h3

/-- Exact initial deterrence slope identity for Case C. -/
theorem caseC_initial_slope {z : ℚ} (hz : z ≠ 0) :
    ((38 / 275 : ℚ) - (38 / 275 - (133 / 2750) * z)) / z = 133 / 2750 := by
  field_simp [hz]
  ring

/-! ### 8. Incomparability of Difference (`Y`) and Sum (`Y'`) Experiments -/

/-- A Markov kernel garbling `K : α → β → ℚ` applied to a distribution `μ : α → ℚ`. -/
def pushforward {α β : Type} [Fintype α] (K : α → β → ℚ) (μ : α → ℚ) (b : β) : ℚ :=
  ∑ a : α, μ a * K a b

/-- `x₁` (early) and `x₂` (late) have identical joint tape/sum laws. -/
theorem early_late_sum_eq : sumJointLaw (stratA 1) = sumJointLaw (stratA 2) := by
  funext ⟨q, y⟩
  unfold sumJointLaw condTapeProb sumBase auditKernel stratA indepBitDist
  simp only [Fin.sum_univ_four]
  fin_cases q <;> fin_cases y <;> norm_num

/-- `x₁` (early) and `x₂` (late) have distinct difference laws. -/
theorem early_late_diff_ne : diffJointLaw (stratA 1) ≠ diffJointLaw (stratA 2) := by
  intro h
  have hpt := congrFun h ((1, 1), 2)
  unfold diffJointLaw condTapeProb diffBase auditKernel stratA indepBitDist at hpt
  simp only [Fin.sum_univ_four] at hpt
  norm_num at hpt

/-- `mBS` and `m0` have distinct sum laws. -/
theorem mBS_m0_sum_ne : sumJointLaw mBS ≠ sumJointLaw m0 := by
  intro h
  have htv := mBS_tv_sum_eq
  rw [h] at htv
  simp [tvDist] at htv
  norm_num at htv

/-- No linear kernel (in particular, no Markov garbling) maps `(Q₁, Q₂, Y')` to `(Q₁, Q₂, Y)`. -/
theorem no_garbling_sum_to_diff :
    ¬ ∃ K : FullObs → FullObs → ℚ,
      (∀ i : Fin 4, pushforward K (sumJointLaw (stratA i)) = diffJointLaw (stratA i)) := by
  rintro ⟨K, hK⟩
  apply early_late_diff_ne
  rw [← hK 1, ← hK 2, early_late_sum_eq]

/-- No linear kernel (in particular, no Markov garbling) maps `(Q₁, Q₂, Y)` to `(Q₁, Q₂, Y')`. -/
theorem no_garbling_diff_to_sum :
    ¬ ∃ K : FullObs → FullObs → ℚ,
      pushforward K (diffJointLaw mBS) = sumJointLaw mBS ∧
      pushforward K (diffJointLaw m0) = sumJointLaw m0 := by
  rintro ⟨K, h1, h2⟩
  apply mBS_m0_sum_ne
  rw [← h1, ← h2, mBS_diffJointLaw_eq_m0]

/-! ### 9. Concrete Semantic Witnesses -/

theorem witness_A1_C4_zHalf :
    (∀ F : Contract 4 (1 / 2), ∃ i : Fin 4, 38 / 275 ≤ netGainDiff F (stratA i)) ∧
    (∀ i : Fin 4, netGainDiff (dualA (by norm_num : (5772 / 1595 : ℚ) ≤ 4) (by norm_num : (0 : ℚ) ≤ 1 / 2)) (stratA i) ≤ 38 / 275) := by
  have h := blindSpot_minimax_exact (C := 4) (z := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

theorem witness_A2_C5_zHalf :
    (∀ F : Contract 5 (1 / 2), ∃ i : Fin 4, 38 / 275 ≤ netGainDiff F (stratA i)) ∧
    (∀ i : Fin 4, netGainDiff (dualA (by norm_num : (5772 / 1595 : ℚ) ≤ 5) (by norm_num : (0 : ℚ) ≤ 1 / 2)) (stratA i) ≤ 38 / 275) := by
  have h := blindSpot_minimax_exact (C := 5) (z := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

theorem witness_square_tight :
    (∀ F : Contract (472 / 145) 0,
      ∃ p₁ p₂ : ℚ, (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) ∧
        9 / 50 ≤ netGainDiff F (indepBitDist p₁ p₂)) ∧
    (∀ p₁ p₂ : ℚ, (0 ≤ p₁ ∧ p₁ ≤ 1) → (0 ≤ p₂ ∧ p₂ ≤ 1) →
      netGainDiff (dualSq (le_refl (472 / 145)) (le_refl 0)) (indepBitDist p₁ p₂) ≤ 9 / 50) := by
  have h := square_minimax_exact (C := 472 / 145) (z := 0) le_rfl le_rfl
  exact ⟨h.1, h.2.1⟩

theorem witness_caseC_C5_zHalf :
    (∀ F : Contract 5 (1 / 2), ∃ i : Fin 4, 57 / 500 ≤ netGainSum F (stratA i)) ∧
    (∀ i : Fin 4, netGainSum (dualC (by norm_num : (125 / 58 : ℚ) ≤ 5)) (stratA i) ≤ 57 / 500) := by
  have h := caseC_minimax_exact (C := 5) (z := 1 / 2) (by norm_num) (by norm_num) le_rfl
  have hval : (38 / 275 - (133 / 2750) * (1 / 2) : ℚ) = 57 / 500 := by norm_num
  have h1 : ∀ F : Contract 5 (1 / 2), ∃ i : Fin 4, 57 / 500 ≤ netGainSum F (stratA i) := by
    intro F; rw [← hval]; exact h.1 F
  obtain ⟨d0, d1, d2, d3⟩ := dualC_equalizes (C := 5) (by norm_num)
  refine ⟨h1, ?_⟩
  intro i
  fin_cases i
  · exact (le_of_eq d0).trans (by norm_num)
  · exact le_of_eq d1
  · exact le_of_eq d2
  · exact le_of_eq d3

end BlindSpotMinimax
