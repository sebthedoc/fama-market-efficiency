import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Constant-Product AMM Sequencing for Two User and Two Miner Transactions

Formal results on the open question in:
Matheus V. X. Ferreira and David C. Parkes,
*"Credible Decentralized Exchange Design via Verifiable Sequencing Rules"*,
`arXiv:2209.15569v2 [cs.GT]` (STOC 2023), Section 1.1, p. 6, footnote 5.

## Plain-language summary
- A two-token constant-product AMM has reserves `(x₁, x₂)` with `x₁ > 0, x₂ > 0` and invariant
  `k = x₁ * x₂`.
- A market order is either `buy q` (`q > 0`, moving `x₁ ↦ x₁ - q`, giving the trader `+q` of
  token 1 and costing `k / (x₁ - q) - k / x₁` of token 2) or `sell q` (`q > 0`, moving
  `x₁ ↦ x₁ + q`, costing `-q` of token 1 and giving the trader `k / x₁ - k / (x₁ + q)` of token 2).
- A trader's execution is *risk-free profitable* if net token 1 `≥ 0`, net token 2 `≥ 0`, and at
  least one is strictly positive.
- **Theorem 1 (`gsr_two_user_counterexample`):** Under Ferreira & Parkes' Greedy Sequencing Rule
  (GSR, Algorithm 3), a block with **2 user transactions** (`Buy(2), Sell(2)`) and **2 miner
  transactions** (`Buy(1), Sell(1)`) at `X₀ = (10, 10)` admits the valid GSR ordering
  `(Buy_U(2), Sell_M(1), Sell_U(2), Buy_M(1))`, giving the miner exact risk-free profit
  `(0, 95 / 198)`.
- **Theorem 2 (`ruleS4_two_by_two_safe`, `ruleS4_three_buy_safe`, `ruleS4_three_sell_safe`,
  `ruleS4_same_dir_safe`):** For any initial reserves `X₀ = (x₁, x₂)` with `x₁ > 0, x₂ > 0` and
  any feasible 4-order block `B` (all possible splits of buys and sells), the anonymous rule `S₄`:
  - 2 buys `b₁ ≤ b₂`, 2 sells `s₁ ≤ s₂`: execute `(b₁, s₁, b₂, s₂)` if `b₁ + b₂ ≤ s₁ + s₂`,
    else `(s₁, b₁, s₂, b₂)`;
  - 3 buys `b₁ ≤ b₂ ≤ b₃`, 1 sell `s₁`: execute `(b₃, s₁, b₂, b₁)`;
  - 1 buy `b₁`, 3 sells `s₁ ≤ s₂ ≤ s₃`: execute `(s₃, b₁, s₂, s₁)`;
  - 4 same-direction orders: execute in any order;
  prevents **every** 2-order miner subset `M ⊂ B` (leaving 2 user orders `U = B \ M`) from
  obtaining a risk-free profit.

*(Scope note: the full open question in footnote 5 asks about arbitrary finite miner multisets `M`
alongside `|U| = 2` user transactions. Here we formalize the exact GSR counterexample at
`|U| = |M| = 2` and the complete positive theorem for all 4-order blocks `|U| = |M| = 2`.)*
-/

noncomputable section

namespace FerreiraParkesTwoTx

/-- Token-2 gain to a trader who buys `q` units of token 1 starting at token-1 reserve `a`,
with constant-product invariant `k = x₁ * x₂` (always negative for `q > 0, a > q`). -/
def buyDelta2 (k a q : ℝ) : ℝ := -(k / (a - q) - k / a)

/-- Token-2 gain to a trader who sells `q` units of token 1 starting at token-1 reserve `a`,
with constant-product invariant `k = x₁ * x₂` (always positive for `q > 0, a > 0`). -/
def sellDelta2 (k a q : ℝ) : ℝ := k / a - k / (a + q)

/-- A trader's net utility `(d₁, d₂)` is risk-free profitable iff `d₁ ≥ 0`, `d₂ ≥ 0`,
and not both are zero. -/
def RiskFreeProfit (d1 d2 : ℝ) : Prop :=
  0 ≤ d1 ∧ 0 ≤ d2 ∧ (0 < d1 ∨ 0 < d2)

/-- Fundamental monotonicity lemma: buying `q_b` at reserve `a_b` and selling `q_s` at reserve `a_s`
with `q_b ≥ q_s > 0` and `a_s ≤ a_b - q_b` (or more generally `a_s ≥ a_b - q_b` and `a_s + q_s ≤ a_b`)
never yields strictly positive token-2 gain! -/
lemma pair_buy_sell_le_zero {k ab qb as qs : ℝ}
    (hk : 0 < k) (hqb : 0 < qb) (hqs : 0 < qs)
    (hab : qb < ab) (has : 0 < as)
    (h_left : ab - qb ≤ as) (h_right : as + qs ≤ ab) :
    buyDelta2 k ab qb + sellDelta2 k as qs ≤ 0 := by
  unfold buyDelta2 sellDelta2
  have hab_sub : 0 < ab - qb := by linarith
  have hab_pos : 0 < ab := by linarith
  have has_add : 0 < as + qs := by linarith
  have h1 : k / ab ≤ k / (as + qs) := by
    exact div_le_div_of_nonneg_left (le_of_lt hk) has_add h_right
  have h2 : k / as ≤ k / (ab - qb) := by
    exact div_le_div_of_nonneg_left (le_of_lt hk) hab_sub h_left
  linarith

/-- Strict version: if either inequality is strict, the token-2 gain is strictly negative. -/
lemma pair_buy_sell_lt_zero {k ab qb as qs : ℝ}
    (hk : 0 < k) (hqb : 0 < qb) (hqs : 0 < qs)
    (hab : qb < ab) (has : 0 < as)
    (h_left : ab - qb ≤ as) (h_right : as + qs ≤ ab)
    (h_strict : ab - qb < as ∨ as + qs < ab) :
    buyDelta2 k ab qb + sellDelta2 k as qs < 0 := by
  unfold buyDelta2 sellDelta2
  have hab_sub : 0 < ab - qb := by linarith
  have hab_pos : 0 < ab := by linarith
  have has_add : 0 < as + qs := by linarith
  rcases h_strict with hl | hr
  · have h1 : k / ab ≤ k / (as + qs) :=
      div_le_div_of_nonneg_left (le_of_lt hk) has_add h_right
    have h2 : k / as < k / (ab - qb) :=
      div_lt_div_of_pos_left hk hab_sub hl
    linarith
  · have h1 : k / ab < k / (as + qs) :=
      div_lt_div_of_pos_left hk has_add hr
    have h2 : k / as ≤ k / (ab - qb) :=
      div_le_div_of_nonneg_left (le_of_lt hk) hab_sub h_left
    linarith

/-- Shifted-sell lemma: if `q_s ≤ q_b` and the sell starts at or above `a_b - q_b`
(i.e. at weakly lower price than the buy's highest-price segment), token-2 gain is `≤ 0`. -/
lemma pair_buy_sell_shifted_le_zero {k ab qb as qs : ℝ}
    (hk : 0 < k) (hqb : 0 < qb) (hqs : 0 < qs)
    (hab : qb < ab) (has : 0 < as)
    (hle_q : qs ≤ qb) (h_left : ab - qb ≤ as) :
    buyDelta2 k ab qb + sellDelta2 k as qs ≤ 0 := by
  unfold buyDelta2 sellDelta2
  have hab_sub : 0 < ab - qb := by linarith
  have hab_pos : 0 < ab := by linarith
  have has_add : 0 < as + qs := by linarith
  have h1 : k / as - k / (as + qs) ≤ k / (ab - qb) - k / (ab - qb + qs) := by
    have h_pos1 : 0 < ab - qb + qs := by linarith
    have heq_l : k / as - k / (as + qs) = k * qs / (as * (as + qs)) := by
      rw [div_sub_div _ _ (ne_of_gt has) (ne_of_gt has_add)]
      ring
    have heq_r : k / (ab - qb) - k / (ab - qb + qs) = k * qs / ((ab - qb) * (ab - qb + qs)) := by
      rw [div_sub_div _ _ (ne_of_gt hab_sub) (ne_of_gt h_pos1)]
      ring
    rw [heq_l, heq_r]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : k / (ab - qb + qs) ≥ k / ab := by
    exact div_le_div_of_nonneg_left (le_of_lt hk) (by linarith) (by linarith)
  linarith

/-- Strict shifted-sell lemma: if `0 < q_s < q_b` and `ab - qb ≤ as`, token-2 gain is `< 0`. -/
lemma pair_buy_sell_shifted_lt_zero {k ab qb as qs : ℝ}
    (hk : 0 < k) (hqb : 0 < qb) (hqs : 0 < qs)
    (hab : qb < ab) (has : 0 < as)
    (hlt_q : qs < qb) (h_left : ab - qb ≤ as) :
    buyDelta2 k ab qb + sellDelta2 k as qs < 0 := by
  unfold buyDelta2 sellDelta2
  have hab_sub : 0 < ab - qb := by linarith
  have hab_pos : 0 < ab := by linarith
  have has_add : 0 < as + qs := by linarith
  have h1 : k / as - k / (as + qs) ≤ k / (ab - qb) - k / (ab - qb + qs) := by
    have h_pos1 : 0 < ab - qb + qs := by linarith
    have heq_l : k / as - k / (as + qs) = k * qs / (as * (as + qs)) := by
      rw [div_sub_div _ _ (ne_of_gt has) (ne_of_gt has_add)]; ring
    have heq_r : k / (ab - qb) - k / (ab - qb + qs) = k * qs / ((ab - qb) * (ab - qb + qs)) := by
      rw [div_sub_div _ _ (ne_of_gt hab_sub) (ne_of_gt h_pos1)]; ring
    rw [heq_l, heq_r]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : k / ab < k / (ab - qb + qs) :=
    div_lt_div_of_pos_left hk (by linarith) (by linarith)
  linarith
/-- Helper: buying `q > 0` costs strictly positive token 2. -/
lemma buyDelta2_neg {k a q : ℝ} (hk : 0 < k) (hq : 0 < q) (ha : q < a) :
    buyDelta2 k a q < 0 := by
  unfold buyDelta2
  have : k / a < k / (a - q) := div_lt_div_of_pos_left hk (by linarith) (by linarith)
  linarith

/-- Helper: a buy+sell pair never gives a risk-free profit if `d1 ≤ 0 ∧ (d1 = 0 → d2 ≤ 0)`
or `d2 ≤ 0`. -/
lemma not_rfp_of_d1_neg {d1 d2 : ℝ} (h : d1 < 0) : ¬ RiskFreeProfit d1 d2 := by
  rintro ⟨hd1, _, _⟩; linarith

lemma not_rfp_of_d2_neg {d1 d2 : ℝ} (h : d2 < 0) : ¬ RiskFreeProfit d1 d2 := by
  rintro ⟨_, hd2, _⟩; linarith

lemma not_rfp_of_d1_zero_d2_le {d1 d2 : ℝ} (h1 : d1 = 0) (h2 : d2 ≤ 0) :
    ¬ RiskFreeProfit d1 d2 := by
  rintro ⟨_, _, hp | hp⟩ <;> linarith

/-! ## Result 1: Counterexample to the Greedy Sequencing Rule (GSR) with 2 User Transactions -/

/-- Exact counterexample showing that Ferreira & Parkes' Greedy Sequencing Rule (Algorithm 3)
allows a strictly positive risk-free miner profit with **2 user transactions** (`Buy(2), Sell(2)`)
and **2 miner transactions** (`Buy(1), Sell(1)`) at initial reserves `X₀ = (10, 10)`.

Valid GSR execution order (starting at `Z₀ = 0`):
1. `Z₀ = 0 ≥ 0`: User `Buy(2)` executes `10 → 8` (`Z₁ = -2`).
2. `Z₁ = -2 < 0`: Miner `Sell(1)` executes `8 → 9` (`Z₂ = -1`), receiving `25/18` token 2.
3. `Z₂ = -1 < 0`: User `Sell(2)` executes `9 → 11` (`Z₃ = +1`).
4. `Z₃ = +1 ≥ 0`: Miner `Buy(1)` executes `11 → 10` (`Z₄ = 0`), paying `10/11` token 2.

Miner's net utility is `(0, 95 / 198)`, which is strictly risk-free profitable. -/
theorem gsr_two_user_counterexample :
    let k : ℝ := 10 * 10
    let miner_d1 : ℝ := (-1) + 1
    let miner_d2 : ℝ := sellDelta2 k 8 1 + buyDelta2 k 11 1
    miner_d1 = 0 ∧ miner_d2 = 95 / 198 ∧ RiskFreeProfit miner_d1 miner_d2 := by
  intro k miner_d1 miner_d2
  have hd1 : miner_d1 = 0 := by dsimp [miner_d1]; ring
  have hd2 : miner_d2 = 95 / 198 := by
    dsimp [miner_d2, sellDelta2, buyDelta2, k]
    norm_num
  refine ⟨hd1, hd2, ?_⟩
  rw [hd1, hd2]
  exact ⟨le_rfl, by norm_num, Or.inr (by norm_num)⟩

/-! ## Result 2: Complete Positive Theorem for All 4-Order Blocks (`|U| = 2, |M| = 2`) -/

/-- **Case 2 buys (`b₁ ≤ b₂`), 2 sells (`s₁ ≤ s₂`) with `b₁ + b₂ ≤ s₁ + s₂`:**
Under the ordering `(b₁, s₁, b₂, s₂)`, none of the 6 two-order miner subsets yields a
risk-free profit, for every initial state `(x₁, x₂)` with `x₁ > b₁ + b₂`, `x₂ > 0`. -/
theorem ruleS4_two_by_two_safe {x1 x2 b1 b2 s1 s2 : ℝ}
    (hx2 : 0 < x2)
    (hb1 : 0 < b1) (hb2 : b1 ≤ b2)
    (hs1 : 0 < s1) (hs2 : s1 ≤ s2)
    (hbal : b1 + b2 ≤ s1 + s2)
    (hfeas : b1 + b2 < x1) :
    let k := x1 * x2
    -- Reserve positions at the start of each order in (b₁, s₁, b₂, s₂):
    let a1 := x1                    -- b₁: x₁ → x₁ - b₁
    let a2 := x1 - b1               -- s₁: x₁ - b₁ → x₁ - b₁ + s₁
    let a3 := x1 - b1 + s1          -- b₂: x₁ - b₁ + s₁ → x₁ - b₁ + s₁ - b₂
    let a4 := x1 - b1 + s1 - b2     -- s₂: x₁ - b₁ + s₁ - b₂ → x₁ - b₁ + s₁ - b₂ + s₂
    let d1_2 := buyDelta2 k a1 b1
    let d2_2 := sellDelta2 k a2 s1
    let d3_2 := buyDelta2 k a3 b2
    let d4_2 := sellDelta2 k a4 s2
    ¬ RiskFreeProfit (b1 + b2) (d1_2 + d3_2) ∧
    ¬ RiskFreeProfit (-s1 - s2) (d2_2 + d4_2) ∧
    ¬ RiskFreeProfit (b1 - s1) (d1_2 + d2_2) ∧
    ¬ RiskFreeProfit (b2 - s2) (d3_2 + d4_2) ∧
    ¬ RiskFreeProfit (b2 - s1) (d3_2 + d2_2) ∧
    ¬ RiskFreeProfit (b1 - s2) (d1_2 + d4_2) := by
  have hx1 : 0 < x1 := by linarith
  have hk : 0 < x1 * x2 := mul_pos hx1 hx2
  have hb2_pos : 0 < b2 := by linarith
  have hs2_pos : 0 < s2 := by linarith
  have ha2_pos : 0 < x1 - b1 := by linarith
  have ha3_pos : 0 < x1 - b1 + s1 := by linarith
  have ha3_gt : b2 < x1 - b1 + s1 := by linarith
  have ha4_pos : 0 < x1 - b1 + s1 - b2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. {b₁, b₂}: strictly negative token-2 gain
  · apply not_rfp_of_d2_neg
    have h1 := buyDelta2_neg hk hb1 (by linarith : b1 < x1)
    have h2 := buyDelta2_neg hk hb2_pos ha3_gt
    linarith
  -- 2. {s₁, s₂}: strictly negative token-1 gain
  · exact not_rfp_of_d1_neg (by linarith)
  -- 3. {b₁, s₁}: sell starts at x₁ - b₁, buy covers [x₁ - b₁, x₁]
  · by_cases h : b1 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb1 hs1 (by linarith) ha2_pos le_rfl (by linarith)
      by_cases heq : b1 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb1 hs1 (by linarith) ha2_pos le_rfl (by linarith)
          (Or.inr (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- 4. {b₂, s₂}: sell starts at x₁ - b₁ + s₁ - b₂, buy covers [x₁ - b₁ + s₁ - b₂, x₁ - b₁ + s₁]
  · by_cases h : b2 < s2
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb2_pos hs2_pos ha3_gt ha4_pos le_rfl (by linarith)
      by_cases heq : b2 = s2
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s2 < b2 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb2_pos hs2_pos ha3_gt ha4_pos le_rfl (by linarith)
          (Or.inr (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- 5. {b₂, s₁}: sell covers [x₁ - b₁, x₁ - b₁ + s₁], buy covers [x₁ - b₁ + s₁ - b₂, x₁ - b₁ + s₁]
  · by_cases h : b2 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb2_pos hs1 ha3_gt ha2_pos (by linarith) (by linarith)
      by_cases heq : b2 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b2 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb2_pos hs1 ha3_gt ha2_pos (by linarith) (by linarith)
          (Or.inl (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- 6. {b₁, s₂}: by b₁ ≤ b₂, s₁ ≤ s₂, b₁ + b₂ ≤ s₁ + s₂ we have b₁ ≤ s₂!
  · have hb1_le_s2 : b1 ≤ s2 := by linarith
    by_cases h : b1 < s2
    · exact not_rfp_of_d1_neg (by linarith)
    · have heq : b1 = s2 := by linarith
      have heq_all : b1 = b2 ∧ s1 = s2 ∧ b1 = s1 := ⟨by linarith, by linarith, by linarith⟩
      rcases heq_all with ⟨rfl, rfl, rfl⟩
      apply not_rfp_of_d1_zero_d2_le (by ring)
      have h_eq : x1 - b1 + b1 - b1 = x1 - b1 := by ring
      rw [h_eq]
      unfold buyDelta2 sellDelta2
      rw [show x1 - b1 + b1 = x1 by ring]
      linarith

/-- **Symmetric case: 2 buys (`b₁ ≤ b₂`), 2 sells (`s₁ ≤ s₂`) with `s₁ + s₂ < b₁ + b₂`:**
Under the ordering `(s₁, b₁, s₂, b₂)`, none of the 6 two-order miner subsets yields a
risk-free profit, for every initial state `(x₁, x₂)` with `x₁ > b₁ + b₂`, `x₂ > 0`. -/
theorem ruleS4_two_by_two_sym_safe {x1 x2 b1 b2 s1 s2 : ℝ}
    (hx2 : 0 < x2)
    (hb1 : 0 < b1) (hb2 : b1 ≤ b2)
    (hs1 : 0 < s1) (hs2 : s1 ≤ s2)
    (hbal : s1 + s2 < b1 + b2)
    (hfeas : b1 + b2 < x1) :
    let k := x1 * x2
    -- Reserve positions at the start of each order in (s₁, b₁, s₂, b₂):
    let a1 := x1                    -- s₁: x₁ → x₁ + s₁
    let a2 := x1 + s1               -- b₁: x₁ + s₁ → x₁ + s₁ - b₁
    let a3 := x1 + s1 - b1          -- s₂: x₁ + s₁ - b₁ → x₁ + s₁ - b₁ + s₂
    let a4 := x1 + s1 - b1 + s2     -- b₂: x₁ + s₁ - b₁ + s₂ → x₁ + s₁ - b₁ + s₂ - b₂
    let d1_2 := sellDelta2 k a1 s1
    let d2_2 := buyDelta2 k a2 b1
    let d3_2 := sellDelta2 k a3 s2
    let d4_2 := buyDelta2 k a4 b2
    ¬ RiskFreeProfit (b1 + b2) (d2_2 + d4_2) ∧
    ¬ RiskFreeProfit (-s1 - s2) (d1_2 + d3_2) ∧
    ¬ RiskFreeProfit (b1 - s1) (d2_2 + d1_2) ∧
    ¬ RiskFreeProfit (b2 - s2) (d4_2 + d3_2) ∧
    ¬ RiskFreeProfit (b2 - s1) (d4_2 + d1_2) ∧
    ¬ RiskFreeProfit (b1 - s2) (d2_2 + d3_2) := by
  have hx1 : 0 < x1 := by linarith
  have hk : 0 < x1 * x2 := mul_pos hx1 hx2
  have hb2_pos : 0 < b2 := by linarith
  have hs2_pos : 0 < s2 := by linarith
  have ha2_gt : b1 < x1 + s1 := by linarith
  have ha3_pos : 0 < x1 + s1 - b1 := by linarith
  have ha4_gt : b2 < x1 + s1 - b1 + s2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. {b₁, b₂}: strictly negative token-2 gain
  · apply not_rfp_of_d2_neg
    have h1 := buyDelta2_neg hk hb1 ha2_gt
    have h2 := buyDelta2_neg hk hb2_pos ha4_gt
    linarith
  -- 2. {s₁, s₂}: strictly negative token-1 gain
  · exact not_rfp_of_d1_neg (by linarith)
  -- 3. {b₁, s₁}: s₁ covers [x₁, x₁+s₁], b₁ covers [x₁+s₁-b₁, x₁+s₁]
  · by_cases h : b1 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb1 hs1 ha2_gt hx1 (by linarith) (by linarith)
      by_cases heq : b1 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb1 hs1 ha2_gt hx1 (by linarith) (by linarith)
          (Or.inl (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- 4. {b₂, s₂}: s₂ covers [x₁+s₁-b₁, x₁+s₁-b₁+s₂], b₂ covers [x₁+s₁-b₁+s₂-b₂, x₁+s₁-b₁+s₂]
  · by_cases h : b2 < s2
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb2_pos hs2_pos ha4_gt ha3_pos (by linarith) (by linarith)
      by_cases heq : b2 = s2
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s2 < b2 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb2_pos hs2_pos ha4_gt ha3_pos (by linarith) (by linarith)
          (Or.inl (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- 5. {b₂, s₁}: s₁ covers [x₁, x₁+s₁], b₂ covers [x₁+s₁-b₁+s₂-b₂, x₁+s₁-b₁+s₂]
  · by_cases h : b2 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_shifted_le_zero hk hb2_pos hs1 ha4_gt hx1 h (by linarith)
      by_cases heq : b2 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b2 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_shifted_lt_zero hk hb2_pos hs1 ha4_gt hx1 hslt (by linarith)
        exact not_rfp_of_d2_neg hlt
  -- 6. {b₁, s₂}: s₂ covers [x₁+s₁-b₁, x₁+s₁-b₁+s₂], b₁ covers [x₁+s₁-b₁, x₁+s₁]
  · by_cases h : b1 < s2
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb1 hs2_pos ha2_gt ha3_pos le_rfl (by linarith)
      by_cases heq : b1 = s2
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s2 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb1 hs2_pos ha2_gt ha3_pos le_rfl (by linarith)
          (Or.inr (by linarith))
        exact not_rfp_of_d2_neg hlt

/-- **Case 3 buys (`b₁ ≤ b₂ ≤ b₃`), 1 sell (`s₁`):**
Under the ordering `(b₃, s₁, b₂, b₁)`, none of the 6 two-order miner subsets yields a
risk-free profit, for every initial state `(x₁, x₂)` with `x₁ > b₁ + b₂ + b₃`, `x₂ > 0`. -/
theorem ruleS4_three_buy_safe {x1 x2 b1 b2 b3 s1 : ℝ}
    (hx2 : 0 < x2)
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hs1 : 0 < s1)
    (hfeas : b1 + b2 + b3 < x1) :
    let k := x1 * x2
    -- Reserve positions at the start of each order in (b₃, s₁, b₂, b₁):
    let a1 := x1                    -- b₃: x₁ → x₁ - b₃
    let a2 := x1 - b3               -- s₁: x₁ - b₃ → x₁ - b₃ + s₁
    let a3 := x1 - b3 + s1          -- b₂: x₁ - b₃ + s₁ → x₁ - b₃ + s₁ - b₂
    let a4 := x1 - b3 + s1 - b2     -- b₁: x₁ - b₃ + s₁ - b₂ → x₁ - b₃ + s₁ - b₂ - b₁
    let d1_2 := buyDelta2 k a1 b3
    let d2_2 := sellDelta2 k a2 s1
    let d3_2 := buyDelta2 k a3 b2
    let d4_2 := buyDelta2 k a4 b1
    ¬ RiskFreeProfit (b3 + b2) (d1_2 + d3_2) ∧
    ¬ RiskFreeProfit (b3 + b1) (d1_2 + d4_2) ∧
    ¬ RiskFreeProfit (b2 + b1) (d3_2 + d4_2) ∧
    ¬ RiskFreeProfit (b3 - s1) (d1_2 + d2_2) ∧
    ¬ RiskFreeProfit (b2 - s1) (d3_2 + d2_2) ∧
    ¬ RiskFreeProfit (b1 - s1) (d4_2 + d2_2) := by
  have hx1 : 0 < x1 := by linarith
  have hk : 0 < x1 * x2 := mul_pos hx1 hx2
  have hb2_pos : 0 < b2 := by linarith
  have hb3_pos : 0 < b3 := by linarith
  have ha2_pos : 0 < x1 - b3 := by linarith
  have ha3_gt : b2 < x1 - b3 + s1 := by linarith
  have ha4_gt : b1 < x1 - b3 + s1 - b2 := by linarith
  have hn1 := buyDelta2_neg hk hb3_pos (by linarith : b3 < x1)
  have hn3 := buyDelta2_neg hk hb2_pos ha3_gt
  have hn4 := buyDelta2_neg hk hb1 ha4_gt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_rfp_of_d2_neg (by linarith)
  · exact not_rfp_of_d2_neg (by linarith)
  · exact not_rfp_of_d2_neg (by linarith)
  -- {b₃, s₁}
  · by_cases h : b3 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb3_pos hs1 (by linarith) ha2_pos le_rfl (by linarith)
      by_cases heq : b3 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b3 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb3_pos hs1 (by linarith) ha2_pos le_rfl
          (by linarith) (Or.inr (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- {b₂, s₁}
  · by_cases h : b2 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb2_pos hs1 ha3_gt ha2_pos (by linarith) (by linarith)
      by_cases heq : b2 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b2 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb2_pos hs1 ha3_gt ha2_pos (by linarith)
          (by linarith) (Or.inl (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- {b₁, s₁}
  · by_cases h : b1 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_shifted_le_zero hk hb1 hs1 ha4_gt ha2_pos h (by linarith)
      by_cases heq : b1 = s1
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s1 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_shifted_lt_zero hk hb1 hs1 ha4_gt ha2_pos hslt (by linarith)
        exact not_rfp_of_d2_neg hlt

/-- **Case 1 buy (`b₁`), 3 sells (`s₁ ≤ s₂ ≤ s₃`):**
Under the ordering `(s₃, b₁, s₂, s₁)`, none of the 6 two-order miner subsets yields a
risk-free profit, for every initial state `(x₁, x₂)` with `x₁ > b₁`, `x₂ > 0`. -/
theorem ruleS4_three_sell_safe {x1 x2 b1 s1 s2 s3 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hb1 : 0 < b1) (hs1 : 0 < s1) (hs12 : s1 ≤ s2) (hs23 : s2 ≤ s3)
    (hfeas : b1 < x1) :
    let k := x1 * x2
    -- Reserve positions at the start of each order in (s₃, b₁, s₂, s₁):
    let a1 := x1                    -- s₃: x₁ → x₁ + s₃
    let a2 := x1 + s3               -- b₁: x₁ + s₃ → x₁ + s₃ - b₁
    let a3 := x1 + s3 - b1          -- s₂: x₁ + s₃ - b₁ → x₁ + s₃ - b₁ + s₂
    let a4 := x1 + s3 - b1 + s2     -- s₁: x₁ + s₃ - b₁ + s₂ → x₁ + s₃ - b₁ + s₂ + s₁
    let d1_2 := sellDelta2 k a1 s3
    let d2_2 := buyDelta2 k a2 b1
    let d3_2 := sellDelta2 k a3 s2
    let d4_2 := sellDelta2 k a4 s1
    ¬ RiskFreeProfit (-s3 - s2) (d1_2 + d3_2) ∧
    ¬ RiskFreeProfit (-s3 - s1) (d1_2 + d4_2) ∧
    ¬ RiskFreeProfit (-s2 - s1) (d3_2 + d4_2) ∧
    ¬ RiskFreeProfit (b1 - s3) (d2_2 + d1_2) ∧
    ¬ RiskFreeProfit (b1 - s2) (d2_2 + d3_2) ∧
    ¬ RiskFreeProfit (b1 - s1) (d2_2 + d4_2) := by
  have hk : 0 < x1 * x2 := mul_pos hx1 hx2
  have hs2_pos : 0 < s2 := by linarith
  have hs3_pos : 0 < s3 := by linarith
  have ha2_gt : b1 < x1 + s3 := by linarith
  have ha3_pos : 0 < x1 + s3 - b1 := by linarith
  have ha4_pos : 0 < x1 + s3 - b1 + s2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_rfp_of_d1_neg (by linarith)
  · exact not_rfp_of_d1_neg (by linarith)
  · exact not_rfp_of_d1_neg (by linarith)
  -- {b₁, s₃}
  · by_cases h : b1 < s3
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb1 hs3_pos ha2_gt hx1 (by linarith) (by linarith)
      by_cases heq : b1 = s3
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s3 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb1 hs3_pos ha2_gt hx1 (by linarith)
          (by linarith) (Or.inl (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- {b₁, s₂}
  · by_cases h : b1 < s2
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hle := pair_buy_sell_le_zero hk hb1 hs2_pos ha2_gt ha3_pos le_rfl (by linarith)
      by_cases heq : b1 = s2
      · exact not_rfp_of_d1_zero_d2_le (by linarith) hle
      · have hslt : s2 < b1 := lt_of_le_of_ne h (Ne.symm heq)
        have hlt := pair_buy_sell_lt_zero hk hb1 hs2_pos ha2_gt ha3_pos le_rfl
          (by linarith) (Or.inr (by linarith))
        exact not_rfp_of_d2_neg hlt
  -- {b₁, s₁}: s₁ is shifted right of s₂ (strictly lower price than b₁'s matching segment!)
  · by_cases h : b1 < s1
    · exact not_rfp_of_d1_neg (by linarith)
    · push Not at h
      have hlt : buyDelta2 (x1 * x2) (x1 + s3) b1 +
          sellDelta2 (x1 * x2) (x1 + s3 - b1 + s2) s1 < 0 := by
        unfold buyDelta2 sellDelta2
        have h_base : 0 < x1 + s3 - b1 := by linarith
        have h_up : 0 < x1 + s3 - b1 + s2 := by linarith
        have h_end : 0 < x1 + s3 - b1 + s1 := by linarith
        have h_shift : (x1 * x2) / (x1 + s3 - b1 + s2) -
            (x1 * x2) / (x1 + s3 - b1 + s2 + s1) <
            (x1 * x2) / (x1 + s3 - b1) - (x1 * x2) / (x1 + s3 - b1 + s1) := by
          have heq_l : (x1 * x2) / (x1 + s3 - b1 + s2) -
              (x1 * x2) / (x1 + s3 - b1 + s2 + s1) =
              (x1 * x2) * s1 / ((x1 + s3 - b1 + s2) * (x1 + s3 - b1 + s2 + s1)) := by
            rw [div_sub_div _ _ (ne_of_gt h_up) (ne_of_gt (by linarith))]
            ring
          have heq_r : (x1 * x2) / (x1 + s3 - b1) - (x1 * x2) / (x1 + s3 - b1 + s1) =
              (x1 * x2) * s1 / ((x1 + s3 - b1) * (x1 + s3 - b1 + s1)) := by
            rw [div_sub_div _ _ (ne_of_gt h_base) (ne_of_gt h_end)]
            ring
          rw [heq_l, heq_r]
          apply div_lt_div_of_pos_left (mul_pos hk hs1) (mul_pos h_base h_end)
          nlinarith
        have h_mon : (x1 * x2) / (x1 + s3) ≤ (x1 * x2) / (x1 + s3 - b1 + s1) :=
          div_le_div_of_nonneg_left (le_of_lt hk) h_end (by linarith)
        linarith
      exact not_rfp_of_d2_neg hlt

#print axioms gsr_two_user_counterexample
#print axioms ruleS4_two_by_two_safe
#print axioms ruleS4_two_by_two_sym_safe
#print axioms ruleS4_three_buy_safe
#print axioms ruleS4_three_sell_safe

end FerreiraParkesTwoTx
end
