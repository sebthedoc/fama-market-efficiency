# Proof: Two-User / Two-Miner Sequencing on a Constant-Product AMM

**Problem:** Matheus V. X. Ferreira and David C. Parkes, *"Credible Decentralized Exchange Design via Verifiable Sequencing Rules"*, `arXiv:2209.15569v2 [cs.GT]` (STOC 2023), Sec. 1.1, p. 6, fn. 5.

**Result type:** **Full impossibility theorem (`Main_allM.lean`, `impossibility_two_user_tx`) for all deterministic sequencing rules (rules that do not see who owns what), plus complementary results at `|U| = |M| = 2` (`Main.lean`).**
The open question in footnote 5 asks whether any deterministic sequencing rule prevents risk-free miner profits when a block contains `|U| = 2` user transactions alongside an arbitrary finite multiset `M` of miner transactions. Randomized sequencing rules (Section 6 of Ferreira & Parkes) are a separate open question not answered here.

---

## 0. Full Impossibility Theorem for Two User Transactions (`Main_allM.lean`)

Take initial reserves $X_0 = (14, 14)$ (constant-product invariant $k = 196$) and the 7-order block $B$ consisting of:
- $3$ identical copies of $\mathrm{Buy}(3)$ (`true`),
- $4$ identical copies of $\mathrm{Sell}(2)$ (`false`).

Fix $2$ user orders ($1\cdot\mathrm{Buy}(3)$ and $1\cdot\mathrm{Sell}(2)$) and $5$ miner orders ($2\cdot\mathrm{Buy}(3)$ and $3\cdot\mathrm{Sell}(2)$, net token 1 = $2\cdot 3 - 3\cdot 2 = 0$). There are $\binom{7}{3} = 35$ distinct permutations $T$ of $B$, all enumerated in `allPerms` and proved exhaustive by `mem_allPerms_of_counts`.

For **every** one of the 35 permutations $T$:
- Every intermediate token-1 reserve stays strictly positive ($x_1 \ge 5$, proved by `allResPos`).
- The explicit ownership mask `witnessMask T` (choosing 2 of the 3 buys and 3 of the 4 sells as miner-owned, leaving exactly 1 `Buy(3)` and 1 `Sell(2)` as user-owned) yields `minerDelta1 T M = 0` and
  $$\mathrm{minerDelta2}\; 196\; 14\; T\; M \ge \frac{217}{1020} > 0.$$
  The smallest best profit across all 35 orderings is $\frac{217}{1020}$ (attained at `SBSSBSB`).

Because a deterministic anonymous sequencing rule picks $T$ from the unlabeled multiset $B$ before seeing which identical orders are the miner's, every such rule admits a risk-free miner profit with two user transactions (just as in Theorem 4.2 of Ferreira & Parkes).

---

## Complementary Results at `|U| = |M| = 2` (`Main.lean`)

Here we also prove and Lean-verify:
1. **Negative result for GSR (`gsr_two_user_counterexample`):** Ferreira & Parkes' own Greedy Sequencing Rule (Algorithm 3) allows a strictly positive risk-free miner profit already at `|U| = |M| = 2`.
2. **Positive result for all 4-order blocks (`ruleS4_*_safe`):** Our deterministic anonymous sequencing rule $S_4$ eliminates **all** risk-free miner profits across **every** initial reserve state $X_0 = (x_1, x_2)$ with $x_1, x_2 > 0$, **every** feasible 4-order block $B$, and **every** 2-user / 2-miner partition $B = U \cup M$.

---

## 1. Model and Key Lemmas

On a constant-product AMM with reserve state $(x_1, x_2) \in \mathbb{R}_{>0}^2$ and invariant $k = x_1 x_2$:
- A market buy $\mathrm{Buy}(q)$ ($0 < q < x_1$) moves $x_1 \mapsto x_1 - q$ and gives the trader $\bigl(+q,\; -(k/(x_1 - q) - k/x_1)\bigr)$.
- A market sell $\mathrm{Sell}(q)$ ($q > 0$) moves $x_1 \mapsto x_1 + q$ and gives the trader $\bigl(-q,\; k/x_1 - k/(x_1 + q)\bigr)$.
- A miner's net outcome $(d_1, d_2)$ is **risk-free profitable** iff $d_1 \ge 0$, $d_2 \ge 0$, and $(d_1 > 0 \lor d_2 > 0)$.

By strict monotonicity of $t \mapsto k / t$ on $\mathbb{R}_{>0}$:
- **`pair_buy_sell_le_zero` / `_lt_zero`:** If a buy covers $[a_b - q_b, a_b]$ and a sell covers $[a_s, a_s + q_s] \subseteq [a_b - q_b, a_b]$, then their combined token-2 gain is $\le 0$ (and $< 0$ if either containment is strict).
- **`pair_buy_sell_shifted_le_zero` / `_lt_zero`:** If $0 < q_s \le q_b$ and $a_b - q_b \le a_s$, shifting the sell rightwards only decreases its token-2 revenue, so the combined token-2 gain is $\le 0$ (and $< 0$ if $q_s < q_b$).

---

## 2. Counterexample to GSR at `|U| = |M| = 2` (`gsr_two_user_counterexample`)

Take $X_0 = (10, 10)$ ($k = 100$), user orders $U = \{\mathrm{Buy}(2), \mathrm{Sell}(2)\}$, and miner orders $M = \{\mathrm{Buy}(1), \mathrm{Sell}(1)\}$. The execution order
$$T = \bigl(\mathrm{Buy}_U(2),\; \mathrm{Sell}_M(1),\; \mathrm{Sell}_U(2),\; \mathrm{Buy}_M(1)\bigr)$$
satisfies Algorithm 3 (Greedy Sequencing Rule) at every step:
1. $Z_0 = 0 \ge 0$: execute $\mathrm{Buy}_U(2)$, moving $x_1 : 10 \to 8$ ($Z_1 = -2$).
2. $Z_1 = -2 < 0$: execute $\mathrm{Sell}_M(1)$, moving $x_1 : 8 \to 9$ ($Z_2 = -1$); miner receives $\frac{100}{8} - \frac{100}{9} = \frac{25}{18}$.
3. $Z_2 = -1 < 0$: execute $\mathrm{Sell}_U(2)$, moving $x_1 : 9 \to 11$ ($Z_3 = +1$).
4. $Z_3 = +1 \ge 0$: execute $\mathrm{Buy}_M(1)$, moving $x_1 : 11 \to 10$ ($Z_4 = 0$); miner pays $\frac{100}{10} - \frac{100}{11} = \frac{10}{11}$.

Miner's net utility is
$$\left(-1 + 1,\; \frac{25}{18} - \frac{10}{11}\right) = \left(0,\; \frac{95}{198}\right),$$
which is strictly risk-free profitable.

---

## 3. Safe Anonymous Sequencing Rule $S_4$ for All 4-Order Blocks

Given any feasible 4-order block $B$ (without knowing which two orders belong to the miner):
- **2 buys ($b_1 \le b_2$), 2 sells ($s_1 \le s_2$):**
  - If $b_1 + b_2 \le s_1 + s_2$: execute $(b_1, s_1, b_2, s_2)$ (`ruleS4_two_by_two_safe`).
    - $\{b_1, b_2\}$ has $d_2 < 0$; $\{s_1, s_2\}$ has $d_1 < 0$.
    - $\{b_1, s_1\}$, $\{b_2, s_2\}$, and $\{b_2, s_1\}$ each satisfy the nested-interval containment lemma (if $b \ge s$, the sell interval lies inside the buy interval; if $b < s$, then $d_1 < 0$).
    - $\{b_1, s_2\}$ satisfies $2b_1 \le b_1 + b_2 \le s_1 + s_2 \le 2s_2$, hence $b_1 \le s_2$, with equality forcing $b_1 = b_2 = s_1 = s_2$ and $d_1 = d_2 = 0$.
  - If $s_1 + s_2 < b_1 + b_2$: execute $(s_1, b_1, s_2, b_2)$ (`ruleS4_two_by_two_sym_safe`).
    - $\{b_1, s_1\}$, $\{b_2, s_2\}$, and $\{b_1, s_2\}$ satisfy the nested-interval containment lemma; $\{b_2, s_1\}$ satisfies the shifted-sell lemma (verified directly in `ruleS4_two_by_two_sym_safe` in `Main.lean`: when $s_1 < b_2$, since $s_1 + s_2 < b_1 + b_2$, we have $a_4 - b_2 = x_1 + (s_1 + s_2) - (b_1 + b_2) < x_1$, so `pair_buy_sell_shifted_lt_zero` gives strictly negative token-2 gain).
- **3 buys ($b_1 \le b_2 \le b_3$), 1 sell ($s_1$):** execute $(b_3, s_1, b_2, b_1)$ (`ruleS4_three_buy_safe`).
  - Any two buys have $d_2 < 0$.
  - $\{b_3, s_1\}$ and $\{b_2, s_1\}$ satisfy the nested-interval lemma; $\{b_1, s_1\}$ satisfies the shifted-sell lemma.
- **1 buy ($b_1$), 3 sells ($s_1 \le s_2 \le s_3$):** execute $(s_3, b_1, s_2, s_1)$ (`ruleS4_three_sell_safe`).
  - Any two sells have $d_1 < 0$.
  - $\{b_1, s_3\}$ and $\{b_1, s_2\}$ satisfy the nested-interval lemma.
  - For $\{b_1, s_1\}$ with $b_1 \ge s_1$, $s_1$ is shifted right by $s_2 > 0$ past the left endpoint $x_1 + s_3 - b_1$, yielding strictly negative token-2 gain.
- **4 same-direction orders:** any 2-order subset has either $d_2 < 0$ (4 buys) or $d_1 < 0$ (4 sells).

