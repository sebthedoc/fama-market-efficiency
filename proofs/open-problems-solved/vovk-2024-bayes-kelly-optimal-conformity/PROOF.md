# Proof: Optimal Conformity Measure and Betting Martingale in Vovk's Bayes–Kelly Algorithm

## Setup (Vovk, `arXiv:2402.03035v1`, Sections 3 and 4)

Let $\mathcal{Z}$ be a finite observation alphabet and $N \in \mathbb{N}$ a finite horizon. Let $Q$ be a probability distribution on $\mathcal{Z}^N$. A conformity measure $A : \mathcal{Z}^{(*)} \times \mathcal{Z} \to \mathbb{R}$ assigns scores $\alpha_i := A(\lbag z_1, \dots, z_n \rbag, z_i)$ for $i = 1, \dots, n$, and generates conformal p-values
$$p_n := \frac{|\{i \le n : \alpha_i < \alpha_n\}| + \tau_n |\{i \le n : \alpha_i = \alpha_n\}|}{n},$$
where $\tau_1, \dots, \tau_N$ are i.i.d. $\mathrm{Unif}[0, 1]$ independent of $(z_1, \dots, z_N)$.

For any $n \ge 1$, the density of $p_n$ given $(z_1, \dots, z_n)$ with respect to Lebesgue measure on $[0, 1]$ is constant on each of the $n$ subintervals
$$I_{n, j} := \bigl[j/n, (j+1)/n\bigr), \quad j = 0, \dots, n-2, \qquad I_{n, n-1} := [(n-1)/n, 1],$$
taking the value $n / k$ on each bin $j \in \{n_*, \dots, n^* - 1\}$ (where $n_* = |\{i : \alpha_i < \alpha_n\}|$, $n^* = |\{i : \alpha_i \le \alpha_n\}|$, and $k = n^* - n_*$), and $0$ otherwise.

Thus the distribution of the binned p-value vector $(b_1, \dots, b_N) \in \prod_{n=1}^N \{0, \dots, n-1\}$ determines the exact KL divergence
$$D(A_* Q \| U_N) = \sum_{b \in \prod_{n=1}^N \{0, \dots, n-1\}} P_{A_* Q}(b) \log\!\bigl(N! \cdot P_{A_* Q}(b)\bigr),$$
with the convention $0 \log 0 = 0$.

---

## Theorem 1 (Extension of eq. (8) and existence of an optimal pair $(A^*, B^*)$)

For every finite alphabet $\mathcal{Z}$, finite horizon $N \in \mathbb{N}$, and probability measure $Q$ on $\mathcal{Z}^N$, the conformal p-value distribution $A_* Q$ depends on $A$ only through the finite collection of total preorders induced by $A$ on each bag of size $2 \le n \le N$ (since for $n = 1$, $p_1 = \tau_1 \sim \mathrm{Unif}[0, 1]$ identically).

Consequently, the set of distinct pushforwards $\{A_* Q : A \text{ a conformity measure}\}$ is finite and nonempty. By Vovk's Theorem 3.2 (eq. (8)), for every fixed $A$,
$$\sup_{B} \mathbb{E}_Q(\log S_{A, B}(N)) = D(A_* Q \| U_N),$$
attained by the Bayes–Kelly betting martingale $B^*_A$. Taking the supremum over $A$ yields
$$\sup_{A, B} \mathbb{E}_Q(\log S_{A, B}(N)) = \max_{A \in \mathcal{A}_{\mathrm{fin}}} D(A_* Q \| U_N) = \mathbb{E}_Q(\log S_{A^*, B^*_{A^*}}(N)),$$
where $A^*$ maximizes $D(A_* Q \| U_N)$ over the finite set $\mathcal{A}_{\mathrm{fin}}$ of bag preorder families. $\square$

---

## Theorem 2 (Failure of this greedy rule for optimal conformity measures on $\mathcal{Z} = \{0, 1, 2\}, N = 3$)

For $\mathcal{Z} = \{0, 1, 2\}$ and $N = 3$, define the probability distribution $Q$ on $\mathcal{Z}^3$ by
$$Q\bigl((1, 0, 2)\bigr) = \frac{1}{2}, \qquad Q\bigl((0, 1, 0)\bigr) = \frac{1}{4}, \qquad Q\bigl((2, 0, 1)\bigr) = \frac{1}{4},$$
and $Q(z) = 0$ for all other $z \in \mathcal{Z}^3$.

On the support of $Q$, the only relevant bags are:
- Size 2: $\{0, 1\}$ (appearing in $(1, 0, 2)$ and $(0, 1, 0)$) and $\{0, 2\}$ (appearing in $(2, 0, 1)$).
- Size 3: $\{0, 1, 2\}$ (appearing in $(1, 0, 2)$ with $z_3 = 2$ and $(2, 0, 1)$ with $z_3 = 1$) and $\{0, 0, 1\}$ (appearing in $(0, 1, 0)$ with $z_3 = 0$).

A conformity measure $A$ induces on the size-2 bags a pair $(r_{01}, r_{02}) \in \{<, >, =\}^2$ (9 choices in total, allowing arbitrary ties), where $r_{0x}$ denotes the comparison between $A(\lbag 0, x \rbag, 0)$ and $A(\lbag 0, x \rbag, x)$.

### Step 1: Step-2 KL divergence for all 9 choices of $(r_{01}, r_{02})$

Write $m_0 := P(b_2 = 0)$ and $m_1 := P(b_2 = 1) = 1 - m_0$, so $D((A_* Q)_2 \| U_1) = m_0 \log(2 m_0) + m_1 \log(2 m_1)$:

| $(r_{01}, r_{02})$ | $(m_0, m_1)$ | $D((A_* Q)_2 \| U_1)$ |
|---|---|---|
| $(<, <)$ | $(3/4, 1/4)$ | $\frac{3}{4}\log 3 - \log 2 \approx 0.130812$ |
| $(>, >)$ | $(1/4, 3/4)$ | $\frac{3}{4}\log 3 - \log 2 \approx 0.130812$ |
| $(<, >)$ | $(1/2, 1/2)$ | $0$ |
| $(>, <)$ | $(1/2, 1/2)$ | $0$ |
| $(<, =)$ | $(5/8, 3/8)$ | $\frac{5}{8}\log 5 + \frac{3}{8}\log 3 - 2\log 2 \approx 0.031584$ |
| $(>, =)$ | $(3/8, 5/8)$ | $\frac{5}{8}\log 5 + \frac{3}{8}\log 3 - 2\log 2 \approx 0.031584$ |
| $(=, <)$ | $(5/8, 3/8)$ | $\frac{5}{8}\log 5 + \frac{3}{8}\log 3 - 2\log 2 \approx 0.031584$ |
| $(=, >)$ | $(3/8, 5/8)$ | $\frac{5}{8}\log 5 + \frac{3}{8}\log 3 - 2\log 2 \approx 0.031584$ |
| $(=, =)$ | $(1/2, 1/2)$ | $0$ |

Thus the unique step-2-optimal conformity choices (up to swapping bin 0 and bin 1) are $(<, <)$ and $(>, >)$, achieving $\frac{3}{4}\log 3 - \log 2 \approx 0.130812$.

### Step 2: Upper bound on total 3-step KL for every greedy choice $(<, <)$ or $(>, >)$

Consider $(r_{01}, r_{02}) = (<, <)$ (the case $(>, >)$ is identical by swapping $b_2 = 0$ and $b_2 = 1$). Then:
- $(1, 0, 2)$ (mass $1/2$) maps to $b_2 = 0$ and a single bin $j_2 \in \{0, 1, 2\}$ (depending on $A_3(\lbag 0, 1, 2 \rbag, \cdot)$).
- $(2, 0, 1)$ (mass $1/4$) maps to $b_2 = 0$ and a bin $j_1 \in \{0, 1, 2\}$.
- $(0, 1, 0)$ (mass $1/4$) maps to $b_2 = 1$ and spreads its mass uniformly over a set $S \subseteq \{0, 1, 2\}$ of size $k \in \{1, 2, 3\}$ (actually $k \in \{2, 3\}$ since there are two copies of $0$ in $\lbag 0, 0, 1 \rbag$).

- Consider all possible ties on $\lbag 0, 1, 2 \rbag$:
  - All three distinct (no ties): $(1, 0, 2)$ and $(2, 0, 1)$ land in distinct bins, so row $b_2 = 0$ is a permutation of $(1/2, 1/4, 0)$. Its contribution to $\sum p \log(6p)$ is
    $$\frac{1}{2}\log 3 + \frac{1}{4}\log\frac{3}{2} = \frac{3}{4}\log 3 - \frac{1}{4}\log 2 \approx 0.650672.$$
  - Tie between $0$ and $1$ (distinct from $2$): $(1, 0, 2)$ puts mass $1/2$ in a single bin and $(2, 0, 1)$ spreads $(1/8, 1/8)$ over the other two bins, giving a permutation of $(1/2, 1/8, 1/8)$. Its contribution is
    $$\frac{1}{2}\log 3 + 2 \cdot \frac{1}{8}\log\frac{3}{4} = \frac{3}{4}\log 3 - \frac{1}{2}\log 2 \approx 0.477386 < \frac{3}{4}\log 3 - \frac{1}{4}\log 2.$$
  - Tie between $1$ and $2$ (distinct from $0$): $(1, 0, 2)$ spreads $(1/4, 1/4)$ and $(2, 0, 1)$ spreads $(1/8, 1/8)$ over the same two bins, giving a permutation of $(3/8, 3/8, 0)$. Its contribution is
    $$2 \cdot \frac{3}{8}\log\frac{9}{4} = \frac{3}{2}\log 3 - \frac{3}{2}\log 2 \approx 0.608198 < \frac{3}{4}\log 3 - \frac{1}{4}\log 2$$
    (since $3^3 = 27 < 32 = 2^5$).
  - Tie between $0$ and $2$ (distinct from $1$), or all three tied: row $b_2 = 0$ is $(1/4, 1/4, 1/4)$, contributing
    $$3 \cdot \frac{1}{4}\log\frac{3}{2} = \frac{3}{4}\log 3 - \frac{3}{4}\log 2 \approx 0.304099 < \frac{3}{4}\log 3 - \frac{1}{4}\log 2.$$
- On row $b_2 = 1$, $(0, 1, 0)$ has two copies of $0$, so it spreads mass $1/4$ uniformly over either 2 bins (giving a permutation of $(1/8, 1/8, 0)$) or 3 bins (giving $(1/12, 1/12, 1/12)$):
  - 2 bins: $2 \cdot \frac{1}{8}\log\frac{3}{4} = \frac{1}{4}\log 3 - \frac{1}{2}\log 2 \approx -0.071921$.
  - 3 bins: $3 \cdot \frac{1}{12}\log\frac{1}{2} = -\frac{1}{4}\log 2 \approx -0.173287 < \frac{1}{4}\log 3 - \frac{1}{2}\log 2$ (since $2 < 3$).
- Therefore, the exact maximum of $D(A_* Q \| U_2)$ over ALL step-2-optimal $A_2$ and ALL step-3 preorders $A_3$ (including all ties on both $\lbag 0, 1, 2 \rbag$ and $\lbag 0, 0, 1 \rbag$) is:
  $$\left(\frac{3}{4}\log 3 - \frac{1}{4}\log 2\right) + \left(\frac{1}{4}\log 3 - \frac{1}{2}\log 2\right) = \log 3 - \frac{3}{4}\log 2.$$

### Step 3: Exact 3-step KL for the non-greedy choice $(r_{01}, r_{02}) = (<, >)$

Choose $(r_{01}, r_{02}) = (<, >)$ (so $D((A_* Q)_2 \| U_1) = 0$), and at step 3 choose:
- On $\lbag 0, 1, 2 \rbag$: $0 < 1 < 2$ (so $z_3 = 2$ lands in bin $2$, $z_3 = 1$ lands in bin $1$).
- On $\lbag 0, 0, 1 \rbag$: $1 < 0$ (so $z_3 = 0$ spreads uniformly over bins $\{1, 2\}$).

Then the joint distribution of $(b_2, b_3)$ is:
- $b_2 = 0$: $(0, 0, 1/2)$ (from $(1, 0, 2)$).
- $b_2 = 1$: $(0, 3/8, 1/8)$ (from $(2, 0, 1)$ giving $(0, 1/4, 0)$ and $(0, 1, 0)$ giving $(0, 1/8, 1/8)$).

Check sums: $1/2 + 3/8 + 1/8 = 1$. Its exact KL divergence from $\mathrm{Unif}(\{0, 1\} \times \{0, 1, 2\})$ is:
$$D(A^*_* Q \| U_2) = \frac{1}{2}\log 3 + \frac{3}{8}\log\frac{9}{4} + \frac{1}{8}\log\frac{3}{4} = \frac{11}{8}\log 3 - \log 2.$$

### Step 4: Exact strict gap

$$D(A^*_* Q \| U_2) - \max_{A_2 \text{ greedy}, A_3} D(A_* Q \| U_2) = \left(\frac{11}{8}\log 3 - \log 2\right) - \left(\log 3 - \frac{3}{4}\log 2\right) = \frac{3}{8}\log 3 - \frac{1}{4}\log 2 = \frac{1}{8}\log\frac{27}{4} > 0,$$
since $27 > 4$. $\square$

## What Lean proves

`greedy_conformity_strictly_suboptimal` holds the gap of Theorem 2, and `no_pair_optimal_at_both_2_and_3` says that no pair $(A, B)$ is optimal at step 2 and at step 3 at once. `vovk_optimal_pair_exists` holds the maximum over a finite family together with formula (8). That only finitely many rankings matter, and that the bets may be taken constant on each rank, is on paper.
