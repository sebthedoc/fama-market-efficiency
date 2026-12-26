# Every equilibrium with resale is efficient

**Claim.** Conjecture in footnote 22 of Babaioff, Immorlica, Li, and Lucier (*"Making Auctions Robust to Aftermarkets"*, `arXiv:2107.05853v2`, ITCS 2023, p. 30) is **true** for both the first-price auction and the all-pay auction.

Let $\nu$ be an atomless probability measure on $\mathbb{R}$ supported on $[0, H]$ ($0 \le H$) with CDF $F(v) = \nu((-\infty, v])$. (We do not require positive density on the support; the conjecture follows as a special case.) Consider any BNE of $M_C = G(M_1, \Gamma, M_2)$ for $M_1 \in \{\text{first-price}, \text{all-pay}\}$, any signaling protocol $\Gamma$, and any trade mechanism $M_2$ with voluntary participation (each buyer can always keep what the auction gave them) and weak budget balance. Let $\mu_1, \mu_2$ be the marginal distributions of the two buyers' equilibrium bids on $[0, \infty)$, let $u_1, u_2$ be their interim expected utilities in the combined market, and let $W(v_1, v_2)$ be the realized final welfare after $M_2$.

## Step 1: Quantile rearrangement

For each $i \in \{1, 2\}$, define the quantile function (generalized inverse CDF)
$$Q_i(q) = \inf \{b \ge 0 : \mu_i((-\infty, b]) \ge q\} \quad \text{for } q \in (0, 1),$$
and $Q_i(q) = 0$ outside $(0, 1)$. Define $\hat{b}_i(v) = Q_i(F(v))$.

1. Since $\nu$ is atomless, $F$ is continuous on $\mathbb{R}$. For every $t \in [0, 1]$, $\nu(\{v : F(v) \le t\}) = t$, and in particular $F(v) \in (0, 1)$ for $\nu$-a.e. $v$.
2. By right-continuity and monotonicity of $H_i(b) = \mu_i((-\infty, b])$, we have the Galois connection
   $$Q_i(q) \le b \iff q \le H_i(b) \qquad \text{for all } q \in (0, 1),\; b \ge 0.$$
3. Therefore, for every $b \ge 0$, $\nu(\{v : \hat{b}_i(v) \le b\}) = \nu(\{v : F(v) \le H_i(b)\}) = H_i(b) = \mu_i((-\infty, b])$, and for $b < 0$ both measures are $0$. Thus the pushforward $\nu \circ \hat{b}_i^{-1}$ equals $\mu_i$, and the product pushforward $(\nu \times \nu) \circ (\hat{b}_1, \hat{b}_2)^{-1}$ equals $\mu_1 \times \mu_2$.

## Step 2: Deviation lower bounds from voluntary participation

Fix $v \ge 0$ with $F(v) \in (0, 1)$, and let $b_0 = Q_2(F(v)) \ge 0$. For every $n \ge 1$, put $b_n = b_0 + \frac{1}{n+1} > b_0$. By the Galois connection,
$$F(v) \le H_2(b_0) = \mu_2((-\infty, b_0]) \le \mu_2((-\infty, b_n)).$$
Buyer 1 can deviate in $M_1$ to bid $b_n$, winning strictly whenever buyer 2 bids strictly less than $b_n$ (so with probability at least $\mu_2((-\infty, b_n))$), and retaining at least $v$ when winning and $0$ when losing in $M_2$ by voluntary participation.

- **First-price auction:** $u_1(v) \ge (v - b_n) \mu_2((-\infty, b_n))$. If $v \le b_0$, since bidding $0$ gives $u_1(v) \ge 0$, we already have $u_1(v) \ge 0 \ge (v - b_0) F(v)$. If $v > b_0$, then for $n$ with $v - b_n \ge 0$ we get $u_1(v) \ge (v - b_n) F(v)$, and letting $n \to \infty$ gives
  $$u_1(v) \ge (v - \hat{b}_2(v)) F(v).$$
- **All-pay auction:** $u_1(v) \ge v \mu_2((-\infty, b_n)) - b_n \ge v F(v) - b_n$. Letting $n \to \infty$ gives
  $$u_1(v) \ge v F(v) - \hat{b}_2(v).$$

By symmetry, the analogous bounds hold for $u_2(v)$ with $\hat{b}_1(v)$.

## Step 3: Revenue-surplus lower bound

By Fubini's theorem and the absence of atoms (so $\nu((-\infty, v)) = \nu((-\infty, v]) = F(v)$ and the diagonal $\{v_1 = v_2\}$ has $(\nu \times \nu)$-measure $0$),
$$\int \max(v_1, v_2)\,d(\nu \times \nu) = 2 \int v F(v)\,d\nu.$$

- **First-price auction:** Total auction payment is $\max(b_1, b_2)$, whose expectation under $\mu_1 \times \mu_2$ equals $\int \max(\hat{b}_1(v_1), \hat{b}_2(v_2))\,d(\nu \times \nu)$. By Fubini and the absence of atoms,
  $$\int \hat{b}_1(v) F(v)\,d\nu + \int \hat{b}_2(v) F(v)\,d\nu = \int \Big(\mathbf{1}_{v_2 < v_1}\hat{b}_1(v_1) + \mathbf{1}_{v_1 < v_2}\hat{b}_2(v_2)\Big)\,d(\nu \times \nu).$$
  Since $\hat{b}_1, \hat{b}_2 \ge 0$, the integrand is pointwise at most $\max(\hat{b}_1(v_1), \hat{b}_2(v_2))$ (on $\{v_2 < v_1\}$ it is $\hat{b}_1(v_1)$, on $\{v_1 < v_2\}$ it is $\hat{b}_2(v_2)$, and on $\{v_1 = v_2\}$ it is $0$). Therefore:
  $$\int u_1\,d\nu + \int u_2\,d\nu + \int \max(b_1, b_2)\,d(\mu_1 \times \mu_2) \ge 2 \int v F(v)\,d\nu = \int \max(v_1, v_2)\,d(\nu \times \nu).$$

- **All-pay auction:** Total auction payment is $b_1 + b_2$, whose expectation under $\mu_1 \times \mu_2$ is $\int b\,d\mu_1 + \int b\,d\mu_2 = \int \hat{b}_1\,d\nu + \int \hat{b}_2\,d\nu$. The quantile terms cancel identically:
  $$\int u_1\,d\nu + \int u_2\,d\nu + \int (b_1 + b_2)\,d(\mu_1 \times \mu_2) \ge 2 \int v F(v)\,d\nu = \int \max(v_1, v_2)\,d(\nu \times \nu).$$

## Step 4: Efficiency

By weak budget balance of $M_2$ (transfers in $M_2$ sum to $\ge 0$) and feasibility of the final allocation ($W(v_1, v_2) \le \max(v_1, v_2)$),
$$\int \max(v_1, v_2)\,d(\nu \times \nu) \le \int u_1\,d\nu + \int u_2\,d\nu + \int (\text{auction payments}) \le \int W\,d(\nu \times \nu) \le \int \max(v_1, v_2)\,d(\nu \times \nu).$$
Hence $\int W\,d(\nu \times \nu) = \int \max(v_1, v_2)\,d(\nu \times \nu)$. Since $\max(v_1, v_2) - W(v_1, v_2) \ge 0$ a.e. and has integral $0$, we conclude $W(v_1, v_2) = \max(v_1, v_2)$ for $(\nu \times \nu)$-almost every $(v_1, v_2)$. $\square$
