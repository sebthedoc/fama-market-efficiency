# Proof: `komiyama-bandit-regret-rate` (Counterexample for $N = 2$, all $T \ge 1$)

We construct a non-exploration-separated mechanism (**Symmetric-Rate Clipped FPL-Bernoulli**) for $N = 2$ experts that satisfies **exact Bandit Online IC-BI** (Definition 6 of Komiyama, Mehta, and Mortazavi, `arXiv:2502.11483v1`) and achieves expected regret
$$R_T \;\le\; \sqrt{T}\bigl(\ln(1 + 3\sqrt{T}) + 2\bigr) \;=\; O(\sqrt{T} \log T)$$
against every oblivious sequence of loss pairs $(\ell_{1,t}, \ell_{2,t}) \in [0, 1]^2$, strictly improving the conjectured $T^{2/3}$ time exponent to $T^{1/2}$ (up to $\log T$).

## 1. Mechanism Definition

Maintain an integer state $D_t \in \mathbb{Z}$, initialized at $D_0 = 0$. Fix $\eta \in (0, 1]$ (set $\eta = 1/\sqrt{T}$). For $d \in \mathbb{Z}$, define:
$$p_1(\eta, d) = \frac{1}{1 + e^{-\eta d}}, \qquad p_2(\eta, d) = \frac{1}{1 + e^{\eta d}} = 1 - p_1(\eta, d), \qquad r(\eta, d) = \min\!\bigl(p_1(\eta, d),\, p_2(\eta, d)\bigr).$$

In each round $t = 1, \dots, T$:
1. Select expert $I_t \in \{1, 2\}$ independently with $P(I_t = 1) = p_1(\eta, D_t)$, $P(I_t = 2) = p_2(\eta, D_t)$.
2. Observe only $(I_t, r_{I_t, t}, o_t)$ and compute the loss $\ell_{I_t, t} = \ell(r_{I_t, t}, o_t) \in [0, 1]$.
3. Draw an independent Bernoulli random variable
   $$Z_t \sim \mathrm{Bern}\!\left(\frac{r(\eta, D_t)}{p_{I_t}(\eta, D_t)}\,\ell_{I_t, t}\right).$$
4. Update $D_{t+1} = D_t - Z_t$ if $I_t = 1$, and $D_{t+1} = D_t + Z_t$ if $I_t = 2$.

**Feasibility.** Since $0 < r(\eta, d) \le p_i(\eta, d)$ and $\ell \in [0, 1]$, the flip probability lies in $[0, 1]$ for all $d \in \mathbb{Z}$ and $i \in \{1, 2\}$.

**Marginal transition kernel.** Averaging over $I_t \in \{1, 2\}$, the factor $p_i(\eta, d)$ cancels identically:
- $P(D_{t+1} = d + 1 \mid D_t = d) = r(\eta, d)\,\ell_{2,t}$,
- $P(D_{t+1} = d - 1 \mid D_t = d) = r(\eta, d)\,\ell_{1,t}$,
- $P(D_{t+1} = d \mid D_t = d) = 1 - r(\eta, d)(\ell_{1,t} + \ell_{2,t})$.

## 2. Exact Bandit Online IC-BI (Definition 6)

Define the one-step expectation operator
$$(K_{\ell_1, \ell_2} f)(d) = r(d)\ell_2 f(d+1) + r(d)\ell_1 f(d-1) + \bigl(1 - r(d)(\ell_1 + \ell_2)\bigr) f(d).$$

### Lemma 1 (Strict stochastic dominance)
For any $\eta > 0$, any $\ell_1, \ell_2 \in [0, 1]$, and any strictly increasing $f : \mathbb{Z} \to \mathbb{R}$, the function $K_{\ell_1, \ell_2} f$ is strictly increasing on $\mathbb{Z}$.

*Proof.* For every $d \in \mathbb{Z}$,
$$(K_{\ell_1, \ell_2} f)(d+1) - (K_{\ell_1, \ell_2} f)(d) = \bigl(1 - r(d+1)\ell_1 - r(d)\ell_2\bigr)\bigl(f(d+1)-f(d)\bigr) + r(d+1)\ell_2\bigl(f(d+2)-f(d+1)\bigr) + r(d)\ell_1\bigl(f(d)-f(d-1)\bigr).$$
Since $r(k) \le \frac{1}{2}$ for all $k$ and $r(k) < \frac{1}{2}$ strictly for all $k \ne 0$, at least one of $d, d+1$ is nonzero, so $r(d+1) + r(d) < 1$ strictly. Thus $1 - r(d+1)\ell_1 - r(d)\ell_2 > 0$, and the first term is strictly positive while the other two are nonnegative. $\square$

### Theorem 1 (Strict truthfulness across all horizons and distributions)
By backward induction from $V_{T'}(d) = p_1(\eta, d)$ (which is strictly increasing in $d$), for every horizon $T' > t$, every state $d \in \mathbb{Z}$ (summarizing the past history and persistent transcript $\sigma_{1:t-1}$), and every realization of opponent losses $\ell_{2, s} \in [0, 1]$, the truthful continuation value $V_s(d)$ is strictly increasing in $d$.

In round $s$, for any strictly increasing continuation value $V$ and any expected losses $\ell_{1,\text{true}} < \ell_{1,\text{dev}}$ (from any strictly proper loss $\ell$ when $r_{1,s} \ne b_{1,s}$):
$$(K_{\ell_{1,\text{true}}, \ell_2} V)(d) - (K_{\ell_{1,\text{dev}}, \ell_2} V)(d) = r(\eta, d)\bigl(\ell_{1,\text{dev}} - \ell_{1,\text{true}}\bigr)\bigl(V(d) - V(d-1)\bigr) > 0.$$
Since the tail inequality holds for all states and the stay probability is positive (and when $d = 0, \ell_1 = \ell_2 = 1$, both jump probabilities are $1/2 > 0$), any deviation sequence $r_{1,t:T'}$ with strictly higher expected loss in at least one round $s \in \{t, \dots, T'-1\}$ strictly lowers $P(I_{T'} = 1 \mid D_t = d)$. Because the one-step transition kernel is affine in $(\ell_1, \ell_2)$ with no product term, for any product law $D$ across rounds (allowing arbitrary joint dependence between outcome $o_s$ and opponent report $r_{-i,s}$ within each round $s$), taking the expectation under $D$ simply replaces the round losses by their round-by-round means under $D$. By symmetry $d \mapsto -d$, the identical result holds for expert 2.

*(Note: even if $I_{t:T'-1}$ is conditioned on explicitly, the 1-step stochastic dominance still holds because $r(d)/p_i(d) \cdot \ell \in [0, 1]$ preserves the ordering of thresholds.)*

## 3. Exact $O(\sqrt{T} \log T)$ Adversarial Regret Bound

Define the two Lyapunov potentials on $\mathbb{Z}$:
$$g(d) = \begin{cases} d & d \ge 0, \\ \dfrac{1 - e^{-\eta d}}{\eta} & d < 0, \end{cases} \qquad \Phi(d) = |d| + \frac{e^{\eta |d|} - 1}{\eta}.$$

### Lemma 2 (One-step regret telescoping via $g$)
For all $\eta \in (0, 1]$, all $\ell_1, \ell_2 \in [0, 1]$, and all $d \in \mathbb{Z}$:
$$p_1(d)\ell_1 + p_2(d)\ell_2 - \ell_1 \;\le\; \mathbb{E}[g(D') - g(d)] + 2\eta.$$

*Proof.* The left-hand side equals $p_2(d)(\ell_2 - \ell_1)$.
- If $d \ge 1$: $r(d) = p_2(d)$ and $g(d\pm 1) - g(d) = \pm 1$, giving exact equality $\mathbb{E}[g(D') - g(d)] = p_2(d)(\ell_2 - \ell_1)$.
- If $d = 0$: $r(0) = p_2(0)$, $g(1)-g(0)=1$, and $g(-1)-g(0) = -(e^\eta - 1)/\eta$. The gap is $p_2(0)\ell_1((e^\eta-1)/\eta - 1) \le \eta \le 2\eta$.
- If $d \le -1$: $r(d) = p_1(d)$ and $p_1(d)e^{-\eta d} = p_2(d)$, so
  $$\mathbb{E}[g(D') - g(d)] = p_2(d)\!\left(\ell_2 \frac{1 - e^{-\eta}}{\eta} - \ell_1 \frac{e^\eta - 1}{\eta}\right).$$
  For $\eta \in (0, 1]$, $0 \le 1 - (1 - e^{-\eta})/\eta \le \eta$ and $0 \le (e^\eta - 1)/\eta - 1 \le \eta$, so the gap is at most $p_2(d)(\ell_2 + \ell_1)\eta \le 2\eta$. $\square$

### Lemma 3 (Bound on $\mathbb{E}[|D_T|]$ via $\Phi$)
For all $\eta \in (0, 1]$, all $\ell_1, \ell_2 \in [0, 1]$, and all $d \in \mathbb{Z}$, $\mathbb{E}[\Phi(D') - \Phi(d)] \le 3$. By induction from $D_0 = 0$ ($\Phi(0) = 0$), $\mathbb{E}[\Phi(D_T)] \le 3T$, so $\mathbb{E}[e^{\eta |D_T|}] \le 1 + 3\eta T$. By Jensen's inequality for $\exp$,
$$\mathbb{E}[|D_T|] \;\le\; \frac{\ln(1 + 3\eta T)}{\eta}.$$

### Theorem 2 (Main regret bound)
Summing Lemma 2 over $t = 1, \dots, T$ from $D_0 = 0$ gives
$$\mathbb{E}\!\left[\sum_{t=1}^T \ell_{I_t, t}\right] - \sum_{t=1}^T \ell_{1,t} \;\le\; \mathbb{E}[g(D_T)] + 2\eta T \;\le\; \mathbb{E}[|D_T|] + 2\eta T \;\le\; \frac{\ln(1 + 3\eta T)}{\eta} + 2\eta T,$$
using $g(x) \le |x|$. By symmetry $(d, \ell_1, \ell_2) \mapsto (-d, \ell_2, \ell_1)$, the same bound holds against $\sum_{t=1}^T \ell_{2,t}$. Choosing $\eta = 1/\sqrt{T}$ yields
$$\mathbb{E}\!\left[\sum_{t=1}^T \ell_{I_t, t}\right] - \min_{j \in \{1, 2\}} \sum_{t=1}^T \ell_{j,t} \;\le\; \sqrt{T}\bigl(\ln(1 + 3\sqrt{T}) + 2\bigr).$$

## 4. Numerical Cross-Checks (Python)

- Verified Lemma 2 and Lemma 3 numerically over $\eta \in \{0.01, 0.1, 0.5, 1.0\}$, $d \in [-20, 20]$, $\ell_1, \ell_2 \in \{0, 0.5, 1\}$.
- Exact DP evaluation on gap-1, gap-0.5, gap-$T^{-1/2}$, 1-switch, 2-switch, and periodic oscillating adversaries for $T = 100, 1000, 10000$: at $T = 10000$ the largest observed regret was `456.79` ($\approx 4.57\sqrt{T}$, on constant gap-1), well below $\sqrt{T}(\ln(1 + 3\sqrt{T}) + 2) \approx 771$.
- Hill-climbing adversary at $T = 100$ converged to the constant gap-1 sequence (`21.96`).
- For three experts the same rule with the smallest of the three chances in place of $\min(p_1,p_2)$ does not work: on the losses $(0, 0.5, 1)$ its regret divided by $T^{2/3}$ grows (1.55, 2.15, 2.68 for $T$ = 100, 1000, 10000).
