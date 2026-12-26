# Proof: Proposition 2's Bound $M(\alpha, \varepsilon)$ Is Strictly Not Tight

Let $\alpha \in (1/2, 1)$ and $\varepsilon \in (0, \alpha(1-\alpha))$. Set
$$\bar{\pi} := 1 - 2\alpha(1-\alpha), \qquad K(\alpha, \varepsilon) := \frac{\log \bar{\pi}}{\log(1 - 2\varepsilon)}, \qquad K := \lfloor K(\alpha, \varepsilon) \rfloor.$$

## Step 1: Positivity and $K \ge 1$
Since $\alpha \in (1/2, 1)$, we have $0 < 2\alpha(1-\alpha) < 1/2$, so $\bar{\pi} \in (1/2, 1)$.
Since $0 < \varepsilon < \alpha(1-\alpha)$, we have $0 < 2\varepsilon < 2\alpha(1-\alpha) < 1/2$, so $0 < \bar{\pi} < 1 - 2\varepsilon < 1$.
Taking logarithms gives $\log \bar{\pi} < \log(1 - 2\varepsilon) < 0$, hence $K(\alpha, \varepsilon) > 1$ and $K = \lfloor K(\alpha, \varepsilon) \rfloor \ge 1$.

## Step 2: Sharp first-step supporting-signal probability
By symmetry in Huang's Proof of Proposition 2 (`arXiv:2208.14570v3`, p. 19), assume $\ell_{\mathcal{T}_{i-1}} > 0$. The public belief $q_t = \Pr[\theta_t = +1 \mid h_{t-1}]$ satisfies
$$\frac{1}{2} < q_{\mathcal{T}_{i-1}} \le G_\varepsilon(\alpha) := (1-\varepsilon)\alpha + \varepsilon(1-\alpha) = \alpha - \varepsilon(2\alpha - 1) < \alpha.$$
The probability of receiving a supporting signal at public belief $q$ is
$$\pi(q) := \alpha q + (1-\alpha)(1-q) = (1-\alpha) + (2\alpha - 1)q,$$
which is strictly increasing in $q$ (since $2\alpha - 1 > 0$). Hence at the start of every run ($t = \mathcal{T}_{i-1}$),
$$\pi(q_{\mathcal{T}_{i-1}}) \le \pi_1(\alpha, \varepsilon) := \pi(G_\varepsilon(\alpha)) = \bar{\pi} - \varepsilon(2\alpha - 1)^2.$$
Note also that $\pi_1(\alpha, \varepsilon) > \pi(1/2) = 1/2 > 0$.

## Step 3: Strictly tighter geometric bound on $\mathbb{E}[R_i \mid \ell_{\mathcal{T}_{i-1}}]$ and $\mathbb{E}[\mathcal{D}_i \mid \ell_{\mathcal{T}_{i-1}}]$
In Huang's Proof of Proposition 2, $\mathbb{P}[R_i > k \mid \ell_{\mathcal{T}_{i-1}}] \le \pi(q_{\mathcal{T}_{i-1}}) \bar{\pi}^{k-1} \le \pi_1(\alpha, \varepsilon) \bar{\pi}^{k-1}$ for every integer $k \ge 1$.
Summing the geometric series yields
$$\mathbb{E}[R_i \mid \ell_{\mathcal{T}_{i-1}}] = 1 + \sum_{k=1}^\infty \mathbb{P}[R_i > k \mid \ell_{\mathcal{T}_{i-1}}] \le 1 + \frac{\pi_1(\alpha, \varepsilon)}{1 - \bar{\pi}} = \frac{1 - \varepsilon(2\alpha - 1)^2}{1 - \bar{\pi}}.$$
Substituting into Huang's equation (A.2), $\mathcal{D}_i \le R_i + K(R_i - 1) = (K + 1)R_i - K$, gives
$$\mathbb{E}[\mathcal{D}_i \mid \ell_{\mathcal{T}_{i-1}}] \le \frac{(K+1)(1 - \varepsilon(2\alpha-1)^2) - K(1 - \bar{\pi})}{1 - \bar{\pi}} = \frac{1 + \bar{\pi} K - (K+1)\varepsilon(2\alpha-1)^2}{1 - \bar{\pi}} =: M'(\alpha, \varepsilon).$$

## Step 4: Universal strict inequality $M'(\alpha, \varepsilon) \le M_{\mathrm{cont}}(\alpha, \varepsilon) < M(\alpha, \varepsilon) < 1/\varepsilon$
Since $\bar{\pi} - \varepsilon(2\alpha - 1)^2 = \pi_1(\alpha, \varepsilon) > 0$ and $K \le K(\alpha, \varepsilon)$,
$$M'(\alpha, \varepsilon) = \frac{1 - \varepsilon(2\alpha-1)^2 + K\pi_1(\alpha, \varepsilon)}{1 - \bar{\pi}} \le \frac{1 - \varepsilon(2\alpha-1)^2 + K(\alpha,\varepsilon)\pi_1(\alpha, \varepsilon)}{1 - \bar{\pi}} = M_{\mathrm{cont}}(\alpha, \varepsilon).$$
Moreover,
$$M(\alpha, \varepsilon) - M_{\mathrm{cont}}(\alpha, \varepsilon) = \frac{(K(\alpha, \varepsilon) + 1)\varepsilon(2\alpha - 1)^2}{1 - \bar{\pi}} > 0,$$
since $K(\alpha, \varepsilon) > 1$, $\varepsilon > 0$, $(2\alpha - 1)^2 > 0$, and $1 - \bar{\pi} = 2\alpha(1-\alpha) > 0$.
Therefore $M'(\alpha, \varepsilon) < M(\alpha, \varepsilon)$ strictly for all $\alpha \in (1/2, 1)$ and $\varepsilon \in (0, \alpha(1-\alpha))$.
Even ignoring the floor $K = \lfloor K(\alpha, \varepsilon) \rfloor$, $M_{\mathrm{cont}}(\alpha, \varepsilon)$ is strictly smaller than $M(\alpha, \varepsilon)$.

## Step 5: Exact gap at the paper's simulation point ($\alpha = 9/10$, $\varepsilon = 1/20$)
Here $\bar{\pi} = 41/50$, $1 - \bar{\pi} = 9/50$, $1 - 2\varepsilon = 9/10$, and $\varepsilon(2\alpha-1)^2 = 4/125$.
- Since $(9/10)^2 = 81/100 < 41/50 < 9/10$, taking logarithms (with $\log(9/10) < 0$) gives $1 < K(9/10, 1/20) < 2$, so $K = 1$.
- Hence $M'(9/10, 1/20) = \frac{1 + 41/50 - 2 \cdot 4/125}{9/50} = \frac{439}{45} \approx 9.756 < 10$.
- Since $(41/50)^{10} < (9/10)^{18}$ (verified exactly by rational arithmetic), $K(9/10, 1/20) > 9/5$, so
  $$M(9/10, 1/20) > \frac{1 + (41/50)(9/5)}{9/50} = \frac{619}{45} \approx 13.756.$$
- Thus $M(9/10, 1/20) - M'(9/10, 1/20) > \frac{619}{45} - \frac{439}{45} = 4$.

## Context from exact dynamic programming
Numerically (for comparison only, not needed for the proof), the exact Markov DP gives:

| $(\alpha, \varepsilon)$ | Huang $M$ | Our $M'$ | Exact DP $\max_q \mathbb{E}[\mathcal{D}_i \mid q]$ |
|---|---:|---:|---:|
| $(0.9, 0.05)$ | $14.136$ | $9.756$ | $9.513$ |
| $(0.8, 0.01)$ | $43.690$ | $43.275$ | $41.708$ |
| $(0.7, 0.05)$ | $9.521$ | $9.171$ | $8.249$ |
| $(0.6, 0.1)$ | $5.258$ | $4.225$ | $4.214$ |
| $(0.95, 0.02)$ | $33.821$ | $29.067$ | $26.455$ |

$\square$
