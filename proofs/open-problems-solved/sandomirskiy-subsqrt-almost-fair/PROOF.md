# Proof: An almost-fair repeated game with $V_N(p) = \Theta(\log N)$

## 1. Construction

Let $I = \{0, 1, 2, 3\}$, $J = \{0, 1, 2\}$, $K = \{0, 1\}$, and define the stage payoff matrices:
$$A^0 = \begin{pmatrix} 0 & -1 & 0 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}, \qquad A^1 = \begin{pmatrix} 1 & 0 & 1 \\ -1 & 0 & -2 \\ 0 & -1 & 1 \\ 0 & 0 & 0 \end{pmatrix}.$$

For any prior $p = \mathbb{P}(k = 1) \in [0, 1]$ and any mixed strategy $y = (y_0, y_1, y_2) \in \Delta(J)$ (so $y_0 + y_1 + y_2 = 1$), the expected stage payoff vector $A^p y$ is:
$$(A^p y)_0 = p - y_1, \qquad (A^p y)_1 = y_1 - y_2 - p, \qquad (A^p y)_2 = y_2 - p y_1, \qquad (A^p y)_3 = 0.$$

## 2. Almost-fairness ($u(p) = 0$ for all $p \in [0, 1]$)

- Player 1 guarantees at least $0$ by playing row $3$, which is identically zero.
- Player 2 guarantees at most $0$ by playing $y = (1 - p, p, 0) \in \Delta(J)$, giving $A^p y = (0, 0, -p^2, 0) \le 0$.

Thus $u(p) = 0$ for all $p \in [0, 1]$. Notice that the set of optimal strategies of Player 2 in $\Gamma_1^{\mathrm{NR}}(p)$ is
$$Y^*(p) = \{(y_0, y_1, y_2) \in \Delta(J) : p \le y_1 \le p + y_2,\; y_2 \le p y_1\},$$
so every $y \in Y^*(p)$ satisfies $p \le y_1 \le p / (1 - p)$ for $p \in [0, 1/2]$: a quadratic pinch as $p \to 0$ and a linear pinch as $p \to 1$.

## 3. Upper bound: $V_N(p) \le 8 \ln N + 26$

Fix $\varepsilon \in (0, 1/2]$ and define the concave potential $H_\varepsilon : [0, 1] \to \mathbb{R}_{\ge 0}$ by
$$H_\varepsilon(p) = 8 h_\varepsilon(p) + 16 w(1 - p),$$
where
$$h_\varepsilon(p) = \begin{cases} p/\varepsilon & p \le \varepsilon, \\ 1 + \ln(p/\varepsilon) & p > \varepsilon, \end{cases} \qquad w(r) = \begin{cases} 0 & r \le 0, \\ -r \ln r & r > 0. \end{cases}$$
Let $H_\varepsilon'(p) = 8 h_\varepsilon'(p) - 16 w'(1 - p)$ be the tangent slope ($h_\varepsilon'(p) = 1/\varepsilon$ for $p \le \varepsilon$ and $1/p$ for $p > \varepsilon$; $w'(r) = -1 - \ln r$ for $r > 0$). Both $h_\varepsilon$ and $w$ have nonnegative Bregman divergences:
$$D_{h_\varepsilon}(q \| p) = h_\varepsilon(p) + h_\varepsilon'(p)(q - p) - h_\varepsilon(q) \ge 0, \qquad D_w(s \| r) = w(r) + w'(r)(s - r) - w(s) \ge 0.$$

Define Player 2's response $y^*_\varepsilon(p) \in \Delta(J)$ by:
- If $p \le \varepsilon$: $y^*_\varepsilon(p) = (1, 0, 0)$, giving $(A^q y^*_\varepsilon(p))_i \le q \le 8 D_{h_\varepsilon}(q \| p) + 2\varepsilon$.
- If $\varepsilon < p \le 1/2$: $y^*_\varepsilon(p) = (1 - y_1 - y_2, y_1, y_2)$ with $y_1 = p + p^2/4$ and $y_2 = p^2/2$. Then $(A^q y^*_\varepsilon(p))_i \le \max(0, |q - p| - p^2/4)$. For $q > \varepsilon$, setting $u = q/p$ gives $D_{h_\varepsilon}(q \| p) = u - 1 - \ln u$ and
  $$p|u - 1| - \frac{p^2}{4} \le 4(u - 1 - \ln u) \qquad \forall p \in (0, 1/2],\; u > 0.$$
  (For $u \in (0, 2]$, the LHS is at most $(u - 1)^2 \le 4(u - 1 - \ln u)$; for $u > 2$, it is at most $(u-1)/2 \le 4(u - 1 - \ln u)$.) For $q \le \varepsilon$, monotonicity of $q \mapsto D_{h_\varepsilon}(q \| p)$ on $[0, \varepsilon]$ yields $D_{h_\varepsilon}(q \| p) \ge D_{h_\varepsilon}(\varepsilon \| p)$, so $|q - p| - p^2/4 \le (p - \varepsilon - p^2/4) + \varepsilon \le 4 D_{h_\varepsilon}(q \| p) + \varepsilon$.
- If $1/2 < p < 1$: set $r = 1 - p$, $s = 1 - q$, $y_1 = p + r/8$, $y_2 = r/4$. Then $(A^q y^*_\varepsilon(p))_i \le \max(0, |q - p| - r/8)$. Setting $u = s/r$ gives $D_w(s \| r) = r(u \ln u - u + 1)$ and $|u - 1| - 1/8 \le 16(u \ln u - u + 1)$ for all $u > 0$ (and at $s = 0$, $r \le 16 r$).

Thus for every $p, q \in [0, 1]$ (with $q = 1$ if $p = 1$) and every $i \in I$,
$$(A^q y^*_\varepsilon(p))_i \le H_\varepsilon(p) + H_\varepsilon'(p)(q - p) - H_\varepsilon(q) + 2\varepsilon.$$
Against any behavioral strategy $\sigma$ of Player 1, Player 2 computes the Bayesian posterior $p^{(n)}$ and plays $y^*_\varepsilon(p^{(n)})$. Since $\mathbb{E}[p^{(n+1)} \mid h_n] = p^{(n)}$, the linear term cancels and the sum telescopes:
$$G_N(p, \sigma, \tau) \le H_\varepsilon(p) + 2 N \varepsilon.$$
Setting $\varepsilon = 1/N$ (for $N \ge 2$) yields $V_N(p) \le 8(1 + \ln N) + 16 + 2 = 8 \ln N + 26$. For $N = 1$, $|A^k_{i,j}| \le 2$ gives $V_1(p) \le 2 \le 26$.

## 4. Lower bound: $V_N(p) = \Omega(\log N)$

For any $p \in (0, 1/16]$, define the **3-branch split**:
$$q_-(p) = p - 4p^2, \qquad q_+(p) = p + \frac{8p^2}{1 - q_-(p)}, \qquad a_0(p) = \frac{1 - q_-(p)}{3 - q_-(p)}, \qquad a_1(p) = \frac{1}{3 - q_-(p)}.$$
Player 1 plays action $0$ with marginal probability $a_0(p)$ and posterior $q_+(p)$, and actions $1$ and $2$ each with marginal probability $a_1(p)$ and posterior $q_-(p)$. Check:
1. **Exact martingale:** $a_0 q_+ + 2 a_1 q_- = p$.
2. **Exact cancellation of $y_1, y_2$:** For every $y \in \Delta(J)$,
   $$a_0 (A^{q_+} y)_0 + a_1 (A^{q_-} y)_1 + a_1 (A^{q_-} y)_2 = \frac{q_+ - q_- - q_- q_+}{3 - q_-} \ge 2p^2.$$
3. **Log-drop bound:** Using $t - \ln(1 + t) \le t^2$ for $t \ge -1/2$,
   $$\ln p - \mathbb{E}[\ln q] \le \frac{(q_+ - p)(p - q_-)}{p^2} \le 48p^2,$$
   so expected stage payoff $\ge \frac{1}{24}(\ln p - \mathbb{E}[\ln q])$.
4. **Inverse-square drift:** Since $q \le 2p$ on both branches,
   $$\mathbb{E}[q^{-2}] - p^{-2} \ge \frac{(q_+ - p)(p - q_-)}{2p^4} \ge 1.$$

Fix $\varepsilon > 0$ and let $\sigma_{\mathrm{low}}(\varepsilon)$ repeat the 3-branch split while $\varepsilon < p \le 1/16$, and play row $3$ (payoff $0$) once stopped at time $\tau$. By induction on $N$:
- $G_N(p, \sigma_{\mathrm{low}}, \tau) \ge \frac{1}{24}(\ln p - \mathbb{E}[\ln p_{\tau \wedge N}])$ for every $\tau$.
- $\mathbb{E}[\tau \wedge N] \le \mathbb{E}[p_{\tau \wedge N}^{-2}] - p^{-2} \le 2\varepsilon^{-2}$ (since every stopped state satisfies $p_{\tau \wedge N} \ge \frac{3}{4}\varepsilon$).
- By Markov's inequality, $\mathbb{P}(\tau > N) \le \frac{1}{N}\mathbb{E}[\tau \wedge N] \le \frac{2}{N \varepsilon^2}$.
- Pointwise on $[\frac{3}{4}\varepsilon, 1]$ (with $\varepsilon < 1$): $\ln q \le (\ln \varepsilon)(1 - 16q - \mathbf{1}_{(\varepsilon, 1/16]}(q))$, so taking expectation gives
  $$\mathbb{E}[\ln p_{\tau \wedge N}] \le (\ln \varepsilon)\big(1 - 16p - \mathbb{P}(\tau > N)\big).$$

For $N \ge 4096$, set $p = 1/64$ and $\varepsilon = 4 / \sqrt{N} \in (0, 1/16]$. Then $\mathbb{P}(\tau > N) \le 1/8$, so $1 - 16p - \mathbb{P}(\tau > N) \ge 1/2$, and
$$V_N\!\left(\tfrac{1}{64}\right) \ge \frac{1}{24}\left(-6\ln 2 - \frac{1}{2}\left(2\ln 2 - \frac{1}{2}\ln N\right)\right) = \frac{1}{96}\ln N - \frac{7\ln 2}{24} \ge \frac{1}{96}\ln N - 1.$$
For $1 \le N < 4096$, $\frac{1}{96}\ln N - 1 < 0 \le V_N(1/64)$.

Finally, for any interior prior $p \in (0, 1)$, a single stage-0 split into posterior $1/64$ (with probability $c(p) = \min(64p, \frac{64}{63}(1 - p)) > 0$) and a boundary state (payoff $\ge -2$ at stage $0$) gives
$$V_N(p) \ge c(p) V_{N-1}\!\left(\tfrac{1}{64}\right) - 2 \ge c(p)\left(\frac{1}{96}\ln(N-1) - 1\right) - 2.$$

## 5. Conclusion

For every $p \in (0, 1)$, $V_N(p) \to +\infty$ and $0 \le V_N(p)/\sqrt{N} \le (8\ln N + 26)/\sqrt{N} \to 0$ as $N \to \infty$.
