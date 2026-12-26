# Proof: Non-existence of Optimal Strategies for Player 1 in $\Gamma_\infty(p)$ for Sandomirskiy's Example 1.2 ($\alpha = 1/2$)

## What is proved

Consider Sandomirskiy's Example 1.2 (`arXiv:1509.01727v2`, p. 6; originally Domansky and Kreps, 1994) with $\alpha = \frac{1}{2}$:
- Finite sets $I = J = K = \{0, 1\}$.
- Stage payoff matrices with rational entries:
  $$A^0 = \begin{pmatrix} 1 & 0 \\ 0 & -\tfrac{1}{2} \end{pmatrix}, \qquad A^1 = \begin{pmatrix} -1 & 0 \\ 0 & \tfrac{1}{2} \end{pmatrix}.$$

We prove four statements, all completely self-contained:

1. **Almost-fair piecewise game.**
   - For every prior $p \in [0, 1]$ (where $p = \mathbb{P}(k = 1)$, $1 - p = \mathbb{P}(k = 0)$), the non-revealing matrix game $A^p = (1-p) A^0 + p A^1 = \mathrm{diag}(1 - 2p,\; -\frac{1}{2}(1-2p))$ has value $u(p) = 0$.
   - The map $y^*(p) = \delta_1$ if $p \le \frac{1}{2}$ and $y^*(p) = \delta_0$ if $p > \frac{1}{2}$ takes $2$ values and is optimal for Player 2 in $\Gamma_1^{\mathrm{NR}}(p)$ for every $p \in [0, 1]$. Thus the game is an almost-fair piecewise game in the sense of Definition 2.1 (p. 6).

2. **Exact limit value $V_\infty(p) = \min(p, 1 - p)$ (and exponential convergence).**
   - **Upper bound:** For every $N \ge 0$, every $p \in [0, 1]$, and every behavioral strategy $\sigma$ of Player 1, there exists a behavioral strategy $\tau^*(\sigma)$ of Player 2 (independent of $N$) such that
     $$G_N(\sigma, \tau^*(\sigma)) \le \min(p, 1 - p).$$
   - **Lower bound:** For every $N \ge 1$ and every $p \in [0, 1]$, there exists a behavioral strategy $\sigma^{(N)}_p$ of Player 1 such that for every behavioral strategy $\tau$ of Player 2,
     $$G_N(\sigma^{(N)}_p, \tau) \ge f_N(p) := \min\!\left(\frac{2^N - 1}{2^N} p,\; 1 - p\right).$$
   - Consequently, for every $N \ge 1$ and $p \in [0, 1]$,
     $$f_N(p) \le V_N(p) \le \min(p, 1 - p),$$
     so $\lim_{N \to \infty} V_N(p) = V_\infty(p) = \min(p, 1 - p)$, with $0 \le V_\infty(p) - V_N(p) \le p \cdot 2^{-N}$.

3. **No optimal strategy for Player 1 in $\Gamma_\infty(p)$ for every $p \in (0, \tfrac{1}{2}]$.**
   - For every $p \in (0, \tfrac{1}{2}]$ and every behavioral strategy $\sigma$ of Player 1, taking the same $\tau^*(\sigma)$ as in the upper bound, there exist $N_0 \in \mathbb{N}$ and $\delta > 0$ such that
     $$\forall N \ge N_0, \qquad G_N(\sigma, \tau^*(\sigma)) \le V_\infty(p) - \delta.$$
   - Therefore $\liminf_{N\to\infty} G_N(\sigma, \tau^*(\sigma)) \le \limsup_{N\to\infty} G_N(\sigma, \tau^*(\sigma)) \le V_\infty(p) - \delta < V_\infty(p)$, so Player 1 has no optimal strategy in $\Gamma_\infty(p)$.

4. **Which printed questions this answers, and which it does not.**
   - **Answers NO:** "Do players have optimal strategies in $\Gamma_\infty$?" (Section 5, bullet 2, p. 18). Player 1 has no optimal strategy in $\Gamma_\infty(p)$ for any $p \in (0, \frac{1}{2}]$.
   - **Does NOT answer:** Whether there exists an almost-fair piecewise game in which Player 1 *has* an optimal strategy in $\Gamma_\infty(p)$ that fails to reveal the state in finite time. (Here, for $p \in (0, \frac{1}{2}]$, no optimal strategy exists at all.)
   - **Does NOT refute piecewise-linearity of $V_\infty$:** Here $V_\infty(p) = \min(p, 1 - p)$ is piecewise linear. Whether $V_\infty$ is piecewise linear for all almost-fair piecewise games remains open.

---

## Proof Details

### 1. Homogeneous potential and upper bound

For any behavioral strategy pair $(\sigma, \tau)$, prior $p \in [0, 1]$, stage $t \in \mathbb{N}$, public history $h \in (I \times J)^t$, and state $k \in \{0, 1\}$, let $w_k(t, h) = \mathbb{P}_{\sigma, \tau, p}(k, h_t = h) \ge 0$, and after Player 1 chooses action $i \in \{0, 1\}$ let
$$u_k(t, h, i) = w_k(t, h) \cdot \mathbb{P}(\sigma_t(h, k) = i) \ge 0.$$
Then $w_k(t, h) = u_k(t, h, 0) + u_k(t, h, 1)$.

Define Player 2's strategy $\tau^*(\sigma)$ by recursion on $t$: at $(t, h)$, let $y = \tau^*_t(h) \in \{0, 1\}$ (probability of playing $j = 0$) be
$$y = \begin{cases} 0 & \text{if } (u_0(t,h,0) - u_1(t,h,0))^+ \ge \tfrac{1}{2}(u_1(t,h,1) - u_0(t,h,1))^+, \\ 1 & \text{otherwise.} \end{cases}$$
The contribution of $(t, h)$ to the expected stage-$t$ payoff is
$$g(t, h) = y (u_0(t,h,0) - u_1(t,h,0)) + (1 - y) \tfrac{1}{2}(u_1(t,h,1) - u_0(t,h,1)).$$
By definition of $y$,
$$g(t, h) \le \min\!\big((u_0(t,h,0) - u_1(t,h,0))^+,\; \tfrac{1}{2}(u_1(t,h,1) - u_0(t,h,1))^+\big) \le \min(A, \tfrac{1}{2} B),$$
where
$$A = (u_0(t,h,0) - u_1(t,h,0))^+ + (u_0(t,h,1) - u_1(t,h,1))^+,$$
$$B = (u_1(t,h,0) - u_0(t,h,0))^+ + (u_1(t,h,1) - u_0(t,h,1))^+.$$

Using the identity $\min(x, y) = \frac{1}{2}(x + y - (x - y)^+ - (y - x)^+)$, we have
$$\sum_{i=0}^1 \min(u_0(t,h,i), u_1(t,h,i)) = \frac{w_0 + w_1 - A - B}{2},$$
and $A - B = w_0 - w_1$.

- If $w_1 \le w_0$, then $A = B + (w_0 - w_1)$ and $\min(w_0, w_1) = w_1$, so
  $$\min(A, \tfrac{1}{2} B) + \frac{w_0 + w_1 - A - B}{2} \le \tfrac{1}{2} B + \frac{2w_1 - 2B}{2} = w_1 - \tfrac{1}{2} B = \min(w_0, w_1) - \tfrac{1}{2} B.$$
- If $w_0 < w_1$, then $B = A + (w_1 - w_0)$ and $\min(w_0, w_1) = w_0$, so
  $$\min(A, \tfrac{1}{2} B) + \frac{w_0 + w_1 - A - B}{2} \le A + \frac{2w_0 - 2A}{2} = w_0 = \min(w_0, w_1).$$

Define the potential $\Phi(t) = \sum_{h \in (I \times J)^t} \min(w_0(t, h), w_1(t, h)) \ge 0$ and the deficit
$$D(t) = \sum_{\substack{h \in (I \times J)^t \\ w_1(t, h) \le w_0(t, h)}} B(t, h) \ge 0.$$
Since $\min$ is positively homogeneous in $j$'s probability and $\sum_j \mathbb{P}(\tau^*_t(h) = j) = 1$,
$$\Phi(t + 1) = \sum_{h \in (I \times J)^t} \sum_{i=0}^1 \min(u_0(t,h,i), u_1(t,h,i)).$$
Summing the one-step inequality over $h$ gives
$$\mathrm{stagePayoff}(\sigma, \tau^*, p, t) + \Phi(t + 1) \le \Phi(t) - \tfrac{1}{2} D(t).$$
Since $\Phi(0) = \min(1 - p, p)$ and $\Phi(N) \ge 0$, telescoping from $t = 0$ to $N - 1$ gives
$$G_N(\sigma, \tau^*) \le \min(p, 1 - p) - \tfrac{1}{2} \sum_{t=0}^{N-1} D(t). \tag{$\star$}$$

### 2. Lower bound by induction on $N$

Define $q_N = \frac{2^N}{2^{N+1} - 1} \in (\tfrac{1}{2}, \tfrac{2}{3}]$ and $f_N(p) = \min\!\big(\frac{2^N - 1}{2^N} p,\, 1 - p\big)$.

- **Base case $N = 1$:** Player 1 reveals $k$ immediately by playing $i_0 = k$. Against any $y \in [0, 1]$, the stage-0 payoff is
  $$y(1 - p) + (1 - y) \tfrac{p}{2} \ge \min(\tfrac{p}{2}, 1 - p) = f_1(p).$$
- **Inductive step $N \to N + 1$:** Assume $\sigma^{(N)}_q$ guarantees $\ge f_N(q)$ in $\Gamma_N(q)$ for every $q \in [0, 1]$.
  - If $p \ge q_N$: play $\sigma^{(N)}_p$ for stages $0, \dots, N-1$ (guaranteeing $f_N(p) = 1 - p$), and at stage $N$ play the non-revealing optimal action ($i = 0$ if $p \le \frac{1}{2}$, else $i = 1$), which guarantees $\ge 0$. Total $\ge 1 - p = f_{N+1}(p)$.
  - If $p = 0$: play $i_t = 0$ for all $t$, guaranteeing $0 = f_{N+1}(0)$ since $A^0_{0, j} \ge 0$ for all $j$.
  - If $p \in (0, q_N)$: at stage $0$, Player 1 plays $i_0 = 1$ with probability $1$ if $k = 1$, and with probability $\alpha_0 = \frac{p(1 - q_N)}{q_N(1 - p)} \in (0, 1)$ if $k = 0$ (otherwise $i_0 = 0$). Then:
    - If $i_0 = 0$, the posterior is $0$, and Player 1 plays $i_t = 0$ for the remaining $N$ stages (guaranteeing $\ge 0$).
    - If $i_0 = 1$, the posterior is $q_N$, and Player 1 plays $\sigma^{(N)}_{q_N}$ for the remaining $N$ stages (ignoring $j_0$), guaranteeing $\ge f_N(q_N) = 1 - q_N$.
    - Joint masses are $u_0(0) = 1 - \frac{p}{q_N}$, $u_1(0) = 0$, $u_0(1) = \frac{p(1-q_N)}{q_N}$, $u_1(1) = p$.
    - Stage-0 payoff against any $y \in [0, 1]$ is
      $$y\left(1 - \frac{p}{q_N}\right) + (1 - y)\frac{p}{2q_N}(2q_N - 1) \ge \min\!\left(1 - \frac{p}{q_N},\; \frac{p}{2q_N}(2q_N - 1)\right).$$
    - Remaining $N$-stage expected payoff is $\ge \frac{p}{q_N}(1 - q_N)$.
    - Total payoff is at least
      $$\min\!\left(1 - p,\; \frac{p}{2q_N}\right) = \min\!\left(1 - p,\; \frac{2^{N+1} - 1}{2^{N+1}} p\right) = f_{N+1}(p).$$

### 3. Non-existence of optimal strategy for Player 1 for $p \in (0, \tfrac{1}{2}]$

Fix $p \in (0, \tfrac{1}{2}]$ and any behavioral strategy $\sigma$ of Player 1, and let $\tau^* = \tau^*(\sigma)$ be as in Section 1.

- **Case 1:** There exists $t \in \mathbb{N}$ such that $D(t) > 0$.
  Then for all $N \ge t + 1$, $(\star)$ implies
  $$G_N(\sigma, \tau^*) \le p - \tfrac{1}{2} D(t) = V_\infty(p) - \delta$$
  with $\delta = \frac{1}{2} D(t) > 0$.

- **Case 2:** $D(t) = 0$ for all $t \in \mathbb{N}$.
  By induction on $t$, we show that $w_1(t, h) \le w_0(t, h)$ for every $h \in (I \times J)^t$:
  - For $t = 0$: $w_1 = p \le 1 - p = w_0$ since $p \le \frac{1}{2}$.
  - For $t \to t + 1$: by IH, $w_1(t, h) \le w_0(t, h)$, so $B(t, h)$ appears in $D(t) = 0$. Since all terms are non-negative, $B(t, h) = 0$, hence $u_1(t, h, i) \le u_0(t, h, i)$ for both $i \in \{0, 1\}$. Multiplying by $\mathbb{P}(\tau^*_t(h) = j) \ge 0$ preserves the inequality.
  - Therefore, at every $(t, h)$, $g(t, h) \le \min(A, \frac{1}{2} B) = 0$, so $G_N(\sigma, \tau^*) \le 0 = V_\infty(p) - p$ for all $N \ge 0$ (with $\delta = p > 0$, $N_0 = 0$).

In both cases, Player 1 cannot guarantee $V_\infty(p)$ against $\tau^*$. $\square$
