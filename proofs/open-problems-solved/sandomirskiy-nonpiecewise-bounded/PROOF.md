# Proof: Existence of a non-piecewise almost-fair game with bounded values

## Construction

Take $I = \{0, 1, 2\}$ (Player 1, maximizing), $J = \{0, 1\}$ (Player 2, minimizing), $K = \{0, 1\}$ (states of nature), and stage payoff matrices:
$$A_0 = \begin{pmatrix} 0 & 0 \\ 0 & -1 \\ 0 & 1 \end{pmatrix}, \qquad A_1 = \begin{pmatrix} 0 & 0 \\ 1 & 0 \\ -2 & -1 \end{pmatrix}.$$

For any prior $p = (1 - t, t) \in \Delta(K)$ with $t \in [0, 1]$, the non-revealing matrix is
$$A_p = (1 - t) A_0 + t A_1 = \begin{pmatrix} 0 & 0 \\ t & t - 1 \\ -2t & 1 - 2t \end{pmatrix}.$$
For any mixed action $y = (1 - s, s) \in \Delta(J)$ with $s \in [0, 1]$, the three row payoffs are:
$$(A_p y)_0 = 0, \qquad (A_p y)_1 = t - s, \qquad (A_p y)_2 = s - 2t.$$

## 1. Almost-fairness

For every $t \in [0, 1]$:
- Player 1 plays pure action $i = 0$ and receives payoff $0$ against every column. Thus $u(p) \ge 0$.
- Player 2 plays $y = (1 - t, t) \in \Delta(J)$, giving row payoffs $(0, 0, -t) \le 0$. Thus $u(p) \le 0$.

Therefore $u(p) = \mathrm{val}(\Gamma_1^{NR}(p)) = 0$ for all $p \in \Delta(K)$.

## 2. Non-piecewise property

Since $u(p) = 0$ for all $p$, a strategy $y = (1 - s, s) \in \Delta(J)$ is optimal for Player 2 in $\Gamma_1^{NR}(p)$ if and only if $(A_p y)_i \le 0$ for all $i \in \{0, 1, 2\}$, i.e.
$$t \le s \le \min(1, 2t).$$

Suppose for contradiction that there exists a function $y^* : \Delta(K) \to \Delta(J)$ with finite range such that $y^*(p)$ is optimal in $\Gamma_1^{NR}(p)$ for every $p \in \Delta(K)$. Let
$$S = \{ s \in (0, 1] : \exists p \in \Delta(K),\ y^*(p)_1 = s \}.$$
Since the range of $y^*$ is finite, $S$ is finite. Set $\varepsilon = \min S$ if $S$ is nonempty, and $\varepsilon = 1$ if $S$ is empty; in either case $\varepsilon \in (0, 1]$ and no element of $S$ lies in $(0, \varepsilon)$.

Consider the prior $p_0 = (1 - \varepsilon/3, \varepsilon/3) \in \Delta(K)$ and let $s = y^*(p_0)_1$. Optimality gives
$$\frac{\varepsilon}{3} \le s \le \frac{2\varepsilon}{3}.$$
Since $s \ge \varepsilon/3 > 0$, we have $s \in S$, hence $s \ge \varepsilon$, contradicting $s \le 2\varepsilon/3 < \varepsilon$.

## 3. Uniform lower bound

In the $N$-stage repeated game $\Gamma_N(p)$, if Player 1 plays pure action $i_n = 0$ at every stage, the realized payoff at every stage is $0$ regardless of the state $k$ and Player 2's strategy $\tau$. Thus
$$\sup_\sigma \inf_\tau G_N(p, \sigma, \tau) \ge 0.$$

## 4. Entropy-divergence Lyapunov inequality

Define
$$\varphi(t) = \begin{cases} 0, & t \le 0, \\ -10 t \ln t, & t > 0, \end{cases} \qquad f(p, s) = \max(0, \, p - s, \, s - 2p).$$
For $t \in [0, 1]$, we have $\varphi(t) \ge 0$ (since $\ln t \le 0$ for $t \in (0, 1]$). Moreover, applying $\ln x \le x - 1$ to $x = 1/(te)$ gives $-t \ln t \le e^{-1}$, so
$$0 \le \varphi(t) \le \frac{10}{e} \le 4 \qquad \text{for all } t \in [0, 1]$$
(using $e \ge 1 + 1 + \frac{1}{2} = \frac{5}{2}$).

Now consider the normalized divergence $g(r) = r \ln r - r + 1$ for $r > 0$, with $g(0) = 1$. We claim that for all $r \ge 0$:
$$\max\!\left(0, \, r - \tfrac{3}{2}, \, \tfrac{3}{2} - 2r\right) \le 10 g(r).$$
- For $r = 0$: $\frac{3}{2} \le 10$.
- For $r > 0$: applying $\ln x \le x - 1$ to $x = 1/r$ gives $g(r) \ge 0$.
- For $r > \frac{3}{2}$: applying $\ln x \le x - 1$ to $x = \frac{3}{2r}$ gives $g(r) \ge r \ln(\frac{3}{2}) - \frac{1}{2}$. Since $e < 2.7182818286 < \frac{27}{8} = (\frac{3}{2})^3$, we have $\ln(\frac{3}{2}) \ge \frac{1}{3}$, so $10 g(r) \ge \frac{10}{3} r - 5 \ge r - \frac{3}{2}$.
- For $0 < r < \frac{3}{4}$: applying $\ln x \le x - 1$ to $x = \frac{3}{4r}$ gives $g(r) \ge \frac{1}{4} - r \ln(\frac{4}{3})$. Since $e^{3/10} \ge 1 + \frac{3}{10} + \frac{9}{200} = \frac{269}{200} > \frac{4}{3}$, we have $\ln(\frac{4}{3}) \le \frac{3}{10}$, so $10 g(r) \ge \frac{5}{2} - 3r \ge \frac{3}{2} - 2r$.

For any $t_0 \in (0, 1]$ and $p \in [0, 1]$, set $s_0 = \min(1, \frac{3}{2} t_0) \in [0, 1]$ and $\lambda(t_0) = -10(\ln t_0 + 1)$. We have
$$f(p, s_0) \le t_0 \max\!\left(0, \, \tfrac{p}{t_0} - \tfrac{3}{2}, \, \tfrac{3}{2} - 2\tfrac{p}{t_0}\right)$$
(equality when $\frac{3}{2} t_0 \le 1$; when $\frac{3}{2} t_0 > 1$, $s_0 = 1$ gives $p - 1 \le 0$ and $1 - 2p < \frac{3}{2} t_0 - 2p$). Combining with the inequality for $g(p/t_0)$ and the identity
$$10 t_0 g(p / t_0) = \varphi(t_0) + \lambda(t_0)(p - t_0) - \varphi(p)$$
yields the supporting-hyperplane inequality:
$$f(p, s_0) + \varphi(p) \le \varphi(t_0) + \lambda(t_0)(p - t_0) \qquad \forall t_0 \in (0, 1], \ \forall p \in [0, 1].$$

## 5. Inductive upper bound on $\Gamma_N(p)$

We prove by induction on $N \ge 0$ that for every prior $p = (1 - t_0, t_0) \in \Delta(K)$ and every behavioral strategy $\sigma$ of Player 1 in $\Gamma_N(p)$, there exists a behavioral strategy $\tau$ of Player 2 such that $G_N(p, \sigma, \tau) \le \varphi(t_0)$.

- **Base case $N = 0$:** $G_0 = 0 \le \varphi(t_0)$.
- **Inductive step $N \to N + 1$:** Let Player 1's strategy be $(\sigma_1, \sigma')$. Define Player 2's stage-1 mixed action $\tau_1 = (1 - s_0, s_0)$ with $s_0 = \min(1, \frac{3}{2} t_0)$. Let $q(i) = \sum_{k \in K} p_k \sigma_1(k)_i$ be the marginal probability of action $i \in I$, and for $q(i) > 0$ let $p'(i)$ be the posterior distribution $p'(i)_k = p_k \sigma_1(k)_i / q(i)$ (if $q(i) = 0$, set $p'(i) = p$).

  By the induction hypothesis, for each $(i, j) \in I \times J$ there exists an $N$-stage strategy $\tau'(i, j)$ of Player 2 such that $G_N(p'(i), \sigma'(i, j), \tau'(i, j)) \le \varphi(p'(i)_1)$. Setting $\tau = (\tau_1, \tau')$ and regrouping the expected total payoff by $(i, j)$ gives:
  $$G_{N+1}(p, \sigma, \tau) \le \sum_{i \in I} q(i) \bigl( f(p'(i)_1, s_0) + \varphi(p'(i)_1) \bigr).$$
  - If $t_0 = 0$, then $s_0 = 0$ and $p'(i)_1 = 0$ whenever $q(i) > 0$, so every term is $0 = \varphi(0)$.
  - If $t_0 > 0$, applying the supporting-hyperplane inequality to each term and using Bayes' rule $\sum_i q(i) p'(i)_1 = t_0$ together with $\sum_i q(i) = 1$ cancels the linear term $\lambda(t_0) \sum_i q(i)(p'(i)_1 - t_0) = 0$, yielding $G_{N+1}(p, \sigma, \tau) \le \varphi(t_0)$.

Hence, for all $N \ge 0$ and $p \in \Delta(K)$,
$$0 \le \sup_\sigma \inf_\tau G_N(p, \sigma, \tau) \le \varphi(p_1) \le \frac{10}{e} \le 4.$$
Since finite repeated games $\Gamma_N(p)$ have a value $V_N(p) = \sup_\sigma \inf_\tau G_N(p, \sigma, \tau)$ by Kuhn's theorem and the minimax theorem (Sandomirskiy, Section 1.1, p. 5), we conclude $0 \le V_N(p) \le 4$ for all $N$ and $p$.

The complete argument is formalized in [Main.lean](Main.lean).
