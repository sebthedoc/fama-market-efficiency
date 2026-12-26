# Persuading a listener bit by bit: an equilibrium outside Corollary 1

We construct a complete discrete-time persuasion game matching the order of moves of the paper (Section 2), define pure strategies, finite-horizon payoffs and an equilibrium without discounting (`IsEquilibrium`), and prove that $(4/5, 17/20)$ is a limit of equilibrium payoffs strictly outside Corollary 1.

Lean covers pure strategies and experiments with finite support. Mixed strategies and experiments with infinite support are left out there.

## 1. Discrete-time game (order of moves as in Section 2 of the paper)

Fix payoffs $u_\ell^L = 1, u_r^L = 0, u_r^R = 1, u_\ell^R = 0, v = 1$ (so $U_\ell(p) = 1 - p$, $U_r(p) = p$, $\hat{p} = 1/2$), arrival-rate bound $\lambda = 1$, period length $d \in (0, 1]$, and per-unit-information cost $c \in (0, 10^{-6}]$.

Each period starts at a public state $s = (\mathrm{ph}, p)$ with $\mathrm{ph} \in \{\mathrm{onPath}, \mathrm{punish}, \mathrm{N}\}$ and belief $p \in [0, 1]$:
1. Sender chooses a feasible finite-support experiment $\mu$ (`Experiment p d`): support in $[0, 1]$, martingale $\mathbb{E}_\mu[q] = p$, and information budget (Appendix A, eq. (3))
   $$I_p(\mu) := \mathbb{E}_{q \sim \mu}\!\left[\frac{|q - p|}{p(1 - p)}\right] \le d \qquad (I_p(\mu) = 0 \text{ for } p \in \{0, 1\}).$$
2. Both players pay the information-proportional cost $c \cdot I_p(\mu)$ (pp. 28–29 & footnote 34).
3. A posterior $q \sim \mu$ is realized and observed by both.
4. Receiver chooses `stopL` (ends game: Sender $0$, Receiver $1 - q$), `stopR` (ends game: Sender $1$, Receiver $q$), or `wait` (moves to `(nextPhase s μ q, q)`).

Finite-horizon payoffs `payoffS d c T σ τ s` and `payoffR d c T σ τ s` recurse on $T \in \mathbb{N}$ with terminal payoff $0$ at $T = 0$. Our non-discounted equilibrium condition `IsEquilibrium d c σ τ V U` asserts:
- finite-horizon payoffs of $(\sigma, \tau)$ converge to $(V(s), U(s))$ at every state $s$;
- for every other Sender strategy, which may use any memory of the past, every state $s$ and every horizon $T$, the payoff is at most $V(s)$;
- the same for every other Receiver strategy, with $U(s)$.

## 2. Three phases and equilibrium profile $(\sigma^*, \tau^*)$

Fix $p_{\min} = 1/4 < \hat{p} = 1/2 < p_0 = 3/4 < p^* = 39/40 < 1$, and on-path targets $q_\ell = 1/4$, $q_r = 7/8$.

- Phase `N` (Theorem 1 no-persuasion equilibrium):
  - Receiver stops immediately: `stopR` if $q \ge 1/2$, `stopL` if $q < 1/2$.
  - Sender passes (`noInfoExp`) for $p \ge 1/2$, $p = 0$, or $p(1-p) \le c(1-2p)$; otherwise plays `muN p d`, putting maximal allowed weight $\eta_N \cdot 2p$ on exact posterior $1/2$ (with $\eta_N = \min(1, \frac{d(1-p)}{2(1-2p)})$), $\eta_N(1-2p)$ on $0$, and $1 - \eta_N$ on $p$.
  - `phaseN_sender_optimal` proves exact optimality over all feasible $\mu$ (via Markov's inequality and the lower bound $I_p(\mu) \ge w \frac{1-2p}{p(1-p)}$).
  - `bellman_phaseN` verifies exact values `VN`, `UN`; `UN_le_max` shows waiting never strictly beats stopping.
  - Phase `N` is never left.

- Phase `punish` (interior target $p^* = 39/40 < 1$):
  - For $p \in (p_{\min}, p^*)$: Sender plays `muPun p d` (binary split to $\{0, p^*\}$ with intensity $\eta_{\mathrm{pun}} = \min(1, \frac{d p^*(1-p)}{2(p^*-p)})$). Receiver takes `stopL` at $q \le p_{\min}$, `stopR` at $q \ge p^*$, and `wait` for $q \in (p_{\min}, p^*)$. Waiting at $q \le p_{\min}$ or $q \ge p^*$ transitions to Phase `N`.
  - Exact values: $V_{\mathrm{pun}}(c, p) = \frac{p}{p^*} - c K(p)$ and $U_{\mathrm{pun}}(c, p) = 1 - \frac{p(1-p^*)}{p^*} - c K(p)$ where $K(p) = \frac{2(p^*-p)}{p^*(1-p)}$.
  - `bellman_punish` verifies exact Bellman consistency; `punish_sender_optimal` proves Sender optimality via the supporting line $\beta_S(p) = \frac{1}{p^*} + \frac{c(2p-p^*)}{p^* p(1-p)}$; `Upun_ge_max` proves $U_{\mathrm{pun}}(c, q) \ge \max(q, 1-q)$ for all $q \in (1/4, 39/40)$.
  - Outside $(p_{\min}, p^*)$ (unreachable), both play as in Phase `N`.

- Phase `onPath` (at $p_0 = 3/4$):
  - Sender plays `muOn d` jumping to $q_\ell = 1/4$ (prob $\frac{3}{16}d$), $q_r = 7/8$ (prob $\frac{3}{4}d$), and $p_0 = 3/4$ (prob $1 - \frac{15}{16}d$), with exact info $I_{p_0}(\mu_{\mathrm{on}}) = d$.
  - After `muOn d`, Receiver chooses `stopL` at $q_\ell$, `stopR` at $q_r$, and `wait` at $p_0$ (staying in `onPath`). Waiting at $q_\ell$ or $q_r$ enters Phase `N`.
  - After any deviating experiment $\mu \ne \mu_{\mathrm{on}}(d)$, Receiver chooses `stopL` at $q \le p_{\min}$, `stopR` at $q \ge p^*$, and `wait` (entering `punish`) for $q \in (p_{\min}, p^*)$.
  - Exact on-path values: $V_{\mathrm{on}}(c) = \frac{4}{5} - \frac{16}{15}c$ and $U_{\mathrm{on}}(c) = \frac{17}{20} - \frac{16}{15}c$.
  - Sender deviation yields at most $V_{\mathrm{pun}}(c, p_0) \le \frac{10}{13} < V_{\mathrm{on}}(c)$ (margin $> 0.03$).
  - Outside $p_0$ (unreachable), both play as in Phase `N`.

## 3. Non-discounted equilibrium via boundedness + geometric termination

- No profitable deviation at any horizon (`sender_no_gain_all_horizons`, `recv_no_gain_all_horizons`): By induction on $T \ge 0$, using $0 \le V^*, U^*$ at $T = 0$ and the one-shot checks at $T + 1$, every alternative strategy satisfies `payoffS T σ' τ* s ≤ V* s` and `payoffR T σ* τ' s ≤ U* s`.
- Geometric convergence on $(\sigma^*, \tau^*)$ (`on_path_gap_le`, `geom_tendsto_zero`): Using $V^*, U^* \le 1$, Phase `N` terminates in 1 step, `punish` stays in $(p_{\min}, p^*)$ with probability $\le \rho_{\mathrm{pun}} = 1 - \frac{39}{3200}d < 1$, and `onPath` stays at $p_0$ with probability $\rho_{\mathrm{on}} = 1 - \frac{15}{16}d < 1$. Hence the truncation gap is at most $\max(\rho_{\mathrm{pun}}, \rho_{\mathrm{on}})^T \to 0$.
- Main theorem (`profile_is_equilibrium`, `ckm_corollary1_disproof`): For every $\varepsilon > 0$ and $d \in (0, 1]$, there exists $c_0 \in (0, 10^{-6}]$ such that for every $c \in (0, c_0]$ there is an equilibrium `IsEquilibrium d c σ τ V U` whose payoffs at `(onPath, 3/4)` lie within $\varepsilon$ of $(4/5, 17/20)$, while `counterexample_outside_corollary1` proves $(4/5, 17/20) \notin \text{Corollary 1}$ (unique match at $V = 4/5$ is $p^* = 15/16$, giving $U = 19/20 \ne 17/20$).
