# Proof: Expected Arbitrage-Free Strictly Proper Contract Functions for $m \le 3$ (and Linear-in-Brier Obstruction for $m \ge 4$)

## Definitions (Neyman & Roughgarden 2022, Section 5, arXiv:2109.01308v2)

Let $n, m \in \mathbb{N}$ and $\Delta_n = \{p \in \mathbb{R}_{\ge 0}^n : \sum_{j=1}^n p_j = 1\}$. A contract function is a map $\Pi : (\Delta_n)^m \times [n] \to \mathbb{R}^m$.

- Strictly proper: for every $i \in [m]$, every $b, x \in \Delta_n$ with $x \ne b$, and every $P \in (\Delta_n)^m$,
  $$\sum_j b_j \Pi_i((x, P_{-i}); j) < \sum_j b_j \Pi_i((b, P_{-i}); j).$$
- Admits expected arbitrage (Definition 5.1): there exist $C \subseteq [m]$ and $P, Q \in (\Delta_n)^m$ with $P_i = Q_i$ for all $i \notin C$ such that for all $i \in C$,
  $$\sum_j P_{i,j} \sum_{k \in C} \Pi_k(P; j) \le \sum_j P_{i,j} \sum_{k \in C} \Pi_k(Q; j),$$
  with strict inequality for at least one $i \in C$.
- Free of expected arbitrage: does not admit expected arbitrage.

## Part 1: Positive answer for $1 \le m \le 3$ and all $n$

Let $s : \Delta_n \times [n] \to \mathbb{R}$ be any strictly proper scoring rule, for instance the Brier (quadratic) rule
$$s_{\mathrm{quad}}(p; j) = 2 p_j - \sum_{\ell=1}^n p_\ell^2,$$
whose expected-score gap is
$$\sum_{j=1}^n b_j \bigl(s_{\mathrm{quad}}(b; j) - s_{\mathrm{quad}}(x; j)\bigr) = \sum_{j=1}^n (b_j - x_j)^2 \ge 0,$$
with equality if and only if $b = x$.

Define:
- For $m = 1$: $\Pi_0(P; j) = s(P_0; j)$.
- For $m \in \{2, 3\}$: the cyclic rule
  $$\Pi_i(P; j) = s(P_i; j) - s(P_{i+1 \bmod m}; j).$$

### Strict propriety
For $m = 1$, strict propriety of $\Pi$ is strict propriety of $s$. For $m \in \{2, 3\}$, since $i + 1 \bmod m \ne i$, the term $-s(P_{i+1 \bmod m}; j)$ does not depend on expert $i$'s report and cancels in the expected-score comparison. Thus strict propriety of $\Pi$ follows directly from strict propriety of $s$.

### Freedom from expected arbitrage
Suppose $C \subseteq [m]$, $P, Q \in (\Delta_n)^m$ agree outside $C$, and every $i \in C$ weakly expects a larger coalition total reward under $Q$ than under $P$.

- $C = \emptyset$: no $i \in C$ can have a strict inequality.
- $C = [m]$: for $m = 1$, $s(Q_0)$ cannot strictly beat $s(P_0)$ under $P_0$ by strict propriety. For $m \in \{2, 3\}$, the sum $\sum_{k=0}^{m-1} \Pi_k(R; j) = 0$ telescopes identically for every $R \in (\Delta_n)^m$ and every $j$, so every inequality is $0 \le 0$.
- Proper nonempty $C \subsetneq [m]$: for $m \in \{2, 3\}$, every proper nonempty subset $C$ is a contiguous cyclic interval. Hence the coalition sum telescopes to
  $$\sum_{k \in C} \Pi_k(R; j) = s(R_a; j) - s(R_c; j)$$
  for a unique $a \in C$ and $c \notin C$. (Explicitly: for $m=2$, $\{0\} \to (0,1)$, $\{1\} \to (1,0)$; for $m=3$, $\{0\} \to (0,1)$, $\{1\} \to (1,2)$, $\{2\} \to (2,0)$, $\{0,1\} \to (0,2)$, $\{1,2\} \to (1,0)$, $\{0,2\} \to (2,1)$.)
  Since $c \notin C$, $Q_c = P_c$. Therefore expert $a$'s weak inequality gives
  $$\sum_j P_{a,j} s(P_a; j) \le \sum_j P_{a,j} s(Q_a; j).$$
  By strict propriety of $s$, this forces $Q_a = P_a$. Consequently $\sum_{k \in C} \Pi_k(Q; j) = \sum_{k \in C} \Pi_k(P; j)$ for every $j \in [n]$, so the inequality is an equality for every $i \in C$.

Thus $\Pi$ is free of expected arbitrage for all $1 \le m \le 3$ and all $n$.

## Part 2: Obstruction for $m \ge 4$ (linear-in-Brier rules)

Consider any contract function of the form
$$\Pi_i(P; j) = s_{\mathrm{quad}}(P_i; j) - \sum_{k=1}^m w_{i,k} s_{\mathrm{quad}}(P_k; j)$$
with $w_{i,k} \ge 0$, $w_{i,i} = 0$, and $\sum_{k=1}^m w_{i,k} = 1$ for every $i$.

1. Pigeonhole step: For each $i$, at most one $k$ satisfies $w_{i,k} = 1$. Hence at most $2m$ ordered pairs $(i, k)$ with $i \ne k$ satisfy $w_{i,k} = 1$ or $w_{k,i} = 1$. There are $m(m-1)$ ordered pairs with $i \ne k$. Since $m \ge 4$ implies $m(m-1) > 2m$, there exist distinct $a, b$ with $w_{a,b} < 1$ and $w_{b,a} < 1$.
2. Expected arbitrage for $C = \{a, b\}$, $n = 2$: Let $c_a = 1 - w_{b,a} > 0$, $c_b = 1 - w_{a,b} > 0$, and $\varepsilon = \min(c_a, c_b)/2 \in (0, 1/2]$. Set $P_a = (0, 1)$, $P_b = (1, 0)$, $Q_a = (\varepsilon, 1-\varepsilon)$, $Q_b = (1-\varepsilon, \varepsilon)$, and $Q_k = P_k$ for $k \notin \{a, b\}$. Then:
   $$\sum_{k \in C} \bigl(\Pi_k(Q; j) - \Pi_k(P; j)\bigr) = c_a \bigl(s_{\mathrm{quad}}(Q_a; j) - s_{\mathrm{quad}}(P_a; j)\bigr) + c_b \bigl(s_{\mathrm{quad}}(Q_b; j) - s_{\mathrm{quad}}(P_b; j)\bigr).$$
   Evaluating expectations under $P_a$ and $P_b$ gives:
   - For $a$: $c_a(-2\varepsilon^2) + c_b(4\varepsilon - 2\varepsilon^2) = 4 c_b \varepsilon - 2(c_a + c_b)\varepsilon^2 > 0$.
   - For $b$: $c_a(4\varepsilon - 2\varepsilon^2) + c_b(-2\varepsilon^2) = 4 c_a \varepsilon - 2(c_a + c_b)\varepsilon^2 > 0$.
   (Since $c_a + c_b \le 2$ and $\varepsilon = \min(c_a, c_b)/2$, we have $2(c_a + c_b)\varepsilon^2 \le 4\varepsilon^2 < 4\min(c_a, c_b)\varepsilon$.)

Hence both $a$ and $b$ strictly expect higher coalition payoff under $Q$, so $\Pi$ admits expected arbitrage.

## Remaining open

Whether an arbitrary (nonlinear in $s$) strictly proper contract function $\Pi : (\Delta_n)^m \times [n] \to \mathbb{R}^m$ can be free of expected arbitrage for $m \ge 4$.
