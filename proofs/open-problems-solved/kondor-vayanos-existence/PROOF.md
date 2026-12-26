# Kondor and Vayanos with long-lived hedgers: a solution exists, and $A$ need not fall with wealth

Question of Kondor and Vayanos, Liquidity Risk and the Dynamics of Arbitrage Capital, Journal of Finance 74 (2019), 1139 to 1173, page 16 of the authors' version of 27 February 2019, for the system (26)–(27) of the paper. Part I shows that a solution exists for all parameters, with the limits and the monotonicity that carry over. Section 5 shows that $A$ falls with wealth whenever $\gamma\le\rho/r$. Part II shows that at one set of parameters no solution has $A$ decreasing. Part III shows that this is so for every $\gamma\gt\rho/r$ once the hedging demand is large enough. The files in `KV` prove all parts in Lean, partly by other routes.

The system is
$$1=\frac{q^{-1/\gamma}-r}{\rho-r}Aw-\frac{z(A'+A^2)}{(\alpha+A-F')^2}, \tag{26}$$
$$1=\frac{rF-r\log(r)-\alpha u^\top\bar{D}+\rho-\bar{\rho}}{\rho-r}+\frac{q^{-1/\gamma}-r}{\rho-r}F'w-\frac{z(F''-A(2\alpha+A-2F'))}{(\alpha+A-F')^2}, \tag{27}$$
with $A(w)=\frac{\gamma}{w}-\frac{q'(w)}{q(w)}$. The boundary conditions of the paper are: $A(w)w$ has a positive limit at zero, $q$ has a positive limit at infinity, and $F$ has finite limits at both ends.

# Part I. Existence

## 0. Statement of the main theorem

Let $r \gt  0$, $\rho \gt  r$, $\alpha \gt  0$, $\gamma \gt  0$, $\bar{\rho} \in \mathbb{R}$, $\bar{D} \in \mathbb{R}^N$, $u \in \mathbb{R}^N$, $\Sigma$ positive definite, and $z \equiv \frac{\alpha^2 u^\top \Sigma u}{2(\rho - r)} \gt  0$. Write $s \equiv \sqrt{u^\top \Sigma u} \gt  0$ and $k \equiv r/(\rho - r) \gt  0$. Let $K \in (0, 1)$ be the unique positive root of
$$G(x) \equiv 1 - x - \frac{x}{z}\left(\frac{rx}{\rho - r} + 1\right) = 0.$$
Define
$$Q_\infty \equiv r + \frac{\rho - r}{\gamma}, \qquad Q_0 \equiv r + \frac{\rho - r}{\gamma} + \frac{\alpha^2 s^2}{2}\frac{\gamma - 1}{\gamma^2}, \qquad F_\infty \equiv \log(r) + \frac{\alpha u^\top \bar{D} + \bar{\rho} - r}{r}.$$
Note that $Q_0 \gt  0$ for $\gamma \gt  K$, $Q_0 = 0$ for $\gamma = K$, and $Q_0 \lt  0$ for $\gamma \lt  K$.

**Theorem.** *For every admissible parameter tuple $(r, \rho, \alpha, \gamma, \bar{\rho}, \bar{D}, u, \Sigma)$ with $\rho \gt  r$ and $z \gt  0$, there exists a solution $(q, F) \in C^\infty((0, \infty))^2$ with $q(w) \gt  0$ and $\alpha + A(w) - F'(w) \gt  0$ (where $A(w) \equiv \frac{\gamma}{w} - \frac{q'(w)}{q(w)}$) to the printed system (26)–(27) on $(0, \infty)$ satisfying:*
1. *If $\gamma \le \rho/r$, then $A(w)$ is strictly decreasing on $(0, \infty)$. (For every $\gamma \gt  \rho/r$ this fails when $u^\top \Sigma u$ is large, see Part III.)*
2. *$\lim_{w\to\infty} A(w) w = \gamma$ and $\lim_{w\to\infty} q(w) = Q_\infty^{-\gamma}$.*
3. *If $\gamma \lt  1$, then $\frac{1}{w} \gt  A(w) \gt  \frac{\gamma}{w}$ and $q(w)$ is strictly decreasing on $(0, \infty)$.*
4. *If $\gamma \gt  1$, then $\frac{1}{w} \lt  A(w) \lt  \frac{\gamma}{w}$ and $q(w)$ is strictly increasing on $(0, \infty)$.*
5. *If $\gamma \lt  K$, then $\lim_{w\to 0^+} A(w) w = K$ and $\lim_{w\to 0^+} q(w) = +\infty$.*
6. *If $\gamma \gt  K$, then $\lim_{w\to 0^+} A(w) w = \gamma$ and $\lim_{w\to 0^+} q(w) = Q_0^{-\gamma} \in (0, \infty)$.*
7. *(Resonance $\gamma = K$): $\lim_{w\to 0^+} A(w) w = K = \gamma$ and $\lim_{w\to 0^+} q(w) = +\infty$.*
8. *$\lim_{w\to 0^+} F(w) = F_\infty - \frac{z(\rho - r)}{r}$ and $\lim_{w\to\infty} F(w) = F_\infty$.*
9. *$\lim_{w\to 0^+} w F'(w) = 0$ and $\lim_{w\to\infty} w F'(w) = 0$ (hence $\lim_{w\to 0^+,\infty} [A(w) - F'(w)] w = \lim_{w\to 0^+,\infty} A(w) w$).*
10. *$\lim_{w\to 0^+} w^2 F''(w) = 0$ and $\lim_{w\to\infty} w^2 F''(w) = 0$ for all $\gamma \gt  0$ (Section 6.3).*
11. *$F'(w) \gt  0$ on $(0, \infty)$ for all $\gamma \gt  0$ (Section 6.4).*

*Uniqueness.* In this text we prove uniqueness only within the class of pairs $(X, w)$ with the endpoint limits stated in Sections 2.4 and 3.4. That (26)–(27) have no other solution with the boundary conditions of the paper is problem 128 on the page of solved problems and is proved there. So every property above holds for every solution.

---

## 1. Marginal-utility formulation and converse dictionary

Consider the decoupled system on $y \in \mathbb{R}$:
$$\begin{aligned}
\frac{s^2}{2}\frac{X'' - X'}{(X')^2} + (\rho - r) X' - r X + C(y) &= 0, \qquad C(y) \equiv e^{-y/\gamma} - \frac{r}{\alpha} y + c_0, \tag{X} \\
\frac{\eta(y)^2}{2}(w'' + w') + (\rho - r) w' - r w + e^{-y/\gamma} &= 0, \qquad \eta(y) \equiv \frac{s}{-X'(y)}, \tag{W}
\end{aligned}$$
where $c_0$ is fixed by
$$\alpha c_0 = -r\log(r) - \alpha u^\top \bar{D} + \rho - \bar{\rho}.$$
Define the linear differential operator $\mathcal{L}_0$ associated with (W):
$$\mathcal{L}_0 \phi \equiv b(y)(\phi'' + \phi') + (\rho - r) \phi' - r \phi, \qquad b(y) \equiv \frac{\eta(y)^2}{2} \gt  0,$$
so that (W) reads $\mathcal{L}_0 w + e^{-y/\gamma} = 0$.

**Proposition 1 (Converse dictionary).** *Suppose $(X, w) \in C^2(\mathbb{R})^2$ solves (X)–(W) with $X'(y) \lt  0$, $w(y) \gt  0$, $w'(y) \lt  0$ for all $y \in \mathbb{R}$, $\lim_{y\to-\infty} w(y) = +\infty$, and $\lim_{y\to+\infty} w(y) = 0$. Then $y \mapsto w(y)$ is a $C^2$ strictly decreasing bijection from $\mathbb{R}$ onto $(0, \infty)$. Writing $y(w) \equiv w^{-1}(w)$, define*
$$q(w) \equiv e^{y(w)} w^\gamma \gt  0, \qquad F(w) \equiv -\alpha\bigl(X(y(w)) - w\bigr) - y(w).$$
*Then $(q, F) \in C^2((0, \infty))^2$ satisfies (26)–(27) everywhere on $(0, \infty)$, with*
$$A(w) = \frac{\gamma}{w} - \frac{q'(w)}{q(w)} = -\frac{1}{w'(y)} \gt  0, \qquad Q(w) \equiv q(w)^{-1/\gamma} = \frac{e^{-y/\gamma}}{w},$$
$$R(y) \equiv A(w(y)) w(y) = -\frac{w(y)}{w'(y)}, \qquad \alpha + A(w) - F'(w) = \alpha A(w)\bigl(-X'(y)\bigr) \gt  0.$$
*Moreover, if $(X, w) \in C^\infty(\mathbb{R})^2$, then $(q, F) \in C^\infty((0, \infty))^2$.*

*Proof.* By the inverse function theorem, $y \in C^2((0, \infty))$ with $y'(w) = 1/w'(y(w)) \lt  0$ (and $C^\infty$ if $w \in C^\infty$). Differentiating $\log q(w) = y(w) + \gamma \log w$ gives
$$\frac{q'(w)}{q(w)} = \frac{1}{w'(y)} + \frac{\gamma}{w} \implies A(w) = -\frac{1}{w'(y)} \gt  0.$$
Setting $V(y) \equiv X(y) - w(y)$, we have $F(w) = -\alpha V(y(w)) - y(w)$, so
$$F'(w) = -\bigl(\alpha V'(y) + 1\bigr) y'(w) = A(w)\bigl(1 + \alpha V'(y)\bigr).$$
Hence $\alpha + A(w) - F'(w) = \alpha A(w)\bigl(-w'(y) - V'(y)\bigr) = \alpha A(w)\bigl(-X'(y)\bigr) \gt  0$, so the denominators in (26)–(27) never vanish. A direct calculation shows:
- the residual of (26) equals the residual of (W) divided by $(r - \rho) w'(y) \neq 0$, and
- when (W) and (X) hold (so that $V = X - w$ solves the linear equation that the two give together, with the constant $c_0$), the residual of (27) equals $(\alpha c_0 - k_f)/(r - \rho)$ with $k_f = -r\log(r) - \alpha u^\top \bar{D} + \rho - \bar{\rho}$, which vanishes for our choice of $c_0$. $\square$

---

## 2. Existence, convexity, uniqueness, and endpoint limits for $(X)$

Define the reference function
$$X_0(y) \equiv \frac{e^{-y/\gamma}}{Q_\infty} - \frac{y}{\alpha} + b_\infty, \qquad b_\infty \equiv \frac{c_0}{r} - \frac{\rho - r}{\alpha r}.$$
Note that $C(y) - r X_0(y) + (\rho - r) X_0'(y) = 0$ identically. Set
$$Z(y) \equiv X(y) - X_0(y), \qquad P(y) \equiv -X'(y), \qquad P_0(y) \equiv -X_0'(y) = \frac{e^{-y/\gamma}}{\gamma Q_\infty} + \frac{1}{\alpha} \gt  \frac{1}{\alpha},$$
so that $Z' = P_0 - P$ and $P = P_0 - Z'$. In terms of $(Z, P)$, equation (X) reads
$$Z' = P_0(y) - P, \qquad P' = P + \frac{2 P^2}{s^2}\bigl(-r Z - (\rho - r)(P - P_0(y))\bigr). \tag{Z-sys}$$
Let $Z_\infty \equiv \frac{\alpha s^2}{2 r} = \frac{z(\rho - r)}{\alpha r} \gt  0$, and define
$$B(y) \equiv \frac{e^{-y/\gamma}}{r\gamma} + \frac{1}{\alpha}.$$
Since $Q_\infty = r + (\rho - r)/\gamma \gt  r$, we have $B(y) \gt  P_0(y) \gt  1/\alpha$ for all $y \in \mathbb{R}$. Furthermore, $B(y)$ is strictly decreasing with $\lim_{y\to-\infty} B(y) = +\infty$ and $\lim_{y\to+\infty} B(y) = 1/\alpha$. Note also the algebraic identity
$$r\bigl(P - P_0(y)\bigr) + (\rho - r) P_0'(y) = r\bigl(P - B(y)\bigr), \tag{B-id}$$
which follows from $\frac{1}{\gamma Q_\infty}\left(1 + \frac{\rho - r}{r\gamma}\right) = \frac{1}{r\gamma}$.

### 2.1 Shooting in the value on $[a, \infty)$

Let $M \equiv \max\lbrace 1, 1/\gamma\rbrace$ and $\bar Z \equiv M Z_\infty$. Fix $a \in \mathbb{R}$ and $L \gt  B(a)$. Let $\chi$ be the clamp to $[\frac{1}{2\alpha}, L]$ and $\zeta$ the clamp to $[0, \bar Z]$, and consider
$$Z' = P_0(y) - \chi(P), \qquad P' = \chi(P) - \frac{2\chi(P)^2}{s^2}\bigl(r \zeta(Z) + (\rho - r)(\chi(P) - P_0(y))\bigr), \tag{T}$$
with $P_0(y)$ replaced by $P_0(a-1)$ for $y \lt  a - 1$. The right side is bounded, and Lipschitz in $(Z, P)$ with one constant. So there is one solution through every initial point, it exists on $\mathbb{R}$, and by Grönwall's inequality it depends continuously on the initial point, uniformly on compact intervals.

1. *Critical points of $Z$.* Let $y \ge a$ and $Z'(y) = 0$. Then $\chi(P) = P_0(y) \in (\frac{1}{\alpha}, L)$, so $P = P_0(y)$, the clamp $\chi$ is inactive near $y$, and
   $$Z''(y) = P_0'(y) - P_0(y) + \frac{2 r P_0(y)^2}{s^2} \zeta(Z(y)).$$
   - If $Z(y) \le 0$, then $Z''(y) = P_0'(y) - P_0(y) \lt  0$.
   - If $Z(y) \ge \bar Z$, write $x \equiv \alpha P_0(y) - 1 \gt  0$. Since $P_0' = -x/(\alpha\gamma)$ and $\frac{2r}{s^2}\bar Z = M\alpha$, we get $Z''(y) = \frac{1}{\alpha}\bigl[M(1 + x)^2 - (1 + x) - \frac{x}{\gamma}\bigr] \gt  0$, because $M \ge 1$ and $M \ge 1/\gamma$ give $M(1+x)^2 \ge 1 + \bigl(1 + \frac{1}{\gamma}\bigr)x + Mx^2$.
2. *Shooting.* For $\xi \in [0, \bar Z]$ take the solution with $Z(a) = \xi$, $P(a) = P_0(a)$, so that $Z'(a) = 0$. Let $U$ be the set of $\xi$ with $Z(y) \lt  0$ for some $y \ge a$, and $V$ the set with $Z(y) \gt  \bar Z$ for some $y \ge a$.
   - $U$ and $V$ are open, by continuous dependence at one $y$.
   - They are disjoint. If $Z(y_1) \lt  0$ and $Z(y_2) \gt  \bar Z$ with $y_1 \lt  y_2$, then $Z$ has an interior minimum below $0$ on $[a, y_2]$, against item 1; with $y_2 \lt  y_1$ it has an interior maximum above $\bar Z$ on $[a, y_1]$, again against item 1.
   - $0 \in U$ and $\bar Z \in V$, since $Z'(a) = 0$ and $Z''(a) \lt  0$, respectively $Z''(a) \gt  0$.

   As $[0, \bar Z]$ is connected, some $\xi$ lies in neither set, and for it $0 \le Z(y) \le \bar Z$ for all $y \ge a$. So $\zeta(Z) = Z$ there.
3. *Critical points of $P$.* Let $y_0 \ge a$ and $P'(y_0) = 0$. The clamp $\chi$ is 1-Lipschitz, so $\chi(P)$ has derivative $0$ at $y_0$ too, and by (B-id)
   $$P''(y_0) = \frac{2 r \chi(P(y_0))^2}{s^2}\bigl(\chi(P(y_0)) - B(y_0)\bigr). \tag{P-crit}$$
   - *No rise above $B$:* there is no $y_1 \ge a$ with $P(y_1) \ge B(y_1)$ and $P'(y_1) \gt  0$. For at a first later zero $y_0$ of $P'$ we would have $\chi(P(y_0)) \ge B(y_1) \gt  B(y_0)$, hence $P''(y_0) \gt  0$, which is impossible after $P' \gt  0$. So $P$ rises for ever, $Z' \le P_0(y_1) - B(y_1) \lt  0$ on $[y_1, \infty)$, and $Z \to -\infty$, against $Z \ge 0$.
   - *No fall below $1/\alpha$:* there is no $y_1 \ge a$ with $P(y_1) \lt  1/\alpha$ and $P'(y_1) \lt  0$. In the same way $P$ would fall for ever, $Z'$ would stay above a positive constant, and $Z \to +\infty$, against $Z \le \bar Z$.
4. *The truncation is not active.* We have $1/\alpha \lt  P(a) = P_0(a) \lt  B(a)$. If $P(y) \gt  B(a)$ for some $y \gt  a$, the mean value theorem gives a point $y_1 \in (a, y)$ with $P(y_1) \gt  B(a) \ge B(y_1)$ and $P'(y_1) \gt  0$, against item 3. If $P(y) \lt  1/\alpha$ for some $y \gt  a$, it gives a point with $P \lt  1/\alpha$ and $P' \lt  0$, again against item 3. So $\frac{1}{\alpha} \le P \le B(a) \lt  L$ on $[a, \infty)$, and $(Z, P)$ solves the original system (Z-sys) there.

### 2.2 The limit $a \to -\infty$

*A bound that does not depend on $a$.* Let $c \ge a + 1$. Then for all $y \ge c$
$$P(y) \le M_c \equiv \max\lbrace B(c - 1),  \bar Z + P_0(c - 1)\rbrace .$$
Suppose $P(y) \gt  M_c$. If $P(t) \le M_c$ for some $t \in [c - 1, y]$, there is a point in $(t, y)$ with $P \gt  M_c \ge B(c - 1)$ and $P' \gt  0$, against item 3. Otherwise $P \gt  M_c$ on $[c - 1, c]$, so $Z' \lt  -\bar Z$ there and $Z(c) \lt  Z(c - 1) - \bar Z \le 0$, a contradiction.

*The limit.* For $n \in \mathbb{N}$ let $(Z_n, P_n)$ be the solution of Section 2.1 with $a = -n - 1$. The points $(Z_n(0), P_n(0))$ lie in the compact set $[0, \bar Z] \times [\frac{1}{\alpha}, M_0]$, so a subsequence converges to some point $v$. For each $k \in \mathbb{N}$, all $(Z_n, P_n)$ with $n \ge k$ solve on $[-k, \infty)$ one and the same truncated system, with clamp $[\frac{1}{2\alpha}, M_{-k}]$. By continuous dependence the subsequence converges on $[-k, k]$ to the solution of that system through $v$. As $k$ is arbitrary, the limit $(Z, P)$ is defined on $\mathbb{R}$. It keeps the bounds $0 \le Z \le \bar Z$ and $\frac{1}{\alpha} \le P \le M_{-k}$ on $[-k, \infty)$, so it solves (Z-sys) on $\mathbb{R}$ and is $C^\infty$.

*$P' \le 0$ on $\mathbb{R}$.* Item 3 holds for this solution, which is bounded on every $[a, \infty)$. Suppose $P'(y_0) \gt  0$. Then $P(y_0) \lt  B(y_0)$ by item 3. Going left from $y_0$, at a first zero $m$ of $P'$ we would have $P(m) \le P(y_0) \lt  B(y_0) \lt  B(m)$, so $P''(m) \lt  0$, which is impossible with $P' \gt  0$ just right of $m$. So $P' \gt  0$ on $(-\infty, y_0]$ and $P \le P(y_0)$ there, while $P_0(y) \to +\infty$ as $y \to -\infty$. Hence $Z' = P_0 - P \ge 1$ on a left half line and $Z \to -\infty$ as $y \to -\infty$, a contradiction.

So $X \equiv X_0 + Z \in C^\infty(\mathbb{R})$ solves (X), with $X' = -P \lt  0$ and $P' \le 0$.

### 2.3 Endpoint limits and strict convexity of $X$

1. *$\lim_{y\to-\infty} P(y) = +\infty$:* Since $P$ is nonincreasing and $0 \le Z \le M Z_\infty$,
   $$P(y - 1) \ge \int_{y-1}^{y} P(\tau) d\tau = \int_{y-1}^{y} P_0(\tau) d\tau + Z(y - 1) - Z(y) \ge P_0(y) - M Z_\infty \to +\infty$$
   as $y \to -\infty$.
2. *$\lim_{y\to+\infty} P(y) = 1/\alpha$:* Since $P$ is nonincreasing and bounded below by $1/\alpha$, $P_\infty \equiv \lim_{y\to+\infty} P(y) \in [1/\alpha, \infty)$ exists. If $P_\infty \gt  1/\alpha$, then $P_0(y) \to 1/\alpha$ implies $Z'(y) = P_0(y) - P(y) \le -(P_\infty - 1/\alpha)/2 \lt  0$ for all sufficiently large $y$, forcing $Z(y) \to -\infty$, contradicting $Z \ge 0$.
3. *Strict convexity $P'(y) \lt  0$ (hence $X'' \gt  0$, $\eta' \gt  0$):* From (P-crit) (with $\chi(P) = P$), $P'(y_0) = 0$ and $P''(y_0) = 0$ imply $P(y_0) = B(y_0)$. Differentiating (Z-sys) at $y_0$ yields $P'''(y_0) = -\frac{2 r P(y_0)^2}{s^2} B'(y_0) \gt  0$, which forces $P'(y) \gt  0$ for $y \gt  y_0$ near $y_0$, contradicting $P' \le 0$. Thus $P'(y) \lt  0$ for all $y \in \mathbb{R}$, and hence $P(y) \gt  1/\alpha$, $X''(y) = -P'(y) \gt  0$, and $\eta(y) = s/P(y)$ is strictly increasing with $\lim_{y\to-\infty} \eta(y) = 0$ and $\lim_{y\to+\infty} \eta(y) = \alpha s$.
4. *$\lim_{y\to+\infty} Z(y) = Z_\infty$:*
   - If $Z$ oscillates as $y \to +\infty$: at any local maximum $y_2$ of $Z$ ($Z' = 0, Z'' \le 0$), we have $P(y_2) = P_0(y_2)$ and $P'(y_2) = P_0'(y_2) - Z''(y_2) \ge P_0'(y_2)$, so (Z-sys) gives
     $$Z(y_2) = \frac{s^2}{2 r P_0(y_2)}\left(1 - \frac{P'(y_2)}{P_0(y_2)}\right) \le \frac{s^2}{2 r P_0(y_2)}\left(1 - \frac{P_0'(y_2)}{P_0(y_2)}\right) \to Z_\infty.$$
     At any local minimum $y_1$ of $Z$ ($Z' = 0, Z'' \ge 0$), the opposite inequality gives $Z(y_1) \ge \frac{s^2}{2 r P_0(y_1)}\left(1 - \frac{P_0'(y_1)}{P_0(y_1)}\right) \to Z_\infty$. Hence $Z(y) \to Z_\infty$.
   - If $Z$ is eventually monotone as $y \to +\infty$: $L_+ \equiv \lim_{y\to+\infty} Z(y) \in [0, M Z_\infty]$ exists. If $L_+ \lt  Z_\infty$, set $\epsilon \equiv Z_\infty - L_+ \gt  0$. Because $P(y) - P_0(y) \to 0$ and $P(y) \to 1/\alpha$, equation (Z-sys) gives $P'(y) \to \frac{1}{\alpha} - \frac{2 r L_+}{\alpha^2 s^2} = \frac{2 r \epsilon}{\alpha^2 s^2} \gt  0$, contradicting $P(y) \to 1/\alpha$. Symmetrically, $L_+ \gt  Z_\infty$ gives $P'(y) \to -\frac{2 r (L_+ - Z_\infty)}{\alpha^2 s^2} \lt  0$, contradiction. Thus $L_+ = Z_\infty$.
5. *$\lim_{y\to-\infty} Z(y) = 0$:*
   - If $Z$ oscillates as $y \to -\infty$: at any local maximum $y_2$ of $Z$, $P(y_2) = P_0(y_2)$ and $P'(y_2) \ge P_0'(y_2)$, so
     $$0 \le Z(y_2) \le \frac{s^2}{2 r}\left(\frac{1}{P_0(y_2)} - \frac{P_0'(y_2)}{P_0(y_2)^2}\right) \to 0$$
     as $y_2 \to -\infty$ (since $P_0 \to +\infty$ and $-P_0'/P_0^2 \sim Q_\infty e^{y/\gamma} \to 0$). Thus $Z(y) \to 0$.
   - If $Z$ is eventually monotone as $y \to -\infty$: $L_- \equiv \lim_{y\to-\infty} Z(y) \in [0, M Z_\infty]$ exists. Suppose for contradiction that $L_- \gt  0$. Since $Z$ is bounded and monotone on $(-\infty, Y_0]$, we have $\int_{-\infty}^{Y_0} |Z'(\tau)| d\tau \lt  \infty$. Set $\delta \equiv \frac{r L_-}{4(\rho - r)} \gt  0$. From (Z-sys) with $P - P_0 = -Z'$,
     $$Z'' = P_0' - P + \frac{2 P^2}{s^2}\bigl(r Z - (\rho - r) Z'\bigr).$$
     Choose $Y_2 \le Y_0$ so negative that for all $y \le Y_2$: $Z(y) \ge L_-/2$, $P_0(y) \gt  2\delta$, and $\frac{r L_-}{8 s^2} P_0(y)^2 - P_0(y) + P_0'(y) - \delta \gt  1$ (since $P_0 \to +\infty$ and $P_0' = -P_0/\gamma + 1/(\alpha\gamma) = O(P_0)$). Then at every $y \le Y_2$ with $|Z'(y)| \le \delta$, we have $r Z - (\rho - r) Z' \ge r L_-/4$, $P = P_0 - Z' \ge P_0 - \delta \gt  P_0/2$, and hence
     $$Z''(y) \ge P_0'(y) - P_0(y) - \delta + \frac{r L_-}{8 s^2} P_0(y)^2 \gt  1.$$
     - If $Z' \ge 0$ on $(-\infty, Y_2]$: since $\int_{-\infty}^{Y_2} Z' d\tau \lt  \infty$, pick $y_1 \le Y_2$ with $0 \le Z'(y_1) \lt  \delta$. Decreasing $y$ below $y_1$, $Z'$ stays in $[0, \delta)$ (as $Z'' \gt  1 \gt  0$ at $Z' = \delta$) and satisfies $Z'' \gt  1$, so $Z'(y) \le Z'(y_1) - (y_1 - y) \lt  0$ for $y \lt  y_1 - \delta$, contradicting $Z' \ge 0$.
     - If $Z' \le 0$ on $(-\infty, Y_2]$: since $\int_{-\infty}^{Y_2} (-Z') d\tau \lt  \infty$, pick $y_1 \le Y_2 - 2\delta$ with $-\delta \lt  Z'(y_1) \le 0$. Increasing $y$ above $y_1$, $Z'$ stays in $(-\delta, 0]$ (as $Z'' \gt  1 \gt  0$ at $Z' = -\delta$) and satisfies $Z'' \gt  1$, so $Z'(y_1 + 2\delta) \ge Z'(y_1) + 2\delta \gt  0$, contradicting $Z' \le 0$.
     Thus $L_- = 0$.
6. *Rate of $b(y)$ and $\lim_{y\to-\infty} Z'(y) = 0$:*
   - From item 1 above, $P(y) \ge \frac{1}{2} P_0(y + 1) \ge \frac{e^{-(y+1)/\gamma}}{2\gamma Q_\infty}$ for all sufficiently negative $y$. Hence
     $$b(y) = \frac{s^2}{2 P(y)^2} = O(e^{2y/\gamma}) \qquad \text{as } y \to -\infty.$$
   - Fix $\epsilon \gt  0$. Since $Z(-\infty) = 0$, $P_0(-\infty) = +\infty$ and $P_0' \lt  0$ with $|P_0'| = O(P_0)$, there is $Y \in \mathbb{R}$ such that for all $y \le Y$: $0 \le r Z(y) \le \frac{(\rho - r)\epsilon}{2}$, $P_0(y) \gt  2\epsilon + 1$, and $\frac{2(\rho - r)\epsilon}{s^2} p^2 \gt  p + |P_0'(y)| + 1$ for every $p \ge P_0(y)$.
     - *$Z'$ cannot be $\le -\epsilon$.* At any $y \le Y$ with $Z'(y) \le -\epsilon$ we have $P(y) = P_0(y) - Z'(y) \ge P_0(y)$ and $r Z - (\rho - r) Z' \ge (\rho - r)\epsilon$, so $Z''(y) \ge P_0'(y) - P(y) + \frac{2(\rho - r)\epsilon}{s^2} P(y)^2 \gt  1$. So $Z'$ decreases further when $y$ decreases, $Z' \le -\epsilon$ on the whole half line to the left, and $Z(y) \to +\infty$ as $y \to -\infty$, contradicting $Z(-\infty) = 0$.
     - *$Z'$ cannot be $\ge \epsilon$.* Here only the level $Z' = \epsilon$ is used (for large $Z'$ the lower bound on $P = P_0 - Z'$ is lost). At any $y \le Y$ with $Z'(y) = \epsilon$ we have $P(y) = P_0(y) - \epsilon \gt  0$ and $r Z - (\rho - r) Z' \le -\frac{(\rho - r)\epsilon}{2} \lt  0$, so $Z''(y) \lt  P_0'(y) - P(y) \lt  0$. Hence, going left from a point $y_1 \le Y$ with $Z'(y_1) \ge \epsilon$, $Z'$ cannot pass below $\epsilon$. So $Z' \ge \epsilon$ on $(-\infty, y_1]$ and $Z(y) \le Z(y_1) - \epsilon(y_1 - y) \to -\infty$, contradicting $Z \ge 0$.
     Hence $\lim_{y\to-\infty} Z'(y) = 0$. In particular, $b'(y) = -\frac{s^2 P'(y)}{P(y)^3} = -\frac{s^2}{P(y)^2} + \frac{2}{P(y)}(r Z - (\rho - r) Z') \to 0$ as $y \to -\infty$.

### 2.4 Uniqueness of $X$

If $X_1, X_2$ are two solutions of (X) on $\mathbb{R}$ with $X_i' \lt  0$ and $\lim_{y\to-\infty}(X_i - X_0) = 0$, $\lim_{y\to+\infty}(X_i - X_0) = Z_\infty$, set $d \equiv X_2 - X_1$. Then $d(\pm\infty) = 0$. If $d \not\equiv 0$, after possibly swapping labels, $d$ attains a positive global maximum at some $y_{\ast} \in \mathbb{R}$, where $d'(y_{\ast}) = 0$ (so $X_1'(y_{\ast}) = X_2'(y_{\ast}) = -P \lt  0$) and $d''(y_{\ast}) \le 0$. Subtracting (X) for $X_1$ from (X) for $X_2$ at $y_{\ast}$ gives
$$\frac{s^2}{2 P^2} d''(y_{\ast}) = r d(y_{\ast}) \gt  0,$$
a contradiction. Thus $X_1 \equiv X_2$.

---

## 3. Existence, positivity, and endpoint limits for $(W)$

With $X \in C^\infty(\mathbb{R})$ fixed from Section 2, $b(y) = \eta(y)^2/2 \in C^\infty(\mathbb{R})$ is strictly increasing with $\lim_{y\to-\infty} b(y) = 0$ and $\lim_{y\to+\infty} b(y) = \frac{\alpha^2 s^2}{2} = z(\rho - r)$. The homogeneous equation is
$$\mathcal{L}_0 \phi \equiv b(y)(\phi'' + \phi') + (\rho - r)\phi' - r\phi = 0. \tag{W0}$$
Its constant-coefficient limit as $y \to +\infty$ has characteristic polynomial
$$\frac{\alpha^2 s^2}{2}(\lambda^2 + \lambda) + (\rho - r)\lambda - r = 0.$$
With $\lambda = -1/x$, this is equivalent to $x G(x) = 0$ (up to a negative constant factor), so its two real roots are
$$\lambda_1 = -\frac{1}{K} \lt  0 \lt  \lambda_2 = \frac{1}{|K'|},$$
where $K \in (0, 1)$ and $K' \lt  0$ are the unique positive and negative roots of $G(x) = 0$.

### 3.1 Homogeneous basis $(\phi_+, \phi_-)$

1. *Decaying solution at $+\infty$ ($\phi_+$):* By Levinson's theorem for linear ODEs with asymptotically constant coefficients (Coddington and Levinson, *Theory of Ordinary Differential Equations*, 1955, Ch. 3, Thm. 8.1), since $\lambda_1 \lt  0 \lt  \lambda_2$ are distinct real roots and $b'(y) \in L^1([0, \infty))$ (as $b$ is bounded and strictly increasing), there exists a solution $\phi_+ \in C^\infty(\mathbb{R})$ of (W0) satisfying
   $$\phi_+(y) = e^{-y/K}\bigl(1 + o(1)\bigr), \qquad \phi_+'(y) = -\frac{1}{K} e^{-y/K}\bigl(1 + o(1)\bigr) \qquad \text{as } y \to +\infty.$$
   *Sign of $\phi_+$ and $\phi_+'$:* For large $y$, $\phi_+ \gt  0$ and $\phi_+' \lt  0$. Going left from $+\infty$, $\phi_+$ cannot attain a positive local maximum (at a positive maximum, $\phi_+'' \le 0$ implies $\mathcal{L}_0 \phi_+ \le -r\phi_+ \lt  0$, contradiction). Therefore $\phi_+'(y) \lt  0$ and $\phi_+(y) \gt  0$ for all $y \in \mathbb{R}$.
2. *Decaying solution at $-\infty$ ($\phi_-$):* For each $n \ge 1$, the linear Dirichlet problem $\mathcal{L}_0 \phi_{-,n} = 0$ on $[-n, n]$ with $\phi_{-,n}(-n) = 0$ and $\phi_{-,n}(n) = 1$ has a unique solution (by the maximum principle, since $-r \lt  0$), satisfying $0 \lt  \phi_{-,n}(y) \lt  1$ and $\phi_{-,n}'(y) \gt  0$ on $(-n, n]$. Its logarithmic derivative $v_n \equiv \phi_{-,n}'/\phi_{-,n} \gt  0$ satisfies the Riccati equation
   $$v_n' = -v_n^2 - v_n + \frac{r - (\rho - r) v_n}{b(y)} = -v_n^2 - v_n - \frac{\rho - r}{b(y)}(v_n - k), \qquad v_n(-n^+) = +\infty.$$
   Whenever $u_n \equiv v_n - k \gt  0$, we have $u_n' \lt  -u_n^2$, so $(1/u_n)' \gt  1$. Integrating from $-n^+$ gives
   $$0 \lt  v_n(y) \lt  k + \frac{1}{y + n} \qquad \text{for all } y \in (-n, n].$$
   Hence on every compact $[c, d] \subset \mathbb{R}$ (with $n \gt  |c| + 1$), $0 \lt  v_n(y) \lt  k + 1$, so the normalized functions $w_{-,n}(y) \equiv \phi_{-,n}(y)/\phi_{-,n}(0) = \exp\left(\int_0^y v_n(\tau) d\tau\right)$ are uniformly bounded away from $0$ and $\infty$ on $[c, d]$, and (W0) yields uniform bounds on all derivatives. By Arzelà–Ascoli, a subsequence converges in $C^2_{\mathrm{loc}}(\mathbb{R})$ to a solution $\phi_- \in C^\infty(\mathbb{R})$ of (W0) with $\phi_-(0) = 1$, $\phi_- \gt  0$, and $v_- \equiv \phi_-'/\phi_- \in (0, k]$ everywhere.
   - *Asymptotics as $y \to -\infty$:* Set $C_b \equiv \frac{2(k^2 + k)}{\rho - r}$. Whenever $v_-(y) = k - C_b b(y)$ (with $y$ negative enough that $C_b b(y) \lt  k$), the Riccati equation gives $v_-' = -(k - C_b b)^2 - (k - C_b b) + (\rho - r) C_b \gt  k^2 + k \gt  0 \gt  -C_b b'(y) = (k - C_b b)'$ (since $b' \gt  0$). If $v_-(y_0) \lt  k - C_b b(y_0)$ for some sufficiently negative $y_0$, decreasing $y$ keeps $v_- \lt  k - C_b b$ with $v_-' \gt  k^2 + k$, forcing $v_-$ negative in finite backward time, contradicting $v_- \gt  0$. Thus $k - C_b b(y) \le v_-(y) \le k$ for all sufficiently negative $y$. Because $b(y) = O(e^{2y/\gamma}) \in L^1(-\infty, 0)$ (Section 2.3 item 6), $\int_{-\infty}^0 (k - v_-(\tau)) d\tau \lt  \infty$, so $\phi_-(y) = c_- e^{ky}(1 + O(e^{2y/\gamma}))$ with $c_- \gt  0$; in particular $\lim_{y\to-\infty} \phi_-(y) = 0$.
   - *Asymptotics as $y \to +\infty$:* Since $\phi_+$ is the decaying mode ($e^{-y/K}$) and $\phi_-$ is linearly independent ($\phi_-(0) = 1, \phi_-' \gt  0$), $\phi_-(y) \sim c_+ e^{\lambda_2 y} \to +\infty$ as $y \to +\infty$ for some $c_+ \gt  0$ (by Levinson's theorem, as in item 1).
3. *Wronskian and fast-mode rate at $-\infty$:* Define $W(y) \equiv \phi_-(y)\phi_+'(y) - \phi_-'(y)\phi_+(y)$. Since $\phi_-, \phi_+ \gt  0$, $\phi_-' \gt  0$, and $\phi_+' \lt  0$, we have $W(y) \lt  0$ for all $y \in \mathbb{R}$. By Abel's formula,
   $$W'(y) = -\left(1 + \frac{\rho - r}{b(y)}\right) W(y).$$
   As $y \to +\infty$, $|W(y)| \sim c_+(\lambda_2 - \lambda_1) e^{(\lambda_2 + \lambda_1) y}$. As $y \to -\infty$, let $E(y) \equiv |W(y)|/\phi_-(y)^2 \gt  0$. Then $(\phi_+/\phi_-)' = -E$, so $\phi_+(y)/\phi_-(y) = \phi_+(0)/\phi_-(0) + \int_y^0 E(\tau) d\tau$, and
   $$\frac{E'(y)}{E(y)} = -\left(1 + \frac{\rho - r}{b(y)}\right) - 2 v_-(y).$$
   Since $b(y) \to 0$, $b'(y) \to 0$ (Section 2.3 item 6), and $v_-(y) \to k$, L'Hôpital's rule (in the form that asks only that the denominator tends to $+\infty$; it does, since $E'/E \lt  -1$ for all sufficiently negative $y$ gives $\int_y^0 E(\tau) d\tau \to +\infty$, and no lower bound on $b$ is needed) applied to $\frac{b(y)|W(y)|}{\phi_-(y)\phi_+(y)} = \frac{b(y) E(y)}{\phi_+(y)/\phi_-(y)}$ gives
   $$\lim_{y\to-\infty} \frac{b(y)|W(y)|}{\phi_-(y)\phi_+(y)} = \lim_{y\to-\infty} \Bigl[(\rho - r) - b'(y) + b(y)\bigl(1 + 2 v_-(y)\bigr)\Bigr] = \rho - r.$$
   Using $|W|/(\phi_-\phi_+) = |\phi_+'|/\phi_+ + v_-$ and $b(y) v_-(y) \to 0$, we obtain
   $$\lim_{y\to-\infty} \frac{b(y)|\phi_+'(y)|}{\phi_+(y)} = \rho - r,$$
   and hence $\phi_+(y)$ grows doubly exponentially as $y \to -\infty$ (since $b(y) = O(e^{2y/\gamma})$ implies $\int_y^0 \frac{\rho - r}{b(\tau)} d\tau \ge c e^{-2y/\gamma}$).

### 3.2 Green's-function solution of (W) for all $\gamma \gt  0$

Define
$$w(y) \equiv \phi_+(y) \int_{-\infty}^y \frac{\phi_-(\tau) e^{-\tau/\gamma}}{b(\tau)|W(\tau)|} d\tau + \phi_-(y) \int_y^{+\infty} \frac{\phi_+(\tau) e^{-\tau/\gamma}}{b(\tau)|W(\tau)|} d\tau. \tag{G}$$

*Convergence of both integrals (all $\gamma \gt  0$):*
- As $\tau \to -\infty$: using $b(\tau)|W(\tau)| = (\rho - r + o(1)) \phi_-(\tau) \phi_+(\tau)$, the first integrand is $\frac{1 + o(1)}{\rho - r} \frac{e^{-\tau/\gamma}}{\phi_+(\tau)}$. Because $\phi_+(\tau)$ grows doubly exponentially as $\tau \to -\infty$ (since $b(\tau) \to 0$ and in fact $b(\tau) = O(e^{2\tau/\gamma})$), the first integral converges rapidly at $-\infty$ for every $\gamma \gt  0$.
- As $\tau \to +\infty$: the second integrand is asymptotic to
  $$\frac{2}{\alpha^2 s^2 c_+(\lambda_2 - \lambda_1)} e^{-\tau(\lambda_2 + 1/\gamma)},$$
  which converges exponentially since $\lambda_2 + 1/\gamma \gt  0$ for every $\gamma \gt  0$.

*Verification:* Differentiating (G) directly gives
$$w'(y) = \phi_+'(y) \int_{-\infty}^y \frac{\phi_- e^{-\tau/\gamma}}{b|W|} d\tau + \phi_-'(y) \int_y^{+\infty} \frac{\phi_+ e^{-\tau/\gamma}}{b|W|} d\tau,$$
$$w''(y) = \phi_+''(y) \int_{-\infty}^y \frac{\phi_- e^{-\tau/\gamma}}{b|W|} d\tau + \phi_-''(y) \int_y^{+\infty} \frac{\phi_+ e^{-\tau/\gamma}}{b|W|} d\tau + \frac{W(y)}{b(y)|W(y)|} e^{-y/\gamma}.$$
Since $W(y)/|W(y)| = -1$, we obtain $\mathcal{L}_0 w = -e^{-y/\gamma}$, so $w \in C^\infty(\mathbb{R})$ solves (W) on $\mathbb{R}$. Because both integrands and $\phi_\pm$ are strictly positive, $w(y) \gt  0$ for all $y \in \mathbb{R}$.

*(Note: for $\gamma = 1$, $w(y) = e^{-y}/\rho$ solves (W) identically for every $b(y)$.)*

### 3.3 Endpoint limits of $w$, $Q$, and $R$ (proved before Section 4)

*As $y \to -\infty$ (all $\gamma \gt  0$):*
- For the second term of (G), using $b(\tau)|W(\tau)| \sim (\rho - r)\phi_-(\tau)\phi_+(\tau)$ and $\phi_-(\tau) \sim c_- e^{k\tau}$:
  $$\phi_-(y)\int_y^{+\infty} \frac{\phi_+(\tau) e^{-\tau/\gamma}}{b(\tau)|W(\tau)|} d\tau \sim \frac{e^{k y}}{\rho - r} \int_y^{+\infty} e^{-(k + 1/\gamma)\tau} d\tau = \frac{e^{-y/\gamma}}{(\rho - r)(k + 1/\gamma)} = \frac{e^{-y/\gamma}}{Q_\infty}.$$
- For the first term of (G), by L'Hôpital's rule:
  $$\frac{\int_{-\infty}^y \frac{e^{-\tau/\gamma}}{(\rho - r)\phi_+(\tau)} d\tau}{e^{-y/\gamma}/\phi_+(y)} \sim \frac{1}{\rho - r} \cdot \frac{1}{-\frac{1}{\gamma} - \frac{\phi_+'(y)}{\phi_+(y)}} \sim \frac{b(y)}{(\rho - r)^2} \to 0.$$
Therefore, for all $\gamma \gt  0$,
$$\lim_{y\to-\infty} w(y) = +\infty, \qquad \lim_{y\to-\infty} Q(y) = \lim_{y\to-\infty} \frac{e^{-y/\gamma}}{w(y)} = Q_\infty, \qquad \lim_{y\to-\infty} R(y) = \lim_{y\to-\infty} \frac{-w(y)}{w'(y)} = \gamma.$$
(The limit for $R$ follows from the same calculation applied to the formula for $w'(y)$: the second term dominates and gives $w'(y) \sim -\frac{1}{\gamma} \frac{e^{-y/\gamma}}{Q_\infty}$.)

*As $y \to +\infty$:* The second term of (G) is asymptotic to $\frac{2}{\alpha^2 s^2 (\lambda_2 - \lambda_1)(\lambda_2 + 1/\gamma)} e^{-y/\gamma}$. For the first term, the integrand is asymptotic to $\frac{2}{\alpha^2 s^2 (\lambda_2 - \lambda_1)} e^{\tau(1/K - 1/\gamma)}$ (since $-\lambda_1 = 1/K$):
1. *If $\gamma \gt  K$:* $1/K - 1/\gamma \gt  0$, so the first term is asymptotic to $\frac{2}{\alpha^2 s^2 (\lambda_2 - \lambda_1)(1/K - 1/\gamma)} e^{-y/\gamma}$. Summing both terms and using $\frac{1}{\lambda_2 - \lambda_1}\left(\frac{1}{\lambda_2 + 1/\gamma} + \frac{1}{-1/\gamma - \lambda_1}\right) = \frac{1}{(\lambda_2 + 1/\gamma)(-1/\gamma - \lambda_1)}$ gives
   $$w(y) \sim \frac{e^{-y/\gamma}}{Q_0}, \qquad w'(y) \sim -\frac{e^{-y/\gamma}}{\gamma Q_0} \qquad \text{as } y \to +\infty,$$
   so $w(+\infty) = 0$, $Q(+\infty) = Q_0 \in (0, \infty)$, and $R(+\infty) = \gamma$.
2. *If $\gamma = K$ (resonance):* $1/K - 1/\gamma = 0$, so the first integral grows as $c_1 y$ with $c_1 \equiv \frac{2}{\alpha^2 s^2(\lambda_2 - \lambda_1)} \gt  0$. Thus
   $$w(y) \sim c_1 y e^{-y/K}, \qquad w'(y) \sim -\frac{c_1}{K} y e^{-y/K} \qquad \text{as } y \to +\infty,$$
   so $w(+\infty) = 0$, $Q(+\infty) = 0$, and $R(+\infty) = K = \gamma$.
3. *If $\gamma \lt  K$:* $1/K - 1/\gamma \lt  0$, so the first integral converges to a positive constant $C_+ \in (0, \infty)$. Thus
   $$w(y) \sim C_+ e^{-y/K}, \qquad w'(y) \sim -\frac{C_+}{K} e^{-y/K} \qquad \text{as } y \to +\infty,$$
   so $w(+\infty) = 0$, $Q(+\infty) = 0$, and $R(+\infty) = K$.

### 3.4 Uniqueness of $w$

Any two solutions $w_1, w_2$ of (W) differ by $c_+ \phi_+ + c_- \phi_-$ for some constants $c_+, c_- \in \mathbb{R}$. If both satisfy $w_i(y) = O(e^{-y/\gamma})$ as $y \to -\infty$ and $\lim_{y\to+\infty} w_i(y) = 0$, then $w_2 - w_1$ tends to $0$ at $+\infty$ (forcing $c_- = 0$, since $\phi_-(+\infty) = +\infty$) and is $O(e^{-y/\gamma})$ at $-\infty$ (forcing $c_+ = 0$, since $\phi_+$ grows doubly exponentially at $-\infty$). Thus $w_1 \equiv w_2$.

---

## 4. Two-point arguments: $R$ between $1$ and $\gamma$, monotonicity of $q$, and $w' \lt  0$

In Sections 4.1–4.2 we use the endpoint limits proved in Section 3.3 and the strict monotonicity $\eta'(y) \gt  0$ proved in Section 2.3.

### 4.1 $R$ against $1$, and $w' \lt  0$: $W_t(y) \equiv e^y w(y)$

Substituting $w = e^{-y} W_t$ into (W) gives
$$b(y)(W_t'' - W_t') + (\rho - r) W_t' - \rho W_t + S(y) = 0, \qquad S(y) \equiv e^{y(1 - 1/\gamma)}.$$
At any critical point $W_t'(y_0) = 0$, $b(y_0) W_t''(y_0) = \rho W_t(y_0) - S(y_0)$.

- *If $\gamma \gt  1$:* $S/\rho$ is strictly increasing, and by Section 3.3, $W_t(-\infty) = 0$ and $W_t(+\infty) = +\infty$. If $W_t' \lt  0$ somewhere, $W_t$ attains a local maximum $y_1$ followed by a local minimum $y_2 \gt  y_1$ with $W_t(y_1) \gt  W_t(y_2)$. Then $\rho W_t(y_1) \le S(y_1) \lt  S(y_2) \le \rho W_t(y_2) \lt  \rho W_t(y_1)$, contradiction. At a tangent point $W_t' = W_t'' = 0$, differentiating gives $b W_t''' = -S' \lt  0$, ruling out touching from below. Thus $W_t' \gt  0$ everywhere. Since $W_t' = e^y(w + w')$, we get $w + w' \gt  0$, i.e. $R(y) \gt  1$ (when $w' \lt  0$, which follows from Section 4.2 below).
- *If $\gamma \lt  1$:* $S/\rho$ is strictly decreasing, and by Section 3.3, $W_t(-\infty) = +\infty$ and $W_t(+\infty) = 0$. If $W_t' \gt  0$ somewhere, $W_t$ attains a local minimum $y_1$ followed by a local maximum $y_2 \gt  y_1$ with $W_t(y_1) \lt  W_t(y_2)$. Then $\rho W_t(y_2) \le S(y_2) \lt  S(y_1) \le \rho W_t(y_1) \lt  \rho W_t(y_2)$, contradiction. At a tangent point $W_t' = W_t'' = 0$, $b W_t''' = -S' \gt  0$, ruling out touching from above. Thus $W_t' \lt  0$ everywhere, which immediately gives $w'(y) \lt  -w(y) \lt  0$ and $R(y) \lt  1$ for all $y \in \mathbb{R}$.

### 4.2 $R$ against $\gamma$, and monotonicity of $q$: $T(y) \equiv e^{y/\gamma} w(y) = 1/Q(y)$

Substituting $w = e^{-y/\gamma} T$ into (W) gives
$$b(y)\left(T'' + \left(1 - \frac{2}{\gamma}\right) T'\right) + (\rho - r) T' - \kappa(y) T + 1 = 0, \qquad \kappa(y) \equiv r + \frac{\rho - r}{\gamma} + b(y)\frac{\gamma - 1}{\gamma^2}.$$
At any critical point $T'(y_0) = 0$, $b(y_0) T''(y_0) = \kappa(y_0) T(y_0) - 1$. Since $b$ is strictly increasing from $0$ to $\alpha^2 s^2/2$, $\kappa$ moves strictly monotonically from $\kappa(-\infty) = Q_\infty \gt  0$ to $\kappa(+\infty) = Q_0$.

- *If $\gamma \gt  1$:* $\kappa$ is strictly increasing and $\kappa(y) \gt  Q_\infty \gt  0$ everywhere, so $1/\kappa$ is strictly decreasing from $1/Q_\infty = T(-\infty)$ to $1/Q_0 = T(+\infty)$. If $T' \gt  0$ somewhere, $T$ attains a local maximum $y_2 \in \mathbb{R}$ with $T(y_2) \gt  T(+\infty)$ and $T(y_2) \le 1/\kappa(y_2)$. Going left from $y_2$, either $T$ attains a local minimum $y_1 \lt  y_2$ with $T(y_1) \lt  T(y_2)$ (giving $T(y_2) \le 1/\kappa(y_2) \lt  1/\kappa(y_1) \le T(y_1) \lt  T(y_2)$, contradiction), or $T$ rises monotonically from $T(-\infty) = 1/Q_\infty$ to $y_2$ (giving $T(y_2) \le 1/\kappa(y_2) \lt  1/Q_\infty = T(-\infty) \lt  T(y_2)$, contradiction). At a tangent point $T' = T'' = 0$, $b T''' = \kappa' T \gt  0$, ruling out touching from below. Thus $T'(y) \lt  0$ everywhere. Since $T' = e^{y/\gamma}(w/\gamma + w')$, this gives $w'(y) \lt  -w(y)/\gamma \lt  0$, $R(y) \lt  \gamma$, and $Q = 1/T$ strictly increasing in $y$ (so $q(w) = Q^{-\gamma}$ is strictly increasing in $w$).
- *If $\gamma \lt  1$ (including $\kappa \le 0$ when $\gamma \le K$):* $\kappa$ is strictly decreasing from $Q_\infty \gt  0$ to $Q_0$. By Section 3.3, $T(-\infty) = 1/Q_\infty$, and $T(+\infty)$ equals either $1/Q_0 \gt  1/Q_\infty$ ($\gamma \gt  K$) or $+\infty$ ($\gamma \le K$). Suppose for contradiction that $T' \lt  0$ somewhere. Then either:
  - $T$ attains a local minimum at some $y_1 \in \mathbb{R}$ (with $T'(y_1) = 0$, $T''(y_1) \ge 0$, $T(y_1) \gt  0$), preceded by either a local maximum $y_2 \lt  y_1$ with $T(y_2) \gt  T(y_1)$, or $T$ falling monotonically from $T(-\infty) = 1/Q_\infty$ to $y_1$. At $y_1$, $\kappa(y_1) T(y_1) = 1 + b(y_1) T''(y_1) \ge 1 \gt  0$ forces $\kappa(y_1) \gt  0$ (a local minimum with $T \gt  0$ cannot lie in $\lbrace \kappa \le 0\rbrace$) and $T(y_1) \ge 1/\kappa(y_1)$. Since $\kappa$ is strictly decreasing, $\kappa(y_2) \gt  \kappa(y_1) \gt  0$ gives $T(y_2) \le 1/\kappa(y_2) \lt  1/\kappa(y_1) \le T(y_1) \lt  T(y_2)$, contradiction; and falling from $T(-\infty)$ gives $T(y_1) \ge 1/\kappa(y_1) \gt  1/Q_\infty = T(-\infty) \gt  T(y_1)$, contradiction.
  - Or $T$ falls monotonically to $T(+\infty)$ from a local maximum $y_2 \in \mathbb{R}$ with no minimum to its right. This is impossible when $\gamma \le K$ (since $T(+\infty) = +\infty$); when $\gamma \gt  K$, $\kappa(y) \gt  Q_0 \gt  0$ everywhere, so $T(y_2) \le 1/\kappa(y_2) \lt  1/Q_0 = T(+\infty)$, contradicting $T(y_2) \gt  T(+\infty)$.
  - At a tangent point $T' = T'' = 0$, $\kappa T = 1 \gt  0$ and $b T''' = \kappa' T \lt  0$, ruling out touching from above.

  Thus $T'(y) \gt  0$ everywhere on $\mathbb{R}$, giving $R(y) \gt  \gamma$ and $Q = 1/T$ strictly decreasing in $y$ (so $q(w) = Q^{-\gamma}$ is strictly decreasing in $w$).

*(For $\gamma = 1$, $w = e^{-y}/\rho$ gives $w' = -w \lt  0$, $R \equiv 1$, and $q \equiv 1/\rho$.)*

---

## 5. $A(w)$ is strictly decreasing on $(0, \infty)$ for $\gamma \le \rho/r$

No other section uses that $A$ is decreasing. Since $\rho \gt  r$, the case $\gamma \le 1$ is contained in $\gamma \le \rho/r$. It is treated apart because the inequality between $w$ and $-w'$ turns round at $\gamma = 1$.

Since $A(w) = -1/w'(y)$ and $y'(w) = 1/w'(y) \lt  0$, we have $A'(w) = w''(y)/(w'(y))^3$, so
$$A'(w) \lt  0 \iff w''(y) \gt  0.$$
Equivalently, differentiating $w' = -w/R$ gives $w'' = \frac{w}{R^2}(1 + R')$, so $w''(y) \gt  0 \iff R'(y) \gt  -1$.

### 5.1 Case $\gamma = 1$

Here $w(y) = e^{-y}/\rho$, so $w''(y) = e^{-y}/\rho \gt  0$ and $A'(w) = -1/w^2 \lt  0$.

### 5.2 Case $1 \lt  \gamma \le \rho/r$

Write $d = \rho - r$, $E = e^{-y/\gamma}$ and $g = -w' \gt  0$. By Section 4.1, $R \gt  1$, that is $g \lt  w$. By Section 2.3, $b \gt  0$ and $b' \gt  0$. Equation (W), and (W) differentiated once, read in terms of $g$
$$E = r w + (d + b) g + b g', \qquad b g'' + (b + b' + d) g' + (b' - r) g + \frac{E}{\gamma} = 0. \tag{g}$$
We show $g' \lt  0$ everywhere, which is $w'' \gt  0$ and so $A' \lt  0$.

Suppose $g'(y_0) \ge 0$ for some $y_0$. By Section 3.3, $g = w/R \to \infty$ as $y \to -\infty$. So $g$ has a minimum on $(-\infty, y_0]$, at a point $y_1$. Then $g'(y_1) = 0$: if $y_1 \lt  y_0$ the minimum is in the interior, and if $y_1 = y_0$ then $g'(y_0) \le 0$ as well. Also $g''(y_1) \ge 0$, because $g \ge g(y_1)$ to the left of $y_1$.

At $y_1$ the second equation of (g) gives $(r - b') g \ge E/\gamma$, and since $b' \gt  0$,
$$g(y_1) \gt  \frac{E(y_1)}{\gamma r}.$$
The first equation of (g) with $g' = 0$ and $w \gt  g$ gives $E \gt  (r + d + b) g = (\rho + b) g$, so
$$g(y_1) \lt  \frac{E(y_1)}{\rho + b(y_1)}.$$
Together $\rho + b(y_1) \lt  \gamma r$. But $b \gt  0$ and $\gamma r \le \rho$, a contradiction.

*Two equations for later use (every $\gamma$).* Dividing (W) by $w$ and using $w'/w = -1/R$, $w''/w = R'/R^2 + 1/R^2$ and $Q = e^{-y/\gamma}/w$ gives
$$R' = (R - 1) - \frac{2 R^2}{\eta^2}\left(Q - r - \frac{\rho - r}{R}\right), \qquad Q' = Q\left(\frac{1}{R} - \frac{1}{\gamma}\right) = \frac{Q(\gamma - R)}{\gamma R}. \tag{RQ}$$

### 5.3 Case $\gamma \lt  1$

Define $N(y) \equiv -\bigl(w(y) + w'(y)\bigr)$. By Section 4.1, $R(y) \lt  1$, so $N(y) = w(y)(1/R(y) - 1) \gt  0$ for all $y \in \mathbb{R}$. Adding (W) and its derivative with respect to $y$ gives the exact identity:
$$b(y) N'' + \bigl(b(y) + b'(y) + \rho - r\bigr) N' - r N + S_N(y) = 0, \qquad S_N(y) \equiv \left(\frac{1}{\gamma} - 1\right) e^{-y/\gamma} \gt  0.$$
Here the zero-order coefficient is the constant $r \gt  0$, and the source $S_N$ is positive and strictly decreasing in $y$.

*Endpoint limits of $N$:*
- As $y \to -\infty$: by Section 3.3, $w(y) \sim e^{-y/\gamma}/Q_\infty \to +\infty$ and $R(y) \to \gamma \lt  1$, so $N(y) = w(y)(1/R(y) - 1) \to +\infty$.
- As $y \to +\infty$: by Sections 3.3 and 4.2, $w(y) \to 0$ and $R(y) \gt  \gamma \gt  0$ everywhere, so $0 \lt  N(y) \lt  w(y)(1/\gamma - 1) \to 0$.

*Proof that $N'(y) \le 0$:* Suppose for contradiction that $N'(y_0) \gt  0$ for some $y_0 \in \mathbb{R}$. Since $N(+\infty) = 0 \lt  N(y_0)$, $N$ attains a global maximum on $[y_0, \infty)$ at some interior point $y_2 \gt  y_0$ with $N(y_2) \gt  N(y_0)$. Since $N(-\infty) = +\infty \gt  N(y_0)$, $N$ attains a global minimum on $(-\infty, y_2]$ at some interior point $y_1 \lt  y_2$ with $N(y_1) \lt  N(y_0) \lt  N(y_2)$. At $y_1$ ($N' = 0, N'' \ge 0$), $r N(y_1) \ge S_N(y_1)$; at $y_2$ ($N' = 0, N'' \le 0$), $r N(y_2) \le S_N(y_2)$. Since $S_N$ is strictly decreasing,
$$r N(y_2) \le S_N(y_2) \lt  S_N(y_1) \le r N(y_1) \lt  r N(y_2),$$
a contradiction. Thus $N'(y) \le 0$ for all $y \in \mathbb{R}$.

Finally, by the identity $w'' = N + w - N'$, since $N \gt  0$, $w \gt  0$, and $-N' \ge 0$, we obtain
$$w''(y) \gt  N(y) + w(y) \gt  0 \qquad \text{for all } y \in \mathbb{R},$$
and therefore $A'(w) \lt  0$ for all $w \gt  0$.

---

## 6. Endpoint limits of $F$, $w F'$, and $w^2 F''$

### 6.1 Limits of $F(w)$ and rate of $T - 1/Q_\infty$ as $y \to -\infty$

*Barrier estimate for $h(y) \equiv T(y) - 1/Q_\infty$ as $y \to -\infty$:* Pick any $m$ with $\frac{1}{\gamma} \lt  m \lt  \min\left\lbrace \frac{2}{\gamma},  k + \frac{1}{\gamma}\right\rbrace$. Then $(\rho - r) m - Q_\infty = (\rho - r)(m - k - 1/\gamma) \lt  0$. The equation for $h$ is
$$\mathcal{L}_T h \equiv b(y)\left(h'' + \left(1 - \frac{2}{\gamma}\right) h'\right) + (\rho - r) h' - \kappa(y) h = b(y)\frac{\gamma - 1}{\gamma^2 Q_\infty}.$$
For any $c \gt  0$,
$$\mathcal{L}_T(c e^{my}) = c e^{my}\Bigl[\bigl((\rho - r) m - Q_\infty\bigr) + O(b(y))\Bigr].$$
Since $b(y) = O(e^{2y/\gamma}) = o(e^{my})$ (Section 2.3 item 6), choose $Y_0 \in \mathbb{R}$ so negative that for all $y \le Y_0$: $\kappa(y) \gt  0$, $\mathcal{L}_T(e^{my}) \le -\frac{1}{2}(Q_\infty - (\rho - r)m) e^{my}$, and pick $c \gt  0$ large enough that $|h(Y_0)| \le c e^{m Y_0}$ and $\frac{c}{2}(Q_\infty - (\rho - r)m) e^{my} \gt  b(y)\frac{|\gamma - 1|}{\gamma^2 Q_\infty}$ for all $y \le Y_0$. Then $\mathcal{L}_T(c e^{my} - h) \lt  0$ and $\mathcal{L}_T(c e^{my} + h) \lt  0$ on $(-\infty, Y_0]$. Since $h(-\infty) = 0 = c e^{m(-\infty)}$ and $|h(Y_0)| \le c e^{m Y_0}$, the maximum principle (using $\kappa \gt  0$) gives
$$|T(y) - 1/Q_\infty| = |h(y)| \le c e^{my} = o(e^{y/\gamma}) \qquad \text{as } y \to -\infty.$$

Now use Proposition 1: $F(w) = -\alpha(X(y) - w(y)) - y = -\alpha\bigl(X_0(y) + Z(y) - w(y)\bigr) - y$. Substituting $X_0(y) = e^{-y/\gamma}/Q_\infty - y/\alpha + b_\infty$ cancels $-y$:
$$F(w) = -\alpha b_\infty - \alpha Z(y) + \alpha e^{-y/\gamma}\bigl(T(y) - 1/Q_\infty\bigr),$$
with $-\alpha b_\infty = \log(r) + (\alpha u^\top \bar{D} + \bar{\rho} - r)/r = F_\infty$.
- *As $w \to \infty$ ($y \to -\infty$):* $e^{-y/\gamma}(T(y) - 1/Q_\infty) = O(e^{(m - 1/\gamma)y}) \to 0$ and $Z(-\infty) = 0$ (Section 2.3), giving $\lim_{w\to\infty} F(w) = F_\infty$.
- *As $w \to 0^+$ ($y \to +\infty$):* $w(y) = e^{-y/\gamma} T(y) \to 0$, $e^{-y/\gamma} \to 0$, and $Z(+\infty) = Z_\infty = \frac{z(\rho - r)}{\alpha r}$ (Section 2.3), giving $\lim_{w\to 0^+} F(w) = F_\infty - \frac{z(\rho - r)}{r}$.

### 6.2 Limits of $w F'(w)$

Using $F'(w) = A(w)(1 + \alpha(X'(y) - w'(y)))$ and $A(w) w = R(y) = -w/w'(y)$,
$$w F'(w) = \alpha w(y) - R(y)\bigl(\alpha P(y) - 1\bigr).$$
- *As $w \to 0^+$ ($y \to +\infty$):* $w(y) \to 0$, $R(y) \to \max\lbrace \gamma, K\rbrace  \lt  \infty$, and $\alpha P(y) - 1 \to 0$ (Section 2.3). Hence $\lim_{w\to 0^+} w F'(w) = 0$.
- *As $w \to \infty$ ($y \to -\infty$):* First prove $T'(y) = o(e^{y/\gamma})$ as $y \to -\infty$. Fix any $\epsilon \gt  0$. From the $h$-equation above,
  $$b(y) h'' + \bigl(\rho - r + b(y)(1 - 2/\gamma)\bigr) h' = \kappa(y) h + b(y)\frac{\gamma - 1}{\gamma^2 Q_\infty} = O(e^{my}).$$
  Since $m \gt  1/\gamma$ and $b(y) = O(e^{2y/\gamma})$, choose $Y_1 \le Y_0$ so negative that for all $y \le Y_1$: $\rho - r + b(y)(1 - 2/\gamma) \ge \frac{3}{4}(\rho - r)$ and the right-hand side is bounded in magnitude by $\frac{1}{4}(\rho - r)\epsilon e^{y/\gamma}$.
  - At any $y \le Y_1$ with $h'(y) \ge \epsilon e^{y/\gamma}$: $b(y) h''(y) \le -\frac{1}{2}(\rho - r) h'(y) \lt  0$. Going left from such a point $y_1$, $h'$ increases monotonically as $y$ decreases and satisfies $h'(y) \ge \epsilon e^{y_1/\gamma}$ for all $y \le y_1$, contradicting $h(y) \to 0$ as $y \to -\infty$.
  - Symmetrically, at any $y \le Y_1$ with $h'(y) \le -\epsilon e^{y/\gamma}$: $b(y) h''(y) \ge -\frac{1}{2}(\rho - r) h'(y) \gt  0$, so going left keeps $h'(y) \le -\epsilon e^{y_1/\gamma}$, again contradicting $h(y) \to 0$.
  Hence $|T'(y)| = |h'(y)| \lt  \epsilon e^{y/\gamma}$ for all $y \le Y_1$, i.e. $T'(y) = o(e^{y/\gamma})$ as $y \to -\infty$. Since $R(y) = \frac{\gamma T(y)}{T(y) - \gamma T'(y)}$, this gives
  $$R(y) - \gamma = \frac{\gamma^2 T'(y)}{T(y) - \gamma T'(y)} = o(e^{y/\gamma}) \qquad \text{as } y \to -\infty.$$
  Now substitute $\alpha P(y) - 1 = \alpha(P_0(y) - Z'(y)) - 1 = \frac{\alpha e^{-y/\gamma}}{\gamma Q_\infty} - \alpha Z'(y)$ and $w(y) = e^{-y/\gamma} T(y)$:
  $$w F'(w) = \alpha e^{-y/\gamma}\left(T(y) - \frac{R(y)}{\gamma Q_\infty}\right) + \alpha R(y) Z'(y).$$
  As $y \to -\infty$, $T(y) - 1/Q_\infty = o(e^{y/\gamma})$, $R(y) - \gamma = o(e^{y/\gamma})$, $R(y) \to \gamma$, and $Z'(y) \to 0$ (Section 2.3 item 6). Hence $\lim_{w\to\infty} w F'(w) = 0$.

Consequently, $\lim_{w\to 0^+,\infty} [A(w) - F'(w)] w = \lim_{w\to 0^+,\infty} A(w) w$.

### 6.3 Limits of $w^2 F''(w)$

The printed Theorem 1 assumes that $w F'(w)$ and $w^2 F''(w)$ have (finite or infinite) limits at both endpoints when stating the long-lived part, and shows that those limits must be $0$.

1. *As $w \to 0^+$ (all $\gamma \gt  0$, unconditional):* Solving the printed equation (27) for $w^2 F''(w)$ gives
   $$w^2 F''(w) = \frac{(\alpha w + R - w F')^2}{z}\left[\frac{r(F(w) - F_\infty)}{\rho - r} + \frac{Q - r}{\rho - r} w F'(w)\right] + R(2\alpha w + R - 2 w F').$$
   As $w \to 0^+$: $F(w) - F_\infty \to -z(\rho - r)/r$ (so $r(F - F_\infty)/(\rho - r) \to -z$), $w F'(w) \to 0$ (Section 6.2), $Q(w) \to \max\lbrace Q_0, 0\rbrace$ (bounded), and $R(w) \to R_0 \equiv \max\lbrace \gamma, K\rbrace$. Therefore,
   $$\lim_{w\to 0^+} w^2 F''(w) = \frac{R_0^2}{z}(-z) + R_0^2 = 0 \qquad \text{for all } \gamma \gt  0.$$
2. *As $w \to \infty$ ($\gamma = 1$, unconditional):* Here $w = e^{-y}/\rho$, so $T \equiv 1/\rho$, $R \equiv 1$ and $R_s \equiv 0 = o(e^s)$. Step 4 of item 3 uses only $p \to 0$, $R \to \gamma$ and $R_s = o(e^s)$, so it applies word for word and gives $\lim_{w\to\infty} w^2 F''(w) = 0$.
3. *As $w \to \infty$ ($\gamma \neq 1$, unconditional):* Pick $m$ with $\frac{1}{\gamma} \lt  m \lt  \min\left\lbrace \frac{2}{\gamma}, k + \frac{1}{\gamma}\right\rbrace$ as in Section 6.1, so that $h(y) \equiv T(y) - 1/Q_\infty = O(e^{my})$ as $y \to -\infty$.
   - *Step 1 ($T'(y) = O(e^{my})$):* Read the $T$-equation as a first-order linear ODE for $g \equiv T'$:
     $$b(y) g' + c(y) g = f(y), \qquad c(y) \equiv \rho - r + b(y)\left(1 - \frac{2}{\gamma}\right), \qquad f(y) \equiv \kappa(y) T(y) - 1.$$
     Since $b(y) = O(e^{2y/\gamma}) = o(e^{my})$, we have $c(y) \to \rho - r \gt  0$ and $f(y) = \kappa(y) h(y) + (\kappa(y) - Q_\infty)/Q_\infty = O(e^{my})$ as $y \to -\infty$. Choose $Y_1$ so negative that for all $y \le Y_1$, $c(y) \ge \frac{1}{2}(\rho - r)$ and $|f(y)| \le C_f e^{my}$. Let $I(y) \equiv \exp\left(\int_y^{Y_1} \frac{c(\tau)}{b(\tau)} d\tau\right)$, so that $(g/I)' = f/(b I)$. Because $b(\tau) = O(e^{2\tau/\gamma})$ and $c(\tau) \ge (\rho - r)/2$, $I(y)$ grows doubly exponentially as $y \to -\infty$; since $g(y) = T'(y) = o(e^{y/\gamma})$ (Section 6.2), we have $\lim_{y\to-\infty} g(y)/I(y) = 0$. Integrating from $-\infty$ to $y$ gives $g(y) = I(y)\int_{-\infty}^y \frac{f(\tau)}{b(\tau) I(\tau)} d\tau$. Moreover,
     $$\frac{d}{d\tau}\left(\frac{e^{m\tau}}{I(\tau)}\right) = \left(m + \frac{c(\tau)}{b(\tau)}\right)\frac{e^{m\tau}}{I(\tau)} \ge \frac{\rho - r}{2 b(\tau)}\frac{e^{m\tau}}{I(\tau)},$$
     so $\int_{-\infty}^y \frac{e^{m\tau}}{b(\tau) I(\tau)} d\tau \le \frac{2}{\rho - r}\frac{e^{my}}{I(y)}$, and hence $|T'(y)| \le \frac{2 C_f}{\rho - r} e^{my} = O(e^{my})$.
   - *Step 2 ($R - \gamma = O(e^{my})$ and $Q - Q_\infty = O(e^{my})$):* Immediate from $R = \frac{\gamma T}{T - \gamma T'}$ and $Q = 1/T$.
   - *Step 3 ($R'(y) = o(e^{-y/\gamma})$ and $R_s = o(e^s)$):* From $Z'(y) = P_0(y) - P(y) \to 0$ (Section 2.3 item 6), $P(y) = P_0(y) + o(1) = O(e^{-y/\gamma})$ as $y \to -\infty$, so $1/b(y) = 2 P(y)^2 / s^2 = O(e^{-2y/\gamma})$. In (RQ), $Q - r - (\rho - r)/R = (Q - Q_\infty) + \frac{\rho - r}{\gamma R}(R - \gamma) = O(e^{my})$, so
     $$R'(y) = (R - 1) + O\left(e^{(m - 2/\gamma) y}\right) = O(1) + o(e^{-y/\gamma}) = o(e^{-y/\gamma})$$
     since $m \gt  1/\gamma$. Because $e^s = w(y) \sim e^{-y/\gamma}/Q_\infty$ and $R_s = -R R'(y)$, we get $R_s = o(e^s)$.
   - *Step 4 ($P_1 \to 0$):* Set $s = \log w$, $p(s) = w F'(w)$, and $P_1(s) = p'(s)$ (so $w^2 F''(w) = P_1 - p$). Differentiating (27) yields
     $$P_1' = P_1 + \frac{u^2}{z}\bigl(\mu P_1 + (k + \mu_s) p\bigr) + \frac{2 u_s}{u}\bigl(P_1 - p - R(\alpha e^s - p)\bigr) + 2 R_s(u - R),$$
     where $u = \alpha e^s + R - p$, $\mu = (Q - r)/(\rho - r) \to 1/\gamma \gt  0$, $\mu_s = Q(R - \gamma)/(\gamma(\rho - r)) \to 0$, and $u_s = \alpha e^s + R_s - P_1$. Since $p \to 0$, $R \to \gamma$, $u \sim \alpha e^s$, and $R_s = o(e^s)$ (so $2 R_s(u - R) = o(u^2)$), fix any $\epsilon \gt  0$ and take $S$ large enough that for all $s \ge S$:
     1. At any $s \ge S$ with $P_1 \le -\epsilon$: $u_s = (\alpha e^s + R_s) - P_1 \gt  0$ and $P_1 - p - R(\alpha e^s - p) \lt  0$, while $\frac{u^2}{z}(\mu P_1 + (k + \mu_s) p) \le -\frac{\epsilon}{2\gamma z} u^2$ dominates $P_1$ and $2 R_s(u - R) = o(u^2)$, so $P_1' \lt  0$. So $P_1 \le -\epsilon$ from there on, and $p \to -\infty$, contradicting $p \to 0$.
     2. At any $s \ge S$ with $P_1 = \frac{1}{2}\alpha e^s$: $u_s = (\frac{1}{2}\alpha + o(1)) e^s = O(e^s)$, so $\frac{2 u_s}{u}(\cdots) = O(e^s)$ and $2 R_s(u - R) = o(e^{2s})$, while $\frac{u^2}{z}\mu P_1 = \Omega(e^{3s})$ dominates; hence $P_1' \gt  \frac{1}{2}\alpha e^s = (\frac{1}{2}\alpha e^s)'$, so $P_1 \ge \frac{1}{2}\alpha e^s$ from there on, contradicting $p \to 0$.
     3. At any $s \ge S$ with $\epsilon \le P_1 \lt  \frac{1}{2}\alpha e^s$: $u_s = O(e^s)$, so $\frac{2 u_s}{u}(\cdots) = O(e^s)$ and $2 R_s(u - R) = o(u^2)$, while $\frac{u^2}{z}\mu P_1 \ge \frac{\epsilon}{2\gamma z} u^2$ dominates; hence $P_1' \gt  0$. So $P_1$ stays $\ge \epsilon$ from there on (until it reaches the level of rule 2, and after that by rule 2), and $p \to +\infty$, contradicting $p \to 0$.

     Rules (1)–(3) exclude $P_1(s) \le -\epsilon$ and $P_1(s) \ge \epsilon$ at every $s \ge S$. They force $|P_1(s)| \lt  \epsilon$ for all sufficiently large $s$. Therefore $\lim_{s\to+\infty} P_1(s) = 0$ and $\lim_{w\to\infty} w^2 F''(w) = 0$.

### 6.4 Proposition: $F'(w) \gt  0$ on $(0, \infty)$ for every $\gamma \gt  0$

**Proposition 2.** *For the solution constructed in Sections 1 to 3, $F'(w) \gt  0$ for all $w \gt  0$ and every $\gamma \gt  0$.*

*Proof.* Let $f(y) \equiv F(w(y)) = \alpha(w - X) - y$, $P = -X'$, $\lambda \equiv 1/(\alpha P)$, $b = s^2/(2P^2)$ and $d = \rho - r$, with derivatives in $y$. Equation (X) reads $b(X'' + X') + 2bP + dX' - rX + C = 0$. Subtracting it from (W) and multiplying by $\alpha$ gives, with $\alpha(w - X) = f + y$ and $\alpha(C - e^{-y/\gamma}) = \alpha c_0 - ry$,
$$b f'' + (b + d) f' - r f = g_0(y), \qquad g_0 \equiv -d + \alpha c_0 + b(2\alpha P - 1) = -d + \alpha c_0 + \frac{\alpha^2 s^2}{2}\bigl(1 - (1 - \lambda)^2\bigr).$$
By Section 2.3, $P$ falls strictly from $+\infty$ to $1/\alpha$. So $\lambda$ rises strictly from $0$ to $1$, $g_0$ rises strictly, and the level $M \equiv -g_0/r$ falls strictly. Its limits are $(d - \alpha c_0)/r = F_\infty$ at $-\infty$ and $F_\infty - \alpha^2 s^2/(2r) = F_\infty - z(\rho - r)/r$ at $+\infty$. By Section 6.1 these are the limits of $f$.

At a local minimum of $f$ the equation gives $f \ge M$, and at a local maximum $f \le M$. Suppose $f'(y_0) \gt  0$. To the left of $y_0$ there is either a local minimum $y_1$ with $f(y_1) \lt  f(y_0)$, and then $M(y_1) \le f(y_1) \lt  f(y_0)$, or $f \lt  f(y_0)$ on all of $(-\infty, y_0)$, and then $M \lt  F_\infty = f(-\infty) \le f(y_0)$ everywhere. To the right there is either a local maximum $y_2$ with $f(y_0) \lt  f(y_2) \le M(y_2)$, or $f(y_0) \le f(+\infty) \lt  M$ everywhere. Each of the four combinations contradicts that $M$ falls strictly. Hence $f' \le 0$.

If $f'(y_0) = 0$, then $f'$ has a maximum at $y_0$, so $f''(y_0) = 0$, and differentiating the equation gives $b f'''(y_0) = g_0'(y_0) = \alpha^2 s^2(1 - \lambda)\lambda' \gt  0$, because $\lambda' = X''/(\alpha P^2) \gt  0$. Then $f'$ has a strict local minimum at $y_0$, a contradiction. So $f' \lt  0$, and $F'(w) = f'(y)/w'(y) \gt  0$ since $w' \lt  0$. $\square$

---

# Part II. At some parameters no solution has $A$ decreasing

This holds for every solution of (26)–(27) with the boundary conditions of the paper, not only for the one of Part I. By Part I there is a solution at these parameters.

**Theorem N.** Let $r=1$, $\rho=2$, $\alpha=1$, $\gamma=100$, $S=u^\top\Sigma u=2\cdot10^5$ (so $z=10^5$), with $\bar\rho$, $m=u^\top\bar D$ arbitrary. Then for no solution $(q,F)$ of (26), (27) on $(0,\infty)$, with the boundary conditions of the paper, is $A$ nonincreasing on $(0,\infty)$.

*Constants.* In this part $K$ is not the root of $G$, and $u$ without a transpose is the function defined in 1.2. Put $d=\rho-r=1$, $K=S/2=10^5$, $\delta=d/K=10^{-5}$, $c=\gamma/(\gamma-1)=100/99$, $c_0=-m+\rho-\bar\rho$.

Suppose from now on that $(q,F)$ is a solution and $A$ is nonincreasing. We derive a contradiction.

**Lemma T.** Let $f$ be differentiable and $g$ strictly decreasing on $\mathbb{R}$, with $f \ge g$ at every local minimum of $f$ and $f \le g$ at every local maximum. Suppose further:
- *Left end:* if $f \lt  f(y_0)$ on all of $(-\infty, y_0)$, then $g \lt  f(y_0)$ everywhere.
- *Right end:* if $f \gt  f(y_0)$ on all of $(y_0, \infty)$, then $f(y_0) \lt  g$ everywhere.

Then $f' \le 0$.

*Proof.* Let $f'(y_0) \gt  0$. To the left of $y_0$ either $f$ stays below $f(y_0)$, and then $g \lt  f(y_0)$ everywhere, or $f$ has a local minimum $y_1 \lt  y_0$ with $f(y_1) \lt  f(y_0)$, and then $g(y_1) \lt  f(y_0)$. To the right either $f$ stays above $f(y_0)$, and then $g \gt  f(y_0)$ everywhere, or $f$ has a local maximum $y_2 \gt  y_0$ with $f(y_2) \gt  f(y_0)$, and then $g(y_2) \gt  f(y_0)$. In each of the four combinations there are points $y_1 \lt  y_2$ with $g(y_1) \lt  g(y_2)$, which is impossible. $\square$

### II.1. From $(q,F)$ to functions of $y$

*1.1 $A\gt 0$.* If $A(w_0)\le0$, then $A\le0$ on $[w_0,\infty)$ and $(\log q)'=\gamma/w-A\ge\gamma/w$ there, so $\log q\to\infty$. But $q$ has a finite limit.

*1.2 The variable $y$.* Let $y(w)=\log q(w)-\gamma\log w$. Then $y'=-A\lt 0$. At infinity $q\to b\gt 0$, so $y\to-\infty$. At zero $Aw\to a\gt 0$, so $y'\le-a/(2w)$ near 0 and $y\to+\infty$. So $y$ is a decreasing bijection of $(0,\infty)$ onto $\mathbb R$. Write $w(y)$ for its inverse, $E(y)=e^{-y/\gamma}$, $u=-w'(y)=1/A(w(y))\gt 0$. Then:
- $w\to\infty$ at $-\infty$, $w\to0$ at $+\infty$, and $q^{-1/\gamma}=E/w$;
- $w\in C^2$, because $q\in C^2$ gives $A\in C^1$;
- $u$ is nonincreasing, because $w(y)$ decreases and $A$ is nonincreasing in $w$.

*1.3 $X$ and $P$.* Let $X=w-F(w)-y$, $P=-X'$. With $F'=dF/dw$, $P=u (1+A-F')$. The factor $1+A-F'$ is continuous and never zero, so it has one sign. That sign is $+$: by the mean value theorem there is $\xi\in(w,2w)$ with $wF'(\xi)=F(2w)-F(w)\to0$ as $w\to0$, so $\xi F'(\xi)\to0$ and $\xi(1+A(\xi)-F'(\xi))\to a\gt 0$. Hence $P\gt 0$. Put
$$\lambda=1/P\gt 0,\qquad V=X-E+y-c_0=w-E-F-c_0 .$$

*1.4 Equations.* Multiply (26) by $d\cdot u$ and use $A'/A^2=u'/u$ and $1+A-F'=P/u$. The result is (W). Given (W), (27) is (X), because the residual of (27) is a combination of the residuals of (W) and (X) in which that of (X) has the factor $1/d\neq0$. With $K\lambda^2=S/(2P^2)$ and $(X''-X')/X'^2=\lambda'+\lambda$ they read
$$K\lambda^2(u'+u)=E-w-d u,\tag{W}$$
$$\lambda'+\lambda=v+\delta P,\qquad v:=V/K,\tag{X}$$
$$V'=1+E/\gamma-P.\tag{V}$$
So $\lambda\in C^2$, and differentiating (X): $\lambda''+(1+\delta/\lambda^2)\lambda'=(1+E/\gamma-P)/K.$ At a critical point of $\lambda$, $\lambda''$ has the sign of $1+E/\gamma-P$. Hence
$$\text{at a local maximum }\lambda\le\frac1{1+E/\gamma}\lt 1,\qquad\text{at a local minimum }\lambda\ge\frac1{1+E/\gamma}.\tag{C}$$

### II.2. The right end: $\lambda\to1$ and $v\to1-\delta$ as $y\to+\infty$
$V=w-E-F-c_0$ converges, since $F$ has a limit as $w\to0$. Let $v\to v_\infty$. The function $\phi(\lambda)=v_\infty+\delta/\lambda-\lambda$ is strictly decreasing on $(0,\infty)$ with one zero $\lambda_\infty\gt 0$, and $\lambda'=\phi(\lambda)+(v-v_\infty)$. For $\varepsilon\gt 0$ and $y$ large, $\lambda'$ is below a negative constant where $\lambda\ge\lambda_\infty+\varepsilon$ and above a positive constant where $\lambda\le\lambda_\infty-\varepsilon$. So $\lambda\to\lambda_\infty$. By (V), $V'\to1-1/\lambda_\infty$, which must be 0 because $V$ converges. So $\lambda_\infty=1$ and $v_\infty=1-\delta$.

### II.3. $\lambda\le1$, that is $P\ge1$
Suppose $\lambda(y_0)\gt 1$. If $\lambda(y')\le1$ for some $y'\lt y_0$, then, as $\lambda\to1$ at $+\infty$, $\lambda$ has an interior maximum on $(y',\infty)$ with value above 1, against (C). So $\lambda\gt 1$ on $(-\infty,y_0]$. There $(V+E)'=1-P\gt 0$, so $V+E$ is bounded above on $(-\infty,y_0]$. But $w=(V+E)+F+c_0$ and $F$ is bounded near $w=\infty$, so $w$ is bounded above at $-\infty$. Contradiction with 1.2.

### II.4. $\lambda'\ge0$
This is Lemma T for $f=-\lambda$ and $g=-1/(1+E/\gamma)$, which is strictly decreasing. The conditions at minima and maxima are (C).
- *Right end:* $f\to-1\lt g$.
- *Left end:* we show that $\lambda\gt \lambda_0:=\lambda(y_0)$ on all of $(-\infty,y_0)$ is impossible. There $P\le1/\lambda_0$, so $(V+E)'\ge1-1/\lambda_0$ and $w\le C(1+|y|)$ on $(-\infty,y_0]$. As $u$ is nonincreasing, $u(y)\le w(y-1)-w(y)\le C(2+|y|)$. By (W), with $u'\le0$ and $\lambda\le1$, $(K+d)u\ge E-w$. So $E\le C'(1+|y|)$ on $(-\infty,y_0]$, which is false because $E=e^{-y/\gamma}$.

### II.5. $w\le E$
Let $D=w-E$ and suppose $D(y_0)\gt 0$. Where $D\gt 0$, (W) gives $u'+u\lt 0$. At an interior maximum of $D$ with $D\gt 0$: $u=E/\gamma$ and $D''=-u'-E/\gamma^2\le0$, so $u'\ge-u/\gamma\gt -u$, a contradiction. As $D\to0$ at $+\infty$, the argument of Section II.3 gives $D\gt 0$ on $(-\infty,y_0]$. There $ue^{y}$ is decreasing, so $u\ge c_1e^{-y}$ with $c_1=u(y_0)e^{y_0}\gt 0$, and $w-c_1e^{-y}$ is nonincreasing. So $D\ge c_1e^{-y}-e^{-y/\gamma}-C\to\infty$ at $-\infty$, and $v=(D-F-c_0)/K\to\infty$. Then $v\ge2$ on some $(-\infty,Y]$, and by (X) $(\lambda e^{y})'\ge2e^{y}$. As $\lambda e^y\to0$ at $-\infty$ (Section II.3), $\lambda(Y)\ge2$, against Section II.3.

### II.6. Two bounds on $\lambda$
Let $x=E/K$, so $x'=-x/\gamma$, and $G=v+x=(V+E)/K$. By (V) and Section II.3, $G'=(1-P)/K\le0$, and $G\to1-\delta$ by Section II.2.

*6.1 $\lambda\ge1-cx$ everywhere.* From $G\ge1-\delta$, $v\ge1-\delta-x$. With $P\ge1$, (X) gives $\lambda'+\lambda\ge1-x$. The function $\mu=1-cx$ has $\mu'+\mu=1-cx(1-1/\gamma)=1-x$. So $(\lambda-\mu)e^{y}$ is nondecreasing, and it tends to 0 at $-\infty$. So $\lambda\ge\mu$.

*6.2 $\lambda(y_1)\lt h:=3/1000$ at the point $y_1$ with $x(y_1)=3/2$.* Suppose $\lambda(y_1)\ge h$. By Section II.4, $P\le1/h$ on $[y_1,\infty)$. Let $y_3$ be the point with $cx(y_3)=1/2$.
- On $[y_3,\infty)$, 6.1 gives $P-1\le cx/(1-cx)\le2cx$, so $(G-2c\gamma x/K)'\ge0$, and this function tends to $1-\delta$. So $G(y_3)\le1-\delta+2c\gamma x(y_3)/K=1-\delta+\gamma/K$.
- On $[y_1,y_3]$, $G'\ge-(1/h-1)/K$, and $y_3-y_1=\gamma\log(3c)\le1.11 \gamma$.

So $v(y_1)=G(y_1)-\tfrac32\le1-\delta+\frac\gamma K+\frac{1.11 \gamma(1/h-1)}K-\frac32\lt -0.13$. By (X) and Section II.4, $\lambda(y_1)\le v(y_1)+\delta/\lambda(y_1)\le-0.13+\delta/h\lt 0$. Contradiction.

### II.7. $w$ is still large at $y_2$
Let $y_2$ be the point with $x(y_2)=3/4$, so $y_2-y_1=\gamma\log2\le69.32$. Write $E_1=E(y_1)$, $w_i=w(y_i)$, $u_i=u(y_i)$.
- (W) at $y_1$, with $u'\le0$: $w_1\ge E_1-\eta u_1$, $\eta=Kh^2+d=1.9$.
- $u$ nonincreasing and Section II.5: $25 u_1\le w(y_1-25)-w_1\le e^{1/4}E_1-E_1+\eta u_1$. So $u_1\le\dfrac{e^{1/4}-1}{25-1.9}E_1\le0.0123 E_1$.
- $u$ nonincreasing: $w_2\ge w_1-(y_2-y_1)u_1\ge\bigl(1-(1.9+69.32)\cdot0.0123\bigr)E_1\ge0.12 E_1$.

### II.8. $w$ is small at $y_2$: the contradiction
For $y\ge y_2$, Section II.4 and 6.1 give $K\lambda^2\ge M:=K(1-\tfrac34c)^2\gt 5800$. By (W), $u'+u\le E/M$ on $[y_2,\infty)$. So $u-w+\gamma E/M$ has derivative $u'+u-E/M\le0$ there. As $w,E\to0$ and $u\gt 0$, its limit at $+\infty$ is not negative, so it is $\ge0$ at $y_2$:
$$w_2\le u_2+\gamma E(y_2)/M\le u_1+\frac{\gamma}{2M}E_1\le(0.0123+0.0087)E_1=0.021 E_1 .$$
This contradicts $w_2\ge0.12 E_1$. $\qquad\square$

### Remarks on Part II
- "Nonincreasing" is used only through "$u$ is nonincreasing" (Sections II.4, II.7 and II.8).
- By the scalings of the system the same holds for all $(r,\rho,\alpha)$ with $\rho=2r$, $\gamma=100$ and the same $z=10^5$. These numbers are chosen for a short proof. By computation, not proof, the failure begins near $\alpha^2S/(2\gamma r)=3.32$ for large $\gamma$, against $1000$ here.
- What $A$ does instead: it rises with $w$ on an interval, where $E$ is close to $K$ (computation).

---

# Part III. For every $\gamma\gt\rho/r$ and a large hedging demand $A$ is not decreasing

**Theorem L.** Let $r$, $\rho$, $\alpha$, $\gamma$, $\bar\rho$ and $m=u^\top\bar D$ be fixed, with $\gamma\gt\rho/r$. There is $S_0$ such that for every $S=u^\top\Sigma u\ge S_0$ the solution of (26), (27) has an $A$ that rises on some interval of wealth.

With Section 5 this gives the exact line: *$A$ is decreasing for every $S\gt0$ if and only if $\gamma\le\rho/r$.* For one given $S$ and $\gamma\gt\rho/r$ nothing is said, nor is there a claim on the size of $S_0$.

*The idea.* When $S$ is large, the coefficient $b$ in (W) jumps within a short interval from almost $0$ to very large values (Lemma J). To the left of the jump $w$ follows almost a first-order equation, to the right it is almost a multiple of $e^{-y}$. A convex $w$ cannot do both if $\gamma\gt\rho/r$ (Lemma W). But $A$ is decreasing only if $w$ is convex.

*Notation of this part.* $d=\rho-r$, $E=e^{-ky}$ with $k=1/\gamma$, and $g=-w'\gt0$. (In Part I the letter $k$ was $r/(\rho-r)$.) Since $\gamma\gt\rho/r\gt1$, we have $k\lt1$ and $k\rho\lt r$. Put $h=\sqrt{S/2}$, $L=\alpha h$ and

$$\beta=\frac{h}{P}=\sqrt{b}.$$

By Section 2.3, $\beta\gt0$, $\beta'\gt0$, $\beta\to0$ at $-\infty$ and $\beta\to\alpha h=L$ at $+\infty$.

### III.1. The jump of $b$

Divide (X) by $h$. Since $\frac{s^2}{2}=h^2$, $X'=-h/\beta$ and $X''=h\beta'/\beta^2$, this gives

$$H:=\beta'+\beta-\frac{d}{\beta}=\frac{rX-C}{h},\qquad H'=f-\frac{r}{\beta},\qquad f:=\frac{r}{L}+\frac{k}{h}E.\tag{J}$$

The function $f$ is positive and decreasing.

**Lemma J.** Let $e,m\gt0$ and $0\lt\eta\le1$. There is $L_0$, which depends on $k,r,d,e,m,\eta$ only, such that $L\ge L_0$ and $\beta(y_0)=e$ imply $\beta(y_0+\eta)\ge m$.

*Proof, first step: for every number $\Phi\gt0$, $f(y_0)\ge\Phi$ if $L$ is large enough.* Suppose $f(y_0)\lt\Phi$. By the mean value theorem there is $c$ in $(y_0-1,y_0)$ with $\beta'(c)=\beta(y_0)-\beta(y_0-1)\lt e$. As $E(c)\le e^{k}E(y_0)$ and $e^k\lt3$ (here $e$ under the power is Euler's number), $f(c)\le3\Phi$.

Let $N=\beta'+\beta\gt0$. By (J), $N=H+d/\beta$, so

$$N'=f-\frac{r}{\beta}-\frac{d\beta'}{\beta^2}\le f.$$

Also $N(c)\le2e$, and $\int_c^\infty\frac{k}{h}E=\frac{E(c)}{h}\le\frac{3\Phi}{k}$. So for $y\ge c$

$$N(y)\le C_1+\frac{r}{L}(y-c),\qquad C_1=2e+\frac{3\Phi}{k}.$$

Let $y_2=c+\frac{C_1L}{2r}$ and $T=\frac{8C_1^2}{r}$, and let

$$L\ge16C_1\qquad\text{and}\qquad L\ge\frac{24\Phi r}{k^2C_1^2}.$$

On $[y_2,y_2+T]$ three things hold.

- $\beta\le N\le C_1+\frac{C_1}{2}+\frac{8C_1^2}{L}\le2C_1$.
- $f\le\frac{2r}{L}$. For $\frac{k}{h}E(y)\le3\Phi\exp(-k(y-c))\le3\Phi\exp\left(-\frac{kC_1L}{2r}\right)$, and $\exp(-t)\le\frac{2}{t^2}$ makes this at most $\frac{24\Phi r^2}{k^2C_1^2L^2}\le\frac{r}{L}$.
- So $N'\le f-\frac{r}{\beta}\le\frac{2r}{L}-\frac{r}{2C_1}\le-\frac{r}{4C_1}$.

Hence $N(y_2+T)\le2C_1-\frac{r}{4C_1}T=0$, against $N\gt0$.

*Second step: the jump.* Let

$$J=m+\frac{2m}{\eta},\qquad\Phi=3\left(\frac{r}{e}+\frac{2}{\eta}\left(\frac{d}{e}+J\right)\right),$$

and let $L$ be so large that $f(y_0)\ge\Phi$. On $[y_0,y_0+\eta]$ we have $f\ge\frac{\Phi}{3}$, because $\eta\le1$, and $\beta\ge e$. So $H'\ge\frac{\Phi}{3}-\frac{r}{e}=\frac{2}{\eta}\left(\frac{d}{e}+J\right)$. At $y_0$, $H\ge-\frac{d}{e}$. So on the second half of the interval $\beta'+\beta\ge H\ge J$. If $\beta(y_0+\eta)\lt m$, then $\beta\lt m$ on the interval, so $\beta'\ge J-m=\frac{2m}{\eta}$ on its second half, which has the length $\frac{\eta}{2}$. Then $\beta(y_0+\eta)\ge m$, a contradiction. $\square$

### III.2. A convex $w$ does not pass the jump

**Lemma W.** Let $k\lt1$ and $k\rho\lt r$. There are $\varepsilon,\eta,M\gt0$ with $\eta\le1$, which depend on $k,r,d$ only, such that no $y_0$ and no functions $b$, $w$, $g$ satisfy all of the following: $b\gt0$; $b\le\varepsilon$ for $y\le y_0$; $b\ge M$ for $y\ge y_0+\eta$; $w'=-g$; $g'\le0$; $0\lt g\lt w\le\frac{E}{Q_\infty}$; and

$$b(g'+g)=E-rw-dg.\tag{W'}$$

*Proof.* The conditions do not change if $w$, $g$ and $E$ are divided by $E(y_0)$. So we may write $E=e^{-k(y-y_0)}$, with $E(y_0)=1$. Let $w_0,g_0$ be the values at $y_0$. Then $g_0\lt w_0\le\frac{1}{Q_\infty}$.

*Right of the jump.* For $y\ge y_0+\eta$,

$$\left(w-g-\frac{E}{kM}\right)'=\frac{E}{M}-(g+g')=\frac{E}{M}-\frac{E-rw-dg}{b}\ge0,$$

because $E-rw-dg\le E$ and $b\ge M$. The function in brackets tends to $0$ at $+\infty$. So it is at most $0$, and at $y_0+\eta$ we get $w\le g+\frac{1}{kM}$. As $g$ is nonincreasing, $w_0\le w(y_0+\eta)+\eta g_0$, and so

$$w_0\le(1+\eta)g_0+\frac{1}{kM}.\tag{a}$$

*At $y_0$.* By (W') with $g'\le0$ and $b\le\varepsilon$, $1\le rw_0+(d+\varepsilon)g_0$. With (a) and $g_0\le\frac{1}{Q_\infty}$,

$$\rho g_0\ge1-\tau,\qquad\tau=\frac{\varepsilon+r\eta}{Q_\infty}+\frac{r}{kM}.\tag{b}$$

*Left of the jump.* Let $0\lt\ell\le\frac12$. By the mean value theorem there is $\lambda$ in $(\ell,2\ell)$ with

$$-g'(y_0-\lambda)=\frac{g(y_0-2\ell)-g(y_0-\ell)}{\ell}\le\frac{E(y_0-2\ell)}{Q_\infty\ell}\le\frac{3}{Q_\infty\ell},$$

because $2k\ell\le1$. At the point $y_0-\lambda$ we have $g\ge g_0$ and, since $w$ is convex with the slope $-g_0$ at $y_0$, $w\ge w_0+\lambda g_0\ge(1+\lambda)g_0$. So (W') gives

$$dg_0\le dg=E-rw-bg-bg'\le e^{k\lambda}-r(1+\lambda)g_0+\frac{3\varepsilon}{Q_\infty\ell},$$

that is

$$(\rho+r\lambda)g_0\le e^{k\lambda}+\frac{3\varepsilon}{Q_\infty\ell}.\tag{c}$$

*Together.* Use (b) in (c), and $e^{t}\le1+t+t^2$ for $0\le t\le1$:

$$\left(1+\frac{r}{\rho}\lambda\right)(1-\tau)\le1+k\lambda+k^2\lambda^2+\frac{3\varepsilon}{Q_\infty\ell}.$$

Let $\theta=\frac{r}{\rho}-k$. This is positive because $k\rho\lt r$: *here the line $\gamma=\rho/r$ enters.* Since $\frac{r}{\rho}\lambda\le1$, we get

$$\theta\lambda\le k^2\lambda^2+2\tau+\frac{3\varepsilon}{Q_\infty\ell}.$$

Take $\ell=\frac{\theta}{4}$. This is below $\frac14$, and $\lambda\lt2\ell=\frac{\theta}{2}$ gives $k^2\lambda^2\le\frac{\theta\lambda}{2}$. With $\lambda\gt\ell$,

$$\frac{\theta^2}{8}\lt2\tau+\frac{12\varepsilon}{Q_\infty\theta}=\frac{2\varepsilon}{Q_\infty}+\frac{2r\eta}{Q_\infty}+\frac{2r}{kM}+\frac{12\varepsilon}{Q_\infty\theta}.$$

Now choose

$$\varepsilon=\frac{Q_\infty\theta^3}{384},\qquad\eta=\min\left\lbrace1,\frac{Q_\infty\theta^2}{64r}\right\rbrace,\qquad M=\frac{64r}{k\theta^2}.$$

Each of the four terms on the right is then at most $\frac{\theta^2}{32}$, so the right side is at most $\frac{\theta^2}{8}$, a contradiction. $\square$

### III.3. Proof of Theorem L

Take $\varepsilon,\eta,M$ from Lemma W, then $e=\sqrt\varepsilon$ and $m=\sqrt M$, and $L_0$ from Lemma J. Let $S$ be so large that $L=\alpha\sqrt{S/2}\ge\max\lbrace L_0,e+1\rbrace$.

Take the solution of Part I. Since $\beta$ rises from $0$ to $L\gt e$, there is $y_0$ with $\beta(y_0)=e$. As $b=\beta^2$ is increasing, $b\le\varepsilon$ for $y\le y_0$, and by Lemma J $b\ge M$ for $y\ge y_0+\eta$. Equation (W) is (W'). By Section 4, $R\gt1$ gives $g\lt w$, and $T=w/E\lt T(-\infty)=\frac{1}{Q_\infty}$ gives $w\lt\frac{E}{Q_\infty}$. So all conditions of Lemma W hold except perhaps $g'\le0$. By the lemma $g'\gt0$ somewhere, that is $w''\lt0$, and there $A'(w)\gt0$ by the formula at the start of Section 5. By continuity $A$ rises on an interval.

The solution is the only one (problem 128), so this holds for every solution. $\blacksquare$
