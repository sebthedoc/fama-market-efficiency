# Paper Proof: Challe & Chrétien (2018) with Imperfect Competition (Finite $\alpha_x$)

**Source:** Édouard Challe and Édouard Chrétien, *"Market microstructure, information aggregation and equilibrium uniqueness in a global game"*, *European Economic Review*, vol. 102 (2018), pp. 82–99, DOI `10.1016/j.euroecorev.2017.12.004`, open HAL copy `hal-03440891v1`, Section 5 ("Concluding remarks"), p. 91.

**Status:** Written on paper for Reader of statements 4 to check before any new Lean formalization (per Swarm 4 ruling). `STATE: working`.

---

## 1. Two explicit modeling choices (not in the authors' original paper)
1. **Separate continuum of attackers:** Challe & Chrétien have a single continuum that trades in stage 1 and attacks in stage 2. Because the global-game uniqueness condition (eq. (3), p. 85) requires a continuum of attackers, with $N$ strategic traders in stage 1 we assume the attackers in stage 2 are a separate continuum with private signals of the same precision $\alpha_x$ who observe the equilibrium price $p$ (equivalently, the public signal $z$).
2. **Risk aversion $N\gamma$ per trader:** So that aggregate risk tolerance stays constant at $1/\gamma$ as $N \to \infty$ (matching Challe & Chrétien's continuum limit), each of the $N$ traders has CARA risk aversion $\gamma_i = N\gamma$. Because fewer traders then also implies fewer private signals, we isolate pure market power by comparing $N$ strategic traders ($k = 1$) against the *same* $N$ traders acting as price takers ($k = 0$).

---

## 2. Pure Market Orders ($\nu = 0$) at Every Finite $\alpha_x > 0$

### 2.1 Setup and exact traders' first-order condition
Parameters: $\alpha_x, \alpha_\varepsilon, \alpha_\theta, \gamma > 0$, $N \in \mathbb{N}_+$, $e \equiv 1/N \in (0, 1]$ (with $e = 0$ denoting the competitive continuum).
- Fundamental $\theta \sim \mathcal{N}(\bar\theta, \alpha_\theta^{-1})$; private signals $x_i = \theta + \alpha_x^{-1/2} \xi_i$, $\xi_i \sim \mathcal{N}(0, 1)$ i.i.d.; noise demand $\varepsilon \sim \mathcal{N}(0, \alpha_\varepsilon^{-1})$.
- Each trader $i \in \{1, \dots, N\}$ submits a linear market order $k_i(x_i) = \beta (x_i - \bar\theta)$ (unconditional on $p$). Let $B \equiv N\beta > 0$.
- Total order flow: $L = \sum_{j=1}^N \beta(x_j - \bar\theta) + \varepsilon = B(\theta - \bar\theta) + e B \alpha_x^{-1/2} \sum_{j=1}^N \xi_j + \varepsilon$.
- Let $\tau \equiv \frac{\alpha_x}{\alpha_x + \alpha_\theta} \in (0, 1)$, $y \equiv \frac{\alpha_\theta}{\alpha_\varepsilon B^2} > 0$, and $s \equiv 1 + e\left(\frac{1}{\tau} - 1\right) = 1 + e \frac{\alpha_\theta}{\alpha_x}$.
- Then $\mathrm{Cov}(\theta, L) = B/\alpha_\theta$ and $\mathrm{Var}(L) = \frac{B^2}{\alpha_\theta}(s + y)$.
- Competitive risk-neutral market makers set $p = \mathbb{E}[\theta \mid L] = \bar\theta + \lambda L$, with
  $$\lambda = \frac{\mathrm{Cov}(\theta, L)}{\mathrm{Var}(L)} = \frac{1}{B(s + y)}.$$
- **True price signal precision $\alpha_z$:** Observing $p$ is equivalent to observing $z = \theta + \frac{1}{N} \alpha_x^{-1/2} \sum_{j=1}^N \xi_j + B^{-1}\varepsilon$, whose noise variance is
  $$\frac{1}{\alpha_z} = \frac{1}{N\alpha_x} + \frac{1}{B^2 \alpha_\varepsilon} = \frac{e}{\alpha_x} + \frac{y}{\alpha_\theta}.$$
  *(Note: for a continuum $e = 0$, this reduces to $\alpha_z = B^2 \alpha_\varepsilon$, matching eq. (8)–(10).)*

### 2.2 Derivation of the reduced equilibrium equation from the FOC
Write $L = k_i + L_{-i}$, where $L_{-i} = \sum_{j \ne i} \beta(x_j - \bar\theta) + \varepsilon$. Trader $i$ maximizes $\mathbb{E}[-\exp(-\gamma_i(\theta - p)k_i) \mid x_i]$ with $\gamma_i = \gamma / e$.

Since $\mathrm{Var}(\xi_j) = 1$ and $(N-1)\beta^2 = (N-1) e^2 B^2 = (e - e^2) B^2$, the conditional variance of $\theta - p$ given $x_i$ is
$$V_M = \frac{(1 - (1-e)\lambda B)^2}{\alpha_x + \alpha_\theta} + \lambda^2\!\left(\frac{(e - e^2) B^2}{\alpha_x} + \frac{1}{\alpha_\varepsilon}\right).$$
Using $\lambda B = \frac{1}{s+y}$ and $1 - (1-e)\lambda B = \frac{s + y - 1 + e}{s + y} = \frac{y + e/\tau}{s + y}$, we obtain:
$$V_M = \frac{Q(y)}{(s + y)^2}, \qquad Q(y) \equiv \frac{\tau}{\alpha_x}\!\left(y + \frac{e}{\tau}\right)^2 + \frac{e - e^2}{\alpha_x} + \frac{y}{\alpha_\theta}.$$

Now consider the first-order condition (since $k_i = e B(x_i - \bar\theta)$ and $\gamma_i k_i = \gamma B(x_i - \bar\theta)$):
- **Strategic traders ($k = 1$):** Trader $i$ internalizes $p = \bar\theta + \lambda(k_i + L_{-i})$, so $(\theta - p)k_i = (\theta - \bar\theta - \lambda L_{-i})k_i - \lambda k_i^2$. The FOC is
  $$\bigl(1 - (1-e)\lambda B\bigr)\tau = \bigl(2 e \lambda + \gamma V_M\bigr) B.$$
  Substituting $\lambda B = \frac{1}{s+y}$ and $V_M = \frac{Q(y)}{(s+y)^2}$ and multiplying by $(s+y)^2$ yields:
  $$(s + y)(\tau y + e) = 2e(s + y) + \gamma B Q(y) \iff \mathbf{\gamma B Q(y) = (s + y)(\tau y - e)}.$$
- **Same-$N$ price takers ($k = 0$):** Trader $i$ takes the price function $p = \bar\theta + \lambda L$ as exogenous when choosing $k_i$. Since $\theta - p = (1 - (1-e)\lambda B)(\theta - \bar\theta) - e\lambda B(x_i - \bar\theta) - \lambda(\sum_{j\ne i} e B \alpha_x^{-1/2}\xi_j + \varepsilon)$, the conditional variance is the same $V_M$, and the conditional mean is $\bigl((1-(1-e)\lambda B)\tau - e\lambda B\bigr)(x_i - \bar\theta) = \frac{\tau y}{s + y}(x_i - \bar\theta)$. Thus the FOC is
  $$\frac{\tau y}{s + y} = \gamma B \frac{Q(y)}{(s + y)^2} \iff \mathbf{\gamma B Q(y) = (s + y)(\tau y)}.$$
- **Combined equation ($k \in \{0, 1\}$, $e \in [0, 1]$):**
  $$\boxed{\;\gamma B \cdot Q(y) = (s + y)(\tau y - k e), \qquad Q(y) = \frac{\tau}{\alpha_x}\!\left(y + \frac{e}{\tau}\right)^2 + \frac{e - e^2}{\alpha_x} + \frac{y}{\alpha_\theta}.\;} \tag{$\star$}$$
  At $e = 0$ (continuum), $s = 1$, $Q(y) = \frac{\tau}{\alpha_x} y^2 + \frac{y}{\alpha_\theta}$, and ($\star$) reduces to $\gamma B \left(\frac{1}{\alpha_x + \alpha_\theta} y^2 + \frac{y}{\alpha_\theta}\right) = (1 + y)\tau y$, which rearranges to Challe & Chrétien's eq. (9) at $\nu = 0$.

### 2.3 Proofs of (a)–(e) (finite $\alpha_x > 0$, all parameters $\alpha_\varepsilon, \alpha_\theta, \gamma > 0$)

**(a) Existence and uniqueness of the positive root.**
Since $\gamma, B, Q(y) > 0$ and $s + y > 0$, any positive root requires $y > k e / \tau$. Because $B = \sqrt{\alpha_\theta / \alpha_\varepsilon}\, y^{-1/2}$, define
$$R(y) \equiv \frac{(s + y)(\tau y - k e)}{\gamma B(y)\, Q(y)} \qquad \text{on } (ke/\tau, \infty).$$
Computing the logarithmic derivative:
$$\frac{y R'(y)}{R(y)} = \frac{1}{2} + \frac{y}{s + y} + \frac{\tau y}{\tau y - k e} - \frac{y Q'(y)}{Q(y)}.$$
Write $Q(y) = a y^2 + b y + c$ with $a = \frac{\tau}{\alpha_x} > 0$, $b = \frac{2e}{\alpha_x} + \frac{1}{\alpha_\theta} > 0$, and $c = \frac{e^2}{\tau \alpha_x} + \frac{e - e^2}{\alpha_x} \ge 0$. Then:
$$\frac{y Q'(y)}{Q(y)} = \frac{2 a y^2 + b y}{a y^2 + b y + c} = 1 + \frac{a y^2 - c}{a y^2 + b y + c} \le 1 + \frac{a y^2}{a y^2 + b y} = 1 + \frac{y}{y + b/a}.$$
Check $b/a$:
$$\frac{b}{a} = \frac{2e}{\tau} + \frac{\alpha_x}{\tau \alpha_\theta} = \frac{2e}{\tau} + \frac{1}{1 - \tau} = \frac{2e}{\tau} + 1 + \frac{\tau}{1 - \tau} > 1 + e\!\left(\frac{1}{\tau} - 1\right) = s$$
*(since $\frac{2e}{\tau} \ge e(\frac{1}{\tau} - 1)$ as $e(\frac{1}{\tau} + 1) \ge 0$ and $\frac{\tau}{1-\tau} > 0$!)*
Hence $\frac{y}{y + b/a} < \frac{y}{s + y}$. Also $\frac{\tau y}{\tau y - k e} \ge 1$ (since $k e \ge 0$ and $\tau y - k e > 0$). Therefore:
$$\frac{y R'(y)}{R(y)} > \frac{1}{2} + \frac{y}{s + y} + 1 - \left(1 + \frac{y}{s + y}\right) = \frac{1}{2} > 0!$$
Thus $R(y)$ is **strictly increasing** on $(ke/\tau, \infty)$. As $y \downarrow ke/\tau$, $R(y) \to 0 < 1$; as $y \to +\infty$, $R(y) \sim C y^{1/2} \to +\infty$. By continuity and strict monotonicity, ($\star$) has a **unique** positive root $y^*(e, k) \in (ke/\tau, \infty)$.

**(b) Strict monotonicity in $N$ (for strategic traders, $k = 1$).**
Fix any $y > e/\tau$.
- Differentiating $Q(y)$ in $e$:
  $$\frac{\partial Q}{\partial e} = \frac{2\tau}{\alpha_x}\!\left(y + \frac{e}{\tau}\right)\frac{1}{\tau} + \frac{1 - 2e}{\alpha_x} = \frac{2y + 1 + 2e(1/\tau - 1)}{\alpha_x} > 0.$$
  So the LHS $\gamma B(y) Q(y)$ is **strictly increasing** in $e$.
- Differentiating the RHS $F(e) \equiv (s + y)(\tau y - e)$ in $e$, with $s' = \frac{1}{\tau} - 1$:
  $$F'(e) = \left(\frac{1}{\tau} - 1\right)(\tau y - e) - (s + y) = (1 - \tau)y - e\!\left(\frac{1}{\tau} - 1\right) - s - y = -\tau y - e\!\left(\frac{1}{\tau} - 1\right) - s < 0.$$
  So the RHS is **strictly decreasing** in $e$.
- Therefore $R(y; e)$ is **strictly decreasing** in $e$ for every $y > e/\tau$.
- Hence if $0 \le e_1 < e_2 \le 1$ (i.e., $N_1 > N_2$), at $y_2 = y^*(e_2, 1)$ we have $R(y_2; e_1) > R(y_2; e_2) = 1 = R(y_1; e_1)$. By strict monotonicity of $R(\cdot; e_1)$, $y^*(e_1, 1) < y^*(e_2, 1)$.
- Since $B = \sqrt{\alpha_\theta / \alpha_\varepsilon}\, y^{-1/2}$, **$B(N)$ is strictly increasing in $N$ and strictly below the continuum value $B(\infty)$**.

**(c) Market power alone (same $N$, strategic vs price takers), and price takers below the continuum.**
Fix any $e = 1/N \in (0, 1]$. For every $y > e/\tau$, $\tau y - e < \tau y$, so $R(y; e, k=1) < R(y; e, k=0)$. By strict monotonicity of $R$, $y^*(e, 0) < y^*(e, 1)$, hence **$B(N, k=1) < B(N, k=0)$**.

Moreover, same-$N$ price takers ($k = 0$) also lie strictly below the continuum ($e = 0$). Comparing $R(y; e, k=0)$ and $R(y; 0, k=0)$ at any $y > 0$, we need $(s + y) Q_0 < (1 + y) Q_e$, where $Q_0 = Q(y; 0)$ and $Q_e = Q(y; e)$. Writing $\kappa = 1/\tau - 1 = \alpha_\theta/\alpha_x > 0$, we have $s - 1 = e\kappa$ and $Q_e - Q_0 = e(2y + 1 + e\kappa)/\alpha_x$. Thus
$$(1 + y) Q_e - (s + y) Q_0 = (1 + y)(Q_e - Q_0) - e\kappa Q_0 = \frac{e}{\alpha_x}\Bigl[(1 + y)(2y + 1 + e\kappa) - \alpha_x \kappa Q_0\Bigr].$$
Since $\alpha_x \kappa Q_0 = \alpha_x \frac{\alpha_\theta}{\alpha_x}\left(\frac{\tau}{\alpha_x} y^2 + \frac{y}{\alpha_\theta}\right) = (1 - \tau)y^2 + y$, the bracket is $(1 + y)(2y + 1 + e\kappa) - ((1 - \tau)y^2 + y) > 0$ for all $y > 0, \tau \in (0, 1), e \in (0, 1]$. Hence $R(y; e, k=0) < R(y; 0, k=0)$ for all $y > 0$, so $y^*(0, 0) < y^*(e, 0)$ and **$B(N, k=0) < B(\infty)$**.

**(d) True price precision $\alpha_z$.**
Recall $\frac{1}{\alpha_z} = \frac{e}{\alpha_x} + \frac{y}{\alpha_\theta}$.
- Since $e$ and $y^*(e, 1)$ are both strictly increasing in $e = 1/N$, **$\alpha_z(N, k=1)$ is strictly increasing in $N$ and strictly below $\alpha_z(\infty)$**.
- At the same $N$ (same $e$), since $y^*(e, 0) < y^*(e, 1)$, **$\alpha_z(N, k=1) < \alpha_z(N, k=0)$**.
- Since $e > 0$ and $y^*(0, 0) < y^*(e, 0)$, **$\alpha_z(N, k=0) < \alpha_z(\infty)$**.

**(e) Uniqueness region (exact condition, eq. (3), p. 85).**
In the coordination stage, the authors state condition (3) as "if and only if": equilibrium is unique for all $z \in \mathbb{R}$ **if and only if**
$$\alpha_z \le \sqrt{2\pi \alpha_x} - \alpha_\theta.$$
Because $\alpha_z(N, k=1) < \alpha_z(N, k=0) < \alpha_z(\infty)$ at **every finite $\alpha_x > 0$**, at every $(\alpha_x, \alpha_\varepsilon, \alpha_\theta, \gamma)$ where the competitive continuum yields uniqueness, $N$ strategic market-order traders (and the same $N$ price takers) yield uniqueness too.

*(Scope reminders on the page: symmetric linear equilibria; the attackers are a separate continuum with signals of the same precision; each trader's risk aversion is $N\gamma$.)*

### 2.4 Explicit separating parameter set (strictly larger region)
At $\alpha_x = 2, \alpha_\varepsilon = 2, \alpha_\theta = 2, \gamma = \frac{1}{2}$, the exact uniqueness cutoff is $\sqrt{2\pi \cdot 2} - 2 = 2\sqrt{\pi} - 2 \approx 1.544908$:

| Market | $N$ | $k$ | $B$ | $y$ | $\alpha_z = (e/\alpha_x + y/\alpha_\theta)^{-1}$ | Coordination stage |
|---|---:|---:|---:|---:|---:|---|
| Strategic ($N=2$) | 2 | 1 | `0.773968` | `1.669377` | `0.921924` | **UNIQUE** (`0.9219 < 1.5449`) |
| Price takers ($N=2$, same signals) | 2 | 0 | `1.238276` | `0.652176` | `1.735846` | **MULTIPLE** (`1.7358 > 1.5449`) |
| Competitive continuum | $\infty$ | 0 | `2.188978` | `0.208698` | `9.583248` | **MULTIPLE** (`9.5832 > 1.5449`) |

*(All values verified numerically from the exact FOC; residuals $< 10^{-15}$.)*

---

## 3. Demand Schedules ($\nu = 1$): Kyle (1989) with Finite $N \ge 2$

> **Attribution & confirmation:** Reader 4's argument (`STATEMENT_CHECK_READER4.md`, 26 December 2026), **confirmed by Reader of statements 5** (`STATEMENT_CHECK.md`, commit `a030a6b98`). Both additions from `295c1c90e` are incorporated below and in `Main.lean`:
> 1. **Named assumption about beliefs after a slope change:** $m = \mu/(1 - \mu\zeta)$ assumes that market makers keep reading $w$ from the quantity demanded at the equilibrium price $p$ also after a trader changes the schedule's slope. (A parallel shift looks like equilibrium play with another signal; a change of slope does not.)
> 2. **Excluded degenerate slope:** $1 - \mu\zeta = 0$ is excluded. Then a finite price requires $k_i = -w_i$ at every price and the trader's expected gain has no maximum, so $m$ is well defined in every equilibrium.
>
> *(Note: uniqueness of the market equilibrium for $\nu = 1$ is observed numerically only, not proved.)*

### 3.1 Correction to the price impact $m$
Market makers read the whole schedule $L(\cdot)$ (Challe & Chrétien, p. 86) and learn $w = Bz = \sum_{j=1}^N \beta x_j + \varepsilon$. They set $p = \mu w$ (normalizing $\bar\theta = 0$). Since each trader submits $k_i(x_i, p) = \beta x_i - \zeta p$, we have $L = w - N\zeta p$. A trader who buys $k_i$ faces
$$p = \mu(k_i + \zeta p + w_i),$$
where $w_i = \sum_{j \ne i} \beta x_j + \varepsilon$ is the rest of $w$. Solving for $p$ gives
$$p = m(k_i + w_i), \qquad \mathbf{m = \frac{\mu}{1 - \mu\zeta}},$$
not $\mu/(1 + \mu(N-1)\zeta)$.

### 3.2 Setting and first-order / second-order conditions
Let $N \ge 2$, $B = N\beta$, $B_m = (N-1)\beta$, and define:
$$\frac{1}{\alpha_z} = \frac{1}{N\alpha_x} + \frac{1}{B^2 \alpha_\varepsilon}, \qquad \frac{1}{\alpha_i} = \frac{1}{(N-1)\alpha_x} + \frac{1}{B_m^2 \alpha_\varepsilon}, \qquad A = \alpha_x + \alpha_i + \alpha_\theta,$$
$$\mu = \frac{\alpha_z}{B(\alpha_z + \alpha_\theta)}, \qquad G = \frac{N\gamma}{A}, \qquad q = \frac{\alpha_i}{A B_m}.$$
Trader $i$ sees $x_i$ and $w_i = p/m - k_i$. Letting $D = m + G + q$, the first-order condition gives
$$\beta = \frac{\alpha_x}{A D}, \qquad \zeta = \frac{1 - q/m}{D},$$
and the **second-order condition** is
$$2m + G > 0.$$

### 3.3 Proof that $m > 0$ in every symmetric linear equilibrium
Put $\zeta = 1/\mu - 1/m$ into the second first-order equation:
$$m^2 + (G + q - 2\mu)m - G\mu = 0. \tag{$*$}$$
- **Suppose $\beta > 0$**, so $\mu, q > 0$. The two roots of ($*$) have opposite signs (their product is $-G\mu < 0$). At $m = -G/2$, the left-hand side of ($*$) is
  $$\frac{G^2}{4} - \frac{G(G + q - 2\mu)}{2} - G\mu = -\frac{G^2}{4} - \frac{Gq}{2} < 0.$$
  So the negative root lies strictly below $-G/2$ and breaks the second-order condition $2m + G > 0$. Hence **$m$ is the positive root** ($m > 0$).
- **$\beta < 0$ is impossible.** Then $D < 0$ and $\mu, q < 0$. Equation ($*$) reads $mD = \mu(2m + G) < 0$ (using $2m + G > 0$ and $\mu < 0$), so $m > 0$ and hence (since $D = m + G + q < 0$) $|q| > G + m$. Also
  $$m|D| = |\mu|(2m + G) > 2|\mu|m \implies |q| > |D| > 2|\mu|.$$
  On the other hand,
  $$\frac{|q|}{|\mu|} = \frac{\alpha_i}{\alpha_i + \alpha_x + \alpha_\theta} \cdot \frac{\alpha_z + \alpha_\theta}{\alpha_z} \cdot \frac{N}{N-1} < 2,$$
  since $\alpha_i < \alpha_z$ implies $\frac{\alpha_i}{\alpha_i + \alpha_x + \alpha_\theta} < \frac{\alpha_i}{\alpha_i + \alpha_\theta} < \frac{\alpha_z}{\alpha_z + \alpha_\theta}$ and $N \ge 2$ implies $\frac{N}{N-1} \le 2$. Contradiction.
- **If $\beta = 0$**, the price is constant ($w_i = \varepsilon$), so $m = q = 0$ and $D = G$; the first-order condition then gives $\beta = \alpha_x/(AG) > 0$, a contradiction.

### 3.4 Price precision bound
Since $m > 0$ and $\alpha_i/B_m > 0$,
$$B = N\beta = \frac{N\alpha_x}{mA + N\gamma + \alpha_i/B_m} < \frac{\alpha_x}{\gamma},$$
which is the competitive value (Challe & Chrétien, p. 86). Hence
$$\alpha_z < B^2 \alpha_\varepsilon < \left(\frac{\alpha_x}{\gamma}\right)^2 \alpha_\varepsilon = \alpha_{z,\mathrm{comp}}.$$

### 3.5 Existence for every $N \ge 2$ by continuity in $B$
For $B > 0$, let $m(B)$ be the positive root of ($*$) and define
$$h(B) = \frac{N\alpha_x}{m(B)A + N\gamma + \alpha_i/B_m}.$$
- $h$ is continuous on $(0, \infty)$ and satisfies $h(B) < \alpha_x/\gamma$ for all $B > 0$, so $h(B) < B$ for all $B \ge \alpha_x/\gamma$.
- As $B \to 0$: $\mu \to 0$, $q \to 0$, $\alpha_i/B_m \to 0$, and $G \to N\gamma/(\alpha_x + \alpha_\theta) > 0$, so $m(B) \to 0$ and $h(B) \to \alpha_x/\gamma > 0$.
- By the intermediate value theorem, $h(B) = B$ for some $B \in (0, \alpha_x/\gamma)$.
- Setting $\zeta = 1/\mu - 1/m$, we have $1 - \mu\zeta = \mu/m > 0$, both first-order conditions hold, and $2m + G > 0$, so this is a symmetric linear equilibrium.

### 3.6 Region comparison and corrected numerical values
By condition (3): wherever perfect competition gives a single equilibrium in the coordination game, so does every symmetric linear equilibrium with $N \ge 2$ strategic traders. The example shows that the converse fails.

**Corrected numerical values** (`γ = 1, α_ε = 1, α_θ = 1`, solved from `m = μ/(1 - μζ)`, residual $< 10^{-15}$):
- $N = 3, \alpha_x = 2$: $B = 1.0734$, $m = 0.5661$, $\zeta = 0.4174$, $\alpha_z = 0.9666$ (still **unique** against the cutoff $\sqrt{4\pi} - 1 \approx 2.5449$, with $\alpha_{z,\mathrm{comp}} = 4.0000$ under perfect competition).
- $N = 3, \alpha_x = 10$: $B = 2.8042$, $m = 0.4370$, $\zeta = 0.9659$, $\alpha_z = 6.2304 < 100.00$.
- $N = 5, \alpha_x = 10$: $B = 3.8526$, $m = 0.2938$, $\zeta = 0.7859$, $\alpha_z = 11.4450 < 100.00$.
- $N = 10, \alpha_x = 10$: $B = 5.1181$, $m = 0.2063$, $\zeta = 0.5169$, $\alpha_z = 20.7576 < 100.00$.

### 3.8 Exact common separating example (both orders, `Main.lean` verified)
At **$N = 2, \alpha_x = \frac{1}{2}, \alpha_\theta = \frac{1}{2}, \alpha_\varepsilon = 4, \gamma = \frac{1}{4}$**, the cutoff is $\sqrt{2\pi \alpha_x} - \alpha_\theta = \sqrt{\pi} - \frac{1}{2} > 1$ (since $\pi > 3 > \frac{9}{4}$):
- **Two strategic traders (either kind of order, every equilibrium):** $1/\alpha_z = 1/(N\alpha_x) + 1/(B^2\alpha_\varepsilon) > 1/(N\alpha_x) = 1$, so $\alpha_z < 1 < \sqrt{\pi} - \frac{1}{2}$ (**unique**; no root needed).
- **Perfect competition, demand schedules:** $B = \alpha_x/\gamma = 2$, $\alpha_z = 4 B^2 = 16 > \sqrt{\pi} - \frac{1}{2}$ (**multiple**).
- **Perfect competition, market orders:** with $y = 1/(8B^2)$, the equation is $B(y + 2) = 2(1 + y)$; at $B = 1$ ($y = 1/8$), $B(y + 2) = 17/8 < 18/8 = 2(1 + y)$, so $B > 1$ and $\alpha_z = 4B^2 > 4 > \sqrt{\pi} - \frac{1}{2}$ (**multiple**).

All results for both orders (`ν = 0` and `ν = 1`), the unified theorem `challe_chretien_kyle_global_game`, and `exact_separating_example_both_orders` are formalized in `Main.lean` and pass `lean_slot.sh` (exit 0, zero warnings, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`).
