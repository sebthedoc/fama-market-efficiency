# Proof of the Undominated-Lottery Conjecture (Tepelyan & Lam, arXiv:2604.24723v2, fn. 4)

## Theorem
Let $W > 0$ be any finitely supported strictly positive random variable (representing the terminal wealth $1 + \sum_{j \in S} w_j r_j$ from an existing portfolio of independent binary lotteries in $S$, with minimum possible value $m := \min_\omega W_\omega > 0$). For a binary lottery $L = (p, b)$ with $p \in (0, 1)$, $b > 0$, and positive edge $p(1+b) > 1$, define:
- $\mu := p(1+b) - 1 > 0$,
- $\sigma^2 := p(1-p)(1+b)^2 > 0$,
- $s^2 := \mu^2 / \sigma^2 > 0$ (squared Sharpe ratio),
- $\Phi_W(L) := \sup_{0 \le w < m} \mathbb{E}_W\bigl[p \log(W + w b) + (1-p)\log(W - w)\bigr]$.

If $\mu(L_1) \le \mu(L_2)$ and $s^2(L_1) \le s^2(L_2)$ with at least one strict inequality, then:
$$\Phi_W(L_1) < \Phi_W(L_2).$$

## Corollary (Full Conjecture for All Steps $n = 1, \dots, N$)
Let $S$ be any finite set of independent binary lotteries, and let $L_1, L_2$ be independent of $S$ and satisfy $\mu(L_1) \le \mu(L_2)$, $\operatorname{Sharpe}(L_1) \le \operatorname{Sharpe}(L_2)$ (at least one strict). Take an optimal portfolio $(w_S^*, w_1^*)$ achieving $G(S \cup \{L_1\})$, and set $W^* := 1 + \sum_{j \in S} w_j^* r_j$. Because every $j \in S$ loses ($r_j = -1$) with probability $1 - p_j > 0$, the joint all-lose event has positive probability, so $m^* := \min_\omega W^*_\omega = 1 - \sum_{j \in S} w_j^* > 0$. Every stake $w \in [0, m^*)$ satisfies $\sum_{j \in S} w_j^* + w < 1$ and is therefore feasible for $S \cup \{L_2\}$. Hence:
$$G(S \cup \{L_1\}) = \Phi_{W^*}(L_1) < \Phi_{W^*}(L_2) \le G(S \cup \{L_2\}).$$
Therefore no lottery dominated in both expected return and Sharpe ratio can maximize $G(S \cup \{i\})$ at any step.

## Proof
### 1. Reparameterization
Set $x := \frac{p}{1-p} = s^2 \left(\frac{1+\mu}{\mu}\right)^2 > 0$. Then:
$$p = \frac{x}{1+x}, \qquad q := 1-p = \frac{1}{1+x}, \qquad b = \mu + \frac{1+\mu}{x}, \qquad 1+b = \frac{(1+\mu)(1+x)}{x}.$$
This gives a smooth bijection between $(p,b)$ (with $0 < p < 1$, $b > 0$, $p(1+b) > 1$) and $(\mu, s^2) \in (0, \infty)^2$.

### 2. Existence, positivity, and identity of the optimal stake $w^*$
Fix $W > 0$ and $(\mu, s^2) \in (0, \infty)^2$, and let $\phi(\mu, s^2, w) := \mathbb{E}_W[p \log(W + w b) + q \log(W - w)]$ for $w \in [0, m)$.
- $\frac{\partial \phi}{\partial w}(w) = \mathbb{E}_W\!\left[\frac{p b}{W + w b} - \frac{q}{W - w}\right]$ is strictly decreasing in $w$ on $[0, m)$ (since each term's derivative is strictly negative).
- At $w = 0$: $\frac{\partial \phi}{\partial w}(0) = \mathbb{E}_W[W^{-1}] \cdot (pb - q) = \mathbb{E}_W[W^{-1}] \cdot \mu > 0$.
- As $w \to m^-$: $\frac{\partial \phi}{\partial w}(w) \to -\infty$ (since the outcome achieving $W_\omega = m$ has positive probability and $-q/(m - w) \to -\infty$, while $pb/(W_\omega + wb)$ stays bounded).
- Thus there is a unique maximizer $w^* \in (0, m)$ satisfying the first-order condition $\mathbb{E}_W\!\left[\frac{pb}{W + w^* b} - \frac{q}{W - w^*}\right] = 0$.

Define $t_\omega := \frac{w^*(1+b)}{W_\omega - w^*} > 0$ for each outcome $\omega$. Then $\frac{W_\omega + w^* b}{W_\omega - w^*} = 1 + t_\omega$ and $\frac{w^*(1+b)}{W_\omega + w^* b} = \frac{t_\omega}{1+t_\omega}$. Since $\frac{pb}{q} - 1 = \frac{p(1+b)-1}{1-p} = \mu(1+x)$, substituting into the FOC yields:
$$\mu(1+x)\,\mathbb{E}_W\!\left[\frac{t}{1+t}\right] = \mathbb{E}_W\!\left[\frac{t^2}{1+t}\right]. \tag{$\star$}$$

### 3. Strictly positive partial derivatives at $w^*$
1. **With respect to $x$ at fixed $\mu$ and $w^*$:** Using $\frac{\partial p}{\partial x} = \frac{1}{(1+x)^2}$, $\frac{\partial q}{\partial x} = -\frac{1}{(1+x)^2}$, and $p\frac{\partial b}{\partial x} = -\frac{1+b}{(1+x)^2}$:
   $$\frac{\partial \phi}{\partial x}\Big|_{\mu, w^*} = \frac{1}{(1+x)^2}\,\mathbb{E}_W\!\left[\log(1+t) - \frac{t}{1+t}\right] > 0,$$
   because $g_1(t) := \log(1+t) - \frac{t}{1+t}$ satisfies $g_1(0) = 0$ and $g_1'(t) = \frac{t}{(1+t)^2} > 0$ for all $t > 0$.
   Since $\frac{\partial x}{\partial (s^2)} = \left(\frac{1+\mu}{\mu}\right)^2 > 0$, we obtain $\frac{\partial \phi}{\partial (s^2)}\Big|_{\mu, w^*} > 0$.

2. **With respect to $\mu$ at fixed $s^2$ and $w^*$:** Using $\frac{\partial x}{\partial \mu} = -\frac{2x}{\mu(1+\mu)}$, $\frac{\partial b}{\partial \mu}\Big|_x = \frac{1}{p}$, and $(\star)$:
   $$\frac{\partial \phi}{\partial \mu}\Big|_{s^2, w^*} = \frac{x}{\mu(1+\mu)(1+x)^2}\,\mathbb{E}_W\!\left[\frac{t^2 + 2t}{1+t} - 2\log(1+t)\right] > 0,$$
   because $g_2(t) := \frac{t^2 + 2t}{1+t} - 2\log(1+t)$ satisfies $g_2(0) = 0$ and $g_2'(t) = \frac{t^2}{(1+t)^2} > 0$ for all $t > 0$.

### 4. From pointwise positive derivative to strict monotonicity of $\Phi_W$
Along either coordinate segment $u \mapsto \gamma(u)$ on $[a, b]$:
- $\Phi_W(\gamma(u))$ is continuous on $[a, b]$ (there is a uniform $\eta > 0$ such that the maximizer stays in the compact interval $[0, m - \eta]$ for all $u \in [a, b]$, and $\phi(\gamma(u), w)$ is continuous on the compact rectangle $[a, b] \times [0, m - \eta]$).
- At every $u \in [a, b)$, setting $w_u := w^*(u)$, we have $\Phi_W(\gamma(v)) \ge \phi(\gamma(v), w_u)$ for all $v$ and $\Phi_W(\gamma(u)) = \phi(\gamma(u), w_u)$. Since $\frac{d}{dv}\big|_{v=u}\phi(\gamma(v), w_u) > 0$, there exists $\delta > 0$ such that $\Phi_W(\gamma(v)) > \Phi_W(\gamma(u))$ for all $v \in (u, u+\delta)$.
- **Elementary lemma:** Any function $f : [a, b] \to \mathbb{R}$ that is continuous on $[a, b]$ and locally strictly right-increasing on $[a, b)$ satisfies $f(a) < f(b)$. (Indeed, $c := \sup\{x \in [a, b] : \forall y \in [a, x], f(y) \ge f(a)\}$ must equal $b$ by continuity and right-increase; applying the same fact to $[a', b]$ for $a' \in (a, a+\delta)$ gives $f(b) \ge f(a') > f(a)$.)

Hence $\Phi_W(\mu, s_1^2) < \Phi_W(\mu, s_2^2)$ for $s_1^2 < s_2^2$ and $\Phi_W(\mu_1, s^2) < \Phi_W(\mu_2, s^2)$ for $\mu_1 < \mu_2$, completing the proof. $\square$
