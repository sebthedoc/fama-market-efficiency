# Counterexample to Conjecture 14 of Frongillo & Kash (COLT 2015)

## Setup

Let $\Omega = \{0, 1, 2\}$ and $\mathcal{P} = \Delta(\Omega) = \{(p_0, p_1, p_2) \in \mathbb{R}_{\ge 0}^3 : p_0 + p_1 + p_2 = 1\}$.
Define $\Gamma : \mathcal{P} \to \mathbb{R}^2$ by $\Gamma(p) = (\gamma_1(p), \gamma_2(p))$ where
$$\gamma_1(p) := \frac{-(1 + p_0) + \sqrt{(1 + p_0)^2 + 4 p_1}}{2}, \qquad \gamma_2(p) := p_0.$$
Note that $\gamma_1(p) \in [0, \frac{\sqrt{5}-1}{2}] \subseteq [0, 1]$ is the unique nonnegative root of
$$r_1^2 + (1 + p_0) r_1 - p_1 = 0,$$
and $\gamma_2(p) \in [0, 1]$. Thus $\mathcal{R} = \Gamma(\mathcal{P}) \subseteq [0, 1]^2$.

Define the cubic polynomial scoring rule $S : \mathbb{R}^2 \times \Omega \to \mathbb{R}$ by
$$S(r_1, r_2, \omega) := (6r_1 + r_2)\mathbf{1}_{\omega=1} + (r_1 - 2r_1^2 + r_1 r_2 + 6r_2)\mathbf{1}_{\omega=0} - 3r_1^2 - 2r_1^3 - r_1 r_2 - r_1^2 r_2 - r_1 r_2^2 - 3r_2^2.$$

## 1. Each coordinate is elicitable

- **$\gamma_1$** is strictly elicited on $\mathcal{P}$ (over report space $[0, \infty)$, hence over $\gamma_1(\mathcal{P}) \subseteq [0, 1]$) by the cubic polynomial
  $$S_1(r_1, \omega) := 6 r_1 \mathbf{1}_{\omega=1} - 3 r_1^2 \mathbf{1}_{\omega=0} - 3 r_1^2 - 2 r_1^3.$$
  Using $p_1 = \gamma_1(p)^2 + (1 + p_0)\gamma_1(p)$,
  $$\mathbb{E}_p[S_1(\gamma_1(p), \omega)] - \mathbb{E}_p[S_1(r_1, \omega)] = \bigl(3 + 3p_0 + 4\gamma_1(p) + 2r_1\bigr)\bigl(r_1 - \gamma_1(p)\bigr)^2 \ge 3\bigl(r_1 - \gamma_1(p)\bigr)^2.$$
- **$\gamma_2$** is strictly elicited on $\mathcal{P}$ by
  $$S_2(r_2, \omega) := 6 r_2 \mathbf{1}_{\omega=0} - 3 r_2^2,$$
  since $\mathbb{E}_p[S_2(p_0, \omega)] - \mathbb{E}_p[S_2(r_2, \omega)] = 3(r_2 - p_0)^2$.

## 2. $S$ is differentiable ($C^\infty$) and strictly elicits $\Gamma$

Since $S(\cdot, \omega)$ is a polynomial in $(r_1, r_2)$, it is infinitely differentiable with partial derivatives
$$\frac{\partial S}{\partial r_1}(r_1, r_2, \omega) = 6 v_1(r_1, \omega) + (1 + 2r_1 + r_2) v_2(r_2, \omega),$$
$$\frac{\partial S}{\partial r_2}(r_1, r_2, \omega) = v_1(r_1, \omega) + (6 + 2r_1) v_2(r_2, \omega),$$
where $v_1(r_1, \omega) = \mathbf{1}_{\omega=1} - r_1 \mathbf{1}_{\omega=0} - r_1 - r_1^2$ and $v_2(r_2, \omega) = \mathbf{1}_{\omega=0} - r_2$.

For any $p \in \mathcal{P}$ and any $(r_1, r_2) \in [0, 1]^2$, writing $g_1 = \gamma_1(p)$, $g_2 = \gamma_2(p) = p_0$, $d_1 = r_1 - g_1$, $d_2 = r_2 - g_2$, and substituting $p_1 = g_1^2 + (1 + p_0) g_1$, we have the exact identity
$$\mathbb{E}_p[S(g_1, g_2, \omega)] - \mathbb{E}_p[S(r_1, r_2, \omega)] = (3 + 3p_0 + 4g_1 + 2r_1) d_1^2 + (1 + g_1 + r_1 + r_2) d_1 d_2 + (3 + g_1) d_2^2.$$
Since $p_0, g_1, r_1, r_2 \in [0, 1]$, we have $3 + 3p_0 + 4g_1 + 2r_1 \ge 3$, $3 + g_1 \ge 3$, and $0 \le B := 1 + g_1 + r_1 + r_2 \le 4$. Thus
$$\mathbb{E}_p[S(g_1, g_2, \omega)] - \mathbb{E}_p[S(r_1, r_2, \omega)] \ge \left(3 - \frac{B}{2}\right)(d_1^2 + d_2^2) + \frac{B}{2}(d_1 + d_2)^2 \ge d_1^2 + d_2^2.$$
Hence $\Gamma(p)$ is the unique maximizer of $\mathbb{E}_p[S(r, \omega)]$ over $[0, 1]^2$, and in particular over $\mathcal{R} = \Gamma(\mathcal{P})$.

## 3. $S$ is totally nonseparable

For any $x_1, y_1, x_2, y_2 \ge 0$ with $x_1 \neq y_1$ and $x_2 \neq y_2$, the cross-difference of $S(\cdot, 2)$ is
$$S(y_1, y_2, 2) - S(y_1, x_2, 2) - S(x_1, y_2, 2) + S(x_1, x_2, 2) = -(y_1 - x_1)(y_2 - x_2)(1 + x_1 + y_1 + x_2 + y_2) \neq 0.$$
Any separable decomposition $S(r_1, r_2, \omega) = f_1(r_1, \omega) + f_2(r_2, \omega)$ on a set containing the four corners $\{(x_1, x_2), (x_1, y_2), (y_1, x_2), (y_1, y_2)\}$ forces this cross-difference to be $0$, a contradiction. Thus $S$ is nonseparable on every nonempty open subset of $\mathcal{R}$ (since every nonempty open set in $\mathbb{R}^2$ contains such a rectangle).

## 4. $\gamma_1$ is not a link of any ratio of expectations

Suppose there exist $b, \phi : \Omega \to \mathbb{R}$ and an injective function $\psi : \mathbb{R} \to \mathbb{R}$ such that for all $p \in \Delta(\Omega)$, $\mathbb{E}_p[b] \neq 0$ and $\mathbb{E}_p[\phi]/\mathbb{E}_p[b] = \psi(\gamma_1(p))$.
Let $u = (\phi(0)-\phi(2),\ \phi(1)-\phi(2),\ \phi(2))$ and $w = (b(0)-b(2),\ b(1)-b(2),\ b(2))$.
For each $r \in \{0, \frac{1}{4}, \frac{1}{2}\}$, let $m_r := u - \psi(r) w \in \mathbb{R}^3$.
Evaluating $\mathbb{E}_p[\phi] - \psi(r)\mathbb{E}_p[b] = 0$ at two rational distributions in $\Delta(\Omega)$ with $\gamma_1 = r$:
- $r = 0$: $(0, 0, 1)$ and $(1, 0, 0)$ give $m_0 = \alpha_0 (0, 1, 0)$;
- $r = \frac{1}{4}$: $(0, \frac{5}{16}, \frac{11}{16})$ and $(\frac{1}{2}, \frac{7}{16}, \frac{1}{16})$ give $m_{1/4} = \alpha_{1/4} (-\frac{1}{4}, 1, -\frac{5}{16})$;
- $r = \frac{1}{2}$: $(0, \frac{3}{4}, \frac{1}{4})$ and $(\frac{1}{6}, \frac{5}{6}, 0)$ give $m_{1/2} = \alpha_{1/2} (-\frac{1}{2}, 1, -\frac{3}{4})$.

If $\alpha_r = 0$, then $\mathbb{E}_p[\phi] = \psi(r)\mathbb{E}_p[b]$ for all $p \in \Delta(\Omega)$; evaluating at a distribution with $\gamma_1(p) \neq r$ yields $\psi(\gamma_1(p)) = \psi(r)$, contradicting injectivity of $\psi$. Hence $\alpha_0, \alpha_{1/4}, \alpha_{1/2} \neq 0$.
Therefore the three vectors $(0, 1, 0)$, $(-\frac{1}{4}, 1, -\frac{5}{16})$, $(-\frac{1}{2}, 1, -\frac{3}{4})$ all lie in $\mathrm{span}\{u, w\}$, so their $3 \times 3$ determinant must vanish. However,
$$\det \begin{pmatrix} 0 & 1 & 0 \\ -1/4 & 1 & -5/16 \\ -1/2 & 1 & -3/4 \end{pmatrix} = \frac{1}{32} \neq 0,$$
a contradiction.

## 5. Any number of outcomes

Let the outcomes $2,3,\ldots,n-1$ score like outcome 2. Then all averages depend only on $p_0$ and $p_1$, and the identity in part 2 uses only $p_0,p_1\ge 0$ and $p_0+p_1\le 1$. Part 4 holds because it fails already for the distributions on the first three outcomes.

## 6. What Lean proves

Parts 1 to 4 (`conjecture14_false`), and part 5 with the differentiability of the score (`conjecture14_false_all_n`).
