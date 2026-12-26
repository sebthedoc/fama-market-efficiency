# Calvo pricing: an economy in which only the steady state converges to the target

## The model
Calvo pricing in continuous time, without indexation and without linearization. Elasticity of demand 2, $u(c) = \ln c$, output equal to labour per unit of price dispersion, $z(h) = \frac{200}{29}(-h - \ln(1 - h))$ on $[0, 1)$, rate of discount $r = \frac{1}{10}$, rate of price changes $\delta = \frac{1}{10}$, target $\pi^* = \frac{9}{190}$, and
$$R(\pi) = \frac{\phi}{k} \ln\bigl(1 + e^{k(\pi - \xi)}\bigr), \qquad \phi = \tfrac{4}{5}, \quad k = \frac{\phi}{r + \pi^*} \ln\tfrac{8}{3}, \quad \xi = \pi^* - \tfrac{1}{k} \ln\tfrac{5}{3}.$$
Then $R > 0$, $0 < R' < \frac{4}{5}$, $R$ is strictly convex with limit 0 on the left and asymptotic slope $\frac{4}{5}$, $R(\pi^*) = r + \pi^*$ and $R'(\pi^*) = \frac{1}{2}$.

With output $y$, price dispersion $\Delta$, and the discounted sums $x_1, x_2$ in the condition for the reset price, the equations are
$$\pi = \delta\Bigl(1 - \frac{x_1}{2 x_2}\Bigr), \qquad \dot y = y\,[R(\pi) - \pi - r], \qquad \dot\Delta = \delta\Bigl(\frac{x_1}{2 x_2}\Bigr)^2 - (\delta - 2\pi)\Delta,$$
$$\dot x_1 = (r + \delta - \pi) x_1 - 1, \qquad \dot x_2 = (r + \delta - 2\pi) x_2 - z'(\Delta y)\, y, \qquad \dot b = [R(\pi) - \pi]\, b - \bar s.$$
The last one is real public debt with a constant surplus $\bar s > 0$ that does not react to debt.

## The steady state
$\Delta^* = \frac{100}{19}$, $x_1^* = \frac{190}{29}$, $x_2^* = \frac{361}{58}$, $y^* = \frac{19}{200}$, $\Delta^* y^* = \frac{1}{2}$ and $b^* = 10\bar s$. All equations hold exactly: $1 - \pi^*/\delta = \frac{10}{19}$, $\delta - 2\pi^* = \frac{1}{190}$, $r + \delta - \pi^* = \frac{29}{190}$ and $r + \delta - 2\pi^* = \frac{2}{19}$.

## Theorem
Let $(y, \Delta, x_1, x_2, b)$ solve the equations for all $t \ge 0$ with $y, \Delta, x_1, x_2 > 0$ and $\Delta y < 1$. Suppose that $(y, \Delta, x_1, x_2)$ converges to the steady state and that $e^{-\int_0^t (R(\pi) - \pi)}\, b(t) \to 0$. Then all five variables have their steady values for every $t \ge 0$.

## Proof
1. *The linear part.* Let $J$ be the derivative of the right-hand sides of the first four equations at the steady state, in relative deviations. Its four eigenvalues have positive real parts, about $0.0039$, $0.0148 \pm 0.1009\,i$ and $0.1665$. In place of the eigenvalues the proof uses a quadratic form $V(w) = w^\top P w$ with an explicit symmetric matrix $P$ of whole numbers, for which $V(w) \ge \|w\|^2$ and $w^\top (J^\top P + P J) w \ge \frac{1}{2}\|w\|^2$. Both are shown by writing the differences as sums of squares.
2. *Close to the steady state.* The right-hand sides are continuously differentiable. So there is a ball around the steady state in which $V$ does not fall along any path.
3. *The end of the path.* A path that converges stays in this ball from some time $T$ on. There $V$ does not fall and tends to $0$. Since $V \ge 0$, it is $0$ from $T$ on. So the path is at the steady state from $T$ on.
4. *Back to the start.* Solutions of the equations are unique, also backward in time (Grönwall's inequality on the compact piece from $0$ to $T$). So the path is at the steady state from time $0$ on.
5. *Debt.* Now $R(\pi) - \pi = r$ at all times, so $b(t) - 10\bar s = (b(0) - 10\bar s)\, e^{rt}$. The discounted debt tends to $b(0) - 10\bar s$, and this must be $0$. $\blacksquare$

## Two remarks on paper only
*Output and inflation are enough.* If only $y \to y^*$ and $\pi \to \pi^*$ is asked, the rest follows. $\Delta$ solves a linear equation whose rate $\delta - 2\pi$ tends to $\frac{1}{190} > 0$ and whose inflow converges, so it converges. $x_1$ and $x_2$ are discounted integrals of flows that converge, with rates that tend to $\frac{29}{190}$ and $\frac{2}{19}$, so they converge.

*A surplus that reacts to debt.* If the surplus is $\bar s + \alpha b$ with $0 < \alpha < r$, the first four equations are the same. So again the only path of output and inflation that converges to the target is the constant one, and the many converging equilibria of the paper are absent.

## What Lean proves
`Source.lean`: the steady state and the main assumptions on $z$ and $R$ (`model_assumptions_verified`), steps 1 to 5 (`no_nonconst_converging_path`, `fiscal_dominance_converging_implies_steady_state`), and the consequence for a start elsewhere (`no_converging_equilibrium_off_steady_state`). Strict convexity, the limit and the asymptote of $R$ are on paper.
