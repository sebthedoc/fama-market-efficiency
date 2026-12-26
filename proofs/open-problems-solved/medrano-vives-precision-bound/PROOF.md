# The precision of the price is bounded when an insider takes part

Question: Medrano and Vives, Strategic Behavior and Price Discovery, RAND Journal of Economics 32 (2001), page 243; Vives, Information and Learning in Markets, Chapter 9, draft of December 2009, page 34. The file `Main.lean` proves the theorem from the equations of Proposition 9.3 of that chapter. The file `Demand.lean` proves the same bound for demand schedules, which the article states on page 243 without proof.

## The equations
There are rounds $t=1,\dots,T$. The market opens in round $t$ with chance $\gamma_t=\gamma^{T-t}$, $0\lt\gamma\lt1$. The insider has the share $\mu$, $0\lt\mu\le1$. A linear equilibrium consists of numbers $\alpha_t$ (insider), $a_t$ (small traders), $A_t$, $\lambda_t$, $\tau_t$ and $h_t$ with $\tau_0=\tau_\theta$ and

$$A_t=\mu\alpha_t+(1-\mu)a_t,\quad\tau_t=\tau_{t-1}+\tau_uA_t^2,\quad\lambda_t=\frac{\tau_uA_t}{\tau_t},\quad\frac{1}{a_t}=\rho\left(\frac{1}{\tau_\varepsilon}+\frac{1}{\tau_{t-1}}-\frac{1}{\tau_t}\right),$$

$$\alpha_t=\frac{1-(1-\mu)\lambda_ta_t}{2\mu\lambda_t}\cdot\frac{\gamma_t-2(1-\gamma_t)\mu\lambda_th_t}{\gamma_t-(1-\gamma_t)\mu\lambda_th_t},$$

$$h_{t-1}=(1-\lambda_tA_t)\left(\gamma_t\alpha_t+(1-\gamma_t)h_t(1-\lambda_tA_t)\right),\quad h_T=0,$$

and the second-order condition $\lambda_t\mu(\gamma_t-(1-\gamma_t)\mu\lambda_th_t)\gt0$. In the last round the equation for $\alpha_T$ reads $2\mu\alpha_T\lambda_T=1-(1-\mu)\lambda_Ta_T$.

The Corollary to Proposition 9.3 gives $A_t\gt0$, $\lambda_t\gt0$, $0\lt a_t\le\tau_\varepsilon/\rho$, $0\lt\lambda_tA_t\lt1$, $(1-\mu)\lambda_ta_t\lt1$ and, for $t\lt T$, $h_t\gt0$. The Lean file proves these inequalities from the equations too.

## Theorem
For each $\gamma$ there is a number $C$, depending only on $\gamma,\tau_\theta,\tau_u,\tau_\varepsilon,\rho$, with $\tau_T/\tau_\theta\le C$ for every $T$, every $\mu$ and every linear equilibrium.

## Step 1: new variables
Put

$$x_t=\lambda_tA_t=1-\frac{\tau_{t-1}}{\tau_t},\quad y_t=\sqrt{\frac{x_t}{1-x_t}},\quad c_t=(1-\mu)\lambda_ta_t,\quad q_t=\mu\lambda_th_t.$$

Then $\tau_t/\tau_{t-1}=1+y_t^2$, so $\tau_T/\tau_\theta$ is the product of all $1+y_t^2$. Since $\lambda_t^2=\tau_ux_t/\tau_t$ and $a_t\le\tau_\varepsilon/\rho$,

$$0\le c_t\le m\sqrt{\frac{\tau_\theta}{\tau_t}}\sqrt{x_t},\qquad m=\frac{\tau_\varepsilon}{\rho}\sqrt{\frac{\tau_u}{\tau_\theta}}.\qquad(1)$$

## Step 2: the continuation value drops out
*Last round.* The condition at $T$ gives $x_T-c_T=\frac{1-c_T}{2}$, so $x_T=\frac{1+c_T}{2}$.

*Earlier rounds.* Let $d_t=\gamma_t-(1-\gamma_t)q_t$, which is positive by the second-order condition. The equation for $\alpha_t$ says

$$x_t-c_t=\mu\lambda_t\alpha_t=\frac{1-c_t}{2}\left(2-\frac{\gamma_t}{d_t}\right).$$

So $d_t=\frac{\gamma_t(1-c_t)}{2(1-x_t)}$, and

$$(1-\gamma_t)q_t=\gamma_t\frac{1-2x_t+c_t}{2(1-x_t)}.\qquad(2)$$

As $q_t\gt0$, the number $1-2x_t+c_t$ is positive.

*One step back.* Put this into the equation for $h_{t-1}$. The terms with $x_t$ in the bracket cancel, in the last round as well as before:

$$\mu h_{t-1}=\frac{\gamma_t}{2\lambda_t}(1-x_t)(1-c_t).$$

Multiply by $\lambda_{t-1}$ and use $\frac{\lambda_{t-1}}{\lambda_t}=\sqrt{\frac{x_{t-1}}{x_t(1-x_t)}}$. Then $q_{t-1}=\frac{\gamma_t(1-c_t)}{2}\cdot\frac{\sqrt{x_{t-1}}}{y_t}$. Compare with (2) for $t-1$, where $\gamma_{t-1}=\gamma\gamma_t$:

$$y_{t-1}\cdot\frac{(1-x_{t-1})^{3/2}}{1-2x_{t-1}+c_{t-1}}=\frac{\gamma}{(1-\gamma_{t-1})(1-c_t)}y_t.\qquad(3)$$

## Step 3: an inequality
Let $0\lt\varepsilon\le\frac14$, $0\lt x\lt1$, $0\le c\le\varepsilon\sqrt x$ and $1-2x+c\gt0$. Then

$$\frac{(1-x)^{3/2}}{1-2x+c}\ge\frac{1-8\varepsilon^2}{1+2\varepsilon^2}.$$

*Proof.* We have $(1-x)^{3/2}\ge1-\frac32x$. For $x\ge\frac23$ this is clear, and for $x\lt\frac23$ it follows from $(1-x)^3-(1-\frac32x)^2=x^2(\frac34-x)\gt0$. If $c\le\frac x2$, the denominator is at most $1-\frac32x$ and the quotient at least $1$. If $c\gt\frac x2$, then $\sqrt x\lt2\varepsilon$, so $x\lt4\varepsilon^2$ and $c\lt2\varepsilon^2$. The numerator is at least $(1-x)^2\ge1-2x\ge1-8\varepsilon^2$, and the denominator is below $1+2\varepsilon^2$. $\blacksquare$

## Step 4: the bound
Choose $\varepsilon\le\frac14$, depending only on $\gamma$, so small that

$$g=\frac{\gamma(1+2\varepsilon^2)}{(1-\varepsilon)(1-8\varepsilon^2)}\lt1,$$

and put

$$B=\max\left(1,\frac{m^2}{\varepsilon^2}\right),\qquad K=\sqrt{\frac{1+\varepsilon}{1-\varepsilon}}\prod_{j\ge1}\frac{1}{1-\gamma^j}.$$

The product is finite because the sum of all $\gamma^j$ is.

If $\tau_T/\tau_\theta\lt B$, there is nothing to show. Otherwise let $s\ge1$ be the first round with $\tau_s/\tau_\theta\ge B$. Then $\tau_{s-1}/\tau_\theta\le B$. For $t\ge s$, (1) gives $c_t\le\varepsilon\sqrt{x_t}\le\varepsilon$.

In the last round $x_T\le\frac{1+\varepsilon}{2}$, so $y_T\le\sqrt{\frac{1+\varepsilon}{1-\varepsilon}}$. For $s\lt t\le T$, (3) and step 3 give

$$y_{t-1}\le\frac{g}{1-\gamma^{T-t+1}}y_t.$$

Going back from $T$, we get $y_{T-k}\le Kg^k$ for $0\le k\le T-s$. With $1+u\le e^u$,

$$\frac{\tau_T}{\tau_s}=\prod_{t=s+1}^T(1+y_t^2)\le\exp\left(\sum_{k\ge0}K^2g^{2k}\right)=\exp\left(\frac{K^2}{1-g^2}\right),$$

and $\tau_s/\tau_{s-1}=1+y_s^2\le1+K^2$. Together

$$\frac{\tau_T}{\tau_\theta}\le B(1+K^2)\exp\left(\frac{K^2}{1-g^2}\right).$$

The right side depends neither on $T$ nor on $\mu$. $\blacksquare$

## Demand schedules
Now traders submit orders that depend on the price. The equations are those of Proposition A1 of the article (page 247). The small traders have the constant $a=\tau_\varepsilon/\rho$ in every round. $A_t$, $\tau_t$ and $\lambda_t$ are as before with $a_t=a$, and

$$\alpha_t=\frac{\gamma_t-2(1-\gamma_t)\mu\lambda_th_t}{2\gamma_t\mu\lambda_t}\quad(t\lt T),\qquad2\mu\alpha_T\lambda_T=1,$$

$$h_{t-1}=(1-\lambda_tA_t)^2\left(\gamma_t\alpha_t+(1-\gamma_t)h_t\right),\quad h_T=0,\quad\lambda_t\gt0.$$

*The continuation value drops out.* With $x_t$, $y_t$, $c_t$ and $q_t$ as in step 1, (1) still holds. The last round gives $x_T=\frac{1}{2}+c_T$. For $t\lt T$ the equation for $\alpha_t$ gives

$$(1-\gamma_t)q_t=\frac{\gamma_t}{2}(1-2x_t+2c_t).\qquad(4)$$

In both cases $\mu h_{t-1}=\frac{\gamma_t}{2\lambda_t}(1-x_t)^2\gt0$. So $1-2x_t+2c_t\gt0$ for $t\lt T$. Put $g_t=\frac{\sqrt{x_t}}{(1-x_t)^{3/2}}$. As in step 2, (4) for $t-1$ becomes

$$g_{t-1}\cdot\frac{(1-x_{t-1})^{3/2}}{1-2x_{t-1}+2c_{t-1}}=\frac{\gamma}{1-\gamma_{t-1}}g_t.\qquad(5)$$

*An inequality.* Let $0\lt\varepsilon\le\frac{1}{8}$, $0\lt x\lt1$, $0\le c\le\varepsilon\sqrt{x}$ and $1-2x+2c\gt0$. Then

$$\frac{(1-x)^{3/2}}{1-2x+2c}\ge\frac{1-32\varepsilon^2}{1+8\varepsilon^2}.$$

If $c\le\frac{x}{4}$, the denominator is at most $1-\frac{3}{2}x$ and the quotient at least $1$. Otherwise $\sqrt{x}\lt4\varepsilon$, so $x\lt16\varepsilon^2$ and $2c\lt8\varepsilon^2$. The numerator is at least $1-2x$, and the denominator is below $1+8\varepsilon^2$.

*The bound.* Choose $\varepsilon\le\frac{1}{8}$, depending only on $\gamma$, so small that $32\varepsilon^2\lt1$ and $g=\gamma\frac{1+8\varepsilon^2}{1-32\varepsilon^2}\lt1$. Let $B$ be as in step 4. If $\tau_T/\tau_\theta\ge B$, let $s$ be the first round with $\tau_s/\tau_\theta\ge B$. From $s$ on, $c_t\le\varepsilon\sqrt{x_t}$. So $x_T\le\frac{5}{8}$ and $g_T\le5$. With (5), $g_{T-k}\le Lg^k$ for $0\le k\le T-s$, where $L=5\prod_{j\ge1}\frac{1}{1-\gamma^j}$. As $y_t\le g_t$, the same count as in step 4 gives

$$\frac{\tau_T}{\tau_\theta}\le B(1+L^2)\exp\left(\frac{L^2}{1-g^2}\right).$$

This proves the bound for demand schedules. $\blacksquare$

The authors state that a linear equilibrium exists here for every $T$ and every $\mu$ and that it is the only one, with the proof on request. Lean proves that one exists.

## What is on paper only
In Lean both theorems say that $C$ depends only on $\gamma$ and the four fixed parameters. The explicit forms above are from this text.
