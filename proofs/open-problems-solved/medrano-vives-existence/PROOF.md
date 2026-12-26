# With market orders a linear equilibrium need not exist

Conjecture of Medrano and Vives, Strategic Behavior and Price Discovery, RAND Journal of Economics 32(2), 2001, page 229. The file `Existence.lean` proves that existence fails for the numbers below. Lean uses slightly different bounds in the two cases at the end.

## The conditions
There are two rounds. The precisions $\tau_\theta,\tau_u,\tau_\varepsilon$ are $1$, the aversion to risk is $\rho=\frac{1}{100}$, the share of the insider is $\mu=\frac{1}{2}$, and the market opens in the first round with the chance $\gamma=\frac{1}{100}$.

Let $\alpha_t$ and $a_t$ be the weights that the insider and the small traders give to what they know in round $t$, and let $\lambda_t$ be the effect of an order on the price. Proposition 1 of the article asks for the following. Put $\tau_0=1$, $A_t=\frac{1}{2}\alpha_t+\frac{1}{2}a_t$, $\tau_t=\tau_{t-1}+A_t^2$. Then

$$\lambda_t=\frac{A_t}{\tau_t},\qquad a_t=\frac{100}{1+1/\tau_{t-1}-1/\tau_t}.\qquad(1)$$

Let $c_t=\frac{1}{2}\lambda_ta_t$, $h_1=(1-\lambda_2A_2)\alpha_2$ and $k=(1-\gamma)\frac{1}{2}\lambda_1h_1$. The insider's conditions are

$$\lambda_2\alpha_2=1-c_2,\qquad\lambda_1\alpha_1=(1-c_1)\frac{\gamma-2k}{\gamma-k},\qquad(2)$$

and the second-order conditions are $\lambda_2\gt0$ and $\lambda_1(\gamma-k)\gt0$.

*Theorem.* No numbers satisfy all this.

## Step 1: signs
Put $x_t=\lambda_tA_t$. By (1), $x_t=1-\tau_{t-1}/\tau_t$, so $0\le x_t\lt1$. The numbers $a_t$ are positive.

As $\lambda_2\gt0$, also $c_2\gt0$. By (2), $x_2=\frac{1-c_2}{2}+c_2=\frac{1+c_2}{2}$. From $x_2\lt1$ we get $c_2\lt1$, so $\alpha_2\gt0$ and $h_1\gt0$.

If $\lambda_1$ were negative, $k$ would be negative, and $\lambda_1(\gamma-k)$ too. It is not zero either. So $\lambda_1\gt0$, and $k$, $c_1$, $x_1$ and $\gamma-k$ are positive.

## Step 2: the first round
By (2), $2(x_1-c_1)(\gamma-k)=(1-c_1)(\gamma-2k)$. Solved for $k$ this is

$$2(1-x_1)k=\gamma(1+c_1-2x_1).\qquad(3)$$

So $1+c_1-2x_1\gt0$. It also follows that $\gamma-k=\frac{\gamma(1-c_1)}{2(1-x_1)}$, so $c_1\lt1$.

## Step 3: only two unknowns are left
From (1), $\tau_1=\frac{1}{1-x_1}$ and $\tau_2=\frac{\tau_1}{1-x_2}$, and $\lambda_t^2=x_t/\tau_t$. So

$$c_1=\frac{50\sqrt{x_1(1-x_1)}}{1+x_1},\qquad c_2=\frac{50\sqrt{x_2(1-x_2)(1-x_1)}}{1+x_2(1-x_1)},\qquad\frac{\lambda_1}{\lambda_2}=\sqrt{\frac{x_1}{x_2(1-x_2)}}.$$

As $h_1=(1-x_2)(1-c_2)/\lambda_2$, equation (3) becomes

$$\frac{\sqrt{x_1}(1-x_1)}{1+c_1-2x_1}=\frac{1}{99(1-c_2)}\sqrt{\frac{x_2}{1-x_2}}.\qquad(4)$$

## Step 4: $x_1$ is close to $0$ or close to $1$
The condition $c_1\lt1$ says $2500x_1(1-x_1)\lt(1+x_1)^2$, that is, $2501x_1^2-2498x_1+1\gt0$. The left side is convex in $x_1$ and negative at $\frac{1}{2000}$ and at $\frac{998}{1000}$. So $x_1\lt\frac{1}{2000}$ or $x_1\gt\frac{998}{1000}$.

## Step 5: $x_1\lt\frac{1}{2000}$
The left side of (4) is below $\frac{1}{40}$, since $\sqrt{x_1}\lt\frac{1}{44}$ and the denominator is above $\frac{999}{1000}$. If $x_2$ were at most $\frac{99}{100}$, then $x_2(1-x_2)\ge\frac{99}{10000}$, as $x_2\ge\frac{1}{2}$. Then $c_2\gt1$, which is not allowed. So $x_2\gt\frac{99}{100}$. Hence $1-c_2=2(1-x_2)\lt\frac{1}{50}$ and $\sqrt{x_2/(1-x_2)}\gt9$. The right side of (4) is above $\frac{50}{99}\cdot9\gt4$. The two sides are not equal.

## Step 6: $x_1\gt\frac{998}{1000}$
As $c_1\lt1$, the denominator on the left of (4) is below $2(1-x_1)$, so the left side is above $\frac{\sqrt{x_1}}{2}\gt\frac{2}{5}$. If $x_2$ were at least $\frac{9}{10}$, then $x_2(1-x_2)(1-x_1)\lt\frac{9}{100}\cdot\frac{2}{1000}$ and $c_2\lt\frac{7}{10}$. But $c_2=2x_2-1\ge\frac{8}{10}$. So $x_2\lt\frac{9}{10}$. Hence $1-c_2=2(1-x_2)\gt\frac{1}{5}$ and $\sqrt{x_2/(1-x_2)}\lt3$. The right side of (4) is below $\frac{15}{99}\lt\frac{2}{5}$. The two sides are not equal. $\blacksquare$

## Computed, not in Lean
For two rounds and other numbers the same steps lead to one equation for $x_1$. Put $K=(1-\mu)\frac{\tau_\varepsilon}{\rho}\sqrt{\tau_u/\tau_\theta}$. The condition $c_1\lt1$ cuts out a middle range of $x_1$ exactly when $K\gt2\sqrt{1+\tau_\varepsilon/\tau_\theta}$. If it cuts out nothing, there is a linear equilibrium for every $\gamma$. If it does, the computations show a range of $\gamma$ without one. For precisions of $1$ and $\rho=\mu=\frac{1}{5}$ the range is from about $0.0148$ to about $0.0675$.
