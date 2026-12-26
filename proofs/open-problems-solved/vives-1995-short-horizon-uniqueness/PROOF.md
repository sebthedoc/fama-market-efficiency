# A market with short-term traders and three linear equilibria

The question comes from Xavier Vives, Short-Term Investment and the Informational Efficiency of the Market, Review of Financial Studies 8(1), 1995, Remark 3.2, pages 139 to 140. The file `Main.lean` proves the theorem.

## The market

There are $N$ trading periods. The value $v$, the signal error $\varepsilon$ and the noise trades $u_1,\ldots,u_N$ are independent and normal with mean zero and variances $\frac{1}{\tau_v}$, $\frac{1}{\tau_\varepsilon}$ and $\frac{1}{\tau_u}$ (each $u_t$). An informed trader sees $s=v+\varepsilon$ before period $1$. There is a continuum of such traders with independent errors, which average out in the total order. Their risk aversion is $\rho$ (constant absolute risk aversion). A trader who takes a position in period $n$ sells it at $p_{n+1}$, where $p_{N+1}=v$.

In a linear equilibrium the position in period $n$ is $a_ns$ plus a linear function of the prices $p_1,\ldots,p_n$. Put $a_0=0$. When the informed positions change from one period to the next, their total changes by $(a_n-a_{n-1})v$ plus a function of known prices. So the order book of period $n$ tells the market makers

$$z_n=(a_n-a_{n-1})v+u_n.$$

Three conditions define the equilibrium.

1. The price $p_n$ is the expected value of $v$ given $z_1,\ldots,z_n$.
2. The position is the best one given $s$ and $p_1,\ldots,p_n$. For a normal return with conditional mean $m$ and variance $V$ this is $\frac{m}{\rho V}$. Indeed, for the position $x$ the expected utility is $-\exp(-\rho xm+\frac{1}{2}\rho^2x^2V)$, and the exponent is least at $x=\frac{m}{\rho V}$ and only there.
3. Every price moves: $V\gt0$ in every period. The article takes this for granted when it divides by $V$. Without it there is one more linear equilibrium, even for $N=2$: if every generation holds $\frac{\tau_\varepsilon}{\rho}(s-p_1)$, nothing new comes to the market after period $1$, prices stand still, and all but the last generation are indifferent.

*Theorem.* Let $N=4$, $\rho=1$, $\tau_\varepsilon=1$, $\tau_v=\frac{1}{200}$ and $\tau_u=4$. Then there are three linear equilibria with different $a_3$.

*The idea.* Steps 1 and 2 turn the market into a system of equations for $a_1,\ldots,a_N$. This is Vives's Proposition 3.1. Step 3 solves the system from the last period backwards, which leaves one equation in one unknown. Step 4 finds four points at which its sign changes three times.

## Step 1. The prices

Let $a_1,\ldots,a_N$ be any numbers, and let

$$\tau_n=\tau_v+\tau_u\sum_{t=1}^n(a_t-a_{t-1})^2.$$

Each $z_t$ is a signal about $v$ with slope $a_t-a_{t-1}$ and noise precision $\tau_u$. By the usual rule for normal signals the forecast of $v$ and the variance of its error are

$$p_n=\frac{\tau_u}{\tau_n}\sum_{t=1}^n(a_t-a_{t-1})z_t,\qquad\mathrm{var}(v-p_n)=\frac{1}{\tau_n},$$

and the error $v-p_n$ is independent of $z_1,\ldots,z_n$. Write $D=a_{n+1}-a_n$ for $n\lt N$. Since $\tau_{n+1}=\tau_n+\tau_uD^2$,

$$\tau_{n+1}p_{n+1}=\tau_np_n+\tau_uD(Dv+u_{n+1})=\tau_{n+1}p_n+\tau_uD\left(D(v-p_n)+u_{n+1}\right).$$

Therefore

$$p_{n+1}-p_n=l\left(D(v-p_n)+u_{n+1}\right),\qquad l=\frac{\tau_uD}{\tau_{n+1}}.\tag{1}$$

## Step 2. The positions

Fix $n$ and suppose that the trader knows $s$ and all of $z_1,\ldots,z_n$. Then $s-p_n=(v-p_n)+\varepsilon$ is a signal about $v-p_n$, both parts are independent of $z_1,\ldots,z_n$, and their variances are $\frac{1}{\tau_n}$ and $\frac{1}{\tau_\varepsilon}$. So $v-p_n$ has the conditional mean $k(s-p_n)$ and the conditional variance $\frac{1}{\tau_\varepsilon+\tau_n}$, where

$$k=\frac{\tau_\varepsilon}{\tau_\varepsilon+\tau_n}.$$

The mean is a function of $s$ and $p_n$ alone, and the variance is a constant. So a trader who sees $s$ and the prices up to $p_n$, and not the books, has the same mean and variance.

*Before the last period.* Let $n\lt N$ and $D\ne0$. The noise $u_{n+1}$ is independent of all that the trader knows and of $v-p_n$. By (1) the return $p_{n+1}-p_n$ has

$$m=lDk(s-p_n),\qquad V=l^2\left(\frac{D^2}{\tau_\varepsilon+\tau_n}+\frac{1}{\tau_u}\right)=l^2\frac{\tau_uD^2+\tau_\varepsilon+\tau_n}{\tau_u(\tau_\varepsilon+\tau_n)}=l^2\frac{\tau_\varepsilon+\tau_{n+1}}{\tau_u(\tau_\varepsilon+\tau_n)}.$$

Hence, with $\frac{D}{l}=\frac{\tau_{n+1}}{\tau_u}$,

$$\frac{m}{\rho V}=\frac{D}{l}\cdot\frac{\tau_\varepsilon}{\tau_\varepsilon+\tau_n}\cdot\frac{\tau_u(\tau_\varepsilon+\tau_n)}{\rho(\tau_\varepsilon+\tau_{n+1})}(s-p_n)=\frac{\tau_\varepsilon\tau_{n+1}}{\rho(\tau_\varepsilon+\tau_{n+1})}(s-p_n).$$

*In the last period.* The return is $v-p_N$. So $m=k(s-p_N)$ and $V=\frac{1}{\tau_\varepsilon+\tau_N}$, and the best position is $\frac{\tau_\varepsilon}{\rho}(s-p_N)$.

The best positions are thus $a_n(s-p_n)$ with the numbers we started from if

$$a_n=\frac{\tau_\varepsilon\tau_{n+1}}{\rho(\tau_\varepsilon+\tau_{n+1})}\quad(1\le n\lt N),\qquad a_N=\frac{\tau_\varepsilon}{\rho}.\tag{2}$$

So every solution of (2) with $a_{n+1}\ne a_n$ for $1\le n\lt N$ is a linear equilibrium.

## Step 3. One equation in one unknown

Take the figures of the theorem. Then $a_4=1$, and (2) says $a_n=\frac{\tau_{n+1}}{1+\tau_{n+1}}$ for $n=1,2,3$. Put $x=a_3$ and go backwards, using $\tau_n=\tau_{n+1}-4(a_{n+1}-a_n)^2$:

$$\tau_4=\frac{x}{1-x},\qquad\tau_3=\tau_4-4(1-x)^2,\qquad a_2=\frac{\tau_3}{1+\tau_3},\qquad\tau_2=\tau_3-4(x-a_2)^2,\qquad a_1=\frac{\tau_2}{1+\tau_2}.$$

What is left is the definition of $\tau_2$. Let

$$G(x)=\frac{1}{200}+4\left(a_1^2+(a_2-a_1)^2\right)-\tau_2.$$

If $G(x)=0$, then $(a_1,a_2,x,1)$ solves (2).

*No denominator is zero for $\frac{11}{20}\le x\le\frac{16}{25}$.* There $\tau_4\ge\frac{11}{9}$ and $4(1-x)^2\le\frac{81}{100}$, so $\tau_3\gt\frac{2}{5}$ and $\frac{2}{7}\lt a_2\lt1$. Since $1-x\gt0$ we have $\tau_3\lt\tau_4$. The function $\frac{t}{1+t}$ increases for $t\gt0$, so $a_2\lt x$. Then $0\lt x-a_2\lt\frac{16}{25}-\frac{2}{7}=\frac{62}{175}$, and $4(x-a_2)^2\lt\frac{3}{5}$. So $\tau_2\gt-\frac{1}{5}$ and $1+\tau_2\gt0$. Hence $G$ is continuous on the interval.

*At a zero of $G$ the numbers increase.* If $G(x)=0$, then $\tau_2\ge\frac{1}{200}\gt0$. As $a_2\lt x$, also $\tau_2\lt\tau_3$, and so $a_1\lt a_2$. Together $a_1\lt a_2\lt a_3=x\lt1=a_4$. So the condition $a_{n+1}\ne a_n$ of Step 2 holds, and each zero of $G$ gives an equilibrium.

## Step 4. Three zeros

At four points $G$ is computed with exact fractions. Rounded, the values are

| $x$ | $\frac{11}{20}$ | $\frac{14}{25}$ | $\frac{61}{100}$ | $\frac{16}{25}$ |
|---|---|---|---|---|
| $G(x)$ | $0.0325$ | $-0.0370$ | $0.0034$ | $-0.0082$ |

The signs are $+,-,+,-$. By the intermediate value theorem $G$ has a zero strictly between each two neighbouring points. These are three different values of $a_3$, and by Step 3 each belongs to a linear equilibrium. $\blacksquare$

The three solutions $(a_1,a_2,a_3,a_4)$, rounded, and the precision $\tau_4$ of the last price are

| $a_1$ | $a_2$ | $a_3$ | $a_4$ | $\tau_4$ |
|---|---|---|---|---|
| $0.160$ | $0.305$ | $0.553$ | $1$ | $1.24$ |
| $0.456$ | $0.475$ | $0.605$ | $1$ | $1.53$ |
| $0.534$ | $0.541$ | $0.632$ | $1$ | $1.72$ |

## A second market, inside the range of Vives's simulations

This part is not in Lean. Take $N=5$, $\rho=2$, $\tau_v=1$, error variance $0.11$ and noise variance $0.64$, that is $\tau_\varepsilon=\frac{100}{11}$ and $\tau_u=\frac{25}{16}$. The same steps, from $x=a_4$ backwards, give one equation $G(x)=0$. Computed with exact fractions, $G$ has the signs $+,-,+,-$ at

$$x=\frac{6227}{2500},\quad\frac{12557}{5000},\quad\frac{6623}{2500},\quad\frac{27739}{10000}.$$

The denominators $\tau_\varepsilon+\tau_n$ stay positive between these points. A computer checked this with exact fractions on $200$ short intervals that cover the whole. At a zero the numbers $a_n$ increase for the same reason as in Step 3. So this market also has three linear equilibria. The precisions of their last prices are about $11.06$, $11.39$ and $14.19$.
