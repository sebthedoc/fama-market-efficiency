# The lognormal model without a cut does not satisfy the assumptions

The question comes from Kerry Back, Francois Cocquemas, Ibrahim Ekren and Abraham Lioui, Optimal Transport and Risk Aversion in Kyle's Model of Informed Trading, arXiv 2006.09518v3, page 39. The file `Main.lean` proves the theorem below.

## Setting

Let $T,\sigma_z,\sigma_v,\alpha\gt0$ and let $m,\beta$ be real numbers. Let $B$ be a Brownian motion with continuous paths and $B_0=0$. Put $Z_t=\sigma_zB_t$, $\lambda=\frac{\sigma_v}{\sigma_z\sqrt{T}}$ and

$$\Gamma(t,y)=\frac{1}{\lambda}e^{m+\lambda y+\frac{(T-t)\sigma_v^2}{2T}}-\frac{1}{\lambda}e^{m+\frac{\sigma_v^2}{2}}.$$

At the end $\Gamma_y(T,Z_T)=e^{m+\lambda Z_T}$. Its logarithm is normal with mean $m$ and variance $\lambda^2\sigma_z^2T=\sigma_v^2$, so this is the lognormal value. Formula (4.4) of the paper is, for one asset,

$$\chi=\exp\left(-\alpha(Z_T-\beta)\Gamma_y(T,Z_T)+\alpha\Gamma(T,Z_T)+\alpha\sigma_z^2\int_0^T\Gamma_{yy}(t,Z_t)dt\right).$$

Assumption 4.1 of the paper asks, among other things, that $\chi^2$ has a finite mean.

*Theorem.* $E[\chi]=\infty$ for all values of the parameters. So $\chi^2$ has no finite mean, and Assumption 4.1 does not hold.

*The idea.* Look at paths that go up to a height of order $H$, stay there for a third of the time and come back below zero. The integral in $\chi$ is then of order $e^{lH}$ with some $l\gt0$, so $\chi$ is an exponential of an exponential. The chance of such paths is of order $e^{-\mathrm{const}\cdot H^2}$, which is much larger than one over $\chi$.

## Step 1. A bound for $\chi$ on paths that end below zero

Let $B_T\le0$. Then $Z_T\le0$ and $0\lt\Gamma_y(T,Z_T)\le e^m$. So

$$-\alpha Z_T\Gamma_y(T,Z_T)\ge0,\qquad\alpha\beta\Gamma_y(T,Z_T)\ge-\alpha|\beta|e^m,\qquad\alpha\Gamma(T,Z_T)\ge-\frac{\alpha}{\lambda}e^{m+\frac{\sigma_v^2}{2}}.$$

Further $\Gamma_{yy}(t,y)=\lambda e^{m+\lambda y+\frac{(T-t)\sigma_v^2}{2T}}\ge\lambda e^me^{\lambda y}$. With

$$c=\alpha\sigma_z^2\lambda e^m\gt0,\qquad l=\lambda\sigma_z\gt0,\qquad K=\exp\left(-\alpha|\beta|e^m-\frac{\alpha}{\lambda}e^{m+\frac{\sigma_v^2}{2}}\right)\gt0$$

we get

$$\chi\ge K\exp\left(c\int_0^Te^{lB_t}dt\right)\qquad\text{when }B_T\le0.\tag{1}$$

## Step 2. The paths that we use

Let $s=\frac{T}{3}$ and $H\gt0$. Let $A_H$ be the event that these four conditions hold:

- (a) $2H\le B_s\le2H+1$,
- (b) $\left|\int_s^{2s}(B_t-B_s)dt\right|\le sH$,
- (c) $|B_{2s}-B_s|\le H$,
- (d) $-(3H+2)\le B_{3s}-B_{2s}\le-(3H+1)$.

*The end is below zero.* By (a), (c) and (d), $B_T=B_{3s}\le(2H+1)+H-(3H+1)=0$.

*The integral is large.* For every real $x$ we have $e^{l(x-H)}\ge1+l(x-H)$, so $e^{lx}\ge e^{lH}(1+l(x-H))$. Put $x=B_t$ and integrate over the middle third:

$$\int_0^Te^{lB_t}dt\ge\int_s^{2s}e^{lB_t}dt\ge e^{lH}\left(s+l\int_s^{2s}(B_t-H)dt\right).$$

By (a) and (b) the last integral is at least $2Hs-sH-Hs=0$. So

$$\int_0^Te^{lB_t}dt\ge se^{lH}\qquad\text{on }A_H.\tag{2}$$

## Step 3. The chance of these paths

Condition (a) depends on the path up to $s$, conditions (b) and (c) on its increments between $s$ and $2s$, and condition (d) on its increment after $2s$. These three parts are independent.

*The middle.* The number $|B_{2s}-B_s|$ has a finite mean, and so has $\int_s^{2s}|B_t-B_s|dt$. By Markov's inequality the chance that (b) or (c) fails is at most a constant divided by $H$. So for all large $H$ the conditions (b) and (c) hold together with a chance of at least $\frac{1}{2}$.

*The first and the last third.* Both increments are normal with mean $0$ and variance $s$. On an interval of length $1$ in which no number is larger than $3H+2$ in absolute value, the density is at least $\frac{1}{\sqrt{2\pi s}}e^{-\frac{(3H+2)^2}{2s}}$. This holds for (a) and for (d), because $2H+1\le3H+2$.

Together, for all large $H$,

$$P(A_H)\ge\frac{1}{2}\cdot\frac{1}{2\pi s}e^{-\frac{(3H+2)^2}{s}}.\tag{3}$$

## Step 4. The end of the proof

As $\chi\gt0$, (1), (2) and (3) give for all large $H$

$$E[\chi]\ge K\exp(cse^{lH})\cdot P(A_H)\ge\frac{K}{4\pi s}\exp\left(cse^{lH}-\frac{(3H+2)^2}{s}\right).$$

The left side does not depend on $H$. On the right side $e^{lH}$ grows faster than every power of $H$, so the exponent goes to infinity. Hence $E[\chi]=\infty$.

If $\chi^2$ had a finite mean, $\chi\le1+\chi^2$ would give $\chi$ a finite mean. So the mean of $\chi^2$ is infinite too, and Assumption 4.1 does not hold. $\blacksquare$

*Remark.* The paper takes $\frac{\chi}{E[\chi]}$ as the density that leads to the true chances. As $E[\chi]=\infty$, this density does not exist here.
