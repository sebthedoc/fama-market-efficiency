# The volatility of the information rent is positive between the two ends

The question comes from Zhiguo He, Bin Wei, Jianfeng Yu and Feng Gao, Optimal Long-Term Contracting with Learning, Review of Financial Studies 30(6), 2017, page 2055. The file `Main.lean` proves the theorem below.

## Setting

Let $r,a,\sigma,\phi\gt0$ and $\bar{p}\gt0$. For numbers $p,v_1,v_2,\beta,s$ let

$$H(\beta,s)=(\beta-p)-\frac{(\beta-p)^2}{2}-\frac{ar\sigma^2}{2}\beta^2+v_1\left((\phi+r)p+\beta(ar\sigma s-\phi)\right)+\frac{1}{2}v_2s^2.$$

This is the right side of equation (37) of the paper, with $v_1=V_p(p)$ and $v_2=V_{pp}(p)$. We assume:

- (a) $V_p$ is differentiable on $[0,\bar{p}]$ with the derivative $V_{pp}$,
- (b) for every $p$ with $0\lt p\lt\bar{p}$ the least upper bound of $H(\beta,s)$ over all real $\beta$ and $s$ is the number $rV(p)$, so it is finite,
- (c) $V_p(0)=\frac{1}{\phi}$,
- (d) $V_p(p)\ne0$ for $0\le p\lt\bar{p}$.

Under condition (42) of the paper, its Proposition 2 gives a function $V$ with these properties, and $\bar{p}$ is the one zero of $V_p$.

*Theorem.* For every $p$ with $0\lt p\lt\bar{p}$ put

$$D=1+ar\sigma^2+a^2r^2\sigma^2\frac{V_p^2}{V_{pp}},\qquad\beta^\ast=\frac{1+p-\phi V_p}{D},\qquad\sigma^{p\ast}=-ar\sigma\beta^\ast\frac{V_p}{V_{pp}}.$$

Then $V_{pp}\lt0$, $D\gt0$, $\beta^\ast\gt0$ and $\sigma^{p\ast}\gt0$, and $(\beta^\ast,\sigma^{p\ast})$ is the only pair at which $H$ is largest.

*The idea.* If the largest value is finite, $H$ must bend downward in every direction. This gives the signs of $V_{pp}$ and $D$. Then $V_p$ falls from $\frac{1}{\phi}$, and the sign of every factor is known.

## Proof

*Step 1: $V_p\gt0$ on $[0,\bar{p})$.* It is continuous, positive at $0$ and never zero there.

*Step 2: $V_{pp}\lt0$ for $0\lt p\lt\bar{p}$.* Take $\beta=1$. As a function of $s$,

$$H(1,s)=H(1,0)+ar\sigma V_ps+\frac{1}{2}V_{pp}s^2.$$

If $V_{pp}\ge0$, this goes to infinity with $s$, since $ar\sigma V_p\gt0$ by Step 1. This contradicts (b).

*Step 3: the numerator is positive.* By Step 2, $V_p$ falls strictly on $[0,\bar{p}]$. So $V_p(p)\lt V_p(0)=\frac{1}{\phi}$ for $0\lt p\lt\bar{p}$, and

$$1+p-\phi V_p(p)\gt1+p-1=p\gt0.$$

*Step 4: $D\gt0$.* For given $\beta$ the best $s$ is $s=-ar\sigma\beta\frac{V_p}{V_{pp}}$, since $V_{pp}\lt0$. With this $s$ the terms with $s$ add up to $-\frac{1}{2}a^2r^2\sigma^2\beta^2\frac{V_p^2}{V_{pp}}$. The terms with $\beta$ to the first power have the factor $1+p-\phi V_p$. So

$$H\left(\beta,-ar\sigma\beta\frac{V_p}{V_{pp}}\right)=H(0,0)+(1+p-\phi V_p)\beta-\frac{D}{2}\beta^2.$$

If $D\le0$, this goes to infinity with $\beta$, by Step 3. This contradicts (b).

*Step 5: the signs.* By Steps 3 and 4, $\beta^\ast\gt0$. By Steps 1 and 2, $\frac{V_p}{V_{pp}}\lt0$. So $\sigma^{p\ast}=-ar\sigma\beta^\ast\frac{V_p}{V_{pp}}\gt0$.

*Step 6: the only best pair.* Completing the squares gives for all $\beta$ and $s$

$$H(\beta,s)=H(\beta^\ast,\sigma^{p\ast})-\frac{D}{2}(\beta-\beta^\ast)^2+\frac{V_{pp}}{2}\left(s+ar\sigma\beta\frac{V_p}{V_{pp}}\right)^2.$$

Both squares have negative factors. So $H$ is largest exactly when both squares are zero, that is at $\beta=\beta^\ast$ and $s=\sigma^{p\ast}$. $\blacksquare$

## The two ends

At $p=0$ we have $1+p-\phi V_p=1-1=0$, so $\beta^\ast=0$ and $\sigma^{p\ast}=0$. If $V_p(\bar{p})=0$, as in Proposition 2 of the paper, then $\sigma^{p\ast}=0$ at $p=\bar{p}$. The paper says this in its Remark 2.

## With Proposition 2 alone

Proposition 2 of the paper also says that $V$ is concave with $D\gt0$. If one takes this from there, Steps 3 and 5 are enough. The other steps show that these two properties follow already from (b).
