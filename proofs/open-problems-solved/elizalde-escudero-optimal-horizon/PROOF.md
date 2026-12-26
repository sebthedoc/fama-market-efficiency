# The honest trader's chance against the insider does not depend on the horizon

The question is from Section 5 of Mauricio Elizalde and Carlos Escudero, Short Communication: Chances for the Honest in Honest versus Insider Trading, SIAM Journal on Financial Mathematics 13(2), 2022 (page 10 of arXiv:2106.10033v2). The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## What is taken from the paper

The market has a share, driven by a Brownian motion $B$, and a riskless asset. The honest trader knows the past of $B$. The insider also knows $B_T$. Both follow the portfolio that is best for logarithmic utility. For $0\lt t\lt T$ let $H$ be the log wealth of the insider at time $t$ less that of the honest trader. The last display of the computation on page 5 of the paper is

$$
H=\frac{1}{2}\left(\frac{B_T^2}{T}+\log\frac{T}{T-t}-\frac{(B_T-B_t)^2}{T-t}\right).
$$

This is where our proof begins. The derivation uses the forward integral and is not repeated here or in Lean.

*A check of the formula.* For one who knows $B_T$, the process $B$ has the extra drift $\frac{B_T-B_s}{T-s}$ at time $s$. The ratio of the two wealths is then the density of $B$ on $[0,t]$ with this knowledge against its density without it. Let $p(s,x)$ be the normal density with variance $s$. The ratio is $\frac{p(T-t,B_T-B_t)}{p(T,B_T)}$, and its logarithm is the $H$ above. The interest rate, the expected return and the volatility drop out.

The honest trader is ahead if $H\lt0$.

## Theorem

Put $f=\frac{t}{T}$ and $k(f)=\frac{-\log(1-f)}{\sqrt{f}}$. Let $a$ and $b$ be independent standard normal variables. Then

$$
P(H\lt0)=P\left(a^2-b^2\gt k(f)\right).
$$

Therefore:

1. For $t=fT$ with $f$ fixed, the probability is the same for every $T\gt0$. Every horizon does equally well.
2. The probability falls strictly as $f$ grows, and it is below $\frac{1}{2}$.
3. For a fixed $T$, an earlier $t$ is always better for the honest trader. No $t$ is best.
4. For a fixed $t$, a longer $T$ is always better. No $T$ is best.

## Proof

*The formula.* The variables

$$
x=\frac{B_t}{\sqrt{t}},\qquad y=\frac{B_T-B_t}{\sqrt{T-t}}
$$

are independent and standard normal, and $\frac{B_T}{\sqrt{T}}=\sqrt{f}x+\sqrt{1-f}y$. Also $\frac{T}{T-t}=\frac{1}{1-f}$. So

$$
2H=\left(\sqrt{f}x+\sqrt{1-f}y\right)^2-\log(1-f)-y^2,
$$

and $H\lt0$ is the same as

$$
f(y^2-x^2)-2\sqrt{f(1-f)}xy\gt-\log(1-f).
$$

$T$ has already disappeared, which gives (1). To find the law, choose the angle $q$ with $\cos2q=\sqrt{f}$ and $\sin2q=\sqrt{1-f}$, and turn the plane by it:

$$
b=x\cos q+y\sin q,\qquad a=-x\sin q+y\cos q.
$$

Then $a^2-b^2=(y^2-x^2)\cos2q-2xy\sin2q$. So the left side above is $\sqrt{f}(a^2-b^2)$. A turn of the plane does not change the law of two independent standard normal variables. Dividing by $\sqrt{f}$ gives the formula.

*The function* $k$ *rises strictly.* The logarithm is concave and $\log1=0$, so $\frac{-\log(1-f)}{f}$ does not fall when $f$ grows. It is positive. Since $k(f)$ is this number times $\sqrt{f}$, it rises strictly.

*The probability falls strictly in* $k$. The variable $a^2-b^2$ lies in every open interval with positive probability, since $(a,b)$ has a positive density in the whole plane. So $P(a^2-b^2\gt c)$ falls strictly when $c$ grows. By symmetry it is $\frac{1}{2}$ at $c=0$. As $k(f)\gt0$, the probability is below $\frac{1}{2}$. This gives (2). For (3) and (4) note that $f=\frac{t}{T}$ rises with $t$ and falls with $T$. For every $t$ in $(0,T)$ there is an earlier one, and for every $T$ a longer one. $\blacksquare$

## Some values

| $f$ | $0.05$ | $0.25$ | $0.5$ | $0.9$ |
|---|---|---|---|---|
| chance of the honest trader | $0.3801$ | $0.2820$ | $0.2078$ | $0.0798$ |

They were computed, for the horizons $0.1$, $1$, $10$ and $100$, from the definition of $H$ and from the formula of the theorem. The results are the same.

## The lower bound of the paper

The bound (Remark 4.2 and Section 5 of the paper) has a maximum in $T$ for each fixed $f$. For $f=\frac{1}{2}$ it is about $2.0\cdot10^{-5}$ at $T=1$, $2.6\cdot10^{-3}$ at $T=10$ and $5.0\cdot10^{-6}$ at $T=100$, while the probability is $0.2078$ at all three. The bound does not scale with $T$ because its proof splits the event at $B_t\gt1$ and $B_t\lt-1$, and the number $1$ is not in proportion to $\sqrt{T}$.
