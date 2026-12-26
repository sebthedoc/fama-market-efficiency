# When is the linear equilibrium of a commodity futures market unique?

Question of Goldstein and Yang, Commodity Financialization and Information Transmission, Journal of Finance 77(5), 2022, page 2627. Equation numbers with "article" are theirs. The file `Main.lean` proves the theorem.

## The market
All random terms are normal and independent unless said otherwise, and $\tau$ with an index is a precision (one over the variance).

- *Demand.* The spot price is $\tilde{v}=\tilde{\theta}+\tilde{\delta}+h\tilde{c}-h\tilde{p}$ (article, equation 14). Here $\tilde{\theta}$ can be forecast, $\tilde{\delta}$ cannot, $\tilde{c}$ is the known cost and $\tilde{p}$ the futures price.
- *Producers*, of mass $1$ and with risk aversion $\beta$, see a signal $\tilde{\theta}+\tilde{\varepsilon}_i$ and the price. They choose the output $x$ at the cost $cx+\frac{x^2}{2h}$ and a futures position $d$.
- *Speculators* know $\tilde{\theta}$. Let $\lambda_S$ be their mass divided by their risk aversion.
- *Hedgers* know $\tilde{\alpha}$ and the price. They choose a futures position and an amount in another investment with the return $\tilde{\alpha}+\tilde{\eta}$. The correlation of $\tilde{\eta}$ and $\tilde{\delta}$ is $\rho$, with $\rho^2\lt1$. Let $\lambda_H$ be their mass divided by their risk aversion.
- The noise traders in the futures market demand the random amount $\tilde{\xi}$, and the price is $\tilde{p}=B_0+B_c\tilde{c}+B_\theta\tilde{\theta}+B_\alpha\tilde{\alpha}+B_\xi\tilde{\xi}$.

Write $a=1-\rho^2$, $R=\rho\sqrt{\tau_\eta/\tau_\delta}$ and

$$c_0=\frac{359-35\sqrt{105}}{128}=0.0027869\ldots$$

*Theorem.* Let $\rho^2\lt1$. Every economy with this $\rho$ has exactly one linear equilibrium if and only if $a\ge c_0$. If $a\lt c_0$, some economy with this $\rho$ has at least three.

## Step 1. One equation
*Demands.* All traders weigh mean against variance. A producer's wealth depends on $x$, for a given sum $x+d$, only through $px-cx-\frac{x^2}{2h}$. So $x=h(p-c)$, and

$$x+d=\frac{E[\tilde{v}]-p}{\beta\,\text{Var}(\tilde{v})}.$$

The speculators together hold $\lambda_S\tau_\delta(\theta+hc-(h+1)p)$. For a hedger the best amount in the other investment follows from the futures position. Putting it in gives for all hedgers together

$$\lambda_H\frac{E[\tilde{v}]-p-R\alpha}{U+a/\tau_\delta},$$

where $U$ is the variance of $\tilde{\theta}$ given what a hedger knows.

*Beliefs.* Let $w=B_\theta\tilde{\theta}+B_\alpha\tilde{\alpha}+B_\xi\tilde{\xi}$ be what the price reveals. Suppose $B_\xi\ne0$, and put

$$m=\frac{B_\theta}{B_\xi},\qquad q=m^2\tau_\xi,\qquad\tau_p=\frac{B_\theta^2}{B_\alpha^2/\tau_\alpha+B_\xi^2/\tau_\xi},\qquad\Pi=\tau_\theta+\tau_\varepsilon+\tau_p.$$

For a producer $\tilde{\theta}$ has the variance $\frac{1}{\Pi}$, and its mean has the weight $\frac{\tau_\varepsilon}{\Pi}$ on the signal and a weight $\kappa_P$ on $w$ with $\kappa_PB_\theta=\frac{\tau_p}{\Pi}$. A hedger knows $\alpha$ and so sees $B_\theta\tilde{\theta}+B_\xi\tilde{\xi}$. The variance is $U=\frac{1}{\tau_\theta+q}$, and the mean has a weight $\kappa_H$ on $w-B_\alpha\alpha$ with $\kappa_HB_\theta=Q$, where

$$Q=\frac{q}{\tau_\theta+q},\qquad V=\frac{a}{\tau_\delta}+\frac{1}{\tau_\theta+q}.$$

*Clearing.* Let $b=\frac{1}{\beta(1/\Pi+1/\tau_\delta)}$, $g=\frac{\lambda_H}{V}$ and $S=(h+1)(b+\lambda_S\tau_\delta+g)+h$. The average of the signals over the producers is $\tilde{\theta}$. All demands and $\tilde{\xi}$ must sum to zero for all values of the random terms. So the weight of each term is zero. With $K=b\kappa_P+g\kappa_H-S$ this says

$$1+KB_\xi=0,\qquad\frac{b\tau_\varepsilon}{\Pi}+\lambda_S\tau_\delta+KB_\theta=0,\qquad-g(\kappa_HB_\alpha+R)+KB_\alpha=0,\qquad(1)$$

and one equation each for $B_c$ and $B_0$, in which these numbers have the factor $S$.

The first equation shows that $B_\xi=0$ is not possible and that $K=-\frac{1}{B_\xi}$. (With $B_\xi=0$ the weights $\kappa_P$ and $\kappa_H$ are still real numbers, and the first equation would say $1=0$.) The second gives $m=\frac{b\tau_\varepsilon}{\Pi}+\lambda_S\tau_\delta$, that is

$$m=\frac{\tau_\varepsilon}{\beta}\cdot\frac{\tau_\delta}{\tau_\theta+\tau_\varepsilon+\tau_p+\tau_\delta}+\lambda_S\tau_\delta.\qquad(2)$$

This is equation 26 of the article, and it shows $m\gt0$. In the third let $u=\frac{B_\alpha}{B_\theta}$, so $B_\alpha=umB_\xi$ and $\kappa_HB_\alpha=Qu$. It becomes $g(Qu+R)+um=0$, so

$$u=-\frac{R}{M},\qquad M=\frac{mV}{\lambda_H}+Q,\qquad\tau_p=\frac{1}{u^2/\tau_\alpha+1/q}.\qquad(3)$$

So $\tau_p$ is a function of $m$ alone, and (2) is one equation for $m\gt0$.

*Back.* Let $m\gt0$ solve (2) with (3). Then $\kappa_PB_\xi=\frac{\tau_p}{\Pi m}$ and $\kappa_HB_\xi=\frac{Q}{m}$, so the first equation in (1) says $SB_\xi=1+\frac{1}{m}\left(\frac{b\tau_p}{\Pi}+gQ\right)$. This gives one $B_\xi\gt0$, and then one $B_\theta=mB_\xi$, one $B_\alpha=uB_\theta$, one $B_c$ and one $B_0$. All equations hold. Hence linear equilibria and solutions $m\gt0$ of (2) correspond one to one.

## Step 2. A function decides
Let $T=\tau_\theta+\tau_\varepsilon+\tau_\delta$, $A=\frac{\tau_\varepsilon\tau_\delta}{\beta}$, $L=\lambda_S\tau_\delta$ and $H(m)=m(T+\tau_p(m))$. Then (2) says

$$F(m)=A,\qquad F(m)=(m-L)(T+\tau_p(m))=\left(1-\frac{L}{m}\right)H(m).\qquad(4)$$

Every solution has $m\gt L$. Since $F(L)=0$, $F(m)\ge(m-L)T$ and $F$ is continuous, there is always a solution.

- *If $H$ is strictly increasing, there is only one*, because $1-\frac{L}{m}$ is positive and increasing for $m\gt L$.
- *If $H(m_1)\gt H(m_2)$ for some $m_1\lt m_2$, some economies have three.* $H$ depends neither on $\beta$ nor on $\lambda_S$. Take $\lambda_S$ so small that $L\lt m_1$ and still $F(m_1)\gt F(m_2)$. Take $\beta$ so that $A$ lies strictly between $F(m_2)$, which is positive, and $F(m_1)$. Now $F$ is $0$ at $L$, above $A$ at $m_1$, below $A$ at $m_2$ and grows without bound. So there are three solutions: between $L$ and $m_1$, between $m_1$ and $m_2$, and beyond $m_2$.

## Step 3. If $a\ge c_0$, then $H$ is strictly increasing
If $\rho=0$, then $R=0$ and $\tau_p=q=m^2\tau_\xi$ is increasing, and so is $H$. Let $\rho\ne0$ and

$$X=\frac{\tau_\alpha}{u^2}=\frac{\tau_\alpha M^2}{R^2},\qquad\tau_p=\frac{Xq}{X+q}.$$

*The derivative.* We have $mq'=2q$. Define $E'$ by $mX'=-E'X$. Then

$$H'=T+\tau_p+m\tau_p'=T+\frac{Xq}{X+q}+\frac{Xq(2X-E'q)}{(X+q)^2}.$$

Multiplied by $(X+q)^2$ this is

$$(T+3q)X^2+Tq^2+Xq(2T+q-E'q).\qquad(5)$$

*A bound for $E'$.* Since $X$ is a constant times $M^2$, $E'=-\frac{2mM'}{M}$. In $M$ the term $Q$ is increasing in $m$. For the other term

$$m\left(\frac{mV}{\lambda_H}\right)'=\frac{mV}{\lambda_H}\left(1-\frac{2q}{(\tau_\theta+q)^2V}\right).$$

So $E'\le\max(E,0)$ with $E=\frac{4q}{(\tau_\theta+q)^2V}-2$.

*What has to be shown.* Let $N=\frac{q}{T}\gt0$ and $s=\sqrt{3N+1}\gt1$. Then

$$(T+3q)X^2+Tq^2\ge2Xq\sqrt{T(T+3q)}=2XqTs.$$

So (5) is positive if $2Ts+2T+q-E'q\gt0$, that is, if $(E'-1)N\lt2(1+s)$. This is clear if $E'\le1$. Otherwise $E'\le E$. Since $N=\frac{(s-1)(s+1)}{3}$, it is enough that $E-1\lt\frac{6}{s-1}$, that is

$$\frac{4q}{(\tau_\theta+q)^2V}\lt3+\frac{6}{s-1}=\frac{3(s+1)}{s-1}.\qquad(6)$$

Here $(\tau_\theta+q)^2V=(\tau_\theta+q)\left(1+a\frac{\tau_\theta+q}{\tau_\delta}\right)$. As $q\lt\tau_\theta+q$ and $\tau_\delta\lt T$, the left side of (6) is less than $\frac{4}{1+aN}$. And $\frac{4}{1+aN}\le\frac{3(s+1)}{s-1}$ says $4(s-1)\le3(s+1)+a(s+1)^2(s-1)$, that is

$$s-7\le a(s+1)^2(s-1).\qquad(7)$$

*The largest value.* Let $f(s)=\frac{s-7}{(s+1)^2(s-1)}$ for $s\gt1$. It is negative for $s\lt7$ and goes to zero for large $s$. Beyond $7$ its derivative is zero where

$$\frac{1}{s-7}=\frac{2}{s+1}+\frac{1}{s-1},\qquad\text{that is}\qquad s^2-11s+4=0.$$

The only such point is $s_0=\frac{11+\sqrt{105}}{2}$, about $10.62$, and $f(s_0)=c_0$. So if $a\ge c_0$, (7) holds for all $s\gt1$, $H'$ is positive everywhere, and by steps 1 and 2 there is exactly one linear equilibrium.

## Step 4. If $a\lt c_0$, then $H$ falls somewhere in some economy
Here $\rho\ne0$. Let $N=\frac{s_0^2-1}{3}$, $y_0=\sqrt{N}$ and $k=\frac{N}{s_0}\left(ay_0+\frac{1}{y_0}\right)^{-2}$. For $e\gt0$ take

$$\tau_\theta=\tau_\varepsilon=\tau_\eta=1,\qquad\tau_\delta=\tau_\xi=\frac{1}{e},\qquad\lambda_H=e^2,\qquad\tau_\alpha=k\rho^2e^2.$$

At $m=y$ we get $q=\frac{y^2}{e}$, and $M=\frac{M_e}{e}$ with

$$M_e=y\left(a+\frac{1}{e+y^2}\right)+\frac{ey^2}{e+y^2}.$$

Since $R^2=\rho^2e$, $X=\frac{kM_e^2}{e}$. With $T=2+\frac{1}{e}$

$$eH(y)=y\left(1+2e+\frac{kM_e^2y^2}{kM_e^2+y^2}\right).$$

As $e\to0$ this tends at every $y\gt0$ to

$$H_0(y)=y\left(1+\frac{X_0y^2}{X_0+y^2}\right),\qquad X_0=k\left(ay+\frac{1}{y}\right)^2.$$

*$H_0$ falls at $y_0$.* This is $H$ with $T=1$, $q=y^2$ and $X=X_0$, so $H_0'$ has the sign of (5) for these values, with

$$E'=-\frac{yX_0'}{X_0}=\frac{2(1-ay^2)}{1+ay^2}=\frac{4}{1+ay^2}-2.$$

At $y_0$ we have $q=N$ and $X_0=\frac{N}{s_0}$. For this value $(1+3q)X_0^2+q^2=2X_0qs_0$ exactly, so the sign is that of

$$2(1+s_0)-(E'-1)N.$$

By the same steps as in step 3, now with equalities, this is negative exactly if $\frac{4}{1+aN}\gt\frac{3(s_0+1)}{s_0-1}$, that is, if $s_0-7\gt a(s_0+1)^2(s_0-1)$, that is, if $a\lt f(s_0)=c_0$. This is the case.

So there are $y_1\lt y_2$ near $y_0$ with $H_0(y_1)\gt H_0(y_2)$. For $e$ small enough also $H(y_1)\gt H(y_2)$. By step 2 some economy with this $\rho$ has three solutions of (2), and by step 1 three linear equilibria. They have different $m=\frac{B_\theta}{B_\xi}$, so their prices are different. $\blacksquare$

## Remarks
*The article's condition.* It is $8\tau_\theta a\gt\tau_\delta$. It also gives uniqueness for some economies with $a\lt c_0$, when $\tau_\theta$ is large compared with $\tau_\delta$. Neither condition contains the other.

*The economies beyond the line* have extreme parameters: in step 4, $\tau_\delta$ and $\tau_\xi$ are large and $\tau_\alpha$ and $\lambda_H$ small. This explains why trials did not show them.

## Example
Let $\tau_\theta=\tau_\delta=\tau_\varepsilon=\tau_\eta=1$, $\beta=\frac{1}{3}$, $\tau_\xi=10^6$, $\tau_\alpha=\frac{1}{20000}$, $\lambda_S=10^{-6}$, $\lambda_H=10^{-8}$ and $\rho=1-10^{-8}$. In exact fractions $F(m)-A$ is negative at $m=\frac{1}{1000}$, positive at $\frac{1}{20}$, negative at $\frac{1}{2}$ and positive at $1$. The three solutions are

$$m=0.014800,\qquad m=0.213001,\qquad m=0.776869,$$

with $\tau_p=199.713$, $11.0845$ and $0.86166$. Someone who sees only the price is left with the standard deviation $\frac{1}{\sqrt{1+\tau_p}}$ of $\tilde{\theta}$, which is $0.071$, $0.288$ and $0.733$.
