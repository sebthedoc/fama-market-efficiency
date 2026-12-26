# When no equilibrium has a stationary distribution of positive wealth

Part 1 treats the model with one risky asset and Part 2 the model with two. Some constants in Lean are larger than here. In Part 1 $\theta^2$ is a squared Sharpe ratio. In Part 2 $\theta$ is noise trading, as in the paper.

# Part 1. One asset

The question comes from Wei Xiong, Convergence trading with wealth effects, Journal of Financial Economics 62(2), 2001, page 261. The files in the folder `XW`, and `KX/One.lean` for impatient traders, prove the theorems of this part.

## Setting

All of $\sigma_F,\sigma_y,\lambda,k,r$ are positive and $\rho\gt r$. Noise trading $y$ and the wealth $W$ of the convergence traders move by

$$dy=-\lambda ydt+\sigma_ydB_2,\qquad\frac{dW}{W}=(r-\rho+\theta^2)dt+n(s_1dB_1+s_2dB_2),$$

where $B_1$ (news) and $B_2$ (noise) are independent Brownian motions. The function $X(y,W)$ is the total position of the convergence traders, $n=\frac{X}{W}$, and

$$A=\frac{1}{1-kXX_W},\qquad E=(1-X_y)A,\qquad s_1=\sigma_FA,\qquad s_2=-k\sigma_yE,\qquad S=s_1^2+s_2^2,\qquad\theta^2=n^2S.$$

Here $\theta^2$ is the squared Sharpe ratio of the asset. Let $L$ be the generator of $(y,W)$: for a smooth function $f$, $Lf$ is the drift of $f(y,W)$. An equilibrium is a twice continuously differentiable $X$ on $W\gt0$ that solves equation (C.4) of the article, with $A\gt0$, and

- (a) $X\to0$ for $W\to0$ and $X\to y$ for $W\to\infty$, both uniformly for bounded $y$,
- (b) $|X(y,W)|\le C(1+y^2)^m$ for some numbers $C$ and $m$.

*This follows from the conditions of the article.* The article has the limits in (a) for each $y$, says that $0\le X_y\le1$, and needs that $A$ is finite. From $0\le X_y\le1$ we get $|X(y,W)|\le|y|+|X(0,W)|$, and $X(0,W)$ is bounded, since it is continuous with the limit $0$ at both ends. This is (b). The functions $X(\cdot,W)$ also change by at most $|y-y'|$ between $y$ and $y'$, so limits for each $y$ are uniform for bounded $y$. Last, $1-kXX_W$ is continuous and never $0$, so it has one sign. If it were negative, $\frac{k}{2}X(0,W)^2-W$ would increase in $W$, and $X(0,W)$ could not go to $0$ for $W\to\infty$. So $A\gt0$.

A *stationary distribution of positive wealth* is a probability measure $\pi$ on $W\gt0$ with $\int Lfd\pi=0$ for every twice continuously differentiable $f$ that is zero outside a compact part of $\lbrace W\gt0\rbrace$. By the formula of Itô every law of a stationary solution with $W\gt0$ has this property.

*The idea.* The logarithm of wealth has the drift $r-\rho+\frac{1}{2}\theta^2$. If wealth is stationary, $\theta^2$ must be $2(\rho-r)$ on average. We show that the average of $\frac{1}{2}\theta^2$ is at most a number $C_1$ that does not contain $\rho$ and goes to $0$ with $\sigma_y$.

*Theorem.* Put

$$c^2=\frac{\sigma_y^2}{4r},\qquad a_0=\frac{k(\lambda+r)}{\sigma_F^2},\qquad N=2a_0^2,\qquad b^2=\sigma_F^2+k^2\sigma_y^2,\qquad q=\frac{(\lambda+r)^2}{2r},\qquad K=2Nk^2,$$

$$q_4=K(q+4\lambda),\qquad q_2=Nb^2+K(2c^2q+28\sigma_y^2+4\lambda c^2),\qquad q_0=2c^2Nb^2+22K\sigma_y^2c^2,$$

$$M_2=\frac{q_4}{4\lambda},\qquad M_1=\frac{q_2+6\sigma_y^2M_2}{2\lambda},\qquad C_1=q_0+\sigma_y^2M_1.$$

If $\rho-r\gt C_1$, no equilibrium has a stationary distribution of positive wealth.

*What follows.* For $\sigma_F=\lambda=k=r=1$ and $\sigma_y=\frac{1}{20}$ the formula gives $C_1\lt0.023$, so $\rho=2$ is covered. If all but $\sigma_y$ is fixed, $C_1\to0$ for $\sigma_y\to0$. This is the statement on little noise trading. As $C_1$ does not contain $\rho$, every large enough $\rho$ is covered. This is the statement on impatient traders. In Lean this last statement is proved by the way of Part 2, in `KX/One.lean`.

## Step 1. Two equations

Write $V=(V_1,V_2)$ for the loadings of $X$ on the two Brownian motions: $V_1=X_WXs_1$ and $V_2=\sigma_yX_y+X_WXs_2$. From $kXX_WA=A-1$ we get

$$s_1=\sigma_F+kV_1,\qquad s_2=-k\sigma_y+kV_2.\tag{1}$$

Equation (C.4) reads

$$0=k\lambda y(1-X_y)+k(r-\rho)WX_W+rk(y-X)+\frac{k\sigma_y^2}{2}X_{yy}+\frac{k}{2}X^2SX_{WW}+k\sigma_yXs_2X_{yW}-\frac{nS}{A}.$$

Compare this with $kLX$, which has the terms $-k\lambda yX_y$, $kW(r-\rho+\theta^2)X_W$ and the same second-order terms. As $kW\theta^2X_W=nS\cdot kXX_W=nS(1-\frac{1}{A})$, we get

$$LX=-(\lambda+r)y+rX+\frac{nS}{k}.\tag{2}$$

The product rule with $L\frac{1}{W}=\frac{\rho-r}{W}$ and (1) gives

$$Ln=\rho n+\frac{1}{W}\left(\frac{nA}{k}\left(\sigma_F^2+k^2\sigma_y^2(1-X_y)\right)-(\lambda+r)y\right).\tag{3}$$

If $X$ solves (C.4), so does $-X(-y,W)$. So every upper bound below gives a lower bound too.

## Step 2. $|X|\le|y|+c$

Let $c'$ be a little larger than $c$, and let $\varphi(y)=y+c'$ for $y\ge0$, $\varphi(y)=\frac{(y+2c')^2}{4c'}$ for $-2c'\le y\le0$ and $\varphi(y)=0$ for $y\le-2c'$. This function has a continuous derivative, and $\varphi\gt y$. Suppose $X\gt\varphi$ somewhere. For $0\lt\kappa\lt\frac{\lambda}{\sigma_y^2}$ and small $\delta\gt0$ the function $g=X-\varphi-\delta e^{\kappa y^2}$ is still positive somewhere. By (b) this happens only for bounded $y$, and by (a) only for $W$ in a compact part of $(0,\infty)$. So $g$ has a positive maximum, and there $Lg\le0$. (Where $\varphi''$ jumps, take either one-sided value.)

At this point $X\gt\varphi\ge0$, so $nS\gt0$, and (2) gives

$$Lg\ge r\varphi-(\lambda+r)y+\lambda y\varphi'-\frac{\sigma_y^2}{2}\varphi''-\delta Le^{\kappa y^2}.$$

The last function $Le^{\kappa y^2}$ is bounded above, by the choice of $\kappa$. For the rest there are three cases.

- $y\ge0$: the first three terms add up to $rc'$.
- $-2c'\le y\le0$ with $u=-y$: they add up to $rc'+\frac{ru^2}{4c'}+\frac{\lambda u^2}{2c'}\ge rc'$.
- $y\le-2c'$: they add up to $(\lambda+r)|y|\ge2rc'$.

The term with $\varphi''$ is at most $\frac{\sigma_y^2}{4c'}$, and this is less than $rc'$, because $4rc'^2\gt\sigma_y^2$. So $Lg\gt0$ for small $\delta$, a contradiction. Hence $X\le\varphi\le|y|+c'$, and $c'\to c$ gives the claim.

## Step 3. $|n|\le a_0(\sqrt{y^2+c^2}+c)$

Let $a\gt a_0$ and $\psi(y)=a(\sqrt{y^2+c^2}+c)$. Then $\psi\ge2ac$, $|\psi'|\le a$, $0\le y\psi'\le\psi$ and $\psi''\le\frac{a}{c}$.

*For $W\ge\frac{1}{a}$* Step 2 gives $n\le a(|y|+c)\le\psi$.

*For $W\lt\frac{1}{a}$* let $1\lt\ell\lt2$, $h=(\frac{\sigma_y^2}{r}+y^2)^{\frac{\ell}{2}}$, $\varepsilon\gt0$ and $g=n-\psi-\frac{\varepsilon h}{W}$. Suppose $g\gt0$ somewhere. Where $g\gt0$ we have $X\gt W\psi+\varepsilon h$. As $X\le|y|+c$ and $h$ grows faster than $|y|$, $y$ is bounded there. As $X\to0$ for $W\to0$ and $h$ has a positive lower bound, $W$ is bounded away from $0$. So $g$ has a positive maximum with $W\lt\frac{1}{a}$, and there $Lg\le0$.

At this point the first derivatives of $g$ are zero. Put $t=\varepsilon h'$ and $w=W\psi'$. Then $X_y=w+t$ and $X_W=n-\frac{\varepsilon h}{W}\gt0$, so $A\gt1$. With (3), and with $\rho n\ge\rho\psi+\frac{\rho\varepsilon h}{W}$,

$$Lg\ge\left(\rho\psi-\frac{\sigma_y^2}{2}\psi''\right)+\frac{\varepsilon}{W}\left(rh-\frac{\sigma_y^2}{2}h''\right)+\lambda y\psi'+\frac{\varepsilon\lambda yh'}{W}+\frac{1}{W}\left(\frac{nA}{k}\left(\sigma_F^2+k^2\sigma_y^2M\right)-(\lambda+r)y\right)$$

with $M=(1-t)(1-t-w)$.

- The first bracket is positive: $\rho\psi\ge2\rho ac$ and $2\rho c^2\gt2rc^2=\frac{\sigma_y^2}{2}$.
- The second is not negative: $h''\le\frac{\ell r}{\sigma_y^2}h$ and $\ell\lt2$.
- $y\psi'\ge0$ and $yh'\ge0$.
- The last bracket is not negative if the numbers are chosen well. If $y\le0$, then $t,w\le0$, so $M\gt0$ and the bracket is positive. Let $y\gt0$. If $t+w\le1$ or $t\ge1$, then $M\ge0$. In the other case $M\ge-(t+w-1)$. From $W\psi\ge yw$ and $\varepsilon h\ge\frac{yt}{\ell}$ we have $yw+\frac{yt}{\ell}\le X\le y+c$, so $t+w\le\ell(1+\frac{c}{y})$. This is close to $1$ if $\ell$ is close to $1$ and $y$ is at least a large number $Y$. For $y\lt Y$ we have $w\le1$, so $t+w-1\le t$, and this is small if $\varepsilon$ is small. So for every $\eta\gt0$ we can choose first $\ell$, then $Y$ and then a bound for $\varepsilon$ such that $M\ge-\eta$. As $n\gt\psi\ge ay$ and $A\gt1$, the bracket is at least $y(\frac{a}{k}(\sigma_F^2-\eta k^2\sigma_y^2)-(\lambda+r))$. This is positive for small $\eta$, because $a\gt a_0$.

So $Lg\gt0$, a contradiction. Hence $n\le\psi+\frac{\varepsilon h}{W}$ for all small $\varepsilon$, so $n\le\psi$, and $a\to a_0$ gives the claim.

## Step 4. One inequality at every point

Write $z=y^2+2c^2$ and $|V|^2=V_1^2+V_2^2$. Steps 2 and 3 give

$$X^2\le2y^2+2c^2,\qquad n^2\le Nz.$$

By (1), $S\le2b^2+2k^2|V|^2$, so

$$\frac{1}{2}\theta^2\le Nz(b^2+k^2|V|^2).\tag{4}$$

To control $|V|^2$ look at $X^2z$. The product rule gives

$$L(X^2z)=z(2X\cdot LX+|V|^2)+X^2(\sigma_y^2-2\lambda y^2)+4Xy\sigma_yV_2.$$

By (2) and $X\cdot nS\ge0$ we have $2X\cdot LX\ge2rX^2-2(\lambda+r)yX\ge-qy^2$. As $y^2\le z$, $4Xy\sigma_yV_2\ge-\frac{1}{2}zV_2^2-8\sigma_y^2X^2$. So

$$-L(X^2z)\le-\frac{1}{2}z|V|^2+qy^2z+X^2(2\lambda y^2+8\sigma_y^2).$$

Let $P(y)=(2y^2+2c^2)(y^2+2c^2)$ and

$$\Phi=K(P-X^2z)+M_1y^2+M_2y^4.$$

Then $\Phi\ge0$. In $\frac{1}{2}\theta^2+L\Phi$ the term $-\frac{K}{2}z|V|^2$ cancels the term $Nk^2z|V|^2$ of (4). With $X^2\le2y^2+2c^2$ and $LP\le12\sigma_y^2y^2+6c^2\sigma_y^2$ what is left is at most

$$q_4y^4+q_2y^2+q_0+L(M_1y^2+M_2y^4).$$

As $Ly^4=-4\lambda y^4+6\sigma_y^2y^2$ and $Ly^2=-2\lambda y^2+\sigma_y^2$, the choice of $M_2$ and $M_1$ makes all powers of $y$ cancel, and

$$\frac{1}{2}\theta^2+L\Phi\le q_0+\sigma_y^2M_1=C_1\qquad\text{wherever }W\gt0.\tag{5}$$

## Step 5. The end of the proof

Put $\Delta=\rho-r$. For $d\gt0$ and $x=\frac{W}{W+d}$

$$L\log(W+d)=x(\theta^2-\Delta)-\frac{1}{2}x^2\theta^2\le\frac{1}{2}\theta^2-\Delta x,$$

and in the same way $L(2\log(1+W)-\log W)\le\frac{1}{2}\theta^2+\Delta$. For $\varepsilon,d\gt0$ let

$$U=2\log(1+W)-\log W+\Phi+y^2,\qquad Z=\varepsilon U+\Phi+\log(W+d).$$

By (5)

$$LZ\le F:=\varepsilon(\Delta+C_1+\sigma_y^2)+C_1-\Delta\frac{W}{W+d}.$$

*The set where $Z\le M$ lies in a compact part of $\lbrace W\gt0\rbrace$, for every $M$.* There $U$ is bounded, since $\Phi\ge0$ and $\log(W+d)\ge\log d$. All three parts of $U$ are nonnegative, and $2\log(1+W)-\log W\ge|\log W|$. So $y$ and $\log W$ are bounded.

*The average of $F$ is not negative.* Let $g_j$ be twice continuously differentiable with $g_j'=1$ up to $j$, $g_j'=0$ from $j+1$ on, $0\le g_j'\le1$ and $g_j''\le0$. Then $f=g_j(Z)-g_j(j+1)$ is zero outside a compact part of $\lbrace W\gt0\rbrace$, and $Lf\le g_j'(Z)LZ\le g_j'(Z)F$. So $0=\int Lfd\pi\le\int g_j'(Z)Fd\pi$. As $F$ is bounded and $g_j'(Z)\to1$ for $j\to\infty$, we get $\int Fd\pi\ge0$.

Let $\varepsilon\to0$ and then $d\to0$. As $W\gt0$, the average of $\frac{W}{W+d}$ goes to $1$. So $0\le C_1-\Delta$, that is $\rho-r\le C_1$. If $\rho-r\gt C_1$, there is no such $\pi$. $\blacksquare$

*Remark.* The same argument without the term $\Delta x$ shows that the average of $\frac{1}{2}\theta^2$ is at most $C_1$ under every stationary distribution of positive wealth. In the example this is less than $0.023$, while wealth needs $\rho-r=1$.

# Part 2. Two assets

The question is the same in Albert S. Kyle and Wei Xiong, Contagion as a wealth effect, Journal of Finance 56(4), 2001, page 1415. The files in the folder `KX` prove the theorems of this part.

## Setting

Noise trading $\theta$ in asset A has the mean $\bar{\theta}$ and asset B has the fixed supply $b=\bar{\theta}_B$. Both are real numbers. The numbers $\sigma_F,\sigma,\lambda,k_A,k_B,r$ are positive and $\rho\gt r$. Put $y=\theta-\bar{\theta}$. There are three independent Brownian motions: the news on A, the news on B and the noise. We write loadings on them as vectors with three parts, and $e=(0,0,1)$. Sums over $i$ are over the two assets A and B.

The positions of the convergence traders are $X_A(\theta,W)$ and $X_B(\theta,W)$, and $V_i$ is the vector of loadings of $X_i$. The market clears when long-term investors hold the rest, so the price of A differs from its value by $-k_A(\theta-X_A)$ and that of B by $-k_B(b-X_B)$. The loadings of the two returns are therefore

$$s_i=\beta_i+k_iV_i,\qquad\beta_A=(\sigma_F,0,-k_A\sigma),\qquad\beta_B=(0,\sigma_F,0).$$

Let

$$\eta=\frac{X_As_A+X_Bs_B}{W},\qquad dy=-\lambda ydt+\sigma dZ_3,\qquad\frac{dW}{W}=(r-\rho+|\eta|^2)dt+\eta\cdot dZ .$$

The number $|\eta|$ is the Sharpe ratio of the traders' portfolio. Let $L$ be the generator of $(\theta,W)$. The equations (C4) and (C5) of the paper say that the portfolio is the best one for logarithmic utility. They determine it, because the two returns are never perfectly correlated: the determinant of the loadings of $s_A$ and $s_B$ on the two kinds of news is $\sigma_F^2A\gt0$, with $A$ as below. In them the expected gain $\mu_i$ of asset $i$ is $s_i\cdot\eta$. The gain comes from the movement of the price gap, $\mu_i=k_iLX_i+k_i(f_i-rX_i)$, with

$$f_A=(\lambda+r)y+r\bar{\theta},\qquad f_B=rb .$$

So

$$LX_i=rX_i-f_i+\frac{s_i\cdot\eta}{k_i}.\tag{6}$$

Let

$$H=\frac{1}{2}\left(k_AX_A^2+k_BX_B^2\right),\qquad R=\sqrt{2H},\qquad A=\frac{1}{1-H_W} .$$

Here $A$ is the amplification factor of the paper, since $k_AX_A\partial_WX_A+k_BX_B\partial_WX_B=H_W$. An equilibrium is a pair of twice continuously differentiable functions on $W\gt0$ that solves (C4) and (C5), in one of two classes.

- *First class.* The factor $A$ is finite and at least $1$. For each $\theta$, $X_A$ and $X_B$ go to $0$ for $W\to0$, and to $\theta$ and $b$ for $W\to\infty$.
- *Second class.* The factor $A$ is finite and positive. The same limits hold uniformly for bounded $\theta$, and $|X_A|+|X_B|\le C(1+\theta^2)^n$ for some numbers $C$ and $n$.

A stationary distribution of positive wealth is defined as in Part 1.

*Theorem.* There is a number $C_1$ that does not contain $\rho$, given in Step 9, such that no equilibrium of either class has a stationary distribution of positive wealth if $\rho-r\gt C_1$.

*Example.* For $\sigma_F=\lambda=k_A=k_B=r=1$, $\sigma=\frac{1}{20}$, $\bar{\theta}=0$ and $b=\frac{1}{10}$ the choice $m=\frac{1}{400}$ in Step 8 gives $C_1\lt0.27$ in the first class and $C_1\lt0.3$ in the second. So $\rho=2$ is covered.

## Step 6. One equation for both assets

In Part 1 each bound of $X$ used that the last term of (2) has the sign of $X$. Here $X_A\mu_A$ alone has no sign, since it contains the slope of $X_B$. The sum $X_A\mu_A+X_B\mu_B=W|\eta|^2$ is never negative, so we work with $H$. The product rule and (6) give

$$LH=rR^2-\sum k_iX_if_i+W|\eta|^2+\frac{1}{2}v,\qquad v=k_A|V_A|^2+k_B|V_B|^2.\tag{7}$$

By the inequality of Cauchy the sum is at most $RS$, where

$$S^2=k_Af_A^2+k_Bf_B^2\le t_2y^2+t_0,\qquad t_2=2k_A(\lambda+r)^2,\qquad t_0=2k_Ar^2\bar{\theta}^2+k_Br^2b^2 .$$

## Step 7. A bound for H

There are numbers $\alpha\gt0$ and $c\ge0$, free of $\rho$, with $H\le\varphi:=\alpha y^2+c$ everywhere.

*First class.* As $A\ge1$ is finite, $0\le H_W\lt1$. So $H$ does not fall in $W$, and it is at most its limit $\frac{1}{2}(k_A\theta^2+k_Bb^2)$ for $W\to\infty$. This is at most $\varphi$ with $\alpha=k_A$ and $c=k_A\bar{\theta}^2+\frac{1}{2}k_Bb^2$. Also $H\to0$ for $W\to0$ uniformly for bounded $\theta$, by the theorem of Dini, because continuous functions fall to $0$ there.

*Second class.* Let

$$\alpha=\frac{k_A(\lambda+r)^2}{r(r+2\lambda)},\qquad c\gt k_A\bar{\theta}^2+\frac{1}{2}k_Bb^2+\frac{\alpha\sigma^2}{r}.$$

Then $\alpha\ge k_A$. Suppose $H\gt\varphi$ somewhere. For a large $m$ and small $\delta\gt0$ the function $g=H-\varphi-\delta(1+y^2)^m$ is still positive somewhere. By the bound on growth this happens only for bounded $y$. By the limits it happens only for $W$ in a compact part of $(0,\infty)$, because the limit of $H$ for $W\to\infty$ is at most $k_Ay^2+k_A\bar{\theta}^2+\frac{1}{2}k_Bb^2$ and lies below $\varphi$. So $g$ has a positive maximum, and there $Lg\le0$. But $RS\le\frac{1}{2}rR^2+\frac{1}{2r}S^2$ and $R^2=2H\gt2\varphi$, so (7) gives

$$Lg\ge r\varphi-\frac{t_2y^2+t_0}{2r}+2\lambda\alpha y^2-\alpha\sigma^2-\delta L(1+y^2)^m .$$

The factor of $y^2$ is $\alpha(r+2\lambda)-\frac{t_2}{2r}=0$. The constant $rc-\frac{t_0}{2r}-\alpha\sigma^2$ is positive by the choice of $c$. The function $L(1+y^2)^m$ is bounded above. So $Lg\gt0$ for small $\delta$, a contradiction.

From here on only the bound $H\le\varphi$, the limit of $H$ for $W\to0$ and $0\lt A\lt\infty$ are used.

## Step 8. A bound for R/W

Let $\gamma=\frac{\sigma_F^2}{\max(k_A,k_B)}$ and $\Psi(y)=a\sqrt{y^2+m}$, with

$$m\ge\frac{\sigma^2}{2r},\qquad a^2\ge\frac{4t_2}{\gamma^2},\qquad a^2\ge\frac{4t_0}{\gamma^2m},\qquad a^2\ge\frac{2\sigma^2}{27\gamma m^2}.$$

These numbers do not contain $\rho$, and they give

- (i) $\frac{\gamma}{2}\Psi\ge S$,
- (ii) $\sigma^2\Psi'^2\le2\gamma\Psi^4$, because $\frac{\Psi'^2}{\Psi^4}=\frac{y^2}{a^2(y^2+m)^3}\le\frac{4}{27a^2m^2}$,
- (iii) $L\Psi\le r\Psi$, because $y\Psi'\ge0$ and $\Psi''\le\frac{a}{\sqrt m}$.

We show $R\le W\Psi$. Let $h=\kappa^2+y^2$ with $\kappa^2\gt\frac{\sigma^2}{r}$, so that $Lh\lt rh$, and let $\varepsilon\gt0$. Put

$$G=R-W\Psi-\varepsilon h,\qquad g=\frac{G}{W}.$$

Suppose $g\gt0$ somewhere. Where $g\gt0$ we have $R\gt W\Psi+\varepsilon h$. By Step 7, $R$ grows at most like $|y|$, so $y$ is bounded there. Then $W$ is bounded, and as $R\to0$ for $W\to0$, $W$ stays away from $0$. So $g$ has a positive maximum. There $R\gt0$, so $R$ is twice continuously differentiable near it, and $Lg\le0$. At this point put

$$R'=R-\varepsilon h=G+W\Psi,\qquad Q=W-RR',\qquad D=\sigma(W\Psi'+\varepsilon h'),\qquad Z=X_A\beta_A+X_B\beta_B .$$

*First derivatives.* They are zero for $g$. So the loadings of $G$ are $G\eta$, and those of $R$ are $R'\eta+De$. The derivative in $W$ gives $R_W=\frac{R'}{W}$, so $\frac{1}{A}=1-RR_W=\frac{Q}{W}$. Hence $Q\gt0$. As $\sum k_iX_iV_i$ are the loadings of $H=\frac{1}{2}R^2$, we get $W\eta=Z+R(R'\eta+De)$, that is

$$Q\eta=Z+RDe.\tag{8}$$

*Second derivatives.* By the inequality of Cauchy the squared length of the loadings of $R$ is at most $v$, so (7) gives $LR\ge rR-S+\frac{W}{R}|\eta|^2$. With $L\frac{1}{W}=\frac{\rho-r}{W}$ the product rule gives

$$WLg\ge(\rho-r)R'+rR-S+\frac{Q}{R}|\eta|^2-W\sigma\Psi'\eta_3-WL\Psi-\varepsilon Lh .$$

By (8) the two terms with $\eta$ are, with $T=Z_3+RD$ and $\eta_3=\frac{T}{Q}$,

$$\frac{\sigma_F^2(X_A^2+X_B^2)+T^2-RW\sigma\Psi'T}{RQ}\ge\frac{1}{Q}\left(\gamma R-\frac{R}{4}(W\sigma\Psi')^2\right),$$

because $X_A^2+X_B^2\ge\frac{R^2}{\max(k_A,k_B)}$. Both $R$ and $R'$ are larger than $W\Psi$, so $W^2\Psi^2\lt RR'\lt W$ and $W\Psi^2\lt1$. With (ii) we get $\frac{1}{4}(W\sigma\Psi')^2\le\frac{\sigma^2\Psi'^2}{4\Psi^4}\le\frac{\gamma}{2}$. As $Q\le W$ and $R\gt W\Psi$, the two terms are at least $\frac{\gamma R}{2W}\ge\frac{\gamma}{2}\Psi\ge S$ by (i). So

$$WLg\ge(\rho-r)R'+rR-WL\Psi-\varepsilon Lh\gt W(r\Psi-L\Psi)+\varepsilon(rh-Lh)\gt0 .$$

This is a contradiction. So $R\le W\Psi+\varepsilon h$ for every $\varepsilon\gt0$, and $R\le W\Psi$.

## Step 9. One inequality at every point, and the end

Let $w=y^2+m$, so $R^2\le a^2wW^2$, and

$$B_0=\frac{\sigma_F^2}{k_A}+\frac{\sigma_F^2}{k_B}+k_A\sigma^2,\qquad K=4a^2 .$$

By the inequality of Cauchy, $W^2|\eta|^2\le R^2\sum\frac{|s_i|^2}{k_i}$, and $|s_i|^2\le2|\beta_i|^2+2k_i^2|V_i|^2$. So

$$\frac{1}{2}|\eta|^2\le a^2w(B_0+v).$$

The product rule for $Hw$ and (7), with $rR^2-RS\ge-\frac{S^2}{4r}$ and

$$2y\sigma\sum k_iX_iV_{i,3}\ge-2|y|\sigma R\sqrt v\ge-\frac{1}{4}wv-8\sigma^2H,$$

give

$$L(Hw)\ge\frac{1}{4}wv-\frac{wS^2}{4r}-H(2\lambda y^2+8\sigma^2).$$

Let $\Phi=K(\varphi-H)w+M_1y^2+M_2y^4$. By Step 7, $\Phi\ge0$. In $\frac{1}{2}|\eta|^2+L\Phi$ the terms with $v$ cancel. With $H\le\varphi$ and $L(\varphi w)\le6\alpha\sigma^2y^2+\sigma^2(\alpha m+c)$ what is left is at most $q_4y^4+q_2y^2+q_0+L(M_1y^2+M_2y^4)$, where

$$q_4=K\left(\frac{t_2}{4r}+2\lambda\alpha\right),\qquad q_2=a^2B_0+K\left(\frac{t_0+t_2m}{4r}+2\lambda c+14\sigma^2\alpha\right),$$

$$q_0=a^2B_0m+K\left(\frac{t_0m}{4r}+8\sigma^2c+\sigma^2(\alpha m+c)\right).$$

As in Step 4, the choice

$$M_2=\frac{q_4}{4\lambda},\qquad M_1=\frac{q_2+6\sigma^2M_2}{2\lambda},\qquad C_1=q_0+\sigma^2M_1$$

makes all powers of $y$ cancel:

$$\frac{1}{2}|\eta|^2+L\Phi\le C_1\qquad\text{wherever }W\gt0 .$$

The number $\rho$ does not occur in $C_1$. Step 5 used only this inequality, $\Phi\ge0$, the form of $\frac{dW}{W}$ and $Ly^2\le\sigma^2$. All of them hold here, with $|\eta|^2$ for $\theta^2$. So a stationary distribution of positive wealth requires $\rho-r\le C_1$. $\blacksquare$

## One asset again

If $X$ solves the equation of Part 1, the pair $(X,0)$ with $b=0$ and $k_A=k_B=k$ solves the equations of this part. In Lean this is how the statement on impatient traders with one asset is proved for all positive parameters (`KX/One.lean`). On paper the same holds for any mean of noise trading.

## The numbers of the paper

For the numbers in (44) of Kyle and Xiong the theorem says nothing: there $\rho-r=0.02$, and the smallest $C_1$ we found is about $13000$. The constant is far from sharp.
