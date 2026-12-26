# The equations of Kondor and Vayanos have only one solution

The question comes from Kondor and Vayanos, Liquidity Risk and the Dynamics of Arbitrage Capital, Journal of Finance 74 (2019), page 18 of the authors' version of 27 February 2019. The files in the folder `KV` of problem 121 (existence with long-lived hedgers) prove both theorems below in Lean.

## The equations and the theorems

Let $r\gt0$, $\rho\gt r$, $\alpha\gt0$, $\gamma\gt0$, $S=u^\top\Sigma u\gt0$, and let $m=u^\top\bar{D}$ and $\bar{\rho}$ be real numbers. Write

$$d=\rho-r,\qquad z=\frac{\alpha^2S}{2d},\qquad A(w)=\frac{\gamma}{w}-\frac{q'(w)}{q(w)}.$$

With *long-lived hedgers* the unknowns are $q$ and $F$, and the equations of the paper are

$$1=\frac{q^{-1/\gamma}-r}{d}Aw-\frac{z(A'+A^2)}{(\alpha+A-F')^2},\tag{26}$$

$$1=\frac{rF-r\log r-\alpha m+\rho-\bar{\rho}}{d}+\frac{q^{-1/\gamma}-r}{d}F'w-\frac{z(F''-A(2\alpha+A-2F'))}{(\alpha+A-F')^2}.\tag{27}$$

A solution is a pair of twice continuously differentiable functions on $(0,\infty)$ with $q\gt0$ and $\alpha+A-F'\ne0$ everywhere, such that $A(w)w$ has a positive limit at $0$, $q$ has a positive finite limit at $\infty$ and $F$ has finite limits at both ends.

With *short-lived hedgers* the unknown is $q$ alone. The equation is (26) with $F=0$, and the conditions are those on $q$ and $A$.

*Theorem 1 (long-lived hedgers).* For all parameters there is at most one solution $(q,F)$.

*Theorem 2 (short-lived hedgers).* For all parameters there is at most one solution $q$.

A solution exists in both cases. For short-lived hedgers this is Theorem 1 of Kondor and Vayanos. For long-lived hedgers it is proved under problem 121 on the page of solved problems. We do not assume that $A$ is positive or monotone.

The plan is to pass from $w$ to a better variable $y$ (Section 2), to show that two solutions come together at both ends (Sections 4, 5 and 6), and to look at the point where they differ most. The work is at the ends.

## 1. $A$ is positive

Suppose $A(w_0)=0$. Then (26) at $w_0$ reads $1=-zA'(w_0)/(\alpha-F'(w_0))^2$, and the denominator is not zero. So

$$A'(w_0)=-\frac{(\alpha-F'(w_0))^2}{z}\lt0$$

(with $F'=0$ for short-lived hedgers). At every zero $A$ therefore crosses from plus to minus, so there is at most one zero. Near $0$ we have $A\gt0$, because $A(w)w$ has a positive limit. If $A$ had a zero $w_0$, then $A\lt0$ on $(w_0,\infty)$ and $(\log q)'=\frac{\gamma}{w}-A\gt\frac{\gamma}{w}$ there. Then $q(w)\ge q(w_1)(w/w_1)^\gamma$ for $w\gt w_1\gt w_0$, and $q\to\infty$. But $q$ has a finite limit. Hence $A\gt0$ on $(0,\infty)$.

## 2. The variable $y$

Let $y(w)=\log q(w)-\gamma\log w$. Then $y'=-A\lt0$. As $w\to\infty$, $q$ has a positive finite limit, so $y\to-\infty$. As $w\to0$, $Aw$ has a positive limit, so $y\to+\infty$. So $y$ maps $(0,\infty)$ onto $\mathbb{R}$, decreasing, and has an inverse $w(y)$, twice continuously differentiable, with

$$w'=-\frac{1}{A}\lt0,\qquad w(-\infty)=\infty,\qquad w(+\infty)=0,\qquad q^{-1/\gamma}w=E(y),\quad E(y)=e^{-y/\gamma}.$$

From here on a dash is a derivative in $y$, unless the function is $q$, $F$ or $A$.

*Long-lived hedgers.* Put $X(y)=w-\frac{F(w)+y}{\alpha}$ and $P=-X'$. Then

$$P=\frac{\alpha+A-F'}{\alpha A}.$$

The numerator is continuous and never zero, so it has one sign. If it were negative, then $F'\gt\alpha+A\gt\alpha$ and $F\to\infty$, against its finite limit. So $P\gt0$. Put $b=\frac{S}{2P^2}$. Since $w''=-A'/A^3$ and $b=\frac{zdA^2}{(\alpha+A-F')^2}$, equation (26) times $\frac{d}{A}$ is (W), and (27) together with (W) gives (X):

$$b(w''+w')+dw'-rw+E=0,\tag{W}$$

$$b(X''-X')+dX'-rX+C=0,\qquad C(y)=E-\frac{r}{\alpha}y+c_0,\tag{X}$$

with a constant $c_0$ that depends on the parameters only.

*Short-lived hedgers.* Put $P=\frac{\alpha+A}{\alpha A}=\frac{1}{\alpha}-w'$, so $P\gt\frac{1}{\alpha}$. Then (26) is again (W), with $b=\frac{S}{2P^2}$.

Conversely $w(y)$ gives back $q=e^{y(w)}w^\gamma$, and with $X$ also $F=\alpha(w-X)-y$. So for Theorem 1 it is enough that $X$ and $w$ are unique, and for Theorem 2 that $w$ is.

In both cases let

$$Q=r+\frac{d}{\gamma},\qquad P_0(y)=\frac{E(y)}{\gamma Q}+\frac{1}{\alpha},\qquad \sigma=\frac{S}{2P}\gt0.$$

Note that $P_0\to\infty$ at $-\infty$ and $b=\frac{2\sigma^2}{S}$.

## 3. Two lemmas for the left end

"Far left" means on some half-line $(-\infty,Y]$.

*Lemma 1.* Let $Z$ be twice continuously differentiable, let $\varepsilon\gt0$, and suppose that far left $Z''\gt0$ at every point with $Z'=0$ and $Z\ge\varepsilon$. Then far left either $Z\lt\varepsilon$ throughout, or $Z\ge\varepsilon$ throughout. In the second case far left either $Z'\lt0$ throughout, or $Z'\ge0$ throughout, and then $Z$ is bounded there.

*Proof.* Suppose both $Z\lt\varepsilon$ and $Z\ge\varepsilon$ occur arbitrarily far left. Then there are $p_1\lt s\lt p_2$ far left with $Z(p_1),Z(p_2)\lt\varepsilon\le Z(s)$. The maximum of $Z$ on $[p_1,p_2]$ is in the interior and at least $\varepsilon$, and there $Z'=0$ and $Z''\le0$, a contradiction. Now let $Z\ge\varepsilon$ far left and $Z'(y_1)\lt0$ at some $y_1$. If $Z'$ had a zero to the left of $y_1$, let $y_2$ be the last one before $y_1$. Then $Z'\lt0$ on $(y_2,y_1]$, so $Z''(y_2)\le0$, a contradiction. So $Z'\lt0$ on $(-\infty,y_1]$. If there is no such $y_1$ then $Z'\ge0$, and $Z$ lies between $\varepsilon$ and its value at the right end of the half-line. $\square$

*Lemma 2.* Suppose $Z'=P_0-P$, and far left $\sigma'\le M(1+|Z|)-dZ'$ with a constant $M$. If $Z$ is bounded far left, then $\sigma\to0$ at $-\infty$.

*Proof.* Let $\delta\gt0$. Where $\sigma\ge\delta$ we have $P\le\frac{S}{2\delta}$ and so $Z'\ge P_0-\frac{S}{2\delta}$. As $P_0\to\infty$ at $-\infty$ and $Z$ is bounded, there is $Y$ such that at every $y\le Y$ with $\sigma(y)\ge\delta$ both $Z'\ge1$ and $\sigma'\lt0$. If $\sigma(y_1)\ge\delta$ for one $y_1\le Y$, then $\sigma$ grows as $y$ goes left from $y_1$ and stays at least $\delta$. So $Z'\ge1$ on $(-\infty,y_1]$ and $Z\to-\infty$, a contradiction. Hence $\sigma\lt\delta$ on $(-\infty,Y]$. $\square$

## 4. Long-lived hedgers: $X$ is unique

Let $X_0=\frac{E}{Q}-\frac{y}{\alpha}+b_\infty$ with $b_\infty=\frac{c_0-d/\alpha}{r}$. Then $X_0'=-P_0$ and $dX_0'-rX_0+C=0$. Let $Z=X-X_0$. Then $Z'=P_0-P$. Since $bX''=\sigma'$ and $-bX'=\sigma$, (X) becomes

$$\sigma'+\sigma+dZ'=rZ,\qquad\text{that is}\qquad H'=rZ-\sigma\quad\text{with}\quad H=\sigma+dZ.\tag{1}$$

At a point with $Z'=0$ we have $P=P_0$, and (X) gives

$$rZ=b_0Z''+h,\qquad b_0=\frac{S}{2P_0^2},\qquad h=b_0(X_0''-X_0')\gt0,\tag{2}$$

where $h\to0$ at $-\infty$, since $X_0''-X_0'$ grows only like $P_0$. Finally, $w\gt0$ and $F$ is bounded on $[w(0),\infty)$, so with a constant $c$

$$X(y)\ge-\frac{y}{\alpha}-c\qquad\text{for }y\le0.\tag{3}$$

### 4.1 At the left end $Z\to0$

Fix $\varepsilon\gt0$.

*$Z\lt\varepsilon$ far left.* By (2), at a point far left with $Z'=0$ and $Z\ge\varepsilon$ we have $b_0Z''=rZ-h\gt0$. So Lemma 1 applies, and it is enough to exclude that $Z\ge\varepsilon$ far left. Suppose it holds. If $Z'\lt0$ far left, then $P\gt P_0$ and $\sigma\lt\frac{S}{2P_0}\to0$. Otherwise $Z$ is bounded far left, and $\sigma\to0$ by Lemma 2, whose condition follows from (1). In both cases $\sigma\lt\frac{r\varepsilon}{2}$ far left, so $H'\ge\frac{r\varepsilon}{2}$ and $H\to-\infty$ at $-\infty$. But $H=\sigma+dZ\gt0$, a contradiction.

*$Z\gt-\varepsilon$ far left.* By (2), at a point with $Z'=0$ and $Z\le0$ we have $Z''\lt0$. So Lemma 1 applies to $-Z$, and it is enough to exclude that $Z\le-\varepsilon$ far left. Suppose it holds. Then $H'=rZ-\sigma\le-r\varepsilon$, so $H\to+\infty$ at $-\infty$, and $\sigma=H-dZ\ge H\to\infty$. So $P\to0$, that is $X'\to0$, and $X(y)/|y|\to0$ at $-\infty$. This is against (3), which gives $X(y)\ge\frac{|y|}{\alpha}-c$.

So $Z\to0$ at $-\infty$. In particular $Z$ is bounded far left, and by Lemma 2 also $\sigma\to0$ and $b=\frac{2\sigma^2}{S}\to0$ at $-\infty$.

### 4.2 At the right end $Z\to\frac{\alpha S}{2r}$

We have $Z=w-\frac{E}{Q}-\frac{F(w)}{\alpha}-b_\infty$. As $y\to+\infty$, $w\to0$, $E\to0$ and $F(w)$ has a finite limit. So $Z$ has a finite limit $L$. By (1) and $Z'=P_0-\frac{S}{2\sigma}$,

$$\sigma'=v(y)+\frac{dS}{2\sigma}-\sigma,\qquad v=rZ-dP_0\to v_0=rL-\frac{d}{\alpha}.$$

The function $\sigma\mapsto v_0+\frac{dS}{2\sigma}-\sigma$ falls strictly from $+\infty$ to $-\infty$ on $(0,\infty)$. Let $\sigma_1$ be its zero. For every $\delta\gt0$ and $y$ large enough, $\sigma'$ is below a negative constant where $\sigma\ge\sigma_1+\delta$, and above a positive constant where $\sigma\le\sigma_1-\delta$. So $\sigma$ enters the interval between $\sigma_1-\delta$ and $\sigma_1+\delta$ and stays there. Hence $\sigma\to\sigma_1$, and $Z'\to\frac{1}{\alpha}-\frac{S}{2\sigma_1}$. This limit must be $0$, because $Z$ converges. So $\sigma_1=\frac{\alpha S}{2}$, and $v_0+\frac{d}{\alpha}-\sigma_1=0$ gives $L=\frac{\alpha S}{2r}$.

### 4.3 Comparison

Let $X_1$ and $X_2$ come from two solutions and let $D=X_1-X_2$. By 4.1 and 4.2, $D\to0$ at both ends. If $D$ is positive somewhere, it has a positive maximum. There $X_1'=X_2'$, so $b$ is the same for both, and the difference of the two equations (X) is $bD''=rD\gt0$. But $D''\le0$ at a maximum. In the same way $D$ has no negative minimum. So $X_1=X_2$.

## 5. Long-lived hedgers: $w$ is unique

Two solutions now have the same $X$ and the same $b$. So $\varphi=w_1-w_2$ satisfies

$$b(\varphi''+\varphi')+d\varphi'=r\varphi.$$

At $+\infty$, $\varphi\to0$. As functions of $y$, $F_1-F_2=\alpha\varphi$, because $F=\alpha(w-X)-y$. Both $F_1$ and $F_2$ have finite limits at $-\infty$, so $\varphi$ has a finite limit $c$ there.

*$c=0$.* Suppose $c\gt0$; for $c\lt0$ take $-\varphi$. Far left $r\varphi\ge\frac{rc}{2}$, and $b\le\min\lbrace d,1\rbrace$ by 4.1. Let $\varepsilon=\frac{rc}{8d}$. Where $\varphi'\le\varepsilon$,

$$b\varphi''=r\varphi-(b+d)\varphi'\ge\frac{rc}{2}-2d\varepsilon=\frac{rc}{4},\qquad\text{so}\qquad\varphi''\ge\frac{rc}{4}.$$

If $\varphi'(y_1)\le\varepsilon$ at one point $y_1$ far left, then $\varphi'$ falls as $y$ goes left from $y_1$, so the bound holds on all of $(-\infty,y_1]$. Then $\varphi'\to-\infty$ and $\varphi\to+\infty$ at $-\infty$, a contradiction. If there is no such point, $\varphi'\gt\varepsilon$ far left and $\varphi\to-\infty$, a contradiction too.

So $\varphi\to0$ at both ends. At a positive maximum $b\varphi''=r\varphi\gt0$, which is impossible, and there is no negative minimum for the same reason. So $w_1=w_2$. This proves Theorem 1.

## 6. Short-lived hedgers: $w$ is unique

Let $w_0=\frac{E}{Q}$. Then $dw_0'-rw_0+E=0$. Let $Z=w-w_0$. Again $Z'=P_0-P$. Since $P\gt\frac{1}{\alpha}$,

$$0\lt\sigma\lt\bar{\sigma},\qquad\bar{\sigma}=\frac{\alpha S}{2}.$$

Here $bw''=\sigma'$ and $bw'=b\left(\frac{1}{\alpha}-P\right)=\frac{\sigma^2}{\bar{\sigma}}-\sigma$. So (W) becomes

$$H'=rZ+g(\sigma),\qquad H=\sigma+dZ,\qquad g(\sigma)=\sigma\left(1-\frac{\sigma}{\bar{\sigma}}\right),\qquad0\lt g(\sigma)\le\frac{\bar{\sigma}}{4}.\tag{4}$$

Where $Z'=0$ we have $rZ=b_0Z''+h$ with $h=b_0(w_0''+w_0')$. This $h$ can have either sign, and $h\to0$ at $-\infty$.

*At the left end $Z\to0$.* Fix $\varepsilon\gt0$. Far left $|h|\lt r\varepsilon$, so Lemma 1 applies to $Z$ and to $-Z$, with $\varepsilon$ and with every larger number in its place.

- Suppose $Z\ge\varepsilon$ far left. Then $H'\ge r\varepsilon$, so $H\to-\infty$ at $-\infty$. But $H\gt0$. So $Z\lt\varepsilon$ far left.
- Suppose $Z\le-\frac{\bar{\sigma}}{r}$ far left. Then $H'\le-\bar{\sigma}+\frac{\bar{\sigma}}{4}\lt0$, so $H\to+\infty$ at $-\infty$. But $H\le\sigma\lt\bar{\sigma}$. So $Z\gt-\frac{\bar{\sigma}}{r}$ far left, and $Z$ is bounded there.
- Suppose $Z\le-\varepsilon$ far left. As $Z$ is bounded, $\sigma\to0$ by Lemma 2, whose condition follows from (4). So $g(\sigma)\le\sigma\lt\frac{r\varepsilon}{2}$ and $H'\le-\frac{r\varepsilon}{2}$ far left. Again $H\to+\infty$, but $H\lt\bar{\sigma}$. So $Z\gt-\varepsilon$ far left.

*Comparison.* Let $D=w_1-w_2$ for two solutions. At $-\infty$ both differ from $w_0$ by something that tends to $0$, and at $+\infty$ both tend to $0$. So $D\to0$ at both ends. At a positive maximum $w_1'=w_2'$, so $P$ and $b$ are the same for both, and the difference of the two equations (W) is $bD''=rD\gt0$, a contradiction. The same holds at a negative minimum. So $w_1=w_2$, and $q_1=q_2$. This proves Theorem 2. $\blacksquare$

## What was used

The finite limit of $q$ at infinity gives $A\gt0$, and its positive limit gives $y\to-\infty$. The positive limit of $A(w)w$ at zero gives $A\gt0$ near zero and $y\to+\infty$. The finite limits of $F$ are used in Sections 2, 4 and 5. No other property of the functions is assumed.

The theorems are about the equations. The paper assumes a form for the value functions, and equilibria outside this form are not treated.

*Example.* For $\gamma=1$ and short-lived hedgers $q=\frac{1}{\rho}$ is a solution: $A=\frac{1}{w}$, so $A'+A^2=0$, and (26) reads $1=\frac{\rho-r}{\rho-r}$. By Theorem 2 it is the only one. At $\rho=\frac{1}{25}$ it is $q=25$. In the variable $y$ it is $w=E/\rho=E/Q$, so $Z=0$ for all $y$.
