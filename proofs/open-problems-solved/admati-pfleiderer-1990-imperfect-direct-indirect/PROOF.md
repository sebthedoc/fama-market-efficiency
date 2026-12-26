# Selling information through a fund and directly at the same time

The question is from Anat R. Admati and Paul Pfleiderer, Direct and Indirect Sale of Information, Econometrica 58, 1990, page 916, footnote 18. Step 1 below is on paper only. The file `Main.lean` proves the rest, except the remark on several noise levels in step 3.

## The market

All variables are normal with mean zero. The payoff $F$ of the asset has variance $1$. The seller sees $S=F+\theta$, where $\theta$ has variance $t\ge0$. The supply per trader is $Z$ with variance $z\gt0$. $F$, $\theta$ and $Z$ are independent. There are very many traders. Each has the utility $-e^{-W}$ of the gain $W$.

The seller offers two things.

- Fund shares at the price $\delta$ each. A share trades $S$ units of the asset. A trader may hold any number $x\ge0$.
- A signal $Y=S+\varepsilon$ at the fee $\phi$. The noise $\varepsilon$ has variance $s\gt0$ and is drawn for each buyer.

A trader also trades on own account, on what the trader knows: the price $P$ and, if bought, $Y$. The price has the form $P=b(rS-Z)$. Here $r$ is the average weight with which the traders' positions react to $S$. Put

$$\alpha=\frac{1}{1+t},\qquad\nu=\frac{t}{1+t},\qquad V=V(r)=\frac{z(1+t)}{r^2(1+t)+z}.$$

$\nu$ is the variance of $F$ when $S$ is known, and $V$ is the variance of $S$ when $P$ is known.

## Step 1. What a trader gains

Take a trader with $x$ fund shares whose own demand has the weight $w$ on $Y$. Put $R=x+w$. We show that with the best use of the price the expected utility is $-\Delta^{-1/2}M$ before payments, where

$$\Delta(x,w)=1+(2\alpha R-\nu R^2)V-w^2sB,\qquad B=\nu+\alpha^2V,\tag{1}$$

and $M$ does not depend on what the trader buys. So in money the trader gains $\frac{1}{2}\ln\Delta$, less what was paid.

*Proof.* Fix the price. Then $S=\mathrm{E}[S|P]+\xi$, where $\xi$ has variance $V$, and $F=\alpha S+\eta$, where $\eta$ has variance $\nu$. So the gain per unit is $F-P=m+\alpha\xi+\eta$, where $m=\mathrm{E}[F|P]-P$. The position is $d+R\xi+w\varepsilon$, where the trader is free to choose $d$ for each price. The variables $\xi$, $\eta$, $\varepsilon$ are independent.

Let $X$ and $U$ be jointly normal with means $d$ and $m$, variances $A$ and $B$ and covariance $C$. Completing the square gives

$$\mathrm{E} e^{-XU}=D^{-1/2}\exp\left(\frac{Am^2+Bd^2-2(1+C)dm}{2D}\right),\qquad D=(1+C)^2-AB,$$

if $D\gt0$ and $1+C\gt0$, and otherwise the mean is infinite. The best $d$ is $\frac{(1+C)m}{B}$. The exponent is then $\frac{m^2}{2D}\left(A-\frac{(1+C)^2}{B}\right)=-\frac{m^2}{2B}$.

Here $A=R^2V+w^2s$, $B=\alpha^2V+\nu$ and $C=\alpha RV$. So the exponent depends on the price only, and

$$D=(1+\alpha RV)^2-(R^2V+w^2s)(\alpha^2V+\nu)=1+2\alpha RV-\nu R^2V-w^2sB=\Delta(x,w).$$

Taking the mean over prices gives the claim. A demand that is linear in $Y$ is enough. When $Y$ and $P$ are known, the exponent of the utility is a quadratic function of the own demand, and its best point is linear in the conditional means, which are linear in $Y$ and $P$. $\square$

A trader without the signal has $w=0$. We write $\Delta_0(x)=1+(2\alpha x-\nu x^2)V$.

*Clearing.* The average weight on $S$ must be $r$. The average position must be $Z$. With the best $d$ this gives

$$b=\alpha\beta+\frac{B(1-r\beta)}{1+\alpha rV},\qquad\beta=\frac{r(1+t)}{r^2(1+t)+z},\tag{2}$$

since $\mathrm{E}[S|P]=\beta(rS-Z)$. So for a given $r$ there is one $b$, and it does not matter which traders have which weights.

## Step 2. The example: both are offered

Let $t=1$, $z=\frac{1}{2}$ and $s=\frac{25}{297}$, and let

$$\delta=\frac{2}{5},\qquad\phi=\frac{2}{25}+\frac{1}{2}\ln\frac{127}{100}.$$

*Claim.* It is an equilibrium that $\frac{2}{7}$ of the traders buy only the signal and give it the weight $\frac{9}{10}$, while $\frac{5}{7}$ buy only the fund, $\frac{1}{5}$ of a share each.

*Clearing.* $r=\frac{2}{7}\cdot\frac{9}{10}+\frac{5}{7}\cdot\frac{1}{5}=\frac{2}{5}$. Then $\alpha=\nu=\frac{1}{2}$, $V=\frac{50}{41}$, $B=\frac{33}{41}$ and $\beta=\frac{40}{41}$, and (2) gives $b=\frac{15}{17}$. By (1)

$$\Delta_0(x)=\frac{41+50x-25x^2}{41},\qquad\Delta(x,w)=\frac{41+50(x+w)-25(x+w)^2-\frac{25}{9}w^2}{41}.$$

*Without the signal.* $\Delta_0$ is concave, so $\frac{1}{2}\ln\Delta_0(x)-\frac{2}{5}x$ is concave too. Its derivative at $x=\frac{1}{5}$ is $\frac{25-25x}{41\Delta_0(x)}-\frac{2}{5}=\frac{20}{50}-\frac{2}{5}=0$. So $x=\frac{1}{5}$ is best. The gain is $\frac{1}{2}\ln\frac{50}{41}-\frac{2}{25}$. For $y\gt1$ we have $\ln y\gt\frac{2(y-1)}{y+1}$, so $\frac{1}{2}\ln\frac{50}{41}\gt\frac{9}{91}\gt\frac{2}{25}$. The gain is positive, and better than to buy nothing.

*With the signal.* $\Delta$ is concave in $(x,w)$. At $\left(0,\frac{9}{10}\right)$ it is $\frac{127}{82}$, its derivative in $w$ is $\frac{50-45-5}{41}=0$, and its derivative in $x$ is $\frac{50-45}{41}=\frac{5}{41}$. So $\Delta(x,w)\le\frac{127}{82}+\frac{5}{41}x$ for all $x\ge0$ and all $w$. As $\ln y\le y-1$,

$$\frac{1}{2}\ln\Delta(x,w)-\frac{1}{2}\ln\frac{127}{82}\le\frac{1}{2}\cdot\frac{82}{127}\cdot\frac{5}{41}x=\frac{5}{127}x\le\frac{2}{5}x.$$

So a buyer of the signal does best to hold no fund shares and to use the weight $\frac{9}{10}$.

*The two groups are equally well off.* $\frac{1}{2}\ln\frac{127}{82}-\phi=\frac{1}{2}\ln\left(\frac{127}{82}\cdot\frac{100}{127}\right)-\frac{2}{25}=\frac{1}{2}\ln\frac{50}{41}-\frac{2}{25}$. So nobody wants to change, and the claim is proved.

*Profit.* Per trader the seller earns

$$\frac{5}{7}\cdot\frac{1}{5}\cdot\frac{2}{5}+\frac{2}{7}\phi=\frac{2}{25}+\frac{1}{7}\ln\frac{127}{100}\gt\frac{2}{25}+\frac{1}{7}\cdot\frac{54}{227}=\frac{4528}{39725}\gt\frac{9}{80}.$$

## Step 3. The example: one way of selling alone

*Only the fund.* As $\frac{1}{2}\ln\Delta_0(x)-\delta x$ is strictly concave, all traders hold the same number $x$, and $r=x$. Then $V=\frac{2}{4x^2+1}$ and $\Delta_0(x)=\frac{3x^2+2x+1}{4x^2+1}$. The price at which traders want $x$ shares is $\delta=\frac{(1-x)V}{2\Delta_0(x)}=\frac{1-x}{3x^2+2x+1}$. The profit is $\frac{x(1-x)}{3x^2+2x+1}$. It is below $\frac{9}{80}$, because

$$\frac{9}{80}(3x^2+2x+1)-x(1-x)=\frac{107x^2-62x+9}{80}\gt0:$$

the numerator has the discriminant $62^2-4\cdot107\cdot9=-8$.

*Only signals.* Let the seller sell signals of any noise levels to any part of the traders. By (1) a buyer's best weight $v$ satisfies $\alpha V=v(\nu V+sB)$, and then $\Delta(0,v)=1+\alpha vV$. The highest fee is $\frac{1}{2}\ln(1+\alpha vV)$. Here $\alpha V=\frac{z}{r^2(1+t)+z}$ depends only on $r$, the mean of $v$ over all traders (with $v=0$ for those who buy nothing). The fee is concave in $v$. So for a given $r$ the mean fee is at most

$$\frac{1}{2}\ln\left(1+\frac{rz}{r^2(1+t)+z}\right)\le\frac{1}{2}\ln\left(1+\frac{\sqrt{z}}{2\sqrt{1+t}}\right)=\frac{1}{2}\ln\frac{5}{4},$$

where we used $r^2(1+t)+z\ge2r\sqrt{z(1+t)}$. Several noise levels are therefore no help to this seller. For $y\gt1$ we have $\ln y\lt\frac{y^2-1}{2y}$, so $\frac{1}{2}\ln\frac{5}{4}\lt\frac{9}{80}$.

So each method alone earns less than $\frac{9}{80}$, and both together earn more. $\blacksquare$

## Step 4. When the buyers of the signal also hold fund shares

Let $t\gt0$, $z\gt0$, $s\gt0$ and $\delta\gt0$. A share $L\in(0,1]$ of the traders buys the signal, holds $x\ge0$ fund shares and uses the weight $v$. Let the first-order conditions of the greatest value of $\frac{1}{2}\ln\Delta(x,v)-\delta x$ hold with equality. A trader without the signal does best with $x_0\ge0$ shares. If $L=1$, this is what a buyer would do instead. The fee $\phi$ makes the two choices equally good. Put $R=x+v$, so $r=LR+(1-L)x_0$.

*Theorem.* Some sale through the fund alone earns strictly more than this.

*Proof.* Write $\Delta$ for $\Delta(x,v)$. The conditions for $v$ and $x$ are

$$(\alpha-\nu R)V=vsB,\qquad(\alpha-\nu R)V=\delta\Delta.\tag{3}$$

By the second one $\alpha-\nu R\gt0$, and by the first one $v\gt0$. From (1) and (3), $\Delta=\Delta_0(R)-v^2sB=\Delta_0(R)-v(\alpha-\nu R)V\lt\Delta_0(R)$. Put

$$g(u)=\frac{(\alpha-\nu u)V}{\Delta_0(u)}.$$

As long as $\alpha-\nu u\gt0$, the numerator falls in $u$ and $\Delta_0$ rises, so $g$ falls. By (3), $g(R)\lt\delta$. The condition for $x_0$ is $g(x_0)\le\delta$, with equality if $x_0\gt0$. So $x_0\lt R$: this is clear if $x_0=0$, and otherwise $g(x_0)=\delta\gt g(R)$. Hence $x_0\lt r$.

The profit is, with $\phi=\frac{1}{2}\ln\frac{\Delta}{\Delta_0(x_0)}-\delta(x-x_0)$,

$$L(\delta x+\phi)+(1-L)\delta x_0=\delta x_0+\frac{L}{2}\ln\frac{\Delta}{\Delta_0(x_0)}.$$

By (3) and $g(x_0)\le\delta$,

$$\frac{\Delta}{\Delta_0(x_0)}\le\frac{\alpha-\nu R}{\alpha-\nu x_0}\lt1.$$

So the profit is strictly less than $\delta x_0$.

- If $x_0=0$, the profit is negative, while a fund alone can earn a positive profit.
- If $x_0\gt0$, then $\delta=g(x_0)$ at the price that carries the weight $r$. Now sell $x_0$ shares to everybody through the fund alone. The weight in the price is then $x_0\lt r$, so $V$ is larger. As $g(x_0)=\frac{\alpha-\nu x_0}{\frac{1}{V}+2\alpha x_0-\nu x_0^2}$ rises with $V$, the price of a share is above $\delta$, and the profit is above $\delta x_0$. $\blacksquare$

In words: a buyer of the signal who also holds fund shares has already used up more of the information than a trader without the signal. What the signal adds for that trader is worth less than the fund shares it replaces. In the example of step 2 the buyers of the signal hold no fund shares, the second condition in (3) is an inequality, and this argument does not apply.
