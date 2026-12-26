# Arbitrage under an uncertain supply shock: an equilibrium always exists and need not be unique

The question comes from Denis Gromb and Dimitri Vayanos, Equilibrium and welfare in markets with financially constrained arbitrageurs, Journal of Financial Economics 66, 2002, end of Section 3.2. Equation numbers with a prime below are ours. Numbers without a prime are those of the paper.

The file `Main.lean` proves part A. The file `ExistenceLaws.lean` proves part B for every $T\ge2$ and all laws named there. It takes another way than the text below. It uses a fixed point theorem for continuous maps of the plane, which it proves, in place of Kakutani's theorem. And it shows directly, going backwards from the last period, that no other plan of an investor or an arbitrageur is better, also none that treats the two assets differently. The equilibrium it finds is symmetric: opposite premia and opposite positions in $A$ and $B$. Part C is proved here only.

## The equations

Trade takes place in the periods $0,\ldots,T-1$, and the assets pay in period $T$. In each period $t\ge1$ there is news $\delta_t$ about the common payoff of the two assets. The news is independent over time, symmetric, and at most $\bar\delta$ in absolute value. Investors have constant absolute risk aversion $\alpha$. The function $f$ is defined by $\mathrm{E}\exp(-\alpha y\delta_t)=\exp(\alpha f(y))$. It is even and strictly convex, and $|f'|\lt\bar\delta$. The supply shock is $u_0\gt0$ in period $0$. From period $1$ on it is $u_1\gt0$, which is random and becomes known in period $1$.

Asset $A$ is cheaper than the expected payoff by the *premium* $\varphi_t$, and $B$ is dearer by the same amount, so the price gap is $2\varphi_t$. Arbitrageurs, of measure $\mu$, hold $x_t$ units of $A$ and $-x_t$ units of $B$. The investors in market $A$ then hold $-\mu x_t$. Arbitrageurs start with wealth $w_0\gt0$ and have a utility $U$ of their wealth at the end.

*From period 1 on* nothing about the shock is uncertain any more, and Proposition 1 of the paper gives exactly one continuation. Let $w_1=2\bar\delta z$ be the wealth in period $1$ and $u$ the shock.

- If $\mu z\ge u$, wealth is ample. Then $\varphi_1=0$, $\mu x_t=u$, and wealth stays as it is.
- If $\mu z\lt u$, the collateral limits the positions. With $x_0$ replaced by $z$ in the first step, the positions rise by

$$x_t\left(1-\frac{d_t}{\bar\delta}\right)=x_{t-1},\qquad d_t=f'(u-\mu x_t),\qquad t=1,\ldots,T-1,$$

and $\varphi_1=\sum_td_t$. The left side of the first equation is strictly increasing in $x_t$, so each step has one solution.

In both cases wealth at the end is $w_1R_1$ with $R_1=\prod_t\left(1-\frac{d_t}{\bar\delta}\right)^{-1}$.

*In period 0* there are four conditions. Wealth in period $1$ is

$$w_1=w_0+2x_0(\varphi_0-\varphi_1).\tag{1'}$$

The investors' condition (13) is

$$\mathrm{E}\left[\left(\varphi_0-\varphi_1-f'(u_0-\mu x_0)\right)M\right]=0,\tag{2'}$$

where $M\gt0$ is their marginal utility given $u_1$. The collateral has to cover the largest loss:

$$2x_0(-\varphi_0+\varphi_1-\delta_1)\le w_0\quad\text{for all values of }u_1\text{ and }\delta_1.\tag{3'}$$

Finally $x_0$ is best for the arbitrageurs under (3'). If (3') is slack, this means

$$\mathrm{E}\left[(\varphi_0-\varphi_1)R_1U'(w_1R_1)\right]=0.\tag{4'}$$

## Part A. A market with two equilibria

*Theorem.* For $T=2$ there are a market and a utility $U$, increasing, strictly concave and differentiable, with two equilibria, one with $x_0=4$ and one with $x_0=6$.

### Step 1. The market

Let $\mu=1$ and let the news be $+1$ or $-1$ with probability $\frac{1}{2}$ each. So $\bar\delta=1$, $f(y)=\frac{1}{\alpha}\log\cosh(\alpha y)$ and $f'(y)=\tanh(\alpha y)$. Take $\alpha=\frac{1}{2}\log\frac{4}{3}$. Then for whole numbers $n$

$$\tanh(\alpha n)=\frac{(4/3)^n-1}{(4/3)^n+1},\quad\text{so}\quad\tanh(\alpha)=\frac{1}{7},\quad\tanh(3\alpha)=\frac{37}{91},\quad\tanh(4\alpha)=\frac{175}{337}.$$

Let $u_0=3$, and let $u_1$ be $17$ with probability $p$ and $1$ with probability $1-p$. The numbers $p$ and $w_0$ and the utility come later.

### Step 2. Period 1

For $T=2$ there is one step after period $0$. Look for equilibria with these positions after a large shock:

| | $x_0$ | $x_1$ if $u_1=17$ | $t=\tanh(\alpha(17-x_1))$ | wealth at the end, $u_1=17$ |
|---|---|---|---|---|
| Careful | $4$ | $14$ | $\frac{37}{91}$ | $28$ |
| Bold | $6$ | $13$ | $\frac{175}{337}$ | $26$ |

If $u_1=17$, the collateral binds, $\varphi_1=t$, $w_1=2x_1(1-t)$ and $R_1=\frac{1}{1-t}$. So wealth at the end is $2x_1$. By (1') this needs

$$\varphi_0=t+\frac{2x_1(1-t)-w_0}{2x_0},\tag{5'}$$

that is, $\varphi_0=\frac{1}{8}\left(28-\frac{740}{91}-w_0\right)$ for the careful one and $\varphi_0=\frac{1}{12}\left(26-\frac{2450}{337}-w_0\right)$ for the bold one.

If $u_1=1$, then $\varphi_1=0$, $x_1=1$ and $R_1=1$, provided $w_1\ge2$. By (1') and (5') wealth is $28-\frac{740}{91}\approx19.87$ and $26-\frac{2450}{337}\approx18.73$, so this holds.

### Step 3. The investors

With $y_0=-x_0$ and $y_1=-x_1$, the marginal utility of the state $u_1=17$ divided by that of the state $u_1=1$ is

$$e=\exp(\alpha(x_1-x_0)t)\cosh(\alpha(17-x_1)).$$

Put $s=\tanh(\alpha(3-x_0))$, which is $-\frac{1}{7}$ for $x_0=4$ and $-\frac{37}{91}$ for $x_0=6$. Then (2') reads

$$\frac{p}{1-p}=\frac{\varphi_0-s}{e(t+s-\varphi_0)}.\tag{6'}$$

Both equilibria must belong to the same market, so both must give the same odds. For each $w_0$ take $\varphi_0$ from (5'), and compare the right sides of (6') for the two. All factors are positive for $18\le w_0\le18.3$. At $w_0=18$ and at $w_0=18.3$ the two sides differ in opposite directions. So by continuity some $w_0$ in between makes them equal. It is $w_0\approx18.1775$, with $p\approx0.7748$, and $\varphi_0\approx0.2113$ (careful) and $\varphi_0\approx0.0460$ (bold).

### Step 4. The collateral

The largest loss in (3') is $2x_0(1+t-\varphi_0)$. It is about $9.56$ and $17.68$, both below $w_0$. So (3') is slack, and the arbitrageurs' condition is (4').

### Step 5. The utility

By Step 2, (4') is $(1-p)\varphi_0U'(w_{\mathrm{low}})=p\frac{t-\varphi_0}{1-t}U'(2x_1)$, where $w_{\mathrm{low}}$ is the wealth after a small shock. So we need

$$U'(28)=\rho_1U'(19.87),\qquad U'(26)=\rho_2U'(18.73),\qquad\rho_i=\frac{(1-p)\varphi_0(1-t)}{p(t-\varphi_0)},$$

where the decimals stand for the exact numbers of Step 2. Here $\rho_1\approx0.187$ and $\rho_2\approx0.0136$, and both are below $1$. The four wealths are in the order $18.73\lt19.87\lt26\lt28$. Choose a number $V$ with $\max\left(1,\frac{\rho_1}{\rho_2}\right)\lt V\lt\frac{1}{\rho_2}$ and ask for the values

$$U'(18.73)=V,\qquad U'(19.87)=1,\qquad U'(26)=\rho_2V,\qquad U'(28)=\rho_1.$$

They are positive and strictly decreasing: $V\gt1\gt\rho_2V\gt\rho_1$. So there is a continuous, positive and strictly decreasing function $U'$ on the whole line with these values. Its integral $U$ is increasing, strictly concave and differentiable, and it meets both conditions. The arbitrageurs' problem is concave in $x_0$, so (4') is enough. $\blacksquare$

## Part B. An equilibrium always exists

*Theorem.* Let $T\ge2$. Let the news be as above, and let $u_1$ have any distribution on a bounded closed set $S$ of positive numbers, independent of $\delta_1$. Let $U$ be increasing, concave and continuously differentiable on $(0,\infty)$. Then there is an equilibrium.

For $z\ge0$ and $u\in S$ write $\varphi(z,u)$ and $R(z,u)$ for the premium in period $1$ and the return from period $1$ on, when wealth in period $1$ is $2\bar\delta z$. Both are continuous, $0\le\varphi\le(T-1)\bar\delta$, and $R$ is bounded, because $f'$ stays away from $\bar\delta$ on the bounded range in use.

### Step 1. A lemma

*Lemma.* Let $u\in S$ and let $X$ be a real number. Then $\bar\delta z+X\varphi(z,u)$ is strictly increasing in $z$ for $z\ge\max(X,0)$.

*Proof.* The premium $\varphi$ does not increase with $z$, so the claim is clear for $X\le0$, and also where $z\ge\frac{u}{\mu}$, since there $\varphi=0$. Let $0\lt X\le z\lt\frac{u}{\mu}$. Put $x_0=z$, let $s_t$ be the elasticity of $x_t$ in $z$, and let $r_t=\frac{x_{t-1}}{x_t}\le1$. As $x_t$ rises, $d_t$ falls, so $x_t\left(1-\frac{d_t}{\bar\delta}\right)$ has an elasticity of at least $1$ in $x_t$. It equals $x_{t-1}$. Hence $0\lt s_t\le s_{t-1}$, with $s_0=1$. From $d_t=\bar\delta(1-r_t)$ we get

$$-z\frac{\partial\varphi}{\partial z}=\bar\delta\sum_{t=1}^{T-1}r_t(s_{t-1}-s_t)\le\bar\delta(1-s_{T-1})\lt\bar\delta.$$

So $X\frac{\partial\varphi}{\partial z}\gt-\bar\delta\frac{X}{z}\ge-\bar\delta$, and the derivative of $\bar\delta z+X\varphi$ is positive. $\square$

### Step 2. The continuation for any plan in period 0

Take any pair $(x_0,\varphi_0)$. Put $a=w_0+2x_0\varphi_0$ and $X=\max(x_0,0)$. By (1') the number $z=\frac{w_1}{2\bar\delta}$ has to solve

$$\bar\delta z+x_0\varphi(z,u)=\frac{a}{2}.\tag{7'}$$

By the lemma the left side is strictly increasing for $z\ge X$, and it grows without bound. Let $z(u)$ be the solution with $z\ge X$ if there is one, and $X$ if the left side is above $\frac{a}{2}$ already at $z=X$. This $z(u)$ is continuous in $(x_0,\varphi_0,u)$. Write $\varphi_1(u)=\varphi(z(u),u)$ and $R_1(u)=R(z(u),u)$.

### Step 3. A map

Let $M$ be the investors' marginal utility in (2') for this continuation, without the factor that contains $\varphi_0$ and is the same for all $u$. Put

$$\varphi_0'=f'(u_0-\mu x_0)+\frac{\mathrm{E}[\varphi_1M]}{\mathrm{E}[M]}.\tag{8'}$$

Since $|f'|\lt\bar\delta$, we have $\min\varphi_1-\bar\delta\lt\varphi_0'\lt\max\varphi_1+\bar\delta$, with the least and greatest value over $S$. At the prices $(\varphi_0',\varphi_1)$ the collateral condition for a position $x$ is

$$2x(\bar\delta-\varphi_0'+\max\varphi_1)\le w_0\quad\text{and}\quad-2x(\bar\delta+\varphi_0'-\min\varphi_1)\le w_0.\tag{9'}$$

Both brackets are positive. So (9') describes an interval that has $0$ inside and whose ends move continuously. Fix a number

$$K\gt\max\left(\frac{w_0}{2(\bar\delta-f'(u_0))},\frac{w_0}{2\bar\delta}\right)$$

and let $C$ be the part of this interval in $[-K,K]$. On $C$ the wealth $w_0+2x(\varphi_0'-\varphi_1)$ is at least $2|x|\bar\delta$ by (9'), and it is close to $w_0$ for $x$ near $0$. So it stays above a positive number that does not depend on the pair $(x_0,\varphi_0)$.

Let $\beta$ be the set of those $x\in C$ that maximize $\mathrm{E}U\left((w_0+2x(\varphi_0'-\varphi_1))R_1\right)$. This is a concave function of $x$ and continuous in everything. So $\beta$ is a nonempty interval, and it depends on $(x_0,\varphi_0)$ with a closed graph. By Kakutani's theorem the map $(x_0,\varphi_0)\mapsto\beta\times\lbrace\varphi_0'\rbrace$ on $[-K,K]\times[-\bar\delta,T\bar\delta]$ has a fixed point. There $\varphi_0=\varphi_0'$ and $x_0\in\beta$.

### Step 4. The bound K does not matter

At the fixed point, if $x_0\gt0$, then (8') gives $\varphi_0\lt f'(u_0)+\max\varphi_1$, because $f'$ is increasing. So the first part of (9') gives $x_0\lt\frac{w_0}{2(\bar\delta-f'(u_0))}\lt K$. If $x_0\lt0$, then $u_0-\mu x_0\gt0$ and $\varphi_0\gt\min\varphi_1$. So the second part of (9') gives $|x_0|\lt\frac{w_0}{2\bar\delta}\lt K$. In all cases $|x_0|\lt K$. A concave function that has its greatest value over the shorter interval at a point strictly between $-K$ and $K$ has its greatest value over the whole interval (9') there too.

### Step 5. The fixed point is an equilibrium

By (8') the investors' condition (2') holds. The position $x_0$ is best for the arbitrageurs under (3'). It remains to see that $z(u)$ solves (7') for every $u$. Let

$$W=a-2x_0\varphi_1(u)=w_0+2x_0(\varphi_0-\varphi_1(u)).$$

By (9') we have $W\ge2|x_0|\bar\delta$. If $z(u)$ had been set to $X$ without solving (7'), then $\frac{a}{2}\lt\bar\delta X+x_0\varphi_1(u)$, that is, $W\lt2\bar\delta X\le2|x_0|\bar\delta$. This is a contradiction. So (7') holds, $w_1=W=2\bar\delta z(u)$, and from period $1$ on the continuation is the one of Proposition 1.

The investors' problem is concave as well, so their conditions are enough. All agents choose what is best at the prices, and the markets clear. $\blacksquare$

One remark on the words of the paper. If the arbitrageurs' derivative is zero exactly at an end of the interval (9'), the position is best, although none of the three cases (17) to (19) describes it as printed. So the theorem says that a competitive equilibrium exists.

## Part C. Two equilibria when the news and the shock fill intervals

The paper describes the ranges of $\delta_t$ and $u_1$ as intervals. In part A each takes two values. The example survives a small spread.

*Claim.* For small $\epsilon\gt0$ let the news have a symmetric distribution whose support is $[-1,1]$, and let $u_1$ have one whose support is $[1,17]$. As $\epsilon\to0$ let them converge weakly to the distributions of part A. Mixtures with weight $\epsilon$ on the uniform distribution are an example. Keep $\alpha$, $u_0$, $w_0$ and $p$. Then for all small $\epsilon$ there is a utility, increasing, strictly concave and with a continuous second derivative, for which the market has two equilibria, with $x_0=4$ and $x_0=6$.

*Proof.*

1. *Period 1.* The functions $f'$ for $\epsilon$ converge to $\tanh(\alpha y)$, uniformly on bounded sets and with their derivatives. So for $x_0\in\lbrace4,6\rbrace$ and $\varphi_0$ near its old value, equation (7') has a solution that is continuous in $(u,\varphi_0)$ and converges uniformly for $u\in[1,17]$ to the one for two-valued news. The same holds for $\varphi_1$, for $R_1$, for wealth and for $M$.

2. *Investors.* Fix $x_0$. For the two-valued laws let $h(\varphi_0)=\varphi_0-\tanh(\alpha(3-x_0))-qt$, where $t$ is the premium after the large shock and $q$ the weight of that state in (2'). As $\varphi_0$ rises, wealth and $x_1$ rise, so $t$ falls. The logarithm of the relative weight $e$ changes at the rate $\alpha(x_1-x_0)\frac{dt}{d\varphi_0}\lt0$, because the terms with $\frac{dx_1}{d\varphi_0}$ cancel by $t=\tanh(\alpha(17-x_1))$. So $q$ falls too, and $h$ rises at a rate above $1$. It therefore changes its sign strictly at the old $\varphi_0$. For small $\epsilon$ the left side of the investors' condition, divided in the same way, is uniformly close to $h$. So it has a zero close to the old $\varphi_0$.

3. *Collateral.* The premium $\varphi_1$ rises with $u_1$, so the largest loss is at $u_1=17$ as before. The condition was slack and stays so.

4. *Arbitrageurs.* In part A choose $U'$ with a continuous negative derivative, which four strictly decreasing values allow. Let $\psi_1$ and $\psi_2$ be smooth functions that are positive at the wealths $28$ and $26$ and vanish away from small neighbourhoods of them, which contain none of the other wealths of Step 5. Try $U'+a_1\psi_1+a_2\psi_2$. The two conditions (4') are linear in $(a_1,a_2)$. As $\epsilon\to0$ their matrix converges to a diagonal one with entries that are not zero, and the constant terms converge to $0$. So there is a solution that tends to $(0,0)$, and for small $\epsilon$ the new marginal utility is still positive and strictly decreasing on the range of wealth in use. $\blacksquare$
