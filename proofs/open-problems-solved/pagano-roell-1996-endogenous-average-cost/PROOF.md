# With an insider who chooses, noise traders do not pay more in the transparent auction

The question comes from Marco Pagano and Ailsa Röell, Transparency and Liquidity, Journal of Finance 51(2), 1996, page 597. This text proves the theorem for all laws. The file [General.lean](General.lean) proves it in Lean for all these laws. The file [Main.lean](Main.lean) is an earlier version for laws with finitely many values and order sizes.

## Setting

The value $v$ of the asset has a symmetric law with the mean $0$. There are $m\ge1$ noise traders. Their orders are independent, with one symmetric law $F$. One insider sees $v$ and sends one order $X$. An order $x\gt0$ buys, $x\lt0$ sells, and $x=0$ is no trade. The insider may choose at random, and the order at $-v$ has the law of minus the order at $v$.

- *Dealer market.* The price of an order $x$ is the expected value of $v$ given this one order.
- *Transparent auction.* The price of all orders is the expected value of $v$ given all $m+1$ orders without names.

Where these expectations are not defined, prices are arbitrary. In each market let $P(x)$ be the price that the insider expects for the order $x$, and $c(x)=xP(x)$ the expected cost. In an *equilibrium* the order $X$ maximizes $xv-c(x)$ for every $v$. Write $U(v)$ for the largest value. As $x=0$ costs nothing, $U(v)\ge0$. We assume that the averages of $|vX|$ and of the size of a noise order are finite. The letters $A$ and $D$ mark the auction and the dealer market.

*Theorem.* For every equilibrium of the auction and every equilibrium of the dealer market, the average expected cost of a noise trader is not higher in the auction.

*The idea.* The noise traders lose what the insider gains, so we compare the profits of the insider. At each order size we bound the profit by the cost at this size. An insider who moves to sizes that are cheaper in the auction makes no more there than the insider makes at these sizes in the dealer market. At all other sizes the auction is dearer, and nothing is gained there either.

*Notation.* Take one measure on the order sizes with respect to which $F$ and the laws of the insider's orders in both markets have densities. For laws with finitely many sizes this is counting, and densities are probabilities. Let $f(x)$ be the density of $F$, $h(x)$ that of the insider's orders and $q(x)$ that of $v$ carried by these orders, so that $\frac{q(x)}{h(x)}$ is the mean of $v$ given that the insider sends $x$. All statements at a size $x$ are meant up to a set of sizes without weight. Let

$$\pi(x)=xq(x)-c(x)h(x)$$

be the profit that the insider makes at the size $x$. The expected profit is $\Pi=\int\pi(x)dx$.

## Step 0. Signs, and the cost of the noise traders

*Signs.* If $x$ is best at $v$ and $x'$ at $v'$, adding the two conditions gives $(x'-x)(v'-v)\ge0$. Let $v\gt0$, and let $X$ and $X'$ be two independent orders of the insider at $v$. Then $-X'$ is a best order at $-v$, so $X+X'\ge0$. Hence $X\ge0$, because otherwise both could be negative. So the insider buys at $v\gt0$ and sells at $v\lt0$, and

$$xq(x)\ge0\qquad\text{for all }x.\tag{1}$$

*Costs.* Prices are conditional means of $v$. So the expected payment of all traders together is the mean of $v$ times the sum of all orders, and this is the mean of $vX$, because the noise orders do not depend on $v$. So $m$ times the average expected cost of a noise trader is the expected profit $\Pi$ of the insider. We must show $\Pi^A\le\Pi^D$.

## Step 1. The dealer market

An order of the size $x$ comes from the insider with the weight $h(x)$ and from a noise trader with the weight $mf(x)$. So $P^D(x)(h+mf)=q$ where $h+mf\gt0$. Multiplying by $x$ gives $hc^D+mfc^D=xq$, that is

$$\pi^D(x)=mf(x)c^D(x).\tag{2}$$

By (1), $c^D(x)\ge0$ where $h+mf\gt0$, so $\pi^D(x)\ge0$ there. Where $h=f=0$, both sides of (2) are $0$.

## Step 2. The auction

We show

$$\pi^A(x)\le mf(x)c^A(x)\qquad\text{at every }x\text{ with }h(x)\gt0.\tag{3}$$

If $f(x)=0$, the order shows that it is from the insider. The price is $\frac{q(x)}{h(x)}$, and both sides are $0$. Let $f(x)\gt0$, let $Y_1,\ldots,Y_m$ be the noise orders, and put $r=\frac{h}{f}$ and $s=\frac{q}{f}$. The market makers see $m+1$ orders. That the order $z_i$ is the insider's has a weight in proportion to $r(z_i)$, so the price is

$$\frac{s(x)+\sum_js(Y_j)}{r(x)+R},\qquad R=\sum_jr(Y_j).$$

By symmetry $r$ is even and $s$ is odd. If all $Y_j$ change their signs, the chance is the same, $R$ stays and $\sum_js(Y_j)$ changes its sign. So this sum drops out of the mean, and

$$P^A(x)=s(x)E\left[\frac{1}{r(x)+R}\right].$$

The function $\frac{1}{r+R}$ is convex in $R$ and decreasing, and $E[R]=m\int_{f\gt0}h(x)dx\le m$. By the inequality of Jensen $E[\frac{1}{r(x)+R}]\ge\frac{1}{r(x)+m}$. With (1)

$$c^A(x)=xP^A(x)\ge\frac{xs(x)}{r(x)+m}=\frac{xq(x)}{h(x)+mf(x)}.$$

So $c^A(x)(h+mf)\ge xq$, and this is (3). At a size with $h(x)=0$ in the auction, $\pi^A(x)=0$.

## Step 3. The comparison

Let $J$ be the set of sizes with $c^A(x)\lt c^D(x)$.

*(a) Sizes in $J$.* We show $\pi^A(x)\le\pi^D(x)$ for $x$ in $J$. If the insider uses $x$ in the auction, then by (3) and (2)

$$\pi^A(x)\le mf(x)c^A(x)\le mf(x)c^D(x)=\pi^D(x).$$

If not, $\pi^A(x)=0\le\pi^D(x)$ by Step 1.

*(b) Sizes outside $J$.* If the insider with the value $v$ uses $x$ outside $J$ in the auction, then

$$U^A(v)=xv-c^A(x)\le xv-c^D(x)\le U^D(v).$$

*(c) Who uses $J$ in the dealer market uses only $J$ in the auction.* Let the insider with the value $v$ use some $j$ in $J$ in the dealer market. For every $x$ outside $J$

$$xv-c^A(x)\le xv-c^D(x)\le U^D(v)=jv-c^D(j)\lt jv-c^A(j)\le U^A(v).$$

So $x$ is not best in the auction.

*The end.* Let $a(v)$ and $d(v)$ be the chances that the insider with the value $v$ sends an order in $J$, in the auction and in the dealer market. By (c), $d(v)\gt0$ implies $a(v)=1$. So $a(v)\ge d(v)$ for all $v$. The profit made at sizes outside $J$ is the mean of $(1-a(v))U^A(v)$ in the auction and of $(1-d(v))U^D(v)$ in the dealer market. Hence

$$\Pi^A=\int_J\pi^A(x)dx+E[(1-a(v))U^A(v)]\le\int_J\pi^D(x)dx+E[(1-a(v))U^D(v)]\le\int_J\pi^D(x)dx+E[(1-d(v))U^D(v)]=\Pi^D.$$

The first inequality is (a) and (b), the second uses $a\ge d$ and $U^D\ge0$. $\blacksquare$

## What is used

The proof uses one insider with one order, independent and symmetric noise orders, symmetric strategies and prices that are conditional means. It uses nothing about the shape of the laws, and nothing about prices after orders that do not occur. If the insider has only a signal about the value, replace $v$ by its mean given the signal. We do not show that equilibria exist.
