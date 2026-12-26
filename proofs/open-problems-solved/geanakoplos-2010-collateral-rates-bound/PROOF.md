# An equilibrium with S - 1 traded collateral rates

The question is a sentence on page 22 of John Geanakoplos, The Leverage Cycle, Cowles Foundation Discussion Paper 1715, July 2009 (published in NBER Macroeconomics Annual 2009). It conjectures that the number of traded collateral rates will robustly be much less than the number of states or of agent types. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## The model

There are two dates. At the second one of the states $s=1,\dots,S$ occurs, and the asset pays $d_s$, with $0\lt d_1\lt\dots\lt d_S$. Type $h$ gives the state $s$ the probability $b_h(s)$. All types are risk neutral, do not discount, and take prices as given. Each has an endowment of goods and of the asset at the first date. The total supply of the asset is $1$. Goods can be stored without cost.

A loan $j\ge0$ promises $j$ in every state. It is secured by one unit of the asset and pays $\min(j,d_s)$. One unit of the asset can secure one loan. Let $p$ be the price of the asset and $q(j)$ the price of loan $j$, that is the amount lent. The collateral rate is $\frac{p}{q(j)}$.

For type $h$ let $m_h(j)$ be the expected value of $\min(j,d)$ and $v_h(j)$ that of $\max(d-j,0)$. Everything is linear, so a type puts its wealth into the activities with the largest expected return for one unit of goods:

- to consume or to store: $1$,
- to lend on $j$: $\frac{m_h(j)}{q(j)}$,
- to buy the asset with loan $j$: $\frac{v_h(j)}{p-q(j)}$, where $j=0$ is a purchase without a loan.

## The example

Let $d_s=s$, and let type $l$ be sure of state $l$, for $l=1,\dots,S$. Type $1$ owns the asset and $S$ units of goods. The types $l=2,\dots,S-1$ have $w_l=\frac{1}{S^2}$ goods. Type $S$ has $w_S$ goods, to be given below. The prices are

$$
p=\frac{S+1}{2},\qquad q(j)=j\text{ for }j\le1,\qquad q(j)=\frac{j+1}{2}\text{ for }1\le j\le S,\qquad q(j)=p\text{ for }j\ge S.
$$

*Trade.* For $2\le l\le S-1$ type $l$ lends all its goods on loan $l$. This makes $n_l=\frac{w_l}{q(l)}$ loans. Type $1$ lends on $n_1=1-\sum_{l=2}^{S-1}n_l\gt0$ loans with the promise $1$. Type $S$ buys the whole asset and takes all these loans, one for each unit. For this it needs

$$
w_S=p-\sum_{l=1}^{S-1}n_lq(l)=\frac{S-1}{2}-\sum_{l=2}^{S-1}w_l\frac{l-1}{l+1}\gt0
$$

goods of its own. Type $1$ sells the asset, lends $n_1$ and stores the rest. All markets clear. The loans $1,\dots,S-1$ are traded, each between two different types, and their rates $\frac{p}{q(l)}$ are all different and above $1$.

*Type* $S$ *does the best it can.* With a loan $1\le j\lt S$ the return is $\frac{S-j}{p-q(j)}=2$, the same for all of them. With $j\lt1$ it is $\frac{S-j}{p-j}$, which rises in $j$ and is below $2$. Lending returns at most $\frac{S}{p}\lt2$, and storing $1$.

*Type* $l\lt S$ *does the best it can.*

- *Lending.* For $j\le1$ the return is $1$. For $1\le j\le l$ it is $\frac{2j}{j+1}$, which rises strictly. For $j\ge l$ it is $\frac{l}{q(j)}$, which falls strictly up to $j=S$. So the best loan is $j=l$, with the return $R_l=\frac{2l}{l+1}$. For $l\ge2$ this is above $1$, and no other loan is as good. For $l=1$ it is $1$, the same as storing.
- *Buying with a loan* $1\le j\lt l$. The return $\frac{2(l-j)}{S-j}$ falls in $j$, so it is at most $\frac{2(l-1)}{S-1}$. This is below $R_l$, because $(l-1)(l+1)\lt l^2\le l(S-1)$. With $j\ge l$ the return is $0$.
- *Buying with* $j\lt1$. The return $\frac{l-j}{p-j}$ is monotone in $j$. So it is at most the larger of $\frac{l-1}{p-1}=\frac{2(l-1)}{S-1}$, which was just treated, and $\frac{l}{p}\lt\frac{l}{q(l)}=R_l$.

So this is an equilibrium with $S-1$ traded rates.

## An open set of economies

Now let payoffs, beliefs and endowments be close to those of the example. All beliefs may give every state a positive probability. For $x\in(0,1)$ put

$$
p=d_1+xv_S(d_1),\qquad q(j)=j\text{ for }j\le d_1,\qquad q(j)=p-xv_S(j)\text{ for }j\ge d_1.
$$

In the example $x=\frac{1}{2}$ gives the prices above. By this choice type $S$ gets the return $\frac{1}{x}$ from a purchase with any loan $d_1\le j\lt d_S$.

*Best choices.* Between two neighbouring numbers of $0,d_1,\dots,d_S$ the functions $m_h$, $v_h$ and $q$ are affine in $j$. So each return is a quotient of two affine functions and monotone there, and its largest values are at the ends. (For purchases with a loan between $d_{S-1}$ and $d_S$, both $v_l(j)$ and $v_S(j)$ are multiples of $d_S-j$, so the return is constant and equals that at $d_{S-1}$.) So only finitely many returns have to be compared, and they are continuous in the data and in $x$. All comparisons that were strict in the example stay strict nearby:

- type $l$ with $2\le l\le S-1$ wants to lend on $d_l$ only,
- type $S$ wants to buy with loans $d_1\le j\lt d_S$,
- type $1$ wants to store or to lend on promises $j\le d_1$, and both return exactly $1$.

*Clearing.* Let $W_l$ be the wealth of type $l$, the endowment of goods and $p$ times that of the asset. Type $l$ lends on $n_l=\frac{W_l}{q(d_l)}$ loans, for $2\le l\le S-1$, and $n_1=1-\sum_{l=2}^{S-1}n_l$. The markets clear if type $S$ can pay for the rest:

$$
p-\sum_{l=1}^{S-1}n_lq(d_l)=W_S.
$$

This is one equation for $x$. In the example the difference of its two sides has the derivative

$$
(S-1)-\sum_{l=2}^{S-1}\frac{w_l(l-1)}{q(l)^2}\gt0
$$

in $x$. So the difference changes sign near $x=\frac{1}{2}$, and it still does so for data that are close enough. This gives a solution $x$ close to $\frac{1}{2}$. There $n_1$ and the stored goods of type $1$ are still positive, and the $S-1$ rates $\frac{p}{q(d_l)}$ are still different. So every economy near the example has an equilibrium in which $S-1$ different collateral rates are traded. $\blacksquare$

## What follows for the conjecture

If the number of traded rates were robustly at most $cS$ for all large $S$, with a fixed $c\lt1$, this would fail as soon as $S-1\gt cS$. The number of types is also $S$. Other equilibria of the same economies are not excluded.

The match between lenders and loans, in which each lender takes the largest promise it thinks safe, is close to that of François Geerolf, Leverage and Disagreement, 2018, where states and types form a continuum.
