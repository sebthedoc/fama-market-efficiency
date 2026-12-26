# All fee equilibria when trade directions are partly hidden

The question is Remark 3 of Yuki Nakamura, The Privacy Subsidy in Glosten-Milgrom, arXiv:2605.19742v4, page 6. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## The model

The value is $v_H$ or $v_L$ with probability $\frac{1}{2}$ each, and $\Delta=v_H-v_L\gt0$. An informed trader arrives with probability $\mu\in(0,1)$ and knows the value. A noise trader arrives with probability $1-\mu$ and buys or sells with probability $\frac{1}{2}$ each. The dealer sees the direction of a trade, but with probability $\eta\in\left[0,\frac{1}{2}\right]$ the wrong one. The ask is the expected value after a seen purchase, the bid that after a seen sale. A purchase takes place at the ask and a sale at the bid. Every trade costs the fee $f\ge0$, which goes to the dealer's pool. Noise traders always trade.

The informed trader chooses whether to take part, and staying out gives $0$. Let $q$ be the probability of taking part.

## Prices for a given $q$

Among the trades that take place the share of informed ones is

$$
m(q)=\frac{\mu q}{\mu q+1-\mu}.
$$

It rises strictly from $0$ at $q=0$ to $\mu$ at $q=1$. Put $s(q)=m(q)(1-2\eta)$. If the value is $v_H$, informed traders buy, and a trade is seen as a purchase with probability

$$
\frac{1+m(q)}{2}(1-\eta)+\frac{1-m(q)}{2}\eta=\frac{1+s(q)}{2}.
$$

If the value is $v_L$, it is $\frac{1-s(q)}{2}$. By Bayes' rule the ask is $\frac{v_H+v_L}{2}+\frac{s(q)}{2}\Delta$ and the bid is $\frac{v_H+v_L}{2}-\frac{s(q)}{2}\Delta$. The spread is $s(q)\Delta$.

*Payoffs for one trade, after the fee.*

- An informed trader who trades in the right direction gets $g(q)-f$ with $g(q)=\frac{1-s(q)}{2}\Delta$.
- In the wrong direction the payoff is $-\frac{1+s(q)}{2}\Delta-f\lt0$. This is worse than staying out.
- A noise trader gets $-\frac{s(q)}{2}\Delta-f$.
- The dealer gets $f-m(q)\eta\Delta$. The three, weighted by their shares, add up to $0$.

An *equilibrium* at the fee $f$ is a $q$ that is a best choice at the prices for this $q$. This means $g(q)\ge f$ if $q\gt0$, and $g(q)\le f$ if $q\lt1$.

## The equilibria

Let $f_1=g(1)=\frac{1-\mu(1-2\eta)}{2}\Delta$ and $f_2=g(0)=\frac{\Delta}{2}$.

*Let* $\eta\lt\frac{1}{2}$. Then $s$ rises strictly in $q$, and $g$ falls strictly and continuously from $f_2$ to $f_1$.

1. If $f\le f_1$, then $q=1$ is an equilibrium. For $q\lt1$ we have $g(q)\gt f_1\ge f$, so no such $q$ is one.
2. If $f\ge f_2$, then $q=0$ is an equilibrium. For $q\gt0$ we have $g(q)\lt f_2\le f$, so no such $q$ is one.
3. If $f_1\lt f\lt f_2$, then $q=1$ and $q=0$ are not equilibria, and $0\lt q\lt1$ is one exactly when $g(q)=f$. There is one such $q$. The equation says $s(q)=1-\frac{2f}{\Delta}$, so $m(q)=\frac{\Delta-2f}{(1-2\eta)\Delta}$, and from $\frac{q\mu}{1-\mu}=\frac{m}{1-m}$

$$
q=\frac{1-\mu}{\mu}\cdot\frac{\Delta-2f}{2f-2\eta\Delta}.
$$

*Let* $\eta=\frac{1}{2}$. Then $s=0$ and $g(q)=\frac{\Delta}{2}$ for all $q$. The only equilibrium is $q=1$ for $f\lt\frac{\Delta}{2}$ and $q=0$ for $f\gt\frac{\Delta}{2}$. At $f=\frac{\Delta}{2}$ every $q$ is one.

## The fee that pays for the privacy

With all informed traders present the dealer loses $\mu\eta\Delta$ on a trade without a fee. Let $f^\ast=\mu\eta\Delta$. Then

$$
f_1-f^\ast=\frac{1-\mu+2\mu\eta}{2}\Delta-\mu\eta\Delta=\frac{1-\mu}{2}\Delta\gt0.
$$

So at the fee $f^\ast$ the only equilibrium is $q=1$ (also for $\eta=\frac{1}{2}$, where $f_1=f_2$). The dealer gets $0$, an informed trader $\frac{1-\mu}{2}\Delta$ and a noise trader $-\frac{\mu}{2}\Delta$. These are the payoffs for $\eta=0$ and $f=0$, the market without privacy.

*No other fee breaks even.* If $f\lt f^\ast$, then $q=1$ and the dealer gets $f-f^\ast\lt0$. If $f\gt f^\ast$, then $m(q)\le\mu$ in any equilibrium, and the dealer gets at least $f-\mu\eta\Delta\gt0$.

## The informed trader may act differently for the two values

Let the probability of taking part be $q_H$ if the value is $v_H$ and $q_L$ if it is $v_L$. Put $x=\mu q_H$, $y=\mu q_L$ and $a=\frac{1-\mu}{2}\gt0$. By Bayes' rule the gain before the fee, divided by $\Delta$, is

$$
G_H=\frac{a+y\eta}{(a+y\eta)+(a+x(1-\eta))},\qquad G_L=\frac{a+x\eta}{(a+x\eta)+(a+y(1-\eta))}.
$$

The first is the chance of $v_L$ after a seen purchase, the second that of $v_H$ after a seen sale. Suppose that $x\gt y$. Then

$$
(a+y\eta)(a+y(1-\eta))\lt(a+x\eta)(a+x(1-\eta)),
$$

which is the same as $G_H\lt G_L$. In an equilibrium $q_H\gt q_L$ would give $G_H\Delta\ge f$, since $q_H\gt0$, and $G_L\Delta\le f$, since $q_L\lt1$. Together $G_L\le G_H$, a contradiction. The case $q_H\lt q_L$ is the same with the two values exchanged. So $q_H=q_L$ in every equilibrium, and the list above is complete. $\blacksquare$

## Numbers

For $v_L=100$, $v_H=110$, $\mu=\frac{1}{2}$ and $\eta=\frac{1}{4}$ we have $f^\ast=1.25$, $f_1=3.75$ and $f_2=5$. At $f=4.25$ the equilibrium is $q=\frac{3}{7}$, with $m=\frac{3}{10}$ and the spread $1.50$. The dealer's pool then gets $4.25-0.75=3.50$ on a trade.
