# A market scoring rule game without discounting that has no equilibrium

The question is from Michael Ostrovsky, Information Aggregation in Dynamic Markets With Strategic Traders, Econometrica 80(6), 2012, footnote 11 on page 2607 and page 2616. The Lean files are [Main.lean](Main.lean) for finitely many predictions and [Interval.lean](Interval.lean) for a bounded set of predictions, an interval for instance. This text follows the same route in words. The constants are a little different from those in Lean.

## The market

Three traders move in turn: 1, 2, 3, 1, 2, 3, and so on without end. Trader $i$ sees $a_i$. The $a_i$ are independent, and each is $0$ or $1$ with the chance $\frac{1}{2}$. The claim is worth $X=a_1a_2a_3$. The first price is $\frac{1}{4}$. A trader who moves the price from $p$ to $q$ is paid

$$
(X-p)^2-(X-q)^2=p^2-q^2+2X(q-p).
$$

The allowed prices are a bounded Borel set $Y$ that contains $0$, $d=\frac{1}{200}$, $\frac{1}{4}$ and $1$.

Let $u_i(t)$ be the expected sum of what trader $i$ is paid in the first $t$ moves. In an equilibrium $u_i(t)$ has a limit $L_i$ for each $i$, and no other strategy for which the limit exists gives more. There is no discounting.

*Theorem.* There is no equilibrium, whether or not traders choose at random.

Suppose there is one. Everything below leads to a contradiction. We write $y(t)$ for the price before move $t$, and $E_{111}$ and $P_{111}$ for the expectation and the probability when all three signals are $1$. Let $e\gt0$ be small. Take $t$ so late that $|u_i(s)-L_i|\le e$ for all $i$ and all $s\ge t$. We call such moves late. A trader *holds* when leaving the price where it is. This is always allowed, because $\frac{1}{4}$ and all later prices lie in $Y$. Every deviation below ends with holding for ever. Its sum of payments is then constant from some move on, so the limit exists and the comparison is allowed.

## Step 1: late in the game little can be gained

Let a trader follow the strategy up to a late own move, choose one other price there, and hold from then on. The other price may depend on the signal and on what has happened. This gives at most $L_i$, and $u_i$ before that move is at least $L_i-e$. So the expected gain of that one move is at most $e$. We use this in two ways.

(a) A trader with $a_i=0$ knows that $X=0$ and can move to $0$, which gains $y^2$. Hence $E[y(t)^2; a_i=0]\le e$. Here and below, $E[f;A]$ is the expectation of $f$ counted only where $A$ holds.

(b) A trader with $a_i=1$ can move to a price $g$ when some event $A$ has happened that this trader sees. Hence $E[(X-y)^2-(X-g)^2; A,\ a_i=1]\le e$.

## Step 2: when all signals are 1, late prices are mostly near 1

*A very low price is rare.* Take $g=d$ in (b) and let $A$ be the event $y\lt\frac{d}{2}$. If $X=1$, the gain is

$$
(1-y)^2-(1-d)^2=(d-y)(2-d-y)\ge\frac{d}{2}\left(2-\frac{3d}{2}\right).
$$

If $X=0$, it is $y^2-d^2\ge-d^2$. Given $a_i=1$, one state has $X=1$ and three have $X=0$, each of the four with the probability $\frac{1}{8}$. So

$$
P_{111}\left(y(t)\lt\frac{d}{2}\right)\le\frac{3d^2+8e}{\frac{d}{2}\left(2-\frac{3d}{2}\right)}=\frac{12}{797}+O(e)\lt\frac{1}{60}
$$

for $e$ small enough. This holds at every late move, since in the state 111 every trader has the signal $1$.

*Otherwise the price is near 1.* Take three late moves in a row and let $G$ be the event that $y\ge\frac{d}{2}$ before each of them. Then $P_{111}(G)\ge1-\frac{3}{60}=\frac{19}{20}$. Let $i$ be the trader who makes the third move. Every other trader $j$ has made one of the first two. By (a), at that move the event "$a_j=0$ and $y\ge\frac{d}{2}$" has a probability of at most $\frac{4e}{d^2}$. So the event "$G$, and $a_j=0$ for some $j\ne i$" has a probability of at most $\frac{8e}{d^2}$. At the third move trader $i$ sees whether $G$ has happened. Take $g=1$ in (b) on the event $G$. If $X=1$, the gain is $(1-y)^2$. If $X=0$, it is $y^2-1\ge-1$. Hence

$$
\frac{1}{8}E_{111}\left[(1-y)^2; G\right]\le e+\frac{8e}{d^2}.
$$

Since $y^2\ge1-2|1-y|$, it follows with the Cauchy-Schwarz inequality that at the third move

$$
E_{111}[y^2]\ge P_{111}(G)-O(\sqrt{e})\ge\frac{19}{20}-O(\sqrt{e}).
$$

The first of the three moves can be any late move, so this holds at every move that is late enough.

## Step 3: play as if the signal were 1, then correct the price

Let $K$ be a number of full rounds after which all moves are late enough for Step 2. Split what trader $i$ is paid in these rounds into

$$
u_i=A_i+B_i,
$$

where $A_i$ counts the states with $a_i=1$ and $B_i$ those with $a_i=0$.

*First deviation.* With $a_i=1$ hold from the start. With $a_i=0$ play as always for $K$ rounds and then hold. This gives $B_i$. So $B_i\le L_i\le A_i+B_i+e$, and therefore $A_i\ge-e$.

*Second deviation.* With $a_i=1$ play as always for $K$ rounds and then hold. This gives $A_i$. With $a_i=0$ play for $K$ rounds exactly as one would with $a_i=1$, at the next own move choose the price $0$, and then hold.

The others do not see $a_i$, and their signals are independent of it. So for given signals of the others, the prices in the second case have the same law as in the state with $a_i=1$. Only the value of the claim is different, and only when both others have the signal $1$: then it is $0$ instead of $1$. By the formula for the payment, the trader is then paid $2D_i$ less in the $K$ rounds, where $D_i$ is the sum of the price changes that trader $i$ has made. That state has the probability $\frac{1}{8}$. The last correction gains the square of the price that stands there. We count it only when both others have the signal $1$. In the other states it is not negative. With $y_i$ for the price before trader $i$'s move in round $K+1$, the second deviation gives at least

$$
A_i+A_i+\frac{1}{8}E_{111}\left[y_i^2-2D_i\right].
$$

This is at most $L_i$, and $A_i\ge-e$. So

$$
L_i\ge\frac{1}{8}E_{111}\left[y_i^2-2D_i\right]-2e.
$$

## Step 4: the three together want more than there is

All price changes in the $K$ rounds add up to the price after them less the first price, and the price after them is $y_1$. So $D_1+D_2+D_3=y_1-\frac{1}{4}$, and

$$
L_1+L_2+L_3\ge\frac{1}{8}E_{111}\left[y_1^2-2y_1+y_2^2+y_3^2+\frac{1}{2}\right]-6e.
$$

Here $y_1^2-2y_1\ge-1$, and by Step 2 the expectations of $y_2^2$ and $y_3^2$ are at least $\frac{19}{20}-O(\sqrt{e})$. The right side is therefore at least

$$
\frac{1}{8}\left(-1+\frac{19}{10}+\frac{1}{2}\right)-O(\sqrt{e})=\frac{7}{40}-O(\sqrt{e}).
$$

On the other side, the payments of all three add up to $(X-\frac{1}{4})^2$ less the square that is left at the end. So

$$
L_1+L_2+L_3\le E\left[\left(X-\frac{1}{4}\right)^2\right]=\frac{1}{8}\cdot\frac{9}{16}+\frac{7}{8}\cdot\frac{1}{16}=\frac{1}{8}.
$$

Since $\frac{7}{40}\gt\frac{1}{8}$, a small enough $e$ gives a contradiction. $\blacksquare$

## Remarks

The interval $[l,u]$ with $l\le0$ and $u\ge1$ is a bounded Borel set that contains the four numbers, and so is every grid on $[0,1]$ with the step $\frac{1}{200k}$. On an infinite set $Y$ strategies are measurable in the history. The deviations above are measurable, since each is built from the given strategy, fixed prices, and events that depend on the past prices in a measurable way.

If only $0$ and $1$ are allowed, Step 2 has no small price $d$ to push a low price up to, and the proof does not apply. An equilibrium in which the price goes to $0$ and stays there can then exist. This is on paper only.
