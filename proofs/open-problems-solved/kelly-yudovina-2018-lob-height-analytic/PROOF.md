# The expected number of orders at each price of a book with two active prices

The question comes from Frank Kelly and Elena Yudovina, A Markov Model of a Limit Order Book, arXiv:1504.00579v4, pages 6 and 7. This text treats the book with two active prices and mirror-image order flow. The file `Main.lean` proves the steps 2 to 5 for a law with the properties that Step 1 gives. Step 1 is on paper only.

## The book

There are four prices $0,1,2,3$. At price $0$ there are endless bids, and at price $3$ endless asks. The active prices are $1$ and $2$. Let $B_1,B_2$ be the numbers of bids there and $A_1,A_2$ the numbers of asks.

- Bids arrive at the rate $\lambda_1$ with the limit $1$, at the rate $\lambda_2$ with the limit $2$, and at the rate $\Lambda$ with the limit $3$ or as market orders.
- Asks arrive at the rate $\lambda_1$ with the limit $2$, at the rate $\lambda_2$ with the limit $1$, and at the rate $\Lambda$ with the limit $0$ or as market orders.
- An arriving bid is matched with the lowest ask if this ask is not above its limit. Otherwise it waits. Asks are treated in the mirror image.

A bid never waits at or above a waiting ask. So there are three kinds of states:

- *Kind B:* $B_2\gt0$. Then $A_1=A_2=0$, and $B_1\ge0$ is free.
- *Kind M:* $B_2=A_1=0$, and $B_1,A_2\ge0$ are free.
- *Kind A:* $A_1\gt0$. Then $B_1=B_2=0$, and $A_2\ge0$ is free.

The mirror exchanges $B_1$ with $A_2$, $B_2$ with $A_1$, and the kinds B and A. All rates are positive, and $\lambda_1\lt\lambda_2+\Lambda$. Write

$$
S_1=\lambda_2+\Lambda,\quad S_2=\lambda_1+\lambda_2+\Lambda,\quad M_1=S_1-\lambda_1\gt0,\quad M_2=S_2-\lambda_2=\lambda_1+\Lambda,\quad\Delta=S_1S_2+\lambda_2M_1 .
$$

The moves of the bids are these.

- $B_2$ goes up at the rate $\lambda_2$ when there are no asks at the prices $1$ and $2$. It goes down at the rate $S_2$ when $B_2\gt0$, since every ask then takes the highest bid.
- $B_1$ goes up at the rate $\lambda_1$ when $A_1=0$. It goes down at the rate $S_1$ when $B_1\gt0$ and $B_2=0$.

## Step 1. There is exactly one stationary law, and its averages are finite

Every state leads to the empty book, and the empty book leads to every state. So there is at most one stationary law. Put $g=S_1-\frac{\lambda_1\lambda_2}{M_2}$. It is positive, because $(\lambda_2+\Lambda)(\lambda_1+\Lambda)\gt\lambda_1\lambda_2$. Take $h$ with $0\lt h\lt2$ and $h(\lambda_1+\lambda_2)\lt2g$, and let

$$
d=\frac{\lambda_1}{M_2}+\frac{h}{2},\qquad c=\frac{d\lambda_1}{M_2}+h,\qquad k=1-\frac{h}{2}.
$$

Define $V=\frac{1}{2}B_1^2+dB_1B_2+\frac{c}{2}B_2^2$ if there are no asks at the active prices, $V=\frac{1}{2}B_1^2-kB_1A_2+\frac{1}{2}A_2^2$ in the kind M, and the mirror image in the kind A. Where two definitions apply they agree. As $c,d\gt0$ and $0\lt k\lt1$, $V$ is positive except at the empty book, and it grows as the square of the number of orders.

The *drift* of $V$ is its expected change per unit of time. Up to a bounded part it is linear in the numbers of orders. We compute the linear part.

- *Kind B.* $B_1$ goes up at the rate $\lambda_1$, and $B_2$ goes up at $\lambda_2$ and down at $S_2$. This gives $\lambda_1(B_1+dB_2)-M_2(dB_1+cB_2)=-\frac{h}{2}M_2B_1-hM_2B_2$.
- *Only bids at price 1.* $B_1$ goes up at $\lambda_1$ and down at $S_1$, $B_2$ goes up at $\lambda_2$, and $A_2$ goes up at $\lambda_1$. This gives $\left(\lambda_1-S_1+\lambda_2d-\lambda_1k\right)B_1=\left(-g+\frac{h}{2}(\lambda_1+\lambda_2)\right)B_1$.
- *Kind M with $B_1,A_2\gt0$.* Both go up at $\lambda_1$ and down at $S_1$. This gives $-M_1(1-k)(B_1+A_2)=-\frac{h}{2}M_1(B_1+A_2)$.

The other states are mirror images. All coefficients are negative. For positive numbers $\sqrt{y}\le\sqrt{x}+\frac{y-x}{2\sqrt{x}}$, so the drift of $\sqrt{V}$ is at most the drift of $V$ divided by $2\sqrt{V}$. As $V$ grows as the square, the drift of $\sqrt{V}$ is below a negative constant outside a finite set. The jumps of $\sqrt{V}$ are bounded, and so are all rates. By a theorem of Hajek (1982) the chain has a stationary law under which $e^{r\sqrt{V}}$ has a finite average for some $r\gt0$. So all powers of the numbers of orders have finite averages.

Two things follow. First, for every polynomial $f$ of the numbers of orders the average drift of $f$ is $0$, since all sums converge absolutely. Second, the mirror image of the stationary law is stationary too, so by uniqueness it is the same law. From now on all averages are under this law.

## Step 2. The chances of the best prices

Let $x$ be the chance of the kind B, which by the mirror is also that of the kind A. The average drift of $B_1$ is $0$:

$$
\lambda_1(1-x)=S_1P(B_1\gt0,B_2=0).
$$

By the mirror $P(B_1\gt0,B_2=0)=P(A_2\gt0,A_1=0)=\frac{\lambda_1(1-x)}{S_1}$. So the chance of no ask at the active prices is $1-x-\frac{\lambda_1(1-x)}{S_1}=\frac{M_1(1-x)}{S_1}$. The average drift of $B_2$ is $0$:

$$
\lambda_2\frac{M_1(1-x)}{S_1}=S_2x,\qquad\text{so}\qquad x=\frac{\lambda_2M_1}{\Delta},\qquad1-x=\frac{S_1S_2}{\Delta}.
$$

## Step 3. The price 2

The drift of $\frac{1}{2}B_2^2$ is $\lambda_2(B_2+\frac{1}{2})$ when there are no active asks, plus $S_2(\frac{1}{2}-B_2)$ in the kind B. Its average is $0$. The two halves are equal by Step 2, so $(S_2-\lambda_2)E[B_2]=S_2x$ and

$$
E[B_2]=\frac{S_2x}{M_2}=\frac{\lambda_2S_2M_1}{M_2\Delta}.
$$

## Step 4. Three equations for the price 1

Split $E[B_1]=u_1+u_2+u_3$, where $u_1$ is the average of $B_1$ over the states with $B_2\gt0$ (and $0$ elsewhere), $u_2$ over those with $B_2=A_2=0$, and $u_3$ over those with $A_2\gt0$.

*The square of $B_1$.* The drift of $\frac{1}{2}B_1^2$ is $\lambda_1(B_1+\frac{1}{2})$ when $A_1=0$, plus $S_1(\frac{1}{2}-B_1)$ when $B_1\gt0$ and $B_2=0$. By Step 2 the two halves have the same average $\frac{1}{2}\lambda_1(1-x)$. This gives

$$
S_1(u_2+u_3)-\lambda_1(u_1+u_2+u_3)=\lambda_1(1-x).
$$

*The product $B_1B_2$.* When $B_1$ goes up, the product grows by $B_2$, and $B_1$ goes down only when $B_2=0$. When $B_2$ moves, the product changes by $B_1$: up at $\lambda_2$ when there are no active asks, down at $S_2$ in the kind B. This gives $\lambda_1E[B_2]+\lambda_2(u_1+u_2)-S_2u_1=0$, or

$$
M_2u_1-\lambda_2u_2=\lambda_1E[B_2].
$$

*The product $B_1A_2$.* It is not zero only in the kind M. $B_1$ goes up at $\lambda_1$ when $A_1=0$, and this adds $A_2$. $A_2$ goes up at $\lambda_1$ when $B_2=0$, and this adds $B_1$. Each goes down at $S_1$ in the kind M. By the mirror the average of $A_2$ over the states with $A_1=0$ is the average of $B_1$ over those with $B_2=0$, which is $u_2+u_3$, and the average of $A_2$ over those with $B_1\gt0$ is $u_3$. So $2\lambda_1(u_2+u_3)=2S_1u_3$, or

$$
\lambda_1u_2=M_1u_3 .
$$

## Step 5. The solution

By the third equation $M_1(u_2+u_3)=(M_1+\lambda_1)u_2=S_1u_2$. So the first two equations become

$$
-\lambda_1u_1+S_1u_2=\lambda_1\frac{S_1S_2}{\Delta},\qquad M_2u_1-\lambda_2u_2=\frac{\lambda_1\lambda_2S_2M_1}{M_2\Delta}.
$$

The determinant is $M_2S_1-\lambda_1\lambda_2=(\lambda_1+\Lambda)(\lambda_2+\Lambda)-\lambda_1\lambda_2=\Lambda S_2\gt0$. With $M_1+M_2=\lambda_2+2\Lambda$ we get

$$
u_1=\frac{\lambda_1\lambda_2S_1(\lambda_2+2\Lambda)}{\Lambda M_2\Delta},\qquad u_2=\frac{\lambda_1(M_2^2S_1+\lambda_1\lambda_2M_1)}{\Lambda M_2\Delta},\qquad u_3=\frac{\lambda_1}{M_1}u_2 .
$$

Because $u_2+u_3=\frac{S_1}{M_1}u_2$, the sum is

$$
E[B_1]=\frac{\lambda_1S_1}{\Lambda M_2\Delta}\left(\lambda_2(\lambda_2+2\Lambda)+\frac{M_2^2S_1+\lambda_1\lambda_2M_1}{M_1}\right).
$$

By the mirror $E[A_2]=E[B_1]$ and $E[A_1]=E[B_2]$. $\blacksquare$

## What stays open

Let $p$ be the chance that both active prices are empty. The chance of the kind M with $A_2=0$ and $B_1\gt0$ is then $\frac{M_1M_2}{\Delta}-p$, and the chance that $B_1$ and $A_2$ are both positive is $\frac{\lambda_1S_2-M_1M_2}{\Delta}+p$. So the joint law of the highest bid and the lowest ask is known once $p$ is. We have no formula for $p$. For $\lambda_1=\lambda_2=1$ and $\Lambda=2$ a computation gives about $0.244076$.
