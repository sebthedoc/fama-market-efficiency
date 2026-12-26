# A game with two states and two optimal martingale measures

The question comes from Pierre Cardaliaguet and Catherine Rainer, On a Continuous-Time Game with Incomplete Information, Mathematics of Operations Research 34(4), 2009; we quote arXiv:0810.0220v1, page 39: "In our 2-dimensional examples, the optimal martingale measure is unique. Is this always the case when I = 2 ?" The answer is no. The file `Main.lean` proves the statements 1 to 4 below.

## Setting

There are two states, 0 and 1, and $p$ in $[0,1]$ is the chance of state 1. Time runs from $0$ to $1$. The informed player chooses $u$ in $[0,1]$ and wants to pay little. The other player chooses $v$ in $[0,1]$ and wants to get much. The payoffs per unit of time are

$$
\ell_0(u,v)=5u^2+12v^4-16v^3,\qquad \ell_1(u,v)=5u^2-10u+12v^4-32v^3+24v^2+1 .
$$

They are continuous and do not depend on time. Write $\ell(p,u,v)=(1-p)\ell_0(u,v)+p\ell_1(u,v)$.

An *admissible law* is the law of a random path $p(t)$ with values in $[0,1]$ that is continuous from the right and has limits from the left, equals the prior $p_0$ before time $0$, is a martingale, and has $p(1)=0$ or $p(1)=1$. A jump at time $0$ and a jump at time $1$ are allowed. The article proves (its formula 0.4) that the value of the game is the lowest cost

$$
E\int_0^1H(p(t))dt
$$

over the admissible laws, where $H(p)$ is the common value of the two orders of minimum and maximum of $\ell(p,u,v)$. A law with the lowest cost is an *optimal martingale measure*. We take $p_0=\frac{1}{4}$.

## Step 1. The condition of Isaacs and the function H

Let $g(p)=-4p^4+8p^3+p$. Its derivative is $g'(p)=-16p^3+24p^2+1$, and $g''(p)=48p(1-p)\ge0$ on $[0,1]$. So $g$ is convex there. We have

$$
g(v)-vg'(v)=12v^4-16v^3,\qquad g(v)+(1-v)g'(v)=12v^4-32v^3+24v^2+1 .
$$

The first is the part of $\ell_0$ with $v$, and the second is the part of $\ell_1$ with $v$. Therefore

$$
\ell(p,u,v)=\left(5u^2-10up\right)+\left(g(v)+g'(v)(p-v)\right).
$$

The first bracket is $5(u-p)^2-5p^2$. Its minimum over $u$ is $-5p^2$, at $u=p$. The second bracket is the height at $p$ of the tangent to $g$ at $v$. As $g$ is convex, this is at most $g(p)$, with equality at $v=p$. Hence for all $u$ and $v$ in $[0,1]$

$$
\ell(p,p,v)\le g(p)-5p^2\le\ell(p,u,p).
$$

So $(p,p)$ is a saddle point, both orders of minimum and maximum give the same value, and

$$
H(p)=g(p)-5p^2=-4p^4+8p^3-5p^2+p=p(1-p)(2p-1)^2 .
$$

## Step 2. Where H is zero

On $[0,1]$ all factors of $H$ are at least $0$. So $H\ge0$ there, and $H(p)=0$ only for $p=0$, $p=\frac{1}{2}$ and $p=1$. On no interval is $H$ a straight line, because it is a polynomial of degree 4: if it agreed with a straight line on an interval, the difference would be a polynomial of degree 4 with infinitely many zeros.

## Step 3. Two admissible laws with the cost 0

*Law A.* At time $0$ the belief jumps to $0$ or to $\frac{1}{2}$, each with the chance $\frac{1}{2}$. It stays there until time $1$. At time $1$ the belief $\frac{1}{2}$ jumps to $0$ or to $1$, each with the chance $\frac{1}{2}$, and the belief $0$ stays.

*Law B.* At time $0$ the belief jumps to $0$ with the chance $\frac{3}{4}$ and to $1$ with the chance $\frac{1}{4}$. It stays there up to and including time $1$.

Both paths are constant between the jumps, are continuous from the right and end at $0$ or $1$. Both are martingales, since each jump has the mean of the place it starts from:

$$
\frac{1}{2}\cdot0+\frac{1}{2}\cdot\frac{1}{2}=\frac{1}{4},\qquad \frac{1}{2}\cdot0+\frac{1}{2}\cdot1=\frac{1}{2},\qquad \frac{3}{4}\cdot0+\frac{1}{4}\cdot1=\frac{1}{4}.
$$

So both laws are admissible. From time $0$ on and before time $1$ the belief is at $0$, $\frac{1}{2}$ or $1$, where $H$ is zero. The single time $1$ does not count in the integral. Both costs are $0$.

## Step 4. Both are optimal, and they differ

Under every admissible law the belief is in $[0,1]$, where $H\ge0$. So every cost is at least $0$, and $A$ and $B$ are optimal. At time $\frac{1}{2}$ the belief equals $\frac{1}{2}$ with the chance $\frac{1}{2}$ under $A$ and with the chance $0$ under $B$. The two laws on paths are therefore different, and the optimal martingale measure is not unique. $\blacksquare$

## How this follows from the article

For payoffs that do not depend on time, Proposition 4.1 of the article says this. Let $\mathrm{Vex}H$ be the largest convex function below $H$. If the weights $\lambda_k$ and the points $p_k$ satisfy

$$
\sum_k\lambda_kp_k=p_0,\qquad \sum_k\lambda_kH(p_k)=\mathrm{Vex}H(p_0),
$$

then it is optimal to jump at once to $p_k$ with the chance $\lambda_k$ and to stay there until the end. In our game $\mathrm{Vex}H$ is zero on $[0,1]$. The points $0,\frac{1}{2}$ and the points $0,1$ both satisfy the condition for $p_0=\frac{1}{4}$, so the proposition gives the two optimal laws.

A game in which all payoffs are zero would also have many optimal laws, since there $H$ is zero everywhere. In the game above $H$ is positive except at three points, so the beliefs do matter for the cost.
