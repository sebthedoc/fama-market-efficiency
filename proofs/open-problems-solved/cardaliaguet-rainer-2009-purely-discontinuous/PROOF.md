# A game in which no optimal law moves by jumps alone

The question comes from Pierre Cardaliaguet and Catherine Rainer, On a Continuous-Time Game with Incomplete Information, arXiv:0810.0220v1, pages 29 and 39 (Mathematics of Operations Research 34, 2009). This text gives a game with five states in which no optimal martingale measure is purely discontinuous. The file `Main.lean` proves the same.

## The problem

Time runs from $0$ to $1$. Write $\Delta$ for the set of the vectors of five chances. The article shows that the informed player looks for a law of paths $p(t)$ in $\Delta$ with these properties: $p$ is a martingale whose paths are continuous from the right with limits from the left, it equals the prior $p_0$ before time $0$, and at time $1$ it is a corner of $\Delta$. The cost of the law is the expected value of $\int_0^1H(t,p(t))dt$, where

$$
H(t,p)=\min_u\max_v\sum_ip_i\ell_i(t,u,v)
$$

and the order of the minimum and the maximum does not matter (the condition of Isaacs). A law with the lowest cost is optimal. It is purely discontinuous if $p$ has no part that is a martingale with continuous paths. On the time before $1$ this means that the product of each $p_i$ with every bounded martingale $N$ with continuous paths and $N_0=0$ is a martingale.

## The curve

For real $y,r$ let $g(y,r)=(y,y^2-r,y^3-3ry,y^4-6ry^2+3r^2)$. For $t$ in $[0,1]$ let $F_t$ be the set of the points

- $g(y,t)$ with $|y|\le1$ (live points), and
- $g(1,r)$ and $g(-1,r)$ with $0\le r\le t$ (frozen points).

Each point of $F_t$ is $g(y,r)$ with $|y|\le1$ and $r\le t$, and $r=t$ unless $|y|=1$. The numbers $y$ and $r$ can be read off from the first two coordinates. The set of the pairs $(t,x)$ with $x$ in $F_t$ is closed and bounded.

Let $A(x)$ be the vector with the entries $\frac{1}{5}+\frac{x_i}{100}$ for $i\le4$ and $\frac{1}{5}-\frac{x_1+x_2+x_3+x_4}{100}$. For $|y|\le1$ and $0\le r\le1$ the coordinates of $g(y,r)$ are at most $1$, $1$, $4$ and $10$ in absolute value. So $A(g(y,r))$ has positive entries with the sum $1$ and lies inside $\Delta$. We call $x$ the point and $p=A(x)$ the belief.

## The game

The control $u$ is either a number $y$ in $[-1,1]$ or a pair $(e,r)$ with $e=1$ or $e=-1$ and $0\le r\le1$. Let $f(t,y)=A(g(y,t))$ and $f(t,(e,r))=A(g(e,\min(r,t)))$. This is continuous, and its values at time $t$ are the set $A(F_t)$. The control $v$ is in the closed ball of radius $1$ in five dimensions, which contains $\Delta$. The payoffs are

$$
\ell_i(t,u,v)=2v_i-|v|^2-2f(t,u)_i+|f(t,u)|^2 .
$$

As $\sum p_i=1$,

$$
\sum_ip_i\ell_i=\left(2p\cdot v-|v|^2\right)+\left(|f|^2-2p\cdot f\right).
$$

This is a part with $v$ alone plus a part with $u$ alone, so the condition of Isaacs holds. The first part has the maximum $|p|^2$ at $v=p$. Hence $H(t,p)$ is the smallest value of $|p-f(t,u)|^2$ over $u$, the squared distance from $p$ to $A(F_t)$. It is never negative, and it is zero exactly on $A(F_t)$.

The prior is $p_0=A(g(0,0))$, which gives each state the chance $\frac{1}{5}$.

## Step 1. The lowest cost is 0

Let $m\ge1$ and $h=\frac{1}{3m^2}$. Start at $y=0$ and $r=0$. At each of the times $h,2h,\ldots$ before $1$ let $r$ grow by $h$ and let $y$ move by $\frac{1}{m}$ or $-\frac{1}{m}$ with the chance $\frac{1}{6}$ each, or stay. Once $y$ is $1$ or $-1$, both stop for good. The step $D$ has the averages $E[D]=E[D^3]=0$, $E[D^2]=h$ and $E[D^4]=3h^2$. Therefore each coordinate of $g(y,r)$ is a martingale. For the last one, for example,

$$
E[(y+D)^4]-6(r+h)E[(y+D)^2]+3(r+h)^2=y^4+6y^2h+3h^2-6(r+h)(y^2+h)+3(r+h)^2=y^4-6ry^2+3r^2 .
$$

Let $p=A(g(y,r))$ before time $1$, and at time $1$ let $p$ jump to a corner, to the corner $i$ with the chance $p_i$. This is a law of the kind allowed. While $y$ is not stopped, $r$ is behind $t$ by at most $h$, so the distance from $p$ to $A(F_t)$ is at most a fixed number times $h$. After the stop the distance is $0$. So the cost is at most a fixed number times $h^2$. With $m\to\infty$ it goes to $0$. As $H\ge0$, the lowest cost is $0$.

## Step 2. Under an optimal law the point stays on the curve

Take any optimal law. Its cost is $0$, so $p(t)$ is in $A(F_t)$ for almost every $t$, almost surely. The paths are continuous from the right and the set of the pairs $(t,x)$ with $x$ in $F_t$ is closed. So this holds for all $t\lt1$, almost surely. Write $p(t)=A(g(y_t,r_t))$. The four coordinates of $g(y_t,r_t)$ are bounded martingales.

At time $0$ we have $r_0=0$. The second coordinate has the average $0$ there, so $E[y_0^2]=0$ and $y_0=0$.

## Step 3. A bound for the fourth power

Let $s\lt t\lt1$ and put $D=y_t-y_s$ and $d=r_t-r_s$. Let $G_j$ be the growth of the coordinate $j$ of $g(y,r)$ from $s$ to $t$. By multiplying out,

$$
D^2-d=G_2-2y_sG_1,
$$

$$
D^4-6dD^2+3d^2=G_4-4y_sG_3+6(y_s^2+r_s)G_2-4(y_s^3+3r_sy_s)G_1 .
$$

The factors of $G_1,\ldots,G_4$ are known at time $s$, and the coordinates are martingales. So given what is known at time $s$, the averages of the right sides are $0$, and

$$
E[D^2]=E[d],\qquad E[D^4]=E[6dD^2-3d^2]\qquad\text{given what is known at }s .
$$

- If the point is live at $s$, then $r_s=s$ and $d\le t-s$, because $r_t\le t$. So $E[D^4]\le6(t-s)E[D^2]=6(t-s)E[d]\le6(t-s)^2$.
- If it is frozen at $s$, then $|y_s|=1$. As $y$ is a martingale with values in $[-1,1]$, it stays where it is, and $D=0$.

So in all cases $E[(y_t-y_s)^4]\le6(t-s)^2$.

## Step 4. No jumps, but not constant

Let $0\lt b\lt1$ and cut $[0,b]$ into $n$ equal parts. The sum of the fourth powers of the jumps of $y$ up to $b$ is at most the lower limit, for $n\to\infty$, of the sums of $(y_{t_{k+1}}-y_{t_k})^4$ over the parts. These sums have an average of at most $n\cdot\frac{6b^2}{n^2}=\frac{6b^2}{n}$. By the lemma of Fatou the average of the sum over the jumps is $0$. So almost surely $y$ has no jump before time $1$.

If $y$ were $0$ at all times up to some $b\gt0$, then the point would be live and $r_t=t$ there. The second coordinate would be $-t$, which is not a martingale. So $y$ is not constant.

## Step 5. The end

The number $y$ is, up to a factor and a constant, the first entry of $p$: $y=100\left(p_1-\frac{1}{5}\right)$. It is a bounded martingale with continuous paths on the time before $1$, and $y_0=0$. If the law were purely discontinuous, the product $p_1y$ would be a martingale, and then also $y^2$. Its average would be $E[y_0^2]=0$ at all times before $1$, so $y$ would be $0$. This contradicts Step 4. So no optimal law of this game is purely discontinuous. $\blacksquare$

*Remark.* An optimal law exists. Let $y$ be a Brownian motion that stops when it reaches $1$ or $-1$, let $r_t$ be the time $t$ or the time of the stop if that is earlier, and let $p$ jump to a corner at time $1$. Its cost is $0$. The proof above does not need this.
