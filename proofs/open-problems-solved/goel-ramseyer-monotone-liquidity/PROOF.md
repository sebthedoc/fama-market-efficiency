# More capacity can lower the liquidity of a payment

Conjecture 5.1 of Goel and Ramseyer, Continuous Credit Networks and Layer 2 Blockchains: Monotonicity and Sampling, arXiv 2004.06167, version 3. The file `Main.lean` proves that it fails for the network below. Lean finds the volume of all states by a direct integral and uses slightly different bounds.

## The network
The nodes are $x,y,s_1,s_2,t_1,t_2,a,b$. The four middle nodes $s_1,s_2,t_1,t_2$ are each joined to $a$ and to $b$ with the capacity $5$. The node $x$ is joined to $s_1,s_2$, and $y$ to $t_1,t_2$, with the capacity $1$. The nodes $a$ and $b$ are joined with the capacity $T\ge0$. The payment is $k=\frac{199}{100}$ from $x$ to $y$.

*Theorem.* The liquidity of this payment is strictly decreasing in $T$ for $T\ge0$.

## Preparation
Divide all capacities by $5$. The channels at $a$ and $b$ then have the capacity $1$, those at $x$ and $y$ have $e=\frac{1}{5}$, and the one between $a$ and $b$ has $t=\frac{T}{5}$. Put $h=\frac{e}{2}=\frac{1}{10}$ and $d=\frac{1}{500}$. Then $k$ becomes $2e-d=\frac{199}{500}$.

Count each balance from the middle of its channel. A state is then given by the net balances of the nodes, and the set $Z$ of all states is the set of net balances of flows that use at most half of each capacity. Let $v$ be the vector with $k$ at $x$, $-k$ at $y$ and $0$ elsewhere. Moved to its middle, the set of states in which the payment succeeds is the set $K$ of all $w$ for which $w+\frac{v}{2}$ and $w-\frac{v}{2}$ are both in $Z$. The liquidity is $\mathrm{vol}(K)/\mathrm{vol}(Z)$.

## Step 1: the volume of $K$ grows in a straight line
Fix the balances $w_x$, $w_y$ and $w_1,\dots,w_4$ of the four middle nodes. The balance $w_a$ is still free, and $w_b$ follows, since the sum is zero. Let $w'$ be one of $w\pm\frac{v}{2}$. It is in $Z$ if there are flows $g_1,g_2$ out of $x$ and $g_3,g_4$ out of $y$, each at most $h$ in absolute value, with $g_1+g_2=w'_x$ and $g_3+g_4=w'_y$, such that the amounts $r_i=w'_i+g_i$ can go on to $a$ and $b$. Middle node $i$ can pass on $r_i$ if $|r_i|\le1$. The part that goes to $a$ then fills an interval with the middle $\frac{r_i}{2}$ and the length $1-|r_i|$. The channel between $a$ and $b$ adds an interval of the length $t$ around zero. So for given flows the possible $w_a$ fill an interval of the length

$$4+t-(|r_1|+|r_2|+|r_3|+|r_4|).$$

Its middle depends only on the sum of the $r_i$, which is $w'_1+\dots+w'_4+w'_x+w'_y$. As $v_x+v_y=0$, this is the same for all flows and for both signs. So all these intervals have one middle. Let $M$ be the larger one, over the two signs, of the least possible value of $|r_1|+\dots+|r_4|$. Then the possible $w_a$ fill an interval of the length $4+t-M$, where $0\le M\le4$. Let $B$ be the set of all $(w_x,w_y,w_1,\dots,w_4)$ for which both signs have such flows. $B$ and $M$ do not depend on $t$, and

$$\mathrm{vol}(K)=J+t \mathrm{vol}(B),\qquad J=\int_B(4-M).$$

## Step 2: the volume of $Z$
By Theorem 5.3 of the paper the volume of $Z$ is the sum over all spanning trees of the products of their capacities. A new edge of capacity $t$ between $a$ and $b$ multiplies this sum by $1+tR$, where $R$ is the electrical resistance between $a$ and $b$ if capacities are conductances. If $a$ and $b$ change places, nothing changes, so all other nodes lie halfway between them and no current runs through $x$ or $y$. So $R=\frac{1}{4}+\frac{1}{4}=\frac{1}{2}$, and the volume is proportional to $1+\frac{t}{2}$.

## Step 3: what has to be shown
The liquidity is a constant times $\frac{J+t \mathrm{vol}(B)}{1+t/2}$. This is strictly decreasing exactly when $\mathrm{vol}(B)\lt\frac{J}{2}$, which says that

$$\int_B(M-2)\lt0.$$

## Step 4: two boxes
Let $a_0=1-h$. Consider the boxes given by $|w_x|,|w_y|\le\frac{d}{2}$ and $|w_i|\le a_0$ for the inner one, $|w_i|\le a_0+d$ for the outer one.

*$B$ lies in the outer box.* For $w+\frac{v}{2}$ we have $g_1+g_2=w_x+2h-\frac{d}{2}\le2h$, so $w_x\le\frac{d}{2}$, and the other sign gives $w_x\ge-\frac{d}{2}$. So $g_1+g_2\ge2h-d$, and both flows are at least $h-d$. From $w_i+g_i\le1$ we get $w_i\le a_0+d$ for the two nodes at $x$, and the other sign gives $w_i\ge-(a_0+d)$. For $y$ the signs change places.

*The inner box lies in $B$, with a bound for $M$.* For $w+\frac{v}{2}$ take $g_1=g_2=h+\frac{w_x}{2}-\frac{d}{4}$, and for $w-\frac{v}{2}$ take $g_1=g_2=-h+\frac{w_x}{2}+\frac{d}{4}$. For $y$ change the signs. These flows differ from $\pm h$ by at most $\frac{d}{2}$ and are allowed. With $y_i=w_i$ for the nodes at $x$ and $y_i=-w_i$ for those at $y$, $M$ is at most $2d$ plus the larger one of

$$\sum_i|y_i+h|\qquad\text{and}\qquad\sum_i|y_i-h|.$$

## Step 5: the mean over the inner box
There the $y_i$ are independent and uniform between $-a_0$ and $a_0$. Let $c(y)$ be $y$ cut off at $-h$ and $h$, and let $m(y)$ be the larger one of $|y|$ and $h$. Then $|y+h|=m(y)+c(y)$ and $|y-h|=m(y)-c(y)$. So the larger of the two sums is $\sum_im(y_i)+|\sum_ic(y_i)|$.

The mean of $m(y)$ is $\frac{a_0^2+h^2}{2a_0}$. Four of them give $2(1-h)+\frac{2h^2}{a_0}$. For the second part write $c(y_i)$ as a random sign times its absolute value. For given absolute values the mean of $|\sum_ic(y_i)|$ over the signs is convex and even in each of them, so it is largest if all are $h$. For four random signs the mean of the absolute value of the sum is $\frac{3}{2}$. So the second part is at most $\frac{3h}{2}$. Together the mean of $M-2$ over the inner box is at most

$$\frac{2h^2}{a_0}-\frac{h}{2}+2d.$$

## Step 6: the end
Between the boxes use $M-2\le2$. Divided by the volume of the inner box, the integral of $M-2$ over $B$ is at most

$$\frac{2h^2}{a_0}-\frac{h}{2}+2d+2\left(\left(1+\frac{d}{a_0}\right)^4-1\right)=-\frac{121801949}{20503125000}\lt0.$$

By step 3 the liquidity is strictly decreasing in $T$. $\blacksquare$

## Why it happens
For this payment $a$ and $b$ are at the same level, so a channel between them carries nothing that would help. It adds room to all states, by the factor $1+\frac{t}{2}$, and to the states in which the payment succeeds, by the factor $1+\frac{t \mathrm{vol}(B)}{J}$. The second factor is a little smaller.
