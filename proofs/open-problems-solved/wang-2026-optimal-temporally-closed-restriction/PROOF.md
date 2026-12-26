# The best temporally closed restriction up to memory four, and two that change places at memory five

This answers a part of a question in Wang, Observable Self-Restraint in Repeated Cheap Talk, arXiv 2610.33390, version 4, Section 4.4, page 29, and Section 6, pages 33 to 34, in the two-state model of the paper. The file `Main.lean` proves the theorems; one step, marked below, is on paper.

## Setting
Let the memory be $N\ge2$ and $n=N-1$. A record is a word of $n$ digits, the oldest first, where $1$ stands for a favorable recommendation. After a record $\nu$ the next one is $T_0\nu$ or $T_1\nu$: the oldest digit falls away, and $0$ or $1$ is added at the end. We write $\nu'\preceq\nu$ if, for each $j$, the last $j$ digits of $\nu'$ contain at most as many ones as the last $j$ digits of $\nu$. A restriction is a set $B$ of records after which $1$ is allowed. It is temporally closed if it contains the empty record $0^n$ and, with $\nu$, every $\nu'\preceq\nu$.

The good state has probability $p$, the gains are $1$ and $\ell$, and the discount factor is $\beta$, all strictly between $0$ and $1$. Let $V_B$ be the payoff of an adviser who recommends $1$ in the good state only, whenever it is allowed:

$$V_B(\nu)=(1-\beta)p+\beta(1-p)V_B(T_0\nu)+\beta pV_B(T_1\nu)\quad\text{if }\nu\in B,$$

$$V_B(\nu)=\beta V_B(T_0\nu)\quad\text{if }\nu\notin B.$$

The right side is a contraction with the factor $\beta$, so $V_B$ exists, is unique, and is the limit of the iteration that starts from $0$. The cost at the empty record is

$$c_B=\frac{\beta}{1-\beta}\left(V_B(0^n)-V_B(T_10^n)\right),$$

and $B$ is enforceable if $c_B\ge\ell$. Since $T_00^n=0^n$ and $0^n\in B$, the equation at $0^n$ reads $(1-\beta)V_B(0^n)=(1-\beta)p-\beta p(V_B(0^n)-V_B(T_10^n))$, so

$$c_B=1-\frac{V_B(0^n)}{p}.$$

*The step on paper.* The paper uses the best payoff under the restriction instead of $V_B$. If $c_B\ge\ell$, the cost is at least $\ell$ at every allowed record that can occur (the argument of Lemma 3 of the paper). Then nothing is gained by recommending $1$ in the bad state, the rule above is the best one, and the two costs are equal. If the cost in the paper is at least $\ell$, the best rule recommends $1$ in the good state only, up to a tie that changes no payoff, and again they are equal. So the enforceable restrictions and their costs are the same.

## Step 1: two properties of the payoff
Let $B$ be temporally closed. Write $\nu\to\nu'$ if $\nu\preceq\nu'$ and, for each $j$, the last $j$ digits of $\nu'$ contain at most one more $1$ than those of $\nu$. We show

- (a) if $\nu\preceq\nu'$, then $V_B(\nu)\ge V_B(\nu')$;
- (b) if $\nu\to\nu'$, then $V_B(\nu)-V_B(\nu')\le1-\beta$.

Both hold for the function $0$. Let them hold for $V$, and let $W$ be the right side of the equation with $V$ in place of $V_B$. Note that $T_0$ and $T_1$ keep both relations, and that $T_0\nu\to T_1\nu$.

*(a) for $W$.* If $\nu$ and $\nu'$ are both in $B$ or both outside, use (a) for $V$ term by term. If $\nu\in B$ and $\nu'\notin B$, then $V(T_1\nu)\ge V(T_0\nu)-(1-\beta)$ by (b), and so

$$W(\nu)-W(\nu')\ge(1-\beta)p-\beta p(1-\beta)+\beta\left(V(T_0\nu)-V(T_0\nu')\right)\ge(1-\beta)^2p\ge0.$$

The case $\nu\notin B$, $\nu'\in B$ cannot occur, because $B$ is closed.

*(b) for $W$.* If both are in $B$ or both outside, the difference is at most $\beta(1-\beta)$. If $\nu\in B$ and $\nu'\notin B$, then

$$W(\nu)-W(\nu')=(1-\beta)p+\beta(1-p)\left(V(T_0\nu)-V(T_0\nu')\right)+\beta p\left(V(T_1\nu)-V(T_0\nu')\right).$$

Here $T_0\nu'\preceq T_1\nu$: the last $j$ digits of $T_0\nu'$ have as many ones as the last $j-1$ of $\nu'$, which is at most one more than the last $j-1$ of $\nu$. So the last bracket is at most $0$ by (a), and the difference is at most $(1-\beta)p+\beta(1-p)(1-\beta)\le1-\beta$.

By induction (a) and (b) hold along the iteration, and so for its limit $V_B$.

## Step 2: a larger restriction costs at most as much
Let $B\subseteq B'$ both be temporally closed. Put $V_B$ into the right side of the equation for $B'$. For $\nu\in B$ and for $\nu\notin B'$ nothing changes. For $\nu\in B'$ with $\nu\notin B$ the change is

$$(1-\beta)p-\beta p\left(V_B(T_0\nu)-V_B(T_1\nu)\right)\ge(1-\beta)p-\beta p(1-\beta)\ge0$$

by (b). So the iteration for $B'$ that starts from $V_B$ never falls, and its limit is $V_{B'}\ge V_B$. By the formula $c_B=1-V_B(0^n)/p$ we get $c_{B'}\le c_B$.

## Step 3: memory two, three and four
*Memory two.* The records are $0\preceq1$. The closed sets are $(0)$ and $(0,1)$.

*Memory three.* The records are ordered in one line, $00\preceq10\preceq01\preceq11$. So the closed sets are the $4$ beginnings of this line.

*Memory four.* The order is $000\preceq100\preceq010$, then $001$ and $110$, neither of which precedes the other, then $101\preceq011\preceq111$, and both $001$ and $110$ precede $101$. So there are $9$ closed sets: the $8$ beginnings of the line

$$000,\quad 100,\quad 010,\quad 001,\quad 110,\quad 101,\quad 011,\quad 111$$

and the set $(000,100,010,110)$. Under this last set $110$ never occurs: it could only come after $011$ or $111$, and these need a favorable recommendation right after another one, that is, after a record that ends in $1$. No such record is in the set. So on the records that can occur, this set is the same as $(000,100,010)$, with the same payoffs and the same cost.

In all three cases the restrictions form one chain. By Step 2 the cost falls or stays the same along it. So the largest enforceable member has the least cost among all enforceable restrictions. $\blacksquare$

## Step 4: memory five
Let $p=\frac{1}{2}$. Let $B_1$ allow $1$ if the last four periods had at most one favorable recommendation:

$$B_1=(0000,0001,0010,0100,1000).$$

Let $B_2=(0000,0010,0100,1000,1010,1100)$. Both are temporally closed. Under $B_2$ two favorable recommendations never follow each other, so $1100$ does not occur, and $1$ is allowed exactly if the last digit is $0$.

*The cost under $B_2$.* The payoff depends on the last digit only. Let it be $x$ after $0$ and $\beta x$ after $1$. Then $x=\frac{1-\beta}{2}+\frac{\beta}{2}x+\frac{\beta^2}{2}x$. Since $2-\beta-\beta^2=(1-\beta)(2+\beta)$, this gives

$$x=\frac{1}{2+\beta},\qquad c_{B_2}=1-2x=\frac{\beta}{2+\beta}.$$

It is $\frac{1}{5}$ for $\beta=\frac{1}{2}$ and $\frac{9}{29}$ for $\beta=\frac{9}{10}$.

*The cost under $B_1$.* Let $a,x_1,x_2,x_3$ be the payoffs after $0000,0001,0010,0100$. After $1000$ the payoff is $a$ too, since the oldest digit falls away at the next step. After a second favorable recommendation the adviser must wait until the older one has fallen away:

- from $0001$ a recommendation leads to $0011$, and after three periods of waiting to $1000$: the payoff is $\beta^3a$;
- from $0010$ it leads to $0101$, and after two periods to $0100$: the payoff is $\beta^2x_3$;
- from $0100$ it leads to $1001$, and after one period to $0010$: the payoff is $\beta x_2$.

So

$$a=\frac{1-\beta}{2}+\frac{\beta}{2}(a+x_1),\qquad x_1=\frac{1-\beta}{2}+\frac{\beta}{2}(x_2+\beta^3a),$$

$$x_2=\frac{1-\beta}{2}+\frac{\beta}{2}(1+\beta^2)x_3,\qquad x_3=\frac{1-\beta}{2}+\frac{\beta}{2}(a+\beta x_2).$$

For $\beta=\frac{1}{2}$ the solution is

$$a=\frac{5256}{11605},\quad x_1=\frac{4163}{11605},\quad x_2=\frac{878}{2321},\quad x_3=\frac{4764}{11605},\qquad c_{B_1}=1-2a=\frac{1093}{11605}\approx0.0942.$$

For $\beta=\frac{9}{10}$ it is

$$a=\frac{10712969000}{31267666501},\quad x_1=\frac{9619443611}{31267666501},\quad x_2=\frac{10092601790}{31267666501},\quad x_3=\frac{10471723100}{31267666501},$$

$$c_{B_1}=1-2a=\frac{9841728501}{31267666501}\approx0.3148.$$

*Comparison.* At $\beta=\frac{1}{2}$ we have $c_{B_1}\approx0.0942\lt0.2=c_{B_2}$. At $\beta=\frac{9}{10}$ we have $c_{B_1}\approx0.3148\gt0.3103\approx c_{B_2}$. The least of the four costs is $\frac{1093}{11605}$, so for $0\lt\ell\le\frac{1093}{11605}$ both restrictions are enforceable at both discount factors. A ranking by cost that does not depend on $\beta$ would have to put each strictly before the other. So there is none. $\blacksquare$

Which restriction is best at memory five or more is not settled by this.
