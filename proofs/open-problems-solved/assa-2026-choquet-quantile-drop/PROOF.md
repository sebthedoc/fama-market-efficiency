# The least number of models can drop by any amount

Question (1) of three in Section 7 of Assa, Choquet quantiles: minimal axioms, worst-case representations and risk sharing, arXiv 2612.33680, version 1, page 18. The file `Main.lean` proves the theorem.

## Setting
There are finitely many states. An event $S$ counts, $v(S)=1$, or does not, $v(S)=0$, and an event that contains one that counts also counts. By Lemma 2.2 of the paper a set of probabilities represents the Choquet quantile of $v$ as a worst case of Value-at-Risk at the level $\alpha$ exactly when

- each event that does not count has at most the chance $\alpha$ under all of them, and
- each event that counts has a chance above $\alpha$ under at least one of them.

Let $k(v,\alpha)$ be the least size of such a set.

## The rule
Let $r\ge1$. The states are $0,1,2,z$ and $x_1,\dots,x_{2r}$. An event counts if it contains one of the $4r+1$ sets $A_0=(0,1,2)$, $A_i=(0,1,x_i)$, $B_i=(2,x_i,z)$ with $i=1,\dots,2r$. For $r=1$ this is the example of Proposition 4.11(c) of the paper with other names.

## Theorem
$k(v,\frac{5}{8})=4r$, and $k(v,\frac{5}{8}+\delta)\le2r$ for $0\lt\delta\lt\frac{1}{16}$.

## Events that do not count
Let $X$ be the set of all $x_i$. An event that does not count lies in one of

$$N_1=(0,1,z),\quad N_2=(0,2,z),\quad N_3=(1,2,z),$$

$$N_4=(0,2)\cup X,\quad N_5=(1,2)\cup X,\quad N_6=(0,z)\cup X,\quad N_7=(1,z)\cup X,$$

and none of these counts. For if the event has no $x_i$, it misses one of $0,1,2$. If it has some $x_i$, it misses $0$ or $1$, because of $A_i$, and it misses $2$ or $z$, because of $B_i$.

## Step 1: at $\frac{5}{8}$ one model serves only one group
Let $Q$ give at most $\frac{5}{8}$ to each $N_l$. We show that $Q$ cannot give more than $\frac{5}{8}$ to two of the $4r$ sets $A_1,\dots,A_{2r},B_1,\dots,B_{2r}$.

*$A_i$ and $A_j$.* Give the weights $1$, $\frac{3}{2}$, $2$ and $\frac{1}{2}$ to $N_4$, $N_5$, $N_1$ and $N_6$. For each state add the weights of the sets that contain it, and take away $\frac{1}{2}$ for each of $A_i$, $A_j$ that contains it. The result is $\frac{5}{2}$ for the states $0,1,2,z,x_i,x_j$, and $3$ for the other $x_l$. So

$$\frac{5}{2}\le Q(N_4)+\frac{3}{2}Q(N_5)+2Q(N_1)+\frac{1}{2}Q(N_6)-\frac{1}{2}(Q(A_i)+Q(A_j)).$$

If both sets had more than $\frac{5}{8}$, the right side would be less than $5\cdot\frac{5}{8}-\frac{5}{8}=\frac{5}{2}$.

*$B_i$ and $B_j$.* The same holds with the weights $\frac{3}{2}$, $1$, $1$ and $\frac{3}{2}$ for $N_5$, $N_2$, $N_3$ and $N_6$. Again each state has at least $\frac{5}{2}$, and the weights add up to $5$.

*$A_i$ and $B_j$ with $i\ne j$.* They have no state in common, so their chances add up to at most $1\lt\frac{10}{8}$.

*$A_i$ and $B_i$.* Each state lies in at least as many of $N_5,N_6$ as of $A_i,B_i$. So their chances add up to at most $Q(N_5)+Q(N_6)\le\frac{10}{8}$.

Each of the $4r$ sets counts and needs a model that gives it more than $\frac{5}{8}$. So at least $4r$ models are needed.

## Step 2: at $\frac{5}{8}$ there are $4r$ models that do
For each $i$ take two models on the states $0,1,2,x_i,z$, in this order:

- $\frac{4}{16},\frac{4}{16},\frac{3}{16},\frac{3}{16},\frac{2}{16}$. It gives $\frac{11}{16}$ to $A_i$ and to $A_0$, and at most $\frac{10}{16}$ to each $N_l$.
- $\frac{1}{8},\frac{1}{8},\frac{2}{8},\frac{2}{8},\frac{2}{8}$. It gives $\frac{6}{8}$ to $B_i$, and at most $\frac{5}{8}$ to each $N_l$.

So $k(v,\frac{5}{8})=4r$.

## Step 3: just above $\frac{5}{8}$ one model serves two groups
Let $0\lt\delta\lt\frac{1}{16}$. Put the $x_i$ into $r$ pairs. For a pair $x,x'$ take two models on the states $0,1,2,x,x',z$, in this order:

- $\frac{1}{4}+\delta, \frac{1}{4}+\delta, \frac{1}{8}, \frac{1}{8}, \frac{1}{8}, \frac{1}{8}-2\delta$. It gives $\frac{5}{8}+2\delta$ to $A_0$ and to the two sets $A$ of the pair. The sets $N_1,\dots,N_7$ get $\frac{5}{8}$, $\frac{1}{2}-\delta$ (twice), $\frac{5}{8}+\delta$ (twice) and $\frac{5}{8}-\delta$ (twice).
- $\frac{1}{8}-\delta, \frac{1}{8}-\delta, \frac{1}{4}+\delta, \frac{1}{8}, \frac{1}{8}, \frac{1}{4}+\delta$. It gives $\frac{5}{8}+2\delta$ to the two sets $B$ of the pair. The sets $N_1,\dots,N_7$ get $\frac{1}{2}-\delta$, $\frac{5}{8}+\delta$ (twice) and $\frac{5}{8}$ (four times).

No event that does not count gets more than $\frac{5}{8}+\delta$, and each of the $4r+1$ groups gets more under one of the models. So these $2r$ models represent $v$ at the level $\frac{5}{8}+\delta$. $\blacksquare$

For $r=2$ there are eight states, and the number falls from $8$ to at most $4$.
