# Which joint distributions of two binary signals are undominated

First open question of Cheng and Börgers, Diversity, Disagreement, and Information Aggregation, arXiv 2612.06946, version 1, Section 7, page 25. The files `Main.lean` and `Corners.lean` prove the theorems. The text below has a shorter proof than the files.

## Setting
The accuracies $\alpha_g,\alpha_b,\beta_g,\beta_b$ lie strictly between $0$ and $1$, with $\alpha_g+\alpha_b\gt1$ and $\beta_g+\beta_b\gt1$. For $P=(d_g,d_b)$ the four pairs of signals (good and good, good and bad, bad and good, bad and bad) have the chances

$$p=(\alpha_g-d_g,\quad d_g,\quad\beta_g-\alpha_g+d_g,\quad1-\beta_g-d_g)$$

in the good state and

$$q=(1-\beta_b-d_b,\quad\beta_b-\alpha_b+d_b,\quad d_b,\quad\alpha_b-d_b)$$

in the bad one. They are all at least zero exactly on a rectangle $D$, which has an inside, since the accuracies are strictly between $0$ and $1$. Call its corners $LL$, $HL$, $LH$, $HH$, where the first letter says whether $d_g$ is lowest or highest and the second does so for $d_b$. Exchanging the experts, or the states, gives the same problem with other names.

For $t\gt0$ let $V(P;t)=\sum_k|p_k-tq_k|$.

*Lemma 0.* $P'$ is at least as good as $P$ in every finite decision problem if and only if $V(P';t)\ge V(P;t)$ for all $t\gt0$.

*Proof.* A decision problem gives the value $\sum_k\varphi(p_k,q_k)$, where $\varphi(p,q)$ is the largest of finitely many linear functions of $(p,q)$. For $p,q\ge0$ such a function can be written as $Ap+Bq+\sum_jc_j\max(p-s_jq,0)$ with $c_j\ge0$ and $s_j\gt0$, since $\varphi(x,1)$ is convex and piecewise linear in $x\ge0$. The linear part has the sum $A+B$ for every $P$. And $\sum_k\max(p_k-sq_k,0)=\frac{1}{2}(V(P;s)+1-s)$. So the condition is enough. The function $|p-tq|$ is itself such a $\varphi$, so it is necessary. $\blacksquare$

We write $P'\ge P$ for this order. $P'$ strictly dominates $P$ if $P'\ge P$ and not $P\ge P'$.

*One number for each $t$.* Put $z=z(P;t)=d_g-td_b$. Then $V(P;t)=\sum_k|z-c_k|$ with four centers that depend on $t$ only and not on $P$:

$$c_1-z=p_1-tq_1,\quad z-c_2=p_2-tq_2,\quad z-c_3=p_3-tq_3,\quad c_4-z=p_4-tq_4.\qquad(1)$$

So for each $t$, $V$ is a convex function of $z$. It falls to the right of $z$ only if at least three centers are to the right of $z$, and to the left only if at least three are to the left. The right sides of (1) do not rise in $t$. So, for a given $P$, as $t$ grows:

- once $c_1$ or $c_4$ is to the left of $z$, it stays there;
- once $c_2$ or $c_3$ is to the right of $z$, it stays there. (2)

Among all points of $D$, $z$ is largest at $HL$ and smallest at $LH$, for every $t$.

*Two masses.* Let $M_0(P)$ be the sum of the $q_k$ with $p_k=0$ and $M_1(P)$ the sum of the $p_k$ with $q_k=0$. Then $V(P;t)=1+t(2M_0-1)$ for small $t$ and $V(P;t)=t+2M_1-1$ for large $t$, and for every $t$

$$V(P;t)\ge1+t(2M_0(P)-1),\qquad V(P;t)\ge t+2M_1(P)-1.\qquad(3)$$

$M_0$ is zero if $d_g$ is not extreme. If $d_g$ is highest, $p_1$ or $p_4$ is zero and $M_0$ falls strictly in $d_b$. If $d_g$ is lowest, $p_2$ or $p_3$ is zero and $M_0$ rises strictly in $d_b$. In the same way $M_1$ is zero if $d_b$ is not extreme, falls strictly in $d_g$ if $d_b$ is highest, and rises strictly in $d_g$ if $d_b$ is lowest. In particular $M_0$ and $M_1$ are positive at $HL$ and $LH$, and on the open edges just one of them is positive.

## Theorem
$P$ is strictly undominated if and only if it lies on the edge of $D$ and neither $HL$ nor $LH$ strictly dominates it.

## Step 1: an order of the bad moments
Fix $P$. Call $t$ *right-bad* if $V(HL;t)\lt V(P;t)$ and *left-bad* if $V(LH;t)\lt V(P;t)$. At a right-bad $t$ at least three centers are to the right of $z(P;t)$, and at a left-bad one at least three are to the left.

*Claim.* Let $r$ be right-bad and $l$ left-bad. If $d_g$ or $d_b$ is highest at $P$, then $l\lt r$. If $d_g$ or $d_b$ is lowest at $P$, then $r\lt l$.

*Proof.*
- $d_b$ highest: $q_1$ or $q_4$ is zero, so by (1) one of $c_1,c_4$ is never to the left of $z$. At $l$ the other three are, among them $c_2$ and $c_3$. At $r$ one of $c_2,c_3$ is to the right. By (2) $l\lt r$.
- $d_g$ highest: $p_1$ or $p_4$ is zero, so one of $c_1,c_4$ is never to the right. At $r$ both $c_2$ and $c_3$ are to the right. At $l$ one of them is to the left. By (2) $l\lt r$.
- $d_g$ lowest: $p_2$ or $p_3$ is zero, so one of $c_2,c_3$ is never to the left. At $l$ both $c_1$ and $c_4$ are to the left. At $r$ one of them is to the right. By (2) $r\lt l$.
- $d_b$ lowest: $q_2$ or $q_3$ is zero, so one of $c_2,c_3$ is never to the right. At $r$ both $c_1$ and $c_4$ are to the right. At $l$ one of them is to the left. By (2) $r\lt l$. $\blacksquare$

## Step 2: on the edge two corners are enough
*Claim.* Let $P$ lie on the edge, and let $P'\ge P$ with $P'\ne P$. Then $HL\ge P$ or $LH\ge P$.

*Proof.* If not, there are a right-bad $r$ and a left-bad $l$. At $r$, $V$ as a function of $z$ is lower at $z(HL;r)$ than at $z(P;r)$. By convexity it is lower everywhere in between, so $z(P';r)\le z(P;r)$. In the same way $z(P';l)\ge z(P;l)$. With $x=d_g'-d_g$ and $y=d_b'-d_b$ this says

$$x-ry\le0\le x-ly.$$

If $d_g$ or $d_b$ is highest at $P$, then $l\lt r$, so $y\ge0$. If $y=0$, then $x=0$, which is excluded. So $y\gt0$ and $x\ge ly\gt0$: both coordinates grow, but one is highest already. If $d_g$ or $d_b$ is lowest, then $r\lt l$, so $y\lt0$ and $x\le ry\lt0$: both fall, but one is lowest already. $\blacksquare$

*Strictness.* Let $P$ on the edge be other than $HL$ and $LH$. If $HL\ge P$, the dominance is strict. For if $V$ were the same for both, $M_0(P)=M_0(HL)\gt0$ and $M_1(P)=M_1(HL)\gt0$, so $P$ would be a corner. But $M_0(HH)\lt M_0(HL)$ and $M_1(LL)\lt M_1(HL)$. The same holds for $LH$. So such a $P$ is strictly dominated by some point exactly if $HL$ or $LH$ strictly dominates it.

*The two corners themselves.* Let $P'$ strictly dominate $HL$. By (3) and the lines before it, $M_0(P')\ge M_0(HL)\gt0$ and $M_1(P')\ge M_1(HL)\gt0$, so $P'$ is a corner. It is not $HH$ or $LL$, by the two inequalities just used. So it is $LH$. The same holds with $HL$ and $LH$ exchanged.

## Step 3: a corner with a useless signal pair
*Claim.* If $p_k=q_k=0$ for some $k$ at $HH$ or at $LL$, then $HL$ or $LH$ strictly dominates this corner.

*Proof.* At $HH$ this $k$ is $1$ or $4$, and the center $c_k$ is equal to $z$ for all $t$. Suppose there are a right-bad $r$ and a left-bad $l$. Then the other three centers are to the right at $r$ and to the left at $l$. By step 1 $l\lt r$, but by (2) the other one of $c_1,c_4$ stays to the left. This is a contradiction. At $LL$ this $k$ is $2$ or $3$, $r\lt l$, and the other one of $c_2,c_3$ stays to the right, again a contradiction. So $HL$ or $LH$ is at least as good, and by step 2 strictly better. $\blacksquare$

## Step 4: points inside are dominated
Let $P$ be inside $D$. Let $R$ be the set of $t$ with at least three centers to the right of $z(P;t)$ and $W$ the set of $t$ with at least three to the left.

*$R$ and $W$ do not alternate.* Let $r\lt w\lt r'$ with $r,r'$ in $R$ and $w$ in $W$. At $r$ one of $c_2,c_3$ is to the right, and it still is at $w$. So at $w$ both $c_1$ and $c_4$ are to the left, and they stay there, against $r'$ in $R$. The case $w\lt r\lt w'$ is excluded in the same way.

So some $\tau$ with $0\le\tau\le\infty$ separates the two sets. If $R$ comes first, move $P$ by a positive multiple of $(-\tau,-1)$, and if $W$ comes first, of $(\tau,1)$; for $\tau=\infty$ take $(-1,0)$ and $(1,0)$. In the first case $z$ changes by a positive multiple of $t-\tau$. So it moves to the left for $t\lt\tau$, where $t$ is not in $W$, and to the right for $t\gt\tau$, where $t$ is not in $R$. By convexity $V$ does not fall at any $t$. The second case is the same with the signs changed. Go on until the edge is reached at a point $P'$. Then $P'\ge P$.

At $P$ all $p_k$ and $q_k$ are positive, so $M_0(P)=M_1(P)=0$. If $M_0(P')$ or $M_1(P')$ is positive, $P'$ strictly dominates $P$. If both are zero, $P'$ is $HH$ or $LL$. As one of its $p_k$ is zero and $M_0(P')=0$, this $k$ has $p_k=q_k=0$. By step 3 $HL$ or $LH$ strictly dominates $P'$, and so $P$. This proves the theorem. $\blacksquare$

## The finite test
Let $C$ be $HL$ or $LH$. At $C$ one of the $p_k$ and another of the $q_k$ is zero. So at most two $k$ have $p_k\gt0$ and $q_k\gt0$. Let $t_k=p_k/q_k$ for these.

*Claim.* $C\ge P$ if and only if $M_1(C)\ge M_1(P)$ and $V(C;t_k)\ge V(P;t_k)$ at these at most two points.

*Proof.* The conditions are necessary by (3) and the line before it. Let them hold. Between its points $t_k$ the function $V(C;t)$ is linear, and $V(P;t)$ is convex in $t$. So the difference is concave on each piece. It is zero at $t=0$, at least zero at the $t_k$, and tends to $2(M_1(C)-M_1(P))\ge0$ for $t\to\infty$. So it is nowhere negative. $\blacksquare$

For a point on the edge other than $HL$ and $LH$ this decides strict dominance as well. For $HL$ and $LH$ against each other the test is made in both directions.

## The corners $HH$ and $LL$
*$HH$ is undominated exactly if both of these hold:*

- $\alpha_g+2\beta_g\gt2$ if $\alpha_b\gt\beta_b$; $2\alpha_g+\beta_g\gt2$ if $\alpha_b\lt\beta_b$; $\alpha_g+\beta_g\gt\frac{3}{2}$ if $\alpha_b=\beta_b$;
- the same with $g$ and $b$ exchanged.

*Proof.* All accuracies are below $1$, so the conditions imply $\alpha_g+\beta_g\gt1$ and $\alpha_b+\beta_b\gt1$. If one of these sums is at most $1$, say the first, the other is above $1$, since all four add up to more than $2$. Then $d_g=\alpha_g$ and $d_b=1-\beta_b$ at $HH$, so $p_1=q_1=0$, and by step 3 $HH$ is dominated. Now let both sums be above $1$. At $HH$ we have $p_4=q_1=0$, $p_1=\alpha_g+\beta_g-1$ and $q_4\gt0$. At a right-bad $t$ the center $c_4$ is to the left, so the other three are to the right, and

$$V(HH;t)=p_1+(tq_2-p_2)+(tq_3-p_3)+tq_4=t+2M_1(HH)-1.$$

By (3) this is impossible if $M_1(HL)\ge M_1(HH)$. So $HL\ge HH$ exactly if $M_1(HL)\ge M_1(HH)=\alpha_g+\beta_g-1$. And $M_1(HL)$ is $1-\beta_g$, $1-\alpha_g$ or their sum for $\alpha_b\gt\beta_b$, $\alpha_b\lt\beta_b$ and $\alpha_b=\beta_b$. This gives the first condition. Exchanging the states gives the second. $\blacksquare$

*$LL$ is undominated exactly if one of these holds, or one of them after exchanging $\alpha$ and $\beta$:*

- $\alpha_g+\beta_g\lt1$, $\alpha_g\gt2\beta_g$ and $2\alpha_b\gt1+\beta_b$;
- $\alpha_b+\beta_b\lt1$, $\alpha_b\gt2\beta_b$ and $2\alpha_g\gt1+\beta_g$.

*Proof.* If $(\alpha_g-\beta_g)(\alpha_b-\beta_b)\le0$, let $\alpha_g\ge\beta_g$ and $\alpha_b\le\beta_b$, by exchanging the experts. Then $p_3=q_3=0$ at $LL$, and by step 3 it is dominated. None of the conditions holds in this case. Otherwise let $\alpha_g\gt\beta_g$ and $\alpha_b\gt\beta_b$. At $LL$ we have $p_3=q_2=0$, $p_2=\alpha_g-\beta_g$ and $q_3=\alpha_b-\beta_b$. At a right-bad $t$ the center $c_2$ is to the left, so the others are to the right, and

$$V(LL;t)=(p_1-tq_1)+p_2+tq_3+(p_4-tq_4)=1+t(2M_0(LL)-1).$$

So by (3) $HL\ge LL$ exactly if $M_0(HL)\ge\alpha_b-\beta_b$, and by exchanging the states $LH\ge LL$ exactly if $M_1(LH)\ge\alpha_g-\beta_g$. Here $M_0(HL)$ is $\beta_b$, $1-\alpha_b$ or their sum for $\alpha_g+\beta_g$ above, below or equal to $1$. So $M_0(HL)\lt\alpha_b-\beta_b$ says $\alpha_b\gt2\beta_b$, $2\alpha_b\gt1+\beta_b$ or $2\alpha_b\gt1+2\beta_b$ in these cases, and the second inequality is the same with the states exchanged.

If both sums are above $1$, we would need $\alpha_g+\alpha_b\gt2(\beta_g+\beta_b)\gt2$, which is impossible. If $\alpha_g+\beta_g=1$, then $\alpha_b+\beta_b\gt1$, so $\alpha_g\gt2\beta_g$, hence $\alpha_g\gt\frac{2}{3}$, and $\beta_b\gt1-\beta_g=\alpha_g$, so $\alpha_b\gt\frac{1}{2}+\beta_b\gt1$, which is impossible. The case $\alpha_b+\beta_b=1$ is the same. What remains is one sum below $1$ and the other above, which gives the two conditions. $\blacksquare$

## If neither expert is better in both states
*Claim.* If $(\alpha_g-\beta_g)(\alpha_b-\beta_b)\le0$, every undominated point has the highest $d_g$ or the highest $d_b$.

*Proof.* $LL$ is dominated, as just shown. By exchanging the states it is enough to take a $P$ with the lowest $d_b$ and with $d_g$ not extreme, and by exchanging the experts let $\alpha_g\ge\beta_g$ and $\alpha_b\le\beta_b$. Then $d_b=0$, $q_3=0$ and $p_3\gt0$, so $c_3$ is always to the left of $z$. Suppose neither corner dominates $P$. Then there are $r\lt l$ as in step 1. At $r$ the centers $c_1,c_2,c_4$ are to the right. By (2) $c_2$ is still there at $l$, so $c_1,c_3,c_4$ are to the left at $l$, and

$$V(P;l)=(lq_1-p_1)+(lq_2-p_2)+p_3+(lq_4-p_4)=l+2p_3-1.$$

But $M_1(LH)\ge p_3$. For at $LH$, if $\alpha_b+\beta_b\ge1$, then $q_1=0$ and $M_1(LH)\ge\beta_g$, and otherwise $q_4=0$ and $M_1(LH)\ge1-\alpha_g$; and $p_3=\beta_g-\alpha_g+d_g$ is at most both, since $d_g\le\alpha_g$ and $d_g\le1-\beta_g$. By (3) $V(LH;l)\ge V(P;l)$, so $l$ is not left-bad. This is a contradiction. $\blacksquare$

## The example
For $\alpha_g=\alpha_b=\frac{4}{5}$ and $\beta_g=\beta_b=\frac{7}{10}$ both sums are above $1$ and $\alpha_g+2\beta_g=2.2\gt2$ in both states. So $HH$ is undominated. That it dominates the point $(0.24,0.24)$ of independent errors and $LL$ was checked with the finite conditions in exact fractions.
