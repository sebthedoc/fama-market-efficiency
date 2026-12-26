# Budgets add up under the quadratic market maker only if all angles are acute

Question: Devanur, Dudík, Huang and Pennock, Budget Constraints in Prediction Markets, arXiv 1510.02045v1, Section 5. The file `Main.lean` proves the theorem below. The text here follows the same construction; the bound on the length of the second step is obtained in a shorter way.

## Setting
$\Omega$ is a finite set of points, $M$ the set of their mixtures (the convex hull), and $C(q)=\frac12|q|^2$. For a move from $q$ to $q'$ and an outcome or belief $z$,

$$U(q',z;q)=(q'-q)\cdot z-\tfrac12|q'|^2+\tfrac12|q|^2=\tfrac12|q-z|^2-\tfrac12|q'-z|^2.$$

So a move with budget $B$ is allowed if $\frac12|q'-\omega|^2\le\frac12|q-\omega|^2+B$ for all $\omega$ in $\Omega$, and the best allowed move goes to the allowed point nearest to the belief $\mu$. The allowed points form a compact convex set that contains $q$, so the best move exists and is unique. An outcome is called tight for a move if equality holds.

A face $X$ is a part of $\Omega$ on which some linear function is smallest: $m\cdot x=c$ on $X$ and $m\cdot\omega\gt c$ on the rest. We may take $m$ in the space spanned by the differences of points of $\Omega$, since projecting it there changes no difference. Write $A(X)$ for the flat space through $X$.

## Lemma
Let $q'$ be the best move for some start, budget and belief $\mu$, and $Y$ its tight outcomes. Then $q'$ is a mixture of points of $Y$ and $\mu$.

*Proof.* If not, a plane separates $q'$ from these mixtures: there is $d$ with $d\cdot(z-q')\gt0$ for $z=\mu$ and all $z$ in $Y$. A small step from $q'$ along $d$ comes nearer to $\mu$ and to every point of $Y$. The other outcomes are not tight, so a small step is allowed for them too. Then $q'$ was not best. $\blacksquare$

## Theorem
If budgets are additive on $M$, then every face $X$ that is not empty has acute angles.

*Proof.* Suppose that $X$ has an obtuse angle: there are $\nu$ in $M$ with projection $\bar{\nu}$ on $A(X)$ and $\omega_1$ in $\Omega$ with $(\nu-\bar{\nu})\cdot(\omega_1-\bar{\nu})\lt0$.

*Step 1, the belief.* Move $\nu$ a little towards the mean of all points of $\Omega$ and call the result $\mu$. It is a mixture in which every outcome has positive weight. Let $\bar{\mu}$ be its projection on $A(X)$ and $d=\mu-\bar{\mu}$. If the move is small, still $d\cdot(\omega_1-\bar{\mu})\lt0$. Since $d$ is at right angles to $A(X)$,

$$d\cdot(\omega_1-x)\lt0\qquad\text{for all }x\text{ in }X.$$

So $d\ne0$, $\mu$ is not in $A(X)$, and $\omega_1$ is not in $X$. Hence $m\cdot\mu\gt c$.

*Step 2, the middle state.* Let $x_0$ be the mean of the points of $X$ and $q_1=\frac12(x_0+\mu)$. Then $q_1$ is a mixture with positive weights $w_\omega$ on all of $\Omega$.

*Step 3, the second move.* Let $q_2$ be the best move from $q_1$ with a budget $B_2\gt0$. For every $q$, $\sum_\omega w_\omega|q-\omega|^2=|q-q_1|^2+\sum_\omega w_\omega|q_1-\omega|^2$, so an allowed move has $|q_2-q_1|^2\le2B_2$. By taking $B_2$ small we get $q_2$ as near to $q_1$ as we like, and $q_2\ne\mu$. Also $q_2\ne q_1$, because a small step towards $\mu$ is allowed. Put $v=q_2-q_1$.

*Step 4: $q_2$ is not a mixture of $X$ and $\mu$.* Suppose that it is. The point $q_1$ has positive weight on $\mu$ and on all of $X$, and $q_2$ is near to it, so $q_2=(1-\beta)z+\beta\mu$ with $0\lt\beta\lt1$ and $z$ a mixture with positive weights on all of $X$.

The loss of the second move in outcome $\omega$ is $\frac12|v|^2-v\cdot(\omega-q_1)$. So there is a number $k$ with $v\cdot\omega=k$ for the tight outcomes $Y$ and $v\cdot\omega\gt k$ for the others. By the lemma $q_2=(1-\alpha)y+\alpha\mu$ with $y$ a mixture of $Y$, and $\alpha\lt1$ because $q_2\ne\mu$. Applying $m$ to both forms of $q_2$ gives $c+\beta(m\cdot\mu-c)\ge c+\alpha(m\cdot\mu-c)$, so $\alpha\le\beta$. Then

$$(1-\alpha)y=(1-\beta)z+(\beta-\alpha)\mu.$$

Here $v\cdot y=k$, $v\cdot z\ge k$ and $v\cdot\mu\ge k$. So $v\cdot z=k$, and since $z$ has positive weight on all of $X$, $v\cdot x=k$ for all $x$ in $X$.

Thus $v$ is at right angles to $A(X)$. It also lies in the space spanned by $d$ and the directions of $A(X)$, so $v=sd$ for a number $s$. As $q_2$ is nearer to $\mu$ than $q_1$, $v\cdot(\mu-q_1)\gt0$. And $d\cdot(\mu-q_1)=\frac12d\cdot(\mu-x_0)=\frac12|d|^2\gt0$, so $s\gt0$. But $v\cdot\omega_1\ge k=v\cdot x_0$ gives $s(d\cdot(\omega_1-x_0))\ge0$, against step 1.

*Step 5, the first move.* Let $q_0=q_1-\delta m$ with $\delta\gt0$ so small that $q_0$ is in $M$. The loss of the move from $q_0$ to $q_1$ in outcome $\omega$ is

$$B_1-\delta(m\cdot\omega-c),\qquad B_1=\delta(m\cdot q_1-c)-\tfrac12\delta^2|m|^2.$$

For small $\delta$ we have $B_1\gt0$, since $m\cdot q_1\gt c$. So with budget $B_1$ the move is allowed, and its tight outcomes are exactly those in $X$. It is the best move: if $q'$ is allowed, then $|q'-x|\le|q_1-x|$ for each $x$ in $X$, so $(q'-q_1)\cdot(q_1-x)\le0$. The mean over $X$ gives $(q'-q_1)\cdot(q_1-x_0)\le0$. As $\mu-q_1=q_1-x_0$, also $(q'-q_1)\cdot(\mu-q_1)\le0$, and $q'$ is not nearer to $\mu$ than $q_1$.

Budgets are additive, so $q_2$ is the best move from $q_0$ with budget $B_1+B_2$. An outcome that is tight for it has loss $B_1+B_2$, the sum of a loss of at most $B_1$ and one of at most $B_2$. So its loss in the first move is $B_1$, and it lies in $X$. By the lemma $q_2$ is a mixture of $X$ and $\mu$, against step 4. $\blacksquare$

## What is taken from the paper
Definition 3.8 (acute angles for the quadratic cost) agrees with the general Definition 5.1 by Proposition G.1 of the paper. That acute angles are enough for budgets to add up is its Theorem 5.2. Together with the theorem above: under the quadratic cost, budgets add up on $M$ if and only if every face has acute angles.
