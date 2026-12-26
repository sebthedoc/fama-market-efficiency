# No rule with finite memory comes near to the ceiling

Question: Haohui Wang, Observable Self-Restraint in Repeated Cheap Talk, arXiv 2610.33390v4, Section 4.3, page 29. The file `Main.lean` proves the theorem.

## Setting
In each round the state is $H$ with chance $p$ and $L$ with chance $1-p$. Advice 1, if followed, brings the adviser $1$ in $H$ and $\ell$ in $L$, with $0\lt\ell\lt1$. Advice 0 brings nothing. Values are discounted means with factor $\beta$. Write $F=p(1-\ell)$ for the ceiling and $\beta^{\ast}=\ell/(\ell+F)$ for the threshold.

A restriction with memory $N$ says at which records of the last $N$ rounds advice 1 is allowed. Let $S$ be the finite set of records that are reached. For a record $s$ let $s0$ and $s1$ be the records after advice 0 and advice 1. The start $o$ is the record without any 1, so $o0=o$. Let $V(s)$ be the value at $s$.

*What the adviser does.* Under the prior the client prefers action 0, so advice 1 in both states would not be followed. The other wrong rule, 1 in $L$ and 0 in $H$, is excluded by Proposition 1 of the paper: the later cost of a 1 would have to be at most $\ell$ and at least $1$. So at each record there are two possibilities.

- *Closed:* advice 0 in both states. Then $V(s)=\beta V(s0)$.
- *Open:* advice 1 exactly in $H$. Then

$$V(s)=(1-\beta)p+\beta pV(s1)+\beta(1-p)V(s0),$$

and, since the adviser must not gain by advice 1 in $L$,

$$V(s0)-V(s1)\ge\frac{1-\beta}{\beta}\ell.\qquad(1)$$

All values are at least $0$. Lean starts from these properties, for any finite set $S$.

## Theorem
Suppose that $\beta\gt\ell/F$ and $F-\frac{1-\beta}{\beta}\ell\lt(1-\beta)p$. Then $\beta\gt\beta^{\ast}$ and

$$V(o)\le\frac{(1-\beta)p+\beta^2pF}{1-\beta(1-p)}\lt F.$$

## Proof
*Step 1: no value is above $F$.* At a closed record $V(s)=\beta V(s0)$. At an open one (1) gives

$$V(s)=(1-\beta)p+\beta V(s0)-\beta p\left(V(s0)-V(s1)\right)\le(1-\beta)F+\beta V(s0).$$

So in both cases $V(s)\le(1-\beta)F+\beta m$, where $m$ is the largest value on $S$. Hence $m\le(1-\beta)F+\beta m$, that is, $m\le F$.

*Step 2: the start is closed.* Then $V(o)=\beta V(o)$, so $V(o)=0$ and there is nothing to show.

*Step 3: the start is open.* Let $s=o1$ be the record after the first yes. As $o0=o$, (1) and step 1 give

$$V(s)\le F-\frac{1-\beta}{\beta}\ell\lt(1-\beta)p.$$

If $s$ were open, its value would be at least $(1-\beta)p$, because the other terms are not negative. So $s$ is closed: after the first yes the next round must be a no. Then $V(s)=\beta V(s0)\le\beta F$.

*Step 4: the bound.* Put this into the equation at the start:

$$V(o)\le(1-\beta)p+\beta^2pF+\beta(1-p)V(o).$$

Solving for $V(o)$ gives the bound. It is below $F$ exactly if $(1-\beta)p+\beta^2pF\lt(1-\beta+\beta p)F$. Subtracting $\beta^2pF$ and dividing by $1-\beta$, this is $p\lt F+\beta pF$ after ordering the terms, and with $F=p-p\ell$ it says $\ell\lt\beta F$. That is the first condition. It also gives $\beta\gt\ell/F\gt\ell/(\ell+F)=\beta^{\ast}$. $\blacksquare$

## The numbers
For $p=\frac12$ and $\ell=\frac19$: $F=\frac49$ and $\beta^{\ast}=\frac15$. At $\beta=\frac25$ the second condition reads $\frac{5}{18}\lt\frac{3}{10}$, and the bound is $\frac{151}{360}=\frac49-\frac{1}{40}$. The limit of one yes in two rounds has the value $\frac{5}{12}=\frac{150}{360}$, and there a yes costs $\frac16$ later, which lies between $\frac19$ and $1$. Both conditions hold for $\frac14\lt\beta\le\frac25$.
