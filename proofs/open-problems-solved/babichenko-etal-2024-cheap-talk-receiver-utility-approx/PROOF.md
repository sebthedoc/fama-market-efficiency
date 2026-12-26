# Finding nearly the best cheap talk for the receiver is NP-hard

Question: Babichenko, Talgam-Cohen, Xu and Zabarnyi, Algorithmic Cheap Talk, arXiv 2311.09011v2, Section 5, page 28. The file `Main.lean` proves everything below except the two points named at the end.

## Setting
There are finitely many states with equal chances and finitely many actions. The sender sees the state $\omega$ and sends a signal, the receiver sees the signal and acts. Both may use chance. In an equilibrium (Definition 2.2 of the paper) the receiver takes only actions that are best given the chances of the states after the signal, and the sender uses only signals that are best for the state among all signals in use. Payoffs lie between $0$ and $1$.

## The game of a network
Let a network have $n\ge1$ points, some of them linked. Write $\alpha$ for the size of its largest independent set, that is, a set of points without a link between them.

- States: $(v,b)$ for each point $v$ and $b=0,1$. Each has chance $\frac{1}{2n}$.
- Actions: an *exact* action $(v,b)$ for each state, and a *safe* action $v$ for each point.
- The receiver gets $1$ from the exact action of the true state, $\frac12$ from the safe action of its point, and otherwise $0$.
- The sender gets $1$ from the safe action of the true point, $\frac12$ from the exact action of the true state, $\frac34$ in state $(v,b)$ from the exact action $(u,b)$ if $u$ and $v$ are linked, and otherwise $0$.

## Theorem 1
The largest expected payoff of the receiver in an equilibrium is $\frac12+\frac{\alpha}{2n}$.

*It is reached.* Let $I$ be an independent set. In the states of a point of $I$ the sender names the state, in all others only the point. The receiver takes the exact action or the safe action that was named.

The receiver does as well as possible: after an exact signal the state is known, and after a point two states have chance $\frac12$ each, so no action gives more than $\frac12$. The sender does as well as possible: outside $I$ the payoff is $1$. At a point $v$ of $I$ it is $\frac12$, and each other signal in use gives $0$, because it names another point, and no exact action of a linked point is in use.

The receiver gets $1$ in $2|I|$ states and $\frac12$ in the others, so $\frac12+\frac{|I|}{2n}$ on average.

*No equilibrium gives more.* Take any equilibrium. Let $P(\omega)$ be the chance of the state $\omega$ after a signal.

(a) If $P(v,b)\gt\frac12$ after a signal, the exact action $(v,b)$ is the only best one. It gives $P(v,b)$, every other exact action gives at most $1-P(v,b)\lt\frac12$, and every safe action gives at most $\frac12$.

(b) For $b=0,1$ let $I_b$ be the set of points $v$ for which some signal in use has $P(v,b)\gt\frac12$. This set is independent. If $u$ and $v$ in $I_b$ were linked, the sender in state $(v,b)$ sometimes sends the signal that leads to the exact action $(v,b)$, with payoff $\frac12$. The signal for $(u,b)$ would give $\frac34$. That is no equilibrium.

(c) After each signal the receiver gets at most

$$\frac12+\frac12\sum_{v\in I_0}P(v,0)+\frac12\sum_{v\in I_1}P(v,1).$$

If some $P(v,b)\gt\frac12$, then $v$ is in $I_b$ and the payoff is $P(v,b)\le\frac12+\frac12P(v,b)$. Otherwise every action gives at most $\frac12$.

Take the mean over the signals. The mean of $P(v,b)$ is the chance $\frac1{2n}$. So the receiver gets at most

$$\frac12+\frac{|I_0|+|I_1|}{4n}\le\frac12+\frac{\alpha}{2n}.\qquad\blacksquare$$

## From formulas to networks
Let a formula have $m$ clauses with three terms each. Take one point for each term in each clause, $n=3m$ in all. Link two points if they belong to the same clause or if one is the denial of the other. Then $\alpha$ is the largest number of clauses that can be true together. If an assignment makes $k$ clauses true, choose one true term in each: these points are not linked. If $k$ points are not linked, they lie in $k$ clauses and do not contradict each other, so one assignment makes all of them true.

## The gap
Lemma A.1 of the paper, after Berman, Karpinski and Scott (2004), Theorem 2: for each $\varepsilon$ between $0$ and $\frac12$ there are formulas with $m=1016M$ clauses, each in one of two cases, for which it is NP-hard to tell the cases apart.

- (A1) At least $(1016-\varepsilon)M$ clauses can be true together.
- (A2) At most $(1015+\varepsilon)M$ clauses can be true together.

Take $\varepsilon=\frac1{20}$. By Theorem 1 with $n=3m$ the best payoff of the receiver is $\frac12+\frac{\alpha}{6m}$. So it is

- at least $\frac12+\frac{6773}{40640}$ in case (A1);
- at most $\frac12+\frac{6767}{40640}$ in case (A2).

The difference is $\frac{3}{20320}\gt\frac{1}{7620}$. Suppose that a method finds an equilibrium within $\frac1{7620}$ of the best. In case (A1) its payoff is above $\frac12+\frac{6767}{40640}$, in case (A2) it is not. So the method tells the two cases apart. The same holds for the factor $1-\frac1{7620}$, since the payoffs are at most $1$. $\blacksquare$

*The value alone.* An estimate of the best value that is never too high and at most $\frac{1}{7620}$ too low tells the cases apart in the same way. An estimate that may err on both sides does so if its error is below $\frac{3}{40640}$, half the gap.

## What is not in Lean
1. Lemma A.1, the known theorem on formulas. It is cited.
2. That the game can be written down in a time that grows only like the square of $m$. It is a table with $6m$ states and $9m$ actions, and each entry is read off the formula.
