# Two weaker forms of law invariance give the strong one on every space

The question is in Remark 1 of Tolulope Fadina, Yang Liu and Ruodu Wang, A Framework for Measures of Risk under Uncertainty, Finance and Stochastics 28(2), 2024 (arXiv:2110.10792v2, page 13). The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## Setting

Let $(\Omega,\mathcal{F})$ be a measurable space. A probability measure on it is *atomless* if some random variable is uniform on $[0,1]$ under it. A *loss* is a bounded random variable. Let $\Psi(X|P)$ be a real number for each loss $X$ and each atomless $P$. The three conditions are:

- (B1) if $X$ under $P$ has the same law as $Y$ under $Q$, then $\Psi(X|P)=\Psi(Y|Q)$,
- (B2) the same, asked only for $Q=P$,
- (B3) the same, asked only for $Y=X$.

*Theorem.* (B1) holds if and only if (B2) and (B3) hold.

That (B1) gives the other two is clear from the definitions. The work is in the other direction.

## Step 1: a uniform variable for a part of a measure

Let $P$ be atomless and let $m$ be a finite measure with the mass $d\gt0$ such that $m(T)\le P(T)$ for every event $T$. Then there is a variable $U$ with values in $[0,1]$ such that $m(U\in S)=d\cdot|S|$ for every Borel set $S$, where $|S|$ is the length of $S$.

To see this, let $U'$ be uniform under $P$. A single value of $U'$ has the probability $0$ under $P$, so also under $m$. Hence the law of $U'$ under $\frac{m}{d}$ has a continuous distribution function $H$. Put $U=H(U')$. A variable put into its own continuous distribution function is uniform. So $U$ is uniform under $\frac{m}{d}$.

## Step 2: one variable that is uniform under both

Let $P$ and $Q$ be atomless. Let $p$ and $q$ be their densities with respect to $P+Q$. Split $\Omega$ into

$$
A=\text{ where }p\gt q,\qquad B=\text{ where }p\lt q,\qquad C=\text{ where }p=q.
$$

Let $m_1$ be the measure $P-Q$ on $A$ and $m_2$ the measure $Q-P$ on $B$. Both are nowhere negative. They have the same mass $d$, because $P$ and $Q$ both have the mass $1$ and agree on $C$. Also $m_1\le P$ and $m_2\le Q$.

If $d\gt0$, Step 1 gives $U_1$ for $m_1$ and $U_2$ for $m_2$. If $d=0$, any two variables with values in $[0,1]$ will do. Let $U$ be uniform under $P$. Put

$$
Z=U_1\text{ on }A,\qquad Z=U_2\text{ on }B,\qquad Z=U\text{ on }C.
$$

*Same law.* For a Borel set $S$ the parts of $A$, $B$ and $C$ give

$$
P(Z\in S)-Q(Z\in S)=m_1(U_1\in S)-m_2(U_2\in S)+0=d|S|-d|S|=0.
$$

*No atoms.* Fix a number $z$. On $A$ we have $m_1(U_1=z)=0$. The density $p-q$ of $m_1$ is positive on $A$, so the event that $U_1=z$ in $A$ has the measure $0$ under $P+Q$, and so under $P$. The same holds on $B$. On $C$ we have $P(U=z)=0$. So $P(Z=z)=0$.

So $Z$ has the same law under $P$ and $Q$, and this law has a continuous distribution function $H$. Then $V=H(Z)$ is uniform on $[0,1]$ under $P$ and under $Q$.

## Step 3: one variable with a given law under both

Let $X$ be a loss with $|X|\le b$. There is a function $f$ on $[0,1]$ such that $f$ of a uniform variable has the law of $X$ under $P$: take the quantile function, and cut its values to the range from $-b$ to $b$. Put $W=f(V)$. This is a bounded variable, and by Step 2 it has the law of $X$ under $P$ both under $P$ and under $Q$.

## Step 4: the theorem

Let (B2) and (B3) hold, and let $X$ under $P$ have the same law as $Y$ under $Q$. Take $W$ from Step 3. Then

$$
\Psi(X|P)=\Psi(W|P)=\Psi(W|Q)=\Psi(Y|Q).
$$

The first equation is (B2) for $P$, the second is (B3) for $W$, and the third is (B2) for $Q$. This is (B1). $\blacksquare$

## Remarks

Nothing about $\Omega$ was used except that $P$ and $Q$ are atomless. The article takes another way for standard Borel spaces, through a third scenario.

Step 2 can also be taken from a theorem of Lyapunov (1940). By it the pairs $(P(T),Q(T))$ for all events $T$ fill a convex set. So there is a family of events that grows with $s$ and has $P(T_s)=Q(T_s)=s$ for all $s$ between $0$ and $1$, and from it one gets $V$. The proof above does not need this theorem.
