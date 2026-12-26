# Belief conjectures do not always have finite witnesses

Question: FayazBakhsh and Fazli, Who Observes Whom: Network Rationalizability and Its Complexity, arXiv 2611.20110, version 1, Section 8, page 12, second question. The file `Main.lean` proves the theorem.

## Definitions
Each player has the actions $0$ and $1$. An outcome $s$ gives each player $j$ the chance $s_j$ of action $1$. Let $T$ be a set of outcomes. For $s$ in $T$ and a player $j$, let $W_j(s,T)$ be the outcomes in $T$ that agree with $s$ at $j$ and at all players whom $j$ sees. $T$ is self-sustaining under belief conjectures if for every $s$ in $T$ and every $j$ there is a distribution on finitely many outcomes of $W_j(s,T)$ against which $s_j$ is a best choice. It is self-sustaining under point conjectures if one outcome is always enough.

## The game
The players are $1,2,3$, counted in a circle, and the observers $R_1,R_2,R_3$. Player $i$ sees $i+1$ and $R_i$. The observer $R_i$ sees $i+1$ and $i+2$. These are twelve links. For both $i$ and $R_i$ action $0$ pays $0$, and action $1$ pays on average

$$d_i(s)=2s_{i+2}-s_{i+1}.$$

So action $0$ is best if the mean of $d_i$ under the belief is at most $0$, action $1$ if it is at least $0$, and a chance strictly between is best only if the mean is $0$.

## Theorem
Let $s^\ast$ have $s_1=s_2=s_3=\frac{1}{2}$ and $s=1$ for the observers. Then $s^\ast$ lies in a set that is self-sustaining under point conjectures. Every set that is self-sustaining under belief conjectures and contains $s^\ast$ is infinite.

## Part 1: the outcome is reasonable
Let $S$ be the set of all $s$ with $0\lt s_i\lt1$ for $i=1,2,3$ such that each observer has $s=1$ and $d_i(s)\ge0$, or $s=0$ and $d_i(s)\le0$. It contains $s^\ast$, as $d_i(s^\ast)=\frac{1}{2}$.

*An observer* $R_i$ sees both numbers in $d_i$. The outcome $s$ itself is a point conjecture that justifies the choice.

*A player* $i$ takes the outcome $s'$ that agrees with $s$ at $i$, $i+1$ and $R_i$ and has $s'_{i+2}=\frac{1}{2}s_{i+1}$. The other two observers choose $1$ if their $d$ at $s'$ is at least $0$, and $0$ otherwise. Then $d_i(s')=0$. So $s'$ is in $S$, whatever $R_i$ chooses, and player $i$ is indifferent.

## Part 2: every witness is infinite
Let $T$ be self-sustaining under belief conjectures and contain $s^\ast$.

*One step.* Let $s$ be in $T$ with $0\lt s_i\lt1$ for $i=1,2,3$, and let $i$ be one of these players. Then there is $s'$ in $T$ with $s'_i=s_i$, $s'_{i+1}=s_{i+1}$ and $s'_{i+2}=\frac{1}{2}s_{i+1}$.

*Proof.* Player $i$ has a belief on finitely many outcomes $s'$ of $W_i(s,T)$, with positive chances, and the mean of $d_i(s')$ is $0$. All these $s'$ agree with $s$ at $i$, $i+1$ and $R_i$. Each of them is in $T$, so the choice of $R_i$ is best there against some belief. But $R_i$ sees $i+1$ and $i+2$, so $d_i$ has the same value $d_i(s')$ in every outcome that $R_i$ holds possible. If $R_i$ chooses $0$, then $d_i(s')\le0$ for all $s'$ in the belief of player $i$. If $R_i$ chooses $1$, then $d_i(s')\ge0$ for all of them. If $R_i$ mixes, it is $0$. In each case all values lie on one side of $0$, and their mean is $0$. So each of them is $0$, which says $s'_{i+2}=\frac{1}{2}s_{i+1}$. $\blacksquare$

*The chain.* Start with $s^\ast$ and take the step for player $1$, then $2$, then $3$, then $1$ again, and so on. After step $r$ the newest value is $2^{-(r+1)}$, and all values stay strictly between $0$ and $1$. The next player in the circle sees this newest value. After $3n$ steps the value at player $2$ is $2^{-(3n+1)}$. So these outcomes of $T$ are all different, and $T$ is infinite. $\blacksquare$

## What is due to the authors
The three players in the circle are the game of Theorem 6.2 of the paper, with payoffs doubled, and the chain of halvings is their proof for point conjectures. Without the observers their game has finite witnesses under belief conjectures, by part (iii) of the same theorem.
