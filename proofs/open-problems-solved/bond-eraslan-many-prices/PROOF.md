# Trade at many prices when the buyer names the price

The conjecture is in Appendix B, page 1700, of Philip Bond and Hülya Eraslan, Information-Based Trade, Journal of Economic Theory 145(5), 2010. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## The market

The state is $a$ or $b$, each with the chance $\frac{1}{2}$. The seller sees the signal $s_1$ and the buyer $s_2$, independent of each other given the state. The densities $f_{ia}$ and $f_{ib}$ of $s_i$ are continuous and positive, and $\frac{f_{ia}(s)}{f_{ib}(s)}$ rises strictly from $0$ to infinity. They are mirror images: $f_{ia}(-s)=f_{ib}(s)$.

Whoever owns the asset in the end chooses an action. With the chance $q$ for the state $a$ the best action is worth $V(q)$. This function is continuous. We assume that $V(q)=V(1-q)$ and that $V$ has its smallest value $c\gt0$ only at $q=\frac{1}{2}$. Since $V$ is a maximum of straight lines, it is convex, so it rises from $\frac{1}{2}$ to $1$.

The buyer names a price $p$ from a finite set $P$ that contains $0$. The seller sells or keeps the asset. In an equilibrium the seller sells if the price is above the value given $s_1$ and the offer, and keeps the asset if it is below. The buyer's offer is best for each $s_2$, where the buyer reckons with what a sale says about $s_1$. After offers that are never made, any belief of the seller is allowed.

*Theorem.* For every $n$ there is a $\delta\gt0$ such that the following holds. If $P$ is finite, contains $0$, and has a point closer than $\delta$ to every number in $[c,V(1)]$, then there is an equilibrium with trade at $n$ or more prices. Each has a positive probability and lies strictly between $c$ and $V(1)=V(0)$.

## Step 1: signals that tell how sure one is, but not of what

Let $q_i(s)$ be the chance of the state $a$ given $s_i=s$, and let $W_i(s)=V(q_i(s))$ be the value given this signal alone. By the mirror property $q_i(-s)=1-q_i(s)$, so $W_i(-s)=W_i(s)$. Also $W_i(s)=c$ only at $s=0$.

Let $A$ be a set of signals that contains $-s$ whenever it contains $s$. By the mirror property $s_i\in A$ has the same probability in both states. So to learn that $s_i\in A$ says nothing about the state.

## Step 2: an equilibrium for every list

*The seller* sells at $p$ if $W_1(s_1)\lt p$. This is a set as in Step 1. Let $A(p)$ be its probability, the same in both states.

*The buyer* with the value $w=W_2(s_2)$ learns nothing from a sale. So the offer $p$ brings $A(p)(w-p)$. Since $P$ is finite, there is a best offer. The buyer takes the lowest best one. It depends on $w$ only, so it is the same for $s_2$ and $-s_2$.

*The seller again.* By Step 1 an offer that is made says nothing about the state. The value to the seller is then $W_1(s_1)$, and the rule above is right. After an offer that is never made, let the seller keep the belief from $s_1$. So this is an equilibrium.

## Step 3: offers do not come down to $c$

We have $A(p)=0$ for $p\le c$ and $A(p)\gt0$ for $p\gt c$. As $p$ falls to $c$, $A(p)$ falls to $0$, because $W_1=c$ only at one signal.

Let $c\lt M\le V(1)$, and look at buyers with $w$ between $\frac{c+M}{2}$ and $M$. Let $P$ be so fine that it has a point $p_0$ between $c+\frac{M-c}{8}$ and $c+\frac{3(M-c)}{8}$. The offer $p_0$ brings these buyers at least

$$
u=A\left(c+\frac{M-c}{8}\right)\cdot\frac{M-c}{8}\gt0 .
$$

This number does not depend on $P$. A best offer $p$ brings at least as much. So $A(p)\gt0$ and $p\gt c$, further $p\lt w\lt M$, and

$$
A(p)\ge\frac{u}{M-c}.
$$

Since $A$ falls to $0$ at $c$, there is an $M'$ with $c\lt M'\lt M$ such that $A(p)\lt\frac{u}{M-c}$ for all $p\le M'$. It does not depend on $P$ either. So all these buyers offer prices strictly between $M'$ and $M$.

## Step 4: many separate ranges

Begin with $M_0=V(1)$. Step 3 gives $M_1$. Use Step 3 again with $M_1$ in the place of $M_0$, and so on, $n$ times. This gives

$$
V(1)=M_0\gt M_1\gt\cdots\gt M_n\gt c .
$$

Let $P$ be fine enough for all $n$ steps. In step $k$ the buyers with $w$ between $\frac{c+M_{k-1}}{2}$ and $M_{k-1}$ offer prices between $M_k$ and $M_{k-1}$. These buyers have a positive probability, because $W_2$ is continuous and takes all values from $c$ up to, but not including, $V(1)$. The set $P$ is finite, so at least one price in this range is offered with a positive probability. It is above $c$, so it is accepted with a positive probability. The $n$ ranges have no price in common. So there is trade at $n$ or more prices, all between $c$ and $V(1)$. $\blacksquare$

## Remarks (on paper only)

*Trade does not fade away with a finer list.* In Step 3 with $M=V(1)$ neither the probability of these buyers nor the bound on $A(p)$ depends on $P$. So the probability of a trade stays above a positive number however fine $P$ is.

*What the symmetry does.* In these equilibria an offer shows how sure the buyer is, but not of which state. Without symmetry an offer can say something about the state itself, and the seller has to take this into account. The proof does not treat that case. The numerical example of the authors, with the payoffs $2$ and $1$, belongs to it.
