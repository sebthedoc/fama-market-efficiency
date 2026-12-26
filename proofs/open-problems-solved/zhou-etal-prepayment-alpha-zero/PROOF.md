# A network of debts in which no set of early payments is stable

The question comes from Zhou, Wang, Varsos, Bishop, Savani, Calinescu and Wooldridge, Selfishly Prepaying in Financial Credit Networks, Journal of Artificial Intelligence Research 81, 2024, page 903. The file `Main.lean` proves the theorem.

## The rules

Firm $i$ has cash $e_i\ge0$ and owes $l_{ij}\ge0$ to firm $j$.

- *Early payments.* A firm may pay some of its debts early, each in full. Together they may be at most its own cash $e_i$. The amounts move from the cash of the debtor to the cash of the creditor, and these debts are gone.
- *The settlement, with $\alpha=0$.* The assets of a firm are its cash and the payments it receives. A firm whose assets are at least its remaining debts pays them all. Any other firm is in default and pays nothing. If several sets of payments agree with this rule, the largest counts.
- *The aim.* Each firm wants the largest assets after the settlement. A set of early payments is a pure Nash equilibrium if no firm can have larger assets by changing its own early payments alone.

*Theorem.* There is a network of seven firms with no pure Nash equilibrium.

## The network

| Firm | Cash | Debts |
|---|---|---|
| $A$ | $2$ | $2$ to $X$, $4$ to $S$ |
| $B$ | $2$ | $2$ to $Y$, $4$ to $S$ |
| $X$ | $0$ | $1$ to $P$, $1$ to $Q$ |
| $Y$ | $0$ | $1$ to $P$, $1$ to $Q$ |
| $P$ | $2$ | $3$ to $B$ |
| $Q$ | $1$ | $3$ to $A$ |
| $S$ | $0$ | none |

*The idea.* $P$ needs one more to pay $B$, so it pays if $X$ or $Y$ pays. $Q$ needs two more to pay $A$, so it pays only if both pay. This makes $A$ want to act together with $B$, and $B$ want to act only when $A$ does not.

## Step 1. Who can pay early

A firm can pay a debt early only if the debt is at most its cash. For $A$ this leaves the debt of $2$ to $X$, and for $B$ the debt of $2$ to $Y$. $X$ and $Y$ have no cash. $P$ has $2$ and owes $3$, and $Q$ has $1$ and owes $3$. $S$ owes nothing. So there are four feasible sets of early payments: nobody, only $A$, only $B$, both.

## Step 2. A and B are always in default

The only debt to $A$ is the $3$ of $Q$. If $A$ waits, it has at most $2+3=5$ and owes $6$. If $A$ has paid $X$ early, it has at most $0+3=3$ and owes $4$. So $A$ is in default in each case. For $B$ the same holds, with the $3$ of $P$. Hence $A$ and $B$ pay nothing at the settlement.

## Step 3. The other firms

- $X$ has $2$ if $A$ paid early, and $0$ otherwise. It owes $2$. So $X$ pays $1$ to $P$ and $1$ to $Q$ exactly if $A$ paid early. In the same way $Y$ pays exactly if $B$ paid early.
- $P$ has $2$, and $1$ more for each of $X$ and $Y$ that pays. It owes $3$. So $P$ pays $3$ to $B$ exactly if at least one of $A$ and $B$ paid early.
- $Q$ has $1$, and $1$ more for each of $X$ and $Y$ that pays. It owes $3$. So $Q$ pays $3$ to $A$ exactly if both paid early.

Each payment follows from the ones before it. So in each of the four cases there is only one set of payments that agrees with the rule, and it is also the largest.

## Step 4. The four cases

| Paid early | Assets of $A$ | Assets of $B$ |
|---|---|---|
| nobody | $2$ | $2$ |
| only $B$ | $2$ | $0+3=3$ |
| both | $0+3=3$ | $0+3=3$ |
| only $A$ | $0$ | $2+3=5$ |

- Nobody paid early: $B$ gets $3$ instead of $2$ by paying.
- Only $B$: $A$ gets $3$ instead of $2$ by paying too.
- Both: $B$ gets $5$ instead of $3$ by waiting.
- Only $A$: $A$ gets $2$ instead of $0$ by waiting.

In each case one firm gains by changing its own choice alone. So none of the four is a pure Nash equilibrium. $\blacksquare$

All gains are strict, so nothing depends on how a firm chooses between equal amounts.
