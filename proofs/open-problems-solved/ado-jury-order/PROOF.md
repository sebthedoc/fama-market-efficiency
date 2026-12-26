# The ascending-descending order is not always the best

Question: Steve Alpern and Bo Chen, Optimizing Voting Order on Sequential Juries, arXiv 2006.14045v2, page 24, Conjecture 1. The file `Main.lean` proves that the conjecture is false.

## The model
Two cases A and B have chance $\frac12$ each. A voter of ability $a$ gets a signal $s$ in $[-1,1]$ with density $\frac{1+as}{2}$ in case A and $\frac{1-as}{2}$ in case B. If the chance of A before the signal is $t$, the voter votes A exactly if $s\ge c$, where by equation (5) of the paper

$$c=\frac{1-2t}{a},$$

cut off at $-1$ and at $1$. The chance of a vote for A is the integral of the density from $c$ to $1$:

$$\frac{1-c}{2}+\frac{a(1-c^2)}{4}\ \text{ in case A},\qquad\frac{1-c}{2}-\frac{a(1-c^2)}{4}\ \text{ in case B}.$$

After each vote the chance $t$ is updated by Bayes' rule with these numbers.

## The calculation
If all abilities are rational, every threshold and every chance above is rational. So the reliability of an order of five voters is a finite sum of rational numbers over the at most 32 possible courses of the vote. It adds the courses with at least three votes for A in case A and those with at least three votes for B in case B, each with weight $\frac12$.

For the abilities $\frac14,\frac5{16},\frac38,\frac7{16},\frac12$ the sums are

- $0.6674148\ldots$ for the ascending-descending order $\frac38,\frac7{16},\frac12,\frac5{16},\frac14$;
- $0.6674286\ldots$ for the order $\frac5{16},\frac7{16},\frac12,\frac38,\frac14$.

The second is larger, so the conjecture fails. $\blacksquare$

## What Lean proves
`Main.lean` defines the reliability with the integrals above. It proves that a program in exact fractions gives the same number, and compares the two sums (`Jury.better`). `Jury.conjecture_false` is the denial of the conjecture for all odd numbers of voters.

## How it was found
By a random search over groups of voters with all their orders, and then over abilities with small denominators. As a test of the program, no order was better than the ascending-descending one in 1.38 million random groups of three, as Theorem 2 of the paper says. The figures in this section do not come from Lean.
