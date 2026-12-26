# Deciding whether a fire sale game has a pure equilibrium is NP-hard

Question: Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi, Equilibria and Convergence in Fire Sale Games, arXiv 2206.14429, version 3, Section 7, page 19. This is a part of an answer: the exact complexity class remains open. The file `Main.lean` proves the equivalence below.

## Setting
Fund $i$ holds the share $x_{ij}$ of asset $j$ and keeps the part $y_i$ of all of it. With $X_j=\sum_iy_ix_{ij}$, other assets $a_i^I$ and debts $l_i$,

$$a_i=a_i^I+y_i\sum_jx_{ij}p_j(X_j),\qquad e_i=a_i+(1-y_i)\sum_jx_{ij}\left((1-\alpha)p_j(1)+\alpha p_j(X_j)\right)-l_i.$$

A fund with $y_i\gt0$ must have $e_i\gt0$ and $a_i\le\lambda e_i$. Its utility is $e_i$. We take $\alpha=\frac{1}{100000}$ and $\lambda=2$, and the prices

$$p_1(x)=\min\left(\tfrac{9991}{100}x,\tfrac{999}{100}+\tfrac{x}{100}\right),\qquad p_2(x)=\min\left(\tfrac{999993}{300}x,\tfrac{99999}{100}+\tfrac{x}{100}\right),$$

$$q_2(x)=\min\left(\tfrac{399997}{100}x,\tfrac{99999}{100}+\tfrac{x}{100}\right),\qquad p_3(x)=10000x.$$

They are increasing and concave with $p(0)=0$. The kinks are at $\frac{1}{10}$, $\frac{3}{10}$ and $\frac{1}{4}$. As long as no asset of a fund passes a kink, $e_i$ is a convex function of $y_i$ (Proposition 5 of the paper). So a best choice is $0$, $1$, a kink, or the point where the leverage cap binds.

## Theorem
For each formula with $n$ variables and $m$ clauses, each with three different literals, the game below has a pure Nash equilibrium exactly when the formula can be satisfied.

## The game
Let $c=\frac{1}{10^{10}(m+1)}$.

*For each variable* there are two funds $T$ and $F$, for true and false, both with other assets $750$ and debts $700$. Each holds all of an asset of its own with the price $p_1$, and they share an asset with the price $p_2$, half each.

*For each clause* there are two funds $P$ and $Q$. $P$ has other assets $750c$ and debts $600c$, $Q$ has $11850c$ and $11000c$. $P$ holds all of an asset with the price $cp_1$, and $Q$ all of an asset with the price $cp_3$. One more asset has the price $cq_2$. $P$ holds $\frac{1}{2}$ of it, $Q$ holds $\frac{1}{5}$, and the funds of the three literals of the clause hold $\frac{1}{10}$ each.

These are $2n+2m$ funds and $3n+3m$ assets, with numbers of a length that grows as the logarithm of $m$. So the game can be written down in polynomial time.

The clause assets together are worth at most $100mc\le10^{-8}$ to the fund of a literal. So they change its assets and its own money by at most $10^{-8}$.

## Step 1: exactly one of $T$ and $F$ sells
Look at $T$ and leave the clause assets out. The following bounds are exact calculations with fractions, and Lean proves them.

- If $y_F\le\frac{12}{100}$, then $y_T=\frac{725}{1000}$ is allowed and better than $0$ and than all kinks by at least $10^{-5}$. The leverage cap binds slightly above. So the best choice lies between $\frac{7}{10}$ and $\frac{3}{4}$.
- If $y_F\ge\frac{15}{100}$, every allowed $y_T\gt0$ is worse than $0$ by at least $2\cdot10^{-4}$.
- If $y_F$ lies between, the kinks are worse than the better one of $0$ and $\frac{725}{1000}$ by at least $10^{-5}$.

All bounds are larger than $10^{-8}$, so they stay true with the clause assets. In an equilibrium each of $y_T$, $y_F$ is therefore $0$ or between $\frac{7}{10}$ and $\frac{3}{4}$. By the first bound not both are $0$, and by the second not both are large. So exactly one is $0$.

## Step 2: a clause with a true literal can rest, one without cannot
Divide all amounts of $P$ and $Q$ by $c$; this changes no comparison. Let $s$ be one tenth of the sum of the parts kept by the three literal funds.

*If $\frac{7}{100}\le s\le\frac{225}{1000}$, then $y_P=0$, $y_Q=1$ are best against each other.* Against $y_Q=1$ the shared asset is above its kink for every $y_P$. So $P$ compares only $0$, $\frac{1}{10}$ and $1$, and $0$ is better than the others by at least $2.7\cdot10^{-4}$. Against $y_P=0$ the choice $y_Q=1$ is allowed, and better than $0$ and than the kink by at least $0.09$.

*If $s=0$, no pair is.* Against every $y_Q$ the choice $y_P=1$ is allowed, and the kinks are worse than the better one of $0$ and $1$ by at least $1.7\cdot10^{-4}$. So $P$ chooses $0$ or $1$. If $y_P=0$ or $y_P=1$, the shared asset does not pass its kink for any $y_Q$, so $Q$ compares only $0$ and $1$. Now

- if $y_P=0$, then $Q$ prefers $0$ (by about $39.9$);
- if $y_P=1$, then $Q$ prefers $1$ (by about $0.0994$);
- if $y_Q=0$, then $P$ prefers $1$ (by about $0.0026$);
- if $y_Q=1$, then $P$ prefers $0$ (by about $0.0004$).

So each pair of choices is left by one of the two.

## Step 3: the equivalence
*From an equilibrium to a solution.* By step 1 exactly one of $T$ and $F$ keeps a part, for each variable. Call the variable true if it is $T$. If all literals of some clause were false, then $s=0$ for this clause, and by step 2 its funds $P$ and $Q$ could not both be at rest. So all clauses are satisfied.

*From a solution to an equilibrium.* Let $P$ sell and $Q$ keep all, in each clause. Let the funds of false literals sell. The funds of true literals must keep as much as the leverage cap allows. They touch each other through the clause assets, so these choices are found together. Consider all choices between $\frac{725}{1000}$ and $\frac{73}{100}$ that meet the cap for each of these funds. If one fund keeps more, the assets of the others are worth more, and this helps them to meet the cap. So the largest value of each fund over all these choices gives again such a choice, and there the cap binds for each. All assets of these funds are then above their kinks, and by step 1 each of them has its best choice, as do the funds of false literals. Each clause has one to three true literals, so $\frac{725}{10000}\le s\le\frac{219}{1000}$, and by step 2 its $P$ and $Q$ are at rest. $\blacksquare$

## Conclusion
To decide whether a formula with three literals in each clause can be satisfied is NP-hard (Cook 1971, Karp 1972). This stays true with three different literals: drop clauses that contain a variable and its opposite, remove repeated literals, and fill up short clauses with new variables in all combinations. So it is NP-hard to decide whether a fire sale game has a pure equilibrium, already for this $\alpha$, this leverage cap, and concave, piecewise linear prices.
