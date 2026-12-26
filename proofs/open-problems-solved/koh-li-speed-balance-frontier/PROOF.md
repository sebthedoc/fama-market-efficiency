# Binary bad news does not trace the frontier of speed and balance

Koh and Li, Balanced Social Learning, arXiv 2610.25814, version 1, footnote 30.

## Setting

Two actions, each of high value with chance 3/10, independently. In each period a person draws tastes $\lambda=(\lambda_1,\lambda_2)$, uniform on $[0,1/2]^2$, sees the whole record, and takes the action with the larger $\lambda_i+\mu_i$, where $\mu_i$ is the belief that action $i$ has high value. The action taken then gives one signal.

The experiment $\phi$ has the signals a, b and bad:

|  | a | b | bad |
|---|---|---|---|
| high value | 3/10 | 7/10 | 0 |
| low value | 3/25 | 7/1000 | 873/1000 |

Binary bad news $\phi^p$ gives bad news with chance $p$ if the value is low and never if it is high.

For a gap $g=\mu_i-\mu_j$ in the beliefs, action $i$ is taken with chance $\Gamma(g)$: 0 for $g\le-1/2$, $2(1/2+g)^2$ for $-1/2\le g\le 0$, $1-2(1/2-g)^2$ for $0\le g\le 1/2$, and 1 for $g\ge 1/2$.

$V$ is the chance that the loss in each period goes to zero. $S=(1-\delta)\,E\sum_t\delta^t\,1\{\text{the action taken has the higher value}\}$, with $\delta=1/4$.

## Step 1. Balance

If at least one action has low value, learning succeeds almost surely, for $\phi$ and for every $\phi^p$ with $p>0$. If both have high value (chance 9/100), no bad news ever comes and beliefs never fall. Two things can happen.

- The gap reaches 1/2. Then one action is never taken again, its belief stays where it is, and the loss does not go to zero.
- Both beliefs exceed 1/2. Then the gap stays below 1/2 for ever, both actions are taken infinitely often, both beliefs go to 1, and the loss goes to zero.

For $\phi$ a finite tree of records gives a lower bound for the chance of the second case, and so for $V(\phi)$, which is 0.91439 to five places. For $\phi^p$ with $4/5\le p\le 1$ the beliefs lie between their values at the two ends of this interval, and $\Gamma$ rises with the gap. So the chance of the first case within two steps has a lower bound that holds for all these $p$ at once. The comparison of the two rational numbers gives

$$V(\phi^p)\le V(\phi)-\tfrac{1}{1000}\qquad\text{for }4/5\le p\le 1.$$

## Step 2. Speed

If both values are equal (chance 58/100), every choice counts as right. The two other states are alike by symmetry. For $\phi$ the sum over the first periods is a lower bound for $S(\phi)$, since all terms are positive. For $\phi^p$ take $p$ from $[0,2/5]$ or from $[2/5,4/5]$. In each of the two intervals the beliefs again lie between their values at the ends, and backward induction over six periods, with the worst case taken at every step and every later period counted as right, bounds $S(\phi^p)$ from above. The comparison of rational numbers gives

$$S(\phi^p)\le S(\phi)-\tfrac{1}{10000}\qquad\text{for }0\le p\le 4/5.$$

## Step 3. The conclusion

Every $p$ falls under Step 1 or Step 2. So no $\phi^p$ comes within 1/100000 of $\phi$ in both $V$ and $S$.

The pairs $(V,S)$ of all experiments lie in the unit square. In the closure of this set take the point with the largest sum $V+S$ among those that are at least $(V(\phi),S(\phi))$ in both coordinates. It exists, since this part of the closure is compact, and no other point of the closure beats it. By the margin it is no limit of pairs of binary bad news. So it is a point of the frontier that binary bad news does not reach.

## Speed as the rate of Definition 2

There the speed of $\phi$ is $\frac{3}{10}\ln\frac{5}{2}+\frac{7}{10}\ln 100\approx 3.499$, and that of $\phi^p$ is $-\ln(1-p)$. By Step 1 a $\phi^p$ that comes close to $V(\phi)$ has $p<4/5$, so its speed is below $\ln 5\approx 1.609$.

## What Lean proves

Everything above from the definition of the model, with the event of success as in the paper: the law of the records, Bayes' rule, the almost sure statements of Step 1, both comparisons, and the last step for experiments with three signals. It also proves that the example meets the standing assumptions of the paper, path balance among them. The last step for experiments of every kind uses the same argument and is on paper.
