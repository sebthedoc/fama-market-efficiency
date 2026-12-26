# The smallest prediction interval is not a function of finitely many averages

## Theorem
Let $0 < \alpha < 1$ and $k \ge 0$. There are no $\varphi$ from the real line to $\mathbb{R}^k$ and no $f$ from $\mathbb{R}^k$ to closed intervals such that for every probability distribution $p$ with finite support the interval $f(E_p \varphi(Y))$ has mass at least $\alpha$ under $p$ and is the shortest such interval whenever that is unique.

In the words of Frongillo and Kash: with respect to linear properties, the elicitation complexity of the smallest prediction interval is infinite. That it is at most countably infinite is their Proposition 5.

## The points
Suppose $\varphi$ and $f$ exist. Put $m = k + 1$ and take a whole number $L \ge 1$ with $(1 - \alpha)/L < \alpha/2$. Let $S$ consist of the points $x_j = 10j$ and $y_j = 10j + 1$ for $j = 0, \dots, m - 1$ and $z_r = 100(m + 1 + r)$ for $r = 0, \dots, L - 1$. Two different points of $S$ lie within distance 1 of each other only if they are $x_j$ and $y_j$ for one $j$. All other distances are at least 9.

## Step 1: a direction that the averages do not see
Consider changes $v$ of the masses, that is, functions $v$ from $S$ to the real numbers. The conditions $\sum_w v(w) = 0$ and $\sum_w v(w) \varphi_\ell(w) = 0$ for $\ell = 1, \dots, k$ are $k + 1$ linear equations. The $m + 1 = k + 2$ linear functions $\sum_w v(w)$ and $v(x_j) + v(y_j)$, $j = 0, \dots, m - 1$, are linearly independent: a combination that vanishes has coefficient 0 at the total, as one sees at $z_0$, and then at every pair, as one sees at $x_j$. So they do not all vanish on the solutions of the $k + 1$ equations, whose space has dimension at least $|S| - (k + 1)$, while the functions have a common kernel of dimension $|S| - (k + 2)$. Hence there is a solution $v$ and an index $j$ with $v(x_j) + v(y_j) \ne 0$. Replacing $v$ by $-v$ if needed, let $v(x_j) + v(y_j) < 0$.

## Step 2: a distribution whose shortest interval is the pair $j$
Let $\delta > 0$ be small. Let $p$ put mass $\alpha/2$ on each of $x_j$ and $y_j$, mass $\delta$ on each point of the other pairs, and share the rest equally among the points $z_r$. All masses are positive. The interval $[x_j, y_j]$ has length 1 and mass exactly $\alpha$. An interval of length at most 1 that is different from it holds at most one point of $S$, with mass at most $\alpha/2$ (or $\delta$, or less than $\alpha/2$ at a $z_r$), or another pair, with mass $2\delta$. For small $\delta$ all these are below $\alpha$. So $[x_j, y_j]$ is the one shortest interval with mass at least $\alpha$, and $f(E_p \varphi(Y)) = [x_j, y_j]$.

## Step 3: the contradiction
For small $\varepsilon > 0$ the function $q = p + \varepsilon v$ is a probability distribution with the same $k$ averages as $p$. So $f$ gives the same interval $[x_j, y_j]$ for $q$. But its mass under $q$ is $\alpha + \varepsilon (v(x_j) + v(y_j)) < \alpha$, against the first demand on $f$. $\blacksquare$

## What Lean proves
`exists_full_support_pair_dist` is Step 2, `tangent_annihilates_pair` and `no_linear_elicitation_dim_lt_m` hold the algebra of Step 1, and `smallest_interval_not_finitely_linear_elicitable` is the theorem.
