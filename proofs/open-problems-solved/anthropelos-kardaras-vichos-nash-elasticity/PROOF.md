# Exactly one Nash equilibrium in submitted elasticities

The question is footnote 3 of Michail Anthropelos, Constantinos Kardaras and Georgios Vichos, Effective Risk Aversion in Thin Risk-Sharing Markets, Mathematical Finance 30(4), 2020 (page 16 of arXiv:1707.05096v2). Numbers in brackets such as (2.6) are those of that version. The Lean files are in the folder [AKV](AKV), and the theorem is in [AKV/Main.lean](AKV/Main.lean). This text gives the same proof in words.

## The game

There are $n\ge2$ traders with risk tolerances $\delta_i\gt0$ and betas $\beta_i$ with $\sum_i\beta_i=1$. Put $b_i=1+\beta_i$ and $b_i^+=\max(0,b_i)$. So $\sum_ib_i=n+1$. Each trader submits $\theta_i\in[0,\infty]$. Write $\theta_{-i}$ for the sum of the others, and $k=\frac{\theta_i}{\theta_i+\theta_{-i}}$ for the share of trader $i$. For $0\lt\theta_{-i}\lt\infty$ the utility is, up to a constant and a positive factor, (2.4):

$$
\frac{(1-k)k}{\theta_{-i}}-\frac{k^2}{2\delta_i}-\beta_i\frac{1-k}{\theta_{-i}}.
$$

It is strictly concave in $k$. So there is one best response (2.3):

- If $b_i\le0$, it is $\theta_i=0$.
- If $b_i\ge2+\frac{\theta_{-i}}{\delta_i}$, it is $\theta_i=\infty$.
- Otherwise it is the finite $\theta_i\gt0$ with $\left(2+\frac{\theta_{-i}}{\delta_i}\right)\frac{\theta_i}{\theta_i+\theta_{-i}}=b_i$.

*The others at infinity.* If $\theta_{-i}=\infty$, the price is $0$ and all finite $\theta_i$ give the same utility, while $\theta_i=\infty$ gives less. The paper takes the limit, (2.6): $\theta_i=\delta_ib_i^+$. We do the same.

*The others at zero.* Suppose that $\theta_{-i}=0$ in an equilibrium. Then $\theta_i\gt0$, and every other trader $j$ has chosen $0$ against a positive sum, so $\beta_j\le-1$. Hence $\beta_i\ge1+(n-1)=n\ge2$. With $\theta_{-i}=0$ and $0\lt\theta_i\lt\infty$ the trader pays an amount proportional to $\frac{\beta_i-1}{\theta_i}$, which falls as $\theta_i$ rises. So only $\theta_i=\infty$ is best. If all submit $0$, no price clears the market. We take it that nobody trades, and this is worse for $i$ than $\theta_i=\infty$, since the exposure of $i$ is at least twice as large as $a_I$ (Cauchy and Schwarz).

*Theorem.* There is exactly one vector $(\theta_i)$, not all zero, in which every $\theta_i$ is the best response to $\theta_{-i}$.

## Two kinds of equilibrium

*Extreme.* Some $\theta_k=\infty$. There is only one such trader, since the answer to $\infty$ is finite. By (2.6) all others have $\theta_i=\delta_ib_i^+$. So trader $k$ settles the whole vector, and it is an equilibrium exactly when $\infty$ is the best response of $k$:

$$
\delta_k(b_k-2)\ge\sum_{i\ne k}\delta_ib_i^+.\qquad(\mathrm{E})
$$

(If the right side is $0$, all other $b_i\le0$, so $b_k\ge n+1$, and both (E) and the best response $\infty$ hold.) Two traders $k$ and $l$ cannot both satisfy (E): the two inequalities would give $\delta_k(b_k-2)\ge\delta_lb_l$ and $\delta_l(b_l-2)\ge\delta_kb_k$, and their sum is $-2\delta_k-2\delta_l\ge0$. So there is at most one extreme equilibrium, and there is one exactly when (E) holds for some $k$. This is Lemma 3.5 and Proposition 3.6 of the paper.

*Not extreme.* All $\theta_i$ are finite. Let $J$ be the set of traders with $b_i\gt0$. The others submit $0$. Put $T=\sum_i\theta_i$ and $s_i=\frac{\theta_i}{T}$. Then $\sum_{i\in J}s_i=1$, and $0\lt s_i\lt1$, because $s_i=1$ would mean $\theta_{-i}=0$ with a finite $\theta_i$. The condition for the finite best response becomes

$$
\delta_ib_i=2\delta_is_i+Ts_i(1-s_i),\qquad i\in J.\qquad(1)
$$

Conversely, let $T\gt0$ and $s_i\in(0,1)$ with sum $1$ solve (1). Then $b_i-2=-2(1-s_i)+\frac{Ts_i(1-s_i)}{\delta_i}\lt\frac{T(1-s_i)}{\delta_i}=\frac{\theta_{-i}}{\delta_i}$, so the finite case applies, and $\theta_i=Ts_i$ is an equilibrium.

It remains to show three things: (1) has at most one solution, it has none if (E) holds for some $k$, and it has one if (E) holds for no $k$.

## Step 1: at most one solution of (1)

Let $(s,T)$ and $(s',T')$ be two solutions with $T\ge T'$. Put $D_i=s_i'-s_i$. So $\sum D_i=0$. Subtracting (1) for the two solutions gives

$$
D_i\left(2\delta_i+T'(1-s_i-s_i')\right)=(T-T')s_i(1-s_i).\qquad(2)
$$

All the sums $s_i+s_i'$ together make $2$. So at most one of them is above $1$.

*If* $T=T'$, the right side is $0$. Where $s_i+s_i'\le1$ the bracket is positive and $D_i=0$. At most one trader is left, and $\sum D_i=0$ gives $D_i=0$ there too. The solutions are the same.

*If* $T\gt T'$, the right side is positive. Not all brackets can be positive, since then all $D_i\gt0$. So there is exactly one trader, call it $0$, with a negative bracket. It has $s_0+s_0'\gt1$ and $D_0\lt0$. All others have $s_j+s_j'\lt1$ and $D_j\gt0$. Let $c=\frac{T-T'}{T'}$. Leaving out $2\delta_i\gt0$ in (2) gives

$$
D_j\lt c\frac{s_j(1-s_j)}{1-s_j-s_j'}\quad(j\ne0),\qquad|D_0|\gt c\frac{s_0(1-s_0)}{s_0+s_0'-1}.
$$

For $x,y\ge0$ with $x+y\lt1$ let

$$
G(x,y)=\frac{x(1-x)}{1-x-y}=x+\frac{xy}{1-x-y}.
$$

Let $A=\sum_{j\ne0}s_j$ and $A'=\sum_{j\ne0}s_j'$. Then $s_0=1-A$ and $s_0'=1-A'$, so $A+A'\lt1$ and the bound for $|D_0|$ is $cG(A,A')$. Further

$$
\sum_{j\ne0}G(s_j,s_j')\le A+\frac{\sum_{j\ne0}s_js_j'}{1-A-A'}\le A+\frac{AA'}{1-A-A'}=G(A,A'),
$$

because each denominator $1-s_j-s_j'$ is at least $1-A-A'$ and the product $AA'$ contains all $s_js_j'$. So $\sum_{j\ne0}D_j\lt cG(A,A')\lt|D_0|$, against $\sum D_i=0$.

## Step 2: no solution of (1) if (E) holds for some $k$

Let $(s,T)$ solve (1) and let $k$ satisfy (E). By (E) $b_k\ge2$, so $k\in J$. Put $A=1-s_k\gt0$, the sum of the other $s_j$. By (1)

$$
\delta_k(b_k-2)=TA(1-A)-2\delta_kA,
$$

$$
\sum_{j\ne k}\delta_jb_j=2\sum_{j\ne k}\delta_js_j+T\sum_{j\ne k}s_j(1-s_j)\ge2\sum_{j\ne k}\delta_js_j+TA(1-A),
$$

where the sums are over $J$ and $\sum s_j^2\le A^2$ was used. So the second is strictly larger than the first, against (E).

## Step 3: a solution of (1) if (E) holds for no $k$

Put $t=\frac{1}{T}$. Then (1) reads

$$
s^2-(1+2\delta_it)s+\delta_ib_it=0.\qquad(3)
$$

*All* $b_i\le2$. For every $t\gt0$ let $S_i(t)$ be the smaller root of (3). It is real, continuous in $t$ and lies in $(0,1]$, since the left side of (3) at $s=1$ is $\delta_it(b_i-2)\le0$. It tends to $0$ as $t\to0$ and to $\frac{b_i}{2}$ as $t\to\infty$. The sum of the limits over $J$ is at least $\frac{n+1}{2}\gt1$. So the sum of the $S_i(t)$ is $1$ for some $t$. The set $J$ has more than one trader, since one alone would give a limit of at most $1$. Hence all $S_i(t)\lt1$ there, and we have a solution.

*Some* $b_i\gt2$. For such $i$ the smaller root $S_i(t)$ is real for $0\lt t\le r_i$, where

$$
r_i=\frac{b_i-1-\sqrt{(b_i-1)^2-1}}{2\delta_i}.
$$

Take $k$ with $b_k\gt2$ and the smallest $r_k$. We now go along the equation of $k$. For $s\in(0,1)$ equation (3) for $k$ holds at

$$
t(s)=\frac{s(1-s)}{\delta_k(b_k-2s)}\gt0.
$$

Here $t(s)\le r_k$: with $w=2\delta_kr_k$ we have $w^2+1=2(b_k-1)w$, and the claim is the same as $(2s-1-w)^2\ge0$. So all $S_j(t(s))$ are defined, and

$$
h(s)=s-1+\sum_{j\in J,j\ne k}S_j(t(s))
$$

is continuous on $(0,1)$. As $s\to0$, $t(s)\to0$ and $h(s)\to-1$. As $s\to1$, $\frac{t(s)}{1-s}\to\frac{1}{\delta_k(b_k-2)}$ and $\frac{S_j(t)}{t}\to\delta_jb_j$ as $t\to0$, so

$$
\frac{h(s)}{1-s}\to-1+\frac{\sum_{j\in J,j\ne k}\delta_jb_j}{\delta_k(b_k-2)}\gt0,
$$

because (E) does not hold for $k$. So $h(s)=0$ for some $s\in(0,1)$. There the $S_j(t(s))$ are positive with the sum $1-s$, so they lie in $(0,1)$. With $s_k=s$ and $T=\frac{1}{t(s)}$ we have a solution of (1). $\blacksquare$

So there is always exactly one equilibrium. It is extreme exactly when (E) holds for some trader, which is condition (3.4) of the paper.

## An example with two betas above one

Let all $\delta_i=1$ and let the betas be $3$, $2$ and $-4$. Then $b=(4,3,-3)$. (E) fails for the first trader ($2\ge3$ is false) and for the second ($1\ge4$ is false). The solution of (1) is $T=\frac{40}{3}$ with $s=\left(\frac{3}{4},\frac{1}{4}\right)$:

$$
\frac{3}{2}+\frac{40}{3}\cdot\frac{3}{16}=4,\qquad\frac{1}{2}+\frac{40}{3}\cdot\frac{3}{16}=3.
$$

The equilibrium is $\left(10,\frac{10}{3},0\right)$.

## Why (2.6) has to be named

Definition 3.1 of the paper asks that no trader can gain by another choice. The equilibrium of the theorem has this property. For $\theta_{-i}\lt\infty$ it is the definition of a best response, and for $\theta_{-i}=\infty$ all finite choices are equally good and $\infty$ is worse.

With this property alone there can be more equilibria. Take one security, $\delta=(1,1)$ and the betas $\frac{6}{5}$ and $-\frac{1}{5}$.

- $\left(\infty,\frac{1}{5}\right)$: against $\frac{1}{5}$ the first trader's best response is $\infty$, since $b_1=\frac{11}{5}=2+\frac{1}{5}$. Against $\infty$ every finite choice of the second is as good as any other. The price is $0$.
- $\left(\frac{10}{3},\frac{10}{17}\right)$: here $T=\frac{200}{51}$ and $s=\left(\frac{17}{20},\frac{3}{20}\right)$, and (1) holds: $\frac{17}{10}+\frac{200}{51}\cdot\frac{51}{400}=\frac{11}{5}$ and $\frac{3}{10}+\frac{200}{51}\cdot\frac{51}{400}=\frac{4}{5}$. The price is $-\frac{51}{200}$ if $C=1$ and $a_I=1$.

Only one beta is above one here, so Theorem 3.4 of the paper covers this case. With (2.6) the second trader would answer $\infty$ with $\frac{4}{5}$ and not with $\frac{1}{5}$, and then $\infty$ is no longer best for the first. The second vector is the one equilibrium.
