# News that rules out single values but no set of values

The question is in Remark 1.13 on page 9 of Beatrice Acciaio, Claudio Fontana and Constantinos Kardaras, Arbitrage of the First Kind and Filtration Enlargements in Semimartingale Financial Models, arXiv:1401.7198v3. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words. The core of Step 3 is Theorem 1 of Erdős and Oxtoby (Transactions of the American Mathematical Society 79, 1955, 91 to 102).

## The question

A random point $J$ of a space $E$ has the law $\gamma$. The public has the information $\mathcal{F}_t$ at time $t$. Its law for $J$ is $\gamma_t[B]=\int_Bp_t^x\gamma(dx)$, where $p^x$ is a martingale for each $x$. The time $\eta^x$ is when $p^x$ jumps to zero from a positive value, and $\eta^B$ is when $\gamma_t[B]$ does. Without such a jump they are infinite. Suppose that $\int_E\mathbb{P}[\eta^x\lt\infty]\gamma(dx)\gt0$. Is there a set $B$ with $\gamma(B)\gt0$ and $\mathbb{P}[\eta^B\lt\infty]\gt0$?

The answer is no.

## Step 1: the model

Let $E$ be the circle $\mathbb{R}/\mathbb{Z}$ and $\gamma$ the uniform law on it. It does not change when all points are shifted by the same amount. Let $q_0,q_1,\ldots$ be a sequence of points that comes close to every point of $E$, for example the rational ones. Let

$$
U=\bigcup_{m\ge0}\left\lbrace x:|x-q_m|\lt2^{-(m+3)}\right\rbrace.
$$

This set is open, it meets every interval, and its size is positive and at most $\sum_m2\cdot2^{-(m+3)}=\frac{1}{2}$. Let $a=\frac{1}{\gamma(U)}\ge2$.

Let $(\xi,J)$ have the joint density $a$ where $J+\xi\in U$ and $0$ elsewhere. For each fixed $\xi$ the set of $J$ with $J+\xi\in U$ is $U$ shifted, so it has the size $\gamma(U)$. Hence $\xi$ is uniform. In the same way $J$ is uniform, so its law is $\gamma$. The public knows nothing before time $1$ and knows $\xi$ from time $1$ on.

## Step 2: the assumptions hold

Let $p_t^x=1$ for $t\lt1$ and, for $t\ge1$, $p_t^x=a$ if $x+\xi\in U$ and $p_t^x=0$ if not. For Borel sets $A$ and $B$

$$
\mathbb{P}[\xi\in A,J\in B]=\int_A\int_Ba\mathbf{1}_U(x+u)\gamma(dx)\gamma(du)=E\left[\mathbf{1}_A(\xi)\int_Bp_1^x\gamma(dx)\right].
$$

So $\int_Bp_t^x\gamma(dx)$ is the public chance of $J\in B$ at each time. The public law of $J$ always has a density with respect to $\gamma$, as the article asks. For each $x$ the expected value of $p_1^x$ is $a\gamma(U)=1$, because $\xi$ is uniform. So $p^x$ is a martingale.

The information changes only at time $1$ and is known from that moment on, so it is continuous from the right. One adds the null sets, which changes no conditional law. The space $E\times E$ is a compact metric space, so the space of integrable functions is separable. The paths of $p^x$ have one step and are continuous from the right.

## Step 3: single values are ruled out, sets are not

*Single values.* Before time $1$ we have $p^x=1$. So $\eta^x=1$ if $x+\xi\notin U$, and otherwise $\eta^x=\infty$. Since $\xi$ is uniform,

$$
\mathbb{P}[\eta^x\lt\infty]=1-\gamma(U)\ge\frac{1}{2}
$$

for every $x$, and the average over $x$ is at least $\frac{1}{2}$ too.

*Sets.* Let $\gamma(B)\gt0$. Before time $1$ we have $\gamma_t[B]=\gamma(B)\gt0$. From time $1$ on it is $a$ times the size of the part of $B$ whose shift by $\xi$ lies in $U$. Let $C$ be the set of the $u$ for which

$$
\int_B\mathbf{1}_U(x+u)\gamma(dx)=0.
$$

Then $\mathbb{P}[\eta^B\lt\infty]=\gamma(C)$. Suppose that $\gamma(C)\gt0$. Consider

$$
h(z)=\int_E\mathbf{1}_B(z-u)\mathbf{1}_C(u)\gamma(du).
$$

This function is nonnegative. It is continuous, because a small shift of $B$ changes $\mathbf{1}_B$ only a little on average. Its integral over $E$ is $\gamma(B)\gamma(C)\gt0$. So $h$ is positive on some interval. The set $U$ is open and meets this interval, so it contains a smaller interval in it, and

$$
\int_Uh(z)\gamma(dz)\gt0.
$$

On the other hand, change the order of integration and put $z=x+u$:

$$
\int_Uh(z)\gamma(dz)=\int_C\left(\int_B\mathbf{1}_U(x+u)\gamma(dx)\right)\gamma(du)=0
$$

by the definition of $C$. This is a contradiction. So $\gamma(C)=0$, and no set $B$ of positive probability is ruled out with positive chance. $\blacksquare$

## Remarks (on paper only)

*Another version of the density.* The article only says that some version of $p$ exists. Two versions agree at all rational times for almost every $x$, and then at all times, since the paths are continuous from the right. So the integral of $\mathbb{P}[\eta^x\lt\infty]$ is the same for every version, and so is the answer.

*What is left open for the insider.* In a complete market Chau, Cosso and Fontana (arXiv:1804.00442, Theorem 2.4) get the insider's gain from the single values, with no set $B$. The answer here does not speak against such a gain.
