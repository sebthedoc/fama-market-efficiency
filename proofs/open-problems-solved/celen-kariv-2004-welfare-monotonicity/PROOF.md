# Seeing all earlier decisions and seeing only the last one

The conjecture is from Boğaçhan Çelen and Shachar Kariv, Observational Learning under Imperfect Information, Games and Economic Behavior 47, 2004. The file `Main.lean` proves part A, in another way than here: it computes the difference as a piecewise cubic function and shows that all its coefficients are nonnegative. Parts B and C are on paper only.

## The model

There are $N$ people in a line. Their signals $\theta_1,\ldots,\theta_N$ are independent and uniform on $[-1,1]$, and $\Theta=\theta_1+\ldots+\theta_N$. Person $n$ chooses $x_n=1$ if $\theta_n\ge c_n$ and $x_n=0$ otherwise. The decision is right if $x_n=1$ and $\Theta\ge0$, or $x_n=0$ and $\Theta\lt0$. The cutoffs start with $c_1=0$. By Propositions 2 and 3 of the article they go on as follows.

| | after $x_{n-1}=1$ | after $x_{n-1}=0$ |
|---|---|---|
| Full view | $c_n=\frac{c_{n-1}-1}{2}$ | $c_n=\frac{c_{n-1}+1}{2}$ |
| Only the last decision seen | $c_n=-\frac{1+c_{n-1}^2}{2}$ | $c_n=\frac{1+c_{n-1}^2}{2}$ |

In the second row $c_{n-1}^2$ is a number that everybody can compute, since the cutoffs of place $n-1$ are $\pm$ the same number.

*A remark on symmetric sums.* Let $T$ be a sum of a constant and one or more independent variables, each uniform on an interval. Then $T$ is symmetric about its mean $m$, and its density is positive on an open interval around $m$ and zero outside its closure. So if $m\gt0$, then $\mathrm{P}(T\ge0)\gt\mathrm{P}(T\lt0)$, and the reverse if $m\lt0$.

## Part A. The third person, for every length of the line

*Theorem.* For every $N\ge3$ the third person is right with a strictly larger probability with full view.

*The idea.* The first two people decide in the same way in both lines. So the third person faces the same situation and only sees more. By the remark, the rule for full view gives the larger chance of being right, not only the larger expected worth.

*Proof.* The cutoffs $c_1$ and $c_2$ are the same in both lines: $c_1=0$, and $c_2=-\frac{1}{2}$ after $x_1=1$. Let $x_1=1$. The third cutoff is

| | full view | only the last decision seen |
|---|---|---|
| after $x_2=1$ | $-\frac{3}{4}$ | $-\frac{5}{8}$ |
| after $x_2=0$ | $\frac{1}{4}$ | $\frac{5}{8}$ |

So for $x_1=1$ the two rules differ only if $(\theta_1,\theta_2,\theta_3)$ lies in one of the boxes

$$Q_1=[0,1]\times\left[-\frac{1}{2},1\right]\times\left[-\frac{3}{4},-\frac{5}{8}\right],\qquad Q_2=[0,1]\times\left[-1,-\frac{1}{2}\right]\times\left[\frac{1}{4},\frac{5}{8}\right],$$

up to edges of probability zero. There the rule for full view says $1$ and the other says $0$. For $x_1=0$ everything is the mirror image: the two rules differ in $-Q_1$ and $-Q_2$, where the rule for full view says $0$.

The mean of $\theta_1+\theta_2+\theta_3$ is $\frac{1}{2}+\frac{1}{4}-\frac{11}{16}=\frac{1}{16}$ on $Q_1$ and $\frac{1}{2}-\frac{3}{4}+\frac{7}{16}=\frac{3}{16}$ on $Q_2$. The other signals are independent of the first three and have mean zero. So, given that the first three signals lie in $Q_1$ or given that they lie in $Q_2$, the sum $\Theta$ is a sum of independent uniform variables with a positive mean. By the remark, the decision $1$ is right with a larger probability there than the decision $0$. On $-Q_1$ and $-Q_2$ the decision $0$ is, by symmetry. Each box has a positive probability. Everywhere else the two rules agree. $\blacksquare$

## Part B. With full view later people are right more often

*Theorem.* With full view, for every $N\ge2$ and $2\le n\le N$, person $n$ is right with a strictly larger probability than person $n-1$.

*Proof.* Given the earlier decisions, the earlier signals are independent, and each is uniform on an interval that the decisions and the cutoffs determine. The later signals are independent and uniform on $[-1,1]$. So given the earlier decisions and $\theta_n$, the sum $\Theta$ is as in the remark, with at least one uniform variable. Let $m$ be its mean.

Person $n$ chooses $1$ exactly if $m\ge0$. This is how the article finds the cutoff. It can also be seen directly. Let $z_n$ be the mean of the sum of the earlier signals given the decisions, so $m=z_n+\theta_n$ and the cutoff is $-z_n$. After $x_n=1$ the signal $\theta_n$ is uniform on $[c_n,1]$, so $z_{n+1}=-c_n+\frac{c_n+1}{2}=\frac{1-c_n}{2}$ and $c_{n+1}=\frac{c_n-1}{2}$. The case $x_n=0$ is the same with $-1$ in place of $1$.

By the remark, the choice of person $n$ is the one that is more probably right, given what this person knows, and strictly so if $m\ne0$. Person $n$ knows $x_{n-1}$ and could repeat it, and this would be right exactly when person $n-1$ is right. So person $n$ is right at least as often. All cutoffs lie strictly between $-1$ and $1$, so with positive probability $x_n\ne x_{n-1}$. Then $m\ne0$ almost surely, and person $n$ does strictly better than by repeating. $\blacksquare$

When only the last decision is seen, $\Theta$ need not be symmetric given what person $n$ knows, because the decisions before the last one are unknown. So this proof does not work there. It shows only that the expected worth of the decision does not fall.

## Part C. Lines of two, three and four people

For a box $[a_1,b_1]\times\ldots\times[a_N,b_N]$ in $[-1,1]^N$ the probability that the signals lie in it and have a sum of at least $0$ is

$$\frac{1}{N!2^N}\sum_{J}(-1)^{|J|}\max\left(0,\sum_{i\in J}a_i+\sum_{i\notin J}b_i\right)^N,$$

where $J$ runs over all subsets of $\lbrace1,\ldots,N\rbrace$. Each list of decisions $(x_1,\ldots,x_N)$ belongs to one box, since the decisions fix the cutoffs. Adding over the $2^N$ boxes gives the exact probabilities of being right.

| $N$ | person | full view | only the last seen |
|---|---|---|---|
| $2$ | $1$ | $\frac{3}{4}$ | $\frac{3}{4}$ |
| $2$ | $2$ | $\frac{7}{8}$ | $\frac{7}{8}$ |
| $3$ | $1$ | $\frac{17}{24}\approx0.7083$ | $\frac{17}{24}$ |
| $3$ | $2$ | $\frac{37}{48}\approx0.7708$ | $\frac{37}{48}$ |
| $3$ | $3$ | $\frac{325}{384}\approx0.8464$ | $\frac{5069}{6144}\approx0.8250$ |
| $4$ | $1$ | $\frac{65}{96}\approx0.6771$ | $\frac{65}{96}$ |
| $4$ | $2$ | $\frac{187}{256}\approx0.7305$ | $\frac{187}{256}$ |
| $4$ | $3$ | $\frac{3179}{4096}\approx0.7761$ | $\frac{100209}{131072}\approx0.7645$ |
| $4$ | $4$ | $\frac{53953}{65536}\approx0.8233$ | $\frac{1702012891}{2147483648}\approx0.7926$ |

In each line and each column the numbers grow with the place. From the third person on those for full view are larger, and before that they are equal. So both claims of the conjecture hold for $N=2,3,4$. $\blacksquare$
