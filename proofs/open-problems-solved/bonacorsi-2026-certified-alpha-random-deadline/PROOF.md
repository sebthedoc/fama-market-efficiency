# The best test when the deadline is exponential

The question comes from Nicolò Bonacorsi, Certified Alpha Capacity, arXiv:2610.01115v2, Appendix D, page 30: "This constant-threshold rule gives a constructive benchmark; the optimal random-deadline frontier remains open." This text treats the exponential deadline. The file `Main.lean` proves the same theorem.

## Setting

Let $Z$ be the logarithm of the likelihood ratio of two laws $P_1$ (the signal is good) and $P_0$ (it is worthless). It has $Z_0=0$ and continuous paths, and its increment over a time $t$ is independent of the past and normal with variance $t$ and mean $\frac{t}{2}$ under $P_1$ and $-\frac{t}{2}$ under $P_0$. For an event $A$ known at the fixed time $t$ we have $P_1(A)=E_0[e^{Z_t};A]$. The notation $E[X;A]$ means the average of $X$ on $A$, with $0$ outside.

The deadline $H$ is independent of $Z$ with $P(H\gt t)=e^{-\rho t}$ under both laws, $\rho\gt0$. Nobody knows it before it comes. As long as $H$ has not come, a rule has seen only $Z$ and perhaps some random numbers of its own. So a rule is given by a time $S$ in $[0,\infty]$ at which it would stop if $H$ did not come, and a probability $\delta$ in $[0,1]$ of using the signal at $S$. Both depend only on what was seen up to $S$ and not on $H$. The signal is used only if $S\lt H$. Because $H$ is independent of the rest,

$$
\text{size}=E_0[e^{-\rho S}\delta;S\lt\infty],\qquad\text{power}=E_1[e^{-\rho S}\delta;S\lt\infty].
$$

Let $a_0=\sqrt{\frac{1}{4}+2\rho}+\frac{1}{2}$ and $a_1=a_0-1\gt0$. Then

$$
\frac{a_0^2-a_0}{2}=\rho,\qquad\frac{a_1^2+a_1}{2}=\rho,\qquad a_0a_1=2\rho .
$$

Fix $\alpha$ in $(0,1)$ and put

$$
h=-\frac{\log\alpha}{a_0}\gt0,\qquad\lambda=\frac{a_1}{a_0}e^h,\qquad C=\frac{e^{-a_1h}}{a_0}.
$$

## Step 1. An inequality for all numbers

For every real $z$

$$
e^z-\lambda\le Ce^{a_0z}.
$$

Let $\phi(z)=Ce^{a_0z}-e^z+\lambda$. Because $a_0-a_1=1$, we have $\phi(h)=\frac{e^h}{a_0}-e^h+\frac{a_1}{a_0}e^h=0$. The derivative is

$$
\phi'(z)=e^{a_0z-a_1h}-e^z=e^z\left(e^{a_1(z-h)}-1\right),
$$

which is negative for $z\lt h$ and positive for $z\gt h$. So $\phi$ is smallest at $h$, where it is $0$.

## Step 2. A martingale

Let $M_t=e^{a_0Z_t-\rho t}$. Under $P_0$ the average of $e^{a_0(Z_t-Z_s)}$ is $e^{(a_0^2-a_0)(t-s)/2}=e^{\rho(t-s)}$. So $M$ is a positive continuous martingale with $M_0=1$. For every stopping time $S$

$$
E_0[M_S;S\lt\infty]\le1 .
$$

To see this, let $S_n$ be the smallest multiple of $2^{-n}$ that is at least $S$, or $n$ if that is smaller. This is a bounded stopping time with finitely many values, so $E_0[M_{S_n}]=1$. On $S\lt\infty$ we have $S_n\to S$ and $M_{S_n}\to M_S$, and the lemma of Fatou gives the claim.

## Step 3. No rule does better

The change from $P_1$ to $P_0$ also holds at a stopping time: $E_1[X;S\lt\infty]=E_0[Xe^{Z_S};S\lt\infty]$ for every $X\ge0$ that is known at $S$. To see this, take a fixed $m$. On $S\le m$ the number $X$ is known at $m$, so $E_1[X;S\le m]=E_0[Xe^{Z_m};S\le m]$. Under $P_0$ the process $e^Z$ is a martingale, and by the theorem on optional stopping at bounded times the average of $e^{Z_m}$, given all that is known at $S\le m$, is $e^{Z_S}$. So $E_1[X;S\le m]=E_0[Xe^{Z_S};S\le m]$. Both sides rise with $m$, and $m\to\infty$ gives the claim. Therefore, for every rule,

$$
\text{power}-\lambda\cdot\text{size}=E_0\left[e^{-\rho S}\delta(e^{Z_S}-\lambda);S\lt\infty\right]\le C\cdot E_0\left[e^{-\rho S}e^{a_0Z_S};S\lt\infty\right]\le C .
$$

The first inequality uses Step 1, $0\le\delta\le1$ and that $Ce^{a_0z}$ is positive. The second is Step 2. If the size is at most $\alpha$, the power is at most $C+\lambda\alpha$.

## Step 4. The threshold rule reaches the bound

Let $S=\tau$ be the first time at which $Z$ reaches $h$, and $\delta=1$. Up to $\tau$ we have $Z\le h$, so $M$ is bounded by $e^{a_0h}$, and $E_0[M_{\min(\tau,n)}]=1$ for every $n$. Let $n\to\infty$. On $\tau=\infty$ we have $M_n\le e^{a_0h-\rho n}\to0$, and on $\tau\lt\infty$ the limit is $e^{a_0h-\rho\tau}$. So

$$
\text{size}=E_0[e^{-\rho\tau};\tau\lt\infty]=e^{-a_0h}=\alpha .
$$

Under $P_1$ the average of $e^{a_1(Z_t-Z_s)}$ is $e^{(a_1^2+a_1)(t-s)/2}=e^{\rho(t-s)}$, and the same argument with $a_1$ gives

$$
\text{power}=E_1[e^{-\rho\tau};\tau\lt\infty]=e^{-a_1h}=\alpha^{a_1/a_0}.
$$

Finally $C+\lambda\alpha=\frac{1}{a_0}e^{-a_1h}+\frac{a_1}{a_0}e^{h-a_0h}=\frac{1+a_1}{a_0}e^{-a_1h}=e^{-a_1h}$. So the threshold rule has the size $\alpha$ and the greatest possible power.

## Step 5. How fast the signal may die

Let $0\lt\alpha\lt1-\beta\lt1$ and $r=\frac{\log(1-\beta)}{\log\alpha}$, which is in $(0,1)$. A size of at most $\alpha$ and a power of at least $1-\beta$ can be reached exactly when $\alpha^{a_1/a_0}\ge1-\beta$. As $\log\alpha\lt0$, this means $\frac{a_1}{a_1+1}\le r$, that is $a_1\le\frac{r}{1-r}$. Since $2\rho=a_1(a_1+1)$ rises with $a_1$, this is the same as

$$
2\rho\le\frac{r}{1-r}\cdot\frac{1}{1-r},\qquad\text{or}\qquad\rho\le\frac{r}{2(1-r)^2}.
$$

$\blacksquare$

## The link to an older problem

By Step 3 the task with a price $\lambda$ on the size is to choose $S$ so that the average of $e^{-\rho S}(e^{Z_S}-\lambda)$, counted only where it is positive, is largest. Under $P_0$ the process $e^{Z}$ is a geometric Brownian motion without drift. So this is the problem of the best time to use a perpetual American call option with the strike $\lambda$ and the interest rate $\rho$. Its solution by a constant threshold is known since McDonald and Siegel (1986), and Peskir and Shiryaev (2006) give a full proof. The steps above prove the bound directly.

## The numbers of the example

If a signal has the yearly Sharpe ratio $s$, one year of data gives $Z$ the variance $s^2$. With $s=2$ a year is $4$ units of time. A mean life of $1.6$ years is $6.4$ units, so $\rho=\frac{5}{32}$, $a_0=\frac{5}{4}$ and $a_1=\frac{1}{4}$. For $\alpha=\frac{1}{32}$ the power is $32^{-1/5}=\frac{1}{2}$, and the threshold is $e^h=32^{4/5}=16$. For $\alpha=0.05$ and a power of $0.9$, Step 5 gives a mean life of at least $\frac{2(1-r)^2}{r}\approx52.9$ units or $13.2$ years. With a fixed and known deadline the test of Neyman and Pearson needs $(1.645+1.282)^2\approx8.56$ units or $2.1$ years.
