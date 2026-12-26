# Two error bounds for a public project: one tight up to a constant, one not

Question of Guo, Asymptotically Optimal Public Project Redistribution without Bounded Precision, arXiv 2610.10995, version 1, Section 6, Remark 6.2, page 14. The file `Whole.lean` proves both parts.

## Setting
Let $n\ge3$, let the reports $\theta_1,\dots,\theta_n$ lie in $[0,1]$, let $s$ be their sum and $s_{-i}=s-\theta_i$. The cost is $1$, and $G(t)=\max(1-t,0)$ is what is missing if the reports sum to $t$. For a function $f$ let

$$(Af)(t)=\frac{1}{n}\sum_jf(t+\theta_j),\qquad(Tf)(t)=\frac{1}{n^2}\sum_{j,l}f(t-\theta_j+\theta_l),$$

and let $A_{-i}$ and $T_{-i}$ be the same averages over the $n-1$ reports other than $\theta_i$. Put $E_k=(I-T)^kG$, $E_{k,-i}=(I-T_{-i})^kG$, and

$$F_m=\sum_{k=0}^{m-1}E_k,\qquad F_{m,-i}=\sum_{k=0}^{m-1}E_{k,-i},\qquad g_m=(TF_m)(s),\qquad\Phi=\frac{1}{n}\sum_i(A_{-i}F_{m,-i})(s_{-i}).$$

Since $TE_k=E_k-E_{k+1}$ and $(I-T)E_k=E_{k+1}$, two sums follow at once:

$$TF_m=G-E_m,\qquad(I-T)F_m=\sum_{k=1}^mE_k.\qquad(1)$$

So $g_m=G(s)-\varepsilon_m$ with $\varepsilon_m=E_m(s)$: this is the error after $m$ rounds. The paper proves $|\varepsilon_m|\le\frac{s}{nH_m}$ with $H_m=1+\frac{1}{2}+\dots+\frac{1}{m}$ (Lemma 4.2) and $|\Phi-g_m|\le\frac{4m2^ms}{n^2}$ (Lemma 4.6).

## The integral formula
Substituting $z=\frac{\omega|x|}{2}$ in $\int_0^\infty\frac{\sin^2z}{z^2}dz=\frac{\pi}{2}$ gives, for every real $x$,

$$\frac{1}{\pi}\int_0^\infty\frac{1-\cos(\omega x)}{\omega^2}\,d\omega=\frac{|x|}{2}.\qquad(2)$$

Let

$$u(\omega)=\frac{1}{n^2}\sum_{j,l}\left(1-\cos(\omega(\theta_j-\theta_l))\right)=1-\left|\frac{1}{n}\sum_je^{i\omega\theta_j}\right|^2,$$

so $0\le u\le1$. By (2), $\frac{u}{\omega^2}$ has a finite integral. For $k\ge1$ and all $t$,

$$E_k(t)=-\frac{1}{\pi}\int_0^\infty\frac{u(\omega)^k\cos(\omega(1-t))}{\omega^2}\,d\omega.\qquad(3)$$

*Proof for $k=1$.* We have $G(t)=\frac{1}{2}(1-t)+\frac{1}{2}|1-t|$, and $T$ leaves the linear part as it is. So $E_1(t)=\frac{1}{2}|1-t|-\frac{1}{2n^2}\sum_{j,l}|1-t+\theta_j-\theta_l|$. Use (2) for each absolute value. The sum of the sines $\sin(\omega(\theta_j-\theta_l))$ over all $j,l$ is zero, so

$$\frac{1}{n^2}\sum_{j,l}\cos(\omega(1-t+\theta_j-\theta_l))=(1-u(\omega))\cos(\omega(1-t)),\qquad(4)$$

and (3) follows for $k=1$.

*From $k$ to $k+1$.* The operator $I-T$ is a finite sum of shifts, so it may be taken under the integral. By (4) it multiplies $\cos(\omega(1-t))$ by $u(\omega)$. This proves (3). The same formula holds for $E_{k,-i}$ with

$$v_i(\omega)=\frac{1}{(n-1)^2}\sum_{j,l\ne i}\left(1-\cos(\omega(\theta_j-\theta_l))\right)$$

in place of $u$, and $0\le v_i\le1$.

## Part 1. The second bound is not tight
*Theorem.* For all $n\ge3$, all $m\ge1$ and all reports in $[0,1]$, $|\Phi-g_m|\le\frac{2m^2s}{n^2}$.

*Step 1. $|E_k(t)|\le\frac{s}{n}$ for $k\ge1$.* Since $u^k\le u$, (3) and (2) give

$$|E_k(t)|\le\frac{1}{\pi}\int_0^\infty\frac{u}{\omega^2}\,d\omega=\frac{1}{2n^2}\sum_{j,l}|\theta_j-\theta_l|\le\frac{1}{2n^2}\sum_{j,l}(\theta_j+\theta_l)=\frac{s}{n}.$$

*Step 2. Leaving out one report changes $E_k$ little on average.* Let $\Delta_{k,i}$ be the largest value (the supremum) of $|E_k(t)-E_{k,-i}(t)|$ over all $t$. For numbers $a,b$ in $[0,1]$ we have $|a^k-b^k|\le k|a-b|$. So by (3)

$$\Delta_{k,i}\le\frac{k}{\pi}\int_0^\infty\frac{|u-v_i|}{\omega^2}\,d\omega.$$

Separate the pairs that contain $i$. With $\frac{1}{(n-1)^2}-\frac{1}{n^2}=\frac{2n-1}{n^2(n-1)^2}$ we get

$$u-v_i=\frac{2}{n^2}\sum_{j\ne i}\left(1-\cos(\omega(\theta_i-\theta_j))\right)-\frac{2n-1}{n^2(n-1)^2}\sum_{j,l\ne i}\left(1-\cos(\omega(\theta_j-\theta_l))\right).$$

All terms $1-\cos$ are at least zero. Take absolute values, use (2), and then $|\theta_a-\theta_b|\le\theta_a+\theta_b$. The two sums become at most $(n-1)\theta_i+s_{-i}$ and $2(n-1)s_{-i}$. So

$$\Delta_{k,i}\le\frac{k}{n^2}\left((n-1)\theta_i+s_{-i}+\frac{2n-1}{n-1}s_{-i}\right).$$

The mean of $\theta_i$ over $i$ is $\frac{s}{n}$, and that of $s_{-i}$ is $\frac{(n-1)s}{n}$. Hence

$$\frac{1}{n}\sum_i\Delta_{k,i}\le\frac{ks}{n^3}\left((n-1)+(n-1)+(2n-1)\right)=\frac{k(4n-3)s}{n^3}\le\frac{4ks}{n^2}.\qquad(5)$$

*Step 3. Split the difference.* Since $s-\theta_i+\theta_l=s_{-i}+\theta_l$, we have $g_m=\frac{1}{n}\sum_i(AF_m)(s_{-i})$. So $g_m-\Phi=\text{I}+\text{II}$ with

$$\text{I}=\frac{1}{n}\sum_i\left((A-A_{-i})F_m\right)(s_{-i}),\qquad\text{II}=\frac{1}{n}\sum_i\left(A_{-i}(F_m-F_{m,-i})\right)(s_{-i}).$$

*The first part.* For each $i$, comparing the weights $\frac{1}{n}$ and $\frac{1}{n-1}$,

$$\left((A-A_{-i})F_m\right)(s_{-i})=\frac{1}{n(n-1)}\sum_{j}\left(F_m(s)-F_m(s-\theta_i+\theta_j)\right).$$

The mean over $i$ is $\frac{1}{n-1}((I-T)F_m)(s)$, so by (1) and step 1

$$|\text{I}|=\frac{1}{n-1}\left|\sum_{k=1}^mE_k(s)\right|\le\frac{ms}{n(n-1)}.$$

*The second part.* The terms with $k=0$ are equal, and $A_{-i}$ is an average. So by (5)

$$|\text{II}|\le\sum_{k=1}^{m-1}\frac{1}{n}\sum_i\Delta_{k,i}\le\frac{4s}{n^2}\sum_{k=1}^{m-1}k=\frac{2m(m-1)s}{n^2}.$$

*Together.* Since $\frac{n}{n-1}\le\frac{3}{2}$ for $n\ge3$,

$$|\Phi-g_m|\le\frac{ms}{n^2}\left(\frac{n}{n-1}+2m-2\right)\le\frac{ms}{n^2}\left(2m-\frac{1}{2}\right)\le\frac{2m^2s}{n^2}.\qquad\blacksquare$$

For large $m$ this is far below $\frac{4m2^ms}{n^2}$; the ratio of the two is $\frac{m}{2^{m+1}}$.

## Part 2. The first bound is tight up to a constant factor
*Theorem.* Let $m\ge2$, let $k$ be $\log_2m$ rounded up, and let $n\ge3$ be a multiple of $2^k$. There are reports in $[0,1]$ with $s=1$ and

$$|\varepsilon_m|\ge\frac{2}{3\pi^2}\cdot\frac{1}{kn}\ge\frac{1}{3\pi^2}\cdot\frac{s}{nH_m}.$$

*The reports.* For $j=0,\dots,k$ let $\binom{k}{j}\frac{n}{2^k}$ people report $\frac{2j}{kn}$. These are whole numbers of people, $n$ in all. The reports lie between $0$ and $\frac{2}{n}\lt1$. The mean of $j$ under these weights is $\frac{k}{2}$, so the mean report is $\frac{1}{n}$ and $s=1$.

*The error.* At $t=s=1$ the cosine in (3) is $1$, so nothing cancels. By the binomial formula

$$\frac{1}{n}\sum_je^{i\omega\theta_j}=\left(\frac{1+e^{2i\omega/(kn)}}{2}\right)^k,\qquad1-u(\omega)=\cos^{2k}\left(\frac{\omega}{kn}\right).$$

Put $x=\frac{\omega}{kn}$. Then

$$|\varepsilon_m|=\frac{1}{\pi kn}\int_0^\infty\frac{(1-\cos^{2k}x)^m}{x^2}\,dx.$$

For $\frac{\pi}{4}\le x\le\frac{3\pi}{4}$ we have $\cos^2x\le\frac{1}{2}$, so $\cos^{2k}x\le2^{-k}\le\frac{1}{m}$ and $(1-\cos^{2k}x)^m\ge(1-\frac{1}{m})^m\ge\frac{1}{4}$ for $m\ge2$. The integral of $x^{-2}$ over this stretch is $\frac{4}{\pi}-\frac{4}{3\pi}=\frac{8}{3\pi}$. Elsewhere the integrand is at least zero. So

$$|\varepsilon_m|\ge\frac{1}{\pi kn}\cdot\frac{1}{4}\cdot\frac{8}{3\pi}=\frac{2}{3\pi^2kn}.$$

*In terms of $H_m$.* Since $m\gt2^{k-1}$, and since each block of terms from $\frac{1}{2^{r}+1}$ to $\frac{1}{2^{r+1}}$ sums to at least $\frac{1}{2}$, we have $H_m\ge1+\frac{k-1}{2}\ge\frac{k}{2}$. So $\frac{1}{k}\ge\frac{1}{2H_m}$, and the second inequality follows. $\blacksquare$

## What the smaller bound gives
By Theorem 5.2 of the paper the group keeps at least the share $1-2b$ of the best possible total, where $b$ is the sum of the two bounds without the factor $\frac{s}{n}$. With part 1 this is $b=\frac{1}{H_m}+\frac{2m^2}{n}$. With $m$ equal to $n^{1/3}$ rounded down, the second term is at most $2n^{-1/3}$ and the first is of order $\frac{1}{\log n}$. So the lost share is of order $\frac{1}{\log n}$ at most. This step is on paper and rests on the paper's Theorem 5.2.

## Example
Let $n=4$ and $m=4$, so $k=2$, and the reports are $0,\frac{1}{4},\frac{1}{4},\frac{1}{2}$. Their sum is $1$, so $G(s)=0$. Exact arithmetic gives $\varepsilon_4=-0.0350647$. The paper's bound is $\frac{1}{4H_4}=0.12$, and the lower bound of part 2 is $\frac{2}{3\pi^2\cdot8}=0.00844$.
