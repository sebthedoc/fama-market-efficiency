# The critical trading cost with several assets and several traders

Question: Francesco Cordoni and Fabrizio Lillo, Instabilities in Multi-Asset and Multi-Agent Market Impact Games, arXiv 2004.03546v4, Section 5.3.2, equation (14). The file `Main.lean` proves everything from the matrices below on.

## Setting
There are $J\ge2$ traders and dates $k/N$ for $k=0,\dots,N$, with step $h=1/N$. Put $r=e^{-h}$. By Theorem 3.6 and Section 5.3.1 of the paper the game splits into one game for each eigenvector of the cross-impact matrix $Q$. Take one of them, with eigenvalue $\lambda\gt0$, and let $g\ge0$ be the aversion to risk times the variance that belongs to it. For $c\ge0$ let $A_c$ be the matrix with rows and columns $0,\dots,N$ and the entries

- $\lambda r^{b-a}+gha$ if $a\lt b$;
- $D+gha$ if $a=b$, where $D=\frac{c+1}{2}\lambda+2\theta$;
- $c\lambda r^{a-b}+ghb$ if $a\gt b$.

The fundamental solutions are, up to a positive factor, the solutions of $A_cx=1$ (all entries of the right side are 1) for $c=J$ and for $c=0$. The cost $\theta$ is stable if both have no negative entry, for every eigenvalue. The critical cost $\theta^{\ast}$ is the infimum of the stable $\theta\ge0$.

## Theorem
With $\lambda_{\max}$ the largest eigenvalue of $Q$, for all $N\ge1$ and every aversion to risk,

$$\frac{\lambda_{\max}}{2}\left(Je^{-1/N}-\frac{J+1}{2}\right)\le\theta^{\ast}\le\frac{(J-1)\lambda_{\max}}{4}.$$

Letting $N$ grow, the supremum of $\theta^{\ast}$ is $\frac{(J-1)\lambda_{\max}}{4}$.

## Step 1: there is exactly one solution
For a vector $u$ that is not zero,

$$u^TA_cu=\lambda\frac{c+1}{2}\sum_{a,b}r^{|a-b|}u_au_b+2\theta\sum_au_a^2+gh\sum_{a,b}\min(a,b)u_au_b.$$

With $F_0=u_0$ and $F_{k+1}=u_{k+1}+rF_k$ the first double sum equals $F_N^2+(1-r^2)\sum_{k\lt N}F_k^2$. It is positive, because all $F_k$ are zero only if $u=0$. The last double sum equals $\sum_{m=0}^{N-1}(u_{m+1}+\dots+u_N)^2\ge0$. So $u^TA_cu\gt0$, and $A_cx=1$ has exactly one solution.

## Step 2: a lemma on matrices
Let $K$ be a square matrix whose entries off the diagonal are at most $0$ and whose columns sum to $0$. Then there is $y\ne0$ with no negative entry and $Ky=0$.

*Proof.* By induction on the size. For size 1 the matrix is $0$. For a larger one let $p$ be the last diagonal entry. As its column sums to $0$, $p\ge0$. If $p=0$, the last column is zero, and the last unit vector will do. If $p\gt0$, remove the last row and column and put $S_{ij}=K_{ij}-K_{in}K_{nj}/p$, where $n$ is the last index. Then $S$ has the same two properties. Take $z$ for $S$ by induction and add the last entry $-\frac1p\sum_jK_{nj}z_j\ge0$. $\blacksquare$

## Step 3: the upper bound
Let $\theta\ge\frac{|c-1|}{4}\lambda$. This says that $D\ge\lambda$ and $D\ge c\lambda$. Let $T$ be the matrix that takes $y$ to its negative second differences: $(Ty)_0=y_0-y_1$, $(Ty)_a=-y_{a-1}+2y_a-y_{a+1}$ for $0\lt a\lt N$, and $(Ty)_N=y_N-y_{N-1}$. The entries of $Ty$ sum to $0$, and $Ty=0$ only if all entries of $y$ are equal.

Put $K=TA_c$. Its columns sum to $0$. Its entries off the diagonal are at most $0$. To see this put $d_m=\lambda r^m(1-r)$, which is positive and falls in $m$. The part without $g$ is

- in row $0$: $-(D-\lambda)-d_0$ next to the diagonal and $-d_{b-1}$ further away;
- in row $N$: $-(D-c\lambda)-cd_0$ next to the diagonal and $-cd_{N-1-b}$ further away;
- in the rows between: $-(D-\lambda)-(d_0-d_1)$ and $-(D-c\lambda)-c(d_0-d_1)$ next to the diagonal, and $-(d_{m-1}-d_m)$ or $-c(d_{m-1}-d_m)$ at distance $m\ge2$.

The part with $g$ is $-gh$ in row $0$ and $0$ in all other places off the diagonal.

By step 2 there is $y\ne0$ without negative entries and $TA_cy=0$. So all entries of $A_cy$ equal one number $s$. By step 1, $s\sum_ay_a=y^TA_cy\gt0$, so $s\gt0$. The solution of $A_cx=1$ is $y/s$, and it has no negative entry.

For $c=J$ the condition is $\theta\ge\frac{J-1}{4}\lambda$, for $c=0$ it is $\theta\ge\frac14\lambda$. Both hold for every eigenvalue if $\theta\ge\frac{(J-1)\lambda_{\max}}{4}$.

## Step 4: the lower bound
Let $\lambda=\lambda_{\max}$, $c=J$ and $0\le\theta\lt\frac{\lambda}{2}(Jr-\frac{J+1}{2})$. This says $D\lt J\lambda r$. Suppose that the solution $x$ of $A_Jx=1$ has no negative entry. Row 0 less row 1 gives

$$0=(D-J\lambda r)x_0+(\lambda r-D-gh)x_1+\sum_{b\ge2}\left(\lambda(r^b-r^{b-1})-gh\right)x_b.$$

Every bracket is negative: the first by assumption, the second because $D\ge\frac{J+1}{2}\lambda\gt\lambda r$, the others because $r\lt1$. So $x=0$, which does not solve $A_Jx=1$. Hence some entry is negative and $\theta$ is not stable. $\blacksquare$

## The matrix of the paper
If $Q$ has ones on the diagonal and $q$ elsewhere, $0\lt q\lt1$, its eigenvalues are $1+q(M-1)$ and, if $M\gt1$, $1-q$. So $\lambda_{\max}=1+q(M-1)$.

## Relation to printed results
Zhouding Liu, Transaction-Cost Thresholds, Optimal Fees, and Risk Heterogeneity in Transient-Impact Games, 5 November 2026 ([10.5281/zenodo.23974653](https://doi.org/10.5281/zenodo.23974653)), Corollary 9.1, states the formula for several assets earlier and for more general effects. We came to it later and have not checked that proof.

For one asset the supremum is Corollary 2.4 of Deep and Rachev, arXiv 2612.01403v1, for every convex falling kernel. Applied to each eigenvector, with Section 5.3.1 of Cordoni and Lillo, it gives the formula too. The proof above does not use it.
