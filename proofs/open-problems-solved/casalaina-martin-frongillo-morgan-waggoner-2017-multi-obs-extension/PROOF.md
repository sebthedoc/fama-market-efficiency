# A property of independent pairs that does not extend to dependent ones

Question of Casalaina-Martin, Frongillo, Morgan and Waggoner, Multi-Observation Elicitation, COLT 2017 (arXiv 1706.01394, version 1), Section 3, page 5. The file `Main.lean` proves the theorem. The proof below is shorter than the one in Lean and goes another way.

## Setting
The outcomes are $0,1,2$. For a distribution $p$ of them, $p^2$ is the joint distribution of two independent draws. Let

$$\Gamma(p)=\frac{p_0^2}{p_0^2+p_1^2+p_2^2}.$$

*One report and two observations bring it out.* Let a report $r$ be charged $(r-1)^2$ if both draws are $0$, $r^2$ if both are $1$ or both are $2$, and nothing if they differ. The expected charge under $p^2$ is

$$p_0^2(r-1)^2+(p_1^2+p_2^2)r^2=(p_0^2+p_1^2+p_2^2)(r-\Gamma(p))^2+c(p),$$

where $c(p)$ does not depend on $r$. The factor in front is positive, so $r=\Gamma(p)$ is the only minimizer.

*Two observations identify it.* Let $V_\Gamma(r,a,b)$ be $r-1$ if $a=b=0$, $r$ if $a=b\ne0$, and $0$ otherwise. Its mean under $p^2$ is $(p_0^2+p_1^2+p_2^2)(r-\Gamma(p))$, which is zero exactly for $r=\Gamma(p)$.

## Theorem
There are no real-valued function $\hat{\Gamma}$ on the joint distributions of two outcomes, function $V(r,a,b)$ and function $\psi$ such that

1. for every joint distribution $q$ and every real $r$, the mean of $V(r,\cdot)$ under $q$ is zero exactly if $r=\hat{\Gamma}(q)$, and
2. $\psi(\hat{\Gamma}(p^2))=\Gamma(p)$ for every $p$ with three positive chances.

## Proof
Suppose there are. Write $h_r(q)$ for the mean of $V(r,\cdot)$ under $q$. For fixed $r$ it is linear in $q$, and by 1

$$h_r(q)=0\quad\text{exactly if}\quad r=\hat{\Gamma}(q).\qquad(1)$$

Call $p^2$ an inner product if all three chances of $p$ are positive. Let $q^{\ast}$ be the joint distribution that gives the chance $\frac{1}{2}$ to $(1,2)$ and $\frac{1}{2}$ to $(2,1)$.

*Step 1. If $h_r$ is positive at one inner product and negative at another, then $h_r(q^{\ast})=0$.*

Let $f(p)=h_r(p^2)$. This is a polynomial of degree two in $p$, so it is continuous. Let $f(a)\gt0$ and $f(b)\lt0$ with $a,b$ in the open triangle of all $p$ with positive chances. Then $f$ is negative in a small disc around $b$ in the triangle. Take infinitely many points in this disc that lie in different directions from $a$. On the segment from $a$ to each of them $f$ changes its sign, so it has a zero there, and the zero is not $a$. The segments meet only in $a$. So $f$ has infinitely many zeros in the open triangle.

At each zero $p$ we have $r=\hat{\Gamma}(p^2)$ by (1), and so $\Gamma(p)=\psi(r)$. Call this number $c$. It is the same for all these zeros, and $0\lt c\lt1$ because all chances are positive. Hence $p_0=s\sqrt{p_1^2+p_2^2}$ with $s=\sqrt{c/(1-c)}\gt0$. The points $(p_1,p_2)$ with positive entries are the positive multiples of $(1-t^2,2t)$ with $0\lt t\lt1$, and $(1-t^2)^2+(2t)^2=(1+t^2)^2$. So up to a positive factor each zero is

$$\left(s(1+t^2),\;1-t^2,\;2t\right),\qquad0\lt t\lt1,$$

and different zeros have different $t$. Let $\beta_{ii}=V(r,i,i)$ and $\beta_{ij}=V(r,i,j)+V(r,j,i)$ for $i\lt j$. Since $f$ is the restriction of a homogeneous form of degree two, the following polynomial is zero for infinitely many $t$:

$$\begin{aligned}F(t)={}&\beta_{00}s^2(1+t^2)^2+\beta_{11}(1-t^2)^2+4\beta_{22}t^2+\beta_{01}s(1+t^2)(1-t^2)\\&+2\beta_{02}s\,t(1+t^2)+2\beta_{12}\,t(1-t^2).\end{aligned}$$

Its degree is at most four, so all its coefficients are zero. Only the last two terms have odd powers. The coefficient of $t$ is $2s\beta_{02}+2\beta_{12}$, and that of $t^3$ is $2s\beta_{02}-2\beta_{12}$. Their difference is $4\beta_{12}$. So $\beta_{12}=0$, and $h_r(q^{\ast})=\frac{1}{2}\beta_{12}=0$.

*Step 2. A mixture of two inner products with different values of $\Gamma$ has the same $\hat{\Gamma}$ as $q^{\ast}$.*

Let $A$ and $B$ be the inner products of $p_A$ and $p_B$ with $\Gamma(p_A)\ne\Gamma(p_B)$, for instance $p_A=(\frac{1}{2},\frac{1}{4},\frac{1}{4})$ with $\frac{2}{3}$ and $p_B=(\frac{1}{3},\frac{1}{3},\frac{1}{3})$ with $\frac{1}{3}$. Let $x=(1-\lambda)A+\lambda B$ with $0\lt\lambda\lt1$, and let $r=\hat{\Gamma}(x)$. By (1), $h_r(x)=0$, that is,

$$(1-\lambda)h_r(A)+\lambda h_r(B)=0.$$

If one of $h_r(A)$, $h_r(B)$ were zero, the other would be too. Then $\hat{\Gamma}(A)=r=\hat{\Gamma}(B)$ by (1), and by 2 $\Gamma(p_A)=\psi(r)=\Gamma(p_B)$, which is false. So both are nonzero, and they have opposite signs. By step 1, $h_r(q^{\ast})=0$, and by (1) $r=\hat{\Gamma}(q^{\ast})$.

*Step 3. The contradiction.*

Let $r^{\ast}=\hat{\Gamma}(q^{\ast})$. By step 2 every $x$ strictly between $A$ and $B$ has $\hat{\Gamma}(x)=r^{\ast}$, so $h_{r^{\ast}}(x)=0$. Along the segment $h_{r^{\ast}}$ is linear in $\lambda$ and is zero for all $\lambda$ in $(0,1)$, so it is zero at $A$ too. But step 2, applied to any one $x$, showed that $h_{r^{\ast}}(A)\ne0$. $\blacksquare$

## Remarks
*Two reports are enough.* For a joint distribution $q$ report $u=q(0,0)$ and $v=q(1,1)+q(2,2)$. These are two expectations of functions of the pair, so squared error brings them out and one observation of the pair identifies them. For $q=p^2$ the link $u/(u+v)$ gives $\Gamma(p)$.

*Where $q^{\ast}$ lies.* Under a product $p^2$ the chance of two equal outcomes is $p_0^2+p_1^2+p_2^2\ge\frac{1}{3}$, and so it is under every mixture of products. Under $q^{\ast}$ it is zero. So $q^{\ast}$ is far from every mixture of independent pairs. The proof needs that 1 holds there as well.

## Example
Take $p_A$ and $p_B$ as in step 2 and mix $A$ and $B$ half and half. The chance of $(0,0)$ is $\frac{1}{2}(\frac{1}{4}+\frac{1}{9})=\frac{13}{72}$, and that of two equal outcomes is $\frac{1}{2}(\frac{3}{8}+\frac{1}{3})=\frac{17}{48}$. The score above gives the report $\frac{13}{72}:\frac{17}{48}=\frac{26}{51}$ there. At $q^{\ast}$ it charges nothing for any report, so every $r$ is a minimizer and none is picked out.
