# The equation for the exponent of price impact has one solution

Question: Çetin and Lin, A Limit Order Market with Uncertain Informed Trading Participation, arXiv 2607.04221, version 1, page 20, on equations (4.1) and (4.2) of Theorem 4.3 (page 18). The file `Main.lean` proves the theorem.

## Theorem
$N$ is the number of informed traders, $0\lt\psi\lt1$ and $k=\frac{\psi}{1-\psi}$. Let $N\ne0$ have a positive chance, let $E$ be the mean given $N\ne0$, and let $E[N^{1+k}]$ be finite. Then

$$\psi\cdot\frac{E[N^{-(k+1)\rho}]}{E[N^{-k\rho}]}\cdot E[\rho N^{\rho-1}+N^\rho]-1=\rho$$

has at most one solution in $(-1,0)$. If $N\ge2$ has a positive chance, it has exactly one.

## Notation
Put $y=-\rho$, so $0\lt y\lt1$, and $a=\ln N\ge0$. Let $M(s)=E[e^{sa}]$. It is finite for $s\le k+1$ and differentiable for $s\lt k+1$. Let $\mu(s)=\frac{M'(s)}{M(s)}$, the mean of $a$ under the weight $e^{sa}$. It does not fall when $s$ rises, because its derivative is a variance. Put

$$B(y)=M(-y)-yM(-y-1).$$

As $M(-y-1)\le M(-y)$ and $y\lt1$, $B(y)\gt0$. The equation is

$$\psi\frac{M((k+1)y)}{M(ky)}B(y)=1-y,$$

that is $F(y)=-\ln\psi$ with

$$F(y)=\ln M((k+1)y)-\ln M(ky)+\ln B(y)-\ln(1-y).$$

We show $F'(y)\gt0$ when $N\ge2$ has a positive chance.

## Step 1
$(k+1)\mu((k+1)y)-k\mu(ky)\ge\mu((k+1)y)\ge\mu(y)$. Write $u=\mu(y)$. Then $u\ge0$.

## Step 2: an inequality for numbers
For $a\ge0$, $u\ge0$ and $0\lt y\lt1$,

$$a-u+uye^{-a}-\frac{1-e^{-a}}{1-y}\le(1-y)(a-u)e^{2y(a-u)}.$$

*Proof.* Let $q=1-e^{-a}$, so $0\le q\le1$. Then $ae^{-a}\le q$, as $e^a\ge1+a$.

If $a\le u$, the right side is at least $(1-y)(a-u)$. After taking this away, it remains to show $y(a-uq)\le\frac{q}{1-y}$. Now $a-uq=ae^{-a}+(a-u)q\le q$, and $yq\le\frac{q}{1-y}$.

If $v=a-u\ge0$, the right side is at least $(1-y)v(1+2yv)$, and it remains to show $y(a-uq)\le\frac{q}{1-y}+2y(1-y)v^2$. As $a-uq=ae^{-a}+vq\le q+vq$, it is enough that

$$yvq\le q\left(\frac{1}{1-y}-y\right)+2y(1-y)v^2.$$

Since $q\ge q^2$, the right side is at least $q^2\left(\frac{1}{1-y}-y\right)+2y(1-y)v^2$. This is at least $2qv\sqrt{2y(1-y+y^2)}$. As $1-y+y^2\ge\frac{3}{4}$, the root is at least $\sqrt{\frac{3y}{2}}\ge y$. $\blacksquare$

## Step 3
Put the random $a$ into step 2, multiply by $e^{-ya}$ and take the mean. The right side becomes

$$(1-y)e^{-2yu}\left(M'(y)-uM(y)\right)=0.$$

So

$$M'(-y)\le uB(y)+\frac{M(-y)-M(-y-1)}{1-y}.$$

## Step 4: the derivative
We have $B'(y)=-M'(-y)-M(-y-1)+yM'(-y-1)$ and

$$\frac{B(y)}{1-y}-M(-y-1)=\frac{M(-y)-M(-y-1)}{1-y}.$$

With step 3, $B'(y)+\frac{B(y)}{1-y}\ge-uB(y)+yM'(-y-1)$. With step 1,

$$F'(y)\ge u+\frac{B'(y)}{B(y)}+\frac{1}{1-y}\ge\frac{yM'(-y-1)}{B(y)}.$$

If $N\ge2$ has a positive chance, $M'(-y-1)=E[ae^{-(y+1)a}]\gt0$. So $F$ is strictly increasing, and there is at most one solution.

If $N\le1$ always, then $M=1$ and the equation reads $\psi(1-y)=1-y$. It has no solution with $0\lt y\lt1$.

## Step 5: a solution exists
Let $N\ge2$ have a positive chance. For $y$ close to $0$ the left side of the equation is close to $\psi\lt1$, and the right side is close to $1$. For $y$ close to $1$ the left side is at least $\psi B(y)$, which tends to $\psi(M(-1)-M(-2))\gt0$, while the right side tends to $0$. Both sides are continuous, so they meet. $\blacksquare$

## What is taken from the paper
That the exponent of the equilibrium solves the equation is Theorem 4.3 of Çetin and Lin. It is not in the Lean file.
