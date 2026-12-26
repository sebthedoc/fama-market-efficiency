# The folding score of law-invariant coherent risk measures is finite

The question is in Remark A.6 of Muqiao Huang and Ruodu Wang, Coherent Risk Measures and Uniform Integrability, Finance and Stochastics 30(2), 2026 (arXiv:2404.03783v3, page 28). The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## Setting

A distortion function is a nondecreasing concave function $h$ from $[0,1]$ to $[0,1]$ with $h(0)=0$ and $h(1)=1$. For a bounded random variable $X$ let

$$
A_h=\int_0^\infty h(P(X\gt x))dx,\qquad C_h=\int_{-\infty}^0(1-h(P(X\gt x)))dx,\qquad\rho_h(X)=A_h-C_h.
$$

Let $B_h$ and $D_h$ be the same two integrals for $-X$, so $\rho_h(-X)=B_h-D_h$. All four are finite and not negative. Let $H$ be a set of distortion functions and $\rho(X)$ the supremum of $\rho_h(X)$ over $h\in H$. By a theorem of Kusuoka (2001), which the article cites, every law-invariant coherent risk measure on bounded variables has this form. This is not proved here. If $h(t)=t$ is the only element of $H$, then $\rho$ is the mean. So let $h_0\in H$ be another function.

*Theorem.* For every bounded $X$

$$
\rho(|X|)\le\left(2+\frac{h_0(\frac{1}{2})+\frac{1}{2}}{h_0(\frac{1}{2})-\frac{1}{2}}\right)M,\qquad M=\max(\rho(X),\rho(-X)).
$$

*The idea.* For each $h$ the risk of $|X|$ is at most the sum of the risks of $X$ and $-X$ plus the mean of $|X|$. The last term is the same for all $h$. So it is enough to bound it once, and for this one function $h_0$ will do.

## Step 1: three facts on distortion functions

(a) $h(t)\ge t$, because $h$ is concave with $h(0)=0$ and $h(1)=1$.

(b) $h(s+t)\le h(s)+h(t)$ if $s+t\le1$. For $s+t\gt0$ concavity and $h(0)=0$ give $h(s)\ge\frac{s}{s+t}h(s+t)$ and $h(t)\ge\frac{t}{s+t}h(s+t)$. Add the two.

(c) If $h(t)=t$ for one $t$ between $0$ and $1$, then for all $t$. A concave function that touches the straight line between its end points inside the interval lies on it everywhere. So $h_0(t)\gt t$ for $0\lt t\lt1$.

## Step 2: one bound for all distortion functions

Let $h\in H$. For $x\ge0$ the event $|X|\gt x$ is made of the two separate events $X\gt x$ and $-X\gt x$. So by (b)

$$
\rho_h(|X|)=\int_0^\infty h(P(X\gt x)+P(-X\gt x))dx\le A_h+B_h.
$$

By (a) $C_h\le\int_{-\infty}^0P(X\le x)dx$, which is the mean of the negative part of $X$. In the same way $D_h$ is at most the mean of the positive part. Together $C_h+D_h\le E|X|$. Hence

$$
\rho_h(|X|)\le A_h+B_h=\rho_h(X)+\rho_h(-X)+C_h+D_h\le2M+E|X|.\qquad(1)
$$

The right side does not depend on $h$.

## Step 3: the bound for one function

This is Theorem 3.1 of the article, for $h_0$. By (a) $E|X|\le\rho_{h_0}(|X|)$, and by Step 2 $\rho_{h_0}(|X|)\le A+B$, where $A,B,C,D$ are the four integrals for $h_0$. We show

$$
A+B\le\frac{h_0(\frac{1}{2})+\frac{1}{2}}{h_0(\frac{1}{2})-\frac{1}{2}}\max(\rho_{h_0}(X),\rho_{h_0}(-X)),\qquad(2)
$$

when $z=P(X\le0)$ is not $0$ or $1$. If $z=0$ or $z=1$, then $|X|$ is $X$ or $-X$ with probability $1$, so $\rho_{h_0}(|X|)$ is one of the two risks itself, and the factor in (2) is at least $1$.

Let $g(t)=1-h_0(1-t)$. This function is convex and nondecreasing with $g(0)=0$ and $g(1)=1$, and $g(t)\lt t\lt h_0(t)$ for $0\lt t\lt1$. As $\frac{g(t)}{t}$ does not fall and $\frac{h_0(t)}{t}$ does not rise, the quotient $\frac{g(t)}{h_0(t)}$ does not fall. Put

$$
a=\frac{g(z)}{h_0(z)},\qquad b=\frac{g(1-z)}{h_0(1-z)},\qquad c=\frac{g(\frac{1}{2})}{h_0(\frac{1}{2})}=\frac{1-h_0(\frac{1}{2})}{h_0(\frac{1}{2})}.
$$

All three are at least $0$ and less than $1$.

*Bounds for $C$ and $D$.* With $x$ replaced by $-x$,

$$
D=\int_0^\infty g(P(X\ge x))dx,\qquad C=\int_0^\infty g(P(-X\ge x))dx.
$$

For $x\gt0$ we have $P(X\ge x)\le1-z$, so $g(P(X\ge x))\le b\cdot h_0(P(X\ge x))$. Hence $D\le bA$. In the same way $P(-X\ge x)\le z$ gives $C\le aB$. (To write $\ge$ or $\gt$ in the probability makes no difference for the integrals.)

*Two inequalities.* Let $m=\max(A-C,B-D)$. Then $A\le m+aB$ and $B\le m+bA$. Put each into the other:

$$
(1-ab)A\le(1+a)m,\qquad(1-ab)B\le(1+b)m,\qquad\text{so }A+B\le\frac{2+a+b}{1-ab}m.
$$

One of $z$ and $1-z$ is at most $\frac{1}{2}$, so one of $a$ and $b$ is at most $c$. The other is less than $1$. Since $m\ge0$,

$$
A+B\le\frac{3+c}{1-c}m=\frac{2h_0(\frac{1}{2})+1}{2h_0(\frac{1}{2})-1}m.
$$

This is (2).

## Step 4: the end

Since $h_0\in H$, the right side of (2) is at most the same factor times $M$. Note that $M\ge0$, because $\rho(X)\ge E[X]$ and $\rho(-X)\ge-E[X]$. Put this into (1). The bound holds for every $h\in H$ with the same right side, and so for the supremum $\rho(|X|)$. $\blacksquare$

## The folding score

The article divides by the larger of $|\rho(X)|$ and $|\rho(-X)|$, which is not less than $M$. So the quotient is at most the factor of the theorem. If $M=0$, the theorem gives $\rho(|X|)=0$. Then $E|X|=0$, and $X=0$ with probability $1$. So the score is finite for every $\rho$ of this form other than the mean. This last remark is on paper only.

*An example.* For expected shortfall at a level of $\frac{1}{2}$ or more, $h_0(\frac{1}{2})=1$ and the factor is $5$. For one function alone the article has the factor $3$ here. The $2$ that is added comes from Step 2. We do not know whether it is needed.
