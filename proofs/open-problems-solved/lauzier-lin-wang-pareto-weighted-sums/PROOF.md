# A Pareto optimal allocation that no weights support

The question comes from Jean-Gabriel Lauzier, Liyuan Lin and Ruodu Wang, Risk sharing, measuring variability, and distortion riskmetrics, arXiv 2302.04034v2, page 13. The file `Main.lean` proves the theorem below.

## Setting

The probability space is atomless. Let $M=10000$. Each of $h_1,h_2,h_3$ is $0$ at $0$ and at $1$, and $M$ at all other points of $[0,1]$ except

$$h_1\left(\frac{1}{20}\right)=\frac{1}{2},\quad h_1\left(\frac{1}{10}\right)=-1,\qquad h_2\left(\frac{3}{10}\right)=\frac{1}{2},\quad h_2\left(\frac{19}{20}\right)=-2,\qquad h_3\left(\frac{7}{10}\right)=-2,\quad h_3\left(\frac{9}{10}\right)=1.$$

These functions have bounded variation. As $h_i(1)=0$, the measure of a bounded $Y$ is

$$\rho_i(Y)=\int_{-\infty}^\infty h_i(P(Y\gt x))dx.$$

An allocation of the total risk $0$ is a triple of bounded $Y_1,Y_2,Y_3$ with $Y_1+Y_2+Y_3=0$ almost surely.

*Theorem.* (a) If an allocation has $\rho_i(Y_i)\le0$ for $i=1,2,3$, then $\rho_i(Y_i)=0$ for all $i$. So $(0,0,0)$ is Pareto optimal. (b) For all weights $w_i\ge0$, not all zero, some allocation has $\sum_iw_i\rho_i(Y_i)\lt0$.

*The idea.* Two allocations are each good for some of the agents, and the sum of their values would be good for all. But the first needs the small event of agent 2 to lie outside a large event, and the second needs it inside. So they cannot be combined.

## Proof of (b)

Take events $F\subset D$ with $P(F)=\frac{1}{10}$ and $P(D)=\frac{3}{10}$, and $O$ with $P(O)=\frac{1}{20}$. Write $1_F$ for the variable that is $1$ on $F$ and $0$ elsewhere.

- *First allocation* $(1_F,1_D,-1_F-1_D)$. Here $\rho_1=h_1(\frac{1}{10})=-1$ and $\rho_2=h_2(\frac{3}{10})=\frac{1}{2}$. The third part is $-2$ on $F$, $-1$ on the rest of $D$ and $0$ elsewhere, so $\rho_3=h_3(\frac{9}{10})+h_3(\frac{7}{10})=-1$.
- *Second allocation* $(1_O,-1_O,0)$. Here $\rho_1=h_1(\frac{1}{20})=\frac{1}{2}$, $\rho_2=h_2(\frac{19}{20})=-2$ and $\rho_3=0$.

The values of the first plus half those of the second are $(-\frac{3}{4},-\frac{1}{2},-1)$. With weights $w_i\ge0$, not all zero, the weighted sum of these three numbers is negative. So the weighted sum is negative for at least one of the two allocations. $\blacksquare$

## Proof of (a)

Let $Y_1+Y_2+Y_3=0$ and $\rho_i(Y_i)\le0$ for all $i$.

*Step 1: the shape of the parts.* Let $\beta_i$ be the total length of the levels $x$ at which $P(Y_i\gt x)$ is strictly between $0$ and $1$ and at neither special point of $h_i$. For a given number $t$ with $0\lt t\lt1$ the levels with $P(Y\gt x)=t$ form an interval, and for all of them $\lbrace Y\gt x\rbrace$ is the same event up to probability zero. A bounded $Y$ is its lowest level plus the integral of $1_{\lbrace Y\gt x\rbrace}$ over the levels $x$ above it. So up to an additive constant and an error between $0$ and $\beta_i$

$$Y_1=\alpha1_F+\gamma1_O,\qquad Y_2=b1_D-e1_G,\qquad Y_3=-k1_{D'}-g1_{F'}.$$

Here $\alpha,\gamma,b,e,k,g\ge0$ are the lengths of the six intervals, and the events have

$$O\subset F,\quad P(O)=\frac{1}{20},\quad P(F)=\frac{1}{10},\qquad D\cap G=\emptyset,\quad P(D)=\frac{3}{10},\quad P(G)=\frac{1}{20},\qquad F'\subset D',\quad P(F')=\frac{1}{10},\quad P(D')=\frac{3}{10}.$$

(For $Y_2$ and $Y_3$ we wrote $1$ minus the indicator of the complement where the chance is $\frac{19}{20}$, $\frac{7}{10}$ or $\frac{9}{10}$. If an interval has length zero, choose any event that fits.) The measures are

$$\rho_1=-\alpha+\frac{\gamma}{2}+M\beta_1,\qquad\rho_2=\frac{b}{2}-2e+M\beta_2,\qquad\rho_3=-2k+g+M\beta_3.$$

As they are at most zero,

$$\gamma\le2\alpha,\qquad b\le4e,\qquad g\le2k,\qquad\eta:=\beta_1+\beta_2+\beta_3\le\frac{\alpha+2e+2k}{M}.\tag{1}$$

*Step 2: the sum.* Let

$$\Phi=\alpha1_F+\gamma1_O+b1_D-e1_G-k1_{D'}-g1_{F'}.$$

The parts add up to zero, so $\Phi$ plus a constant plus an error between $0$ and $\eta$ is zero. All six events together have a chance of at most $\frac{1}{10}+\frac{3}{10}+\frac{1}{20}+\frac{3}{10}\lt1$. Outside them $\Phi=0$, so the constant is between $-\eta$ and $0$. Hence

$$-\eta\le\Phi\le\eta\qquad\text{almost surely}.\tag{2}$$

Below, "a point" of an event means a point where (2) holds. There is one whenever the event has a positive chance.

*Step 3: the sizes.*

- $D'$ has a larger chance than $F$. At a point of $D'$ outside $F$, $\Phi\le b-k$. So $k\le b+\eta$.
- At a point of $G$, which is outside $D$, $\Phi\le\alpha+\gamma-e$. So $e\le\alpha+\gamma+\eta\le3\alpha+\eta$.
- $F$ has a larger chance than $G$. At a point of $F$ outside $G$, $\Phi\ge\alpha-k-g$. So $\alpha\le k+g+\eta\le3k+\eta$.

*The case $\alpha=0$.* Then $\gamma=0$, $e\le\eta$, $b\le4\eta$ and $k\le5\eta$. By (1) $\eta\le\frac{12\eta}{M}$, so $\eta=0$. Then all six lengths and all $\beta_i$ are zero, and $\rho_i(Y_i)=0$ for all $i$. This is what (a) claims.

*The case $\alpha\gt0$.* We show that it cannot happen. From $e\le3\alpha+\eta$ we get $b\le12\alpha+4\eta$ and $k\le12\alpha+5\eta$, so by (1) $M\eta\le31\alpha+12\eta$, and therefore

$$\alpha\gt300\eta.\tag{3}$$

Then $k\ge\frac{\alpha-\eta}{3}$, $b\ge k-\eta$ and $e\ge\frac{b}{4}$ are all positive and larger than $10\eta$.

*Step 4: the contradiction.*

- *$G\subset F$ up to probability zero.* At a point of $G$ outside $F$, $\Phi\le-e\lt-\eta$, against (2).
- *$D=D'$ up to probability zero.* At a point of $D$ outside $D'$, which is outside $G$ and $F'$, $\Phi\ge b\gt\eta$, against (2). So $D\subset D'$, and the two have the same chance.
- *$|b-k|\le\eta$.* $D$ has a larger chance than $F$ and $F'$ together. At a point of $D$ outside both, $\Phi=b-k$.
- *$g\le2\eta$.* $F'$ lies in $D'=D$, and $G$ is outside $D$. So $F'\cup G$ has the chance $\frac{3}{20}$, which is more than that of $F$. As $G\subset F$, there is a point of $F'$ outside $F$. There $\Phi=b-k-g$, so $g\le b-k+\eta\le2\eta$.
- *The end.* Take a point of $F$ outside $G$. If it is in $D$, then $\Phi\ge\alpha+b-k-g$, so $\alpha\le\eta+\eta+2\eta=4\eta$. If it is not in $D=D'$, then $\Phi\ge\alpha$, so $\alpha\le\eta$. Both contradict (3) and $\alpha\gt0$. $\blacksquare$

*Remark.* As $\rho_i(cY)=c\rho_i(Y)$ for $c\gt0$, an allocation with a negative weighted sum can be made as good as one likes. So for no weights is there a best allocation, and the lower limit of the weighted sum is $-\infty$.
