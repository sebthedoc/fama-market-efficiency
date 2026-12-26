# Two mediators can make infinitely many signals necessary

Question of Arieli, Babichenko and Sandomirskiy, Bayesian Persuasion with Mediators, arXiv 2203.04285, version 2, Section 5, page 17. The file `Counterexample.lean` proves the theorem.

## Setting
A belief is a number $q$ in $[0,1]$. For distributions $\nu$ and $\mu$ of beliefs, $\nu$ is a contraction of $\mu$ if $E_\nu\varphi\le E_\mu\varphi$ for every convex $\varphi$. Let $M_2$ be the set of all $\mu$ with $E_\mu v_2\ge E_\nu v_2$ for every contraction $\nu$ of $\mu$, and $M_1$ the set of all $\mu$ in $M_2$ with $E_\mu v_1\ge E_\nu v_1$ for every contraction $\nu$ of $\mu$ that is in $M_2$. By Theorem 4.2 of the paper the sender's best payoff is the largest $E_\mu v_S$ over all $\mu$ in $M_1$ whose mean is the starting belief $p$.

Two beliefs $x\lt y$ are called safe if the straight line from $(x,v_2(x))$ to $(y,v_2(y))$ is nowhere below $v_2$ between $x$ and $y$. By Appendix C of the paper, $\mu$ is in $M_2$ exactly when any two points of its support are safe.

## The payoffs
*Start.* $p=\frac{3}{20}$.

*Second mediator.* $v_2$ is continuous and linear between the points

$$(0,0),\quad\left(\frac{9}{25},0\right),\quad\left(\frac{1}{2},1\right),\quad\left(\frac{3}{5},0\right),\quad\left(\frac{3}{4},\frac{37}{20}\right),\quad\left(1,\frac{87}{20}\right).$$

*The distribution.* For $k\ge1$ let $y_k=\frac{3}{4}+t_k$ with $t_k=\frac{1}{5}2^{-k}$, and $w_k=\frac{1}{20}2^{-k}$. The distribution $\mu^{\ast}$ gives the chance $w_k$ to $y_k$, $\frac{131}{600}$ to $\frac{1}{2}$ and $\frac{439}{600}$ to $0$. Since $\sum w_k=\frac{1}{20}$ and $\sum w_ky_k=\frac{49}{1200}$, its mean is $p$. Let $K$ be the closed set of $0$, $\frac{1}{2}$, $\frac{3}{4}$ and all $y_k$.

*Thresholds.* For $y\ge\frac{3}{4}$ let

$$x(y)=\frac{4y-113/40}{10y-133/20}.$$

This is strictly increasing, from $x(\frac{3}{4})=\frac{7}{34}$ to values below $\frac{9}{25}$ at $y_1=\frac{17}{20}$. Put $x_1=\frac{9}{25}$ and $x_j=x(y_{j-1})$ for $j\ge2$. The $x_j$ fall to $\frac{7}{34}$. Put

$$s_j=\frac{\sum_{k\ge j}w_kt_k^2}{p-\sum_{k\lt j}w_ky_k}.\qquad(1)$$

The top is $\frac{2}{875}8^{-j}$, and the bottom is between $\frac{131}{1200}$ and $\frac{3}{20}$. So the $s_j$ are positive and fall to zero, and

$$s_jy_j\lt\frac{t_j^2}{4}.\qquad(2)$$

*First mediator.* On $[\frac{3}{4},1]$ let $v_1(q)=(q-\frac{3}{4})^2$. On $[\frac{1}{2},\frac{3}{4}]$ and on $[0,\frac{7}{34}]$ let $v_1=0$. For $j\ge2$ let $r_j=\frac{3}{4}+2t_j-\frac{s_jy_j}{t_j}$. By (2) it lies between $y_j$ and $y_{j-1}$, so $m_j=x(r_j)$ lies between $x_{j+1}$ and $x_j$. Let $v_1(x_j)=s_jx_j$ for all $j\ge1$ and $v_1(m_j)=0$ for all $j\ge2$, and let $v_1$ be linear between neighboring points of these, and from $x_1=\frac{9}{25}$ to $\frac{1}{2}$. Then $v_1$ is continuous, and as the $s_j$ fall,

$$v_1(q)\le s_jq\quad\text{on }[0,x_j],\qquad v_1(q)\le s_1q\quad\text{on }\left[0,\frac{1}{2}\right].\qquad(3)$$

*Sender.* For $j\ge1$ let $g_j(q)=v_1(q)$ if $x_j\lt q\lt y_{j-1}$, and $g_j(q)=s_jq$ otherwise. Here $y_0$ is taken above $1$. Let $G=\sum_{j\ge1}2^{-j}g_j$ and $S=\sum_{j\ge1}2^{-j}s_j$. All $g_j$ lie between $0$ and $\frac{1}{16}$. Let

$$v_S(q)=2q-G(q)\quad\text{on }K,\qquad v_S(q)=-1\quad\text{elsewhere.}$$

As $G$ is continuous on $K$ and $K$ is closed, $v_S$ is bounded and upper semicontinuous. It is $0$ at $0$, $1$ at $\frac{1}{2}$ and $\frac{3}{2}$ at $\frac{3}{4}$. Everywhere $v_S\le2q-G$, and outside $K$ this is strict.

*Theorem.* $\mu^{\ast}$ is in $M_1$. Every $\mu$ in $M_1$ with the mean $p$ has $E_\mu v_S\le2p-pS=E_{\mu^{\ast}}v_S$, and if $\mu$ has finitely many beliefs, the inequality is strict.

## Step 1: which beliefs are safe
*For $0\le x\le\frac{9}{25}$ and $\frac{3}{4}\le y\le1$ the pair is safe exactly when $x\le x(y)$.* The line from $(x,0)$ to $(y,v_2(y))$ is at least $1$ at $\frac{1}{2}$ exactly when $x\le x(y)$. If so, it is above $v_2$ up to $\frac{1}{2}$ and from there to $\frac{3}{5}$. Its slope is below $10$, and $v_2$ has the slope $10$ on $[\frac{3}{4},1]$, so it is above $v_2$ there too, and hence also between $\frac{3}{5}$ and $\frac{3}{4}$.

*A belief strictly between $\frac{9}{25}$ and $\frac{1}{2}$ is not safe with any $y\gt\frac{1}{2}$.* The straight line through $(\frac{9}{25},0)$ and $(\frac{1}{2},1)$ is above $v_2$ to the right of $\frac{1}{2}$. So the line from a point on it to $(y,v_2(y))$ is below $1$ at $\frac{1}{2}$.

*Any two points of $[0,\frac{9}{25}]$ are safe, and so are any two points of $[\frac{3}{4},1]$*, since $v_2$ is linear there. Also the points of $K$ are safe with each other. So $\mu^{\ast}$ is in $M_2$.

## Step 2: the first mediator does not depart from $\mu^{\ast}$
Let $\pi_1(q)=s_1q$. For $j\ge2$ let $\pi_j(q)=s_jq$ up to $y_j$, let it be linear from $y_j$ to $y_{j-1}$, and let $\pi_j(q)=(q-\frac{3}{4})^2$ from $y_{j-1}$ on, without jumps. The slope in the middle is $4t_j-\frac{s_jy_j}{t_j}$. By (2) it is at least $s_j$, and it is at most $2t_{j-1}=4t_j$. So $\pi_j$ is convex. By (1), $E_{\mu^{\ast}}\pi_j=E_{\mu^{\ast}}v_1$ for all $j\ge1$.

Between $y_j$ and $y_{j-1}$ the difference $v_1-\pi_j$ is a square polynomial with the leading coefficient $1$ and the zeros $r_j$ and $y_{j-1}$. So

$$v_1\le\pi_j\quad\text{on }[0,x_j]\text{, on }\left[\frac{1}{2},\frac{3}{4}\right]\text{ and on }[r_j,1].\qquad(4)$$

Let $\nu$ in $M_2$ be a contraction of $\mu^{\ast}$. Its support lies in $[0,y_1]$. We look for a convex $\varphi$ with $v_1\le\varphi$ on the support of $\nu$ and $E_{\mu^{\ast}}\varphi=E_{\mu^{\ast}}v_1$. Then $E_\nu v_1\le E_\nu\varphi\le E_{\mu^{\ast}}\varphi=E_{\mu^{\ast}}v_1$.

- If the support has a point strictly between $\frac{9}{25}$ and $\frac{1}{2}$, it lies in $[0,\frac{1}{2}]$ by step 1. By (3) take $\pi_1$.
- If it has no point strictly between $\frac{7}{34}$ and $\frac{1}{2}$, take $\varphi=0$ up to $\frac{3}{4}$ and $(q-\frac{3}{4})^2$ from there on.
- Otherwise let $z$ be its largest point in $(\frac{7}{34},\frac{9}{25}]$. By step 1 each point $y\ge\frac{3}{4}$ of the support has $x(y)\ge z$.
 - If $x_{j+1}\lt z\le m_j$ with $j\ge2$, these $y$ are above $y_j$. On $[x_{j+1},m_j]$ the function $v_1$ falls from $s_{j+1}x_{j+1}$ to $0$. So $\pi_{j+1}$ will do.
 - If $m_j\lt z\le x_j$ with $j\ge2$, these $y$ are above $r_j$, and by (4) $\pi_j$ will do.
 - If $x_2\lt z\le x_1$, these $y$ would be above $y_1$, so there are none, and by (3) $\pi_1$ will do.

So $\mu^{\ast}$ is in $M_1$.

## Step 3: a bound for every $\mu$ in $M_1$
Let $\mu$ in $M_1$ have the mean $p$, and let $j\ge1$. We show

$$E_\mu g_j\ge s_jp.\qquad(5)$$

The mass of $\mu$ on $[y_{j-1},1]$ is at most $p/\frac{3}{4}=\frac{1}{5}$. So the rest has a mean of at most $p/\frac{4}{5}=\frac{3}{16}$, which is below $\frac{7}{34}\lt x_j$. (For $j=1$ the rest is everything.) So one can pool all mass strictly between $x_j$ and $y_{j-1}$ with the share $\theta$ of the mass below $x_j$, where $0\le\theta\lt1$ is chosen so that the pool has the mean $x_j$. The result $\nu$ is a contraction of $\mu$. It lives on $[0,x_j]$ and $[y_{j-1},1]$, so by step 1 it is in $M_2$. As $\mu$ is in $M_1$, $E_\mu v_1\ge E_\nu v_1$. The pool has the payoff $v_1(x_j)=s_jx_j$ per unit of mass, which is the mean of $s_jq$ over the pooled mass. So

$$0\le\int_{x_j\lt q\lt y_{j-1}}(v_1-s_jq)d\mu+\theta\int_{q\lt x_j}(v_1-s_jq)d\mu.$$

By (3) the second part is not positive. So the first is not negative. It is $E_\mu(g_j-s_jq)$, which gives (5).

The sum of (5) with the weights $2^{-j}$ is $E_\mu G\ge pS$. So $E_\mu v_S\le2p-E_\mu G\le2p-pS$. For $\mu^{\ast}$ both are equalities: it lives on $K$, and $E_{\mu^{\ast}}g_j=s_jp$ by (1).

## Step 4: finitely many beliefs do not reach the bound
Let $\mu$ in $M_1$ have the mean $p$ and finitely many beliefs, and suppose $E_\mu v_S=2p-pS$. Then $\mu$ lives on $K$, and (5) is an equality for every $j$. Let $u_k$ be the mass at $y_k$. On $K$ the function $g_j$ is zero at $0$, $\frac{1}{2}$ and $\frac{3}{4}$, so

$$\sum_{k\ge j}u_kt_k^2+s_j\sum_{k\lt j}u_ky_k=s_jp\qquad\text{for all }j\ge1.$$

For large $j$ the first sum is empty, so $\sum_ku_ky_k=p\gt0$. Let $n$ be the largest $k$ with $u_k\gt0$. For $j=n$ we get $u_nt_n^2=s_n(p-\sum_{k\lt n}u_ky_k)=s_nu_ny_n$. So $t_n^2=s_ny_n$, against (2). $\blacksquare$
