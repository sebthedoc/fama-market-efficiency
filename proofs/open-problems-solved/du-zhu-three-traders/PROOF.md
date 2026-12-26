# Three traders in a divisible double auction: only linear demands

Question: Du and Zhu, Bilateral trading in divisible double auctions, Journal of Economic Theory 167 (2017), page 296, the case $n=3$, $\alpha\lt1$. The file `Main.lean` proves the theorem.

## Setting
Let $\beta=\frac{1-\alpha}{2}\gt0$ and $\gamma=\alpha-\beta$, so $\gamma+3\beta=1$. The value for trader $i$ is $v_i=\gamma s_i+\beta(s_1+s_2+s_3)$, and the profit from $q$ units at the price $p$ is $v_iq-\frac{\lambda}{2}q^2-pq$. The demands $x_i(p;s_i)$ are twice continuously differentiable, fall in $p$ and rise in $s_i$. They clear the market at a price $p^\ast(s)$ for all signals, and each $p^\ast(s)$ is best for each trader against the demand left by the other two.

## Theorem
At all clearing prices $x_i=\frac{3\alpha-2}{2\lambda}(s_i-p)$. If $\alpha\le\frac{2}{3}$, no such demands exist.

## Step 0: marginal profit
This step is the authors' own. Take signals inside the interval. Near their clearing price and trades let $f_i(p,y)$ be the signal at which trader $i$ wants $y$ at the price $p$, and let $u_i(p,y)=-\partial x_i/\partial p\gt0$ be the slope there. Whenever $y_1+y_2+y_3=0$, the price $p$ clears the market for the signals $f_i(p,y_i)$. The condition on marginal profit is, with $i,j,k$ the three traders,

$$\frac{y_k}{u_i+u_j}=D_k,\qquad D_k=\gamma f_k(y_k)+\beta(f_1+f_2+f_3)-p-\lambda y_k.\qquad(1)$$

Until step 4 the price is fixed, and a prime is a derivative in $y$.

## Step 1: the slopes are smooth
Work where all $y_k\ne0$. Move $y_2=x$ up and $y_3=t$ down by the same amount and differentiate (1) for $k=1$. With $e(x,t)=\frac{x+t}{(u_2(x)+u_3(t))^2}$,

$$\beta(f_2'(x)-f_3'(t))=e(x,t)(u_2'(x)-u_3'(t)).$$

Take this for two values $t$ and $r$ of the third trade and subtract. Then $f_2'(x)$ is gone, and

$$u_2'(x)=\frac{\beta(f_3'(r)-f_3'(t))+e(x,t)u_3'(t)-e(x,r)u_3'(r)}{e(x,t)-e(x,r)}.$$

For fixed $t$ and $r$ the right side is a rational function of $x$ and $u_2(x)$. So $u_2$ has one more derivative than we know, again and again, wherever $e(x,t)\ne e(x,r)$ for some $t$, $r$. If $e(x,\cdot)$ is constant, then $u_3(t)=\sqrt{(x+t)/\kappa}-u_2(x)$ with a number $\kappa$. This can happen for one $x$ at most, since the derivative of $u_3$ determines $x$. The same holds for $u_1$ and $u_3$. So near every point there is a box on which all $u_i$ have as many derivatives as we want.

## Step 2: an equation for each pair
Put $u=u_1(x)$, $v=u_2(y)$, $z=x+y=-y_3\ne0$ and $U=u+v\gt0$. By (1) for $k=3$, $\beta(f_1(x)+f_2(y))+\frac{z}{U}$ depends on $z$ alone. So the mixed derivative of $\frac{z}{U}$ in $x$ and $y$ depends on $z$ alone, which gives

$$2zU(u''v'-u'v'')-(u''-v'')U^2+2(u'^2-v'^2)U-6zu'v'(u'-v')=0.\qquad(2)$$

The other two pairs have the same equation.

## Step 3: all solutions for a pair
On some smaller box a smooth solution of (2) with $U\gt0$ and $z\ne0$ is of one of these types, with constants $c,k,l,m,n,n',K,e$:

- T0: $u$ and $v$ are constant.
- T1: one of them is a constant $c$, and the other is $-c+\frac{1}{ky+l}$ with $k\ne0$.
- T2: $u=mx+n$ and $v=my+n'$ with the same $m\ne0$.
- T3: $u=c+\frac{K}{x-e}$ and $v=-c+\frac{K}{y+e}$ with $K\ne0$.
- T4: $(u-c)^2=\frac{m+2kx}{k^2}$ and $(v+c)^2=\frac{m-2ky}{k^2}$ with $k\ne0$.

Proof. Let $A=\frac{zu'}{U}$ and $B=\frac{zv'}{U}$. Make the box so small that each of $A$, $B$, $A-B$, $AB-1$, $2AB-A-B$, $2A-1$, $2B-1$ is zero everywhere or nowhere.

*$A=0$.* Then $u=c$ and (2) says $Uv''=2v'^2$. So $\frac{1}{v+c}$ has the second derivative zero: T0 or T1. The case $B=0$ is the same.

*$A=B$.* Then $u'(x)=v'(y)$ is one constant: T0 or T2.

*$AB=1$.* Then $z^2u'(x)v'(y)=U^2$. For a fixed $y$ this says that $\frac{1}{u+v}$ is a linear function of $\frac{1}{z}$, so $u$ is a quotient of two linear functions of $x$. The same holds for $v$. If $u=mx+n$, comparing powers of $x$ gives $v'=m$, which is T2. If $u=c+\frac{K}{x-e}$, then $-Kv'(y)(x+y)^2=((c+v)(x-e)+K)^2$ for all $x$. The double root is $x=-y$, so $v=-c+\frac{K}{y+e}$: T3.

*$2AB=A+B$ with $A$, $B$, $A-B$ not zero.* With $P=\frac{1}{u'}$ and $Q=\frac{1}{v'}$ this says $U(P+Q)=2z$. Derivatives in $x$ and in $y$ give $2zPP'=P^2-Q^2=-2zQQ'$. So $PP'=-QQ'=k$ is constant, $P^2=m+2kx$ and $Q^2=m-2ky$. If $k=0$, then $P=Q$ or $P=-Q$, which is excluded. So $u=c+\frac{P}{k}$ and $v=c'-\frac{Q}{k}$, and $U=\frac{2z}{P+Q}=\frac{P-Q}{k}$ gives $c'=-c$: T4.

*$2A=1$.* Then $U=2zu'(x)$. The derivative in $y$ gives $v'=2u'$, so $u'=m$ and $v'=2m$ are constant. Then $U=mx+2my+\mathrm{const}=2m(x+y)$ forces $m=0$ and $U=0$, which is excluded. The case $2B=1$ is the same.

*None of the seven is zero.* Then (2) can be solved for $u''$. That $u''$ does not depend on $y$ gives $v'''$, and that $v'''$ does not depend on $x$ gives a polynomial relation between $A$, $B$ and $\frac{z^2v''}{U}$. Its two derivatives give two more relations. Eliminating the third quantity leaves two polynomials in $A$ and $B$ that are both zero and have only finitely many common zeros. This is a computation, and Lean checks it (`finite_pairs`). So $A$ and $B$ are constant. From $zu'=AU$ the derivative in $y$ gives $u'=Av'$, so $u'$ and $v'$ are constant, and the derivative in $x$ gives $A=1$. In the same way $B=1$, so $A=B$, which is excluded.

## Step 4: three traders together
Use step 3 for the three pairs on one small box. Each $u_i$ is constant, linear with a slope, of the kind with a pole (T1, T3), or of the kind with a root (T4).

1. *Some $u_i$ has a root.* Then all have, by T4. The pairs with trader 1 give $(u_2+c)^2=(u_3+c)^2=\frac{m-2ky}{k^2}$. The pair of 2 and 3 then needs $(u_3-c)^2=\frac{m+2ky}{k^2}$. So $c=0$ and $k=0$, which is excluded.
2. *All three have a pole.* T3 for all pairs gives $u_1=u_2=u_3=\frac{K}{y}$. All are positive, so all $y_i$ have the same sign, against $y_1+y_2+y_3=0$.
3. *Two have a pole.* The third is a constant $c\gt0$. By T1 both have the constant part $-c$, and by T3 these parts are opposite. So $c=0$, which is excluded.
4. *One has a pole.* Say $u_1=-c+\frac{1}{ky+l}$ and $u_2=u_3=c$. By (1), $D_1=\frac{y_1}{2c}$ and $D_2=y_2(ky_1+l)$. But $D_1-D_2$ is a function of $y_1$ plus a function of $y_2$, while its mixed derivative is $-k\ne0$.
5. *Some $u_i$ has a slope.* Then $u_i=my+n_i$ for all $i$, with one $m\ne0$. So $D_k=\frac{y_k}{n_i+n_j-my_k}$. By (1), $\beta(f_1(y_1)+f_2(y_2))$ is a function of $y_1+y_2$, so all $f_i$ are linear with one slope and $D_k$ is linear in $y_k$. This needs $n_i+n_j=0$ for all pairs, so all $n_i=0$ and $u_i=my_i$. These are not all positive.
6. *All $u_i$ are constant.* As in 5, $f_k=gy+h_k$ with one $g\gt0$. By (1), $\frac{1}{u_i+u_j}=\gamma g-\lambda$ for all pairs. So all $u_i$ are one number $u$, $\gamma g=\lambda+\frac{1}{2u}\gt0$, and $\gamma h_k=p-\beta(h_1+h_2+h_3)$. So all $h_k$ are one $h$, and $(\gamma+3\beta)h=p$, which says $h=p$.

So only case 6 is possible, on a box near every point. As $u_i'$ is continuous, it is zero everywhere, and $f_i(p,y)=p+gy$.

## Step 5: the price moves
So $x_i(p;s)=k(p)(s-p)$ with $k=\frac{1}{g}=\frac{\gamma}{\lambda+1/(2u)}$. The slope in $p$ is $-u(p)=k'(p)(s-p)-k(p)$ for an interval of signals $s$. So $k'=0$ and $k=u$. Then $\lambda u+\frac{1}{2}=\gamma$, and

$$u=\frac{2\gamma-1}{2\lambda}=\frac{3\alpha-2}{2\lambda}.$$

As $u\gt0$, we need $\alpha\gt\frac{2}{3}$. Signals at the ends of the interval follow by continuity. $\blacksquare$
