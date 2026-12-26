# Trading before the opening with market orders: no linear equilibrium, one, or several

Conjecture of Medrano and Vives, Strategic Behavior and Price Discovery, RAND Journal of Economics 32(2), 2001, page 229. Part 1 is the whole answer for two rounds with market orders. The files in `MV` prove it. Part 2 shows that for every number of rounds from two up there are parameters without a linear equilibrium. Part 3 gives three linear equilibria for the same parameters with three rounds. Part 4 shows that for every number of rounds from three up there are parameters with at least two. Part 5 is the earlier proof for one set of numbers, which the file `Existence.lean` proves.

## Part 1. The whole answer for two rounds

### The conditions

There are two rounds. The precisions are $\tau_\theta,\tau_u,\tau_\varepsilon\gt0$, the aversion to risk is $\rho\gt0$, the share of the insider is $\mu$ with $0\lt\mu\le1$, and the market opens in the first round with the chance $\gamma$, $0\lt\gamma\lt1$. Let $\alpha_t$ and $a_t$ be the weights that the insider and the small traders give to what they know in round $t$, and $\lambda_t$ the effect of an order on the price. Put $\tau_0=\tau_\theta$. Proposition 1 of the article asks for

$$A_t=\mu\alpha_t+(1-\mu)a_t,\qquad\tau_t=\tau_{t-1}+\tau_uA_t^2,\qquad\lambda_t=\frac{\tau_uA_t}{\tau_t},\qquad a_t=\frac{1}{\rho}\left(\frac{1}{\tau_\varepsilon}+\frac{1}{\tau_{t-1}}-\frac{1}{\tau_t}\right)^{-1}.$$

Let $c_t=(1-\mu)\lambda_ta_t$, $h_1=(1-\lambda_2A_2)\alpha_2$, $H=\mu\lambda_1h_1$ and $g=\frac{\gamma}{1-\gamma}$. The insider's conditions are, after division by $1-\gamma$ in the second,

$$2\mu\lambda_2\alpha_2=1-c_2,\qquad2\mu\lambda_1\alpha_1=(1-c_1)\frac{g-2H}{g-H},\tag{1}$$

with the second-order conditions $\lambda_2\gt0$ and $\lambda_1(g-H)\gt0$.

Put $K=(1-\mu)\frac{\tau_\varepsilon}{\rho}\sqrt{\frac{\tau_u}{\tau_\theta}}\ge0$ and $e=\frac{\tau_\varepsilon}{\tau_\theta}\gt0$.

*Theorem.* There is never more than one linear equilibrium. If $K\lt2\sqrt{1+e}$, there is one for every $\gamma$. If $K=2\sqrt{1+e}$, there is one for every $\gamma$ except a single value. If $K\gt2\sqrt{1+e}$, there are $0\lt\gamma_a\lt\gamma_b\lt1$ such that there is none for $\gamma_a\le\gamma\le\gamma_b$ and one for every other $\gamma$.

*The idea.* All unknowns can be written with one of them, the share $x=\lambda_1A_1$ of the uncertainty that the first round removes. What remains is one equation $g=G(x)$. The function $G$ increases, so there is at most one solution. If $K$ is large, a middle range of $x$ is forbidden, and $G$ jumps over a range of values there. For these values of $g$ there is no equilibrium.

### Step 1. One unknown is left

Let an equilibrium be given. Put $x=\lambda_1A_1$, $z=\lambda_2A_2$, $c=c_1$ and $s=1-x$.

*The second round.* Since $\lambda_2\gt0$, also $A_2\gt0$, and $z=\frac{\tau_uA_2^2}{\tau_2}$ lies in $(0,1)$. By (1), $z=\frac{1-c_2}{2}+c_2$, so $c_2=2z-1$. The numbers $a_t$ are positive, so $c_2\ge0$ and $z\ge\frac{1}{2}$. Also $2\mu\lambda_2\alpha_2=2(1-z)\gt0$, so $\alpha_2\gt0$ and $h_1\gt0$.

*The sign of $\lambda_1$.* If $\lambda_1\le0$, then $H\le0$ and $g-H\gt0$, so $\lambda_1(g-H)\le0$. This is excluded. So $\lambda_1\gt0$, $A_1\gt0$ and $0\lt x\lt1$.

*Formulas.* From $x=1-\frac{\tau_\theta}{\tau_1}$ and $z=1-\frac{\tau_1}{\tau_2}$ we get $\tau_1=\frac{\tau_\theta}{s}$ and $\tau_2=\frac{\tau_1}{1-z}$. Further $\lambda_1^2=\frac{\tau_ux}{\tau_1}=\frac{\tau_uxs}{\tau_\theta}$ and $\lambda_2^2=\frac{\tau_uz}{\tau_2}=\frac{\tau_usz(1-z)}{\tau_\theta}$. With the formula for $a_t$,

$$c=\frac{K\sqrt{xs}}{1+ex},\tag{2}$$

$$(2z-1)(1+esz)=K\sqrt{s}\sqrt{z(1-z)},\qquad\frac{1}{2}\le z\lt1.\tag{3}$$

For given $x$ equation (3) has exactly one solution $z$: on $[\frac{1}{2},1]$ the left side increases strictly from $0$ to a positive number, and the right side decreases from a number that is at least $0$ to $0$. Finally $H=\frac{\lambda_1}{\lambda_2}\mu\lambda_2\alpha_2(1-z)=\frac{\lambda_1}{\lambda_2}(1-z)^2$, that is,

$$H=\sqrt{\frac{x(1-z)^3}{z}}\gt0.\tag{4}$$

*The first round.* Since $\mu\lambda_1\alpha_1=x-c$, (1) says $2(x-c)(g-H)=(1-c)(g-2H)$. Solved for $g$ this is $g(1+c-2x)=2sH$. The right side is positive. So $1+c-2x\gt0$ and

$$g=G(x),\qquad G(x)=\frac{2sH}{1+c-2x}.\tag{5}$$

It follows that $g-H=\frac{H(1-c)}{1+c-2x}$. So the second-order condition $g\gt H$ says $c\lt1$.

*Back again.* Let $0\lt x\lt1$ with $c\lt1$, $1+c-2x\gt0$ and $G(x)=g$, where $c$, $z$ and $H$ come from (2) to (4). Define $\tau_1$ and $\tau_2$ by the formulas above, $A_t\gt0$ by $\tau_uA_t^2=\tau_t-\tau_{t-1}$, then $\lambda_t$ and $a_t$ by theirs, and $\alpha_t=\frac{1}{\mu}(A_t-(1-\mu)a_t)$. Each line can be read backwards, and all conditions hold. So the linear equilibria correspond one to one to the solutions $x$ of $G(x)=g$ in

$$D=\lbrace x\in(0,1):\ c(x)\lt1,\ 1+c(x)-2x\gt0\rbrace.$$

### Step 2. The set D

By (2), $\frac{c'}{c}=\frac{1-(2+e)x}{2xs(1+ex)}$ for $K\gt0$. So $c$ increases up to $x^\ast=\frac{1}{2+e}$ and decreases after it. Its greatest value is $\frac{K}{2\sqrt{1+e}}$.

For $x\lt\frac{1}{2}$ we have $1+c-2x\gt0$. For $x\ge\frac{1}{2}$ the function $c$ does not increase, because $x^\ast\lt\frac{1}{2}$. So $1+c-2x$ decreases strictly there, from $c(\frac{1}{2})\ge0$ to $-1$. Hence it is positive exactly for $0\lt x\lt E$ with some $E\in[\frac{1}{2},1)$, and $c(E)=2E-1\lt1$.

- If $K\lt2\sqrt{1+e}$, then $D=(0,E)$.
- If $K=2\sqrt{1+e}$, then $D$ is $(0,E)$ without the point $x^\ast$.
- If $K\gt2\sqrt{1+e}$, then $c=1$ at exactly two points $x_a\lt x^\ast\lt x_b$. They are the solutions of $(K^2+e^2)x^2-(K^2-2e)x+1=0$. At $x_b$ we have $1+c-2x=2-2x_b\gt0$, so $x_b\lt E$. Thus $D=(0,x_a)\cup(x_b,E)$.

The solution $z$ of (3) is continuous in $x$, so $G$ is continuous on $(0,E)$. As $x\to0$, $H\le\sqrt{2x}$ and $G\to0$. As $x\to E$, $G\to\infty$. Where $c=1$, $G=H$.

### Step 3. G increases wherever c is at most 1

Let $0\lt x\lt E$ and $c\le1$. Write

$$m=2z-1,\quad d=1-z,\quad u=esz,\quad b=\frac{ex}{1+ex},\quad\theta=\frac{u-1}{u+1}\lt1.$$

*The derivative.* Let $K\gt0$. Taking logarithms in (3) and differentiating gives

$$z'=\frac{\theta}{2sF},\qquad F=\frac{m}{2zd}+\frac{2}{m}+\frac{u}{z(1+u)}.$$

By (4), $\log H$ changes with $z$ at the rate $-\left(\frac{3}{2d}+\frac{1}{2z}\right)$. Put

$$r=\frac{1}{F}\left(\frac{3}{2d}+\frac{1}{2z}\right)=\frac{m(2+m)}{1+m(1-m)\frac{u}{1+u}},\qquad\text{so}\quad0\le r\le m(2+m)\lt3.$$

By Step 2, $xsc'=c\left(\frac{1-2x}{2}-bs\right)$. Together

$$2(1+c-2x)xs\frac{G'}{G}=Q,\qquad Q=1-x+2x^2-cx+2bcs-xr\theta(1+c-2x).\tag{6}$$

For $K=0$ we have $z=\frac{1}{2}$, $z'=0$ and $m=r=c=0$, and (6) holds too. We show $Q\gt0$.

*If $u\le1$:* then $\theta\le0$ and $Q\ge1-x+2x^2-cx\ge1-2x+2x^2\gt0$.

*If $u\gt1$:* then $0\lt\theta\lt1$. For fixed $x,b,r,\theta$ the expression $Q$ is linear in $c$. So it is enough that it is positive for $c=0$ and for $c=1$.

*At $c=0$:* $Q=1-x+2x^2-xr\theta(1-2x)$. If $x\ge\frac{1}{2}$, this is at least $1-x+2x^2\gt0$. If $x\lt\frac{1}{2}$, then $r\theta\le3$ gives $Q\ge1-4x+8x^2\gt0$.

*At $c=1$:* $Q=1-2xs+2bs-2xsr\theta$. As $e=\frac{u}{sz}$, we have $b=\frac{ux}{ux+sz}\ge\frac{ux}{ux+s}$.

- Let $x\lt\frac{1}{3}$. Then $ux+s=1+(u-1)x\le\frac{u+2}{3}$, so $b\ge\frac{3ux}{u+2}\ge3x\theta$, because $u(u+1)\ge(u-1)(u+2)$. So $2bs\ge6xs\theta\ge2xsr\theta$ and $Q\ge1-2xs\gt0$.
- Let $x\ge\frac{1}{3}$. Then $2x\ge s$, so $2ux\ge(u-1)s$, which means $\frac{ux}{ux+s}\ge\theta$. So $b\ge\theta$ and $Q\ge1-2xs+2s\theta(1-xr)$. This is linear in $\theta$ and positive at $\theta=0$. As $\theta\lt1$, it is enough that the value at $\theta=1$ is at least $0$. This value is $V=1+2s-2xs(1+r)$. With $r\le3$ we get $V\ge1-6s+8s^2=(1-2s)(1-4s)$, which is at least $0$ if $s\le\frac{1}{4}$ or $s\ge\frac{1}{2}$. If $\frac{1}{4}\lt s\lt\frac{1}{2}$, the lemma below gives $r\le2.7$, and $V\ge1-5.4s+7.4s^2\gt0$, since $5.4^2\lt4\cdot7.4$.

*Lemma.* If $c\le1$, $u\gt1$ and $\frac{1}{4}\le s\le\frac{1}{2}$, then $m\lt0.94$ and $r\le2.7$.

*Proof.* For $K=0$ we have $m=0$. Otherwise (2) and (3), squared, give $K^2s=\frac{c^2(1+ex)^2}{x}$ and $m^2(1+u)^2=K^2szd$. So

$$zd=\frac{m^2x}{c^2}\left(\frac{1+u}{1+ex}\right)^2\ge m^2x\left(\frac{1+u}{1+ex}\right)^2.$$

Now $1+ex=\frac{ux+sz}{sz}$, and $x(1+u)\ge ux+sz$, since $x\ge\frac{1}{2}\ge s\ge sz$. So $\frac{1+u}{1+ex}\ge\frac{sz}{x}$, and therefore $d\ge m^2z\frac{s^2}{x}\ge\frac{m^2z}{12}$, because $\frac{s^2}{1-s}$ increases and is $\frac{1}{12}$ at $s=\frac{1}{4}$. As $m$ grows, $d$ falls and $m^2z$ rises. At $m=0.94$ we have $d=0.03$ and $\frac{m^2z}{12}\gt0.07$. So $m\lt0.94$. If $m\le\frac{1}{2}$, then $r\le m(2+m)\le1.25$. If $m\gt\frac{1}{2}$, then $\frac{u}{1+u}\gt\frac{1}{2}$ gives $r\le\frac{m(2+m)}{1+\frac{1}{2}m(1-m)}$. This increases in $m$, and at $m=0.94$ it is below $2.7$. $\square$

### Step 4. The jump goes upwards

Let $K\gt2\sqrt{1+e}$. At $x_a$ and $x_b$ we have $c=1$ and $G=H$. We show $H(x_a)\lt H(x_b)$. The indices $a$ and $b$ mark values at these two points.

Put $k=1+e\gt1$ and $w=\frac{kx}{s}$. Then $x=\frac{w}{k+w}$, $s=\frac{k}{k+w}$, and $c=1$ becomes $K^2=\frac{k(1+w)^2}{w}$. This does not change if $w$ is replaced by $\frac{1}{w}$. So $w_a=v$ and $w_b=\frac{1}{v}$ with $0\lt v\lt1$. With

$$R=\frac{1+kv}{v(k+v)},\qquad Y=\frac{k^2+v}{1+k^2v}$$

we get

$$\frac{s_a}{s_b}=R,\qquad\frac{x_a}{x_b}=v^2R,\qquad\frac{1+es_a}{1+es_b}=vRY.$$

Here $v^2R\lt1$ since $x_a\lt x_b$, and $s_a\gt s_b$. By (4), $H^2=\frac{xd^3}{z}$.

*If $z_a\ge z_b$:* $\frac{d^3}{z}$ decreases in $z$, and $x_a\lt x_b$, so $H_a\lt H_b$.

*If $z_a\lt z_b$:* put $q=\frac{zd}{m^2}$, which by (3) is $\frac{(1+esz)^2}{K^2s}$. Then

$$\frac{q_a}{q_b}=\frac{s_b}{s_a}\left(\frac{1+es_az_a}{1+es_bz_b}\right)^2\lt\frac{1}{R}\left(\frac{1+es_az_b}{1+es_bz_b}\right)^2\le\frac{1}{R}\left(\frac{1+es_a}{1+es_b}\right)^2=Rv^2Y^2,$$

because $\frac{1+es_ay}{1+es_by}$ increases in $y$. Also $\frac{d^3}{z}=q^3\frac{m^6}{z^4}$, and $\frac{m^6}{z^4}$ increases in $z$. Therefore

$$\frac{H_a^2}{H_b^2}\lt v^2R\left(Rv^2Y^2\right)^3=\left(v^2\left(\frac{1+kv}{k+v}\right)^2Y^3\right)^2.$$

The right side is at most $1$ if $v^2(1+kv)^2(k^2+v)^3\le(k+v)^2(1+k^2v)^3$. This is the product of two inequalities between positive numbers:

- $v^2(k^2+v)^2\le(1+k^2v)^2$, which holds since $v(k^2+v)\le1+k^2v$;
- $(1+kv)^2(k^2+v)\le(k+v)^2(1+k^2v)$, which holds since the right side minus the left side is $v(1-v)(k-1)^3(k+1)$.

So $H_a\lt H_b$.

### Step 5. The end

By Step 3, $G$ increases strictly on each interval of $D$. With the limits of Step 2:

- If $K\lt2\sqrt{1+e}$, then $G$ maps $(0,E)$ one to one onto $(0,\infty)$. Each $g$ has exactly one $x$.
- If $K=2\sqrt{1+e}$, the same holds, but the point $x^\ast$ is taken out, and with it the one value $G(x^\ast)$.
- If $K\gt2\sqrt{1+e}$, then $G$ maps $(0,x_a)$ onto $(0,H_a)$ and $(x_b,E)$ onto $(H_b,\infty)$. By Step 4 these do not meet, and exactly the values from $H_a$ to $H_b$, both included, are left out.

In each case no $g$ has two solutions. Since $\gamma=\frac{g}{1+g}$ increases with $g$, the theorem follows, with

$$\gamma_a=\frac{H_a}{1+H_a},\qquad\gamma_b=\frac{H_b}{1+H_b}.\qquad\blacksquare$$

*The two ends.* At $x_a$ and $x_b$ both $c=1$ and $g=H$ hold. The insider's gain from an order in the first round is then the same for every order. The strict second-order condition of the article excludes this.

*Figures.* For precisions of $1$ and $\rho=\mu=\frac{1}{5}$ we have $K=4\gt2\sqrt{2}$, and the formulas give $\gamma_a\approx0.0148$ and $\gamma_b\approx0.0675$. For the numbers of Part 5 they give $\gamma_a\approx0.0000013$ and $\gamma_b\approx0.0573$, and $\gamma=\frac{1}{100}$ lies in between.

## Part 2. Every number of rounds: parameters without an equilibrium

### The conditions for T rounds

There are $T\ge2$ rounds, and the market opens in round $t$ with the chance $\gamma_t=\gamma^{T-t}$. The definitions of $A_t$, $\tau_t$, $\lambda_t$, $a_t$ and $c_t$ are as in Part 1, for $t=1,\ldots,T$. Put $h_T=0$ and

$$h_{t-1}=(1-\lambda_tA_t)\left(\gamma_t\alpha_t+(1-\gamma_t)h_t(1-\lambda_tA_t)\right).\tag{7}$$

With $H_t=\mu\lambda_th_t$ the insider's conditions are $2\mu\lambda_T\alpha_T=1-c_T$ and, for $t\lt T$,

$$2\mu\lambda_t\alpha_t=(1-c_t)\frac{\gamma_t-2(1-\gamma_t)H_t}{\gamma_t-(1-\gamma_t)H_t},\qquad\lambda_t\left(\gamma_t-(1-\gamma_t)H_t\right)\gt0\ \text{ for all }t.\tag{8}$$

Put $x_t=\lambda_tA_t=1-\frac{\tau_{t-1}}{\tau_t}$, $s_t=1-x_t$, $e_t=\frac{\tau_\varepsilon}{\tau_{t-1}}$, $K_t=(1-\mu)\frac{\tau_\varepsilon}{\rho}\sqrt{\frac{\tau_u}{\tau_{t-1}}}$ and

$$D_t=1+c_t-2x_t,\qquad L_t=\frac{\sqrt{x_t}s_t}{D_t},\qquad\varphi_t=\frac{1}{1-c_t}\sqrt{\frac{x_t}{s_t}}.$$

Since $\tau_t=\frac{\tau_{t-1}}{s_t}$, we have $e_1=e$, $K_1=K$, $e_{t+1}=e_ts_t$ and $K_{t+1}^2=K_t^2s_t$.

*Lemma.* The linear equilibria correspond one to one to the numbers $x_1,\ldots,x_T$ in $(0,1)$ with

$$c_t=\frac{K_t\sqrt{x_ts_t}}{1+e_tx_t}\lt1,\qquad x_T=\frac{1+c_T}{2},\qquad D_t\gt0\ \text{ and }\ L_t=\frac{\gamma}{1-\gamma_t}\varphi_{t+1}\ \text{ for }t\lt T.\tag{9}$$

*Proof.* Let an equilibrium be given. We go backwards from $t=T$ and show for each $t$ that $\lambda_t\gt0$, $0\lt x_t\lt1$, $0\le c_t\lt1$ and

$$\mu\lambda_th_{t-1}=\frac{\gamma_ts_t(1-c_t)}{2}\gt0.\tag{10}$$

For $t=T$, (8) says $\lambda_T\gt0$. So $A_T\gt0$ and $0\lt x_T\lt1$, and $x_T=\mu\lambda_T\alpha_T+c_T=\frac{1+c_T}{2}$, which gives $c_T\lt1$. By (7), $\mu\lambda_Th_{T-1}=s_T(x_T-c_T)$, and this is (10).

Let $t\lt T$. By (10) for $t+1$, $h_t\gt0$. If $\lambda_t\le0$, then $H_t\le0$ and the product in (8) is not positive. So $\lambda_t\gt0$, $0\lt x_t\lt1$ and $\gamma_t\gt(1-\gamma_t)H_t$. As $\mu\lambda_t\alpha_t=x_t-c_t$, (8) can be solved for $H_t$:

$$(1-\gamma_t)H_t=\frac{\gamma_tD_t}{2s_t}.\tag{11}$$

The left side is positive, so $D_t\gt0$. It is less than $\gamma_t$, so $D_t\lt2s_t$, which says $c_t\lt1$. By (7) and (11), $\mu\lambda_th_{t-1}=s_t\gamma_t\left(x_t-c_t+\frac{D_t}{2}\right)$, which is (10).

*The formulas.* We have $\frac{1}{\tau_{t-1}}-\frac{1}{\tau_t}=\frac{x_t}{\tau_{t-1}}$, so $a_t=\frac{\tau_\varepsilon}{\rho(1+e_tx_t)}$. Also $\lambda_t^2=\frac{\tau_ux_t}{\tau_t}=\frac{\tau_ux_ts_t}{\tau_{t-1}}$. This gives the formula for $c_t$. It also gives $\frac{\lambda_t}{\lambda_{t+1}}=\sqrt{\frac{x_t}{x_{t+1}s_{t+1}}}$, and with (10) for $t+1$

$$H_t=\frac{\lambda_t}{\lambda_{t+1}}\cdot\frac{\gamma_{t+1}s_{t+1}(1-c_{t+1})}{2}=\frac{\gamma_{t+1}\sqrt{x_t}}{2\varphi_{t+1}}.$$

We put this into (11) and use $\gamma_t=\gamma\gamma_{t+1}$. The result is the last condition in (9).

*Back again.* Given numbers with (9), define $\tau_t$, $A_t\gt0$, $\lambda_t$ and $a_t$ by their formulas, $\alpha_t$ by $\mu\alpha_t=A_t-(1-\mu)a_t$ and $h_t$ by (7). Each line above can be read backwards, from $t=T$ down. $\square$

### The theorem

*Theorem.* Let $T\ge2$, $\gamma\le\frac{1}{10}$, $e\le\frac{1}{10}$ and $K^2\ge3T+100+\frac{5}{\sqrt{\gamma}}$. Then there is no linear equilibrium.

*The idea.* A large $K_t$ forces each round to remove almost nothing or almost everything. A round before the last that removes almost everything leaves too little for later, and is not worth its cost when $\gamma$ is small. So all these rounds are tiny, and $K_t$ is still large at the end. Then the last round removes almost everything, and against it the round before is far too small.

*Proof.* Suppose there is one, and use (9). All $e_t$ are at most $\frac{1}{10}$. For every $t$, $c_t\lt1$ gives

$$K_t^2x_ts_t\lt(1+e_tx_t)^2\le1.21.\tag{12}$$

*(a) If $t\lt T$ and $K_t^2\ge100$, then $x_t\lt\frac{2.42}{K_t^2}$.* For $x_t\lt\frac{1}{2}$ this follows from (12). Suppose $x_t\ge\frac{1}{2}$. By (12), $s_t\lt0.0242$, so $x_t\gt0.9758$ and $K_{t+1}^2=K_t^2s_t\lt\frac{1.21}{0.9758}\lt1.2401$. As $\sqrt{x(1-x)}\le\frac{1}{2}$, $c_{t+1}\le\frac{K_{t+1}}{2}\lt0.557$. By (9), $x_{t+1}\le\frac{1+c_{t+1}}{2}\lt0.7785$. Hence $\varphi_{t+1}\lt4.24$. As $\gamma_t\le\gamma\le\frac{1}{10}$, the right side of the last condition in (9) is below $\frac{4.24}{9}\lt0.472$. But $D_t\lt2s_t$, so $L_t\gt\frac{\sqrt{x_t}}{2}\gt0.49$. This is a contradiction.

*(b) $K_T^2\ge100+\frac{5}{\sqrt{\gamma}}$.* By (a), $K_{t+1}^2=K_t^2-K_t^2x_t\gt K_t^2-2.42$ as long as $K_t^2\ge100$. There are $T-1$ such steps, and $K_1^2\ge3T+100+\frac{5}{\sqrt{\gamma}}$.

*(c) The last round but one.* As $K_{T-1}\ge K_T$, (a) gives $x_{T-1}\lt\frac{2.42}{K_T^2}\le0.0242$. So $L_{T-1}\le\frac{\sqrt{x_{T-1}}}{1-2x_{T-1}}\lt\frac{1.64}{K_T}$.

*(d) The last round.* By (9), $x_T\ge\frac{1}{2}$ and $1-c_T=2s_T$. By (12), $s_T\lt\frac{2.42}{K_T^2}$. So $\varphi_T=\frac{\sqrt{x_T}}{2s_T\sqrt{s_T}}\gt0.093K_T^3$.

*(e)* By (9), $L_{T-1}=\frac{\gamma}{1-\gamma}\varphi_T\ge\gamma\varphi_T$. So $1.64\gt0.093\gamma K_T^4$, that is, $K_T^4\lt\frac{17.7}{\gamma}$. But $K_T^4\ge\frac{25}{\gamma}$ by (b). This is a contradiction. $\blacksquare$

*Example.* For $\tau_\theta=\tau_u=1$, $\tau_\varepsilon=\gamma=\frac{1}{10}$, $\mu=\frac{1}{2}$ and $\rho=\frac{1}{200T}$ we have $e=\frac{1}{10}$ and $K=10T$. As $100T^2\ge3T+116$ for $T\ge2$ and $5\sqrt{10}\lt16$, there is no linear equilibrium.

## Part 3. Three rounds: three equilibria for the same parameters

*Theorem.* Let $T=3$, $\tau_\theta=\frac{1}{576}$, $\tau_u=\tau_\varepsilon=1$, $\rho=\frac{1}{4}$, $\mu=\frac{1}{2}$ and $\gamma=\frac{1}{50}$. There are at least three linear equilibria. Their first shares $x_1$ lie in $\left(0,\frac{1}{10}\right)$, in $\left(\frac{1}{10},\frac{1}{4}\right)$ and in $\left(\frac{1}{4},1\right)$.

*The idea.* After the first round a problem with two rounds is left, and by Part 1 it has exactly one solution. So everything depends on one unknown, $x_1$. What the first round leaves decides how close $c_2$ comes to $1$. Where it comes closest, a false order in the second round is cheapest for the insider. This makes the remaining equation change its sign three times.

*Proof.* Here $e=576$ and $K=48$, so $K^2=4e$. Let $t\in[0,1)$ stand for $x_1$.

*The last two rounds.* For given $t$, the conditions (9) for the rounds $2$ and $3$ are those of a problem with two rounds, with $e_2=e(1-t)$, $K_2^2=K^2(1-t)=4e_2$ and the same $\gamma$. As $K_2\lt2\sqrt{1+e_2}$, Part 1 gives exactly one solution. Let $y(t)$ be its $x_2$. Also $c_2\lt1$, and in the same way $c_1\lt1$ for every $t$.

*It is continuous.* Let $g=\frac{\gamma}{1-\gamma}=\frac{1}{49}$, and let $c$ and $H$ be the functions (2) and (4) of Part 1 with $e_2$ and $K_2$ in place of $e$ and $K$. Put

$$F(y)=g(1+c(y)-2y)-2(1-y)H(y).$$

By Part 1, $F$ is positive for $y\lt y(t)$ and negative for $y\gt y(t)$: where $1+c-2y\gt0$ it has the sign of $g-G(y)$, and $G$ increases, and elsewhere it is negative. For fixed $y$ it is continuous in $t$. So if $y'\lt y(t)\lt y''$, then $F(y')\gt0\gt F(y'')$ also for all values near $t$, and $y$ stays between $y'$ and $y''$ there.

*The first round.* By (9) with $\gamma_1=\gamma^2$, a number $t\in(0,1)$ gives an equilibrium if $1+c_1-2t\gt0$ and $\Psi(t)=0$, where

$$\Psi(t)=(1-\gamma^2)\sqrt{t}(1-t)(1-c_2)\sqrt{1-y}-\gamma\sqrt{y}(1+c_1-2t),\qquad y=y(t),\quad c_2=c(y).$$

The first term is positive for $0\lt t\lt1$. So $\Psi(t)=0$ alone implies $1+c_1-2t\gt0$. The function $\Psi$ is continuous. We find its sign at four points.

- $t=0$: $\Psi(0)=-\gamma\sqrt{y}\lt0$.
- $t=\frac{1}{10}$: here $e_2=518.4$. At $y=\frac{1}{440}$ we have $c\ge0.9955$, $z\ge0.5404$ and $H\le0.02021$, so $F\gt0$. At $y=\frac{1}{425}$ we have $c\le0.994$, $z\le0.5405$ and $H\ge0.02055$, so $F\lt0$. Hence $\frac{1}{440}\lt y\lt\frac{1}{425}$. The function $c$ falls after $\frac{1}{2+e_2}$, so $c_2\le0.9956$. Also $c_1\le\frac{1}{4}$. The first term of $\Psi$ is above $0.00124$ and the second is below $0.00103$. So $\Psi\left(\frac{1}{10}\right)\gt0$.
- $t=\frac{1}{4}$: here $e_2=432$. At $y=\frac{1}{425}$ we have $c\ge0.9987$, $z\ge0.5439$ and $H\le0.02027$, so $F\gt0$. At $y=\frac{1}{410}$ we have $c\le0.9985$, $z\le0.544$ and $H\ge0.0206$, so $F\lt0$. Hence $\frac{1}{425}\lt y\lt\frac{1}{410}$ and $c_2\ge0.9984$. Also $c_1\ge0.14$. The first term of $\Psi$ is at most $0.0006$ and the second is above $0.00062$. So $\Psi\left(\frac{1}{4}\right)\lt0$.
- $t=E$, where $E\in[\frac{1}{2},1)$ is the point with $1+c_1-2E=0$ from Step 2 of Part 1: only the first term is left, and $\Psi(E)\gt0$.

So $\Psi$ has a zero in each of $\left(0,\frac{1}{10}\right)$, $\left(\frac{1}{10},\frac{1}{4}\right)$ and $\left(\frac{1}{4},E\right)$. By the lemma of Part 2 each gives an equilibrium, and they differ in $x_1$. $\blacksquare$

*Figures.* The three have $x_1\approx0.0275$, $0.1964$ and $0.3034$. The variance of the value that is left after the third round is $s_1s_2s_3$ of the variance at the start, about $0.45$, $0.37$ and $0.32$.

## Part 4. Every number of rounds from three up: more than one equilibrium

*Theorem.* Let $T\ge3$, $\tau_u=\tau_\varepsilon=1$, $\mu=\frac{1}{2}$ and $\rho=\frac{1}{4}$. There are $\tau_\theta\gt0$ and $\gamma$ with $0\lt\gamma\lt1$ for which there are two linear equilibria with different $\tau_T$.

*The idea.* Go backwards from the end. For every precision at the end there is exactly one chain of rounds that leads to it, and it starts from one precision $\tau_\theta$. So one can choose the end freely and read off the start. If two different ends belong to the same start, there are two equilibria. For most values, less precision at the end belongs to less at the start. We find a place where this turns round, and then the theorem on intermediate values gives two ends with one start.

### Step 1. One round backwards

Here $K_t^2=4e_t$. So $c_t\le\frac{2\sqrt{e_tx_ts_t}}{1+e_tx_t}\lt1$ for every $x_t\in(0,1)$, and this condition in (9) can be left out.

Count the rounds from the end with $k=T-t=0,1,\ldots,T-1$, and write $x_k$, $s_k$, $c_k$ and $D_k$ for the numbers of round $T-k$. Let $P_k=\frac{1}{\tau_{T-k}}$. So $P_{k+1}=\frac{P_k}{s_k}$, and this is the number $e$ of round $T-k$. With $s+Px=1+(P-1)x$ we get

$$c_k=\frac{2\sqrt{P_kx_k}}{1+P_{k+1}x_k}=\frac{2s_k\sqrt{P_kx_k}}{1+(P_k-1)x_k}.\tag{12a}$$

For $P\ge1$ and $0\lt x\lt1$ let

$$\psi(x;P)=\frac{1}{\sqrt{x}}-\frac{\sqrt{x}}{1-x}+\frac{2\sqrt{P}}{1+(P-1)x}.$$

By (12a), $\sqrt{x_k}s_k\psi(x_k;P_k)=1-2x_k+c_k=D_k$. So $\psi(x_k;P_k)=\frac{1}{L}$ for the number $L$ of this round. With

$$p_k=(1-c_k)\sqrt{\frac{s_k}{x_k}}\gt0,\qquad q_0=0,\qquad q_{k+1}=\frac{1-\gamma^{k+1}}{\gamma}p_k,$$

the conditions (9) say

$$\psi(x_k;P_k)=q_k\qquad\text{for }k=0,1,\ldots,T-1.\tag{13}$$

*Each equation has exactly one solution.* No term of $\psi$ increases in $x$, and the first falls strictly. So $\psi$ falls strictly. Let $q\ge0$. At $x=\frac{1}{(q+2)^2}$ the first term is $q+2$ and the second is at most $\frac{2}{3}$, so $\psi\gt q$. At $x=\frac{9}{10}$ the first term is below $1.1$, the second is above $9$ and the third is at most $2$, so $\psi\lt0$. Hence $\psi(x;P)=q$ has exactly one solution $X(P,q)$. It is continuous in $(P,q)$: $X(P,q)\gt y$ holds exactly if $\psi(y;P)\gt q$, and this remains true for all pairs near $(P,q)$. The same holds with $\lt$.

*The chain.* Fix $\gamma$. Start with $P_0=v\ge1$ and $q_0=0$, and compute $x_0,P_1,q_1,x_1,P_2,\ldots$ in turn. All these numbers are continuous in $v$, and $P_{k+1}\ge P_k$. Put $f(v)=P_T$. Then $f$ is continuous and $f(v)\ge v$. By the lemma of Part 2 the chain is a linear equilibrium for $\tau_\theta=\frac{1}{f(v)}$, and it ends with $\tau_T=\frac{1}{v}$. So it is enough to find $\gamma$ and two numbers $v_1\lt v_3$ with $f(v_1)=f(v_3)$.

We use two bounds. Since $c_k\lt1$, we have $D_k\lt2s_k$, so $\sqrt{x_k}q_k\lt2$ by (13), that is,

$$x_k\lt\frac{4}{q_k^2}\quad\text{if }q_k\gt0.\tag{14}$$

And if $P_1\ge10^8$, then $0.999\le p_0\le1$. For $D_0=0$ gives $x_0=\frac{1+c_0}{2}\ge\frac{1}{2}$ and $s_0=\frac{1-c_0}{2}$. By (12a), $c_0\le\frac{2}{\sqrt{P_1x_0}}\le\frac{3}{\sqrt{P_1}}\le0.0003$. As $p_0=(1-c_0)\sqrt{\frac{1-c_0}{1+c_0}}$ lies between $(1-c_0)^2$ and $1$, the bound follows.

### Step 2. The choice of $\gamma$

Let $v_1=10^8T$. The numbers $x_0$ and $P_1$ do not depend on $\gamma$. Let $V=P_1$ for this $v_1$, and $U=\sqrt{V}$. So $V\ge10^8T$ and $U\ge10^4$. Put $x^\ast=\frac{1}{1+V}$. Then

$$\psi(x^\ast;V)=\sqrt{1+V}\left(1-\frac{1}{V}\right)+U+\frac{1}{U}.$$

This lies between $2U$ and $2.001U$: we have $\sqrt{1+V}=U+\frac{1}{\sqrt{1+V}+U}$, which is between $U+\frac{1}{2.1U}$ and $U+\frac{1}{2U}$, and so $\frac{\sqrt{1+V}}{V}\le\frac{1}{U}+\frac{1}{2U^3}\lt\frac{1}{U}+\frac{1}{2.1U}$.

Choose $G$ by $Gp_0=\psi(x^\ast;V)$, with $p_0$ taken at $v_1$, and $\gamma=\frac{1}{1+G}$, so that $\frac{1-\gamma}{\gamma}=G$. Since $0.999\le p_0\le1$,

$$2U\le G\le2.01U,\qquad\gamma\lt10^{-4}.$$

By this choice $q_1=Gp_0=\psi(x^\ast;V)$ at $v_1$, and therefore $x_1=x^\ast$. From now on $\gamma$ is fixed.

### Step 3. At $v_1$ the start is far away: $f(v_1)\gt\frac{4}{3}V$

At $v_1$ we have $P_2=\frac{V}{1-x^\ast}=1+V$, so $P_2x_1=1$ and $c_1=\sqrt{\frac{V}{1+V}}$. As $4V(1+V)\le(1+2V)^2$, this is at least $\frac{2V}{1+2V}$, so $1-c_1\le\frac{1}{1+2V}$. Also $\sqrt{\frac{s_1}{x_1}}=U$. Hence $p_1\le\frac{U}{1+2V}\lt\frac{1}{2U}$ and

$$q_2=\frac{1-\gamma^2}{\gamma}p_1=(1+\gamma)Gp_1\le1.0001\cdot2.01\cdot\frac{1}{2}\lt1.01.$$

But $\psi\left(\frac{1}{4};P\right)\gt2-\frac{2}{3}=\frac{4}{3}$ for every $P\ge1$. So $x_2\gt\frac{1}{4}$ and $P_3=\frac{P_2}{1-x_2}\gt\frac{4}{3}(1+V)$. As $T\ge3$, $f(v_1)\ge P_3$.

In words: in round $T-1$ the insider is almost indifferent, since $c_1$ is close to $1$. The round before can then be large.

### Step 4. At some $v_2\gt v_1$ the start is nearer: $f(v_2)\lt\frac{4}{3}V$

$P_1$ is continuous in $v$ and at least $v$, and it is $V$ at $v_1$. So there is $v_2$ with $v_1\lt v_2\le\frac{5}{4}V$ at which $P_1=\frac{5}{4}V$. All numbers in this step belong to $v_2$.

*The round $k=1$.* As $P_1\ge10^8$, $1.998U\le q_1=Gp_0\le2.01U$. Let $y=\frac{1.21}{P_1}$. Then $\sqrt{P_1}\ge1.118U$ and

$$\psi(y;P_1)\ge\sqrt{P_1}\left(\frac{1}{1.1}+\frac{2}{2.21}\right)-0.01\gt2.02U\gt q_1.$$

So $x_1\gt y$, and $w=P_2x_1\ge P_1x_1\gt1.21$. By (12a), $c_1\le\frac{2\sqrt{w}}{1+w}$. This falls for $w\ge1$, so $c_1\le\frac{2.2}{2.21}$ and $1-c_1\ge\frac{1}{221}$. By (14), $x_1\le\frac{1.01}{V}$. Therefore

$$p_1\ge\frac{1}{221}\sqrt{\frac{V}{1.01}-1}\ge\frac{U}{226},\qquad q_2\ge Gp_1\ge\frac{V}{113},\qquad P_2-P_1=\frac{P_1x_1}{1-x_1}\lt2.$$

*The rounds $k\ge2$.* We show by induction, for $2\le k\le T$, that $P_k\le\frac{5}{4}V+k$ and, if $k\lt T$, $q_k\ge\frac{V}{113}$. For $k=2$ this was just shown. Let it hold for some $k\lt T$. As $k\lt T\le10^{-8}V$, we have $P_k\lt2V$. By (14), $x_k\lt\frac{4\cdot113^2}{V^2}=\left(\frac{226}{V}\right)^2$. So $P_{k+1}x_k=\frac{P_kx_k}{1-x_k}\lt\frac{110000}{V}\lt0.001$, which gives $P_{k+1}=P_k+P_{k+1}x_k\lt P_k+1$. It also gives $c_k\le2\sqrt{P_{k+1}x_k}\lt\frac{1}{2}$. Hence

$$p_k\ge\frac{1}{2}\sqrt{\frac{1}{x_k}-1}\ge\frac{V}{460},\qquad q_{k+1}\ge Gp_k\ge\frac{2UV}{460}\ge\frac{V}{113}.$$

For $k=T$ we get $f(v_2)=P_T\le\frac{5}{4}V+T\lt\frac{4}{3}V$, because $T\le10^{-8}V$.

In words: here $c_1$ stays a little further from $1$, and this is enough to make every earlier round tiny.

### Step 5. Two ends with one start

Let $e=f(v_1)$. By Steps 3 and 4, $f(v_2)\lt e$ and $v_2\le\frac{5}{4}V\lt e$. Also $f(e)\ge e$. As $f$ is continuous, there is $v_3$ with $v_2\lt v_3\le e$ and $f(v_3)=e$. So $v_1\lt v_2\lt v_3$ and $f(v_1)=f(v_3)$. For $\tau_\theta=\frac{1}{e}$ and the $\gamma$ of Step 2 there are two linear equilibria, one with $\tau_T=\frac{1}{v_1}$ and one with $\tau_T=\frac{1}{v_3}$. $\blacksquare$

*Figures.* These were computed and are not part of the proof. For $T=3$ the construction gives $\gamma\approx2.04\cdot10^{-5}$ and $\tau_\theta\approx1.15\cdot10^{-9}$. At the end the price is about $2.89$ times as precise as at the start in one equilibrium and about $2.00$ times in the other. For $T=4$, $5$ and $8$ the numbers $\gamma$ and $\tau_\theta$ are a little smaller still, and the two ratios are the same to three digits.

## Part 5. The earlier proof for one set of numbers

This part stands by itself. Lean uses slightly different bounds in the two cases at the end.

#### The conditions
There are two rounds. The precisions $\tau_\theta,\tau_u,\tau_\varepsilon$ are $1$, the aversion to risk is $\rho=\frac{1}{100}$, the share of the insider is $\mu=\frac{1}{2}$, and the market opens in the first round with the chance $\gamma=\frac{1}{100}$.

Let $\alpha_t$ and $a_t$ be the weights that the insider and the small traders give to what they know in round $t$, and let $\lambda_t$ be the effect of an order on the price. Proposition 1 of the article asks for the following. Put $\tau_0=1$, $A_t=\frac{1}{2}\alpha_t+\frac{1}{2}a_t$, $\tau_t=\tau_{t-1}+A_t^2$. Then

$$\lambda_t=\frac{A_t}{\tau_t},\qquad a_t=\frac{100}{1+1/\tau_{t-1}-1/\tau_t}.\qquad(1)$$

Let $c_t=\frac{1}{2}\lambda_ta_t$, $h_1=(1-\lambda_2A_2)\alpha_2$ and $k=(1-\gamma)\frac{1}{2}\lambda_1h_1$. The insider's conditions are

$$\lambda_2\alpha_2=1-c_2,\qquad\lambda_1\alpha_1=(1-c_1)\frac{\gamma-2k}{\gamma-k},\qquad(2)$$

and the second-order conditions are $\lambda_2\gt0$ and $\lambda_1(\gamma-k)\gt0$.

*Theorem.* No numbers satisfy all this.

#### Step 1: signs
Put $x_t=\lambda_tA_t$. By (1), $x_t=1-\tau_{t-1}/\tau_t$, so $0\le x_t\lt1$. The numbers $a_t$ are positive.

As $\lambda_2\gt0$, also $c_2\gt0$. By (2), $x_2=\frac{1-c_2}{2}+c_2=\frac{1+c_2}{2}$. From $x_2\lt1$ we get $c_2\lt1$, so $\alpha_2\gt0$ and $h_1\gt0$.

If $\lambda_1$ were negative, $k$ would be negative, and $\lambda_1(\gamma-k)$ too. It is not zero either. So $\lambda_1\gt0$, and $k$, $c_1$, $x_1$ and $\gamma-k$ are positive.

#### Step 2: the first round
By (2), $2(x_1-c_1)(\gamma-k)=(1-c_1)(\gamma-2k)$. Solved for $k$ this is

$$2(1-x_1)k=\gamma(1+c_1-2x_1).\qquad(3)$$

So $1+c_1-2x_1\gt0$. It also follows that $\gamma-k=\frac{\gamma(1-c_1)}{2(1-x_1)}$, so $c_1\lt1$.

#### Step 3: only two unknowns are left
From (1), $\tau_1=\frac{1}{1-x_1}$ and $\tau_2=\frac{\tau_1}{1-x_2}$, and $\lambda_t^2=x_t/\tau_t$. So

$$c_1=\frac{50\sqrt{x_1(1-x_1)}}{1+x_1},\qquad c_2=\frac{50\sqrt{x_2(1-x_2)(1-x_1)}}{1+x_2(1-x_1)},\qquad\frac{\lambda_1}{\lambda_2}=\sqrt{\frac{x_1}{x_2(1-x_2)}}.$$

As $h_1=(1-x_2)(1-c_2)/\lambda_2$, equation (3) becomes

$$\frac{\sqrt{x_1}(1-x_1)}{1+c_1-2x_1}=\frac{1}{99(1-c_2)}\sqrt{\frac{x_2}{1-x_2}}.\qquad(4)$$

#### Step 4: $x_1$ is close to $0$ or close to $1$
The condition $c_1\lt1$ says $2500x_1(1-x_1)\lt(1+x_1)^2$, that is, $2501x_1^2-2498x_1+1\gt0$. The left side is convex in $x_1$ and negative at $\frac{1}{2000}$ and at $\frac{998}{1000}$. So $x_1\lt\frac{1}{2000}$ or $x_1\gt\frac{998}{1000}$.

#### Step 5: $x_1\lt\frac{1}{2000}$
The left side of (4) is below $\frac{1}{40}$, since $\sqrt{x_1}\lt\frac{1}{44}$ and the denominator is above $\frac{999}{1000}$. If $x_2$ were at most $\frac{99}{100}$, then $x_2(1-x_2)\ge\frac{99}{10000}$, as $x_2\ge\frac{1}{2}$. Then $c_2\gt1$, which is not allowed. So $x_2\gt\frac{99}{100}$. Hence $1-c_2=2(1-x_2)\lt\frac{1}{50}$ and $\sqrt{x_2/(1-x_2)}\gt9$. The right side of (4) is above $\frac{50}{99}\cdot9\gt4$. The two sides are not equal.

#### Step 6: $x_1\gt\frac{998}{1000}$
As $c_1\lt1$, the denominator on the left of (4) is below $2(1-x_1)$, so the left side is above $\frac{\sqrt{x_1}}{2}\gt\frac{2}{5}$. If $x_2$ were at least $\frac{9}{10}$, then $x_2(1-x_2)(1-x_1)\lt\frac{9}{100}\cdot\frac{2}{1000}$ and $c_2\lt\frac{7}{10}$. But $c_2=2x_2-1\ge\frac{8}{10}$. So $x_2\lt\frac{9}{10}$. Hence $1-c_2=2(1-x_2)\gt\frac{1}{5}$ and $\sqrt{x_2/(1-x_2)}\lt3$. The right side of (4) is below $\frac{15}{99}\lt\frac{2}{5}$. The two sides are not equal. $\blacksquare$
