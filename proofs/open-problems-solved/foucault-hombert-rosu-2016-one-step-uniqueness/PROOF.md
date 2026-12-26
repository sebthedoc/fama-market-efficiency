# Fast news: each step of the backward calculation has at most one solution

The conjecture is from the Internet Appendix of Thierry Foucault, Johan Hombert and Ioanid Roşu, News Trading and Speed, Journal of Finance 71, 2016, page 9 of the version of 25 March 2015. The file `Main.lean` proves all of the following.

## The equations

Given are $\sigma_v,\sigma_u,\Delta t\gt0$, $\sigma_e\ge0$, $\alpha=\alpha_t\ge0$ and $\Sigma_t$. Unknown are the trading rule $\beta,\gamma$, the variance $\Sigma_{t-1}\ge0$ and $\lambda,\mu,\Lambda$.

*Units.* We replace $\beta\Delta t$ and $\gamma$ by $\frac{\sigma_v}{\sigma_u}$ times their value, $\lambda$ and $\Lambda$ by $\frac{\sigma_u}{\sigma_v}$ times their value, $\alpha$ by $\frac{\sigma_v}{\sigma_u}\alpha$, and the variances by their value divided by $\sigma_v^2\Delta t$. Then $\sigma_v$, $\sigma_u$ and $\Delta t$ are gone from the equations. We write $B$ for $\beta\Delta t$, $g$ for $\gamma$, $S$ for $\Sigma_{t-1}$, $R$ for $\Sigma_t$, $L$ for $\Lambda$ and $p$ for $\mu$, all in these units, and

$$h=g-B,\qquad c=BS+g,\qquad\kappa=\lambda-\alpha L^2.$$

Let first $\sigma_e\gt0$. Put $\varphi=\frac{\sigma_v^2}{\sigma_e^2}$, $f=1+\varphi$ and $d=f(1+SB^2)+g^2$. The equations (IA.4) are

$$\lambda=\frac{c}{1+g^2+SB^2},\qquad L=\frac{fBS+g}{d},\qquad p=\frac{\varphi(1-BSh)}{d},\qquad R=\frac{1+S(h^2+f)}{d}.\tag{1}$$

The first two equations of (IA.6), and their difference, are

$$2B\kappa=1-2\alpha L,\qquad h\kappa=\alpha Lp.\tag{2}$$

The second-order condition (IA.8) is $\kappa\gt0$. The other equations of the step give further constants directly from these.

*Theorem.* For given $\alpha\ge0$ and $R$ there is at most one solution with $S\ge0$ and $\kappa\gt0$.

*The idea.* Two suitable combinations $M$ and $W$ of the unknowns bring the system into two equations. The first is quadratic in $W$ and describes a curve over an interval of values of $M$. Along this curve the second one changes in one direction only. So the two meet at most once.

## Step 1. The case $\alpha=0$

By (2), $h=0$, so $g=B$, and $2B\lambda=1$. Hence $B\gt0$. With (1), $2B^2(1+S)=1+B^2(1+S)$, so $B^2(1+S)=1$. Then

$$\frac{1}{R}=\frac{f(1+SB^2)+B^2}{1+fS}=\frac{f(1+2S)+1}{(1+S)(1+fS)}=\frac{1}{1+S}+\frac{f}{1+fS}.$$

This falls strictly in $S\ge0$. So $R$ determines $S$, and $S$ determines $B$ and all the rest.

## Step 2. Signs, for $\alpha\gt0$

- *$c\gt0$:* $\lambda=\kappa+\alpha L^2\gt0$.
- *$L\gt0$:* if $L=0$, then $h=0$ by (2), and $fBS+g=0$ gives $B=g=0$, against $2B\kappa=1$. If $L\lt0$, then $B\gt0$ by (2), and $g\lt-fBS\le-BS$, against $c\gt0$.
- *$p\gt0$ and $h\gt0$:* by (2), $h$ and $p$ have the same sign. If $h=0$, then $p=\frac{\varphi}{d}\gt0$ by (1), a contradiction. If both are negative, then $BSh\gt1$ by (1), so $B\lt0$ and $g=B+h\lt0$, against $c\gt0$.
- *$g\gt0$:* if $B\ge0$, then $g=B+h\gt0$. If $B\lt0$, then $g\gt-BS\ge0$.

## Step 3. Two unknowns

Put

$$M=\frac{p}{\varphi},\quad W=\frac{1}{2\alpha L},\quad w=W-1,\quad t=1-fM,\quad k=1-2t,\quad s=w+p,\quad u=W-M,\quad a=kW-M,\quad N=Rw+pM.$$

All these are given by $M$ and $W$, as $p=\varphi M$. Since $f-\varphi=1$, we have $u=s+t$.

*Lemma.* For a solution, $M$, $t$, $s$, $u$, $N$, $a$ and $W$ are positive, $\frac{1}{2}\lt fM\lt1$, $R\ge M$, and

$$Na=ptWu,\tag{E}$$

$$\frac{tNW^2}{s}=\frac{1}{4\alpha^2}.\tag{G}$$

*Proof.* We collect some relations.

- By (1), $Md=1-BSh$. So $td=d-f+fBSh=g^2+fBSg$, that is, $t=gL\gt0$.
- By (2), $2B\kappa=2\alpha Lw$. So $\frac{B}{h}=\frac{w}{p}$, and $g=B+h=\frac{hs}{p}$. Hence $s\gt0$ and $u=s+t\gt0$.
- By (1), $d(RB+hM)=B+BS(h^2+f)+h-BSh^2=g+fBS=dL$. So $L=RB+hM$. Times $\frac{p}{h}$ this is $\frac{Lp}{h}=Rw+pM=N$. So $N\gt0$ and
$$h=\frac{pL}{N},\qquad B=\frac{wL}{N},\qquad g=\frac{sL}{N}.\tag{3}$$
- With $t=gL$ we get $L^2=\frac{tN}{s}$. As $L=\frac{1}{2\alpha W}$, this is (G). Also $hg=\frac{pt}{N}$ and $g^2=\frac{st}{N}$.
- By (1), $d(R-M)=S(h^2+f+Bh)=S(hg+f)\ge0$, so $R\ge M$.

*The relation $p=chW$.* By (2), $\alpha=\frac{h\kappa}{Lp}$, and $\kappa=\lambda-\alpha L^2$ gives $\kappa=\frac{\lambda p}{p+hL}$. The first equation of (2) becomes $2B\lambda p+2h\lambda=p+hL$. Let $d_1=1+g^2+SB^2$ and $r=\frac{g}{d_1}$. From (1) one checks $L=\lambda-rp$, which is also printed in (IA.4), and $1=\frac{1}{d_1}+B\lambda+hr$. Together, $p\left(\frac{1}{d_1}-B\lambda\right)=h\lambda$, that is, $p(1-Bc)=hc$. So $p=c(h+Bp)=ch(1+w)=chW$.

*Equation (E).* We have $hBS=1-Md$, so $p=chW=W(1-Md+hg)$, that is

$$Md=1+hg-\frac{p}{W},\qquad hBS=\frac{p}{W}-hg.\tag{4}$$

Further $SB^2=\frac{B}{h}\cdot hBS=\frac{w}{p}\left(\frac{p}{W}-hg\right)$. We put this into $Md=fM(1+SB^2)+Mg^2$, use $fM=1-t$ and the values of $hg$ and $g^2$, and multiply by $NW$:

$$tW\left(N+p+(1-t)w-Ms\right)=N\left(p+(1-t)w\right).$$

As $p+(1-t)w=s-tw$, this says $N(s-tw-tW)=tW\left(s(1-M)-tw\right)$. On the left, $s-tw-tW=s+t-2tW=u-2tW=a$. On the right, $1-M=u-w$, so $s(1-M)-tw=su-w(s+t)=u(s-w)=up$. This is (E).

The right side of (E) is positive, so $a\gt0$. Then $kW\gt M\gt0$, so $k\gt0$, $t\lt\frac{1}{2}$ and $fM\gt\frac{1}{2}$. $\square$

*M and W determine the solution.* They give $L=\frac{1}{2\alpha W}$, $N$ and, by (3), $h$, $B$ and $g$. If $B\ne0$, then (4) gives $S$. If $B=0$, then $d=f+g^2$, and the last equation of (1) gives $S$. So it is enough to show that (E) and (G) have at most one common solution $(M,W)$ with the properties of the lemma. Call such a pair with (E), but not necessarily (G), a *point of the curve*. At each point of the curve $s\gt0$ holds by itself: $Rw\gt-pM\ge-pR$ gives $w\gt-p$.

## Step 4. The curve is a graph over an interval

For fixed $M$, $Na-ptWu$ is a quadratic function of $W$ with the leading coefficient $A=Rk-pt$.

*$A\gt0$ on the curve.* As $pM\lt M\le R$ (since $p\lt fM\lt1$), we have $N\lt RW$. Also $a=kW-M\lt ku$. So (E) gives $ptWu\lt RW\cdot ku$ and $pt\lt Rk$.

*$A$ increases in $M$* as long as $fM\gt\frac{1}{2}$: $k=2fM-1$ increases, and $pt=\varphi M(1-fM)$ decreases.

Let $M_1\le M_2$ belong to two points of the curve. For every $M$ between them $\frac{1}{2}\lt fM\lt1$, $M\le R$ and $A\gt0$. The conditions $a\gt0$ and $N\gt0$ say that $W$ is greater than $W_0=\max\left(\frac{M}{k},1-\frac{pM}{R}\right)$. As $\frac{M}{k}\gt M$, they imply $u\gt0$ and $W\gt0$. At $W=W_0$ we have $Na=0$ and $ptWu\gt0$, so the quadratic function is negative. As $A\gt0$, it has exactly one zero $W(M)\gt W_0$, and its derivative there is positive. So over $[M_1,M_2]$ the curve is the graph of one differentiable function $W(M)$. In particular, two points with the same $M$ are the same.

## Step 5. Along the curve (G) changes in one direction

Let $\mathcal{F}=\ln\frac{Na}{ptWu}$ and $\mathcal{G}=\ln\frac{tNW^2}{s}$. On the curve $\mathcal{F}=0$. Put

$$x=fM=1-t,\quad X=\frac{x}{t},\quad P=\frac{p}{s},\quad q=\frac{pM}{N},\quad y=\frac{R}{N}.$$

With $M\frac{\partial t}{\partial M}=-x$ and $M\frac{\partial a}{\partial M}=2xW-M=a+W$ one finds

$$\mathcal{F}_M=2q+\frac{W}{a}+X+\frac{M}{u},\qquad\mathcal{F}_W=y+\frac{k}{a}-\frac{1}{W}-\frac{1}{u},$$

$$\mathcal{G}_M=2q-X-P,\qquad\mathcal{G}_W=y+\frac{2}{W}-\frac{1}{s},$$

where the index $W$ means the derivative and the index $M$ means $M$ times the derivative. Since $N\le R(w+p)=Rs$, we have $y\ge\frac{1}{s}$. Also $\frac{1}{s}\gt\frac{1}{u}$ and $\frac{k}{a}\gt\frac{1}{W}$. So $\mathcal{F}_W\gt0$. Along the curve

$$M\frac{d\mathcal{G}}{dM}=\mathcal{G}_M-\mathcal{G}_W\frac{\mathcal{F}_M}{\mathcal{F}_W}=-\frac{D}{\mathcal{F}_W},\qquad D=\mathcal{G}_W\mathcal{F}_M-\mathcal{G}_M\mathcal{F}_W.$$

*Claim: $D\gt0$.* Put $v=-w=1-W$ and

$$Y=y-\frac{1}{s}\ge0,\qquad Z=\frac{1}{s}-\frac{1}{u}+\frac{k}{a}-\frac{1}{W}\gt0,\qquad Q=\frac{W}{a}+X+\frac{M}{u}\gt0.$$

From $N=Rw+pM$ we get $q=1+vy$, and $P=1+\frac{v}{s}$. So $q=P+vY$. Therefore

$$D=\left(Y+\frac{2}{W}\right)(2q+Q)-(2q-X-P)(Y+Z)=\left(Y+\frac{2}{W}\right)Q+(X+P)Y+(X-P)Z+\frac{4q}{W}-2vYZ.\tag{5}$$

*If $v\le0$:* then $w\ge0$ and $P\le1$, while $X\gt1$ because $t\lt\frac{1}{2}$. No term in (5) is negative and the first is positive.

*If $v\gt0$:* then $0\lt v\lt1$, and $v\lt p$ because $s=p-v\gt0$. By (E), $q=\frac{Ma}{tWu}$. As $q\ge P$ and $M\lt kW$,

$$ptu=Pstu\le\frac{sMa}{W}\lt kas,\tag{6}$$

and with $a\lt ku$ this gives $pt\lt k^2s$. So $P\lt\frac{k^2}{t}\lt\frac{1-t}{t}=X$, because $k^2\lt k=1-2t$. It is left to show that the factor of $Y$ in (5) is positive:

$$Q+X+P-2vZ\gt2X-\frac{v}{s}-\frac{2vk}{a}\gt0.$$

The first inequality uses $P=1+\frac{v}{s}$ and leaves out positive terms. For the second we bound two terms.

- By (6) and $v\lt p$, $vtu\lt kas$. So $\frac{2vkt}{a}\lt\frac{2k^2s}{u}$.
- As $\frac{t}{s}=\frac{t}{u}\left(1+\frac{t}{s}\right)$ and $\frac{vt}{s}\lt\frac{pt}{s}\lt k^2$, we have $\frac{vt}{s}\lt\frac{t}{u}(v+k^2)$. We claim that this is at most $2(x-k^2)+\frac{2k^2t}{u}$, that is, $\frac{t}{u}(v-k^2)\le2(x-k^2)$. For $v\le k^2$ this holds since $x\gt k^2$. For $v\gt k^2$ the left side is at most $1-k^2$, and $2(x-k^2)=1+k-2k^2\ge1-k^2$.

The two bounds add up to $2x-2k^2+\frac{2k^2(t+s)}{u}=2x$. So $\frac{v}{s}+\frac{2vk}{a}\lt\frac{2x}{t}=2X$. This proves the claim.

*End of the proof for $\sigma_e\gt0$.* Along the curve $\mathcal{G}$ falls strictly in $M$. So it takes the value $\ln\frac{1}{4\alpha^2}$ at most once, and (E) and (G) have at most one common solution. $\blacksquare$

## Step 6. Dealers who see the news without error

Let $\sigma_e=0$, in the same units. Put $d=1+SB^2$. Then (IA.4) reads

$$\lambda=\frac{BS+g}{d+g^2},\qquad L=\frac{BS}{d},\qquad p=\frac{1-BSh}{d},\qquad R=\frac{S}{d},$$

and (2) is unchanged. So $R\ge0$, and $R=0$ only if $S=0$.

*If $R=0$:* then $S=L=0$, $p=1$, and by (2) $h=0$ and $2B\lambda=1$. So $g=B$ and $B^2=1$, with $B\gt0$. This is one solution.

*If $\alpha=0$ and $R\gt0$:* as in step 1, $g=B\gt0$ and $B^2(1+S)=1$. Then $\frac{1}{R}=\frac{1}{S}+\frac{1}{1+S}$, which falls strictly in $S$.

*If $\alpha\gt0$ and $R\gt0$:* then $S\gt0$, and $L$ has the sign of $B$. If $B\le0$, then $2B\kappa=1-2\alpha L\gt0$, a contradiction. So $B,L\gt0$ and $2\alpha L\lt1$. If $h\le0$, then $p\gt0$ and $h\kappa=\alpha Lp\gt0$, a contradiction. So $h$, $p$ and $g$ are positive. Let $W=\frac{1}{2\alpha L}\gt1$, $w=W-1$, $t=1-p$, $s=w+p$ and $k=1-2t=2p-1$. As before $\frac{B}{h}=\frac{w}{p}$ and $g=\frac{Bs}{w}$. Further $L=BR$ and $t=\frac{BSg}{d}=gL$. So $t\gt0$ and

$$B^2=\frac{tw}{Rs}.\tag{7}$$

From $S=Rd$ we get $\frac{1}{d}=1-RB^2=\frac{s-tw}{s}=\frac{pW}{s}$. By (2), $\kappa=\frac{w}{2BW}$, and $\alpha L^2=\frac{L}{2W}$, so $2WB\lambda=w+RB^2$. In the formula for $\lambda$ we use $B^2S=d-1=\frac{wt}{pW}$, $Bg=\frac{t}{R}$ and $g^2=\frac{ts}{Rw}$. With $w+RB^2=\frac{w(s+t)}{s}=\frac{wW}{s}$ this becomes

$$\frac{2wt}{p}+\frac{2Wt}{R}=\frac{w}{p}+\frac{Wt}{R},\qquad\text{that is,}\qquad Rwk=ptW.$$

So $k\gt0$ and $p\gt\frac{1}{2}$, and with $W=w+1$

$$w=\frac{pt}{Rk-pt},\qquad Rk\gt pt.$$

For $p\gt\frac{1}{2}$ the product $pt=p(1-p)$ falls as $p$ rises, and $k$ rises. So $w$ falls strictly as $p$ rises. Finally $\frac{1}{4\alpha^2}=L^2W^2=B^2R^2W^2$, and (7) gives

$$\frac{1}{4\alpha^2}=RtW^2\frac{w}{w+p}.$$

As $p$ rises, $t$, $W$ and $\frac{w}{w+p}$ all fall. So there is at most one $p$, and $p$ determines $w$, $B$, $g$, $d$ and $S$. $\blacksquare$

## Step 7. The whole path

By (IA.6), $\alpha_{t-1}=B(1-\lambda B)+\alpha(1-LB)^2$ in our units. With $2B\kappa=1-2\alpha L$ this is $\alpha+\kappa B^2\ge\alpha$. Since $\alpha_T=0$, all $\alpha_t$ are at least $0$. So the theorem applies to every step. A given $\Sigma_T$ determines the last step, with it $\alpha_{T-1}$, $\Sigma_{T-1}$ and the other constants, and so on back to the first round. Hence there is at most one path. $\blacksquare$

## Why the variance must be nonnegative

Let all of $\sigma_v,\sigma_u,\sigma_e,\Delta t$ be $1$, $\alpha=0$ and $R=\frac{28}{15}$. By step 1, $\frac{15}{28}=\frac{1}{1+S}+\frac{2}{1+2S}$. This has the solutions $S=3$ and $S=-\frac{23}{30}$. For $S=3$ we get $B=g=\frac{1}{2}$, $\lambda=1$, $p=\frac{4}{15}$ and $L=\frac{14}{15}$. For $S=-\frac{23}{30}$ we get $B=g=\sqrt{\frac{30}{7}}$, $\lambda=\frac{7}{60}B\approx0.24$, $p=-\frac{7}{2}$ and $L=\frac{28}{15}B\approx3.86$. This also satisfies the equations and $\kappa\gt0$, but $S$ is not a variance.
