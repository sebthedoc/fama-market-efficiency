# Setting and statement

Fix a trader $`n`$ and a solution of (C65)–(C69), with (C4), (C9),
(C10), (C22), and $`\gamma_P,\gamma_S>0`$, $`\psi_{nn}\le0`$. Write
$`\beta=\alpha_G+\tau`$ (which is also $`\delta_J`$),
$`\gamma=\gamma_S`$, $`y=\psi_{Sn}`$, $`m=\frac{N-2}2`$,
$`\vartheta=\tau_I^{1/2}+\hat a\tau_0^{1/2}`$, $`j=H^J_n`$,
$`\eta=\hat H_n-\hat H_{-n}`$, and $`h=(\hat H_n,\hat H_{-n},j)'`$. The
others use the strategies (C36) with the constants (C60), so trader
$`n`$ trades at the price (C38),
``` math
P=p(D,h)+\lambda S+\kappa_0x,\qquad \lambda=\frac{\gamma_S}{(N-1)\gamma_P}>0,\quad\kappa_0=\frac1{(N-1)\gamma_P}>0,
```
where $`p=\frac D{r+\alpha_D}+\frac{\gamma_H}{\gamma_P}\hat H_{-n}`$ by
(C60), (C62), (C63). The strategies of the others depend on their own
signals and on the price, so nothing trader $`n`$ does changes $`h`$.
With
$`g=\tau_I^{1/2}\bigl(\hat H_n-kj+\frac{N-1}{1+k^2}\hat H_{-n}\bigr)`$,
(C30)–(C34) read
``` math
\begin{equation}
\label{dyn}\begin{aligned}d\hat H_n&=(-\beta\hat H_n+\vartheta g)dt+\hat a\,dB_0+dB_I+k\,dB_J,\\ d\hat H_{-n}&=(-\beta\hat H_{-n}+\vartheta g)dt+\hat a\,dB_0+d\bar B,\end{aligned}\qquad dj=-\beta j\,dt+dB_J,
\end{equation}
```
and $`dD=(-\alpha_DD+\sigma_G\Omega^{1/2}g)dt+\sigma_DdB_0`$, with
independent Brownian motions $`B_0,B_I,B_J`$ and $`\bar B`$ under the
belief $`\mathbb P`$ of trader $`n`$, where $`\bar B`$ has variance rate
$`\frac{1+k^2}{N-1}`$. All processes live on a filtration
$`(\mathcal F_t)`$ with the usual conditions for which these are
Brownian motions.

A *plan* is a pair $`(c,x)`$ of progressively measurable processes with
$`\int_0^t(|c_s|+x_s^2)ds<\infty`$ for all $`t`$. Let
$`\delta=D+\pi_Jj`$ be what a share pays trader $`n`$, so that (C7) is
``` math
dS=x\,dt,\qquad dM=(rM+S\delta-c-Px)\,dt .
```
KOW write the budget rule (A20) for the model of the main text. Its form
here is as follows. Let
$`F_t=\mathbb E_t\int_t^\infty e^{-r(u-t)}\delta_u\,du`$. For every
$`t`$, almost surely,
``` math
\begin{equation}
\label{bud}\liminf_{T\to\infty}\mathbb E_t\bigl[e^{-r(T-t)}(M_T+S_TF_T)\bigr]\ge0 .
\end{equation}
```
Some such rule is needed, as without it a trader borrows for ever. The
payoff is
$`J(c,x)=-\mathbb E\int_0^\infty e^{-\rho s-Ac_s}ds\in[-\infty,0)`$. As
in KOW (C.3), the trader may also see $`\hat H_{-n}`$, which he can
infer from the price; the optimal plan can be carried out by the demand
schedule (C55) without seeing it. To stop trading for ever, with
$`c=rM+S\delta`$, is a plan if $`S=0`$.

The value function is $`V=-\exp(\psi_0-rAM+\Phi)`$ with, by (C39),
(C60),
``` math
\Phi=\tfrac12\psi_{SS}S^2+\psi_{SD}SD+y\,S(\hat H_n+m\hat H_{-n})+\tfrac12\psi_{nn}\eta^2 .
```
Its maximisers in the Bellman equation (C50) are $`(c^*,x^*)`$ with
``` math
\begin{equation}
\label{foc}Ae^{-Ac^*}=V_M=rA|V|,\qquad q^*:=\frac{V_S}{V_M}=p+\lambda S^*+2\kappa_0x^*,\qquad x^*=\gamma(C_L\eta-S^*),\quad C_L=-\frac y{2\psi_{SS}} .
\end{equation}
```
KOW get (C62)–(C69) by equating coefficients in (C50), where (C66) and
(C67) together make the coefficient of $`Sj`$ vanish. So at a solution
$`V`$ solves (C50). (Checked by computer as a polynomial identity at
4,711 solutions, `verify_step.py`.) Note $`\psi_{SS}>0`$, as
$`\gamma_S,\gamma_P>0`$, and $`y<0`$ by (C70).

<div id="t" class="theorem">

**Theorem 1**. *From every starting point, $`(c^*,x^*)`$ satisfies
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>),
has payoff $`V`$, and $`J(c,x)\le V`$ for every plan $`(c,x)`$. So the
strategies (C36), (C60) form an equilibrium with trade. With the first
part, Conjecture 2 holds, where “only if” is for equilibria whose value
function has the form (C39), as KOW assume.*

</div>

# The change of measure and its growth rate

Stars mark the plan $`(c^*,x^*)`$; $`z^*=(S^*,h)`$. Let
$`\zeta_t=e^{-\rho t-Ac^*_t}=re^{-\rho t}|V_t|`$ and
$`Z_t=e^{rt}\zeta_t/\zeta_0`$. By (C50), $`e^{-\rho t}V_t`$ has drift
$`e^{-\rho t-Ac^*_t}=-re^{-\rho t}V_t`$, so $`Z`$ is a local martingale.
Its relative volatility is linear in $`z^*`$ (the derivative of $`\Phi`$
in $`D`$ is $`\psi_{SD}S`$), and $`z^*`$ solves a linear stochastic
equation with constant coefficients. So $`Z`$ is a true martingale (a
Girsanov density with drift of linear growth). Let
$`d\mathbb Q=Z_T\,d\mathbb P`$ on $`\mathcal F_T`$, for every $`T`$.

<div id="grow" class="lemma">

**Lemma 1**. *Under $`\mathbb Q`$,
$`dz^*=\mathcal Az^*dt+\text{(constant)}\,dB^{\mathbb Q}`$, and every
eigenvalue of $`\mathcal A`$ has real part $`<r/2`$. So
$`\mathbb E^{\mathbb Q}\sup_{t\le T}|z^*_t|^2<\infty`$ for all $`T`$ and
$`e^{-rT}\mathbb E^{\mathbb Q}|z^*_T|^2\to0`$. Under $`\mathbb P`$ every
eigenvalue of the drift matrix of $`z^*`$ is negative.*

</div>

<div class="proof">

*Proof.* By
(<a href="#dyn" data-reference-type="ref" data-reference="dyn">[dyn]</a>),
$`d\eta=-\beta\eta\,dt+dB_I+k\,dB_J-d\bar B`$: the terms $`\vartheta g`$
and $`\hat a\,dB_0`$ cancel. The variance rate of $`\eta`$ is
$`(1+k^2)\frac N{N-1}=2p_0`$ with $`p_0=\frac{N(1+k^2)}{2(N-1)}`$. Its
covariance rate with $`D`$ is $`0`$, with $`\hat H_n`$ it is $`1+k^2`$,
and with $`\hat H_{-n}`$ it is $`-\frac{1+k^2}{N-1}`$. The change of
measure adds to each drift the covariance with $`\nabla\Phi`$, where
$`\Phi`$ has the derivatives $`\psi_{SD}S`$ in $`D`$,
$`yS+\psi_{nn}\eta`$ in $`\hat H_n`$ and $`myS-\psi_{nn}\eta`$ in
$`\hat H_{-n}`$. For $`\eta`$ this is
``` math
yS\,(1+k^2)\Bigl(1-\frac m{N-1}\Bigr)+2p_0\psi_{nn}\eta=p_0y\,S+2p_0\psi_{nn}\,\eta .
```
So under $`\mathbb Q`$ the pair $`(S^*,\eta)`$ is a linear system by
itself, with matrix
``` math
\mathcal A_1=\begin{pmatrix}-\gamma&\gamma C_L\\p_0y&-\beta+2p_0\psi_{nn}\end{pmatrix}.
```
Put $`a=\gamma+\frac r2>0`$ and $`b=\beta+\frac r2-2p_0\psi_{nn}`$,
which is positive since $`\psi_{nn}\le0`$. The matrix
$`\mathcal A_1-\frac r2I`$ has trace $`-(a+b)<0`$ and determinant
``` math
ab-\gamma C_Lp_0y=ab+\frac{\gamma p_0y^2}{2\psi_{SS}}>0 .
```
So both its eigenvalues have negative real part.

Next, the drift of $`j`$ under $`\mathbb Q`$ is
$`-\beta j+k(yS^*+\psi_{nn}\eta)`$. Finally
$`g=\tau_I^{1/2}(M_0\hat H_{-n}+\eta-kj)`$ with
$`M_0=1+\frac{N-1}{1+k^2}`$, and $`\vartheta\tau_I^{1/2}M_0=\tau`$ by
(C22), (C4), (C9). So the drift of $`\hat H_{-n}`$ is
$`(-\beta+\tau)\hat H_{-n}=-\alpha_G\hat H_{-n}`$ plus a linear form in
$`(S^*,\eta,j)`$. In the order $`(S^*,\eta),j,\hat H_{-n}`$ the system
is block triangular, with the eigenvalues of $`\mathcal A_1`$,
$`-\beta`$ and $`-\alpha_G`$. Under $`\mathbb P`$ the same computation
without the added terms gives $`-\gamma`$, $`-\beta`$, $`-\beta`$ and
$`-\alpha_G`$. The other claims are standard for linear equations. ◻

</div>

<div id="star" class="lemma">

**Lemma 2**. *$`(c^*,x^*)`$ satisfies
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>)
and $`J(c^*,x^*)=V_0`$.*

</div>

<div class="proof">

*Proof.* $`\mathbb E\zeta_s=\zeta_0e^{-rs}`$, so
$`J(c^*,x^*)=-\int_0^\infty\mathbb E\zeta_sds=-\zeta_0/r=V_0`$. By the
dynamics, $`F=\frac D{r+\alpha_D}+f'h`$ with a constant vector $`f`$. As
$`\psi_{SD}=-\frac{rA}{r+\alpha_D}`$,
``` math
\begin{equation}
\label{logz} rA(M^*_t+S^*_tF_t)=-\log Z_t+(r-\rho)t+O(1+|z^*_t|^2)
\end{equation}
```
with constants that depend on the starting point only. By Lemma
<a href="#grow" data-reference-type="ref" data-reference="grow">1</a>,
$`\mathbb E_t|z^*_T|^2`$ is bounded in $`T`$, so $`\mathbb E_t\log Z_T`$
grows at most linearly, and the limit in
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>)
is $`0`$. ◻

</div>

# What the budget rule gives at a finite date

Let $`(c,x)`$ be a plan with $`J(c,x)>-\infty`$; for others there is
nothing to prove. Put $`c^-=\max(-c,0)`$ and
``` math
Y_t=\mathbb E_t\int_t^\infty e^{-\rho s}(1+e^{-Ac_s})ds,\qquad\text{so that }\mathbb EY_t\to0\ (t\to\infty).
```
$`Y`$ is a martingale minus a continuous increasing process, and we take
right-continuous versions of it and of $`R`$ below.

<div id="fin" class="lemma">

**Lemma 3**. *There are $`\theta\in(0,\lambda/4]`$ and $`K`$, which do
not depend on the plan, with
``` math
\begin{equation}
\label{low} M_t+S_tF_t+\bigl(\tfrac\lambda2-\theta\bigr)S_t^2+K(1+|h_t|^2)+\frac1{rA}\log\bigl(re^{\rho t}Y_t\bigr)\ge0
\end{equation}
```
almost surely for all $`t\ge0`$ at once, hence also at every stopping
time.*

</div>

<div class="proof">

*Proof.* Let $`t<T`$. We have $`dF=(rF-\delta)ds+\sigma_FdB`$ with a
constant vector $`\sigma_F`$, and $`F-p=\ell'h`$ is linear in $`h`$
alone, because the coefficients of $`D`$ agree. So
``` math
e^{-rT}(M+SF)_T=e^{-rt}(M+SF)_t+\int_t^Te^{-rs}\bigl[-c+(\ell'h-\lambda S-\kappa_0x)x\bigr]ds+\int_t^Te^{-rs}S\sigma_FdB .
```
Here
$`-\int_t^Te^{-rs}\lambda Sx\,ds=-\frac\lambda2\bigl[e^{-rs}S^2\bigr]_t^T-\frac{r\lambda}2\int_t^Te^{-rs}S^2ds`$,
and $`(\ell'h)x\le\frac{\kappa_0}2x^2+\frac{|\ell'h|^2}{2\kappa_0}`$.
Choose $`\theta\in(0,\lambda/4]`$ with
$`r\theta+2\theta^2/\kappa_0\le r\lambda/4`$. From
$`r\theta S^2-2\theta Sx\le(r\theta+\frac{2\theta^2}{\kappa_0})S^2+\frac{\kappa_0}2x^2`$,
``` math
-\int_t^Te^{-rs}\Bigl(\frac{\kappa_0}2x^2+\frac{r\lambda}4S^2\Bigr)ds\le\bigl[\theta e^{-rs}S^2\bigr]_t^T .
```
Together, since $`\theta\le\frac\lambda2`$,
``` math
\begin{align*}
e^{-rT}(M+SF)_T\le{}&e^{-rt}\bigl(M+SF+(\tfrac\lambda2-\theta)S^2\bigr)_t+\int_t^Te^{-rs}\Bigl(c^-+\frac{|\ell'h|^2}{2\kappa_0}\Bigr)ds\\&+L_T-\frac{r\lambda}4\int_t^Te^{-rs}S^2ds,\qquad L_T=\int_t^Te^{-rs}S\sigma_FdB .
\end{align*}
```
Let $`U=[L]_T-[L]_t\le|\sigma_F|^2\int_t^Te^{-rs}S^2ds`$ and
$`\varepsilon=\frac{r\lambda}{4|\sigma_F|^2}`$. We claim
$`\mathbb E_t[L_T-\varepsilon U]\le0`$. If $`\mathbb E_tU<\infty`$, then
$`\mathbb E_tL_T=0`$. On $`\{\mathbb E_tU=\infty\}`$ use that
$`\exp(\varepsilon(L-\frac\varepsilon2[L]))`$ is a supermartingale:
$`(L_T-\frac\varepsilon2U)^+`$ has finite conditional mean, so
$`\mathbb E_t[L_T-\varepsilon U]=-\infty`$. So the last two terms drop
out in $`\mathbb E_t`$. As $`h`$ is stable under $`\mathbb P`$,
$`\mathbb E_t\int_t^\infty e^{-r(s-t)}|h_s|^2ds\le K'(1+|h_t|^2)`$. By
the last display below $`R_t<\infty`$, so the right side has a
conditional mean in $`[-\infty,\infty)`$. Take $`\mathbb E_t`$, multiply
by $`e^{rt}`$, let $`T\to\infty`$ and use
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>):
``` math
M_t+S_tF_t+(\tfrac\lambda2-\theta)S_t^2+K''(1+|h_t|^2)+R_t\ge0,\qquad R_t=\mathbb E_t\int_t^\infty e^{-r(s-t)}c^-_sds .
```
By Jensen’s inequality for the probability
$`re^{-r(s-t)}ds\otimes\mathbb P(\cdot|\mathcal F_t)`$, under which
$`s-t`$ has mean $`1/r`$,
``` math
rAR_t\le\log\mathbb E_t\int_t^\infty re^{-r(s-t)}e^{Ac_s^--(\rho-r)(s-t)}ds+\frac{\rho-r}r\le\log\bigl(re^{\rho t}Y_t\bigr)+\frac{\rho-r}r,
```
as $`e^{Ac^-}\le1+e^{-Ac}`$. This is
(<a href="#low" data-reference-type="ref" data-reference="low">[low]</a>)
at a fixed $`t`$. It holds at all rational $`t`$ at once, and by
right-continuity at all $`t`$. ◻

</div>

# Comparison

<div class="proof">

*Proof of Theorem
<a href="#t" data-reference-type="ref" data-reference="t">1</a>.* Let
$`(c,x)`$ be a plan from the same starting point, $`J(c,x)>-\infty`$.
Write $`\Delta S=S-S^*`$ and so on. As $`-e^{-Ac}`$ is concave, and
$`e^{-\rho s-Ac^*_s}=\zeta_0e^{-rs}Z_s`$, for each bounded stopping time
$`\sigma`$
``` math
\begin{equation}
\label{conc}\mathbb E\int_0^\sigma e^{-\rho s}\bigl(e^{-Ac_s^*}-e^{-Ac_s}\bigr)ds\le A\zeta_0\,\mathbb E^{\mathbb Q}\int_0^\sigma e^{-rs}\Delta c_s\,ds .
\end{equation}
```
(The left integrand is integrable, so the right side is well defined in
$`(-\infty,\infty]`$.)

*The drift of $`q^*`$ under $`\mathbb Q`$.* Differentiate (C50) in $`M`$
and in $`S`$ at the maximiser (envelope). If $`\mathcal G`$ is the
generator along $`(c^*,x^*)`$, then $`\mathcal GV_M=(\rho-r)V_M`$ and
$`\mathcal GV_S=\rho V_S-V_M(\delta-\lambda x^*)`$. The density of
$`\mathbb Q`$ is proportional to $`e^{(r-\rho)t}V_M`$. So
$`q^*=V_S/V_M`$ has $`\mathbb Q`$-drift $`rq^*-\delta+\lambda x^*`$, and
a constant volatility $`\nu`$: it is linear in $`(S^*,D,h)`$.

*An identity.* By
(<a href="#foc" data-reference-type="ref" data-reference="foc">[foc]</a>),
$`Px-P^*x^*=q^*\Delta x+\lambda x^*\Delta S+\kappa_0\Delta x^2+\lambda\,\Delta S\,\Delta x`$.
Integrating $`d(e^{-rs}\Delta M)`$, $`d(e^{-rs}q^*\Delta S)`$ and
$`d(\frac\lambda2e^{-rs}\Delta S^2)`$ from $`0`$, where
$`\Delta M=\Delta S=0`$,
``` math
\begin{equation}
\label{id}\int_0^\sigma e^{-rs}\Delta c\,ds=-e^{-r\sigma}\mathcal B_\sigma-\int_0^\sigma e^{-rs}\Bigl(\kappa_0\Delta x^2+\frac{r\lambda}2\Delta S^2\Bigr)ds+\int_0^\sigma e^{-rs}\Delta S\,\nu\,dB^{\mathbb Q},
\end{equation}
```
``` math
\mathcal B=\Delta M+q^*\Delta S+\tfrac\lambda2\Delta S^2 .
```
*A lower bound for $`\mathcal B`$.* By
(<a href="#low" data-reference-type="ref" data-reference="low">[low]</a>),
``` math
\mathcal B\ge\theta S^2+S\bigl(q^*-F-\lambda S^*\bigr)+\tfrac\lambda2S^{*2}-q^*S^*-M^*-K(1+|h|^2)-\tfrac1{rA}\log(re^{\rho t}Y).
```
$`q^*-F`$ is linear in $`z^*`$, since both have the $`D`$-coefficient
$`1/(r+\alpha_D)`$. So the terms with $`S`$ are $`\ge-K_1|z^*|^2`$, and
$`q^*S^*=FS^*+O(|z^*|^2)`$. By
(<a href="#logz" data-reference-type="ref"
data-reference="logz">[logz]</a>),
$`-(M^*+FS^*)=\frac1{rA}\log Z_t+O(1+t+|z^*_t|^2)`$. With a constant
$`K_2`$ that may depend on the starting point,
``` math
\mathcal B_t\ge-K_2(1+t+|z_t^*|^2)-\frac1{rA}\log\frac{Y_t}{Z_t}.
```
Since
$`\log\frac YZ\le\log\bigl(1+e^{rt}\frac YZ\bigr)\le e^{rt}\frac YZ`$,
and $`\mathbb E^{\mathbb Q}[Y_\sigma/Z_\sigma]=\mathbb EY_\sigma`$ for
bounded $`\sigma`$,
``` math
\begin{equation}
\label{bb}-e^{-r\sigma}\mathcal B_\sigma\le\Xi_\sigma:=K_2e^{-r\sigma}(1+\sigma+|z^*_\sigma|^2)+\frac1{rA}\frac{Y_\sigma}{Z_\sigma} .
\end{equation}
```

*Limits.* Fix $`T`$ and let
$`\sigma_i=T\wedge\inf\{t:\int_0^t\Delta S^2ds\ge i\}`$. The stochastic
integral in
(<a href="#id" data-reference-type="ref" data-reference="id">[id]</a>)
up to $`\sigma_i`$ has $`\mathbb Q`$-mean $`0`$. By
(<a href="#conc" data-reference-type="ref"
data-reference="conc">[conc]</a>),
(<a href="#id" data-reference-type="ref" data-reference="id">[id]</a>),
(<a href="#bb" data-reference-type="ref" data-reference="bb">[bb]</a>),
``` math
\mathbb E\int_0^{\sigma_i}e^{-\rho s}\bigl(e^{-Ac^*_s}-e^{-Ac_s}\bigr)ds\le A\zeta_0\,\mathbb E^{\mathbb Q}\Xi_{\sigma_i}.
```
Let $`i\to\infty`$; then $`\sigma_i=T`$ from some $`i`$ on, almost
surely. The left side converges by dominated convergence. On the right,
$`\sup_{t\le T}|z^*_t|^2`$ is $`\mathbb Q`$-integrable, and the
$`\mathbb Q`$-mean of the last term of $`\Xi_{\sigma_i}`$ is
$`\frac1{rA}\mathbb EY_{\sigma_i}`$. The $`Y_{\sigma_i}`$ are dominated
by the conditional expectations $`\mathbb E_{\sigma_i}[Y_0^\circ]`$ of
the integrable variable
$`Y^\circ_0=\int_0^\infty e^{-\rho s}(1+e^{-Ac_s})ds`$, so they are
uniformly integrable. Therefore
``` math
\mathbb E\int_0^Te^{-\rho s}\bigl(e^{-Ac^*_s}-e^{-Ac_s}\bigr)ds\le A\zeta_0\Bigl(K_2e^{-rT}\,\mathbb E^{\mathbb Q}\bigl(1+T+|z^*_T|^2\bigr)+\frac{\mathbb EY_T}{rA}\Bigr).
```
As $`T\to\infty`$ the right side tends to $`0`$, by Lemma
<a href="#grow" data-reference-type="ref" data-reference="grow">1</a>
and $`\mathbb EY_T\to0`$. The left side tends to $`J(c,x)-J(c^*,x^*)`$.
So $`J(c,x)\le J(c^*,x^*)=V_0`$ by Lemma
<a href="#star" data-reference-type="ref" data-reference="star">2</a>.

The starting point was arbitrary, so the plan is best after every
history. By (C60) the strategies clear the market, and by the last claim
of Lemma
<a href="#grow" data-reference-type="ref" data-reference="grow">1</a>
inventories have a stationary law with constant finite variance. Trade
is not zero, as $`C_L>0`$ and $`\eta`$ is not constant. ◻

</div>

# Where $`\psi_{nn}\le0`$ is used, and what is taken from the paper

The sign of $`\psi_{nn}`$ enters only through $`b>0`$ in Lemma
<a href="#grow" data-reference-type="ref" data-reference="grow">1</a>.
At the solutions with $`\psi_{nn}>0`$ of the first part one has
$`p_0\psi_{nn}>\beta+\frac r2`$, so $`b<0`$. In all 3,000 such solutions
computed, the growth rate exceeds $`r/2`$, and the comparison breaks
down there. By step 0 of `PROOF.md` they are not equilibria. The Bellman
equation and the transversality condition (C35) hold at these solutions
too, so the argument of KOW for Theorem 7 does not separate them.
Theorem 7 needs the condition $`\psi_{nn}\le0`$ beside
$`\gamma_P,\gamma_S>0`$.

Taken from the paper and not proved again: the filtering step (C11),
(C30)–(C34), and the reduction of (C50) to (C60)–(C69). Assumed for
“only if”: the form (C39) of the value function.
