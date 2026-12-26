# Setting and statement

Fix a trader $`n`$ and a solution of (A57)–(A62) with
$`\gamma_P,\gamma_S>0`$ and $`Q\le0`$. The other traders use the linear
strategies (30) with the constants (A48). Then trader $`n`$ trades at
the price (32),
``` math
P=p(D,h)+\lambda S+\kappa_0x,\qquad \lambda=\frac{\gamma_S}{(N-1)\gamma_P}>0,\quad\kappa_0=\frac1{(N-1)\gamma_P}>0,
```
where $`h=(\hat H_n,\hat H_{-n})'`$ and $`p`$ is linear with
$`D`$-coefficient $`1/(r+\alpha_D)`$. All processes live on a filtration
$`(\mathcal F_t)`$ with the usual conditions, in which the innovations
of $`D`$ and $`h`$ are Brownian motions $`B`$ under the belief
$`\mathbb P`$ of trader $`n`$. A *plan* is a pair $`(c,x)`$ of
progressively measurable processes with
$`\int_0^t(|c_s|+x_s^2)ds<\infty`$ for all $`t`$, together with
``` math
dS=x\,dt,\qquad dM=(rM+SD-c-Px)\,dt,
```
which satisfies (A20): with
$`F_t=\mathbb E_t\int_t^\infty e^{-r(u-t)}D_u\,du`$, for every $`t`$
almost surely
``` math
\begin{equation}
\label{bud}\liminf_{T\to\infty}\mathbb E_t\bigl[e^{-r(T-t)}(M_T+S_TF_T)\bigr]\ge0 .
\end{equation}
```
The payoff is
$`J(c,x)=-\mathbb E\int_0^\infty e^{-\rho s-Ac_s}ds\in[-\infty,0)`$.
This is KOW’s problem (A17)–(A20), with the wider information of their
“less constrained problem” (p. 644), in which the trader also sees
$`\hat H_{-n}`$. Along the path this is no more than he knows: he sees
the price, $`S`$ and $`x`$, and these give $`\hat H_{-n}`$. So (A20) is
conditioned on the same information in both problems. Their optimal plan
can be carried out by a demand schedule without seeing it (p. 647).
Stopping to trade for ever, with $`c=rM+\text{const}`$, is a plan.

The value function is $`V=-\exp(\psi_0-rAM+\Phi)`$ with $`\Phi`$ the
quadratic form of (A37) in $`(S,D,h)`$. The plan $`(c^*,x^*)`$ maximises
the Bellman equation (A38):
``` math
\begin{equation}
\label{foc}Ae^{-Ac^*}=V_M=rA|V|,\qquad q^*:=\frac{V_S}{V_M}=p+\lambda S^*+2\kappa_0x^* .
\end{equation}
```
KOW derive (A57)–(A62) by equating coefficients in (A38), so at a
solution, with (A48), (A53)–(A55), $`V`$ solves (A38) with these
maximisers. By (A41), (A48),
$`x^*=\gamma_S\bigl(C_L(\hat H_n-\hat H_{-n})-S^*\bigr)`$.

<div id="t" class="theorem">

**Theorem 1**. *From every starting point, $`(c^*,x^*)`$ satisfies
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>),
has payoff $`V`$, and $`J(c,x)\le V`$ for every plan $`(c,x)`$. Hence
the symmetric linear strategies form an equilibrium, and with the first
part and Lemma 1 there, Conjecture 1 holds, where “only if” is for
equilibria whose value function is twice continuously differentiable and
solves the Bellman equation (A38) of KOW. (Section
<a href="#form" data-reference-type="ref" data-reference="form">5</a>
shows that such a value function has the form (A37), which KOW assume.)*

</div>

# The change of measure and its growth rate

Stars mark the plan $`(c^*,x^*)`$; $`z^*=(S^*,h)`$. Let
$`\zeta_t=e^{-\rho t-Ac^*_t}=re^{-\rho t}|V_t|`$ and
$`Z_t=e^{rt}\zeta_t/\zeta_0`$. By (A38), $`e^{-\rho t}V_t`$ has drift
$`e^{-\rho t-Ac_t^*}=-re^{-\rho t}V_t`$, so $`Z`$ is a local martingale.
Its relative volatility is linear in $`z^*`$ (the derivative of $`\Phi`$
in $`D`$ is $`\psi_{SD}S`$), and $`z^*`$ solves a linear stochastic
equation with constant coefficients. So $`Z`$ is a true martingale (a
Girsanov density with drift of linear growth). Let
$`d\mathbb Q=Z_T\,d\mathbb P`$ on $`\mathcal F_T`$, for every $`T`$.

<div id="grow" class="lemma">

**Lemma 1**. *Under $`\mathbb Q`$,
$`dz^*=\mathcal A z^*dt+\text{(constant)}\,dB^{\mathbb Q}`$, and every
eigenvalue of $`\mathcal A`$ has real part $`<r/2`$. So
$`\mathbb E^{\mathbb Q}\sup_{t\le T}|z^*_t|^2<\infty`$ for all $`T`$ and
$`e^{-rT}\mathbb E^{\mathbb Q}|z^*_T|^2\to0`$.*

</div>

<div class="proof">

*Proof.* Under $`\mathbb P`$, $`h`$ has drift $`(-\beta I+\theta w')h`$,
covariance rate $`W`$, and covariance rate $`\hat a\sigma_D\mathbf 1`$
with $`D`$. With $`\ell=c\,\sigma_D`$ in the notation of the first part,
$`(\psi_{Sn},\psi_{Sx})'=\ell yu`$ and $`\psi_{SD}\sigma_D=-\ell`$. The
change of measure adds covariance times gradient of $`\Phi`$, so under
$`\mathbb Q`$ the drift of $`h`$ is
``` math
(-\beta I+\theta w'+WQ)h+\ell(yWu-\hat a\mathbf 1)S^*=(WX-\beta I)h+\ell(yWu-\hat a\mathbf 1)S^* .
```
The drift of $`S^*`$ is $`-\gamma S^*-\frac{\gamma y}{2s\ell}v'h`$,
since $`C_L=-\psi_{Sn}/(2\psi_{SS})=-y/(2s\ell)`$. In the coordinates
$`W^{-1/2}h`$, and as $`C=\beta+\frac r2`$,
$`W^{1/2}XW^{1/2}=C-\Sigma`$,
``` math
\mathcal A-\tfrac r2I\ \cong\ \begin{pmatrix}-(\gamma+\frac r2)&-\frac{\gamma y}{2s\ell}\hat v'\\ \ell\pi&-\Sigma\end{pmatrix},\qquad \pi=y\hat u-\hat a\hat o.
```
Its characteristic polynomial is
$`(\mu+g)\chi(\mu)+\frac{\gamma y}{2s}\hat v'(\mu+T-\Sigma)\pi`$, with
$`g=\gamma+\frac r2`$, $`\chi(\mu)=\mu^2+T\mu+d`$,
$`T=\operatorname{tr}\Sigma`$, $`d=\det\Sigma`$, because
$`\chi(\mu)(\mu+\Sigma)^{-1}=\mu+T-\Sigma`$ in dimension two. Now
$`\hat v'\hat o=0`$, $`\hat v'\hat u=E`$ and $`\hat v'\hat v=2E`$, so
$`\hat v'\pi=yE`$. By the second equation of (5) of the first part,
``` math
\Sigma\pi=-\hat a(C-\Sigma)\hat o-\tfrac r2y\hat u-\gamma y\hat v-\hat a\Sigma\hat o=-\hat aC\hat o-\tfrac r2y\hat u-\gamma y\hat v,\qquad \hat v'\Sigma\pi=-yE\bigl(\tfrac r2+2\gamma\bigr).
```
With $`\gamma/s=k`$ and $`\kappa=\frac12ky^2`$ the characteristic
polynomial is
``` math
(\mu+g)(\mu^2+T\mu+d)+\kappa E\bigl(\mu+T+\tfrac r2+2\gamma\bigr).
```
Write it as $`\mu^3+a_2\mu^2+a_1\mu+a_0`$. Since $`Q\le0`$, $`\Sigma`$
is the positive root, so $`T,d>0`$ and all $`a_i>0`$. Further
``` math
a_2a_1-a_0=Td+gT^2+g^2T-\kappa E\gamma>0,
```
because $`T^2=2C^2-\omega\tau+2\kappa E+2d>2\kappa E`$ and $`g>\gamma`$.
By the Routh–Hurwitz criterion all roots have negative real part. The
remaining claims are standard for linear equations. ◻

</div>

<div id="star" class="lemma">

**Lemma 2**. *$`(c^*,x^*)`$ satisfies
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>)
and $`J(c^*,x^*)=V_0`$.*

</div>

<div class="proof">

*Proof.* $`\mathbb E\zeta_s=\zeta_0e^{-rs}`$, so
$`J(c^*,x^*)=-\int_0^\infty\mathbb E\zeta_sds=-\zeta_0/r=V_0`$. Write
$`F=\frac D{r+\alpha_D}+f'h`$. As $`\psi_{SD}=-rA/(r+\alpha_D)`$, the
terms in $`D`$ of $`\log|V|`$ are $`-rA\frac{S^*D}{r+\alpha_D}`$, and
``` math
\begin{equation}
\label{logz} rA(M^*_t+S^*_tF_t)=-\log Z_t+(r-\rho)t+O(1+|z^*_t|^2)
\end{equation}
```
with constants that depend on the starting point only. Under
$`\mathbb P`$ the matrix of $`h`$ is $`-\beta I+\theta w'`$ with
eigenvalues $`-\beta`$ and $`-\beta+\tau=-\alpha_G`$, and $`S^*`$
returns at rate $`\gamma>0`$, so $`\mathbb E_t|z^*_T|^2`$ is bounded in
$`T`$ and $`\mathbb E_t\log Z_T`$ grows at most linearly. So the limit
in
(<a href="#bud" data-reference-type="ref" data-reference="bud">[bud]</a>)
is $`0`$. ◻

</div>

# What the budget rule gives at a finite date

Let $`(c,x)`$ be a plan with $`J(c,x)>-\infty`$; for others there is
nothing to prove. Put $`c^-=\max(-c,0)`$ and
``` math
Y_t=\mathbb E_t\int_t^\infty e^{-\rho s}(1+e^{-Ac_s})ds,\qquad\text{so that } \mathbb EY_t\to0\ (t\to\infty).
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

*Proof.* Let $`t<T`$. As $`dF=(rF-D)ds+\sigma_FdB`$ with a constant
vector $`\sigma_F`$, and $`F-p=\ell_h'h`$ is linear in $`h`$ alone (the
coefficients of $`D`$ agree),
``` math
e^{-rT}(M+SF)_T=e^{-rt}(M+SF)_t+\int_t^Te^{-rs}\bigl[-c+(\ell_h'h-\lambda S-\kappa_0x)x\bigr]ds+\int_t^Te^{-rs}S\sigma_FdB .
```
Here
$`-\int_t^Te^{-rs}\lambda Sx\,ds=-\frac\lambda2\bigl[e^{-rs}S^2\bigr]_t^T-\frac{r\lambda}2\int_t^Te^{-rs}S^2ds`$,
and
$`(\ell_h'h)x\le\frac{\kappa_0}2x^2+\frac{|\ell_h'h|^2}{2\kappa_0}`$.
Choose $`\theta\in(0,\lambda/4]`$ with
$`r\theta+2\theta^2/\kappa_0\le r\lambda/4`$. From
$`r\theta S^2-2\theta Sx\le(r\theta+\frac{2\theta^2}{\kappa_0})S^2+\frac{\kappa_0}2x^2`$,
``` math
-\int_t^Te^{-rs}\Bigl(\frac{\kappa_0}2x^2+\frac{r\lambda}4S^2\Bigr)ds\le\bigl[\theta e^{-rs}S^2\bigr]_t^T .
```
Together, since $`\theta\le\frac\lambda2`$,
``` math
\begin{align*}
e^{-rT}(M+SF)_T\le{}&e^{-rt}\bigl(M+SF+(\tfrac\lambda2-\theta)S^2\bigr)_t+\int_t^Te^{-rs}\Bigl(c^-+\frac{|\ell_h'h|^2}{2\kappa_0}\Bigr)ds\\&+L_T-\frac{r\lambda}4\int_t^Te^{-rs}S^2ds,\qquad L_T=\int_t^Te^{-rs}S\sigma_FdB .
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
Write $`\delta S=S-S^*`$ and so on. As $`-e^{-Ac}`$ is concave, and
$`e^{-\rho s-Ac^*_s}=\zeta_0e^{-rs}Z_s`$, for each bounded stopping time
$`\sigma`$
``` math
\begin{equation}
\label{conc}\mathbb E\int_0^\sigma e^{-\rho s}\bigl(e^{-Ac_s^*}-e^{-Ac_s}\bigr)ds\le A\zeta_0\,\mathbb E^{\mathbb Q}\int_0^\sigma e^{-rs}\delta c_s\,ds .
\end{equation}
```
(The left integrand is integrable, so the right side is well defined in
$`(-\infty,\infty]`$.)

*The drift of $`q^*`$ under $`\mathbb Q`$.* Differentiate (A38) in $`M`$
and in $`S`$ at the maximiser (envelope). If $`\mathcal G`$ is the
generator along $`(c^*,x^*)`$, then $`\mathcal GV_M=(\rho-r)V_M`$ and
$`\mathcal GV_S=\rho V_S-V_M(D-\lambda x^*)`$. The density of
$`\mathbb Q`$ is proportional to $`e^{(r-\rho)t}V_M`$. So
$`q^*=V_S/V_M`$ has $`\mathbb Q`$-drift $`rq^*-D+\lambda x^*`$, and a
constant volatility $`\nu`$: it is linear in $`(S^*,D,h)`$.

*An identity.* By
(<a href="#foc" data-reference-type="ref" data-reference="foc">[foc]</a>),
$`Px-P^*x^*=q^*\delta x+\lambda x^*\delta S+\kappa_0\delta x^2+\lambda\,\delta S\,\delta x`$.
Integrating $`d(e^{-rs}\delta M)`$, $`d(e^{-rs}q^*\delta S)`$ and
$`d(\frac\lambda2e^{-rs}\delta S^2)`$ from $`0`$, where
$`\delta M=\delta S=0`$,
``` math
\begin{equation}
\label{id}\int_0^\sigma e^{-rs}\delta c\,ds=-e^{-r\sigma}\mathcal B_\sigma-\int_0^\sigma e^{-rs}\Bigl(\kappa_0\delta x^2+\frac{r\lambda}2\delta S^2\Bigr)ds+\int_0^\sigma e^{-rs}\delta S\,\nu\,dB^{\mathbb Q},
\end{equation}
```
``` math
\mathcal B=\delta M+q^*\delta S+\tfrac\lambda2\delta S^2 .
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
$`-(M^*+F S^*)=\frac1{rA}\log Z_t+O(1+t+|z^*_t|^2)`$. With a constant
$`K_2`$ that may depend on the starting point,
``` math
\mathcal B_t\ge-K_2(1+t+|z_t^*|^2)-\frac1{rA}\log\frac{Y_t}{Z_t}.
```
Since
$`\log\frac{Y}{Z}\le\log\bigl(1+e^{rt}\frac YZ\bigr)\le e^{rt}\frac YZ`$,
and $`\mathbb E^{\mathbb Q}[Y_\sigma/Z_\sigma]=\mathbb EY_\sigma`$ for
bounded $`\sigma`$,
``` math
\begin{equation}
\label{bb}-e^{-r\sigma}\mathcal B_\sigma\le\Xi_\sigma:=K_2e^{-r\sigma}(1+\sigma+|z^*_\sigma|^2)+\frac1{rA}\frac{Y_\sigma}{Z_\sigma} .
\end{equation}
```

*Limits.* Fix $`T`$ and let
$`\sigma_j=T\wedge\inf\{t:\int_0^t\delta S^2ds\ge j\}`$. The stochastic
integral in
(<a href="#id" data-reference-type="ref" data-reference="id">[id]</a>)
up to $`\sigma_j`$ has $`\mathbb Q`$-mean $`0`$. By
(<a href="#conc" data-reference-type="ref"
data-reference="conc">[conc]</a>),
(<a href="#id" data-reference-type="ref" data-reference="id">[id]</a>),
(<a href="#bb" data-reference-type="ref" data-reference="bb">[bb]</a>),
``` math
\mathbb E\int_0^{\sigma_j}e^{-\rho s}\bigl(e^{-Ac^*_s}-e^{-Ac_s}\bigr)ds\le A\zeta_0\,\mathbb E^{\mathbb Q}\Xi_{\sigma_j}.
```
Let $`j\to\infty`$; then $`\sigma_j=T`$ from some $`j`$ on, almost
surely. The left side converges by dominated convergence. On the right,
$`\sup_{t\le T}|z^*_t|^2`$ is $`\mathbb Q`$-integrable, and the
$`\mathbb Q`$-mean of the last term of $`\Xi_{\sigma_j}`$ is
$`\frac1{rA}\mathbb EY_{\sigma_j}`$. The $`Y_{\sigma_j}`$ are dominated
by the conditional expectations $`\mathbb E_{\sigma_j}[Y_0^\circ]`$ of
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
history. By (A48) the strategies clear the market, and since
$`\gamma>0`$ and $`h`$ is stable under $`\mathbb P`$, inventories have a
stationary law with constant finite variance. Trade is not zero as
$`C_L>0`$. This is an equilibrium in the sense of KOW, Section 3.3, with
positive trading volume. ◻

</div>

# The form of the value function

KOW begin with the conjecture that the value function has the form (A37)
(p. 644). We show that the Bellman equation leaves no other form.

<div class="theorem">

**Theorem 2**. *Take an equilibrium in linear strategies (30) with
positive trading volume, $`\gamma_P,\gamma_S>0`$, and let the value
function $`V`$ of a trader be $`C^2`$ and solve (A38), with the plan of
the equilibrium as maximiser. Then $`V`$ has the form (A37).*

</div>

<div class="proof">

*Proof.* *The weight of the dividend.* Let
$`\kappa_D=\gamma_D/\gamma_P`$ be the weight of $`D`$ in the price and
$`\eta=1-(r+\alpha_D)\kappa_D`$. We show $`\eta=0`$. Start at $`S=0`$
and signals $`0`$. In (30) with market clearing, $`D`$ drops out of
$`x^*`$, so the law of $`(S^*,x^*)`$ does not depend on $`D_0`$, and
$`\mathbb ES^*_t=\mathbb Ex^*_t=0`$. Hence
$`\mathbb E\int_0^\infty e^{-rt}(S^*_tD_t-P_tx^*_t)\,dt`$ does not
depend on $`D_0`$. By the budget rule and Jensen’s inequality,
$`V\le-C\exp(-rA(M+C'))`$ with $`C>0`$ and $`C'`$ free of $`D_0`$. Now
let the trader buy at the constant rate $`n`$ on $`[0,1]`$ and hold for
ever. Let
$`\Gamma_t=\mathbb E_t\int_t^{\max(t,1)}e^{-r(s-t)}(F_s-P_s)n\,ds`$ be
the gain still to come, and let him consume $`r(M+SF+\Gamma)-kn^2`$ with
a constant $`k`$. Then $`M+SF+\Gamma`$ has drift $`kn^2`$ and a
volatility of order $`n`$, so for $`k`$ large the payoff is finite and
the budget rule holds. The dividend and the price together give him
$`\eta\,D_0\,n\,(1-e^{-(r+\alpha_D)})/(r+\alpha_D)^2`$ in present value.
Price impact and Gaussian risk cost at most $`C''(1+n^2)`$. So his
payoff is at least $`-C\exp(-rA(M+\eta\,a\,D_0n-C''(1+n^2)))`$ with
$`a>0`$. (The constants may differ from line to line.) For $`\eta\ne0`$
take $`n=\varepsilon\eta D_0`$ with $`\varepsilon`$ small. The gain
grows like $`D_0^2`$, so for large $`|D_0|`$ this plan beats $`V`$,
which is impossible. So $`\kappa_D=1/(r+\alpha_D)`$.

*Money and dividends.* If $`(c,x)`$ is a plan from $`M`$, then
$`(c+r\delta,x)`$ is a plan from $`M+\delta`$. So
$`V(M+\delta,\cdot)=e^{-rA\delta}V(M,\cdot)`$. If $`D_0`$ is raised by
$`\delta`$, then $`D_t`$ rises by $`\delta e^{-\alpha_Dt}`$, and the
same $`(c,x)`$ with $`M_t`$ lowered by
$`\delta e^{-\alpha_Dt}S_t/(r+\alpha_D)`$ solves the equations and
leaves $`M+SF`$ as it was. So
``` math
V=-\exp\Bigl(-rA\bigl(M+\tfrac{SD}{r+\alpha_D}\bigr)+G(S,h)\Bigr).
```
*Holdings.* The maximiser in (A38) satisfies
$`V_S/V_M=p+\lambda S+2\kappa_0x`$, and here $`x`$ is the strategy (30),
linear in $`(S,h)`$ ($`D`$ drops out by market clearing). So $`G_S`$ is
linear in $`(S,h)`$, and with (A48)
$`G=\frac12\psi_{SS}S^2+\ell y\,S\,u'h+U(h)`$, which defines
$`\psi_{SS}`$ and $`y`$. As $`\hat H_n`$ enters the strategy with a
constant that is a multiple of $`y`$, positive volume means $`y\ne0`$.

*Signals.* Put this into (A38), divide by $`V`$, and collect powers of
$`S`$. The terms in $`S`$ and those without $`S`$ give
``` math
\begin{align}
b'\nabla U&=l'h,\qquad b=\ell(yWu-\hat a\mathbf 1),\quad l=\ell\bigl\{y[(r+\beta)u+\gamma v]-(yP-t_0)w\bigr\},\label{b1}\\
rU&=\tfrac12\nabla U'W\nabla U+\tfrac12\operatorname{tr}(W\nabla^2U)+h'(-\beta I+w\theta')\nabla U+\text{a quadratic form in }h+\text{const}.\label{b2}
\end{align}
```
For $`U=\frac12h'Qh`$ equation
(<a href="#b1" data-reference-type="ref" data-reference="b1">[b1]</a>)
is (2) of the first part. As $`W`$ is positive definite,
(<a href="#b2" data-reference-type="ref" data-reference="b2">[b2]</a>)
is an elliptic equation and $`U`$ is smooth. By
(<a href="#b1" data-reference-type="ref" data-reference="b1">[b1]</a>),
$`(\nabla^2U)b=l`$. Differentiate
(<a href="#b2" data-reference-type="ref" data-reference="b2">[b2]</a>)
in the direction $`b`$. The second-order term gives $`0`$, as
$`\nabla^2U\,b`$ is constant, and
``` math
r\,l'h=l'W\nabla U+b'(-\beta I+w\theta')\nabla U+h'(-\beta I+w\theta')l+\text{linear in }h .
```
So $`b_2'\nabla U`$ is linear in $`h`$ too, with, since $`Ww=\theta`$
and $`w'b=\ell(yP-t_0)`$,
``` math
b_2=Wl+(-\beta I+\theta w')b=\ell\{yW(ru+\gamma v)+\beta\hat a\mathbf 1\}.
```
If $`b`$ and $`b_2`$ are independent, then $`\nabla U`$ is linear, so
$`U`$ is a quadratic form plus a constant, and $`V`$ has the form (A37).

*The case of dependence.* Multiply by $`W^{-1}`$;
$`W^{-1}\mathbf 1=n_0(1,N-1)'`$. The determinant of $`(b,b_2)`$ is a
non-zero multiple of
``` math
y\,\tfrac N2\bigl[\hat an_0(r+\beta+2\gamma)-\gamma y\bigr].
```
So dependence means $`y=\hat an_0(2+\varrho)`$ with
$`\varrho=(r+\beta)/\gamma`$. Then $`U`$ is, along the direction $`b`$,
a quadratic function with second derivative $`b'l`$, and we show
$`b'l>0`$. This is impossible: stopping to trade for ever at $`S=0`$ has
a value that does not depend on $`h`$, so $`U`$ is bounded above. With
$`u'Wu=:\mu`$, $`u'\mathbf 1=\frac N2`$, $`v'Wu=E`$, $`v'\mathbf 1=0`$,
``` math
\ell^{-2}b'l=(r+\beta)y\bigl(y\mu-\tfrac{\hat aN}2\bigr)+\gamma Ey^2-(yP-t_0)^2 .
```
By $`\mu=\frac N2(E+\frac{\hat a^2N}2)`$ and $`\frac1{n_0}=1+\hat a^2N`$
the first two terms are
$`\gamma\hat a^2n_0^2(2+\varrho)(\varrho^2\mu+2E\varrho+2E)`$. Also
$`yP-t_0=\hat a\,\hat w'\bigl(n_0(2+\varrho)\hat u-\hat o\bigr)`$, since
$`\hat w'\hat o=B`$ and $`\hat aB=t_0`$. By the Cauchy–Schwarz
inequality, $`|\hat w|^2=\tau`$, $`\hat u'\hat o=\frac N2`$ and
$`|\hat o|^2=n_0N`$,
``` math
(yP-t_0)^2\le\tau\hat a^2\bigl(n_0^2(2+\varrho)^2\mu-n_0(2+\varrho)N+n_0N\bigr).
```
Here $`\tau<r+\beta=\gamma\varrho`$ and the bracket is $`\ge0`$. So
$`\ell^{-2}b'l`$ is at least $`\gamma\varrho\,\hat a^2n_0`$ times
``` math
n_0(2+\varrho)\Bigl(\frac{2E(1+\varrho)}\varrho-2\mu\Bigr)+N(1+\varrho)=\frac{N\varrho}2+(2+\varrho)n_0E\Bigl(1+\frac2\varrho\Bigr)>0 .
```
The last equality uses $`2n_0\mu=N\bigl(En_0+\frac{1-n_0}2\bigr)`$ and
$`E-\frac12=\frac1{2(N-1)}`$. This proves the theorem. ◻

</div>

# Where $`Q\le0`$ is used, and what is taken from the paper

$`Q\le0`$ enters only through $`T,d>0`$ in Lemma
<a href="#grow" data-reference-type="ref" data-reference="grow">1</a>:
the state grows more slowly than $`e^{rt/2}`$ under $`\mathbb Q`$. At
the other roots stopping for ever is better for some signals (first
part, Lemma 1). So the bound $`r/2`$ must fail there, since the rest of
the proof does not use $`Q\le0`$. So for solutions with
$`\gamma_P,\gamma_S>0`$ the condition $`Q\le0`$ is necessary and
sufficient, and it is the condition that is missing in Theorem 3 of KOW
as printed.

Taken from the paper and not proved again: the filtering step that gives
the dynamics (A33)–(A35), the reduction of the Bellman equation (A38) to
(A48), (A53)–(A62) (the equation was also checked by computer at 1,500
solutions, `verify_step.py`). For the direction “only if” it is assumed
that the value function is twice continuously differentiable and solves
(A38), which is where KOW start.
