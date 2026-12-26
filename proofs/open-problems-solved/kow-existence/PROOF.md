# The conjecture

All references of the form (A57) are to Kyle, Obizhaeva and Wang (KOW),
*Review of Economic Studies* 85(1), 2018, 611–662. Their Conjecture 1
(p. 625): “A steady-state, Bayesian-perfect equilibrium with symmetric,
linear flow-strategies exists if and only if
$`\Delta_H:=\tau_H^{1/2}/\tau_L^{1/2}-2-2/(N-2)>0`$.” As in their
Theorem 3, equilibrium means one with positive trading volume. This
reading is needed: “There always exists a no-trade equilibrium”
(p. 623). Theorem 3 says that such an equilibrium exists if and only if
(A57)–(A62) have a solution with $`\gamma_P>0`$ and $`\gamma_S>0`$, the
unknowns being
$`\gamma_P,\psi_{SS},\psi_{Sn},\psi_{nn},\psi_{nx},\psi_{xx}`$, with
$`\gamma_S=(N-1)\gamma_P\psi_{SS}/(rA)`$ by (A48), (A53). Parameters:
$`N\ge3`$, all others positive.

Write $`h=(\hat H_n,\hat H_{-n})'`$ and
$`Q=\begin{pmatrix}\psi_{nn}&\psi_{nx}\\\psi_{nx}&\psi_{xx}\end{pmatrix}`$.
The exponent of the value function contains $`\frac12h'Qh`$.

<div id="q" class="lemma">

**Lemma 1**. *In an equilibrium $`Q`$ is negative semidefinite.*

</div>

<div class="proof">

*Proof.* The value function has the form (A37), as in the proof of KOW’s
Theorem 3. Take a state with inventory $`S=0`$. A trader may stop
trading for ever and consume $`c=rM+\text{const}`$. Wealth then does not
depend on the signals, (A20) holds, and the value is $`-\exp(q_1-rAM)`$
with a number $`q_1`$ that does not depend on $`h`$. The equilibrium
value is at least this, so
$`-\exp(q_0-rAM+\frac12h'Qh)\ge-\exp(q_1-rAM)`$, that is
$`\frac12h'Qh\le q_1-q_0`$, for all $`h`$. The two entries of $`h`$ are
independent combinations of signals, so $`h`$ takes values near every
point of $`\mathbb R^2`$. Hence $`h'Qh\le0`$ for all $`h`$. ◻

</div>

#### Which plans may compete.

The definition of equilibrium is (A17)–(A21). It restricts a competing
plan only by (A18)–(A20), and stopping for ever meets these. The
transversality condition (A64) is stated as a property of the optimal
plan. If every competing plan also had to meet (A64) with the candidate
value function, stopping would be excluded at the solutions of Section
<a href="#extra" data-reference-type="ref" data-reference="extra">4</a>,
and the statement would change.

<div id="main" class="theorem">

**Theorem 1**. *The equations (A57)–(A62) have a solution with
$`\gamma_P>0`$, $`\gamma_S>0`$ and $`Q\le0`$ if and only if
$`\Delta_H>0`$.*

</div>

Conjecture 1 follows. If $`\Delta_H>0`$, the solution gives an
equilibrium: `VERIFICATION.tex` proves that at a solution with $`Q\le0`$
the plan of KOW beats every plan that (A20) allows. Their Theorem 3 does
not serve here, since it does not name $`Q\le0`$. If there is an
equilibrium whose value function is $`C^2`$ and solves the Bellman
equation (A38), then the value function has the form (A37)
(`VERIFICATION.tex`, Section 5), and it gives a solution with
$`\gamma_P,\gamma_S>0`$ by the same theorem and $`Q\le0`$ by Lemma
<a href="#q" data-reference-type="ref" data-reference="q">1</a>, so
$`\Delta_H>0`$. The condition $`Q\le 0`$ cannot be dropped from Theorem
<a href="#main" data-reference-type="ref" data-reference="main">1</a>;
see Section
<a href="#extra" data-reference-type="ref" data-reference="extra">4</a>.

# Reduction

#### Notation.

$`t_0,t_H,t_L`$ are the square roots of $`\tau_0,\tau_H,\tau_L`$;
$`\tau=\tau_0+\tau_H+(N-1)\tau_L`$; $`m=\frac{N-2}2`$;
$`B=t_H+(N-1)t_L`$; $`\hat a=t_0/B`$; $`\beta=\alpha_G+\tau`$;
$`c=rA/(r+\alpha_D)`$. By (24), $`\sigma_G\Omega^{1/2}=t_0\sigma_D`$.
Vectors in $`\mathbb R^2`$:
``` math
w=(t_H,(N-1)t_L)',\quad v=(1,-1)',\quad u=(1,m)',\quad \mathbf 1=(1,1)',\qquad W=\begin{pmatrix}1&0\\0&\frac1{N-1}\end{pmatrix}+\hat a^2\mathbf 1\mathbf 1'.
```
Put
``` math
y=\frac{\psi_{Sn}}{c\sigma_D},\quad s=\frac{\psi_{SS}}{c^2\sigma_D^2},\quad k=\frac{\gamma_P(N-1)}{rA}c^2\sigma_D^2,\quad\gamma=ks=\gamma_S,\quad\kappa=\tfrac12ky^2 .
```
$`\gamma_P,\gamma_S>0`$ is $`k,\gamma>0`$. Let
$`\theta=Ww=(t_H,t_L)'+\hat at_0\mathbf 1`$ (since $`\mathbf 1'w=B`$,
$`\hat aB=t_0`$). By (A56) the matrix of the $`a_i`$ is
$`\begin{pmatrix}a_1&a_3\\a_4&a_2\end{pmatrix}=-\beta I+\theta w'`$. The
equations (A60)–(A62), (A58)–(A59) and (A57) are
``` math
\begin{align}
&-(r+2\beta)Q+Q\theta w'+w\theta'Q+QWQ=\kappa vv',\label{e1}\\
&y\bigl[-(r+\beta)u+w\,\theta'u+QWu\bigr]-\gamma y\,v=t_0w+\hat aQ\mathbf 1,\label{e2}\\
&s(r+2\gamma)=1+y^2u'Wu-2\hat ay\,\mathbf 1'u.\label{e3}
\end{align}
```
(In (A57), $`\mathbf 1'u=N/2`$.) Put $`X=ww'+Q`$. As
$`w'Ww=t_H^2+(N-1)t_L^2+t_0^2=\tau`$, and $`w\,\theta'u=ww'Wu`$,
$`t_0w=\hat aww'\mathbf 1`$,
(<a href="#e1" data-reference-type="ref" data-reference="e1">[e1]</a>)
and
(<a href="#e2" data-reference-type="ref" data-reference="e2">[e2]</a>)
become, with $`\omega=r+2\alpha_G+\tau`$ (so $`r+2\beta=\omega+\tau`$,
$`\omega>\tau`$),
``` math
\begin{equation}
\label{e4} XWX-(\omega+\tau)X+\omega ww'-\kappa vv'=0,\qquad y\bigl[(XW-r-\beta)u-\gamma v\bigr]=\hat aX\mathbf 1.
\end{equation}
```
Let $`C=\frac{\omega+\tau}2`$, $`Y=W^{1/2}XW^{1/2}`$,
$`\hat w=W^{1/2}w`$, $`\hat v=W^{1/2}v`$, $`\hat u=W^{1/2}u`$,
$`\hat o=W^{-1/2}\mathbf 1`$, and $`\Sigma=C-Y`$. As
$`r+\beta=C+\frac r2`$,
(<a href="#e4" data-reference-type="ref" data-reference="e4">[e4]</a>)
is
``` math
\begin{equation}
\label{e5} \Sigma^2=K:=C^2I-\omega\hat w\hat w'+\kappa\hat v\hat v',\qquad y\bigl[(\Sigma+\tfrac r2)\hat u+\gamma\hat v\bigr]=-\hat aY\hat o.
\end{equation}
```
$`K`$ is positive definite for $`\kappa\ge0`$: $`\hat w'\hat w=\tau`$
and $`C^2-\omega\tau=\frac{(\omega-\tau)^2}4>0`$.

<div class="lemma">

**Lemma 2**. *$`Q\le0`$ if and only if $`\Sigma=K^{1/2}`$, the positive
square root.*

</div>

<div class="proof">

*Proof.* $`W^{1/2}QW^{1/2}=Y-\hat w\hat w'=C-\hat w\hat w'-\Sigma`$. If
this is $`\le0`$, then $`\Sigma\ge C-\hat w\hat w'`$, which has the
eigenvalues $`C`$ and $`C-\tau=\frac{\omega-\tau}2>0`$. So $`\Sigma>0`$.
Conversely let $`\Sigma=K^{1/2}`$. Since
$`(C-\hat w\hat w')^2=C^2-\omega\hat w\hat w'\le K`$ and the square root
is monotone, $`C-\hat w\hat w'\le\Sigma`$. ◻

</div>

From now on $`\Sigma=K^{1/2}`$. In dimension two, with
$`d=\sqrt{\det K}`$ and
$`T=\operatorname{tr}\Sigma=\sqrt{\operatorname{tr}K+2d}`$,
$`\Sigma=(K+d)/T`$. Hence
``` math
\Sigma=\sigma I+\tfrac1T(\kappa\hat v\hat v'-\omega\hat w\hat w'),\quad\sigma=\frac{C^2+d}T,\qquad Y=\eta I+\tfrac1T(\omega\hat w\hat w'-\kappa\hat v\hat v'),\quad\eta=C-\sigma=-\frac{\det Y}T .
```

<div id="eta" class="lemma">

**Lemma 3**. *$`T\ge C`$, $`\sigma\le C`$, and for $`\kappa>0`$,
$`\eta>0`$ and
$`\displaystyle\kappa=\frac{\eta\,T\,n_0(N-1)(C^2+CT+d)}{\omega B^2}`$
with $`n_0=\frac1{1+\hat a^2N}`$.*

</div>

<div class="proof">

*Proof.* $`K-C^2`$ is $`\ge0`$ on the line orthogonal to $`\hat w`$, so
$`\Sigma`$ has an eigenvalue $`\ge C`$. By
(<a href="#e5" data-reference-type="ref" data-reference="e5">[e5]</a>),
$`Y(C+\Sigma)=C^2-\Sigma^2=\omega\hat w\hat w'-\kappa\hat v\hat v'`$,
with determinant
$`-\omega\kappa\det(\hat w,\hat v)^2=-\omega\kappa B^2\det W`$; and
$`\det W=\frac{1+\hat a^2N}{N-1}`$, $`\det(C+\Sigma)=C^2+CT+d`$. ◻

</div>

#### The formula for $`\gamma`$.

Products: $`\hat v'\hat o=v'\mathbf 1=0`$; $`\hat w'\hat o=B`$;
$`\hat u'\hat o=\frac N2`$;
$`\hat w'\hat u=\theta'u=:P=t_H+mt_L+\frac{t_0^2N}{2B}>0`$;
$`\hat v'\hat u=v'Wu=\frac N{2(N-1)}=:E`$. So
``` math
Y\hat o=\eta\hat o+\tfrac{\omega B}T\hat w,\qquad(\Sigma+\tfrac r2)\hat u=(\sigma+\tfrac r2)\hat u-\tfrac{\omega P}T\hat w+\tfrac{\kappa E}T\hat v.
```
Write $`[a,b]=a_1b_2-a_2b_1`$ for the preimages under $`W^{1/2}`$; that
of $`\hat o`$ is $`W^{-1}\mathbf 1=n_0(1,N-1)'`$. Then
$`[v,W^{-1}\mathbf 1]=n_0N`$, $`[v,w]=B`$, $`[u,w]=-\Delta`$ with
$`\Delta=mt_H-(N-1)t_L`$, $`[u,W^{-1}\mathbf 1]=\frac{n_0N}2`$,
$`[w,W^{-1}\mathbf 1]=n_0(N-1)(t_H-t_L)`$. Note
$`\Delta=m\,t_L\Delta_H`$. Taking the bracket of the second equation of
(<a href="#e5" data-reference-type="ref" data-reference="e5">[e5]</a>)
with $`Y\hat o`$, and since $`\hat aY\hat o\ne0`$ forces $`y\ne0`$,
``` math
\begin{equation}
\label{g}\gamma\,G=-(\sigma+\tfrac r2)\Bigl(\frac{\eta n_0N}2-\frac{\omega B}T\Delta\Bigr)+\frac{\omega P}T\eta n_0(N-1)(t_H-t_L)-\frac{\kappa E}T\,G,\qquad G=\eta n_0N+\frac{\omega B^2}T>0 .
\end{equation}
```
($`Y\hat o\neq0`$ as its bracket with $`\hat v`$ is $`G`$.) Conversely,
for $`\kappa\ge0`$ define $`\gamma=\gamma(\kappa)`$ by
(<a href="#g" data-reference-type="ref" data-reference="g">[g]</a>).
Then $`(\Sigma+\frac r2)\hat u+\gamma\hat v`$ is parallel to
$`Y\hat o`$. It is not zero: $`\Sigma+\frac r2`$ is invertible, so it
could vanish only if $`\hat u'(\Sigma+\frac r2)\hat u=-\gamma E`$, that
is $`\gamma<0`$. So for $`\gamma(\kappa)\ge0`$ there is a unique
$`y=y(\kappa)\ne0`$ with
(<a href="#e5" data-reference-type="ref" data-reference="e5">[e5]</a>),
continuous in $`\kappa`$. Moreover $`y<0`$ there: pair the second
equation of
(<a href="#e5" data-reference-type="ref" data-reference="e5">[e5]</a>)
with $`\hat u`$. On the left the factor of $`y`$ is
$`\hat u'(\Sigma+\frac r2)\hat u+\gamma E>0`$, and on the right
$`\hat u'Y\hat o=\frac{\eta N}2+\frac{\omega BP}T>0`$ is multiplied by
$`-\hat a`$. So $`\psi_{Sn}<0`$, and $`C_L>0`$, $`C_G>0`$ in (A49), as
their Theorem 3 says.

# Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>

<div class="proof">

*Only if.* Suppose there is a solution with $`k,\gamma>0`$, $`Q\le0`$,
but $`\Delta\le0`$. As $`y\ne0`$, $`\kappa>0`$, and
(<a href="#g" data-reference-type="ref" data-reference="g">[g]</a>)
holds. In
(<a href="#g" data-reference-type="ref" data-reference="g">[g]</a>) the
term with $`\Delta`$ is $`\le0`$. By Lemma
<a href="#eta" data-reference-type="ref" data-reference="eta">3</a> and
$`G\ge\omega B^2/T`$,
``` math
\frac{\kappa E}TG\ \ge\ \frac{\kappa E\,\omega B^2}{T^2}=\frac{\eta n_0}T\cdot\frac N2\,(C^2+CT+d),\qquad\sigma\,\frac{\eta n_0N}2=\frac{\eta n_0}T\cdot\frac N2(C^2+d).
```
Therefore, using $`d>0`$, $`T\ge C`$ and $`C^2\ge\omega\tau`$,
``` math
\gamma G<\frac{\eta n_0\,\omega}T\Bigl(P(N-1)(t_H-t_L)-\tfrac{3N}2\tau\Bigr).
```
The bracket is $`\le0`$. This is clear if $`t_H\le t_L`$. Otherwise use
$`mt_H\le(N-1)t_L`$. First,
``` math
(N-1)(t_H+mt_L)(t_H-t_L)\le(N-1)t_H^2+(N-1)t_L\,mt_H\le(N-1)t_H^2+(N-1)^2t_L^2\le\tfrac{3N}2\bigl(t_H^2+(N-1)t_L^2\bigr).
```
Secondly $`\frac{t_0^2N}{2B}(N-1)(t_H-t_L)\le\frac{3N}2t_0^2`$, that is
$`(N-1)(t_H-t_L)\le3t_H+3(N-1)t_L`$, since
$`(N-4)t_H\le2mt_H\le2(N-1)t_L`$. So $`\gamma<0`$, a contradiction. ◻

</div>

<div class="proof">

*If.* Let $`\Delta>0`$. For $`\kappa`$ with $`\gamma(\kappa)\ge0`$ let
$`\nu(\kappa)`$ be the right side of
(<a href="#e3" data-reference-type="ref" data-reference="e3">[e3]</a>)
at $`y(\kappa)`$. It is positive:
$`\nu=1-\hat a^2|\hat o|^2+|\hat a\hat o-y\hat u|^2`$ and
$`\hat a^2|\hat o|^2=\hat a^2\,\mathbf 1'W^{-1}\mathbf 1=1-n_0`$, so
$`\nu\ge n_0`$. Put
``` math
\Phi(\kappa)=\gamma(r+2\gamma)y^2-2\kappa\nu .
```
If $`\Phi(\kappa)=0`$ with $`\kappa,\gamma(\kappa)>0`$, then
$`s=\nu/(r+2\gamma)>0`$ and $`k=\gamma/s>0`$ satisfy
$`\frac12ky^2=\kappa`$, so all equations hold, and
$`\gamma_P,\gamma_S>0`$, $`Q\le0`$. We find such $`\kappa`$. At
$`\kappa=0`$: $`\eta=0`$ and $`\gamma(0)=(\sigma+\frac r2)\Delta/B>0`$,
$`y(0)\ne0`$, so $`\Phi(0)>0`$. By
(<a href="#g" data-reference-type="ref" data-reference="g">[g]</a>),
$`\sigma,\eta\le C`$ and $`G\ge\omega B^2/T`$,
``` math
T\gamma G\le(C+\tfrac r2)\omega B\Delta+\omega PCn_0(N-1)|t_H-t_L|-\frac{\kappa E\omega B^2}T,
```
and $`\kappa/T\to\infty`$ as $`\kappa\to\infty`$, because
$`T^2\le2\operatorname{tr}K`$ is at most linear in $`\kappa`$. So
$`\gamma`$ is negative for large $`\kappa`$. Let $`\kappa^*>0`$ be its
first zero. Then $`\Phi`$ is continuous on $`[0,\kappa^*]`$ and
$`\Phi(\kappa^*)=-2\kappa^*\nu(\kappa^*)<0`$. So $`\Phi`$ has a zero in
$`(0,\kappa^*)`$, where $`\gamma>0`$. ◻

</div>

# Solutions that are not equilibria

$`K`$ has four symmetric square roots. The other three can give
solutions of (A57)–(A62) too, with $`Q\not\le0`$. Here is one with
$`\gamma_P,\gamma_S>0`$ and $`\Delta_H=-3`$. Let $`N=3`$,
$`\tau_H=\tau_L=1`$, $`r=A=\alpha_D=\sigma_D=1`$, $`\alpha_G=\frac98`$,
$`\sigma_G=\frac52`$, so that $`\Omega=\frac4{25}`$ and $`\tau_0=1`$.
With $`S=\sqrt{1847289/52288}`$ and
$`\lambda=\frac23\left(\frac{45}8+S\right)`$,
``` math
\gamma_P=\tfrac{580601}{52288},\quad \psi_{SS}=\tfrac{13072}{580601}\left(S-\tfrac12\right),\quad\psi_{Sn}=-\tfrac8{17},\quad\psi_{nn}=\psi_{xx}=\lambda,\quad\psi_{nx}=-\lambda
```
solve the six equations exactly, and $`\gamma_S=\frac12(S-\frac12)>0`$.
Here $`Q=\lambda vv'`$ is not $`\le0`$. So the two sign conditions named
in Theorem 3 do not suffice by themselves. By Lemma
<a href="#q" data-reference-type="ref" data-reference="q">1</a> this
solution is not an equilibrium. KOW report that their algorithm found no
solution with $`\gamma_S>0`$ when $`\Delta_H<0`$.

# What the machine has checked

The file `Main.lean` (Lean 4.36 with Mathlib) proves, from the six
equations as printed on pages 648–649, Theorem
<a href="#main" data-reference-type="ref" data-reference="main">1</a>
(`existence_condition`), the exact solution of Section
<a href="#extra" data-reference-type="ref" data-reference="extra">4</a>
(`signs_alone_do_not_suffice`), and the step in Lemma
<a href="#q" data-reference-type="ref" data-reference="q">1</a> from a
bounded exponent to $`Q\le0`$ (`nsd_of_never_trade`). It uses no `sorry`
and only the axioms `propext`, `Classical.choice` and `Quot.sound`. Not
in the file: the steps between equilibrium and equations (KOW’s form
(A37) of the value function in one direction, `VERIFICATION.tex` in the
other), and that stopping for ever is open to a trader with a value that
does not depend on the signals.
