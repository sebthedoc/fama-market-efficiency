# Bands of trust when each change of mode costs something

Conjecture: Arcaklioglu and Eksin, Dynamic Persuasion: Managing Reputation under Censored Feedback, arXiv 2610.40881, version 1, Section 3.4, page 24. This is a part of an answer, for the paper's approximate cycle payoff. The actual trust process is not covered. The file `Main.lean` proves the theorems.

## Setting
Let $0\lt p_h\lt1$, $0\lt\gamma\le1$, $M\gt0$, $\rho\gt0$, and for a level of trust $r$

$$q(r)=\frac{p_hM}{p_hM+(1-p_h)(1-r)},\qquad W(r)=\frac{1}{1-r}+\frac{1}{\gamma r},\qquad G(r)=q(r)\frac{1-r+p_h\gamma r}{1-r+\gamma r}.$$

A band $0\lt s\lt S\lt1$ with the cost $\eta$ for each change of mode has the approximate payoff

$$J_\eta(s,S)=\frac{\int_s^SW(r)G(r) dr-2\rho(1-p_h)\eta}{\int_s^SW(r) dr}.$$

The paper includes $s=0$ and $S=1$ as policies that never change: always deceptive, with the payoff $G(0)=q(0)$, and always honest, with $G(1)=p_h$. Let $g$ be the larger of the two.

## Theorem 1
If $\eta\gt\frac{1}{2\rho\gamma}\left(1+\frac{1}{p_hM}\right)$, then $J_\eta(s,S)\lt g$ for every band.

*Proof.* As $\frac{1-r+p_h\gamma r}{1-r+\gamma r}\le1$ and $q(r)\le1$, we have two bounds. The first is

$$G(r)-G(0)\le q(r)-q(0)=\frac{p_hM(1-p_h)r}{(p_hM+(1-p_h)(1-r))(p_hM+1-p_h)}\le\frac{1-p_h}{p_hM}r.$$

For the last step, the first factor below is at least $p_hM$ and the second is $p_hM+(1-p_h)$, and

$$\frac{p_hM(1-p_h)r}{p_hM(p_hM+1-p_h)}\le\frac{(1-p_h)r}{p_hM}.$$

The second bound uses $1-r+\gamma r\ge\gamma$:

$$G(r)-G(1)\le\frac{1-r+p_h\gamma r}{1-r+\gamma r}-p_h=\frac{(1-p_h)(1-r)}{1-r+\gamma r}\le\frac{1-p_h}{\gamma}(1-r).$$

$W$ grows without limit at both ends, but each of its two terms meets the bound that vanishes there. If $G(r)\gt g$, then

$$W(r)(G(r)-g)\le\frac{G(r)-G(1)}{1-r}+\frac{G(r)-G(0)}{\gamma r}\le\frac{1-p_h}{\gamma}\left(1+\frac{1}{p_hM}\right).$$

If $G(r)\le g$, the left side is not positive. The band has a length of at most $1$, so

$$\int_s^SW(r)(G(r)-g) dr\le\frac{1-p_h}{\gamma}\left(1+\frac{1}{p_hM}\right)\lt2\rho(1-p_h)\eta.$$

Dividing by $\int_s^SW(r) dr\gt0$ gives $J_\eta(s,S)\lt g$. $\blacksquare$

## Theorem 2
If $G(r_0)\gt g$ for some $r_0$ between $0$ and $1$, there are a band and a number $\eta_0\gt0$ such that this band has $J_\eta(s,S)\gt g$ for all $\eta\lt\eta_0$.

*Proof.* $G$ is continuous. So there are $\varepsilon\gt0$ and a band around $r_0$ on which $G\gt g+\varepsilon$. On it the integral of $W(G-g)$ is larger than $\varepsilon\int_s^SW(r) dr$. Take

$$\eta_0=\frac{\varepsilon\int_s^SW(r) dr}{2\rho(1-p_h)}.$$

For $\eta\lt\eta_0$ the cost $2\rho(1-p_h)\eta$ is smaller than this gain. $\blacksquare$

## Theorem 3: narrow bands in the formula
For $\eta\gt0$ the payoff of bands that shrink to a point between $0$ and $1$ falls below every number.

*Proof.* Near the point $W$ is bounded and $G\le1$, so $\int_s^SW(r) dr$ goes to zero while the cost $2\rho(1-p_h)\eta$ stays. $\blacksquare$

This is a property of the formula. In the actual process there is at most one change in a period, so the cost is at most $\eta$ in a period, and nothing follows about narrow bands there.

## The border (on paper only, not in Lean)
$J_\eta(s,S)$ falls when $\eta$ rises. So there is one border $\eta^\ast$: some band beats both constant policies exactly when $\eta\lt\eta^\ast$, and $\eta^\ast$ is the least upper bound of

$$\frac{1}{2\rho(1-p_h)}\int_s^SW(r)(G(r)-g) dr$$

over all bands. For $p_h=\gamma=0.3$, $M=1$ and $\rho=0.05$, the main case of the paper, a computer gives $\eta^\ast\approx12.04$. The bound of Theorem 1 is $144.4$ there. It is enough, but not sharp.
