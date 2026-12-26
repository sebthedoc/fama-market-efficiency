# Continuous prices without a condition on the derivative

The question comes from Bradyn Breon-Drish, Online Appendix for On Existence and Uniqueness of Equilibrium in a Class of Noisy Rational Expectations Models, 23 January 2015, Proposition 2.2 and footnote 5, page 12. This text proves the conclusion of the proposition without the condition on the derivative, for an equilibrium that is defined at every price and in every state. The conjecture in the footnote stays open. The file `Main_v2.lean` proves the same theorem. Its proof of Step 3 is a little longer than the one here.

## Setting

The value $v$ is in an interval $V$ and the supply $z$ in an interval $Z$. The price is a continuous function $P(v,z)$. Each trader sees the price and a signal $s$, which is $v$ plus a normal error with mean $0$ and variance $\sigma^2$. The errors of different traders are independent. All traders have the utility $-e^{-w/\tau}$ of their final wealth $w$.

An *equilibrium at every price* has these properties:

1. For each price $p$ that $P$ takes there is a probability law $\kappa_p$ on the real line, the belief about the value given the price. It is not the law with all its weight at $p$.
2. For each such $p$ and every $s$ the demand $X(s,p)$ is best under the belief that has, up to a constant factor, the density $e^{-(s-v)^2/(2\sigma^2)}$ with respect to $\kappa_p$.
3. In every state $(v,z)$ the total demand is $z$.

The definition does not ask that $\kappa_p$ comes from the rule of Bayes. This is not used below. If the law of the value given the price is chosen at every price so that the three properties hold, the theorem applies to it.

## Step 1. Demand is linear in the signal

A trader who holds $x$ units at the price $p$ has the expected utility $-E[e^{-x(v-p)/\tau}]$, up to a positive factor. The Gaussian weight falls so fast that all averages below are finite and can be differentiated in $x$. The best $x$ satisfies

$$
\int(v-p)e^{-x(v-p)/\tau}e^{-(s-v)^2/(2\sigma^2)}\kappa_p(dv)=0 .
$$

Write $e^{-(s-v)^2/(2\sigma^2)}=e^{-s^2/(2\sigma^2)}e^{sv/\sigma^2}e^{-v^2/(2\sigma^2)}$ and divide by the factors without $v$. With $\theta=\frac{x}{\tau}-\frac{s}{\sigma^2}$ the condition becomes

$$
F_p(\theta)=\int(v-p)e^{-\theta(v-p)}e^{-v^2/(2\sigma^2)}\kappa_p(dv)=0 .
$$

For each $v\ne p$ the function $(v-p)e^{-\theta(v-p)}$ falls strictly in $\theta$, since its derivative is $-(v-p)^2e^{-\theta(v-p)}$. As $\kappa_p$ does not have all its weight at $p$, the integral $F_p$ falls strictly too. So it has at most one zero, and by property 2 it has one. Call it $\theta(p)$. It does not depend on $s$. Therefore

$$
X(s,p)=\tau\theta(p)+as,\qquad a=\frac{\tau}{\sigma^2}.
$$

## Step 2. The price shows the mix

The errors have the mean $0$, and there are very many traders, so the average signal in the state $(v,z)$ is $v$. The total demand per trader is $\tau\theta(p)+av$ at the price $p=P(v,z)$. By property 3 it is $z$. With $\Psi(p)=-\tau\theta(p)$ we have

$$
\Psi(P(v,z))=av-z\qquad\text{for every }v\text{ in }V\text{ and }z\text{ in }Z .
$$

Nothing is known about how $\Psi$ depends on $p$.

## Step 3. The price depends on the mix only

Let $(v,z)$ and $(v',z')$ be two states with the same mix $\ell=av-z=av'-z'$, and suppose that $P(v,z)\ne P(v',z')$. Then $v\ne v'$ and $z\ne z'$, since $a\gt0$. For $t$ in $[0,1]$ let $(v_t,z_t)$ be the point on the straight line between them. It is a possible state, because $V$ and $Z$ are intervals, and its mix is $\ell$.

The function $f(t)=P(v_t,z_t)$ is continuous and takes two different values at the ends. So it takes every value between them. By Step 2, $\Psi(f(t))=\ell$ for all $t$. Hence $\Psi(p)=\ell$ for every $p$ in the open interval $J$ between $P(v,z)$ and $P(v',z')$.

Choose $t$ with $f(t)$ in $J$. Keep the value $v_t$ and move the supply a little from $z_t$ to some $y\ne z_t$ in $Z$. This is possible, since $Z$ contains $z\ne z'$. As $P$ is continuous and $J$ is open, $P(v_t,y)$ is still in $J$ if $y$ is close enough to $z_t$. So $\Psi(P(v_t,y))=\ell$. But by Step 2 it is $av_t-y$, and this differs from $av_t-z_t=\ell$. This is a contradiction. So $P(v,z)=P(v',z')$. $\blacksquare$

## Traders who differ

If the traders have different $\tau_i$ and $\sigma_i$ and share the belief $\kappa_p$, Step 1 gives $X_i(s,p)=\tau_i\theta_i(p)+\frac{\tau_i}{\sigma_i^2}s$ for each of them. The sum over the traders is $av-\Psi(P(v,z))=z$ again, where $a$ is the average of $\frac{\tau_i}{\sigma_i^2}$, if the averages are finite. Step 3 does not change. This remark is on paper only.

## Why the conjecture stays open

The rule of Bayes gives the law of the value for a given price only for almost every price. Then Step 1 holds for almost every price, and Step 2 in almost every state. This is not enough for Step 3. For example, for $q$ in $(0,1)$ let $F_q$ be the distribution function of $\sum_nb_n2^{-n}$, where the digits $b_n$ are independent and equal to $1$ with the chance $q$. Take $V$ and $Z$ as the open unit interval and let $P(v,z)$ be the number $x$ with $F_{q(v)}(x)=1-z$, where $q(v)=\frac{1}{4}+\frac{v}{2}$. This $P$ is continuous and falls strictly in $z$. For almost every state the digits of $P(v,z)$ have the frequency $q(v)$, so the price shows $v$ and then also $z$. So there is a function $\Psi$ with $\Psi(P(v,z))=v-z$ in almost every state, but $P$ does not depend on $v-z$ only.

This $P$ is no equilibrium: it shows the value completely, so it would have to be equal to the value, and this happens only on a set of states of measure zero. What is not ruled out is a price that shows the mix and something more about the value, but not all of it. This is what a proof or a counterexample for the printed conjecture has to deal with.

## The example with normal variables

Let $v$ be normal with mean $10$ and variance $1$, $z$ normal with mean $5$ and variance $4$, $\sigma^2=\frac{1}{2}$ and $\tau=1$, so $a=2$. Suppose the price shows $\ell=2v-z$ and nothing more. Then $\ell+5$ is $2v$ plus a normal error with variance $4$. The precision of the value for a trader with the signal $s$ is $1+2+\frac{4}{4}=4$, and the mean is $\frac{1}{4}\left(10+2s+\frac{2}{4}(\ell+5)\right)$. The demand is the mean minus the price, times $4$. Clearing gives $10+2v+\frac{1}{2}(\ell+5)-4p=z$, so

$$
p=\frac{1}{4}\left(\ell+10+\frac{\ell+5}{2}\right).
$$

This rises strictly in $\ell$, so the price does show $\ell$. The beliefs are normal and never have all their weight at one point, so this is an equilibrium at every price. For $\ell=16$ the price is $9.125$.
