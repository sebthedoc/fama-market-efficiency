# Learning in groups: 2n - 1 people learn at least as fast as n

The question comes from Olga Rospuskova, Learning Faster by Watching Others, arXiv:2612.04712v1, Section 5. The file `Main.lean` proves the theorem for signals with finitely many values. The text below also covers signals with infinitely many values. The last part, on four people, is on paper only.

## Setting

There are two states, $H$ and $L$, equally likely. A group has $n$ people. In each period $t=1,2,\ldots$ each of them gets a private signal. Given the state, all signals are independent and have the same law, $F_H$ or $F_L$. The two laws are different, and what has probability zero under one has it under the other. Let $l$ be the logarithm of the ratio of the two densities, $f_H$ to $f_L$, at a signal. We assume that $m=\mathrm{E}_Hl$ is finite. The signals are *symmetric*: $l$ has under $H$ the same law as $-l$ under $L$.

In each period everybody chooses $H$ or $L$ and sees all earlier choices. Let $a$ be a history of all choices before period $t$. Let $S_i(a)$ be the set of signals of person $i$ that lead to the choices of $i$ in $a$, when the others choose as in $a$. The history is $a$ exactly if the signals of each $i$ lie in $S_i(a)$. So for different $a$ the products of the sets $S_i(a)$ are disjoint, and together they are everything. Put

$$h_i=P_H(S_i(a)),\qquad l_i=P_L(S_i(a)),\qquad\rho_i=\log\frac{h_i}{l_i},\qquad R_i=\sum_{j\neq i}\rho_j.$$

Let $L_i$ be the sum of $l$ over the signals of $i$ up to period $t$. The logarithm of the odds of $H$ for person $i$ in period $t$ is $L_i+R_i$. Person $i$ chooses $H$ if it is positive and $L$ if it is negative. If it is zero, a fixed rule decides, the same for all. The learning rate is

$$r_n=\liminf_{t\to\infty}-\frac{1}{t}\log P_H(L_i+R_i\lt0).$$

For $0\le\lambda\le1$ let

$$K(\lambda)=-\log\mathrm{E}_He^{-\lambda l},\qquad u_n=\max_{0\le\lambda\le1}\frac{nK(\lambda)}{1+(n-1)\lambda}.$$

$K$ is concave, $K(0)=K(1)=0$ and $K'(0)=m$. By symmetry $K(\lambda)=K(1-\lambda)$, so the greatest value of $K$ is $K\left(\frac{1}{2}\right)$.

*Theorem.* For every $n\ge1$: $u_{\lceil n/2\rceil}\le r_n\le u_n\lt u_{n+1}$. Hence $r_{2n-1}\ge r_n$, and $r_3\ge r_2$.

*The idea.* The worst that can happen to a group is that all are wrong together for a long time, each because of the others. The number $u_n$ is the rate at which the chance of this shrinks. A group learns at most this fast. On the other hand, somebody who follows the majority is wrong only if at least half of the group is wrong at the same time, and the chance of that shrinks at least at the rate $u$ of half the group.

## Step 0. A fact about products

Let $k$ laws of the signals of each person be given, and weights $w_{i,1},\ldots,w_{i,k}\ge0$ with sum $1$ for each person $i$. If $\nu_{i,1},\ldots,\nu_{i,k}$ are the laws for $i$, then

$$\sum_a\prod_i\prod_s\nu_{i,s}(S_i(a))^{w_{i,s}}\le1.$$

*Proof.* For each $i$ cut $[0,1]$ into pieces of the lengths $w_{i,s}$, and for $x\in[0,1]$ let $\nu_i^x$ be the law whose piece contains $x$. The logarithm is concave, so the inner product is at most the mean over $x$ of $\prod_i\nu_i^x(S_i(a))$. For each fixed $x$ the sum of this over $a$ is $1$, since the products of the sets $S_i(a)$ are disjoint and cover everything. $\square$

## Step 1. When a given set of people is wrong

*Claim.* Let $J$ be a set of $m'$ people. In every period $t$ the probability under $H$ that $L_i+R_i\le0$ for all $i\in J$ is at most $e^{-tu_{m'}}$. In the same way for $L_i+R_i\ge0$ under $L$.

*Proof.* Take $\lambda\in[0,1]$ and $\theta=\frac{1}{1+(m'-1)\lambda}$. Let $Q_\lambda$ be the law under which each signal has a density proportional to $e^{-\lambda l}f_H$. For a history $a$ and $i\in J$, the probability under $H$ that the signals of $i$ lie in $S_i(a)$ and $L_i+R_i\le0$ is at most $h_i$. It is also at most

$$\mathrm{E}_H\left[1_{S_i(a)}e^{-\lambda(L_i+R_i)}\right]=e^{-\lambda R_i}e^{-tK(\lambda)}Q_\lambda(S_i(a)).$$

So it is at most the product of the first bound to the power $1-\theta$ and the second to the power $\theta$. We multiply over $i\in J$, and by $h_j$ for the others. Every $\rho_j$ with $j\in J$ occurs in $m'-1$ of the $R_i$ with $i\in J$, and every other $\rho_j$ in all $m'$. Since $(m'-1)\lambda\theta=1-\theta$ and $e^{-\rho_j}=\frac{l_j}{h_j}$, the powers of $h_i$ cancel for $i\in J$, and the product is

$$e^{-tm'\theta K(\lambda)}\prod_{i\in J}Q_\lambda(S_i(a))^{\theta}l_i^{1-\theta}\prod_{j\notin J}h_j^{1-\lambda m'\theta}l_j^{\lambda m'\theta}.$$

Here $\lambda m'\theta\le1$, because $\lambda\le1$. So for each person the powers are not negative and have the sum $1$. By Step 0 the sum over $a$ is at most $e^{-tm'\theta K(\lambda)}$. The best $\lambda$ gives $u_{m'}$. The second statement is the same with the states exchanged, by symmetry. $\square$

## Step 2. The lower bound

In period $t+1$ person $1$ knows all choices of period $t$, also their own. To hold the state with the larger odds for true is the rule for which the sum of the two error probabilities, under $H$ and under $L$, is smallest among all rules that use the same knowledge. Compare it with this rule: say $H$ if more than $\frac{n}{2}$ people chose $H$ in period $t$, and $L$ otherwise. It is wrong only if at least $\lceil n/2\rceil$ people chose wrongly in period $t$, under $H$ as well as under $L$. There are at most $2^n$ sets of $\lceil n/2\rceil$ people. So by Step 1 the probability under $H$ that person $1$ holds $L$ for more likely in period $t+1$ is at most

$$2\cdot2^ne^{-tu_{\lceil n/2\rceil}}.$$

Therefore $r_n\ge u_{\lceil n/2\rceil}$.

## Step 3. The upper bound

This bound is due to Harel, Mossel, Strack and Tamuz (2021). We give a proof for completeness. For $n=1$ it is Cramér's theorem: $r_1=K\left(\frac{1}{2}\right)=u_1$. Let $n\ge2$. For $x\ge0$ let

$$I(x)=\max_{0\le\lambda\le1}\left(K(\lambda)-\lambda x\right).$$

It is continuous and does not increase, $I(0)=r_1\gt0$, and $I(x)=0$ for $x\ge m$. So $x-I((n-1)x)$ is strictly increasing, and there is exactly one $z$ with $z=I((n-1)z)$. We have $z\gt0$, and $(n-1)z\lt m$, because $I$ is zero from $m$ on.

*Everybody wrong all the time.* Suppose the others choose $L$ in every period. Let $E_t$ be the event that then the signals of one person lead to the choice $L$ in all periods $1,\ldots,t$, and let $p_t=P_H(E_t)$, $q_t=P_L(E_t)$, $p_0=q_0=1$. Write $L(s)$ for the sum of the first $s$ values $l$ of this person. The choice in period $s$ is $L$ if $L(s)\lt c_s$, and at most if $L(s)\le c_s$, where

$$c_s=-(n-1)\log\frac{p_{s-1}}{q_{s-1}}.$$

*(a) $c_s\ge0$.* We have $\frac{p_t}{q_t}=\mathrm{E}_L\left[e^{L(t)}\mid E_t\right]$. One more signal multiplies the mean of $e^{L}$ by $\mathrm{E}_Le^{l}=1$, and to leave out the largest values of $L(t)$ cannot raise it. So by induction $\frac{p_t}{q_t}\le1$. Hence $E_t$ contains the event that $L(s)\lt0$ for all $s$, and $q_t\ge P_L(L(s)\lt0\text{ for all }s)$. This is a positive number, $e^{-k}$, because $L(s)$ falls by $m$ on average in each period under $L$.

*(b)* Let $g_t=-\log p_t$. It does not decrease in $t$, and by (a), $(n-1)(g_{s-1}-k)\le c_s\le(n-1)g_{s-1}$.

*(c) From below.* For every $\lambda\in[0,1]$, $p_t\le P_H(L(t)\le c_t)\le e^{\lambda c_t-tK(\lambda)}$. So by (b)

$$\frac{g_t}{t}\ge I\left(\frac{c_t}{t}\right)\ge I\left((n-1)\frac{g_t}{t}\right),\qquad\text{and therefore }\frac{g_t}{t}\ge z.$$

*(d) From above.* Let $0\lt\delta\lt y\lt(n-1)z$. By (b) and (c), $c_s\ge(n-1)(z(s-1)-k)\gt ys$ for all $s$ after some $s_0$. So $E_t$ contains the event $E$ that $L(s)\lt0$ for $s\le s_0$ and $L(s)\lt ys$ for $s_0\lt s\le t$. As $0\lt y-\delta\lt m$, the greatest value $I(y-\delta)$ belongs to a $\lambda^\ast\in\left(0,\frac{1}{2}\right)$ with $K'(\lambda^\ast)=y-\delta$. This is the mean of $l$ under $Q_{\lambda^\ast}$. Under this law $L(s)-ys$ falls by $\delta$ on average, so the event $E$ has a probability of at least some $c\gt0$ for all $t$. By the law of large numbers also $L(t)\ge(y-2\delta)t$, except with a probability that goes to zero. The density of $P_H$ with respect to $Q_{\lambda^\ast}$ on the first $t$ signals is $e^{\lambda^\ast L(t)-tK(\lambda^\ast)}$. So for large $t$

$$p_t\ge\frac{c}{2}e^{\lambda^\ast(y-2\delta)t-tK(\lambda^\ast)},\qquad\limsup_t\frac{g_t}{t}\le I(y-\delta)+\delta.$$

Let $\delta\to0$ and then $y\to(n-1)z$. With (c), $\frac{g_t}{t}\to I((n-1)z)=z$.

*The end of the step.* Under $H$, the event that all $n$ people choose $L$ in the periods $1,\ldots,t-1$ and that the odds of person $1$ in period $t$ are strictly on the side of $L$ has the probability $p_{t-1}^{n-1}$ times that of $E_{t-1}$ with $L(t)\lt c_t$. The event $E$ in (d) has strict inequalities, so the second factor has the same lower bound as $p_t$. The whole is $e^{-nzt}$ up to factors that do not change the rate. So $r_n\le nz$.

*The number.* By definition $z\ge K(\lambda)-\lambda(n-1)z$ for all $\lambda\in[0,1]$, with equality for one of them. So $z$ is the greatest value of $\frac{K(\lambda)}{1+(n-1)\lambda}$, and $nz=u_n$.

## Step 4. The end

The greatest value in the definition of $u_n$ belongs to a $\lambda$ with $K(\lambda)\gt0$, so $\lambda\lt1$. For fixed $\lambda\lt1$ the fraction $\frac{n}{1+(n-1)\lambda}$ increases strictly with $n$. So $u_n\lt u_{n+1}$. For a group of $2n-1$ people, $\lceil\frac{2n-1}{2}\rceil=n$, and

$$r_{2n-1}\ge u_n\ge r_n.\qquad\blacksquare$$

## Four people, on paper only

*Claim.* $r_4\ge\min(u_3,2r_1)$. So $r_4\ge r_3$ whenever $u_3\le2r_1$.

*Proof.* As in Step 2, compare the belief of person $1$ in period $t+1$ with another rule that uses only the choices up to period $t$. If at least three people made the same choice in period $t$, follow them. If it is two against two, take the state under which the whole history is more likely. If the rule fails in the first case, three people were wrong together, and Step 1 gives the rate $u_3$.

In the second case let $J$ be the two who chose $L$ and $J'$ the two who chose $H$, and let $a$ be the history before period $t$. Let $p_i$ and $q_i$ be the probabilities under $H$ and $L$ that the signals of $i$ lie in $S_i(a)$ and lead to the choice of $i$ in period $t$. The sum of the two error probabilities on this history is at most $\sqrt{\prod_ip_iq_i}$. Write $Q$ for $Q_{1/2}$. As in Step 1 with $\lambda=\frac{1}{2}$ and $K\left(\frac{1}{2}\right)=r_1$,

- for $i\in J$: $p_i\le e^{-R_i/2-r_1t}Q(S_i(a))$ and $q_i\le l_i$;
- for $j\in J'$: $q_j\le e^{R_j/2-r_1t}Q(S_j(a))$ and $p_j\le h_j$.

The sum of $R_i$ over $J$ minus the sum of $R_j$ over $J'$ is the sum of $\rho_j$ over $J'$ minus the sum of $\rho_i$ over $J$. So

$$\sqrt{\prod_ip_iq_i}\le e^{-2r_1t}\prod_iQ(S_i(a))^{1/2}h_i^{1/4}l_i^{1/4}.$$

By Step 0 the sum over $a$ is at most $e^{-2r_1t}$. There are six ways to choose $J$, which does not change the rate. $\blacksquare$

*Normal errors.* If the signal is the state plus a normal error, $K(\lambda)$ is a multiple of $\lambda(1-\lambda)$. Then $u_3\approx1.608r_1\lt2r_1$, so $r_4\ge r_3$.
