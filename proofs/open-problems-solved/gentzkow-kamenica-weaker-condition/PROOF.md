# A condition weaker than Blackwell-connectedness that is necessary

The question is footnote 9 on page 304 of Matthew Gentzkow and Emir Kamenica, Competition in Persuasion, Review of Economic Studies 84(1), 2017. The files `Infinite.lean` (any signals) and `Main.lean` (finitely many) prove the theorems below. The two examples at the end are on paper only.

## Setting

The set $\Omega$ of states is finite, and $\Delta$ is the set of beliefs, the probability vectors on $\Omega$. There are $n$ senders. Each has a set of signals, and one of them shows nothing. Signals may depend on each other in any way. For a choice $\pi$ of one signal for each sender, $\langle\pi\rangle$ is the distribution of the belief after all these signals. This is a probability measure on $\Delta$, called an *outcome*. Write $\langle\pi,x_i\rangle$ for the outcome when sender $i$ changes to the signal $x$. An outcome is *possible* if some choice gives it. The outcome $\tau$ is *more informative* than $\tau'$ if $\int\varphi d\tau\ge\int\varphi d\tau'$ for every continuous convex $\varphi$.

A receiver has actions and a utility, and takes a best action $a^\ast(\mu)$ at every belief $\mu$. Sender $i$ gets $\tilde{v}_i(a^\ast(\mu),\omega)$. So the value of an outcome to sender $i$ is

$$v_i(\tau)=\int f_id\tau,\qquad f_i(\mu)=\sum_\omega\mu(\omega)\tilde{v}_i(a^\ast(\mu),\omega).\tag{1}$$

It is linear in $\tau$. A choice $\pi$ is an *equilibrium* if $v_i(\langle\pi,x_i\rangle)\le v_i(\langle\pi\rangle)$ for all $i$ and $x$. The outcome $\tau$ is *the only collusive outcome* if $\sum_iv_i(\tau)\gt\sum_iv_i(\tau')$ for every other possible $\tau'$. The *comparison* holds if the only collusive outcome, when there is one, is never strictly more informative than an equilibrium outcome. The environment is *Blackwell-connected* if every sender $i$ can reach every possible outcome that is more informative than what the others show.

Call $\langle\pi,x_i\rangle-\langle\pi\rangle$ an *own step* of sender $i$ at $\pi$.

*The simple condition.* Whenever $\tau$ is possible and strictly more informative than $\langle\pi\rangle$, there is a mixture $m$ of finitely many possible outcomes other than $\tau$ such that for every sender $\tau-m$ is a finite sum of own steps with weights that are not negative.

*The condition with limits.* Whenever $\tau$ is possible and strictly more informative than $\langle\pi\rangle$, there is a possible outcome $m\ne\tau$ with the following property. For all finitely many continuous functions $h$ on $\Delta$ and every $\varepsilon\gt0$ there are finitely many weights $c(\kappa)\ge0$ on the choices $\kappa$, the same for all senders, and $b_i(x)\ge0$ such that for every $i$ and every $h$

$$\left|\int hd\left(\tau-m+\sum_\kappa c(\kappa)(\tau-\langle\kappa\rangle)-\sum_xb_i(x)(\langle\pi,x_i\rangle-\langle\pi\rangle)\right)\right|\le\varepsilon.\tag{2}$$

*The idea.* By (1) the comparison is a statement about linear inequalities. It fails exactly if some functions $f_1,\ldots,f_n$ meet a system of them. If the system has no solution, there are weights that show it, and these weights are the condition.

## Part 1. The simple condition is sufficient

Let $\pi$ be an equilibrium and $\tau$ the only collusive outcome, and suppose that $\tau$ is strictly more informative than $\langle\pi\rangle$. Take $m$ from the simple condition and integrate $f_i$. In an equilibrium no own step raises $v_i$, so $v_i(\tau)-v_i(m)\le0$ for every $i$. Adding up, $\sum_iv_i(\tau)\le\sum_iv_i(m)$. But $m$ is a mixture of outcomes with a strictly smaller sum than $\tau$. This is a contradiction. $\blacksquare$

## Part 2. With continuous gains the condition with limits is sufficient

Let all $f_i$ be continuous, and let $\pi$ and $\tau$ be as in Part 1. Use (2) with the functions $f_1,\ldots,f_n$. The own steps do not raise $v_i$, so

$$v_i(\tau)-v_i(m)+\sum_\kappa c(\kappa)(v_i(\tau)-v_i(\langle\kappa\rangle))\le\varepsilon.$$

Add this over $i$. As $\tau$ is collusive and $c$ is the same for all senders, the part with $c$ is not negative. So $\sum_iv_i(\tau)-\sum_iv_i(m)\le n\varepsilon$ for every $\varepsilon\gt0$, and hence it is at most $0$. This contradicts that $\tau$ is the only collusive outcome. $\blacksquare$

## Part 3. The condition with limits is necessary

*Every continuous $f$ comes from a receiver.* Let the receiver name a belief $a$ in $\Delta$ and get $2a(\omega)-\sum_za(z)^2$ in the state $\omega$. At the belief $\mu$ the expected utility is $\sum_z\mu(z)^2-\sum_z(a(z)-\mu(z))^2$. So $a=\mu$ is the only best action. With $\tilde{v}_i(a,\omega)=f_i(a)$ sender $i$ has the expected gain $f_i(\mu)$ at $\mu$.

Suppose that the condition with limits fails for $\pi$ and $\tau$. Let $Q$ be the set of all $(g_1,\ldots,g_n)$ of continuous functions on $\Delta$ with

- (a) $\int g_id\langle\pi,x_i\rangle\le\int g_id\langle\pi\rangle$ for all $i$ and $x$,
- (b) $\sum_i\int g_id\tau\ge\sum_i\int g_id\langle\kappa\rangle$ for every choice $\kappa$.

*For every possible $m\ne\tau$ there is a $g$ in $Q$ with $\sum_i\int g_id\tau\gt\sum_i\int g_idm$.* As the condition fails, there are finitely many functions $h$ and an $\varepsilon\gt0$ for which no weights give (2). Write down the integrals in (2) for all $i$ and $h$. They form a point $p$ (from $\tau-m$) plus the points of a convex cone $C$ (from the weights) in a space of finite dimension, and no point of $p+C$ comes within $\varepsilon$ of zero. So there is a linear functional $\ell$ with $\ell\ge\delta\gt0$ on $p+C$. As $C$ is a cone, $\ell\ge0$ on $C$. The functional has coefficients $\ell_{i,h}$. Put $g_i=\sum_h\ell_{i,h}h$. Then $\ell\ge0$ on the parts of $C$ gives (a) and (b), and $\ell(p)\gt0$ gives the claim.

*One $f$ for all $m$ at once.* The space of $n$ continuous functions on the compact set $\Delta$ is separable, so $Q$ has a countable dense subset $d_1,d_2,\ldots$. Put

$$f=\sum_{k\ge1}\frac{2^{-k}}{1+\lVert d_k\rVert}d_k.$$

This converges uniformly, and $f$ is in $Q$. For a possible $m\ne\tau$ take the $g$ from above. Some $d_k$ is so near to $g$ that the strict inequality holds for it too. All other $d_j$ meet (b). So $f$ meets the strict inequality for every possible $m\ne\tau$.

Take the receiver and the senders that belong to $f$. By (a) $\pi$ is an equilibrium, and $\tau$ is the only collusive outcome. It is strictly more informative than $\langle\pi\rangle$. So the comparison fails for this receiver, who has only one best action at each belief, and for senders with continuous expected gains. $\blacksquare$

Parts 2 and 3 together say: the condition with limits holds exactly if the comparison holds for all receivers with only one best action at each belief and all senders with continuous expected gains. If the comparison holds for all receivers without exception, the condition with limits holds too.

## Part 4. With finitely many signals the two conditions agree

If every sender has finitely many signals, all outcomes together span a space of finite dimension, and finitely many functions $h$ tell its elements apart. The cone $C$ is then generated by finitely many vectors, so it is closed. So in (2) we can take $\varepsilon=0$ with equality of measures:

$$\tau-m+\sum_\kappa c(\kappa)(\tau-\langle\kappa\rangle)=\sum_xb_i(x)(\langle\pi,x_i\rangle-\langle\pi\rangle)\qquad\text{for all }i.$$

Leave out the $\kappa$ with $\langle\kappa\rangle=\tau$ and divide by $1+\sum_\kappa c(\kappa)$. The left side becomes $\tau$ minus a mixture of possible outcomes other than $\tau$. This is the simple condition. So with finitely many signals the simple condition is necessary and sufficient for the comparison to hold for all receivers. In the other direction the simple condition implies the condition with limits for any signals, by Parts 1 and 3.

## Part 5. Blackwell-connectedness implies both conditions

Let $\tau$ be possible and strictly more informative than $\langle\pi\rangle$. What the others show is at most as informative as $\langle\pi\rangle$. So each sender $i$ has a signal $x$ with $\langle\pi,x_i\rangle=\tau$. Take $m=\langle\pi\rangle$ and the weight $1$ on this $x$. $\blacksquare$

## Part 6. The condition is strictly weaker

Let $x$ and $y$ be two fair bits and $u$ a number from $0,1,2,3$, all with equal chances and independent. The state is $(x,y)$. Signal $0$ shows nothing. Each other signal shows $u$ and

- signal $1$ shows $x$ if $u\le2$,
- signal $2$ shows $y$ if $u\ge1$,
- signal $3$ shows $x$ if $u\le1$ and $y$ if $u\ge2$.

The first sender has these and all their unions, seven signals in all. The second has the same except signal $3$.

Let $N$ be the outcome when nothing is shown, and $X$ and $Y$ the outcomes when exactly $x$ or exactly $y$ is shown. The number $u$ tells nothing about the state, so signal $1$ gives $\frac{3}{4}X+\frac{1}{4}N$, signal $2$ gives $\frac{3}{4}Y+\frac{1}{4}N$ and signal $3$ gives $\frac{1}{2}X+\frac{1}{2}Y$.

*It is not Blackwell-connected.* If the first sender shows nothing, the second cannot reach the outcome of signal $3$.

*It meets the simple condition.* Give each signal two numbers: the chance that it shows $x$ and the chance that it shows $y$. For the seven signals and for all unions each chance is $0$, $\frac{1}{2}$ or $\frac{3}{4}$, and a union has the larger of the two chances in each place. A more informative outcome has both numbers at least as large, as the convex functions $(\mu(x=1)-\frac{1}{2})^2$ and $(\mu(y=1)-\frac{1}{2})^2$ show. So if the target $\tau$ is more informative than $\langle\pi\rangle$, a sender who has the signal of $\tau$ reaches $\tau$ by choosing it. Only the second sender with the target of signal $3$ is left. Signal $3$ has the numbers $\frac{1}{2},\frac{1}{2}$, and below it there is only the signal that shows nothing, so $\langle\pi\rangle=N$ and both senders show nothing. Take $m=N$. The first sender reaches $\tau$ in one step. For the second

$$\left(\frac{1}{2}X+\frac{1}{2}Y\right)-N=\frac{2}{3}\left(\frac{3}{4}X+\frac{1}{4}N-N\right)+\frac{2}{3}\left(\frac{3}{4}Y+\frac{1}{4}N-N\right).$$

*The case is a real one.* The outcome of signal $3$ is the only collusive outcome for some senders with continuous expected gains: let a sender gain most at beliefs that know exactly one bit. With signal $3$ this is always so, and with no other outcome. $\blacksquare$

## Two examples on paper: with infinitely many signals both forms are needed

*The simple condition is then not necessary.* Let $x$ and $y$ be fair bits and $u$ uniform on $[0,1]$, all independent. The signal $(p,q)$ with $p+q\le1$ shows $u$, shows $x$ if $u\lt p$ and $y$ if $u\gt1-q$. Its outcome is $(1-p-q)N+pX+qY$. Let $t=(\frac{1}{4},0)$ and $r_j=(\frac{1}{4}+\frac{1}{4j},\frac{1}{16j^2})$ for $j=1,2,\ldots$. Of any two of these signals one contains the other. The first sender has $t$, all $r_j$ and the signal that shows nothing, the second all of these but $t$.

The comparison holds for every receiver. Let $F$ be the sum of the senders' values, $\alpha=F(X)-F(N)$ and $\beta=F(Y)-F(N)$. If $t$ gave the only collusive outcome, then $\frac{\alpha}{4}=F(t)-F(N)\gt0$, and so $F(r_j)-F(t)=\frac{\alpha}{4j}+\frac{\beta}{16j^2}\gt0$ for large $j$, a contradiction. All other outcomes can be reached by each sender from every less informative one, and then Part 5 and Part 1 apply.

The simple condition fails when both show nothing and the target is $t$. For the second sender $t-m$ would be a sum of steps $r_j-N$ with weights that are not negative. On the left the part of $Y$ is at most $0$ and on the right at least $0$, so $m$ contains no $r_j$ and all weights are $0$. Then $m=N$ and $t=N$, which is false.

*The condition with limits is then not sufficient for all receivers.* Let $t$ show a fair bit $x$, and let $r_j$ show it with an error that goes to $0$, where each $r_j$ is a garbled copy of $r_{j+1}$, and $r_1,r_2,\ldots$ are garbled copies of $t$. The first sender has all of these and the signal that shows nothing, the second all but $t$. With continuous gains $v_i(r_j)\to v_i(t)$. Let $\pi$ be an equilibrium that shows less than $t$. Each sender can reach $r_j$ from there for all large $j$ and does not gain, so $v_i(t)\le v_i(\langle\pi\rangle)$ for both, and $t$ is not the only collusive outcome. Every $r_j$ can be reached by both senders from all that shows less, so Part 5 and Part 1 apply to it. The comparison holds, and by Part 3 so does the condition with limits. Now let the receiver act only when certain that $x=1$: a wrong act costs $1$, and a right act and no act give $0$. The second sender gets $1$ if the receiver acts, the first always $0$. Then $t$ gives the only collusive outcome, with the value $\frac{1}{2}$, all other outcomes give $0$, and showing nothing is an equilibrium. So the comparison fails.
