# Without inventory limits the exact quotes are not bounded from below

The question comes from Olivier Guéant, Charles-Albert Lehalle and Joaquin Fernandez-Tapia, Dealing with the Inventory Risk: A Solution to the Market Making Problem, arXiv 1105.3115v5, pages 3 and 23. The file `Main.lean` proves all parts below.

## Setting

Let $\mu$ be any real number and let $\sigma,A,k,\gamma,T\gt0$. Put

$$\alpha=\frac{k}{2}\gamma\sigma^2,\qquad\eta=A\left(1+\frac{\gamma}{k}\right)^{-(1+\frac{k}{\gamma})},\qquad\beta_q=\alpha q^2-k\mu q,\qquad C=\frac{1}{\gamma}\ln\left(1+\frac{\gamma}{k}\right).$$

A *solution* is a family of functions $v_q\gt0$ on $[0,T]$, one for each whole number $q$, with

$$v_q'(t)=\beta_qv_q(t)-\eta(v_{q-1}(t)+v_{q+1}(t)),\qquad v_q(T)=1.\tag{1}$$

The quotes are

$$\delta^b(t,q)=\frac{1}{k}\ln\frac{v_q(t)}{v_{q+1}(t)}+C,\qquad\delta^a(t,q)=\frac{1}{k}\ln\frac{v_q(t)}{v_{q-1}(t)}+C.$$

The paper calls quotes admissible if they are predictable and bounded from below. As in the proof of the paper, this means one bound for the whole process.

*The idea.* Far from the end, $v_q$ is roughly $e^{-\beta_q(T-t)}$, and $\beta_q$ grows like $q^2$. So the ratio of two neighbours $v_q$ and $v_{q-1}$ goes to zero as $q$ grows, and the logarithm of this ratio is the quote.

## Part 1. These are the quotes of the model

Write $x=v_q$ and $y=v_{q'}$ with $q'=q+1$ for buying and $q'=q-1$ for selling. In the equation for the best quotes the distance $\delta$ is chosen to maximize

$$H(\delta)=Ae^{-k\delta}\left(x^{-\frac{\gamma}{k}}-e^{-\gamma\delta}y^{-\frac{\gamma}{k}}\right).$$

Let $\delta^\ast=\frac{1}{k}\ln\frac{x}{y}+C$. Then $e^{-\gamma\delta^\ast}=(\frac{x}{y})^{-\frac{\gamma}{k}}\frac{k}{k+\gamma}$, so $e^{-\gamma\delta^\ast}y^{-\frac{\gamma}{k}}=\frac{k}{k+\gamma}x^{-\frac{\gamma}{k}}$. With $z=e^{-\gamma(\delta-\delta^\ast)}\gt0$ this gives

$$H(\delta)=Ae^{-k\delta^\ast}x^{-\frac{\gamma}{k}}\cdot z^{\frac{k}{\gamma}}\left(1-\frac{k}{k+\gamma}z\right).$$

By the inequality between the weighted means, with the weights $\frac{k}{k+\gamma}$ and $\frac{\gamma}{k+\gamma}$,

$$z^{\frac{k}{\gamma}}=\left(z^{1+\frac{k}{\gamma}}\right)^{\frac{k}{k+\gamma}}\cdot1^{\frac{\gamma}{k+\gamma}}\le\frac{k}{k+\gamma}z^{1+\frac{k}{\gamma}}+\frac{\gamma}{k+\gamma}.$$

So the last factor of $H$, the product $z^{\frac{k}{\gamma}}(1-\frac{k}{k+\gamma}z)$, is at most $\frac{\gamma}{k+\gamma}$, which is its value at $z=1$. Hence $H(\delta)\le H(\delta^\ast)$ for every $\delta$.

## Part 2. There is exactly one bounded solution

This part shows that the result is not about an empty set. Count time from the end: $s=T-t$. Put $c=\frac{(k\mu)^2}{4\alpha}$ and $b_q=\beta_q+c=\frac{(2\alpha q-k\mu)^2}{4\alpha}\ge0$, and let $w_q(s)=e^{-cs}v_q(T-s)$. Then (1) becomes

$$w_q'(s)=-b_qw_q(s)+\eta(w_{q-1}(s)+w_{q+1}(s)),\qquad w_q(0)=1,$$

which is the same as

$$w_q(s)=e^{-b_qs}+\eta\int_0^se^{-b_q(s-u)}(w_{q-1}(u)+w_{q+1}(u))du.\tag{2}$$

*Existence.* Start from $w^{(0)}=0$ and let $w^{(n+1)}$ be the right side of (2) with $w^{(n)}$ in it. As $b_q\ge0$, the factor $e^{-b_q(s-u)}$ is at most $1$. By induction

$$0\le w_q^{(n+1)}(s)-w_q^{(n)}(s)\le\frac{(2\eta s)^n}{n!}.$$

So the sequence converges uniformly on $[0,T]$, for all $q$ at once. The limit is continuous, solves (2) and lies between $e^{-b_qs}\gt0$ and $e^{2\eta s}$. Since the right side of (2) can be differentiated, the limit solves the differential equation. Going back gives a positive bounded solution of (1).

*Uniqueness.* Let $d$ be the difference of two bounded solutions of (2), and let $|d_q(s)|\le K$ for all $q$ and $s$. Then

$$d_q(s)=\eta\int_0^se^{-b_q(s-u)}(d_{q-1}(u)+d_{q+1}(u))du,$$

and by induction $|d_q(s)|\le K\frac{(2\eta s)^n}{n!}$ for every $n$. The right side goes to $0$, so $d=0$.

## Part 3. No lower bound

*Theorem.* Let $v$ be any solution and $0\le t_0\lt T$. There is no $M$ with $\delta^b(t,q)\ge M$ and $\delta^a(t,q)\ge M$ for all $t$ in $[t_0,T]$ and all $q$.

*Proof.* Suppose there is one. Put $c=e^{k(M-C)}\gt0$. The bounds on the quotes say

$$v_{q-1}(t)\le\frac{1}{c}v_q(t),\qquad v_{q+1}(t)\le\frac{1}{c}v_q(t)\qquad(t_0\le t\le T,\ \text{all }q).\tag{3}$$

Let $L=T-t_0\gt0$.

*Upper bound.* By (1) and (3), as a function of $s=T-t$,

$$\frac{d}{ds}v_q(T-s)=-\beta_qv_q+\eta(v_{q-1}+v_{q+1})\le\left(\frac{2\eta}{c}-\beta_q\right)v_q.$$

So $v_q(T-s)e^{-(\frac{2\eta}{c}-\beta_q)s}$ does not increase in $s$. It starts at $1$, and therefore $v_q(t_0)\le e^{(\frac{2\eta}{c}-\beta_q)L}$.

*Lower bound.* The solution is positive, so $\frac{d}{ds}v_{q-1}(T-s)\ge-\beta_{q-1}v_{q-1}$. Hence $v_{q-1}(T-s)e^{\beta_{q-1}s}$ does not decrease. It starts at $1$, and therefore $v_{q-1}(t_0)\ge e^{-\beta_{q-1}L}$.

*Together.* By (3), $c\cdot v_{q-1}(t_0)\le v_q(t_0)$. Taking logarithms and using $\beta_{q-1}-\beta_q=k\mu-\alpha(2q-1)$,

$$\ln c\le\left(\frac{2\eta}{c}+k\mu-\alpha(2q-1)\right)L\qquad\text{for all }q.$$

As $\alpha L\gt0$, the right side goes to $-\infty$ when $q$ grows, and the left side is fixed. This is a contradiction. $\blacksquare$

## Part 4. The process goes below every level with a positive chance

*Theorem.* For every inventory $q_0$ at the start and every $M$ there are $q$ and $0\lt t_1\lt t_2\lt T$ such that, with a positive chance, the inventory is $q$ during $(t_1,t_2)$ and one of the two quotes is below $M$ all that time.

*Proof.* By Part 3 one of the quotes is below $M$ at some $t$ in $[0,T]$ and some $q$. For fixed $q$ the quotes are continuous in $t$, so the same quote is below $M$ on some open interval, and we can take $(t_1,t_2)$ inside it with $0\lt t_1\lt t_2\lt T$.

Let $n=|q-q_0|$. Consider the paths on which exactly $n$ trades happen up to $T$, all on the side that leads from $q_0$ to $q$, at times $\tau_1\lt\cdots\lt\tau_n$ with

$$\frac{i\cdot t_1}{n+2}\lt\tau_i\lt\frac{(i+1)t_1}{n+2}\qquad(i=1,\ldots,n).$$

All these times are before $t_1$, so the inventory is $q$ during $(t_1,t_2)$. With the quotes of the model, trades arrive at the rates $Ae^{-k\delta^b(t,q)}$ and $Ae^{-k\delta^a(t,q)}$. The density of such a path is the product of the rates of its $n$ trades at their times, times $e^{-R}$, where $R$ is the integral over $[0,T]$ of the sum of both rates along the path. Only the inventories between $q_0$ and $q$ occur. For each of these finitely many inventories the rates are continuous and positive on $[0,T]$. So they are at least some $m\gt0$, and their sum is at most some finite number $r$. Hence the density is at least $m^ne^{-rT}$, and the chance of these paths is at least

$$m^ne^{-rT}\left(\frac{t_1}{n+2}\right)^n\gt0.\qquad\blacksquare$$

So no single number bounds the quotes from below, not even outside a set of chance zero. The exact quotes without inventory limits are not admissible in the class of the paper.

*What stays open.* Whether these quotes are the best ones in a class that does not ask for a lower bound is not decided here. Neither is the question whether the best result within the class of the paper equals the value that the equations give.
