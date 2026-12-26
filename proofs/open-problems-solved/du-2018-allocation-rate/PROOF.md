# An allocation rule cannot beat the logarithm

The question comes from Songzi Du, Robust Mechanisms Under Common Valuation, Econometrica 86(5), 2018, page 1582. The files `Differentiable.lean` and `Main.lean` prove Theorem 1 and Theorem 2.

## The statements

Let $N\ge1$ and let $M=[0,1]^N$ be the closed cube. An allocation rule is a function $q$ from $M$ to $\mathbb{R}^N$ with

$$q_i\ge0,\qquad\sum_iq_i\le1,\qquad q_i(m)=0\ \text{ if }m_i=0.$$

Let $L$ be a number with

$$\sum_i\frac{\partial q_i}{\partial m_i}(m)\ge L\qquad\text{for all }m\in[0,1)^N.\tag{1}$$

The greatest such $L$ is $\frac{1}{A_N}$. At $m_i=0$ the derivative is the right derivative.

*Theorem 1.* If $q$ is differentiable at every point of $M$, then $L\le2e(\log N+1)$.

*Theorem 2.* The same holds if the derivatives in (1) are only right derivatives, $q$ is measurable, and for some number $K$ each $q_i(m)+Km_i$ is nondecreasing in $m_i$.

In Theorem 1 differentiable means: in all variables together, at points of the boundary relative to $M$. Nothing is assumed on the size or the continuity of the derivatives. No condition on the slopes at $m_i=1$ is used.

*The idea.* Draw the demands at random, with few of them near $1$. An integration by parts turns the average of the slopes into an average of the shares $q_i$, each with a weight. The shares add up to at most $1$. So the average is at most the average of the greatest weight, and the greatest of $N$ random weights is of the order $\log N$.

## Step 1. The random demands

Let $k\ge1$ be a whole number, to be chosen at the end, and for $0\le t\le1$ let

$$g(t)=(k+1)(1-t)^k,\qquad h(t)=-g'(t)=(k+1)k(1-t)^{k-1}.$$

Then $\int_0^1g=1$, $g(1)=0$ and $h(t)=\frac{k}{1-t}g(t)$ for $t\lt1$. Let the demands $m_1,\ldots,m_N$ be independent with the density $g$. Their joint density is $W(m)=\prod_jg(m_j)$. Write $W_i(m)=\prod_{j\ne i}g(m_j)$, so that $\frac{\partial W}{\partial m_i}=-W_i(m)h(m_i)$.

We show in both theorems

$$L\le\int_M\sum_iq_i(m)W_i(m)h(m_i)dm.\tag{2}$$

## Step 2. Proof of (2) for differentiable rules

Let $F_i=Wq_i$. The field $F=(F_1,\ldots,F_N)$ is differentiable at every point of $M$, with the divergence

$$\mathrm{div}F=W\sum_i\frac{\partial q_i}{\partial m_i}-\sum_iq_iW_ih(m_i).$$

Let

$$\varphi=LW-\sum_iq_iW_ih(m_i).$$

This function is continuous on $M$, because $q$ is. And $\mathrm{div}F\ge\varphi$ at every point of $M$: on $[0,1)^N$ by (1), and if some $m_j=1$ then $W=0$ and both sides are equal.

For a cube $Q$ in $M$ let $\Phi(Q)$ be the flow of $F$ out of $Q$, that is, the sum over $i$ of the integral of $F_i$ over the upper face in direction $i$ minus that over the lower face. These integrals exist, since $F$ is continuous.

*Lemma.* $\Phi(M)\ge\int_M\varphi$.

If $\mathrm{div}F$ were integrable, this would be the usual divergence theorem. It need not be, so we argue directly.

*Proof.* Let $\Delta(Q)=\Phi(Q)-\int_Q\varphi$, and suppose $\Delta(M)=-\varepsilon$ with $\varepsilon\gt0$. If a cube is cut into $2^N$ equal cubes, the values of $\Delta$ add up, because the flows through inner faces cancel. So one of the small cubes has $\Delta\le-\varepsilon$ times its volume. Cut this one again, and so on. We get cubes $Q_1\supset Q_2\supset\ldots$ with the sides $\ell_n=2^{-n}$ and

$$\Delta(Q_n)\le-\varepsilon\ell_n^N.\tag{3}$$

They shrink to a point $x\in M$. As $F$ is differentiable at $x$, for $y\in Q_n$

$$F(y)=F(x)+DF(x)(y-x)+\rho(y),\qquad|\rho(y)|\le\eta_n\ell_n,\quad\eta_n\to0.$$

The flow of the first two terms out of $Q_n$ is $\mathrm{div}F(x)\ell_n^N$. The flow of $\rho$ through the $2N$ faces is at most $2N\eta_n\ell_n\cdot\ell_n^{N-1}$. So $\Phi(Q_n)=(\mathrm{div}F(x)+o(1))\ell_n^N$. As $\varphi$ is continuous, $\int_{Q_n}\varphi=(\varphi(x)+o(1))\ell_n^N$. Hence $\Delta(Q_n)/\ell_n^N\to\mathrm{div}F(x)-\varphi(x)\ge0$, against (3). $\square$

*The flow out of $M$ is zero.* On the lower face in direction $i$ we have $m_i=0$, so $q_i=0$ and $F_i=0$. On the upper face $m_i=1$, so $W=0$ and $F_i=0$.

So $0\ge\int_M\varphi$. Since $\int_MW=1$, this is (2).

## Step 3. Proof of (2) for rules with kinks

Fix $i$ and the other demands, and let $f(t)$ be $q_i$ as a function of $m_i=t$. Then $f(0)=0$, and $f(t)+Kt$ is nondecreasing. By Lebesgue's theorem it has a derivative at almost every $t$, which must be $f'(t)+K$ with the right derivative $f'$, and

$$\int_0^t(f'(u)+K)du\le f(t)+Kt.$$

As $g(1)=0$ and $h=-g'\ge0$, integration by parts gives

$$\int_0^1g(t)(f'(t)+K)dt=\int_0^1h(t)\int_0^t(f'(u)+K)du dt\le\int_0^1h(t)(f(t)+Kt)dt.$$

For the terms with $K$ both sides are equal, since $\int_0^1g=\int_0^1th(t)dt$. So

$$\int_0^1g(t)f'(t)dt\le\int_0^1h(t)f(t)dt.$$

Multiply by $W_i$, integrate over the other demands and add over $i$. With (1) this gives (2).

## Step 4. The greatest weight

By $h(t)=\frac{k}{1-t}g(t)$, the right side of (2) is the expected value of $\sum_iq_i\frac{k}{1-m_i}$. Since $q_i\ge0$ and $\sum_iq_i\le1$,

$$L\le k\mathrm{E}\left[\max_ia_i\right],\qquad a_i=\frac{1}{1-m_i}.$$

By Jensen's inequality, and since the $k$-th power of the greatest number is at most the sum of all $k$-th powers,

$$\mathrm{E}\left[\max_ia_i\right]\le\left(\mathrm{E}\left[\max_ia_i^k\right]\right)^{1/k}\le\left(\sum_i\mathrm{E}\left[a_i^k\right]\right)^{1/k}.$$

Here $\mathrm{E}[a_i^k]=\int_0^1(1-t)^{-k}(k+1)(1-t)^kdt=k+1$. So for every whole number $k\ge1$

$$L\le k\left(N(k+1)\right)^{1/k}.\tag{4}$$

## Step 5. The choice of $k$

Let $k$ be the greater of $1$ and $\log N$ rounded up. Then

- $k\le\log N+1$;
- $N^{1/k}=\exp\left(\frac{\log N}{k}\right)\le e$, because $\log N\le k$;
- $(k+1)^{1/k}\le2$, because $k+1\le2^k$.

So (4) gives $L\le2e(\log N+1)$. $\blacksquare$

## How good the bound is

*Du's rule.* Let $m_1\ge m_2\ge\ldots\ge m_N$ and $m_{N+1}=0$. Bidder $i$ gets

$$q_i(m)=\sum_{j=i}^N\frac{m_j-m_{j+1}}{j},$$

and likewise for every other order. If the demands differ, bidder $i$ has the slope $\frac{1}{i}$ in the own demand. At equal demands the right derivatives are at least as large. So $\frac{1}{A_N}=1+\frac{1}{2}+\ldots+\frac{1}{N}\ge\log N$ (Du). The rule has kinks at equal demands and is nondecreasing in the own demand, so Theorem 2 covers it with $K=0$. It shows that the logarithm in both theorems is needed, and that at most the constant can be improved.

*A differentiable example.* For $N=2$ and $\delta\gt0$ let $s(x)=\frac{1}{2}(x+\sqrt{x^2+\delta^2})$ and, with $j$ the other bidder,

$$q_i(m)=\frac{m_i+s(m_i-m_j)-s(-m_j)}{2+\delta}.$$

Since $s$ is increasing, $q_i\ge0$, and $q_i=0$ if $m_i=0$. Since $s(x)+s(-x)=\sqrt{x^2+\delta^2}\le|x|+\delta$ and $s\gt0$, $q_1+q_2\le\frac{2\max(m_1,m_2)+\delta}{2+\delta}\le1$. And $s'(x)+s'(-x)=1$, so the two own slopes add up to $\frac{3}{2+\delta}$ everywhere. As $\delta\to0$ this tends to $\frac{3}{2}$, the value of Du's rule for two bidders.

## What is not covered

Rules with right derivatives only whose slopes are not bounded below satisfy the conditions of neither theorem. The bound is on $\frac{1}{A_N}$. It does not say that the convergence rate of the revenue guarantee in the paper cannot improve, since there a constant factor in $\frac{1}{A_N}$ matters.
