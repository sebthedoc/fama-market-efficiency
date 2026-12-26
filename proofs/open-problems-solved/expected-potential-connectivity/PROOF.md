# The expected potential does not increase with the number of neighbours

The question comes from Yifei Zhang and Marcos M. Vasconcelos, arXiv:2309.16931v1, Remark 2 on page 7. The file `Main.lean` proves the theorem.

## Setting

There are $N$ agents. In the network $G$ each has $K\ge1$ neighbours, and in the network $H$ each has $L\gt K$. A pattern is a vector $a\in\lbrace0,1\rbrace^N$. Let $s(a)=\sum_ia_i$ be the number of those who join, and let $\ell(a)=\sum_i\sum_{j\text{ next to }i}a_ia_j$, which counts each link between two who join twice. For the network $G$ and $\theta\gt0$ the potential and the long-run probabilities are

$$\hat{\Phi}(a)=-\frac{K\theta}{N}s(a)+\frac{\ell(a)}{2K},\qquad\mu(a)=\frac{e^{\beta\hat{\Phi}(a)}}{\sum_be^{\beta\hat{\Phi}(b)}}.$$

For $H$ the same holds with $L$ in place of $K$. We write $E_G(\beta)$ and $E_H(\beta)$ for the expected values of the potential.

*Theorem.* Let $\theta\gt0$ and $1\le K\lt L$.

1. There is $\varepsilon\gt0$ with $E_H(\beta)\lt E_G(\beta)$ for $0\le\beta\lt\varepsilon$.
2. If $L\le\frac{N}{2\theta}$, then $E_H(\beta)\lt E_G(\beta)$ for all $\beta\gt\frac{2^N}{(L-K)\theta}$.

For $L=K+1$ the condition in 2 is the range of the conjecture, $K\le\frac{N}{2\theta}-1$. So the conjecture fails for every pair of networks in its range. The networks need not be connected, and neither has to contain the other.

*The idea.* If everybody chooses at random, half of the agents join and a quarter of the links are active. The gain from links is then the same for every number of neighbours, but the cost grows with it. If everybody chooses almost exactly, all join. Again the gain is the same and the cost is greater with more neighbours.

## Part 1. Small $\beta$

For $\beta=0$ all patterns have the same probability. So each $a_i$ has the mean $\frac{1}{2}$, and for $i\neq j$ the product $a_ia_j$ has the mean $\frac{1}{4}$. There are $NK$ ordered pairs of neighbours. Therefore

$$E_G(0)=-\frac{K\theta}{N}\cdot\frac{N}{2}+\frac{1}{2K}\cdot\frac{NK}{4}=\frac{N}{8}-\frac{K\theta}{2},\qquad E_H(0)=\frac{N}{8}-\frac{L\theta}{2}\lt E_G(0).$$

Both expected values are continuous in $\beta$, so the inequality holds up to some $\varepsilon\gt0$.

## Part 2. Large $\beta$

*The largest potential.* Each agent has $K$ neighbours, so $\ell(a)\le Ks(a)$ (Lemma 2 of the article). Hence

$$\hat{\Phi}(a)\le s(a)\left(\frac{1}{2}-\frac{K\theta}{N}\right).\tag{1}$$

If $K\theta\le\frac{N}{2}$, the right side is greatest for $s(a)=N$. For the pattern $\mathbf{1}$, in which all join, there is equality. So the largest potential is

$$\hat{\Phi}(\mathbf{1})=\frac{N}{2}-K\theta.$$

The same holds for $H$ with $L$. In particular $E_H(\beta)\le\frac{N}{2}-L\theta$ for every $\beta$.

*A bound from below.* Let $g(a)=\hat{\Phi}(\mathbf{1})-\hat{\Phi}(a)\ge0$. The sum in the denominator of $\mu$ is at least its term for $\mathbf{1}$, so $\mu(a)\le e^{-\beta g(a)}$. Since $ye^{-y}\le1$ for all $y\ge0$,

$$\hat{\Phi}(\mathbf{1})-E_G(\beta)=\sum_ag(a)\mu(a)\le\sum_ag(a)e^{-\beta g(a)}\le\frac{2^N}{\beta}.\tag{2}$$

*Together.*

$$E_G(\beta)-E_H(\beta)\ge\left(\frac{N}{2}-K\theta-\frac{2^N}{\beta}\right)-\left(\frac{N}{2}-L\theta\right)=(L-K)\theta-\frac{2^N}{\beta},$$

and this is positive for $\beta\gt\frac{2^N}{(L-K)\theta}$. $\blacksquare$

## Other measures of what the group earns

These two statements for large $\beta$ are in Lean as well. Let $L\le\frac{N}{2\theta}$.

*The potential with its constant.* The authors first define $\Phi=\hat{\Phi}+\frac{K\theta}{2}$. The largest values are $\frac{N-K\theta}{2}$ and $\frac{N-L\theta}{2}$. By (2) the expected value of $\Phi$ is smaller for $H$ for all $\beta\gt\frac{2\cdot2^N}{(L-K)\theta}$.

*The sum of what all earn.* Agent $i$ earns $a_i\left(\frac{1}{K}\sum_{j\text{ next to }i}a_j-\frac{K\theta}{N}\right)$. So the sum over all agents is $W(a)=\frac{\ell(a)}{K}-\frac{K\theta}{N}s(a)$. As above, $W(a)\le s(a)\left(1-\frac{K\theta}{N}\right)$, and the largest value is $W(\mathbf{1})=N-K\theta$. Moreover $W=2\hat{\Phi}+\frac{K\theta}{N}s$, so

$$W(\mathbf{1})-W(a)=2g(a)+\frac{K\theta}{N}(N-s(a)).$$

By (1), $g(a)\ge(N-s(a))\left(\frac{1}{2}-\frac{K\theta}{N}\right)\ge(N-s(a))\frac{\theta}{N}$, because $K+1\le L\le\frac{N}{2\theta}$. So the last term is at most $Kg(a)$, and $W(\mathbf{1})-W(a)\le(2+K)g(a)$. As in (2), the expected value of $W$ for $G$ is at least $N-K\theta-\frac{(2+K)2^N}{\beta}$. For $H$ it is at most $N-L\theta$. So it is smaller for $H$ for all $\beta\gt\frac{(2+K)2^N}{(L-K)\theta}$.

## Remarks, on paper only

*An odd number of agents.* Then $K$ must be even, and the next number of neighbours is $L=K+2$. It can lie just above $\frac{N}{2\theta}$ although $K\le\frac{N}{2\theta}-1$. Part 1 does not use the bound on $L$. For part 2, (1) for $H$ now gives $\hat{\Phi}\le0$ for all patterns, so $E_H(\beta)\le0$. And $E_G(\beta)$ comes close to $\frac{N}{2}-K\theta\ge\theta\gt0$ by (2). So $E_H(\beta)\lt E_G(\beta)$ for all large $\beta$ in this case too.

*Between small and large $\beta$ the order can turn.* We have $E_G(\beta)=\frac{d}{d\beta}\log Z_G(\beta)$, where $Z_G(\beta)=\sum_ae^{\beta\hat{\Phi}(a)}$. Let $\theta=0$ and let both networks be connected. Then $\mathbf{1}$ and only $\mathbf{1}$ has the largest potential, $\frac{N}{2}$. So $\log Z_G(\beta)-\frac{\beta N}{2}$ goes to $0$ as $\beta$ grows, and $Z_G(0)=2^N$. The same holds for $H$. Hence

$$\int_0^\infty\left(E_G(\beta)-E_H(\beta)\right)d\beta=0.$$

At $\beta=0$ the two expected values are equal for $\theta=0$. The derivative there is the variance of $\hat{\Phi}$ when all patterns are equally likely, $\frac{N}{16}+\frac{N}{32K}$ for $G$, and this is smaller for $H$. So $E_G-E_H$ is positive for small $\beta\gt0$, and it must be negative somewhere later. By continuity this remains so for very small $\theta\gt0$. For $N=6$, the ring and the network of two groups of three, $\theta=0.001$ and $\beta=3$, the computed difference $E_H-E_G$ is about $0.0106$.
