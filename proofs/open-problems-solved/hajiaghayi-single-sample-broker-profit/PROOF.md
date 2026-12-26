# One sample from each side is not enough for a broker

Question of Hajiaghayi, Peng and Shin, Single-Sample Bilateral Trade with a Broker, arXiv 2603.03016, version 1, Section 5, page 19. The file `Main.lean` proves the theorem.

## Setting
The buyer's value has the distribution function $F$ and the seller's cost $G$, and they are independent. A broker names the price $p$ to the buyer and $q$ to the seller. There is a trade if the value is at least $p$ and the cost at most $q$. The mean profit is

$$\text{Pro}(p,q)=(p-q)(1-F(p))G(q)\quad\text{if }q\le p,\qquad\text{Pro}(p,q)=0\quad\text{if }q\gt p.$$

With fixed prices nobody gains by a false report, and nobody loses by taking part. So the best profit $\text{Pro}^{\ast}$ of a broker who knows both distributions is at least $\text{Pro}(p,q)$ for all fixed $p$ and $q$.

The broker of the paper draws one sample $p$ from $F$ and one sample $q$ from $G$ and names these. The mean profit is $E[\text{Pro}(p,q)]$. For $F=G$ footnote 7 of the paper has a second version, with $\max(p,q)$ for the buyer and $\min(p,q)$ for the seller.

## Theorem
*For every $c\gt0$ there is a bounded and continuous distribution $F=G$ for which both versions of the rule earn less than $c\cdot\text{Pro}^{\ast}$.*

## Proof
Let $0\lt\varepsilon\lt\frac{1}{2}$ and $\delta=\varepsilon^2$. With the chance $1-\varepsilon$ a value is uniform on $[0,\delta]$ (a low value), and with the chance $\varepsilon$ it is uniform on $[1,1+\delta]$ (a high value). This distribution has a bounded density. Its distribution function has $F(\delta)=F(1)=1-\varepsilon$.

*The best profit.* The fixed prices $1$ and $\delta$ earn

$$\text{Pro}(1,\delta)=(1-\delta)\varepsilon(1-\varepsilon)\ge\frac{3}{4}\cdot\varepsilon\cdot\frac{1}{2}=\frac{3}{8}\varepsilon.$$

*The first version of the rule.* There are four cases for the two samples.

- Both low or both high. Then $p-q\le\delta$, so the profit is at most $\delta=\varepsilon^2$. The two cases together have a chance of at most $1$.
- $p$ low and $q$ high. Then $p\lt q$, and the profit is zero.
- $p$ high and $q$ low. This has the chance $\varepsilon(1-\varepsilon)$. The spread is at most $1+\delta$. The buyer agrees only with a high value, so with a chance of at most $\varepsilon$, and the seller with a chance of at most $1-\varepsilon$. So this case adds at most $(1+\varepsilon^2)\varepsilon^2(1-\varepsilon)^2$.

Here $(1+\varepsilon^2)(1-\varepsilon)^2\le(1+\varepsilon)(1-\varepsilon)^2\le1$, since $(1+\varepsilon)(1-\varepsilon)\le1$. So

$$E[\text{Pro}(p,q)]\le2\varepsilon^2.$$

*The second version.* For $p\ne q$ one of $\text{Pro}(p,q)$ and $\text{Pro}(q,p)$ is zero, and the other is $\text{Pro}(\max(p,q),\min(p,q))$. So the second version earns $E[\text{Pro}(p,q)]+E[\text{Pro}(q,p)]$, which is twice the first, at most $4\varepsilon^2$.

*Together.* The shares are at most

$$\frac{2\varepsilon^2}{\frac{3}{8}\varepsilon}=\frac{16}{3}\varepsilon\qquad\text{and}\qquad\frac{4\varepsilon^2}{\frac{3}{8}\varepsilon}=\frac{32}{3}\varepsilon.$$

For $\varepsilon$ smaller than $\frac{3c}{32}$ and $\frac{1}{2}$ both are less than $c$. $\blacksquare$

*Why the samples miss the profit.* The good case needs a high value for the buyer, which has the chance $\varepsilon$. A broker who knows the distributions waits for it with the right prices. A broker with one sample needs a high value twice, once in the sample and once in the trade, which has the chance $\varepsilon^2$.

## Exact numbers
The paper's Lemma 4.1 says that the first version earns $\frac{1}{4}\int F(x)^2(1-F(x))^2dx$ if $F=G$. For our distribution both this formula and the double integral over the samples were computed in exact fractions, and they agree:

- $\varepsilon=\frac{1}{4}$: fixed prices earn $0.1758$, the two versions $0.0091$ and $0.0182$.
- $\varepsilon=\frac{1}{10}$: fixed prices earn $0.0891$, the two versions $0.0021$ and $0.0042$.
- $\varepsilon=\frac{1}{100}$: fixed prices earn $0.0099$, the two versions $0.000025$ and $0.000051$.

In the example with euros all values are multiplied by $100$, and $\varepsilon=\frac{1}{10}$.
