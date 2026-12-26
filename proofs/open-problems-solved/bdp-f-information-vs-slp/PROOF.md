# Neither class of information costs contains the other

Question: Bloedel, Denti and Pomatto, Modeling information acquisition: divergences, duality, and discrete choice, arXiv 2510.03482, version 2, page 7. This is a part of an answer. Claims 1 and 2 are in Lean, up to the results quoted from the papers.

## The two classes
There are two states. A test $P$ has signals $s$ with the chances $P_0(s)$ and $P_1(s)$ in the two states. Write $P_s=(P_0(s),P_1(s))$.

*f-information.* For a belief before the test let $f$ be a convex function of two variables with values in $[0,\infty]$, lower semicontinuous, with $f(1,1)=0$. Put $F(x,a)=af(x/a)$, with the limit for $a=0$. The cost is

$$I_f(P)=\min\left(\sum_sF(P_s,a_s)\ :\ a_s\ge0,\ \sum_sa_s=1\right).$$

*Sequential learning-proof.* By Theorem 1 of Bloedel and Zhong (arXiv 2511.05466) these are the costs that are monotone (a test that tells more costs no less) and subadditive (one test costs no more than two steps that lead to the same).

## Claim 1: a continuous cost that is sequential learning-proof and not f-information
Let $q$ be the belief in the first state, $H_1(q)=3|q-\frac{1}{4}|$, $H_2(q)=|q-\frac{1}{2}|$ and $H_3(q)=3|q-\frac{3}{4}|$. For a distribution of beliefs with the mean $m$ let $L_i$ be the mean of $H_i(q)$ minus $H_i(m)$, and $C=\max(L_1,L_2,L_3)$.

*It is sequential learning-proof.* Each $L_i$ is monotone, because $H_i$ is convex, and additive over two steps. So $C$ is monotone, and for two steps

$$C(\text{both})=\max_i\left(L_i(\text{first})+E L_i(\text{second})\right)\le C(\text{first})+E C(\text{second}).$$

This half is a case of Lemma B.3 of Bloedel and Zhong.

*It is not f-information.* Let the belief before the test be $\frac{1}{2}$. Look only at beliefs in $K$, the six points $0,\frac{1}{4},\frac{3}{8},\frac{5}{8},\frac{3}{4},1$. Let $N$ be the set of distributions $w$ on $K$ with mean $\frac{1}{2}$. Suppose that $C=I_f$ on $N$.

*Step 1.* The signal with the belief $q$ and the chance $w_q$ has $P_s=w_q\sigma_q$ with $\sigma_q=(2q,2(1-q))$. $F$ is convex and $F(rx,ra)=rF(x,a)$ for $r\gt0$. Let $W(n)$ be the minimum in the definition of $I_f$ with $n$ in place of $1$. $W$ is convex and lower semicontinuous, and $W(1)$ is finite. So $W(1)$ is the supremum over all numbers $\nu$ of $\inf_n(W(n)+\nu(n-1))$. This gives

$$I_f(w)=\sup_\nu A_\nu(w),\qquad A_\nu(w)=\sum_{q\in K}w_qG_\nu(q)-\nu,\qquad G_\nu(q)=\inf_{a\ge0}\left(F(\sigma_q,a)+\nu a\right).$$

For fixed $\nu$, $A_\nu(w)$ is linear in $w$ up to a constant. For fixed $w$ it is concave in $\nu$.

*Step 2.* Take the four distributions of this table.

| Beliefs and chances | $L_1$ | $L_2$ | $L_3$ |
|---|---|---|---|
| $0$ with $1/5$, $5/8$ with $4/5$ | $3/10$ | $1/5$ | $0$ |
| $1/4$ and $3/4$ with $1/2$ each | $0$ | $1/4$ | $0$ |
| $1$ with $1/5$, $3/8$ with $4/5$ | $0$ | $1/5$ | $3/10$ |
| $0$ and $1$ with $1/2$ each | $3/4$ | $1/2$ | $3/4$ |

For $i=1,2,3$ let $w_i$ be nine tenths of row $i$ plus one tenth of the uniform distribution on $K$. All its chances are positive. Let $v$ be a row and $t=\frac{1}{100}$. Then $w_-=(1-t)w_i+tv$ and $w_+=\frac{w_i-tv}{1-t}$ lie in $N$, and at $w_i$, $w_-$ and $w_+$ the largest of the three is $L_i$. By step 1 there is $\nu_i$ with $A_{\nu_i}(w_i)\ge C(w_i)-\delta$, where $\delta=\frac{1}{10000}$. The difference $D=L_i-A_{\nu_i}$ is at most $\delta$ at $w_i$ and not negative at $w_-$ and $w_+$. As it is linear up to a constant, $|D(v)|\le\frac{\delta}{t}=\frac{1}{100}$.

*Step 3.* One of $\nu_1,\nu_2,\nu_3$ lies between the other two, say $\nu_j=\theta\nu_i+(1-\theta)\nu_k$ with $0\le\theta\le1$. As $A_\nu(v)$ is concave in $\nu$, in every row

$$\theta L_i+(1-\theta)L_k\le L_j+\frac{1}{50}.$$

For $j=2$ the last row says $\frac{3}{4}\le\frac{1}{2}+\frac{1}{50}$, which is false. For $j=1$ and $i=2$ the second row gives $\theta\le\frac{2}{25}$, and then the left side of the third row is at least $\frac{3}{10}-\frac{1}{10}\cdot\frac{2}{25}$, more than $\frac{1}{50}$. The case $j=3$ is the same with the sides changed. So $C$ is not an f-information cost. $\blacksquare$

## Claim 2: an f-information cost that is not sequential learning-proof
This follows already from Example 2 of Bloedel, Denti and Pomatto. A natural case is the squared Hellinger cost, with

$$f(x_0,x_1)=p(\sqrt{x_0}-1)^2+(1-p)(\sqrt{x_1}-1)^2$$

for the belief $p$ before the test. With $c_s=p\sqrt{P_0(s)}+(1-p)\sqrt{P_1(s)}$ and two signals, the inequality of Cauchy and Schwarz gives

$$I_f(P)=2-2\sqrt{c_0^2+c_1^2}.$$

Let $p=\frac{1}{2}$. Full knowledge costs $2-\sqrt{2}$. A first test that leads to the beliefs $\frac{9}{25}$ and $\frac{16}{25}$ costs $2-\frac{7}{5}\sqrt{2}$, and full knowledge after it costs $2-\frac{2}{25}\sqrt{337}$. The two steps cost less than one, because $\sqrt{2}\gt\frac{7}{5}$ and $\sqrt{337}\gt18$ give

$$2-\frac{2}{5}\sqrt{2}-\frac{2}{25}\sqrt{337}\lt2-\frac{14}{25}-\frac{36}{25}=0.$$

So the cost is not subadditive. $\blacksquare$

## Claim 3: the classes share more than was known
For $f(x_0,x_1)=\frac{1}{2}|x_0-x_1|$ the sum in $I_f$ does not depend on the $a_s$, and

$$I_f(P)=\frac{1}{2}\sum_s|P_0(s)-P_1(s)|,$$

the total variation cost. Bloedel and Zhong show that it is sequential learning-proof and not uniformly posterior-separable (Theorem 5). So the classes share more than the uniformly posterior-separable costs. $\blacksquare$

## What is on paper only
The quoted results of Bloedel and Zhong, and that a convex $f$ gives a function $F$ with the properties used in step 1, are not in the Lean files. The file `Main.lean` also has an earlier example, a cost that is not continuous. The continuous example makes it unnecessary.
