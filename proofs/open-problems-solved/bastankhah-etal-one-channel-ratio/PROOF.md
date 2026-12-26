# A one-way payment channel with rejection: no better guarantee than about 2.62 for all fees

The question is Conjecture 1 of Bastankhah, Chatterjee, Maddah-Ali, Schmid, Svoboda and Yeo, arXiv:2209.11936v1, page 11. The file `Main.lean` proves both theorems below.

## Setting

Payments $x_1,x_2,\ldots\gt0$ come one by one. The channel is empty at the start. At each payment a rule may first refill any number of times. A refill with $F\ge0$ costs $F+f_1$. Then it accepts the payment, if the balance covers it, or rejects it at the cost $Rx+f_2$. A refill made after a decision can wait until the next payment, and this never makes an earlier cost higher. A rule is *$c$-competitive* if for every sequence and every $n$ its cost after $n$ payments is at most $c$ times the lowest cost of an allowed plan for these $n$ payments. A deterministic rule knows the payments so far. It may be made for the given fees.

*Theorem 1.* Let $c\lt2+\frac{\sqrt{5}-1}{2}$, $f_1\gt0$ and $R\ge0$. If $f_2\gt0$ is small enough, no deterministic rule is $c$-competitive.

*Theorem 2.* Let $f_1\gt0$, $R\ge1$ and $f_2\ge f_1$. Then there is a $2$-competitive deterministic rule.

## Proof of Theorem 1

*The idea.* All payments are equal and tiny. The rule must refill at some time, since rejecting for ever is too dear. We follow one number $s$ that measures how much room is left under the promise. After the first refill it is already below a negative threshold. From there it only falls, and each refill and each rejection makes it fall by a fixed amount. But it cannot fall for ever.

### Step 1. The numbers

Write $f$ for $f_1$. A $c$-competitive rule is also $c'$-competitive for $c'\gt c$. So we may assume $\frac{5}{2}\le c\lt2+\frac{\sqrt{5}-1}{2}$. The number on the right is the greater root of $(c-1)(c-2)=1$, so $(c-1)(c-2)\lt1$. Put

$$g=\frac{f}{c-1},\qquad G=g-(c-2)f=\frac{f\left(1-(c-1)(c-2)\right)}{c-1}\gt0.$$

Let all payments have the size $e$, and let $r=Re+f_2$ be the cost of one rejection. For small $f_2$ we can choose $e$ so small that

$$12r\le G\qquad\text{and}\qquad12fe\le Gr.\tag{1}$$

For $f_2\le\frac{G}{24}$ it is enough that $Re\le\frac{G}{24}$ and $12fe\le Gf_2$. As $G\lt g\le\frac{2}{3}f$, (1) gives $e\le\frac{r}{18}$. In particular $ce\lt\frac{r}{6}$, and $(c-1)ce\lt\frac{G}{12}$.

After $n$ payments the lowest cost is at most $nr$ (reject all) and at most $f+ne$ (refill once, accept all). Suppose a rule is $c$-competitive. Let $B_n$ be its balance and $J_n$ its cost after $n$ payments. Then for all $n$

$$J_n\le cnr\qquad\text{and}\qquad J_n\le c(f+ne).\tag{2}$$

Put

$$s_n=c(f+ne+B_n)-cg-J_n.$$

By (2) and $B_n\ge0$ we have $s_n\ge-cg$ for all $n$.

### Step 2. One payment

- *Accepted without a refill:* the balance falls by $e$ and the cost stays. So $s_{n+1}=s_n$.
- *Rejected without a refill:* $s_{n+1}=s_n+ce-r\lt s_n-\frac{5}{6}r$.
- *With a refill:* let $F$ be the sum of the money put in, at one or more refills. Then the cost rises by at least $F+f$, and

$$s_{n+1}\le s_n+(c-1)F-f,\tag{3}$$

whether the payment is then accepted or rejected. By (2) for $n+1$, $J_n+F+f\le c(f+(n+1)e)$. So $F\le s_n+cg-cB_n+ce-f\le s_n+cg+ce-f$. We put this into (3) and use $(c-1)cg=cf$:

$$s_{n+1}\le cs_n+(c-1)ce.$$

*If $s_n\le-G$, a refill gives $s_{n+1}\le s_n-G$.* For $cs_n\le s_n-(c-1)G\le s_n-\frac{3}{2}G$, and $(c-1)ce\lt\frac{G}{12}$.

### Step 3. The first refill

Before the first refill the channel is empty, so every payment is rejected. A first refill must come: otherwise $J_n=nr$ for all $n$, and as $r\gt ce$ this exceeds $c(f+ne)$ in the end, against (2).

Let it come at payment $n+1$, and let $q=nr$ be the cost so far. Then $B_n=0$ and $s_n=c(f+ne)-cg-q$, and $ne=\frac{qe}{r}$. We show $s_{n+1}\le-G$.

*Let $q\le f$.* Then $ne\le\frac{fe}{r}\le\frac{G}{12}$ by (1). The first bound in (2) for $n+1$ gives $F\le c(q+r)-q-f$. By (3)

$$s_{n+1}\le c(f+ne)-cg-q+(c-1)\left((c-1)q+cr-f\right)-f=cne-cg+c(c-2)q+(c-1)cr,$$

because $(c-1)^2-1=c(c-2)$ and the terms with $f$ cancel. Since $q\le f$, this is at most

$$-cG+\frac{cG}{12}+\frac{(c-1)cG}{12}=-cG\left(1-\frac{c}{12}\right)\lt-G.$$

*Let $q\gt f$.* The second bound in (2) for $n+1$ gives $F\le c(f+(n+1)e)-q-f$. By (3)

$$s_{n+1}\le c\left((c-1)f-g+cne-q\right)+(c-1)ce.$$

Here $cne-q=-q\left(1-\frac{ce}{r}\right)\le-f+\frac{cfe}{r}\le-f+\frac{cG}{12}$. So

$$s_{n+1}\le-cG\left(1-\frac{c}{12}\right)+\frac{G}{12}\lt-G.$$

In both cases the last inequality holds because $c\left(1-\frac{c}{12}\right)\gt1.9$ for $\frac{5}{2}\le c\lt2.62$.

### Step 4. The end

From then on $s\le-G$ for ever, by Step 2. Every refill lowers $s$ by at least $G$ and every rejection without a refill by at least $\frac{5}{6}r$, and $s$ never rises. As $s\ge-cg$, this happens only finitely often. So from some payment on, every payment is accepted without a refill. But then the balance falls by $e$ each time and becomes negative. This is a contradiction. $\blacksquare$

*Where the golden ratio comes from.* If the payments and rejection costs are infinitely small and the first refill comes at $q=f$, the largest allowed refill leads to $s=c\left((c-2)f-g\right)$. This is zero exactly if $(c-1)(c-2)=1$. Below this number the rule falls behind, and it can never catch up.

*If the whole balance is counted.* One could read the cost of a refill as the whole new balance and not only the money added. Then the rule pays at least as much. The two plans used in Step 1 pay the same, because one never refills and the other refills an empty channel. So Theorem 1 holds for this reading as well. This remark is on paper only.

## Proof of Theorem 2

*Every plan is dear.* If a plan rejects all of $n\ge1$ payments, it pays at least $\sum x_i+f_2\ge\sum x_i+f_1$, since $R\ge1$. If it accepts some, it refills at least once and puts in at least the sum of the accepted payments. For the rejected ones it pays at least their sum. So in both cases it pays at least $\Sigma_n+f_1$ with $\Sigma_n=x_1+\cdots+x_n$.

*The rule.* Accept every payment. Whenever the money put in so far is less than the sum of the payments up to the present one, refill so that the money put in becomes this sum plus $f_1$. This is the authors' rule for the case without rejection.

*Its cost.* Each refill puts in at least $f_1$: before it, the money put in is below the sum, and after it, it is the sum plus $f_1$. So the fees are at most the money put in. The money put in after $n$ payments is $\Sigma_m+f_1$ for some $m\le n$, so at most $\Sigma_n+f_1$. Hence the cost is at most $2(\Sigma_n+f_1)$, which is at most twice the cost of any plan. $\blacksquare$
