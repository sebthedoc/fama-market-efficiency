# One reserve cannot back claims faster than the square root of the number of markets

Question: Li, Chaliasos and Xu, A Portfolio Underwriting AMM for Tail Liquidity in Rare-Event Prediction Markets, arXiv 2611.41626, version 1, Section 5.2, page 9. The file `Main.lean` proves the theorem and the corollary.

## Setting
$X_1,\dots,X_n$ are independent and equal to $1$ with the chance $p$, else $0$. The levels are $0\lt\sigma_1\lt\sigma_2\lt1$, and $0\lt p\lt\sigma_2$. For $u_1,\dots,u_n\ge0$ let $Y=u_1X_1+\dots+u_nX_n$ and $|u|=\sqrt{u_1^2+\dots+u_n^2}$. With $z^+=\max(z,0)$ put

$$T_\sigma(Y)=\min_h\left(h+\frac{1}{\sigma}E(Y-h)^+\right),\qquad f(u)=T_{\sigma_1}(Y)-T_{\sigma_2}(Y).$$

By Theorem 2 of the paper $U^\ast=\frac{1}{m}$, where $m$ is the least value of $f$ over all $u$ with sum one.

## Theorem
There is $c\gt0$, depending only on $p$, $\sigma_1$ and $\sigma_2$, with $f(u)\ge c|u|$ for every $n$ and every $u$.

*Corollary.* If the $u_j$ have sum one, then $|u|\ge\frac{1}{\sqrt n}$. So $U^\ast\le\frac{1}{c}\sqrt n$.

## Proof
Let $u\ne0$. Fix $t$ with $\max(\sigma_1,p)\lt t\lt\sigma_2$. Choose $q$ with $P(Y\gt q)\le t\le P(Y\ge q)$. Let $F=(Y-q)^+$ and $g=Y-EY$.

*Step 1: $f(u)\ge\left(\frac{1}{t}-\frac{1}{\sigma_2}\right)EF$.* By the choice of $q$, $h+\frac{1}{t}E(Y-h)^+$ is smallest at $h=q$. As $\sigma_1\lt t$, for every $h$

$$h+\frac{1}{\sigma_1}E(Y-h)^+\ge h+\frac{1}{t}E(Y-h)^+\ge q+\frac{1}{t}EF.$$

So $T_{\sigma_1}(Y)\ge q+\frac{1}{t}EF$, while $T_{\sigma_2}(Y)\le q+\frac{1}{\sigma_2}EF$.

*Step 2: $E[Fg]\ge p(t-p)|u|^2$.* Let $Y_j$ be $Y$ without the term $u_jX_j$. Then

$$E[(X_j-p)F]=p(1-p)E\left[(Y_j+u_j-q)^+-(Y_j-q)^+\right].$$

The bracket is never negative, and it is $u_j$ where $Y_j\ge q$. Let $a_j=P(Y_j\ge q)$. From $t\le P(Y\ge q)\le p+(1-p)a_j$ we get $(1-p)a_j\ge t-p$. So $E[(X_j-p)F]\ge p(t-p)u_j$. Multiply by $u_j$ and add. Here $p\lt\sigma_2$ is used, since it allows $t\gt p$.

*Step 3: $0\le F\le|g|+D|u|$ with $D=\frac{1}{1-t}$.* If $d=EY-q$ is positive, then $g\le-d$ has a chance of at least $1-t$. By the inequality of Chebyshev $1-t\le\frac{p(1-p)|u|^2}{d^2}$, so $d\le D|u|$. And $F\le|g|+d^+$.

*Step 4: $E[g^4]\le3|u|^4$.* Here $g$ is a sum of independent terms $u_j(X_j-p)$ with mean zero and size at most $u_j$. In $E[g^4]$ only the fourth powers and the products of two squares remain, and they add up to at most $3|u|^4$.

*Step 5: $EF\ge c_1|u|$.* For $K\ge1$ we have at every point

$$Fg\le K|u|F+\left(1+\frac{D}{K}\right)\frac{g^4}{K^2|u|^2}.$$

If $|g|\le K|u|$, the first term is enough. If $|g|\gt K|u|$, then $F\le\left(1+\frac{D}{K}\right)|g|$ by step 3, and $g^2\le\frac{g^4}{K^2|u|^2}$. Take means and use steps 2 and 4:

$$p(t-p)|u|^2\le K|u|EF+\frac{3}{K^2}\left(1+\frac{D}{K}\right)|u|^2.$$

Choose $K$ so large that the last factor before $|u|^2$ is at most $\frac{p(t-p)}{2}$. Then $EF\ge\frac{p(t-p)}{2K}|u|$.

*Step 6.* With step 1

$$f(u)\ge\left(\frac{1}{t}-\frac{1}{\sigma_2}\right)\frac{p(t-p)}{2K}|u|.$$

The numbers $t$, $D$ and $K$ depend only on $p$, $\sigma_1$ and $\sigma_2$. $\blacksquare$

## What is taken from the paper
That $U^\ast=\frac{1}{m}$ is Theorem 2 of the paper, and that $U^\ast$ is at least a constant times $\sqrt n$ is its Corollary 2. Neither is in the Lean file.
