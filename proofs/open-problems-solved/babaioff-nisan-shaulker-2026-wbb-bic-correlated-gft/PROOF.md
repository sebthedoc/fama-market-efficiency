# Burning money cannot guarantee a share of the gains from trade when values are correlated

Question of Babaioff, Nisan and Shaulker, The Power and Limits of Money Burning in Bilateral Trade, arXiv 2611.05505, version 1, page 7. The file `Main.lean` proves the theorem.

## Setting
A seller with value $s$ and a buyer with value $b$ have the joint weights $w(s,b)$. A rule gives $x(s,b)$ in $[0,1]$, the payment $p_B(s,b)$ of the buyer and the amount $p_S(s,b)$ for the seller, with $\beta=p_B-p_S\ge0$ for every pair. The conditions, each multiplied by the probability of the own value, are

- for the buyer: $\sum_sw(s,b)\left(b\,x(s,b)-p_B(s,b)\right)$ is at least $0$ and at least $\sum_sw(s,b)\left(b\,x(s,b')-p_B(s,b')\right)$ for every other $b'$;
- for the seller: $\sum_bw(s,b)\left(p_S(s,b)-s\,x(s,b)\right)$ is at least $0$ and at least $\sum_bw(s,b)\left(p_S(s',b)-s\,x(s',b)\right)$ for every other $s'$.

*Theorem.* For every $\varepsilon\gt0$ there is a joint distribution of finitely many values that are not negative such that every rule has gains from trade of at most $\varepsilon$ times the first best.

## The distribution
Let $H_d=1+\frac{1}{2}+\dots+\frac{1}{d}$ and $k\ge1$. The sellers have the values $0,1,\dots,2k-1$ and the buyers $k,k+1,\dots,3k-1$. Up to one common factor, the weight of $(s,b)$ is $f(d)$ with the gap $d=b-s$ and

$$f(d)=\frac{1}{2}\ (d\le0),\qquad f(d)=\frac{H_d}{d(d+1)}\ (1\le d\le k),\qquad f(d)=0\ (d\gt k).$$

*$f$ never rises.* We have $f(1)=\frac{1}{2}=f(0)$. For $1\le d\lt k$, $f(d+1)\le f(d)$ says $dH_{d+1}\le(d+2)H_d$, which holds since $dH_{d+1}=dH_d+\frac{d}{d+1}\le dH_d+2H_d$.

## Step 1. One inequality without payments
Use only these conditions: buyer $b$ does not gain by reporting $b-1$, and the lowest buyer does not gain by staying out; seller $s$ does not gain by reporting $s+1$, and the highest seller does not gain by staying out. Add them all.

*Left side.* All true reports together give $\sum f(d)(d\,x-\beta)$, summed over all pairs.

*Right side.* The pair $(s,b)$ appears as the false report of buyer $b+1$ and of seller $s-1$. Both have the weight $f(d+1)$. The first contributes $(b+1)x-p_B$ and the second $p_S-(s-1)x$, together $(d+2)x-\beta$. At the edges one of the two may not exist. If there is no buyer $b+1$, then $b=3k-1$ and $d\ge k$. If there is no seller $s-1$, then $s=0$ and $d=b\ge k$. In both cases $f(d+1)=0$, so nothing is wrong. Hence

$$\sum f(d)(d\,x-\beta)\ge\sum f(d+1)\left((d+2)x-\beta\right).$$

With $c(d)=(d+2)f(d+1)-d\,f(d)$ this says

$$\sum c(d)\,x\le\sum\left(f(d+1)-f(d)\right)\beta\le0,\qquad(1)$$

since $\beta\ge0$ and $f$ never rises. The payments are gone, and burned money has not helped. The numbers are

- $c(d)=\frac{d+2}{2}-\frac{d}{2}=1$ for $d\le0$;
- $c(d)=\frac{H_{d+1}-H_d}{d+1}=\frac{1}{(d+1)^2}$ for $1\le d\lt k$;
- $c(k)=-k\,f(k)=-\frac{H_k}{k+1}$, and $c(d)=0$ for $d\gt k$.

So trade at every smaller gap has to be paid for by trade at the largest gap $k$.

## Step 2. An upper bound for every rule
Let $k+1=Tm$ with whole numbers $T,m\ge1$. The gains from trade, up to the common factor, are $G=\sum d\,f(d)\,x$. By (1)

$$G\le\sum x\left(d\,f(d)-H_km\,c(d)\right).$$

- For $d\le0$ the bracket is not positive.
- For $1\le d\lt k$ and $d+1\le m$ we have $d\,f(d)=\frac{H_d}{d+1}\le\frac{H_km}{(d+1)^2}$, so the bracket is not positive.
- For $m\le d\lt k$ the bracket is at most $\frac{H_d}{d+1}\le\frac{H_k}{m}$. There are fewer than $k$ such gaps, and $\frac{kH_k}{m}\le TH_k$.
- For $d=k$ the bracket is $\frac{H_k}{k+1}(1+H_km)\le\frac{H_k^2}{T}+\frac{H_k^2}{T}$, since $k+1=Tm\ge T$ and $H_k\ge1$.

Each seller meets each gap at most once, and there are $2k$ sellers. So

$$G\le2k\left(\frac{2H_k^2}{T}+TH_k\right).\qquad(2)$$

## Step 3. The first best
Each of the $k$ sellers with $s\ge k$ meets all gaps $1,\dots,k$, since $s+1\ge k$ and $s+k\le3k-1$. So the first best is at least $k\sum_{d=1}^k\frac{H_d}{d+1}$. Now

$$H_{d+1}^2-H_d^2=\frac{2H_d}{d+1}+\frac{1}{(d+1)^2}\le\frac{3H_d}{d+1}.$$

Summing over $d$ gives $\sum_{d=1}^k\frac{H_d}{d+1}\ge\frac{H_{k+1}^2-1}{3}$. If $H_k\ge2$, this is at least $\frac{H_k^2}{6}$. So the first best is at least $\frac{kH_k^2}{6}$.

## Step 4. The choice
By (2) and step 3 the share is at most $\frac{24}{T}+\frac{12T}{H_k}$. Take $T\ge\frac{48}{\varepsilon}$ and then $m$ so large that $H_k\ge\frac{24T}{\varepsilon}$. Then $H_k\ge2$ if $\varepsilon\le1$, which we may assume, and the share is at most $\frac{\varepsilon}{2}+\frac{\varepsilon}{2}=\varepsilon$. $\blacksquare$

## Why it works
A buyer who names one step less and a seller who names one step more both make the gap look one step smaller. Money burned at a pair is a loss for the true pair with weight $f(d)$ and for a false report with weight $f(d+1)$. The second is never larger, so burning costs at least as much as it deters. The first best is spread over all sizes of the gap, about $\log k$ scales, and (1) leaves trade only near the top.

## Example
For $k=100$, (1) allows most if trade is filled up from the largest gap down. This gives at most $77.3$ percent of the first best. For $k=10^4$ it is $58.1$ and for $k=10^6$ it is $47.2$ percent.
