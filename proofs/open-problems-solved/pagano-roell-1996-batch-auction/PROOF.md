# A batch auction can be cheaper at every trade size

The conjecture is from Marco Pagano and Ailsa Röell, Transparency and Liquidity, Journal of Finance 51(2), 1996, page 586. Part 1 gives an example with one uninformed trader. It is in the file `Whole.lean`, together with an example with two. Part 2 proves the same for every number of uninformed traders. Part 2 is on paper only.

## The two auctions

The value is $0$ on average. The insider knows it and orders $x$. Each of $m$ uninformed traders orders an amount, independently and with the same symmetric distribution. The market makers set the price equal to the expected value given what they see: all single orders without names in the transparent auction, only their sum in the batch auction. The cost of an uninformed trader per unit is the expected price, given the trader's own order.

## Part 1. One uninformed trader

| Order | $-2$ | $-1$ | $0$ | $1$ | $2$ |
|---|---|---|---|---|---|
| value when the insider orders this, $h(x)$ | $-1$ | $-\frac{1}{20}$ | $0$ | $\frac{1}{20}$ | $1$ |
| weight of the insider's order, $g(x)$, out of $37$ | $1$ | $10$ | $15$ | $10$ | $1$ |
| weight of the uninformed order, $f(u)$, out of $21$ | $5$ | $4$ | $3$ | $4$ | $5$ |

*Batch auction.* At the total $T$ the price is

$$P(T)=\frac{\sum_xg(x)f(T-x)h(x)}{\sum_xg(x)f(T-x)}.$$

This gives $P(0)=0$, $P(1)=\frac{1}{48}$, $P(2)=\frac{5}{118}$, $P(3)=\frac{13}{108}$, $P(4)=1$ and $P(-T)=-P(T)$. A buyer of $u$ units pays on average $\frac{1}{37}\sum_xg(x)P(u+x)$ for each.

*Transparent auction.* When the orders are $u$ and $x$, either may be the insider's. The price is

$$Q(u,x)=\frac{g(x)f(u)h(x)+g(u)f(x)h(u)}{g(x)f(u)+g(u)f(x)},$$

and a buyer of $u$ units pays on average $\frac{1}{37}\sum_xg(x)Q(u,x)$ for each.

*Result.*

| Order | batch | transparent |
|---|---|---|
| $1$ | $\frac{10651}{471528}\approx0.022588$ | $\frac{91}{3996}\approx0.022773$ |
| $2$ | $\frac{38839}{471528}\approx0.082368$ | $\frac{2147}{25974}\approx0.082660$ |

Sales are the mirror image, and an order of $0$ costs nothing. So the batch auction is strictly cheaper at every trade size. $\blacksquare$

## Part 2. Every number of uninformed traders

*Theorem.* Let $m\ge1$. Put

$$t_1=\frac{16m^4+80m^3+147m^2+117m+36}{(4m+3)(4m+5)(m^2+3m+3)},\qquad t_2=\frac{8m^5+52m^4+129m^3+147m^2+72m+9}{(m^2+3m+3)(8m^3+28m^2+27m+3)}.$$

Then $0\lt t_1\lt t_2\lt1$. Take $t$ with $t_1\lt t\lt t_2$ and a small $\epsilon\gt0$.

- Each uninformed trader orders $+1$ or $-1$ with probability $2\epsilon$ each, $+2$ or $-2$ with probability $\frac{m\epsilon}{3(m+1)}$ each, and otherwise $0$.
- The value is $+t$ or $-t$ with probability $3\epsilon$ each, and then the insider orders $+1$ or $-1$. It is $+1$ or $-1$ with probability $\epsilon$ each, and then the insider orders $+2$ or $-2$. Otherwise it is $0$, and the insider orders nothing.

If $\epsilon$ is small enough, the batch auction is strictly cheaper at every order other than $0$.

Both distributions are symmetric, and the insider's order is odd and increases with the value, as $0\lt t\lt1$. So the assumptions of the paper hold.

*The idea.* When orders are rare, a trader is mostly alone, and both auctions give the same price. The difference comes from the rare cases with one other order or with a sum that two orders could have made. These cases can be listed.

### Notation

Divide all probabilities of nonzero orders by $\epsilon$. The insider has the rates $g_1=3$ and $g_2=1$ and the values $h_1=t$ and $h_2=1$. All uninformed traders together have the rates

$$a_1=2m,\qquad a_2=\frac{m^2}{3(m+1)}.$$

For negative orders $g$ and $a$ are the same and $h$ changes its sign. Let $k=\frac{m-1}{m}$, so $ka_y$ is the rate of the $m-1$ others. Put $s_j=a_j+g_j$ and $p_j=\frac{g_jh_j}{s_j}$, with $p_{-j}=-p_j$. Up to terms of order $\epsilon$, $p_j$ is the price when the market makers see one single order $j$. For two nonzero orders $x,y$ put

$$N(x,y)=g_xa_yh_x+g_ya_xh_y,\qquad D(x,y)=ka_xa_y+g_xa_y+g_ya_x,\qquad r(x,y)=\frac{N(x,y)}{D(x,y)}.$$

Up to terms of order $\epsilon$, $r(x,y)$ is the price when they see the two orders $x$ and $y$: both may be uninformed, or one of them is the insider's.

### Step 1. The difference to first order

Take one uninformed trader who orders $u\in\lbrace1,2\rbrace$. Compare the price in the batch auction with the one in the transparent auction, case by case.

*All others order nothing.* This has a probability of $1-O(\epsilon)$. In the transparent auction the price is $\frac{N_1}{D_1}$, where $D_1=\epsilon(s_u+O(\epsilon))$ is the probability of a single order $u$ and $\frac{N_1}{D_1}=p_u+O(\epsilon)$. In the batch auction the sum $u$ can also come from two nonzero orders, or from three or more with a probability of $O(\epsilon^3)$. A pair $\lbrace x,y\rbrace$ with $x\ne y$ has the probability $\epsilon^2D(x,y)$ up to a factor $1+O(\epsilon)$, and a pair with $x=y$ half of this. For the sum $1$ the only pair is $\lbrace2,-1\rbrace$. For the sum $2$ it is $\lbrace1,1\rbrace$. So the batch price minus the transparent price is, up to $O(\epsilon^2)$,

$$\epsilon\frac{N(2,-1)-p_1D(2,-1)}{s_1}\quad\text{for }u=1,\qquad\epsilon\frac{N(1,1)-p_2D(1,1)}{2s_2}\quad\text{for }u=2.$$

*Exactly one other nonzero order $y$.* This has the probability $\epsilon b_y+O(\epsilon^2)$ with $b_y=ka_y+g_y$. The transparent price is $r(u,y)+O(\epsilon)$. The batch price depends on $u+y$. If the sum is $1$ or $2$ in absolute value, one single order explains it far better than two, and the price is $p_{u+y}+O(\epsilon)$. If the sum is $0$, the price is $0$, and $r(u,-u)=0$ too. If the sum is $3$ or $4$, only the pair itself makes it with two orders, and the price is $r(u,y)+O(\epsilon)$. So there is a difference only for $u=1$ with $y=1$ or $y=-2$, and for $u=2$ with $y=-1$.

*Two or more other nonzero orders.* This has a probability of $O(\epsilon^2)$, and all prices lie between $-1$ and $1$.

Put

$$q=r(2,-1),\quad r_0=r(1,1),\quad A=q-p_1,\quad B=p_2-r_0.$$

Note that $r(1,-2)=-q$. Adding up, the batch cost minus the transparent cost per unit, divided by $\epsilon$, tends to

$$\Delta_1=\left(\frac{D(2,-1)}{s_1}+b_2\right)A+b_1B\quad\text{for }u=1,$$

$$\Delta_2=-b_1A-\frac{D(1,1)}{2s_2}B\quad\text{for }u=2.$$

### Step 2. The limits written out

With the rates above and $j=m^2+3m+3$:

$$s_1=2m+3,\quad s_2=\frac{j}{3(m+1)},\quad p_1=\frac{3t}{2m+3},\quad p_2=\frac{3(m+1)}{j},\quad b_1=2m+1,\quad b_2=\frac{m^2+2m+3}{3(m+1)},$$

$$D(2,-1)=\frac{m(m+2)(2m+3)}{3(m+1)},\quad q=\frac{3(2m+2-mt)}{(2m+3)(m+2)},\quad D(1,1)=4m(m+2),\quad r_0=\frac{3t}{m+2}.$$

Hence

$$A=\frac{6(m+1)(1-t)}{(2m+3)(m+2)},\qquad B=\frac{3(m+1)}{j}-\frac{3t}{m+2},$$

$$\Delta_1=\frac{2(2m^2+4m+3)(1-t)}{(2m+3)(m+2)}+3(2m+1)\left(\frac{m+1}{j}-\frac{t}{m+2}\right),$$

$$\Delta_2=-\frac{6(2m+1)(m+1)(1-t)}{(2m+3)(m+2)}-18m(m+1)\left(\frac{(m+1)(m+2)}{j^2}-\frac{t}{j}\right).$$

### Step 3. Both limits are negative

Both are linear in $t$. Collecting terms gives

$$\Delta_1=-\frac{(4m+3)(4m+5)}{(m+2)(2m+3)}(t-t_1),\qquad\Delta_2=\frac{6(m+1)(8m^3+28m^2+27m+3)}{(m+2)(2m+3)j}(t-t_2).$$

So $\Delta_1\lt0$ for $t\gt t_1$ and $\Delta_2\lt0$ for $t\lt t_2$. There is room between the two, since

$$t_2-t_1=\frac{9(2m+3)(m^2+m+1)}{(4m+3)(4m+5)(m^2+3m+3)(8m^3+28m^2+27m+3)}\gt0.$$

Clearly $t_1\gt0$. The denominator of $t_2$ is $8m^5+52m^4+135m^3+168m^2+90m+9$, which is larger than its numerator, so $t_2\lt1$.

For $t_1\lt t\lt t_2$ both limits are negative. So for all small enough $\epsilon$ the batch auction is strictly cheaper for the orders $1$ and $2$, and by symmetry for $-1$ and $-2$. $\blacksquare$

*Figures.* For $m=1$ we have $t_1\approx0.8980$ and $t_2\approx0.9026$. For $m=4$ the two numbers are $0.97599$ and $0.97615$.
