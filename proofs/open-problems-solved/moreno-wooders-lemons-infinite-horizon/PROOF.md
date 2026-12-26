# Payoffs in a market for lemons that is open for ever

The conjecture is from Diego Moreno and John Wooders, Dynamic markets for lemons, Theoretical Economics 11, 2016, page 617, footnote 8. The file `Main.lean` proves the theorem and checks the example.

## The market

A good of quality $\tau\in\lbrace H,L\rbrace$ is worth $u^\tau$ to a buyer and costs its seller $c^\tau$, with $u^H\gt c^H\gt u^L\gt c^L\ge0$. The dates are $1,2,\ldots$ without end. At date $t$ there are $m_t^H$ and $m_t^L$ sellers left, and $q_t$ is the share of high quality among them. At the start

$$q_1u^H+(1-q_1)u^L\lt c^H.\tag{1}$$

At each date a buyer and a seller meet with the chance $\alpha$. The buyer names a price. Offers at date $t$ have a distribution $\lambda_t$ on $[0,\infty)$. Those who trade leave. The others go on to the next date, and gains there count with the factor $\delta\lt1$.

*Values.* $V_t^H$, $V_t^L$ and $V_t^B$ are the values of the two kinds of sellers and of a buyer at date $t$. A seller accepts prices from the reservation price $r_t^\tau=c^\tau+\delta V_{t+1}^\tau$ on, so

$$V_t^\tau=\delta V_{t+1}^\tau+\alpha\int\max(p-r_t^\tau,0) d\lambda_t(p).\tag{2}$$

A buyer who offers $p$ gets

$$\alpha\left(q_tI_H(u^H-p)+(1-q_t)I_L(u^L-p)\right)+\left(1-\alpha(q_tI_H+(1-q_t)I_L)\right)\delta V_{t+1}^B,\tag{3}$$

where $I_\tau$ is $1$ if $p\ge r_t^\tau$ and $0$ otherwise. $V_t^B$ is the greatest value of (3), and in equilibrium almost every offer reaches it. Such offers are called *optimal*. Finally $\delta^nV_{t+n}\to0$ as $n\to\infty$ for all three values. We use this so often that we give it a name: values *do not explode*. For example, $V_s\le\delta V_{s+1}$ at all dates $s\ge t$ and $V_t\gt0$ cannot both hold.

*Notation.* Let $a=u^L-c^L$, $\Delta=c^H-c^L$, $\eta=u^H-c^H$, $\bar{\rho}=\frac{a}{\Delta}$, $\hat{\rho}=\frac{\bar{\rho}}{\alpha\delta}$ and $\kappa=1-\frac{\bar{\rho}}{\delta}=1-\alpha\hat{\rho}$. Let $W_t=q_tu^H+(1-q_t)u^L-c^H$ be the gain from a trade at the price $c^H$ with an average seller. Of the conditions (F.1) and (F.2) of the paper we use

$$\hat{\rho}\lt1\qquad\text{and}\qquad\frac{c^H-c^L}{u^H-c^L}\lt\frac{\kappa q_1}{\kappa q_1+(1-\alpha)(1-q_1)}.\tag{4}$$

The first is a part of (F.1) and the second is (F.2).

*Theorem.* If (4) holds, then $V_1^B=0$, $V_1^H=0$ and $V_1^L=u^L-c^L$ in every equilibrium.

*The idea.* Suppose buyers gain something at the first date. Then they must go on gaining, and bad goods keep leaving faster than good ones, so in the end almost all goods that are left are good. But then buyers compete with their own future: a buyer who will gain nearly $\eta$ tomorrow has no reason to accept less than $\eta$ today, and each date would have to be better than the one before. This cannot go on.

## Step 1. Sellers

All sellers' values are at least $0$: by (2), $V_t\ge\delta V_{t+1}\ge\delta^nV_{t+n}\to0$.

*The two reservation prices.* Let $D_t=V_t^L-V_t^H$. Then $r_t^H-r_t^L=\Delta-\delta D_{t+1}$. If this is at least $0$, then the two integrands in (2) differ by at most $\Delta-\delta D_{t+1}$, so $D_t\le(1-\alpha)\delta D_{t+1}+\alpha\Delta\le\Delta$. If it is negative, then $D_t\le\delta D_{t+1}$ and $D_{t+1}\gt\frac{\Delta}{\delta}\gt\Delta$. So if $D_t\gt\Delta$ at some date, then $D_s\le\delta D_{s+1}$ at all dates from then on, and $D$ would explode. Hence $D_t\le\Delta$ always, and $r_t^H-r_t^L\ge(1-\delta)\Delta\gt0$.

*High quality gains nothing.* An offer above $r_t^H$ is accepted by both kinds, as $r_t^H$ is, and costs more. So it is not optimal, and (2) gives $V_t^H=\delta V_{t+1}^H$. Since values do not explode, $V_t^H=0$ and $r_t^H=c^H$ at all dates.

## Step 2. Buyers

*$V_t^B\ge0$.* The offer $0$ is either refused, which gives $\delta V_{t+1}^B$, or accepted by low quality only, which gives an average of $u^L\gt0$ and $\delta V_{t+1}^B$. So if $V_t^B\lt0$, then $\delta V_{t+1}^B\le V_t^B\lt0$, and this repeats without end. Values would explode.

*$V_t^B\ge\delta V_{t+1}^B$.* If $r_t^L\gt0$, a buyer can make an offer that is refused. If $r_t^L=0$, then $c^L=0$ and $V_{t+1}^L=0$. By (2) all later offers are then $0$ and all later reservation prices of low quality are $0$. Suppose $V_t^B\lt\delta V_{t+1}^B$. The offer $0$ at date $t$ gives an average of $u^L$ and $\delta V_{t+1}^B$, so $V_{t+1}^B\gt u^L$. At each date $s\gt t$ all offers are $0$, so $V_s^B$ is an average of $u^L$ and $\delta V_{s+1}^B$. From $V_s^B\gt u^L$ it follows that $\delta V_{s+1}^B\ge V_s^B\gt u^L$, and so on without end. Values would explode.

*Which offers are optimal.* If there is low quality at date $t$, an offer strictly between $r_t^L$ and $c^H$ is worse than $r_t^L$. So an optimal offer is $c^H$, or $r_t^L$, or one that is refused by all. If there is no low quality, it is $c^H$ or one refused. The gains are

$$c^H:\ \alpha W_t+(1-\alpha)\delta V_{t+1}^B,\qquad r_t^L:\ \alpha(1-q_t)(u^L-r_t^L)+(1-\alpha(1-q_t))\delta V_{t+1}^B,\qquad\text{refused}:\ \delta V_{t+1}^B.\tag{5}$$

Let $\rho_t$ be the chance that an offer is $c^H$. If $\rho_t\gt0$, then $c^H$ is optimal, so its gain is at least $\delta V_{t+1}^B$. This gives $W_t\ge\delta V_{t+1}^B\ge0$, and then $W_t\ge V_t^B$. In particular $\rho_1=0$, as $W_1\lt0$ by (1).

Offers of $c^H$ take out both kinds at the same rate, and all other accepted offers take out low quality only. So $q_t$ never falls.

## Step 3. Offers for high quality cannot be frequent

*Claim.* If $V_t^B\gt0$ and $m_t^H\gt0$, then $\rho_t\le\hat{\rho}$.

*Proof.* Suppose $\rho_t\gt\hat{\rho}$. Since $\rho_1=0$, we have $t\gt1$. By (2) and $V_{t+1}^L\ge0$, $V_t^L\ge\alpha\rho_t\Delta\gt\alpha\hat{\rho}\Delta=\frac{a}{\delta}$. So $r_{t-1}^L=c^L+\delta V_t^L\gt u^L$. If there is low quality at date $t-1$, a price that only low quality accepts is then a loss, and nobody offers it. So at date $t-1$ both kinds leave at the same rate, $q_{t-1}=q_t$ and $W_{t-1}=W_t$. By Step 2, $W_t\ge V_t^B\gt\delta V_t^B$. So at date $t-1$ the offer $c^H$ is better than a refused one, and it is the only optimal offer. Hence $\rho_{t-1}=1\gt\hat{\rho}$. Also $V_{t-1}^B\ge\delta V_t^B\gt0$ and $m_{t-1}^H\gt0$. So the same holds at date $t-1$, and going back we reach $\rho_1\gt0$, a contradiction. $\square$

This replaces the induction from the last date, which is not available here.

## Step 4. If buyers gain at the first date, they always gain

Suppose $V_1^B\gt0$. We show $V_t^B\gt0$ and $m_t^H\gt0$ at every date.

Let this hold at date $t$. By Step 3, $m_{t+1}^H=(1-\alpha\rho_t)m_t^H\ge\kappa m_t^H\gt0$. Suppose $V_{t+1}^B=0$. Then a refused offer gives $0\lt V_t^B$ and is not optimal. So every offer is accepted by low quality at least, and $m_{t+1}^L=(1-\alpha)m_t^L$. As $q_t\ge q_1$,

$$q_{t+1}\ge\frac{\kappa q_t}{\kappa q_t+(1-\alpha)(1-q_t)}\ge\frac{\kappa q_1}{\kappa q_1+(1-\alpha)(1-q_1)}\gt\frac{c^H-c^L}{u^H-c^L}\gt\frac{c^H-u^L}{u^H-u^L}.$$

The last step holds because $\frac{c^H-y}{u^H-y}$ decreases in $y$ for $y\lt c^H$. The last number is the share at which $W=0$. So $W_{t+1}\gt0$, and the offer $c^H$ at date $t+1$ has a positive gain. This contradicts $V_{t+1}^B=0$.

## Step 5. In the end almost all goods are good

Still suppose $V_1^B\gt0$. There are infinitely many dates with $V_t^B\gt\delta V_{t+1}^B$. Otherwise the two would be equal from some date on, and $V^B$ would explode. At such a date a refused offer is not optimal, so $m_{t+1}^L=(1-\alpha)m_t^L$, while $m_{t+1}^H\ge\kappa m_t^H$. Since $1-\alpha\lt1-\alpha\hat{\rho}=\kappa$, the ratio $\frac{m^L}{m^H}$ falls at least by the fixed factor $\frac{1-\alpha}{\kappa}\lt1$. It never rises. So it tends to $0$ and $q_t\to1$.

## Step 6. The contradiction

Let $\epsilon\gt0$, and take a date $t$ with $V_t^B\gt\delta V_{t+1}^B$ so late that $1-q_s\le\epsilon$ for all $s\ge t$.

*A lower bound.* At date $t$ a refused offer is not optimal, and by Step 3 not all offers are $c^H$. So there is low quality at date $t$ and $r_t^L$ is optimal too. Its gain is at least the gain of $c^H$. By (5) this means

$$(1-q_t)(u^L-r_t^L)+q_t\delta V_{t+1}^B\ge W_t=\eta-(1-q_t)(u^H-u^L)\ge\eta-\epsilon(u^H-u^L).$$

Since $r_t^L\ge c^L$, the left side is at most $\epsilon a+\delta V_{t+1}^B$.

*An upper bound.* For $s\ge t$ we have $W_s\le\eta$, so by (5) $V_s^B\le\max(\eta,\ \delta V_{s+1}^B+\epsilon a)$. Put $y_s=V_s^B-\frac{\epsilon a}{1-\delta}$. If $y_s\gt\eta$, then $V_s^B\gt\eta$, so $V_s^B\le\delta V_{s+1}^B+\epsilon a$, which is $y_s\le\delta y_{s+1}$. Then $y_{s+1}\gt\eta$ again, and so on without end, and values would explode. So $V_s^B\le\eta+\frac{\epsilon a}{1-\delta}$.

Together

$$\eta-\epsilon(u^H-u^L)\le\epsilon a+\delta\left(\eta+\frac{\epsilon a}{1-\delta}\right).$$

This holds for every $\epsilon\gt0$, so $\eta\le\delta\eta$. But $\eta\gt0$ and $\delta\lt1$. So $V_1^B\gt0$ is impossible, and $V_1^B=0$.

## Step 7. Low quality

By Step 2, $0\le\delta^{t-1}V_t^B\le V_1^B=0$. So $V_t^B=0$ at every date.

At date $1$ nobody offers $c^H$. The offer $r_1^L$ has the gain $\alpha(1-q_1)(u^L-r_1^L)$, which cannot be above $V_1^B=0$. So $r_1^L\ge u^L$. No offer is above $r_1^L$, so by (2) $V_1^L=\delta V_2^L=r_1^L-c^L\ge a$.

Suppose $r_1^L\gt u^L$. Then the offer $r_1^L$ is a loss, and nothing is traded at date $1$. So the market at date $2$ is the one of date $1$: $W_2\lt0$, nobody offers $c^H$, and $V_2^L=\delta V_3^L=r_2^L-c^L$. Moreover $V_2^L=\frac{V_1^L}{\delta}\gt a$, so $r_2^L\gt u^L$ again. In this way $V_1^L=\delta^nV_{n+1}^L$ for all $n$, and values would explode. So $r_1^L=u^L$ and $V_1^L=u^L-c^L$. $\blacksquare$

## An equilibrium with other payoffs when (F.2) fails

Let $\alpha=\delta=\frac{1}{2}$, $c^L=1$, $u^L=2$, $c^H=6$, $u^H=10$ and $q_1=\frac{1}{4}$. Then (F.1) reads $\frac{4}{5}\lt1$ and holds. (F.2) would be $\frac{5}{9}\lt\frac{2}{7}$ and fails.

| Date | $q_t$ | $r_t^L$ | offers | $V_t^B$ | $V_t^L$ |
|---|---|---|---|---|---|
| $1$ | $\frac{1}{4}$ | $\frac{3}{2}$ | all $\frac{3}{2}$ | $\frac{3}{16}$ | $\frac{1}{2}$ |
| $2$ | $\frac{2}{5}$ | $2$ | $\frac{2}{3}$ of them $2$, the others $0$ | $0$ | $1$ |
| $3,4,\ldots$ | $\frac{1}{2}$ | $2$ | half of them $6$, the others $0$ | $0$ | $2$ |

- *From date $3$ on.* At $q=\frac{1}{2}$ an average good is worth $6=c^H$, so the offer $6$ gains nothing. The offer $2$ gains nothing either. Both kinds leave at the same rate, so $q$ stays. A low seller gets $V=\frac{1}{2}V+\frac{1}{4}(6-2)$ by (2), so $V=2$, and $r^L=1+\frac{1}{2}\cdot2=2$.
- *Date $2$.* $r_2^L=1+\frac{1}{2}\cdot2=2$, so the offer $2$ gains nothing, and $6$ is a loss, since $\frac{2}{5}\cdot10+\frac{3}{5}\cdot2=5.2$. Low sellers get $\frac{1}{2}\cdot2=1$. One third of them leave, and $\frac{2}{5}:\frac{3}{5}\cdot\frac{2}{3}$ is $1:1$.
- *Date $1$.* $r_1^L=1+\frac{1}{2}\cdot1=\frac{3}{2}$. The offer $\frac{3}{2}$ gains $\frac{1}{2}\cdot\frac{3}{4}\cdot\frac{1}{2}=\frac{3}{16}$. The offer $6$ is a loss, and a refused one gives $0$. Low sellers get $\frac{1}{2}$. Half of them leave, and $\frac{1}{4}:\frac{3}{4}\cdot\frac{1}{2}$ is $2:3$.

So all conditions of an equilibrium hold, with the values $\frac{3}{16}$ and $\frac{1}{2}$ instead of $0$ and $1$. $\blacksquare$
