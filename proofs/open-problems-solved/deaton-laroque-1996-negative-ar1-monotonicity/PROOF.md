# A good harvest that lowers the price, although a bad one tends to follow

The question comes from Angus Deaton and Guy Laroque, Competitive Storage and Commodity Price Dynamics, Journal of Political Economy 104(5), 1996, page 903. They conjecture that the price at a given amount on hand rises with the harvest when harvests follow a linear autoregression with a negative coefficient. This text gives numbers for which it falls. The file `Main.lean` proves the same theorem.

## Setting

The amount on hand is $x$, the harvest is $z$ and the inverse demand is $P(q)=260-q$. The next harvest is one of

$$
z_-=199-\frac{9}{10}z,\qquad z_+=219-\frac{9}{10}z,
$$

each with the chance $\frac{1}{2}$. This is the autoregression with the mean $110$, the coefficient $\rho=-\frac{9}{10}$ and shocks of $10$ up or down. The article gives the shocks the variance $1$, which is reached by counting in units of $10$. If $10\le z\le210$, then $z_-\ge10$ and $z_+\le210$, so harvests stay between $10$ and $210$.

Half of the stock spoils in a year, $\delta=\frac{1}{2}$, and the interest rate is $r=\frac{1}{20}$. One stored unit is worth $\beta=\frac{1-\delta}{1+r}=\frac{10}{21}$ units of next year's price today. The states are the pairs $(x,z)$ with $10\le z\le210$ and $z\le x$. Let $f$ be a function on the states that is bounded above, never rises in $x$ and solves

$$
f(x,z)=\max\left\lbrace\beta\frac{f(z_-+\frac{1}{2}I,z_-)+f(z_++\frac{1}{2}I,z_+)}{2},P(x)\right\rbrace,\qquad I=f(x,z)-P(x).
$$

Here $I$ is the stock, since $x-P^{-1}(p)=x-260+p=p-P(x)$. The equation gives $f(x,z)\ge P(x)$, so $I\ge0$, and the two states on the right are states again.

## Step 1. No price is above 250

Let $B\ge0$ be a number with $f\le B$ everywhere. As $x\ge z\ge10$, we have $P(x)\le250$. So the equation gives $f\le\max\lbrace250,\beta B\rbrace$. Use this again and again. After $k$ times, $f\le\max\lbrace250,\beta^kB\rbrace$. As $\beta\lt1$, this gives $f\le250$.

## Step 2. After a large harvest the price is at most $\frac{2500}{21}$

Let $z\ge\frac{2960}{21}$. Then $P(x)\le P(z)\le260-\frac{2960}{21}=\frac{2500}{21}$. By Step 1 the other term in the maximum is at most $\beta\cdot250=\frac{2500}{21}$. So $f(x,z)\le\frac{2500}{21}$.

## Step 3. After a small harvest nothing is stored, if the price is not low

Let $z\le60$ and $P(x)\ge\frac{25000}{441}$, which is about $56.69$. Both next harvests are at least $199-54=145$, and this is more than $\frac{2960}{21}$, about $140.95$. By Step 2 both next prices are at most $\frac{2500}{21}$. Their average times $\beta$ is at most $\frac{25000}{441}\le P(x)$. So $f(x,z)=P(x)$.

## Step 4. A price that fits is the price

Fix a state $(x,z)$. For $p\ge P(x)$ let $h(p)$ be the right side of the equation with $I=p-P(x)$. When $p$ grows, the stock grows, and since $f$ never rises in the amount on hand, $h$ never rises. If $p=h(p)$ and $q=h(q)$ with $p\lt q$, then $h(p)\lt h(q)$, which is impossible. So $p=h(p)$ has at most one solution. The number $f(x,z)$ is one. Therefore, if we find a number $p$ with $p=h(p)$, then $f(x,z)=p$.

To check $p=h(p)$ we need $f$ only at the two states that follow from this $p$.

## Step 5. The state in the next year

We look for the price at a state $(x,z)$ at which stock is held and after which, in both cases, nothing is stored. Then $f=P$ at the two next states. Their average harvest is $209-\frac{9}{10}z$, so the price $p$ solves

$$
p=\frac{10}{21}\left(260-209+\frac{9}{10}z-\frac{1}{2}(p-260+x)\right),
$$

which gives

$$
p=\frac{5}{13}\left(181+\frac{9}{10}z-\frac{1}{2}x\right).
$$

## Step 6. The price today at 220

Let $x=220$, so $P(x)=40$, and let $z$ be $10$ or $20$. With the price $p$ the stock is $I=p-40$, and the next states are $(z_\pm+\frac{1}{2}I,z_\pm)$. By Step 5 the average of the two next prices is

$$
\frac{5}{13}\left(181+\frac{2}{5}\left(209-\frac{9}{10}z\right)-\frac{1}{4}(p-40)\right),
$$

because $\frac{9}{10}-\frac{1}{2}=\frac{2}{5}$. Setting $p$ equal to $\frac{10}{21}$ times this and solving for $p$ gives

$$
p=\frac{27460-36z}{571}.
$$

For $z=10$ it is $\frac{27100}{571}$, about $47.4606$. For $z=20$ it is $\frac{26740}{571}$, about $46.8301$.

## Step 7. The stocks are as assumed

It remains to see that stock is held today and next year, and that nothing is stored in the year after. These are the states and prices:

| State | Amount on hand | Harvest | Price | $P$ of the amount on hand |
|---|---|---|---|---|
| today, first case | $220$ | $10$ | $\frac{27100}{571}$ | $40$ |
| next year | $\frac{110620}{571}$ | $190$ | $\frac{728410}{7423}$ | $\frac{37840}{571}$ |
| next year | $\frac{122040}{571}$ | $210$ | $\frac{751250}{7423}$ | $\frac{26420}{571}$ |
| today, second case | $220$ | $20$ | $\frac{26740}{571}$ | $40$ |
| next year | $\frac{105301}{571}$ | $181$ | $\frac{718582}{7423}$ | $\frac{43159}{571}$ |
| next year | $\frac{116721}{571}$ | $201$ | $\frac{741422}{7423}$ | $\frac{31739}{571}$ |

In each row the price is above $P$ of the amount on hand, so stock is held. The harvests of the year after are $10$, $28$, $30$ and $48$ in the first case and $18.1$, $36.1$, $38.1$ and $56.1$ in the second. All are at most $60$. The amount on hand is then so small that $P$ is at least $193$ in all eight states, far above $\frac{25000}{441}$. By Step 3 nothing is stored there and the price is $P$.

So the prices of Step 5 solve the equation at the four states of next year, and by Step 4 they are the values of $f$. Then the prices of Step 6 solve the equation today, and by Step 4 again

$$
f(220,10)=\frac{27100}{571},\qquad f(220,20)=\frac{26740}{571}.
$$

The harvest $20$ is better than the harvest $10$, and the price is lower by $\frac{360}{571}$. $\blacksquare$

## Where the sign comes from

Let the inverse demand be $a-bq$ with $b\gt0$, and take a state after which stock is held today and next year in all cases and never in the year after. Write $s=1-\delta$. The price today is $\beta^2$ times the expected price in two years. What is eaten in the three years is $q_0=x-I_0$, $q_1=z_1+sI_0-I_1$ and $q_2=z_2+sI_1$. Therefore

$$
s^2q_0+sE[q_1]+E[q_2]=s^2x+sE[z_1]+E[z_2].
$$

The prices are tied by $E[p_1]=\frac{p_0}{\beta}$ and $E[p_2]=\frac{p_0}{\beta^2}$. The left side therefore falls in $p_0$, and so $p_0$ falls when the right side grows. The harvest today enters the right side through $sE[z_1]+E[z_2]$, and this changes with $z$ at the rate

$$
s\rho+\rho^2=\rho(1-\delta+\rho).
$$

For negative $\rho$ this is positive when $\rho\lt-(1-\delta)$. Then a better harvest lowers the price. When $\rho$ is between $-(1-\delta)$ and $0$, a better harvest raises it at such a state. With $\delta=0$ the first case needs $\rho\lt-1$, which a stationary harvest does not allow. This says nothing about stock that is held for other lengths of time. This section is on paper only.

## The long run

By Step 1 a price at which stock is held is at most $\beta\cdot250=\frac{2500}{21}$, so at least $260-\frac{2500}{21}=\frac{2960}{21}$ is eaten. If the last stock was $I$, the new one is at most $210+\frac{1}{2}I-\frac{2960}{21}$. When this is repeated, the bound on the stock tends to $\frac{2900}{21}$. Half of it is $\frac{1450}{21}$, about $69.05$. So in the long run the amount on hand is at most about $79.05$ when the harvest is $10$ and about $89.05$ when it is $20$. The states of the theorem, with $220$ on hand, lie outside this range. Whether the price can fall with the harvest inside such a range, for these or for other numbers, is not proved here.

## Prices that cannot be negative

The function $260-q$ is negative for $q\gt260$. The article asks for prices that are not negative. With $\max\lbrace260-q,0\rbrace$ in its place, and the stock $x-260$ when the price is $0$, the two prices are the same: Steps 1 to 4 do not change, and in all states of Steps 5 to 7 the amount on hand is below $260$, where the two functions agree.

The article states that a price function exists when prices may not be negative. That function also solves the equation of this text, with $P(x)=260-x$. To see this, suppose that it is $0$ at some state. Then $x\ge260$, the stock is $x-260$, and the price is $0$ at both next states too. The next amount on hand is at most $210+\frac{1}{2}(x-260)$, so its distance above $260$ is less than half of the one before. After finitely many years the amount on hand is below $260$, and there the price is above $0$, which is a contradiction. So the price is above $0$ everywhere, and then the two equations say the same. This section is on paper only.
