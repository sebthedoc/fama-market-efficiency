# Two steady states in a market with dealers

The question is on page 1444 of Julien Hugonnier, Benjamin Lester and Pierre-Olivier Weill, Frictional Intermediation in Over-the-Counter Markets, Review of Economic Studies 87(3), 2020. The Lean files are [Main.lean](Main.lean) for the first market and [Active/Main.lean](Active/Main.lean) for the second. This text gives the same proof in words.

## The market

There is a mass $1$ of customers and a mass $m=\frac{1}{2}$ of dealers. Each holds one unit of the asset or none, and the supply is $s=\frac{146}{265}$. Time is continuous and the interest rate is $r=\frac{1}{20}$.

*Customers* get the flow $y_h=1$ or $y_\ell=0$ from holding the asset. At the rate $\gamma=\frac{1}{10}$ a customer draws a new type, which is $h$ with the chance $\pi_h=\frac{1}{10}$. *Dealers* get the flow $x$, fixed for each dealer and uniform between $\frac{3}{5}$ and $\frac{31}{50}$. A dealer meets a customer at the rate $\rho=1$ and another dealer at the rate $\lambda=1$. All gains are shared in halves.

Let $V(x)$, $W_\ell$ and $W_h$ be what holding a unit is worth to each, compared with not holding it. Two people who meet trade if the one without the asset has the higher value. Let $\mu_{j0}$ and $\mu_{j1}$ be the masses of customers of type $j$ without and with the asset, and $\Phi_0,\Phi_1$ the distributions of dealers without and with it.

We use two facts on the values, for given masses.

- *They are unique, and they rise with the flows.* The equations for the values are a contraction, because the future is discounted. If the flow of every dealer is raised, no value falls.
- *With one kind of dealers they solve a linear system.* If all dealers have the same $x$, dealers have nothing to gain from each other, and only $V$, $W_\ell$ and $W_h$ remain.

So for dealers between $\frac{3}{5}$ and $\frac{31}{50}$ all values lie between the solutions of the linear system at these two ends.

## The equilibrium with trade

Suppose that $W_\ell\lt V(x)\lt W_h$ for every dealer. Then dealers without the asset buy from customers of type $\ell$, and dealers with it sell to customers of type $h$. Let

$$
\mu_{\ell0}=\frac{441}{530},\quad\mu_{\ell1}=\frac{18}{265},\quad\mu_{h0}=\frac{9}{530},\quad\mu_{h1}=\frac{22}{265},
$$

and let the dealers with the asset have the mass $\frac{2}{5}$ and those without it $\frac{1}{10}$.

*The masses fit.* The types add up to $\frac{9}{10}$ and $\frac{1}{10}$, and $\frac{18}{265}+\frac{22}{265}+\frac{2}{5}=\frac{146}{265}$. The flows balance:

$$
\frac{1}{10}\left(\frac{9}{10}\mu_{h1}-\frac{1}{10}\mu_{\ell1}\right)=\frac{1}{10}\mu_{\ell1},\qquad
\frac{1}{10}\left(\frac{1}{10}\mu_{\ell0}-\frac{9}{10}\mu_{h0}\right)=\frac{2}{5}\mu_{h0}.
$$

*Which dealers hold the asset.* Among dealers the asset moves to those with the higher $x$. Let $z$ be the mass of dealers below some $x$ and $p$ the mass of owners among them. In a steady state

$$
p^2+\left(\frac{1}{10}-z+\frac{9}{212}\right)p-\frac{9}{265}z=0.
$$

This has one solution $p\ge0$. It rises with $z$, and so does $z-p$. At $z=\frac{1}{2}$ it gives $p=\frac{2}{5}$. So $p$ and $z-p$ give two distributions with the right masses.

*The values fit.* The linear system gives

| | $W_\ell$ | $V$ | $W_h$ |
|---|---|---|---|
| all dealers $\frac{3}{5}$ | $\frac{27028}{5309}\approx5.091$ | $\frac{49128}{5309}\approx9.254$ | $\frac{51668}{5309}\approx9.732$ |
| all dealers $\frac{31}{50}$ | $\frac{139168}{26545}\approx5.243$ | $\frac{253378}{26545}\approx9.545$ | $\frac{263958}{26545}\approx9.944$ |

In our market $W_\ell$ is at most $5.243$, every $V(x)$ lies between $9.254$ and $9.545$, and $W_h$ is at least $9.732$. So $W_\ell\lt V(x)\lt W_h$ for every dealer, as supposed.

## The equilibrium without trade

Suppose that $W_h\lt V(x)$ for every dealer and that all dealers hold the asset. Then no dealer sells, and none needs to buy. Let

$$
\mu_{\ell0}=\frac{4527}{5300},\quad\mu_{\ell1}=\frac{243}{5300},\quad\mu_{h0}=\frac{503}{5300},\quad\mu_{h1}=\frac{27}{5300}.
$$

*The masses fit.* The types add up to $\frac{9}{10}$ and $\frac{1}{10}$, and $\frac{243}{5300}+\frac{27}{5300}+\frac{1}{2}=\frac{146}{265}$. Among customers with the asset nine in ten have the type $\ell$, and the same holds among those without it. So the changes of type balance.

*The values fit.* Customers never trade, so

$$
\frac{1}{20}W_h=1-\frac{1}{10}\cdot\frac{9}{10}(W_h-W_\ell),\qquad\frac{1}{20}W_\ell=\frac{1}{10}\cdot\frac{1}{10}(W_h-W_\ell).
$$

This gives $W_h=8$ and $W_\ell=\frac{4}{3}$. A dealer who holds the asset keeps it. A dealer without it would buy from any owner with a lower value. For dealers of the type $\frac{3}{5}$ this gives $V=\frac{69}{8}=8.625$, and for higher types more. So $V(x)\gt W_h$ for every dealer, as supposed.

Both are steady-state equilibria for the same numbers. Dealers hold $\frac{2}{5}$ in one and $\frac{1}{2}$ in the other, so they are different.

## A second market: two equilibria that both have trade

Keep all numbers. We now look for another law of the dealers' liking $x$, inside the same interval, with an equilibrium in which some dealers trade with customers and the others hold the asset and never sell. We do not search for it. We choose the equilibrium first and then read off the law of $x$.

*The masses.* Name a dealer by the mass $w$ of dealers below, $0\le w\le\frac{1}{2}$. Let the dealers with $w\le M=\frac{359}{10900}$ be the ones who trade with customers. Among them let $\frac{1}{50}$ be without the asset and $\frac{141}{10900}$ with it. All dealers above $M$ hold the asset. Their mass is $\frac{5091}{10900}$, so dealers hold $\frac{12}{25}$ in all. For the customers take

$$
\mu_{\ell0}=\frac{1122}{1325},\quad\mu_{\ell1}=\frac{141}{2650},\quad\mu_{h0}=\frac{109}{1325},\quad\mu_{h1}=\frac{47}{2650}.
$$

Again the types add up to $\frac{9}{10}$ and $\frac{1}{10}$, the supply is $\frac{146}{265}$, and the flows balance. For $w\le M$ the mass $p$ of owners below $w$ solves $2p\left(\frac{1}{50}-w+p\right)=\mu_{\ell1}(w-p)-\mu_{h0}p$. The solution $p\ge0$ and $w-p$ both rise with $w$ and reach $\frac{141}{10900}$ and $\frac{1}{50}$ at $M$.

*The values.* Let the value of the dealer $w$ be $V(w)=W_h+\frac{w-M}{100}$. So it passes $W_h$ exactly at $w=M$. Let $E_0$ and $E_1$ be the integrals of $M-w$ over the dealers below $M$ without and with the asset. The two equations for customers become linear and give

$$
W_h-W_\ell=\frac{25}{4}\left(1+\frac{E_0-E_1}{200}\right),\qquad W_h=20\left(1-\frac{9}{100}(W_h-W_\ell)-\frac{E_1}{200}\right).
$$

All $V(w)$ are above $W_\ell$.

*The law of $x$.* The equation for a dealer's value says which flow $x$ the dealer $w$ must have: $\frac{V(w)}{20}$ less the gains from later meetings. These gains fall when $V(w)$ rises, since a dealer who values the asset more gains less by selling it and more by getting it. So $x$ rises strictly with $w$, at a rate of at least $\frac{1}{20}\cdot\frac{1}{100}=\frac{1}{2000}$, and it is continuous. This gives a continuous law on an interval without gaps. Bounds on $E_0$ and $E_1$ show that the interval lies inside $\left[\frac{3}{5},\frac{31}{50}\right]$. By computation it is about $[0.6037,0.6053]$.

So this market has an equilibrium in which dealers with $w\le M$ trade with customers on both sides and the others never sell.

*The other equilibrium.* The first part of this text used only that $x$ lies between $\frac{3}{5}$ and $\frac{31}{50}$ and has a continuous law. So the equilibrium in which all dealers trade with customers exists here too. Dealers hold $\frac{2}{5}$ in it, and $\frac{12}{25}$ in the one just built. $\blacksquare$

## Remarks

*What is from the article.* Its Proposition 3 says when an equilibrium without trade exists, and it applies here: its condition (3.26a) fails, since $\frac{3}{5}\gt\frac{293}{530}$. Of the two conditions of Proposition 4 that make the equilibrium unique, (3.27a) fails here and (3.27b) holds.

*Why there are two.* If dealers keep the asset, fewer customers with it are left to buy from and more customers without it to sell to. Both raise a dealer's gain from holding compared with the value $W_h$ of a customer. So holding on by some dealers makes others hold on.

*Dealers spread evenly.* In the first market a numerical solution shows a further equilibrium in which about $0.47$ of the mass $0.5$ of dealers hold the asset and never sell. This is a computation and not a proof.
