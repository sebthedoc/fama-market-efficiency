# 6. Why correction fails

Why does correction stop while the error is still there?

Consensus in existing literature: *Partly settled.* The main obstacles to correction are known one by one. Which of them decides in a given market is not. Ours: theorems, in models, on errors that only some can see. A price can be hard to beat and still far off, and cheaper correction can end in a worse price.

Text: Written.

## The question

In March 2000 the American firm 3Com had sold a twentieth of its subsidiary Palm to the public and had promised to hand the rest to its own shareholders. One share of 3Com was going to bring about one and a half shares of Palm. After the first day of trade those one and a half shares cost about 145 dollars, and the share of 3Com that would bring them cost 82. So the market put everything else that 3Com owned at about minus 63 dollars a share. Everybody could do the sum (Lamont and Thaler, *Journal of Political Economy*, 2003). To bet against Palm one had to borrow its shares and sell them, and they were scarce and costly to borrow.

A price is wrong, relative to some information, by its distance from what that information leads one to expect of the later payments, discounted for time and for risk. An error is *visible* if public information shows it, and *hidden* if one needs what only some people know, or could learn at a cost. The gap at Palm was a visible error as far as nothing else explains it, and how much that leaves is disputed. The chapter asks why correction stops while an error is still there.

## The short answer

A corrector must know that a price is wrong, be able to act, gain by acting, hold out until the gain comes, and have something to compare the price with or do without. If one of these is missing, the price can stay where it is. For visible errors the field speaks of *arbitrageurs* and of the *limits of arbitrage*. For hidden errors it speaks of *informed traders*, and of *noise traders*, whose losses pay them. How much the obstacles explain is disputed: by one view only gaps of about their own size, by the other far larger errors.

What we bring is strongest for hidden errors, and it is proved in models where news keeps coming and the means to trade are hired. If each of many small traders knows one part of the value, none of them can beat the price by much, and it can still be far from what all of them know together. And cheaper correction can end in the worst price, if those whose losses pay the correctors give up at a loss below what a right price would cost them, and if many small correctors do not reckon with that. For visible errors we have six cases in which nobody comes, each because of a bill, a delay or a rule that was there before. In one model correctors of a visible error end their own pay, in another way than those of a hidden one: they take away the fall of the price that would have taught a mistaken crowd, and the error stays because it was corrected. That a crowd learns in this way is assumed and not measured. Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later (Section 6.3.5).

## What research has found

- *Sometimes hardly anybody can act.* The fee for borrowing Palm shares was up to 35 per cent a year (Lamont and Thaler, 2003). A later working paper holds that from mid-March the fee, and doubt about the hand-over, explain the prices but for a few days (Cherkes and others, 2024). Palm was no usual share: at one large lender in 2000 and 2001 only 9 per cent of shares cost more than 1 per cent a year to borrow (D'Avolio, *Journal of Financial Economics*, 2002). In newer data from another source it was 29 per cent, in May 2025 (a working paper; the two are not one series).
- *A mistake can grow before it goes away.* In a model that risk alone can protect it ([De Long and others, 1990](https://doi.org/10.1086/261703)). And clients may take their money out when the bet looks worst ([Shleifer and Vishny, 1997](https://doi.org/10.1111/j.1540-6261.1997.tb03807.x)).
- *Correctors have had to sell.* Early in 2005 clients took more than a fifth of their money out of the funds that trade convertible bonds, and the median bond fell to 2.7 per cent below the value computed from a model (Mitchell, Pedersen and Pulvino, *American Economic Review*, 2007).
- *Some who know may wait.* If nobody can tell how early they are, each gains by holding on until just before enough others sell (Abreu and Brunnermeier, *Econometrica*, 2003; a model).
- *Rules can turn a doubter into a buyer.* A manager who may differ from an index only by so much can be made to buy a share that has risen, also one that seems too dear. In a model with such limits dear things become harder to correct than cheap ones (Buffa, Vayanos and Woolley, *Journal of Political Economy*, 2022).
- *Some apparent gains are about as large as the costs.* For 162 published patterns in American shares the gain was 0.14 per cent a month before lending fees and about nothing after them (Muravyev, Pearson and Pollet, *Journal of Finance*, 2025).
- *Trading can gather scattered knowledge.* With a few traders who do not mind risk, no cost and a last day on which the value is told, the price goes to what all of them know together ([Ostrovsky, 2012](https://doi.org/10.3982/ECTA8479)). Our result on parts is about another market.

## What we bring

These results are proved in models, and no human referee has examined the proofs. The numbers in the examples are invented, and we know of no market that has been shown to stand beyond one of the borders. The first three results are about visible errors, the others about hidden ones, and nothing shown for one kind is used for the other. Each stands first in words and then in symbols, but for the last, which stays in words.

The bills differ from result to result: a share of wealth a year that always runs, an amount of money for each period, a rent for the capacity to trade, and an amount for being there at all. A figure from one result does not hold for another.

In the second result and in those on hidden errors, the error is measured by its mean square $V$. A typical error of 9 per cent is the root of such a mean square.

### Paid while waiting

Some correctors must be paid also when there is no gap, and decide before they see one. If mistakes halve in 3.5 years, a yearly bill of 3.7 per cent of their wealth or more keeps them out, whether gaps are typically small or large. This is for one small corrector with nobody else at work, with a relative risk aversion that is constant and above one (3 in the example), who trades without fees, borrows freely and leaves on a day that has nothing to do with the gap. The gap is drawn back at a constant speed. The growth of wealth behind the result was known (Föllmer and Schachermayer, [2008](https://doi.org/10.1007/s11579-008-0009-3); Boguslavsky and Boguslavskaya, a working paper of 2003; both read in part, the first as a preprint). We did not find it read as a highest bill.

In symbols, let the gap $f$ between price and value be drawn back at the rate $\lambda$ a year and be pushed about by chance, where $B$ is a Brownian motion (small independent pushes, one after the other) and $s$ is its strength:

$$
df_t=-\lambda f_t\thinspace dt+s\thinspace dB_t
$$

Let the corrector have the relative risk aversion $\gamma\gt 1$ and pay the share $c$ of their wealth a year. If

$$
c\ge\frac{\lambda}{2(1+\sqrt{\gamma})}
$$

the work does not pay, whatever $s$ is, whatever the news about the value, and however long they can stay. With $\lambda=0.2$ and $\gamma=3$ the right side is 0.0366. The right side itself was in print as a rate of growth (Föllmer and Schachermayer), and the case without news and with a known last day was solved (Boguslavsky and Boguslavskaya). Ours is one step from there: that a standing bill of that size keeps the corrector out. Without news the limit cannot be lowered: under every smaller bill the work pays if the stay is long enough, and under a bill below $\frac{\lambda}{4\gamma}$ it pays for every length of stay.

- *Conditions.* The bill runs all the time, gap or no gap. The corrector decides before seeing the gap, and leaves at a date that depends neither on the gap nor on the news. The gap has been moving for long, so that it is normally distributed around zero, and $B$ is independent of the news, which moves the value as a Brownian motion too.
- *Where it fails.* If the bill runs only while a position is held, there is no such highest bill. For a corrector whose caution does not grow as wealth falls, and without news, there is one for every finite length of stay, and none for a stay without end. With news the highest bill for a known last day tends to a limit as the stay grows, and this limit is higher the larger the gaps typically are. That nobody comes is one outcome; that it is the only one is not shown.
- *Where.* Section 6.3.2. The proof is that of Theorem 4.1 in [*How long can a mistake last that everybody sees?*](../how-long/background/how-long-can-a-mistake-last.pdf).

### Having to sell again

Let correctors dislike risk, come freely at a cost for each period, decide before they know the error, and sell after one period. In an example the mistake and the news of a period are both typically 20 per cent, and the cost is such that an error of 4 per cent would remain if correctors were paid the value itself. If half of the mistake is left after a period, the price stays wrong by 8.5 per cent. If 77 per cent or more is left, nobody comes. That slow errors are dear to bet against was known (Shleifer and Vishny, *American Economic Review*, 1990; [Summers, 1986](https://doi.org/10.1111/j.1540-6261.1986.tb04519.x)). Ours are the amount that is left and the border, for one security, normally distributed news and an error that fades by the same share each period.

In symbols, let $\varphi$ be the variance of the mistake that the price would show without correctors, $\rho$ the share of it that is left after a period, and $\omega^{2}$ the variance of the news of a period. Let $g$ be the absolute risk aversion of a corrector and $\chi$ the cost of a period in money. Put

$$
N=(1-\rho)^{2}-2\chi g(1-\rho^{2})
$$

If $N\gt 0$, the mean square of the error is

$$
V=\min\left(\varphi,\enspace\frac{2\chi g\omega^{2}}{N}\right)
$$

If $N\le 0$, nobody comes and $V=\varphi$. In every case $V$ is at least the smaller of $\varphi$ and $2\chi g\omega^{2}$. In the example $\chi g=0.02$ and $\varphi=\omega^{2}=0.04$. With $\rho=0.5$, $N$ is 0.22 and the root of $V$ is 8.5 per cent. With $\rho=0.77$ the fraction is 0.0437, more than $\varphi$, so nobody comes.

- *Conditions.* The best public estimate moves by independent normal steps with $\omega^{2}\gt 0$. The mistake is normally distributed and steady over time, with $0\lt\rho\lt 1$ and $\varphi\gt 0$, and does not depend on the news. The cost is above zero. Correctors decide from the laws of the mistake and the news alone, not from earlier prices, so their number is the same in each period. The mistaken money buys in proportion to the gap between what it believes and the price. The net supply of the security is zero. The outcome is the only one among steady prices whose risk over a period is constant.
- *Where it fails.* The formula is not for correctors who see the error before they decide. For them an error is left too, but its size is computed and not proved.
- *Where.* Section 6.3.3. The proof is that of Proposition 11.6 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### Corrected, and wrong because of it

In a model of ours, correctors of an error that everybody can see take away their own pay. A thing is worth 0. A crowd pays 10 too much for it, and today a passing push adds 20. The crowd gives up its mistake if the price falls by 15 or more from one day to the next, and holding a position costs 2 a day. If nobody corrects, the price goes 30, 10, 0, and the error is gone. With correctors it goes 12, 10, 10 and stays there. The crowd never sees the large fall that would have taught it, and from the second day on nobody is paid for correcting. That a crowd learns from a large fall and not from a small one is assumed: we found no measurement of it for a mistake about a price, and we know of no market in which this has been shown to happen. Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later. They do not speak against the theorem. That a foreseen change of a price cannot be larger than the cost of holding is old. That those who go by value can give up while the price stays wrong was known from a simulation (De Grauwe and Grimaldi, Sveriges Riksbank Working Paper 164, 2004; read in part). We did not find the result itself elsewhere, and most of the works near it we know only in part.

In symbols, let $b\gt 0$ be the lasting push of the crowd, $s$ a passing push at date 0 only, $x_t$ what correctors have sold, and $c\gt 0$ their bill for each unit and date. The value is 0, and the crowd gives up for good if the price falls by at least $k$ from one date to the next. As long as it has not given up, the price is

$$
p_0=b+s-x_0,\qquad p_t=b-x_t\quad (t\ge 1)
$$

If $c\lt k\le s$, then with correctors

$$
p_0=b+c,\qquad p_t=b\quad\text{and}\quad x_t=0\quad (t\ge 1)
$$

Without them the price is $b+s$, then $b$, then 0 for ever. For $b\lt k$ this is the only equilibrium. For $b\ge k$ it is the only one without chance, and there are others in which a coin that all can see tells correctors when to attack together.

- *Conditions.* Correctors are many and small, do not mind risk, know all this and foresee prices. They are there from the start, come and go without a fee, and may together sell as much as they like. No news comes, the value is never handed over to anybody, and the crowd does not look ahead.
- *Where it fails.* If the mistake does not depend on past prices, it cannot happen. If the crowd also learns as time passes, or a little from every wrong price, and nobody new joins it, the error fades in the end. If a part of the crowd is replaced at each date by newcomers who bring the old mistake from outside, and the value is never paid out, the mistake never dies out in a model of ours ([Chapter 11](../learning/README.md)). So without newcomers it stays for ever only if neither time nor a small error teaches the crowd. Among outcomes without chance correctors still leave at once, as long as this learning alone lowers the price by no more than the bill for a date. In the example the error also heals if the bill is 16, if correctors come a day late, if together they can sell no more than 5, or if there is one large corrector from the start (computed; for those who come a day late, by a short argument). In the one form with news without limit that we worked out, the error lasts long and not for ever.
- *Where.* Section 6.3.5. The proofs are those of Theorems 3.3, 3.4 and 3.6, and for a crowd that also learns in other ways 4.5 and 4.6, in [*When correctors end their own pay*](background/when-correctors-end-their-own-pay.pdf).

### The market of the hidden errors in symbols

The next two results share one market. The value at the time $t$ is $\mu_t$. News adds variance to it at the rate $\Sigma$, and it returns to its usual level at the rate $a$. The correctors together order $X_t$ per unit of time. The orders of the others are $\sigma_z\thinspace dZ_t$, where $Z$ is a Brownian motion that does not depend on the news and $\sigma_z$ is its strength. The public sees only the total flow $Q$, and the price is the value to be expected given the flow so far, with nothing taken off for risk:

$$
dQ_t=X_t\thinspace dt+\sigma_z\thinspace dZ_t
$$

$$
p_t=\mathbb{E}\left[\mu_t\mid Q_s,\enspace s\le t\right]
$$

A corrector hires capacity to trade for good, at the cost $k$ for each unit and unit of time. With the capacity $T$ an order $x$ costs $\frac{x^{2}}{2T}$. Without correctors the error is

$$
V_0=\frac{\Sigma}{2a}
$$

Each unit is counted at its value. So it is taken for granted that a corrector is paid in the end what the unit was worth, and does not mind waiting. If all correctors know the value itself, and the others trade whatever they lose, free entry leaves $V=2k$ if $2k\lt V_0$. If the cost is higher, nobody comes and $V=V_0$. That is told in [Chapter 4](../what-keeps-right/README.md), which also names those who had the factor of two before us.

### Knowledge in pieces

Let the value be the sum of independent parts of equal size, and let each of many small traders know one part and hire the means to trade for good. In an example with two parts each is ahead of the price by 1 per cent, which just pays the cost, and the price is wrong by 3.5 per cent. It would be 30 without trade. Each guesses that what the others know tends to offset their own part, and trades less. This holds for normally distributed news that fades at one rate, in a steady market where orders are in proportion to what traders know, and nobody minds risk. That such traders hold back was known, by computation for a few large ones ([Foster and Viswanathan, 1996](https://doi.org/10.1111/j.1540-6261.1996.tb04075.x), as restated by others; [Bernhardt, Seiler and Taub, 2010](https://doi.org/10.1007/s00199-009-0456-y)).

In symbols, let there be $m\ge 2$ parts, and let $V_i$ be the mean square of the error with which a trader who knows one part, and watches the flow, knows the whole value. Free entry fixes only how far each is ahead:

$$
V=V_i+2k
$$

If $0\lt 2k\lt\frac{V_0}{m}$, there is exactly one steady linear equilibrium. If $2k$ is larger or equal, nobody trades. As trading gets cheap against $V_0$, the error follows

$$
V^{3}\sim\frac{27}{4}(m-1)^{2}k^{2}V_0
$$

where the sign $\sim$ says that the ratio of the two sides tends to one. That an error follows the power two thirds of such a cost is not ours: it is in print for other markets with a cost and free entry (Kyle and Obizhaeva, 2019, read in part). We did not find the constant, or the law for parts. So the error falls more slowly than the cost: with a cost eight times lower, $V$ is about four times lower. For a cost that is not small the exact law is a curve. Put $\theta=1-\frac{1}{m}$, and let $y$ run over the numbers above one:

$$
w=\frac{3y+1}{(y+1)^{2}}
$$

$$
\zeta=\frac{2\sqrt{\theta}}{m(y+1)\sqrt{y-1}}
$$

$$
\frac{V}{V_0}=1-\left(\sqrt{\zeta^{2}+1-\theta w}-\zeta\right)^{2}
$$

$$
\frac{2k}{V_0}=\frac{V}{V_0}-\theta w
$$

Here $w$ is the share of the other parts that a trader still does not know. With $m=2$, a root of $V_0$ of 30 per cent and a root of $2k$ of 1 per cent, the curve gives 3.5 per cent, and the short formula 3.4. With ten parts the curve gives 7.1.

- *Conditions.* The parts are independent, move by normally distributed news that keeps trickling in with the same strength for each, and return at the same rate $a\gt 0$. The traders of every part use the same rule. Each trader is too small to move the price, knows one part and the flow, and does not mind risk. The public sees only the flow.
- *Where.* Section 6.4.1. The proofs are those of Proposition 3.1 and Theorem 4.1 in [*Hard to beat and still wrong*](background/hard-to-beat-and-still-wrong.pdf).

### The payers leave

Correctors live on what others lose to them. Let those others trade less the more they lose, and give up at a loss below what a perfectly right price would cost them. As the means to trade get cheaper the error falls, in the example to 18.1 per cent, and with one more small step the market is empty and the error is 30, as if nobody had known better. This compares lasting states, for normally distributed news that fades at one rate, for payers who choose once and for all, and for many small correctors who do not reckon with their answer. Correctors who come one after another and do reckon with it stop in time. A single corrector can still be driven out by cheaper means, if they think of the payers when deciding whether to stay and did not when choosing how sharply to correct. That a market can break down in this circle was known (Mendelson and Tunca, *Review of Financial Studies*, 2004; we read a working paper of 2000). So was it that cheap information can drive out people who know less (Fishman and Parker, 2015, read in part; about the trade that is lost, not the error), and that informed traders who foresee the reaction hold back (Kyle, Ouyang and Wei, 2011). Ours are news that keeps arriving, the size of the error, and the jump with its condition.

In symbols, for correctors who all know the value: when the error is $V$, the payers lose on each unit that they trade

$$
\ell=\sqrt{\Sigma-2aV}
$$

A perfectly right price costs them $\sqrt{\Sigma}$. Let the volume $\sigma_z$ that they trade be a function $D(\ell)$ that does not rise with the loss and is zero from the loss $L$ on, with $0\lt L\lt\sqrt{\Sigma}$. The most accurate price that they can bear then has the error

$$
V_L=\frac{\Sigma-L^{2}}{2a}
$$

Let $0\lt 2k\lt V_0$. If $V_L\lt 2k$, there is exactly one open market, and in it $V=2k$. If $V_L\ge 2k$, there is none, and $V=V_0$. In the example $L$ is $0.8\sqrt{\Sigma}$ and the root of $V_0$ is 30 per cent, so the root of $V_L$ is 18: just above it the market is open, and at 18 it is empty.

If correctors come one after another and reckon with the answer, they leave the larger of $2k$ and a level $V_c$ above $V_L$. If the volume falls in a straight line with the loss,

$$
V_c=\frac{2\sqrt{V_L V_0}}{1+\sqrt{\frac{V_L}{V_0}}}
$$

In the example its root is 26 per cent, and a lower cost changes nothing from there on.

- *Conditions.* The news is normally distributed and keeps trickling in, as a Brownian motion does. The orders of the payers tell nothing about the value. $D$ is continuous, and positive below $L$. The payers choose their volume in advance, by the loss that they expect. For the first statement correctors are many and small and take the volume as given. Each hires one fixed amount of capacity, for good and not by lot, and pays for it whether it is used or not. For the second, the volume adjusts to the capacity present, at the largest level at which a market is open, and the capacity that a loss can sustain rises to one point and falls after it, as it does for the straight line.
- *Where it fails.* If the payers still trade at the loss $\sqrt{\Sigma}$, there is no such border.
- *What it does not say.* It is not shown that the market must be open above the border. For any given amount of capacity an empty market fits too, and that free entry rules this out we have not shown.
- *Where.* Section 6.4.2. The proofs are those of Theorems 4.1 and 4.2 in [*When correction stops*](background/when-correction-stops.pdf).

### A value that is never shown

Then correctors are paid only if the price comes round while they hold. Multiply their risk aversion, their yearly bill as a share of wealth, and the years that a mistaken trade lasts. Above about 0.17 no small corrector stays. Below it a market can be fairly right, or stay without correctors although it could have them. This is for one asset, in a steady market where orders are in proportion to what traders know, trading is free, nothing else about the value leaks out, and the public knows how strongly correctors trade. That short horizons can keep knowledge out of a price was known, and so was it that with noise that lasts a market can then have several equilibria, which differ in how much the price tells (Cespa and Vives, *Journal of Finance*, 2015; we read the authors' version). That a market may stay in the worse of two states was known with another cause (Dow, Han and Sangiorgi, *Review of Financial Studies*, 2021).

In symbols, let the value move by news of the rate $\Sigma$ as before, but without a return to a usual level, and let mistaken trades, which come by chance, be undone at the rate $\nu$ a year. Measure the error by $u=\frac{V\nu}{\Sigma}$. A small corrector with the absolute risk aversion $g$ then earns, in money and per unit of time,

$$
\frac{\nu}{g}\cdot\frac{u}{(1+u)(2+u)}
$$

This is small when the price is nearly right, and small again when it is very wrong. It is highest at $u=\sqrt{2}$. (This market has no capacity to hire. The bill here is for being there.) So if the bill is $\chi$ per unit of time and

$$
\frac{g\chi}{\nu}\gt 3-2\sqrt{2}
$$

which is 0.1716, no steady linear outcome with small correctors exists. That a number can divide markets with and without a lasting price was known, for holders who live a short time and must sell to others who fear risk (Spiegel, *Review of Financial Studies*, 1998, read in part as the working paper of 1996). With the relative risk aversion $\gamma$ and the bill $c$ as a share of wealth, $g\chi$ is $\gamma c$. Below the border there are two such outcomes, at the two roots of

$$
u^{2}+\left(3-\frac{\nu}{g\chi}\right)u+2=0
$$

At every bill there is also the state without correctors, in which the public ignores the flow and the error grows without end. With $\gamma=3$, a bill of 1 per cent of wealth a year and mistaken trades that last 4.44 years, the product is 0.133 and the roots are 0.5 and 4. If news moves the value by 20 per cent in a year, these are errors of 30 and 84 per cent. The border is reached when mistaken trades last 5.7 years.

- *Conditions.* There is one asset. News trickles in as a Brownian motion, and so do the new mistaken trades, independently of it. Those who make them do not react to what they lose. The public sees only the sum of all positions, the price is its best estimate, and it knows how strongly correctors trade together. Correctors are small, know the value and look ahead.
- *Where it fails.* If the public also has a signal from outside, one that alone would hold the error at $\frac{\Sigma}{d}$, the state without correctors lasts only if $g\chi\ge d$. For correctors who are judged at every moment the border is lower, at one eighth.
- *Where.* Section 6.4.4. The proof is that of Theorem 8.1 in [*When correction stops*](background/when-correction-stops.pdf).

### Slow on purpose

If news comes in jumps of which the public is not told, one trader who alone sees them leaves an error in every equilibrium, however cheap trading is. The jumps are independent, the trader does not mind risk, and the value returns to its mean. That an equilibrium exists we know only for a value that switches between two levels at equal rates. A second trader who knows the same can make accurate prices possible again. That one trader may leave a lasting error was known for some smooth news (Sadzik and Woolnough, *Journal of Economic Theory*, 2021).

- *Where.* Section 6.4.5. The proof is that of Theorem 9.1 in [*When correction stops*](background/when-correction-stops.pdf). It gives no size for the error that is left, so there is no formula here.

## What the evidence says

No theorem of this chapter is refuted by what we found, but nothing that we found speaks for us alone either. The evidence is against three of seven results, on narrow grounds. Day traders in Taiwan lost as a group every year and yet kept their share of all trading, since others came for those who gave up; so correction need not drive away the trading that pays for it. One weak test points against the claim that separate errors are smaller where there are more shares. And in three laboratory studies overpricing tended to end sooner, not later, where it was easier to bet against it. What we expected on this last point was written down after the rest, at 18:16:30 UTC on 25 December 2026, and before its own search. For the rest the signs are mixed, or were expected by others, or no study meets our conditions.

| Result | What published studies say |
|---|---|
| Knowing is not enough | *Mixed.* In one laboratory study two of six people who read rightly were enough to bring the price right, against us. In others an error stayed, which others expect too. Nobody has made a market larger and kept its make-up. |
| Slow mistakes are left alone | *Cannot tell.* Our own part, a highest bill set by the speed of the mistake, is untested. That those who can stay take the slow errors is found, but others expected it before us. Two studies of funds lean against us without testing it. |
| An error that all prices share | *Speaks against.* Weakly. The one test near to our own sign points the other way, but its authors left it out of their later draft. A new study doubts that single shares foretell growth of earnings better than the whole market. The rest is untested. |
| Knowledge in pieces | *Cannot tell.* No study meets the conditions. We found none in which knowledge put together beats a price several times over. Laboratory markets with divided knowledge go both ways. |
| Better correction can end in none | *Speaks against.* Against the use of the first two parts, by one study: day traders in Taiwan lost every year and yet kept their share of all trading. No refutation: the results say what can happen. The third part, on values that are never shown, is untested. |
| A few rivals who hold back | *Cannot tell.* No study meets the conditions. In laboratory markets for goods more than two rivals rarely held back, as others expect too. We have not shown that three are few enough there. With two who see only a noisy result it is rare too. |
| Correctors who end their own pay | *Speaks against.* Against its use in the markets studied, not against the theorem. In three laboratory studies overpricing tended to end sooner, not later, where betting against it was easier; firmly in one only. We read the times from graphs. Prices often fell below the value afterwards. |
| Shares of an error | *Cannot be observed.* This is bookkeeping and true by definition. It cannot fail. |

Studies so far: speaks against 7, mixed 1, cannot tell 49. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:53:27 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- Whether correctors of an error that everybody can see end their own pay in any real market. In a model of ours they can, if a crowd gives up its mistake after a large fall of the price and not after a small one. If the mistake does not depend on past prices, they cannot. That people learn in this way has not been measured, as far as we found. For errors that live on people who follow the price, or whom the high price wins over, four background texts have theorems on when they can last. None of them shows that correctors of such an error can take away a fall that would have taught the crowd, and none of the numbers that decide has been measured by us. A model of others comes near, by simulation and with a fixed number of people who choose between two rules (De Grauwe and Grimaldi, Sveriges Riksbank Working Paper 164, 2004; read in part). After a large push nearly all give up going by value, since the other rule has done better by what each earned less its risk. Without new shocks the price then stays away from the value. Nobody in the model looks ahead or has a bill to pay. In an earlier version by the same authors, where those who go by value feel safer as the gap widens, such resting places can disappear (Grimaldi and De Grauwe, CESifo Working Paper 1045, 2003; read in part).
- Which obstacle counts in which market, and whether any real market stands beyond one of our borders.
- What clients, benchmarks and margin do in our models. Except for one sum on ruin, they are missing there.
- How fast correctors and payers come and go, and whether payers leave when they lose. There are signs that many do not.
- How much correctors foresee of the answer to what they do.
- What error is left by somebody who pays once and may then trade for ever.
- Whether hidden errors have other outcomes than those that we found.

## What is in the chapter

| Part | What it tells |
|---|---|
| 6.1 The question | Palm, the five things that a corrector needs, visible and hidden errors, and the example markets. |
| 6.2 What is known | Who cannot act, who does not gain, who cannot hold out, who is bound by a contract, and what is seen only through an estimate. |
| 6.3 What we add: errors that everybody can see | Why free information is not enough, bills that run while waiting, having to sell again, and an error that all prices share. |
| 6.3.5 Can it stop altogether, by itself? | Six cases in which nobody corrects a visible error, a model in which correctors themselves take away what would have ended it, and mistakes that renew themselves. |
| 6.4 What we add: errors that only some can see | Payers who leave, the last corrector, a value that is never shown, a trader who is slow on purpose, and a few who hold back together. |
| 6.4.1 Knowledge in pieces | A price that is hard to beat and still wrong, how this agrees with other models, and two remedies. |
| 6.5 Several at once | What studies report about the obstacles, and what our theorems say, in two tables that are not joined. |
| 6.6 What the evidence says about our results | Published studies held against seven results of the chapter: no theorem is refuted, and nothing found speaks for us alone. Three results have evidence against them, on narrow grounds: in three laboratory studies overpricing tended to end sooner, and not later, where betting against it was easier, day traders in one market lost as a group and yet kept their share of trading, since others came for those who gave up, and one weak test points against the claim that separate errors are smaller where there are more shares, while a new study doubts that single shares foretell the growth of earnings better than the whole market does. |
| 6.7 What is open | Nine things that the chapter leaves open. |

The text is [why-correction-fails.pdf](why-correction-fails.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.10, 26 December 2026. Chapter 6 no longer says that we have no theorem on errors that live on people who follow the price. That had been out of date since v53.7. Section 6.3.5 now tells what four background texts say on when such an error can last. None of the numbers that decide has been measured by us. *When does a wrong price last?* is new among them.

## Background texts

The proofs and further detail stand in these texts.

| Part | Read |
|---|---|
| The question: what stops a corrector | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4 |
| To know: knowledge in pieces | [*Hard to beat and still wrong*](background/hard-to-beat-and-still-wrong.pdf), Sections 1, 5, 8, 10; [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.1 |
| To be able: bans, fees, few shares to lend | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.2; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Sections 4.1, 4.4; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 3 the part "Who explains it, and how"; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), in Section 6 the parts "What happens", "What sets the fee: a model that sets fee, lent shares and price together", "Does the fee carry into the price? Three tests" and "How firm" |
| To gain by it: cost and bills | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.3; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), Section 5; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Sections 5 and 6 the part "Who explains it, and how"; [*How long can a mistake last that everybody sees?*](../how-long/background/how-long-can-a-mistake-last.pdf), Section 4 |
| To hold out: ruin, clients, benchmarks, crowds | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.4; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Sections 4.2 and 4.3; [*What helps*](../what-helps/background/what-helps.pdf), Section 4; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), Sections 3 and 4, 7; [*What trading does to a price*](../going-wrong/background/what-trading-does-to-a-price.pdf), Section 5.5; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 2 the part "Who explains it, and how" |
| To hold out against a crowd that follows the price, and what keeps its mistake alive | [*What keeps an error alive when people follow the price*](background/what-keeps-an-error-alive.pdf) (new in v53.7; joins Chapters 6, 8, 9 and 10) |
| When correctors who stop where the bet stops paying keep a mistake alive, and one condition for believers, units and correctors | [*Can more correction keep a price wrong?*](background/can-more-correction-keep-a-price-wrong.pdf) (new in v53.8; joins Chapters 6, 7, 9 and 10) |
| When an error really lasts, when it can end only because its end is expected, what a little chance then decides, and why nobody ends what would be cheap to end | [*When does a wrong price last?*](background/when-does-a-wrong-price-last.pdf) (new in v53.10, longer in v53.12; goes on from the text above) |
| When those who correct die out before the mistake does | [*Who stays to correct?*](background/who-stays-to-correct.pdf) (new in v53.9) |
| To compare: errors that all prices share | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.5; [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Sections 7.1, 11.3 |
| Too few correctors, or slow ones: hidden errors | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 4.6; [*When correction stops*](background/when-correction-stops.pdf), Sections 9 and 10 |
| When correction stops altogether: hidden errors | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 5.3; [*When correction stops*](background/when-correction-stops.pdf), Sections 1, 3 to 5, 8; [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendices F.1 and F.2; [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Sections 6.2, 16.3 |
| Several obstacles at once, and where it stands | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 5.2; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 4.5, and in Section 4 the part "How firm"; [*When correction stops*](background/when-correction-stops.pdf), Section 12.1 |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
