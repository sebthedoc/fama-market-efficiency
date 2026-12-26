# 3. Seeing a wrong price

How can one see or measure that a price is wrong, when the right value is not known?

Consensus in existing literature: *Partly settled.* Where the value is known from outside, gaps have been measured, some of them large and long. For the level of a whole market there is no agreed measure. Ours: a proof, in a model, that for a record of any given length an error that fades slowly enough, and that nobody corrects, is not found reliably by any test on the returns of one thing alone.

Text: Written.

## The question

Royal Dutch and Shell Transport were two companies, quoted mainly in the Netherlands and in London, that had agreed to share everything in the proportion 60 to 40. So Royal Dutch as a whole should have cost 1.5 times as much as Shell, whatever the oil would bring (Froot and Dabora, *Journal of Financial Economics*, 1999). But prices of such twin companies do part. In a study of twelve pairs from 1980 to 2002, every pair was at some time more than 15 per cent off (de Jong, Rosenthal and van Dijk, *Review of Finance*, 2009).

For most things there is no such second price. A price is wrong, relative to some information, if it differs from what that information leads one to expect of the later payments, discounted for time and for risk. That value is not written anywhere. An error is *visible* if it is an error relative to what is public. It is *hidden* if it lies between the value given public information and the value given what some people know, or could find out at a cost. What nobody could know beforehand is surprise, and no error.

So the chapter asks how one can see or measure that a price is wrong when the right value is not known, and what each kind of evidence assumes.

## The short answer

Wrong prices are seen in two places. Where many bets are settled, one can see whether things priced at 10 cents happen one time in ten. And where one claim has two prices that the same people can pay, at least one of them is wrong. Elsewhere the error is estimated, and the estimate is as good as its yardstick. For whoever says that a price is wrong must also say what return people require for holding the thing, and may be wrong about that. The field calls this the *joint hypothesis problem* (Chapter 2). The usual tests look at returns, that is, at what somebody earned. The field calls a price *efficient* in the semi-strong form if it is right relative to public information. But that a price is hard to beat does not show that it is right: an error that fades slowly changes the price a little each month, and the little is lost in the news. This has been known since the 1980s ([Shiller, 1984](https://doi.org/10.2307/2534436); [Summers, 1986](https://doi.org/10.1111/j.1540-6261.1986.tb04519.x)).

What we bring is a limit, in a model, for every test that uses the returns of one thing alone. For a record of any length and an error of any size there is a speed of fading so slow that no such test finds the error noticeably more often than it raises a false alarm. News and mistakes are normal and independent there, every mistake fades at one rate, and nobody corrects. Looking at payouts helps less than one would think: the extra growth that a price asks for never exceeds the usual payout yield, so the wait until it is refuted has a floor that no size of the price can lower. We also show when, before the value is seen, prices and orders set no upper limit to a hidden error: if the value wanders around a level, no range for it is known, nobody can say how much it varies, and what some people know, who do not trade on it, never comes to light within the record.

## What research has found

- *Prices swing more than later payments explain at a constant discount rate.* Robert Shiller showed it for a century of American shares (*American Economic Review*, 1981). His test had faults. Better ones still reject right prices with a constant required return, under stated assumptions on dividends ([West, 1988](https://doi.org/10.2307/1911841), read in a draft). They cannot say which half of that pair fails.
- *Low returns have followed high prices, but this was hard to use at the time.* A forecast of American returns from dividends and prices, fitted only on earlier years, does worse than the plain average (Goyal and Welch, *Review of Financial Studies*, 2008). With weak limits on the forecasts many rules do better than the average, by a small margin ([Campbell and Thompson, 2008](https://doi.org/10.1093/rfs/hhm055), abstract).
- *Surveys point both ways.* In six series, expected returns on American shares are higher when prices are high against dividends, and in five of the six they are clearly higher after good returns (Greenwood and Shleifer, *Review of Financial Studies*, 2014, read as a working paper). Large asset managers expect less above the yield of bonds when prices are high (Dahlquist and Ibert, *Review of Financial Studies*, 2024). A survey does not show how wrong a price is, and what the answers mean is disputed.
- *News enters prices fast.* On average prices seem to adjust to news about a firm within a day ([Fama, 1991](https://doi.org/10.1111/j.1540-6261.1991.tb04636.x)). This speaks for prices, and does not show that they were right before the news. The same survey tells that company insiders earn on their own trades. In our words that is a hidden error found directly, if the model of the usual return is right.
- *Bets on long shots lose more, at least at American horse races.* In millions of starts of American horses, bets on unlikely winners lose more than bets on favourites (Snowberg and Wolfers, *Journal of Political Economy*, 2010).
- *One claim can have two prices for long.* Twelve pairs of twin companies were on average 4 to 12 per cent off, by the study named above. How much of the gaps between two claims is error is disputed, since the claims may differ in tax, in votes or in how easily they can be sold.
- *A value may be estimated,* from a model, later returns, a comparison group or a usual level. Each can take for an error something that is none. Harvey, Liu and Zhu argue that most of the patterns in returns claimed so far are likely false ([2016](https://doi.org/10.1093/rfs/hhv059), abstract).

## What we bring

The results are proved in models, several of them with elementary means, and some figures are computed. No human referee has examined the proofs. Of the first limit only the last step of the arithmetic has been checked by machine. In the models there is no interest and no pay for risk unless a part says otherwise. On a real market the question what return people require comes back.

Each result stands first in words and then in symbols. They do not share one market: each heading says what it assumes.

### The two errors in symbols

The value at the time $t$, given what the best informed know, is $\mu_t$. The best estimate that the public can make of it is $\hat{\mu}_t$, and the price is $p_t$. The visible error is $p_t-\hat{\mu}_t$ and the hidden error is $\mu_t-\hat{\mu}_t$. Their mean squares are $U$ and $V$. The visible error is itself public, so the two are unrelated and their mean squares add up:

$$
\mathbb{E}(\mu_t-p_t)^{2}=V+U
$$

A typical error is the root of such a mean square. The price is right relative to public information if $U=0$.

### A limit for tests on returns

Let the error be typically four times the monthly news, and half of it gone after 69 months. With fifty years of monthly returns and a false alarm once in twenty, the best test finds it with a chance of 0.065, as we computed. A longer record does find it in the end: the chance is 0.16 after 500 years. Error means here the distance from the best public estimate. Besides the conditions named in the short answer, the limit needs that this estimate moves in normal steps that nobody can foresee, that every investor's mistake counts alike, and that the length of the record is fixed first and the slowness second. It does not cover a test that also sees dividends or pools many shares. That usual tests have little chance here is the point of Summers, and the nearest result that we know is that of Stephen Blough (*Journal of Applied Econometrics*, 1992, read in abstract only). Ours is an explicit bound for one pair of models.

In symbols, let the monthly news be typically of the size $\sigma_\mu$, and let the share $\vartheta$ of an error be left after one month. The price change of a month then has the variance

$$
\sigma_r^{2}=\sigma_\mu^{2}+2(1-\vartheta)U
$$

A test sees $n$ such changes and raises a false alarm with the chance $\alpha$ when they are independent and normal, with mean zero and this same variance. If $2(1-\vartheta)U\le\sigma_\mu^{2}$, its chance of finding the error is at most

$$
\alpha+\sqrt{\frac{D}{2}}
$$

where $D$, the relative entropy, says how far apart the two kinds of record are for the best test between them, and

$$
D\le n\left(\frac{U}{\sigma_r^{2}}\right)^{2}\frac{(1-\vartheta)^{3}}{1+\vartheta}
$$

As $\vartheta$ comes near to one, the right side goes to nothing for every fixed $n$ and $U$. A worked example, with the numbers of the case above: $U=16\sigma_\mu^{2}$, $\vartheta=0.99$, $n=600$ and $\alpha=0.05$. Then $D$ is at most 0.044, and the bound allows a chance of at most 0.20. The 0.065 above is the chance of the best test, computed for this case and not proved.

- *Conditions.* There is one thing to trade. The best public estimate is a random walk with normal steps of the same typical size. Each unit of mistaken demand moves the price by the same amount. Each person's mistake is normal, does not depend on that estimate, and fades at the same constant rate, and new mistakes, shared and separate, come in at the same strength all the time. All investors have the same weight, and nobody corrects. The test sees the returns of one thing and nothing else.
- *Where it fails.* For a given slowness a longer record does find the error in the end.
- *Where.* Section 3.5.1. The proof is Theorem 11.2 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### Even the one who knows can hardly prove it

A share is 30 per cent too dear, half of the error goes in three years, and a bet against it swings by 20 per cent a year. Somebody who knows all this and watches for ever can show from their own returns, with a false alarm once in twenty, that there was something to gain with a chance of no more than 0.13. It would be otherwise only for an error that is very large beside these swings, here 118 per cent of the value. Many independent bets prove skill much sooner. The numbers are invented and the test is the standard one for a known signal in noise. That such errors are hard to detect was shown by Summers and by Poterba and Summers (*Journal of Financial Economics*, 1988), and Summers added that speculators share the difficulty.

Here there is no crowd and no model of mistakes. In symbols, let the error be $g_0$ at the start and close at the rate $\theta$, so that $g_0e^{-\theta t}$ is left after the time $t$. A bet against it earns $\theta g_0e^{-\theta t}$ a year on average and swings by $\omega$ a year. A test with the false alarm $\alpha$ then finds the gain with a chance of at most

$$
\Phi\left(z-\Phi^{-1}(1-\alpha)\right)
$$

where $\Phi$ is the normal distribution function and, however long one watches,

$$
z^{2}\le\frac{\theta g_0^{2}}{2\omega^{2}}
$$

With $g_0=0.30$, $\theta=\frac{\ln 2}{3}$ and $\omega=0.20$ this gives $z=0.51$ and a chance of 0.13. For the usual two standard errors, $z=2$, the error would have to be $g_0=1.18$.

- *Conditions.* The size of the error, its direction and its speed are known, and it closes at that constant rate. The swings are those of a Brownian motion (small independent pushes) of constant strength. The other case, against which the test decides, is a bet with the same swings that earns nothing on average. One test reaches the limit.
- *Where.* Section 3.5.2. The proof is Theorem 10.6 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### Many shares help little if the error is slow

Correctors, that is, people who trade against an error for gain, pay a fixed bill and may come freely, and each period's claim is settled at its value. Then there can be a market in which nobody else would gain by coming, the typical error of a share stays above a certain size however many shares there are, and on a record of a given length no test on returns finds the error much more often than it raises a false alarm, if it fades slowly enough. What stays is the error that the shares have in common. The conditions are strong. Correctors decide from the laws of the errors and the news alone. News, shared errors and separate errors are normal and independent of each other, the errors fade at one rate, the shared error moves the shares in the same proportions as the shared news, and the net supply is zero.

That speculators who dislike risk would not remove an error that tests cannot find is the thought of Summers. That free entry leaves an error of a definite size was known for one mistake with a normal law (Grossman and Miller, *Journal of Finance*, 1988), and that mistakes along common movements are the ones that stay is the point of Kozak, Nagel and Santosh (*Journal of Finance*, 2018). Ours are the bound for tests on returns and the floor in one market.

This is a market of its own, with trade once in each period. In symbols, let $\gamma$ be the correctors' dislike of risk and $\chi$ the bill for coming, paid for one period and counted as a sure loss. There is no other cost of trading. Let the news that all shares have in common have the variance $\sigma_m^{2}$ in one period, and let $B$ be the mean square of the shared mistake of the crowd. As the number of shares grows without limit, the mean square of the shared error, for each share, tends to

$$
\min\left(B,\enspace 2\chi\gamma\sigma_m^{2}\right)
$$

With $\chi\gamma=0.02$, $\sigma_m=0.20$ and a shared mistake of 20 per cent, 4 per cent is left. A test on $n$ periods of the returns of all shares has at most the chance $\alpha+\sqrt{\frac{D}{2}}$ of finding the errors, now against normal returns that are independent from period to period and move together across shares as these do, and, if $4(1-\vartheta)\chi\gamma\le 1$,

$$
D\le n\left(2\chi\gamma\right)^{2}\frac{(1-\vartheta)^{3}}{1+\vartheta}
$$

for every number of shares and of investors.

- *Conditions.* Besides those above: the correctors know the best public estimate, all dislike risk to the same constant degree, and take the best position. The mistaken money demands in proportion to the gap that it sees. The number of correctors is the same in every period. The news is independent from period to period. The part of it that each share has for itself has the same variance for all shares and is unrelated between them, and the exposures of the shares to the shared news have a mean square of one. The error that each share has for itself falls to nothing as shares are added.
- *Where it fails.* The settlement at the value spares the corrector the wait. Somebody who has to sell at the next price gains less from a slow error, and these bounds do not hold as they stand. Somebody who sees the values at which the claims are settled has more to go on than returns.
- *Where.* Section 3.5.3. The proof is Proposition 11.4 and Corollary 11.5 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### Why an absurd price cannot be refuted in time

One would think that the more absurd a price is, the sooner it is shown to be wrong. But for a price that is too high to be right after all, payouts would have to grow only a little faster than they do. If a thing is fairly priced when it pays 4 per cent a year, it is right at twice that price if payouts grow 2 points a year faster for ever, and at ten times the price with 3.6 points. The extra growth never exceeds the usual payout yield. Payouts wander by more than that from year to year, so it takes long to show that the growth is not there.

In symbols, let $d$ be the usual payout yield, $s$ the yearly news in payouts and $M$ the price over the value. The price is right if payouts grow faster by

$$
\delta=d\left(1-\frac{1}{M}\right)\lt d
$$

and no test on prices and payouts with one false alarm in twenty has an even chance of refuting that before

$$
\left(\frac{1.645\cdot s}{\delta}\right)^{2}\gt\left(\frac{1.645\cdot s}{d}\right)^{2}
$$

years. With $d=0.04$ and $s=0.10$ this is 68 years for a price twice the value, 21 for one ten times the value, and never less than 17. The numbers are invented.

- *Conditions.* The required return is known (the usual growth need not be, since the price itself says which growth it needs), the news in payouts is lasting and normal, and what has to be refuted is that the price is right now, with faster growth since the record began. How the price moved before is left open.
- *Where it fails.* Where payouts are steady the wait is only a few years. It does not bind somebody who knows the value in another way, from the business itself, from a twin with the same payouts or on a day when the value is paid. The claim that the price was right all along can be refuted sooner. The claim that people now ask a lower return can never be refuted from one thing alone.
- *What is known.* The growth that a price asks for is Gordon's formula. That tests need very long records was shown by Summers. We did not find the floor under the wait in print. That was one search, and several works close to it could not be opened.
- *Where.* Section 3.5.4. The proof is Theorem 1.2 in [*Why an absurd price cannot be refuted in time*](background/least-wait.pdf).

### Which wrong prices can be found out?

A wrong price is found out through something that shows what the price should be. What there is to look at can be seen before anything has gone wrong. Does the thing pay a known sum on a known day, or does it end? Can its value be seen in another way, from what it costs to make another one or from a second thing with the same payouts? Are there things like it whose prices are not wrong in the same way? Does it pay now, and steadily? If it pays nothing yet, is there a date?

Where all the answers are no, prices and payouts cannot show that the price is wrong. This can be said beforehand of two sorts of things: those that pay nothing yet, promise no date and have no second thing with the same payouts beside them, and those that are dear alike as a whole kind, or stand alone, while nobody knows what return people ask for.

In years, for a price of twice the value, with one false alarm in twenty allowed and invented figures (a usual payout of 4 per cent of the value, payouts that wander by 10 per cent a year):

| The thing | Years until proof has an even chance |
|---|---|
| Pays a known sum on a known day, return known | none |
| Pays for 30 years and then ends, while the mistake stands still, watched from the first year, return known | 7 |
| One dear thing, named beforehand, beside 19 like it that are rightly priced, their payout news closely alike (correlation 0.8), return unknown | 14 |
| Pays for ever, stands alone, return known | 68 |
| A whole kind dear alike, return unknown | never |
| Pays nothing yet, no date promised | never |

- *Conditions.* The news in payouts is lasting and normal, and its size and how far it moves together are known. Like things share the return that people ask for. What has to be refuted is that the price is right now.
- *What it does not say.* It is about proof from prices and payouts and not about what makes a mistake end. A price can fall without anybody having proved anything. It is theory, and nobody has measured the years.
- *What is known.* The main thought is old: Fama wrote that prices can be tested only together with a view of the return people expect, Samuelson that markets may be right about single shares and wrong about the whole, Cochrane that a bubble can only mean a return that is too low by some theory. Jung and Shiller test whether the growth comes that a price needs. Only the bound, the years and the order of things by the time that proof takes were not found in print. That was one search, and some works close to it could not be opened.
- *Where.* Section 3.5.5. The proofs are in [*Which wrong prices can be found out, and which cannot*](background/which-wrong-prices.pdf).

### What outcomes show

When contracts that pay one dollar or nothing are settled, the average squared miss holds visible error, hidden error and surprise together. So it is an upper limit to the squared error. If somebody can do better than the price with nothing but what those who trade know, the difference is a lower limit. This is arithmetic of a kind known from Glenn Brier (*Monthly Weather Review*, 1950) and Allan Murphy (*Journal of Applied Meteorology*, 1973, read in abstract).

In symbols, let $Y$ be what the contract pays, one or nothing, and let $M=\mathbb{E}(Y-p_t)^{2}$ be the mean squared miss of the price. The value $\mu_t$ is now the best forecast from all that the correctors know. Then

$$
M=\mathbb{E}(Y-\mu_t)^{2}+V+U
$$

The first part is surprise. If a forecast that uses nothing beyond what the correctors know has the mean squared miss $M'$, then

$$
M-M'\le V+U\le M
$$

For the visible error alone there is a lower limit too. If a forecast from the public record has the mean squared miss $M''$, then $U\ge M-M''$.

- *Conditions.* The outcome is seen, and the price is public. The price need not be right, and no model of the value is needed. For real bets one assumes besides that a small bet carries no pay for risk.
- *Where.* Section 3.6.1. The proof is Proposition 9.1 in [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf).

### What prices cannot show before the value is seen

In an example, a price that is right relative to public information swings by 20.7 per cent a year. Its typical error can be 15 per cent or 30, and the prices look exactly alike. Only how much the value swings differs, and the public does not see it.

In symbols, let the value be pulled back to its level at the rate $a\gt 0$. For every market with the hidden error $V$, and for every number $s\gt 0$, there is another with the same prices, orders, noise and costs, the same average gain for every trader and the same visible error, in which the mean square of the hidden error is

$$
V+s^{2}
$$

So nothing in the record sets an upper limit. In the example, let the price swing by $m$ a year and the value by $w$. If the price is right relative to public information, then

$$
V=\frac{w^{2}-m^{2}}{2a}
$$

With $m=0.207$ and departures that die out by 2 per cent a month, which is $a=0.242$ a year, a value that swings by $w=0.232$ gives a typical error of 15 per cent, and $w=0.294$ gives 30. The price shows $m$ and not $w$.

- *Conditions.* The noise in the orders is unrelated to the value and foreseen by nobody, and nobody can tell which way the value will move next, apart from the pull. The yearly swings $m$ and $w$ are counted net of that pull. In the formula with $m$ and $w$ the value has been moving for long, so that its typical distance from its level no longer changes, and $V$ is the average over a long time. The added part of the value moves independently of all that is ever seen and traded on. No range for the value is known, nobody can say how much it varies, and the added part never comes to light within the record. It counts as error and not as surprise only if somebody knows it, or could find it out at a cost, and does not trade on it.
- *Where it fails.* If the value is known to lie between zero and one and the price is right relative to public information, the mean squared error is at most the mean of $p(1-p)$. A contract that always costs 70 cents then misses by at most 46 cents in the typical case, surprise included.
- *Where.* Section 3.6.2. The proofs are Theorem 11.1, Proposition 11.2 and, for the example, Theorem 10.1 in [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf). They are elementary.

### What prices and orders show

For prices that are right relative to public information, what price and orders have in common is the pay of the informed, if the orders of the uninformed have nothing to do with the news, which is the condition most likely to fail. That the gain of those who know can be read from how prices and orders move together was known, among others from the model of Albert Kyle (*Econometrica*, 1985). Kadan and Manela (preprint, 2026) have made such a reading for American shares.

In symbols, those who know order $X_t$ per unit of time, and the orders of the others are noise. The public sees the total flow $Q$. Cut the time up to $H$ into short steps of the length $\delta$. In the step $k$ let $\Delta Q_k$ be the change of the flow, and $\Delta p_k=p_{t_{k+1}}-e^{-a\delta}p_{t_k}$ the change of the price less the known pull to its level at the rate $a$. The expected gain of those who know, before their costs, is

$$
\mathbb{E}\int_{0}^{H}X_t(\mu_t-p_t)\thinspace dt
$$

and it equals

$$
\lim_{\delta\to 0}\thinspace\mathbb{E}\sum_{k}\Delta p_k\thinspace\Delta Q_k
$$

If the noise has the strength $\sigma_z$ and the correlation $r$ with the news, and the news is normal, keeps trickling in as a Brownian motion does, and adds variance at the rate $\Sigma$, the reading is wrong by

$$
r\sigma_z\sqrt{\Sigma}
$$

per unit of time. With $r=0.1$ it shows a tenth of the most that informed traders could ever take, even if there is none.

- *Conditions.* The price is the best public estimate. The orders have finite mean squares. The noise is a Brownian motion for all that anybody knows, and unrelated to the news; only the formula with $r$ lets it move with the news. Nobody can tell which way the value will move next, apart from the pull to its level.
- *Where it fails.* The reading works in one direction only: a price that breaks such an equation is not right relative to public information, and one that satisfies it may still be wrong. On a single market it needs a very long record.
- *Where.* Section 3.6.3. The proofs are Theorem 10.2 and Proposition 10.3 in [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf).

### What the life of a push tells

A fund sells a large block because its clients want their money, and the price falls although nothing is known against the share. We call this an empty push. In the simplest market whose price is right relative to public information, the hidden error can be read from how long the price remembers such a push, together with how much the price swings in a year. The rule and this use of it are from Kyle and Obizhaeva (draft of 2019). This is not a law: in another model the same error goes with short and with long lives, according to how news enters the price. What carries over is a floor: a price that still remembers many empty pushes is at least as wrong as they are together, visible and hidden errors counted as one. This is a standard fact, and a floor of the same form was in use before us ([Hasbrouck, 1993](https://doi.org/10.1093/rfs/6.1.191), read in abstract and in later accounts).

In symbols, the rule of Kyle and Obizhaeva is, with $m$ again for the yearly swing of the price and $\tau$ for the mean life of a push in years,

$$
\sqrt{V}=m\sqrt{\tau}
$$

In their example the price swings by 35 per cent a year and a push is half gone after a year, so $\tau=1.44$ and the typical error is 42 per cent.

For the floor, let the push $i$ have the variance $\sigma_i^{2}$, and let $\psi_i$ be the part of it that is still in the price. Then

$$
V+U\ge\sum_{i}\sigma_i^{2}\psi_i^{2}
$$

- *Conditions of the rule.* The value is a Brownian motion without a pull to a level, the noise in the orders is one too and unrelated to it, and the public sees nothing but the flow of orders. The correctors order in proportion to the gap, and the market has settled into a steady state.
- *Conditions of the floor.* The pushes have mean zero, and are unrelated to each other and to the value. The price need not be right.
- *Where it fails.* The rule covers only an error that the public has not noticed, and fails where correctors treat a gap made by news differently from one made by a push. A short memory of pushes proves nothing. Orders of real people are seldom truly empty.
- *Where.* Section 3.6.4. The proofs are Proposition 12.1, for the rule, and Theorem 12.2, for the floor, in [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf). Both are elementary.

## What the evidence says

No study that we found supports a result of this chapter against its rivals, and none refutes one. Things known to be priced apart do not always pass tests on returns, though what is found there does not look like a slow error. Many bets together mostly did not stand clear of chance. The floor in per cent should not be used, since large orders do not cost what it assumes. Our reading of prices and orders was not tested.

| Result | What published studies say |
|---|---|
| The returns of one thing do not show a slow error | *Mixed.* Things known to be priced apart do not always pass the tests on returns, but what is found there does not look like a slow error that fades. Many bets together mostly did not stand clear of chance, against our expectation. Nobody tested single bets. |
| Outcomes set limits to the error, and what correctors earn sets a floor | *Cannot tell.* The upper limit is arithmetic and stands. Nobody that we found has tested the floor. Its condition fails for large orders, whose cost grows more slowly than with the square, so our floor in per cent should not be used as an estimate. |
| What price and orders have in common is the pay of the informed | *Mixed.* Nobody has set our reading beside what the informed earned. The price impact of an order alone, a common sign of informed people, was mostly no higher on their days. After public news some measures stay high and others fall. |
| A price that long remembers empty pushes is at least as wrong as they are | *Cannot tell.* No study that we found has a push shown to be empty and unforeseen, its life, and a value seen from outside. Forced sales sometimes leave a mark for months and sometimes hardly any. |
| No upper limit to a hidden error before the value is seen | *Cannot be observed.* With it and without it every price and every order is the same, so no study can bear on it. |

Studies so far: speaks against 2, mixed 3, cannot tell 33. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:53:27 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- A test of the level of a whole share market, against a value or a required return, that both sides accept. We found none in the works that we read.
- A test of the limit on what correction can earn (Chapter 4). It lacks the size of the orders of the uninformed for each contract, which as far as we know nobody has printed.
- The error of single shares, read from the life of pushes. As far as we know nobody has done it.
- How errors grow when correcting them becomes dearer. We found only three published episodes that can be read, and what they show does not speak for our laws (Chapter 7).
- Whether the slow swings of whole markets are mistakes or a required return that moves. We give neither more weight: private investors and finance chiefs mostly answer as the first account has it, large asset managers as the second. That is a judgement and no result.

## What is in the chapter

| Part | What it tells |
|---|---|
| 3.1 The question | An error that its finder cannot prove, why hard to beat is not the same as right, and a table of what each kind of evidence assumes. |
| 3.2 Known: tests on prices alone | Swings, forecasts, surveys, event studies, differences between shares, and what investors earn. |
| 3.3 Known: the value is seen from outside | Bets that end, and a table of claims on the same or nearly the same payments at different prices. |
| 3.4 Known: an error by an estimate | Four common yardsticks, how each can deceive, and the danger in the search itself. |
| 3.5 What we add: what returns cannot show | The best test on returns, one error known to the one who bets, whether many shares help, why an absurd price cannot be refuted from its payouts in time, and which wrong prices can be found out at all. |
| 3.6 What we add: what prices, orders and outcomes can show | Limits to the error from settled outcomes, from prices and orders, and from the life of a push, and a warning about joined forecasts. |
| 3.7 What the evidence says about our results | Published studies held against what returns cannot show, the floor from what correctors earn, the reading of prices and orders and the life of a push: none supports a result against its rivals, many bets together mostly did not stand clear of chance, and the floor in per cent is not to be used as an estimate. |
| 3.8 Open | What has not been tested, and how we weigh the two accounts of the swings of whole markets. |

The text is [seeing-a-wrong-price.pdf](seeing-a-wrong-price.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.11, 26 December 2026. New is Section 3.5.5, on which wrong prices can be found out from prices and payouts and which cannot, with a background text that holds the proofs.

## Background texts

The chapter was put together from these older texts, where the proofs and further detail stand.

| Part | From |
|---|---|
| The question | *A billion investors*, Section 10.6; *How wrong can a price be?*, Section 1.5 |
| Known: tests on prices alone | *Prices that move without a reason* and *Pay for risk or a mistake?*, the parts on swings, forecasts and surveys |
| Known: the value seen from outside | *The same thing at two prices*; *Pay for risk or a mistake?*, Section 4 |
| Known: an error by an estimate | new, from the material of Chapter 6 |
| What returns cannot show | *A billion investors*, Sections 10.6 and 11; [*Why an absurd price cannot be refuted in time*](background/least-wait.pdf); [*Which wrong prices can be found out, and which cannot*](background/which-wrong-prices.pdf) |
| What prices, orders and outcomes can show | *Who wins, and what can be seen from outside*, Sections 9 to 12; *Hard to beat and still wrong*, Section 10; *Results kept from the workshop*, Section 13 |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
