# 7. The size of the error

What sets the size of an error?

Consensus in existing literature: *Open.* We have found no accepted way to say beforehand how large an error will be. Ours: exact sizes in models, and a rule for real cases that seven published cases could not tell from a plainer one.

Text: Written.

## The question

In March 2000, on the first day on which shares of the firm Palm were traded, a share of its parent 3Com should by a simple sum have been worth at least 145 dollars. It cost 82 (Lamont and Thaler, *Journal of Political Economy*, 2003). There are also funds that sell shares in a portfolio that anybody can read. Their shares settle around a price about 5 per cent below what they hold (Flynn, working paper, 2005). Why can one gap be so much larger than another?

A price is right, relative to some information, if it equals what that information leads one to expect of the later payments, discounted for time and for risk. The error is the distance from that value. It is visible if the information is public, and hidden if only some people have it or could get it at a cost. Not every gap is all error. How much of the gap at Palm was a mistake is still disputed, and some of the discount of the funds may be fair, since their managers take fees. The chapter asks what makes an error small or large, and whether one can say so before it opens.

## The short answer

Nobody can say it beforehand today. In models one can see what sets the size. For a visible error, which the field calls a *mispricing*, it is how much money leans on the same mistake and how much stands against it. For a hidden error it is how those who know pay for their work: beforehand, or when they see an error, and how much. The field calls these people *informed traders* and asks how *informative* a price is. We call everybody who trades against an error a corrector. Once there are many investors, their number does not matter.

What we bring is exact sizes in models, and a rule for real cases that we could not confirm. For visible errors we have a floor. Let correctors take a given amount and no more, let private mistakes be independent, limited in size and zero on average, and let each unit of demand that is left over move the price equally. Then the average gap is at least what the money behind the shared mistake, less the money against it, moves the price after the correctors have done their part. For hidden errors the size depends on whether a corrector pays before the error is seen or when it is seen. Our rule for real cases was held against seven published cases of visible errors, and they could not tell it from a plainer one. Our rule for hidden errors is not tested at all.

## What research has found

- *Two claims with equal payments can stand well apart.* Twin shares were 4 to 12 per cent apart on average, pair by pair (de Jong, Rosenthal and van Dijk, *Review of Finance*, 2009).
- *Some prices are wrong whatever one assumes about risk.* In China, between 2005 and 2008, some rights to sell a share cost more at times than they could ever pay. In the weeks in which such rights were almost certain to expire worthless, they traded at 0.95 yuan on average ([Xiong and Yu, 2011](https://doi.org/10.1257/aer.101.6.2723)).
- *Mostly the size hangs on the return that people are assumed to require.* One study sorts American shares by public characteristics and compares the extreme fifths. The gap between price and value, as a share of the price, differs by 51.9 percentage points, over a horizon of 15 years, under one common model of that return, and by 8.5 if the discount contains no pay for risk ([Cho and Polk, 2024](https://doi.org/10.1111/jofi.13391)).
- *Prices give way when people buy.* Published figures run from 0.3 to 8 per cent for each per cent of the market or the share that is bought. For the whole American market one estimate is about 5 ([Gabaix and Koijen, 2021](https://doi.org/10.3386/w28967), working paper). Whether the price stays there is disputed.
- *How large errors are in general is a guess.* Fischer Black proposed to call a market efficient if the price is within a factor of two of the value, and thought that almost all markets are so almost all of the time. He called the factor arbitrary, and he counted nothing ([Black, 1986](https://doi.org/10.1111/j.1540-6261.1986.tb04513.x)).

Some work speaks against large errors. For somebody who buys and holds, and in some specifications, the differences between the price levels of single shares are largely explained by the risk of their payments ([Cohen, Polk and Vuolteenaho, 2009](https://doi.org/10.1111/j.1540-6261.2009.01516.x); we read the abstract). James Poterba and Lawrence Summers estimated a large passing part in the price of a whole market, and could not reject that there is none (*Journal of Financial Economics*, 1988).

## What we bring

The sizes in the six results that come next are proved in models, and no human referee has examined the proofs. The last point is a comparison with published cases. All numbers in the examples are invented. In the models the value contains no interest and no pay for risk, so none of the sizes is the error of a real market.

Each result stands first in words and then in symbols. The first two are about visible errors, the next three about hidden ones, and the sixth about a price of which only the payouts can tell whether it is right.

### Money on both sides

Let correctors take a given amount and no more. Then the average gap is at least what the money behind the shared mistake, less the money against it, moves the price after the correctors have done their part. This floor of the short answer needs also that each person's demand grows in proportion to their mistake, with a fixed amount of money behind it. More investors of equal size bring the average gap down towards the floor and never below. The mathematics behind it is Jensen's inequality. That a price depends on the average mistake weighted by money was known (Shefrin and Statman, 1994, as they restate it in 2011), and that independent parts fade with concentration and not with the count was known for the firms of an economy (Gabaix, 2011). Ours is the pair of limits with the correctors' money inside.

In symbols, let $v$ be the value that the public information gives and $p$ the price. Person $i$ is wrong by $\beta_i f+u_i$, where $f$ is the shared mistake, $\beta_i$ says how much this person leans on it (below zero for somebody who bets against it), and $u_i$ is a mistake of their own. The money that they expose to it is $c_i$, so together they demand $D=\sum_i c_i(\beta_i f+u_i)$. Correctors take up to $K$ of this demand, and each unit left over moves the price by $\lambda$. The average gap is

$$
G=\mathbb{E}\lvert p-v\rvert=\lambda\thinspace\mathbb{E}\max(\lvert D\rvert-K,0)
$$

The money behind the shared mistake, less the money against it, is $B=\sum_i c_i\beta_i$. The floor is

$$
G_0=\lambda\thinspace\mathbb{E}\max(\lvert Bf\rvert-K,0)
$$

Let $A=\sum_i c_i$ be all the money, let $H$ be the sum of the squares of the shares $\frac{c_i}{A}$, and let no private mistake have a mean square above $\sigma^{2}$. Then

$$
G_0\le G\le G_0+\lambda A\sigma\sqrt{H}
$$

With equal investors $H$ is one divided by their number. More generally $G$ tends to the floor if the money is spread so widely that even the largest share goes to zero, with $A$ and $B$ fixed. If one investor keeps half of the money, more small ones need not bring it there. An example: of 100 million, 60 lean on a story, 20 bet against it and 20 are indifferent, so $B=40$. The story is wrong by 20 per cent, one way or the other, correctors take $K=3$, and each million left over moves the price by 1 per cent. The floor is $0.01\cdot(0.2\cdot 40-3)=0.05$, a gap of 5 per cent. If private mistakes are typically of 30 per cent, the average gap lies between 5 and 8 per cent with a hundred equal investors, and between 5 and 5.03 with a million.

If the mistaken demand varies around zero as a normal distribution has it, correctors whose money is twice its typical size leave 2 per cent of the gap, and those with half its size leave 50. This model has no border at which correction breaks down. In symbols, let $s$ be the typical size (the standard deviation) of $D$ and put $z=\frac{K}{s}$. Then

$$
G=2\lambda s\left[\varphi(z)-z(1-\Phi(z))\right]
$$

where $\varphi$ and $\Phi$ are the density and the distribution function of the standard normal law. Against the gap without correctors, half of it is left at $z=\frac{1}{2}$, 21 per cent at $z=1$ and 2 per cent at $z=2$.

- *Conditions.* There is one thing to trade. Private mistakes are zero on average whatever the shared one is, no two of them are correlated, and their size has a limit. The shared mistake has a finite average size. The amounts $c_i$ and $K$ are given, and every unit left over moves the price equally. The second formula needs also that $D$ is normally distributed with mean zero.
- *Where it fails.* If later units move the price less than earlier ones, a small crowd can stay below the floor, and only a large one, in which nobody holds much of the money, cannot. And correctors' money need not stay the same when the gap widens.
- *Where.* Sections 7.3.1 and 7.3.2. The proofs are Theorem 5.2 and Proposition 6.1 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### When anybody may come and correct a visible error

Let correctors weigh the mean gain against its variance, know what the public could know, and pay once for one bet, before they know how large the error is. If the mistake is large enough to draw them, the mean square of the error is twice the bill (as a share of their wealth), times their dislike of risk, times the variance of the value. A larger mistake draws more correctors and leaves the same error. For one common mistake and normally distributed values, the condition that decides who comes was known ([Grossman and Miller, 1988](https://doi.org/10.1111/j.1540-6261.1988.tb04594.x), read in part, as a working paper).

This is another market than the first: here correctors mind risk and pay a bill, and there they did neither. In symbols, $p$, $v$, $D$ and $A$ are as before, but nobody is held to an amount $K$, and a person's demand is $c_i$ times the distance between their own valuation and the price. The thing pays $v$ and a surprise with the variance $\omega^{2}$. A corrector counts the mean gain less $\frac{g}{2}$ times its variance, so $g$ is the dislike of risk, and the bill is as bad for them as the sure loss $\chi$. Then there is exactly one equilibrium, and in it

$$
\mathbb{E}(p-v)^{2}=\min\left(\frac{\mathbb{E}D^{2}}{A^{2}},\enspace 2\chi g\omega^{2}\right)
$$

The first number is the mean square of the error if nobody comes. With a bill of $\chi=0.01$, $g=2$ and $\omega=0.3$ the second is $2\cdot 0.01\cdot 2\cdot 0.3^{2}=0.06^{2}$, a typical error of 6 per cent. With $\omega=0.2$ it is 4.

- *Conditions.* The bet pays out its value, the mistakes have nothing to do with the risk of the thing, and nobody has to be paid for holding a supply of it. Correctors are alike, and their number is treated as continuous. Private mistakes are as in the first result, all mean squares are finite, and $\mathbb{E}D^{2}$ is not zero.
- *Where it fails.* If correctors are not paid the value but must sell to the next buyer, they can leave far more, or not come at all. The result says where a market would end if anybody who saw a gain could join at the same cost. In the studies that we found the conditions were never all shown to be met, and several findings do not fit such a market, so whoever uses it for a real one has to show that it is like that.
- *Where.* Section 7.3.3. The proof is Theorem 7.2(d) in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### The market of the hidden errors in symbols

The next two results start from one market, that of Section 4.3.5. They differ in when the means to trade are paid for and in what each person knows, and each result says which it has. The value at the time $t$ is $\mu_t$. The price $p_t$ is the best estimate that the public can make from the total of all orders, with nothing taken off for risk. The orders of people who know nothing special act as noise in that total. The noise has the same strength at all times and tells nothing about the value or about what anybody knows. The error is $e_t=\mu_t-p_t$. Its mean square, on average over time, is $V$, and $V_0$ is what $V$ would be if nobody traded on information. A corrector who has hired the capacity $T$ pays $\frac{x^{2}}{2T}$ per unit of time for trading at the pace $x$. So one unit of capacity can earn at most $\frac{e_t^{2}}{2}$ per unit of time from the error $e_t$. It costs $k$ per unit of time.

### Paid before a hidden error is seen, or after

Correctors know the value, do not mind risk, and can come unseen, in small amounts and for a finite time, and those already there do not lose together. A bill that is paid beforehand fixes the average error, and a bill that is paid when the error is seen fixes the largest one.

In symbols, if capacity is hired for good, from the first date on and before anything is seen, by many small correctors who do not lose together, and $V_0\gt 2k$, people come until a unit earns its bill on average, and

$$
V=2k
$$

A factor of two was known from models of a single round of trade (Verrecchia, *Econometrica*, 1982; Kyle, *Review of Economic Studies*, 1989), where it comes from the fear of risk. If the same capacity can be hired at the moment of use, at the same price $k$, nobody leaves an error that would pay for its own correction. If no outsider can gain by coming, then with probability one, at almost every time

$$
\lvert e_t\rvert\le\sqrt{2k}
$$

How much is left below that limit depends on the news. If the value wanders like a random walk, there is an equilibrium in which all errors up to the limit are equally likely, and in it

$$
V=\frac{2k}{3}
$$

Suppose that hiring the means to trade for good leaves a typical error of 3 per cent, so that $\sqrt{2k}=0.03$. If the same means can be hired on demand at the same price, no error is ever above 3. It is typically $\frac{3}{\sqrt{3}}=1.73$ if the value wanders like a random walk. If the value has only two levels, more than 6 per cent apart, next to nothing is left, as a limit that no market reaches. That errors are spread evenly up to a limit, with a third of its square as their mean square, was known for a price that is quoted by a fixed rule and seen by all (Milionis, Moallemi and Roughgarden, 2023, a working paper). We find it for a price that learns from the orders.

- *Conditions.* Those in the words above. Nobody sees who trades or what is hired, and nobody foresees the news. For both results the news may follow any law with a finite $V_0$. For the equality $V=2k$ the amount is hired once, before anybody knows whether it will be needed. If capacity is leased in advance for a limited time, the mean square averaged over the capacity in use is still $2k$, for any news. The mean square over the life of the market is then $2k$ if the market is steady, and can be another number if it is not. Trading twice as fast costs four times as much; with another cost of trading the average that is fixed is not that of the squared error. In the equilibrium for the random walk correctors push the price only when the error reaches the limit, and just enough to keep it inside. This is meant as a limit, as the times for which one can hire become ever shorter.
- *Where.* Section 7.3.7. The proofs are Theorem 3.1, Proposition 3.4 and Corollary 3.7 in [*When the terms change*](background/when-the-terms-change.pdf).

### One who knows alone, and many who each know a part

Let the public alone be wrong by 30 per cent, and let the means to trade cost what an error of 1 per cent just pays. Very many small rivals who all know the value leave 1 per cent. One person alone leaves about 9.7. If the value has ten independent parts of equal size and each person knows one, about 7.1 is left. That a single large corrector leaves an error was known (Basak and Croitoru, *Journal of Financial Economics*, 2006; Oehmke, working paper, 2009, known to us by its summary).

In symbols, if $V_0\gt 2k$, the one alone does best with the error

$$
V=\left(2k\thinspace V_0^{2}\right)^{\frac{1}{3}}
$$

With $2k=0.01^{2}$ and $V_0=0.3^{2}$ this is 0.0093, and its root is 0.097. Here the size of the news counts, through $V_0$, and among rivals who know the value it does not.

Now let the value have $m$ independent parts of equal size, and let each person know one of them and the past orders. Let $V_1$ be the mean square of the error with which such a person knows the whole value. If $2k\lt\frac{V_0}{m}$, there is exactly one steady equilibrium of the kind described under the conditions, and in it

$$
V=V_1+2k
$$

Both the one alone and the many here hire their means for good and beforehand, at the cost $k$. So each of the many is ahead of the price by only $2k$ in mean squares, and the rest is what each of them does not know. The theorem gives $V_1$ for every bill, by way of a helping number. For a small bill it comes to

$$
V\sim\frac{3}{2^{4/3}}\left((m-1)\thinspace 2k\right)^{\frac{2}{3}}V_0^{\frac{1}{3}}
$$

where the sign $\sim$ says that the ratio of the two sides tends to one as $\frac{k}{V_0}$ tends to zero. Here $m$ stays fixed. For the example with $m=10$ the exact law gives 7.09 per cent and this formula 7.05. For a dear bill the formula can be far off, and even give more than $V_0$. That the error goes with the power two thirds of such a cost is not ours: it is in print for other settings (Kyle and Obizhaeva, 2019, a draft, read in part). Ours are the exact law and its constant, as far as we know. If $2k\ge\frac{V_0}{m}$, nobody trades.

- *Conditions.* All this is for normally distributed news that keeps trickling in, as a Brownian motion does, means to trade that are hired for good, and a cost of trading that grows with the square of the pace. The value returns to its usual level at one speed, and so do the parts. The public sees the total of the orders and nothing else, and nobody foresees the news. The one alone knows the whole value, fixes a rule in advance and hires the amount that pays best, and the error is an average over a long time. The many are very many small traders, with equal means for each part, who trade in proportion to what they know.
- *Where it fails.* With a second corrector who also knows the value the first formula no longer holds. If the news is normal and both trade in proportion to the error, much less is left: a typical error below 1.5 per cent in the example, instead of 9.7. For other ways of trading and other kinds of news we have not proved such a limit, and a few rivals may leave much more. That even somebody alone makes the price right, where trading speed costs nothing and news keeps coming, was known (Chau and Vayanos, *Review of Financial Studies*, 2008; Caldentey and Stacchetti, *Econometrica*, 2010).
- *Where.* Sections 7.3.6 and 7.3.8. The proofs are Theorem C2.2 and Corollary C7.2 in [*The core text*](../../proofs/core-text/the-core-text.pdf) for the one alone, and Theorem 4.1 in [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf) for the parts.

### How small a hidden error can be made, and who pays

One can ask what is the least error that any arrangement leaves. In one model of a market there are two floors, each under conditions of its own. If correctors live on what they gain at the price, the error cannot be less than free entry leaves. If fees may be paid too, it can be made smaller, but then those who trade for other reasons must lose more, and there is a least sum for each accuracy.

In symbols, let $V$ be the mean square of the error, $k$ the cost of a unit of capacity for a unit of time, and $s$ the size of the noise that the payers' orders make. If the correctors have only their gains at the price, and these cover their bills on average,

$$
V\ge 2k
$$

and drawing a public lot at the start, so that many correctors come with some outcomes and few with others, does not lower this floor. Let $R(V)$ be the least information about the news, per unit of time, that a price with the error $V$ can live on. If the payers alone pay for the correctors, by the price or by fees, they lose per unit of time at least

$$
2s\sqrt{k\thinspace R(V)}
$$

An example with invented numbers: let the public alone be wrong by 30 per cent, and let an error of 9 per cent just pay the correctors. If what the payers then lose is called 100, an error of 4.5 per cent costs them at least 207.

- *Conditions.* Trading twice as fast costs four times as much, capacity is hired for the whole time, nobody minds risk, and the noise is steady and independent of the news. For the first floor the price is the best public estimate, nobody pays a fee or a subsidy, and the error without correctors is above $2k$; in the long run the news must be steady. For the second there is no lot, the public learns about the news only from the total of the orders, and the correctors know neither the noise nor the news before it comes. The example needs normally distributed news that returns to its usual level.
- *Where it fails.* With capacity that changes in time the bills can be covered at an error below the first floor. With a lot the payers' least loss can be lower. Where capacity can be hired at the moment of use, or correctors can tell the public what they know without trading, the second floor does not hold.
- *What was known.* The whole trade-off for one informed trader and one round of trading ([Carré, Collin-Dufresne and Gabriel, 2022](https://doi.org/10.1016/j.jet.2022.105461), read in part), its form in an equilibrium in continuous time ([Çetin, 2025](https://doi.org/10.1016/j.jet.2025.106061)), and the inequality between orders and information (Kadota, Zakai and Ziv, 1971, read for its conditions). The first floor for all strategies was not found in print in what we opened, and some works that may have it were not opened in full. Section 7.7 names them.
- *Where.* Section 7.7. The proofs are in [*Two accounts for the least error*](background/two-accounts.pdf). They were written by an AI and read once by another run of the same AI.

### When the value can only be learned: how fast, how large, how long

Some prices have nothing equal beside them, and only the payouts, year after year, tell whether they are right. While such an error grows fast enough, no bet against it pays, not even for those who know the value. Let the thing pay out the share $d$ of its value a year, let a bet have to bring $A$ a year, let $n$ be the yearly chance that the whole error ends at a stroke, and let $x$ be the part of the price that is error. If $x$ grows by more than

$$
\frac{(d+n-A)^2}{4(d+n)}
$$

a year, a short sale brings less than $A$ on average, whatever the size of the error. Once the error has stopped growing at $x_0$, the typical price after $t$ years has about this error, but never more than $x_0$:

$$
x(t)=\frac{T_0}{T_0+t}x_0+\frac{A}{d}
$$

The first term is the doubt that is left, and the second is the bill, which does not fade. $T_0$ is large if the payouts grow unevenly, if people trust such prices, and if there are few things of the same kind.

An example with invented numbers: with a payout of 3.5 per cent, a bill of 0.5 per cent and no end in sight, the first border is 0.0064 a year. An error that goes from 40 to 50 per cent of the price in two years (from 1.67 to 2 times the value) grows nearly eight times as fast. If it then stands still at 2 times the value, and $T_0$ is a hundred years, the price is still 1.77 times the value after a hundred years, and 1.17 times in the end.

- *Conditions.* The thing pays for ever, correctors have ample money, and believers would hold the price up if nobody bet. For the second formula correctors start from the thought that the price is right, give or take, and count only what a bet earns while the price stays the same multiple of the payouts. If they also count that the price will move, it comes down later than the formula says; the figure 1.77 has that in it, and the formula gives 1.65.
- *Where it fails.* If the believers give up first, the error ends without any corrector. A thing that ends within some years is judged much sooner. If growth itself keeps changing, the error can stay above the bill for as long as the believers hold on. How far people trust such prices has not been measured by anybody we know of.
- *What was known.* When an informed trader sells in a growing bubble ([Abreu and Brunnermeier, 2003](https://doi.org/10.1111/1468-0262.00393)); that a large error can hide in returns and those who see it cannot prove it ([Summers, 1986](https://doi.org/10.1111/j.1540-6261.1986.tb04519.x)); that doubt about growth lifts a price ([Pástor and Veronesi, 2003](https://doi.org/10.1111/1540-6261.00587)). The border for every size, and the doubt and the bill side by side, were not found in what we opened.
- *Where.* Section 7.8, with the proofs. They were written by an AI, and there has been no human check. The section has not been held against published studies.

### A rule for size that we could not confirm

This is no theorem, and it stays in words. For visible errors our rule divides the yearly cost of holding by the share of the gap that goes away each year. If the day of payment is known, it takes the cost times the years that are left. We fixed it and its inputs before we compared it with ten published cases, but most of the outcomes were known to its author. Three of the ten we had wrongly counted as hidden errors, and we set them apart only after we knew the outcome. Of the seven visible cases our rule came within a factor of three in five. The plainer rule, cost divided by the speed of payment, did so in four. That is no success. The lead rests on two cases, which depend on a speed that nobody has measured and that we had set ourselves. Without them the plainer rule does better. For a fund whose price was 100 per cent above the value of what it held, ours gave 20. A second rule of ours, which takes the discount of closed-end funds for fees that are never earned back, did no better: it gave 27.1 per cent where 1.25 was observed among young British funds. This is Section 7.3.12.

### A prediction on the cost of correcting that counted against us

If correcting becomes twice as dear and the error twice as large, we call the power 1; if the error stays as it was, 0. Before we looked up any figure we wrote down that over all our models the power lies between 0 and 1, that we needed at least four published episodes, and that a power more than two standard errors below 0 would count against us. Three episodes could be read, too few for the laws to pass whatever they show. Only one touches hidden errors. From 2016 the shares of some small American firms had to be quoted in larger steps, and the spread, which small orders pay, became wider. Yet their prices moved less when earnings were announced (Lee and Watts, working paper, 2018). If that move stands for our error, as we take it to, the power is -0.23, with a standard error of 0.11, where we had predicted one third. That is only just more than two standard errors below 0, and for the move over the first six days in the same table it is less than two. By our own rule the figure counts against us. It does not refute the laws, since no study gives the whole cost of correcting. We remembered the direction of this finding when we wrote the prediction, and did not bend the prediction to it. The other two episodes are about gaps that everybody can see, and give no clear sign.

## What the evidence says

When American price steps were made larger, the spread, which small orders pay, became wider, and yet prices moved less at earnings news, where we had predicted a larger error. By our own rule that counts against us. So does what we found on free entry: one visible gap stayed wider for years the more demand there was for a claim, and the gaps between shares and their options hardly went together from firm to firm and were smaller where the value swings more. A gap between two kinds of government bond narrowed when hedge funds gained money, though by our result the amount of money should not count, and 29 small gaps of seven kinds moved together only weakly. One of our own AIs, asked later to judge again, would have counted these last two studies less against us, and we kept the harder verdict. Three results come out mixed, and two could not be tested, among them the growth of a hidden error with the wait. No study meets all conditions of a theorem, so none is refuted.

| Result | What published studies say |
|---|---|
| How the error answers when correcting becomes dearer | *Speaks against.* The spread, which small orders pay, became wider for small American firms, and yet prices moved less at earnings news, against our prediction. One of two American funds came near to it. We could read three episodes where our rule asked for four. |
| The gap is what the shared mistake moves the price, less what correctors can take | *Mixed.* American government bonds became hard to trade only once dealers' room was used up, as we expect, but from 2005 to 2013 the curve bends the other way. Of the open gaps between currencies the smallest did not grow most, though we would expect it. |
| With free entry, cost and risk set the visible error, and not the size of the mistake | *Speaks against.* One gap stayed wider for years with more demand, another narrowed when hedge funds gained money; neither should count. Gaps between shares and options hardly go together and shrink where the value swings more, and 29 small gaps move together weakly. We expect the opposite. |
| A gap that pays out a part of itself each year has a ceiling | *Cannot tell.* Funds that promised a high payout had smaller discounts afterwards, which other accounts expect too. How dividends go with discounts differs from study to study. Nobody reports the largest gaps by payout, so the ceiling itself is not tested. |
| The hidden error depends on when the bill falls due, and more uninformed trading need not make it larger | *Mixed.* In Italy more uninformed trading left the error about as it was, as we expect, but no more informed trading came, which we do not. In France less of it went with calmer prices, against us. On the kind of bill we found no study. |
| One who knows alone leaves much, the second takes most of it away; news in jumps leaves more | *Mixed.* Two who knew made prices clearly better than chance and one did not. But the first took away more than the second, and two more as much again. Elsewhere two left seven times as much as ten. First judged as speaking against us. Jumps: untested. |
| A longer wait for the value makes the hidden error grow at least as fast as the wait | *Cannot tell.* Nobody has measured a hidden error at two waits. First judged as speaking against us, on errors that all can see. Those grew with a power of only 0.1 to 0.6. That is unwelcome, and it counts against our result on free entry. |
| Surprise and the three parts of a hidden error | *Cannot be observed.* A sum that holds in every market of this kind. The parts cannot be told from prices, orders or gains. |

Studies so far: speaks against 6, mixed 5, cannot tell 48. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:53:27 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- A forecast of size. The money behind a shared mistake has not been published for any market, nor the money ready to correct any named gap before it opened, and we found no measurement of what it costs to keep the means to trade ready.
- How far the price of a whole market gives way, said beforehand, and whether the move lasts.
- How often prices are wrong by a factor of two, and whether by the bad luck of an ordinary process or by a change of regime.
- What follows when correcting money leaves as the gap widens.
- How real correctors pay.
- A theory of a price that has visible and hidden errors at once.
- Some gaps in the proofs.
- A test. None of our rules for size has passed one.

## What is in the chapter

| Part | What it tells |
|---|---|
| 7.1 The question | Two wrong prices, what is meant by the size of an error, and whether a very large error is bad luck or another kind of thing. |
| 7.2 What is known | Four ways of measuring size, what each must assume, and how a push moves a price. |
| 7.2.4 What has been measured | A table of what one would need for a forecast, with the best published figure for each. Four rows say none. |
| 7.3.1 Mistaken money less correcting money | The floor for visible errors, with an example and its conditions. The next three parts vary the money, the fear of risk and the pay of those who correct. |
| 7.3.5 What sets the size, and what a cost cannot do | The answers for visible errors side by side. |
| 7.3.7 Paid before the error is seen, or after | How the kind of bill changes the hidden error that is left. |
| 7.3.9 Surprise, and three parts of a hidden error | How the distance between price and outcome divides into what nobody could know and what somebody could. |
| 7.3.10 Fear of risk while one waits | Why a hidden error can grow steeply with the time until correctors are paid. |
| 7.3.12 A rule for size that we could not confirm | The ten cases, our rule and two plainer ones, and what went wrong. Then a prediction on the cost of correcting that counted against us. |
| 7.4 What the evidence says about our results | Published studies held against eight results of the chapter: they speak against two, how the error answers when correcting becomes dearer and what free entry leaves, are mixed on three and cannot tell on two, and one cannot be observed. |
| 7.5 What is open | Eight things that the chapter leaves open. |
| 7.6 All the bills | A table of the kinds of bill and what each leaves of a hidden error. |
| 7.7 How small the error can be made, and who pays | Two floors under a hidden error, one from what the correctors earn and one from what others must lose. |
| 7.8 When the value can only be learned | How fast an error can grow before no bet pays, and how doubt and the bill keep it afterwards. |

The text is [the-size-of-the-error.pdf](the-size-of-the-error.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`. The report and all numbers of Figure 7.1 are in [figure-jumps](figure-jumps/).

## What changed last

Edition v53.11, 26 December 2026. The end of Section 7.7 now leads to Section 12.11.1 and to the new background text *The best way to pay those who correct prices*. No result of the chapter has changed.

## Background texts

The proofs and further detail stand in these older texts.

| Part | From |
|---|---|
| The question | [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 5.1; [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 3.7 |
| Visible errors: mistaken money against correcting money | [*How investors err*](../going-wrong/background/how-investors-err.pdf), Sections 2.1 to 2.3, 9.2; [*What trading does to a price*](../going-wrong/background/what-trading-does-to-a-price.pdf), Sections 4.1 and 4.2, 4.5, 9.2 and 9.3; [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendix A.3; [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Sections 5 and 6, 7.3, 10.8, 12.3; [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 5.1; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), Section 11.1; [*How long can a mistake last that everybody sees?*](../how-long/background/how-long-can-a-mistake-last.pdf), Section 5.3 |
| Hidden errors: what correcting costs | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Sections 2.4 and 2.5; [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Section 7, and in Section 8 the part "Setting"; [*When the terms change*](background/when-the-terms-change.pdf), Sections 1.1, 1.3, 3 to 5, 9, 11, and in Section 2 the part "The terms of reference"; [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendix B.4 |
| Hidden errors: what the correctors do not know, and fear | [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf), Sections 4, 7, 9, and in Section 11 the parts "The narrowest passage" and "Two rates"; [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Sections 5.1, 5.3; [*When correction stops*](../not-corrected/background/when-correction-stops.pdf), Section 7; [*When the terms change*](background/when-the-terms-change.pdf), Section 6 |
| Hidden errors: a last day | [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf), Section 7; [*When the terms change*](background/when-the-terms-change.pdf), in Section 7 the part "The market with an end" |
| How small the error can be made, and who pays | [*Two accounts for the least error*](background/two-accounts.pdf); [*The new results*](../../proofs/new-results/the-new-results.pdf), Section N29 |
| How far believers can drive a price up, and when bets against it lower the peak, leave it as it is or raise it | [*How high can a wrong price go, and who stops it?*](background/how-high-can-a-wrong-price-go.pdf) (new in v53.12) |
| How those who correct prices are best paid ([Chapter 12](../what-helps/README.md)) | [*The best way to pay those who correct prices*](background/best-pay.pdf) |
| Paying for right prices when the value never comes to light, and what breaks such a payment | [*Can one pay for right prices when nobody ever sees the value?*](background/never-seen.pdf) (new in v53.12) |
| A rule for size that we could not confirm | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 9.6; [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf), Section 14 |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
