# Results

A price that is kept right by people who are paid for it cannot be exactly right, and in a precise model we can say how wrong it must stay: the mean square of its error is twice what the means to correct it cost. A price can be so hard to beat that each trader, knowing one part of the value, is typically ahead of it by only one per cent, and still be wrong by seven. Better means of correction can end in the worst price. Adding investors does not remove a mistake that they share. A gap can stay open in full view because it closes too slowly to pay anybody for waiting. And no test on the returns of one thing alone can certify that its price is right.

These are theorems. Each holds in a model, under conditions that stand beside it below, and a theorem does not say that a given real price is wrong. No result on this page has passed a test on market data. One prediction was tested and refuted, and it is told here too.

## The results in one table

| Claim | Chapter | Status |
|---|---|---|
| [1. The error settles at twice the cost of correcting it](#1-if-the-means-to-correct-a-price-are-paid-for-in-advance-the-error-settles-at-twice-their-cost) | [4](monograph/what-keeps-right/README.md) | Proved, for hidden errors and news of any kind |
| [2. Hard to beat and still wrong](#2-a-price-that-nobody-in-the-market-can-beat-by-much-can-still-be-far-from-right) | [6](monograph/not-corrected/README.md) | Proved, for hidden errors and normal news |
| [3. Better means of correction can end in the worst price](#3-better-means-of-correction-can-end-in-the-worst-price) | [6](monograph/not-corrected/README.md) | Proved, for hidden errors; no real case known |
| [4. Adding investors does not remove a shared mistake](#4-adding-investors-does-not-remove-a-mistake-that-they-share) | [7](monograph/how-large/README.md) | Proved, for visible errors; also checked in Lean |
| [5. Returns alone cannot certify a price](#5-no-test-on-the-returns-of-one-thing-can-certify-that-its-price-is-right) | [3](monograph/seeing-wrong/README.md) | Proved, for visible errors; example computed |
| [6. A gap can be too slow to be worth correcting](#6-a-gap-can-be-too-slow-to-be-worth-correcting-whatever-its-size) | [6](monograph/not-corrected/README.md) | Proved, for visible errors and bills that run while one waits |
| [7. The cost and the risk can set the error, and not the mistake](#7-the-cost-and-risk-of-correcting-and-not-the-size-of-the-mistake-can-set-the-size-of-the-error) | [7](monograph/how-large/README.md) | Proved, for visible errors that are settled at their value |
| [8. More money can make a gap take longer to halve](#8-more-money-against-a-mistake-can-make-the-gap-take-longer-to-halve) | [8](monograph/how-long/README.md) | Proved for a simplified equation; one prediction refuted |
| [9. It matters when correctors pay](#9-when-correctors-pay-and-not-only-how-much-decides-how-wrong-the-price-stays) | [7](monograph/how-large/README.md) | Proved, for hidden errors; hire at the moment of use as a limit |
| [10. There is a ceiling on what knowledge can earn](#10-all-who-know-better-can-together-earn-only-so-much-however-clever-they-are) | [10](monograph/who-pays/README.md) | Proved, for a contract that pays one or nothing |
| [11. Nearly free trading does not make every price right](#11-nearly-free-trading-does-not-make-a-price-right-if-the-news-jumps-and-one-trader-alone-knows-it) | [6](monograph/not-corrected/README.md) | Proved for every equilibrium; that one exists is known for one kind of news |
| [12. More frequent trading can leave a price less right](#12-more-frequent-trading-can-leave-a-price-less-right) | [4](monograph/what-keeps-right/README.md) | Proved, for one secret and linear rules of trade |

## Words and letters

A price is right, relative to stated information, if it equals what that information leads one to expect of the later payments, discounted for time and for risk. The error is the distance from that value. It is *visible* if the information is public, and *hidden* if only some people have it or could get it at a cost. A *corrector* is anybody who trades against an error. The *typical* error is the root of the mean square.

In the results on hidden errors (1, 2, 3, 9, 10, 11 and 12) the price is the best estimate that the public can make from the total of all orders. The orders of people who know nothing special are random and are called the noise. Nobody asks for interest or for pay for risk. There $\mu_t$ is the value at the time $t$, $p_t$ is the price, $V$ is the mean square of $\mu_t-p_t$ over the life of the market, and $V_0$ is what $V$ would be if nobody traded on knowledge. In the results on visible errors (4 to 8) the value is the best public estimate, without interest or pay for risk.

*Capacity* is the means to trade: money, credit and people. With the capacity $T$, orders at the rate $x$ cost $x^2/(2T)$ for each unit of time, so twice the pace costs four times as much. The numbers in the examples are invented. The sources stand in full in the chapters.

"Verified in the ledger" means that an AI session has read or derived the proof again and that the statement has not changed since; the name in brackets finds the record in the [public ledger](verification/ledger/README.md). Result 4 is checked in full by the proof assistant Lean, within its assumption on demand, and one step of result 5. For result 7 the older text reports a check that takes the demand of the correctors as given; its files are not in the repository. The others rest on proofs in prose.

## The results

### 1. If the means to correct a price are paid for in advance, the error settles at twice their cost

This holds if very many small traders know the value, do not mind risk, and may each hire capacity in one amount, once and for good, at the same cost for each unit, and if the error would be larger without them. "Error" is its mean square here.

*In a market.* Let the cost be such that an error of 9 per cent, if it lasted, would just pay it. Then the price stays wrong by typically 9 per cent. It does so if it would be wrong by 30 per cent without correctors, and also if it would be wrong by 60. If the cost becomes four times as high, the typical error doubles to 18 per cent.

*Exactly.* Let $k$ be the cost of a unit of capacity for a unit of time. If $2k \lt V_0$, there is exactly one equilibrium, and in it

$$
V=2k
$$

If $2k \ge V_0$, nobody hires capacity. The news may follow any law with $0 \lt V_0 \lt \infty$ that does not depend on the noise, and the strength of the noise does not enter. No other traders do better: if at least one hires capacity, then for any number of them, with any strategies and any rule by which the price answers the orders, $V \ge 2k$ as long as each covers their costs, hires one amount for good, and leaves neither the hiring nor the amount to chance. The others do not see how much anybody has hired.

*Known, and ours.* That some error must remain if knowledge costs money was shown by Grossman and Stiglitz (1980). A factor of two was known for a single round of trade among people who fear risk (Verrecchia, 1982; Kyle, 1989). Ours are the equality for news of any kind and the same number as a lower limit for all strategies.

*Proof.* [Chapter 4](monograph/what-keeps-right/what-keeps-prices-right.pdf), Section 4.3.6; Theorem B.2 of the [appendices to *How wrong can a price be?*](proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf). The ledger has it as verified (`cl:thm:law`). An earlier wording of the lower limit was false, since it did not exclude a lottery over the amount; a reader found this and it was mended.

*Measurements.* We found none of the cost of capacity, so $2k$ has no size in per cent for a real market.

*What it does not say.* The number two belongs to this contract. With another cost of trading, another kind of bill (result 9), or correctors who do not know the value themselves (result 2), something else is left.

### 2. A price that nobody in the market can beat by much can still be far from right

This holds if each of many small traders knows only one part of the value, normally distributed news about every part keeps arriving and fades at one rate, nobody minds risk, and capacity must be hired for good.

*In a market.* A firm has ten independent parts of equal size, and each trader knows one. Without trade the price would be wrong by typically 30 per cent. Traders come until each is ahead of the price by only 1 per cent, which just pays the cost. The price is then still wrong by 7.1 per cent, relative to what they know together. With two parts it is 3.5. Each trader guesses that what the others know tends to offset their own part, and holds back.

*Exactly.* Let there be $m \gt 1$ independent parts of equal size, with the same amount of capacity behind each, a public that sees nothing but the total of the orders, and a steady market in which orders are linear in what the traders know. For $0 \lt 2k \lt V_0/m$ there is exactly one such equilibrium in which all parts are treated alike. The mean square of each trader's lead over the price is $2k$. The error $V$ has a closed form, and as $k$ becomes small against $V_0$, with $m$ fixed,

$$
V\approx\frac{3}{2^{4/3}}\left((m-1)\thinspace 2k\right)^{2/3}V_0^{1/3}
$$

So if the cost falls to an eighth, the lead falls to about a third and the typical error only to a half.

*Known, and ours.* That such traders hold back had been found by computation for a few large ones (Foster and Viswanathan, 1996; Bernhardt, Seiler and Taub, 2010). Ours are the exact error with many small traders and paid capacity. A power of this kind was known in other settings (Kyle and Obizhaeva, 2019). There is also a market in which prices do gather all the parts: a few traders, no cost, one fixed value and a last day (Ostrovsky, 2012).

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.1, and [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.8; Theorems 4.1 and 4.6 of [*Hard to beat and still wrong*](monograph/not-corrected/background/hard-to-beat-and-still-wrong.pdf). Verified in the ledger (`pa:thm:law`, `pa:thm:closed`).

*Measurements.* Few actively managed American share funds earn back their costs (Fama and French, 2010). Our result leads one to expect this, but so does the view that prices are right, so it decides nothing.

*What it does not say.* Not that every hard price is wrong. It says that "nobody can beat it" is no proof that it is right. Somebody who knew all the parts could beat this price by far, so it lasts only where putting them together is dear.

### 3. Better means of correction can end in the worst price

This happens if those who lose to the correctors give up at a loss below what a perfectly right price would cost them, and the correctors are many, small, and do not reckon with that.

*In a market.* A price would be wrong by 30 per cent without correctors. The people who trade against them cut their trading in a straight line as their losses grow, and give up at four fifths of the largest loss. As capacity gets cheaper, the error falls step by step to 18.1 per cent. One more small step, and the error is 30, as if nobody had ever known better. Until then the price gives no warning, since it has only been getting better.

*Exactly.* News is normally distributed and arrives at the variance rate $\Sigma$, and its effect fades at one constant rate. Those who lose choose the strength of their trading once and for all, by the loss for each unit of trading that they expect. It changes without jumps and does not rise with that loss, it is positive below a loss $L$, and it is zero from $L$ on. Correctors take it as given. A perfectly right price would cost them $\sqrt{\Sigma}$, and $0 \lt L \lt \sqrt{\Sigma}$. The least mean square that they can bear is

$$
V_L=V_0\left(1-\frac{L^2}{\Sigma}\right)
$$

The public sees only the orders. Correctors know the value and do not mind risk. Each may hire one fixed amount of capacity, for good and not by lot, at the cost $k$ for a unit of time whether it is used or not, and they come as long as it pays, with $0 \lt 2k \lt V_0$. If $2k \gt V_L$, there is exactly one market with trade, and its error is $2k$. If $2k \le V_L$, there is none, and the error is $V_0$. So as the cost falls through $V_L/2$, the error jumps from $V_L$ up to $V_0$.

*Known, and ours.* That a market can break down in this circle was known for one fact and one informed trader (Mendelson and Tunca, 2004), and that cheap knowledge can drive the others out of a market was known too (Fishman and Parker, 2015, read in part). Ours are news that keeps arriving, the size of the error, and the jump with its condition.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.2; Theorems 3.1 and 4.1 of [*When correction stops*](monograph/not-corrected/background/when-correction-stops.pdf). Theorem 3.1 is for a given amount of capacity and is verified in the ledger (`st:thm:close`). Theorem 4.1 is verified too (`st:thm:entry`), after a reader had found that the setting did not say that the public sees only the orders.

*Measurements.* We know of no market that has been shown to stand beyond this border. There are signs that people who lose seldom stop, and where they bear even the cost of a right price the border is gone.

*What it does not say.* That the market must be open above the border. For any given amount of capacity an empty market fits too (Theorem 3.1), and we have not shown that free entry rules it out. It compares lasting states and does not say how fast anybody leaves. Correctors who come one after another and do reckon with the answer stop in time, in the example at an error of 26 per cent. And it is about hidden errors. For a visible error a model of ours has correction that ends itself in another way; whether that happens in any real market is open (Chapter 6).

### 4. Adding investors does not remove a mistake that they share

This holds if each person's demand is in proportion to their mistake, with a fixed amount of money behind it, and correctors can take only a given amount. What counts is the money on each side, and not the number of heads.

*In a market.* A story makes investors with 60 million value a share 20 per cent too high, or at other times 20 per cent too low. Others with 20 million always bet against it, and 20 million more are indifferent to it. The net 40 million make mistaken demand for shares worth 8 million. Correctors take 3. If each million that is left moves the price by 1 per cent, the gap is on average at least 5 per cent. Everybody also has a mistake of their own, typically of 30 per cent. With a hundred equal investors the average gap is between 5 and 8 per cent, and with a million between 5 and 5.03.

*Exactly.* Let $f$ be the shared mistake, $B$ the net money behind it (each person's money times how far they lean on it, added up), $K$ the most that the correctors take, and $\lambda$ the move of the price for each unit that is left over. Let $E|f|$ be finite. Private mistakes are zero on average whatever $f$ is, are uncorrelated with each other, and have a limited variance. Then for any number of investors the average size $G$ of the gap satisfies

$$
G\ge\lambda\thinspace E\max(|Bf|-K,\thinspace 0)
$$

$G$ is never below this limit. It tends to it as the money is spread so widely that even the largest investor's share of it goes to zero, with $B$ and the total fixed. If one investor keeps half of the money, more small ones need not bring it there.

*Known, and ours.* Jack Treynor wrote in 1987 that market efficiency is a premise and not a conclusion, since investors may share their errors. That the share of the mistaken counts, and not their number, is in the model of De Long and others (1990). The mathematics is Jensen's inequality. Ours is the limit with correctors in it, and what follows from it for a crowd of any size.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.1; Theorem 5.2 of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:comp`). The same theorem, as Theorem A.6 of the appendices, is [checked in Lean](proofs/lean-from-the-works/README.md).

*Measurements.* The money behind a shared mistake has not been published for any market, as far as we found. One figure speaks against a large effect: at one American broker, from 1991 to 1996, the times at which two clients bought were hardly alike (a correlation between 0.0002 and 0.002, our conversion of figures of Kumar and Lee, 2006). Mistakes that come and go with such trades, and are no more alike than they are, would not by themselves make the price of a whole market absurd ([Chapter 5](monograph/going-wrong/README.md)). In the choice of which share to trade, clients of brokers were more alike, from about 0.01 to 0.16 (our conversion of published figures). About a mistake that people have long held, such figures say nothing.

*What it does not say.* Nothing about why people share a mistake. If they learn from the price and know how far they lean on it, a crowd can under strong conditions lose it (Chapter 4).

### 5. No test on the returns of one thing can certify that its price is right

For a record of any length and an error of any size, there is a speed of fading so slow that no test on these returns finds the error noticeably more often than it raises a false alarm. This is proved for normal and independent news and mistakes, one rate of fading and nobody who corrects.

*In a market.* A share moves by typically 4 per cent a month on news. Its price is off by typically 16 per cent, and half of an error is gone after 69 months. Somebody has fifty years of monthly returns and allows a false alarm once in twenty. The best test that there is finds the error with a chance of 6.5 per cent, against 5 if there is nothing to find. After 500 years the chance is 16 per cent.

*Exactly.* The best public estimate moves in independent normal steps with the variance $\sigma_\xi^2$. The error is a stationary normal process with the mean square $v$, independent of these steps, of which the share $\vartheta$ is left after each step, with $0 \lt \vartheta \lt 1$. A return is here the change of the price from one step to the next. It then has the variance $\sigma_r^2=\sigma_\xi^2+2(1-\vartheta)v$. If $2(1-\vartheta)v \le \sigma_\xi^2$, every test that uses $n$ returns and raises a false alarm with the chance $\alpha$ finds the error with a chance of at most

$$
\alpha+\sqrt{\frac{D}{2}}
$$

where $D$ measures how far apart the two laws of the $n$ returns are (the relative entropy of the law with the error to that of a right price), and

$$
D\le n\left(\frac{v}{\sigma_r^2}\right)^{2}\frac{(1-\vartheta)^3}{1+\vartheta}
$$

For fixed $n$ and $v$ the bound on $D$ goes to zero as $\vartheta$ goes to one. A right price is taken here as one whose returns are independent, normal and of the same variance.

*Known, and ours.* That the usual tests have little chance against slow errors was shown by Lawrence Summers (1986). The nearest result that we know is about a general family of tests (Blough, 1992, read in abstract only). Ours is an explicit limit for every test, in one pair of models.

*Proof.* [Chapter 3](monograph/seeing-wrong/seeing-a-wrong-price.pdf), Section 3.5.1; Theorem 11.2 of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:tests`). Lean has checked the last step of the arithmetic. The chances in the example were computed.

*Measurements.* The result is itself about what measurements can show. James Poterba and Lawrence Summers (1988) estimated a large passing part in the prices of whole markets, and could not reject that there is none.

*What it does not say.* It does not cover a test that also sees dividends or pools many shares. It says nothing against setting a price beside something of known value, which is where gaps have been measured.

### 6. A gap can be too slow to be worth correcting, whatever its size

This holds for a corrector whose bill runs also while there is no gap, and who must decide before seeing one. If no news disturbs the bet and gaps are typically twice as large, a careful person holds half as much and runs the same risk for the same gain. The size drops out, and the speed is left. News only lowers what the work is worth.

*In a market.* Let mistakes halve in 3.5 years. To somebody of ordinary caution the work is worth at most 3.7 per cent of their wealth a year. If data, staff and time cost them 4 per cent a year, they do not take it up, whether gaps are typically 5 per cent or 50. With gaps of typically 30 per cent in a single share that moves by 25 per cent a year on news, it is worth only about 0.7 per cent.

*Exactly.* Let the gap be a normal process that is drawn back to zero at the constant speed $\nu$, long in motion, and independent of the news. Let the corrector be small, trade without fees, borrow freely, leave on a day that has nothing to do with the gap or the news, and have a constant relative risk aversion $\gamma \gt 1$. Nobody else corrects. The bill is the share $\chi$ of their wealth a year. The work does not pay if

$$
\chi\ge\frac{\nu}{2(1+\sqrt{\gamma})}
$$

Without news no lower limit would do for somebody who can stay long enough. In the example $\nu=0.2$ and $\gamma=3$.

*Known, and ours.* How fast the wealth of such a person can grow was known (Föllmer and Schachermayer, 2008; Boguslavskaya and Boguslavsky, 2003; both read in part). We read it as a highest bill, and did not find that in print.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.3.2; Theorem 4.1, and Proposition 4.2 for the example with news, of [*How long can a mistake last that everybody sees?*](monograph/how-long/background/how-long-can-a-mistake-last.pdf). Both passed a reading (ledger, record V-03239). It asked for corrections elsewhere in the text, one of them in a remark after Proposition 4.2, and the changed words were compared afterwards (V-07666, linked in V-07799). The table of examples was run again.

*Measurements.* The chapter has none that bears on it. Whether any real market is left alone for this reason is open.

*What it does not say.* Whoever can come when a gap has opened, and leave again, is not bound by this. A chance that the whole gap is paid out raises it. And that nobody comes is one possible outcome; we have not proved that it is the only one.

### 7. The cost and risk of correcting, and not the size of the mistake, can set the size of the error

This holds if anybody may come who pays a cost and accepts a risk, decides before seeing how large the error is, and is paid the value at the end, and if the mistake is large enough to draw somebody. A larger mistake then draws more correctors and leaves the same error.

*In a market.* The bill for one bet is as bad as losing 1 per cent of one's wealth for certain. The value swings by 30 per cent until it shows, and correctors have a relative risk aversion of 2. Then a typical error of 6 per cent remains. If the value swings by 20 per cent, 4 per cent remains. Nobody had to say how many people are mistaken, or by how much.

*Exactly.* Correctors know the best public estimate. They weigh the mean of a gain against $g/2$ times its variance, the bill is worth a sure loss of $\chi$, and the payment has the variance $\omega^2$, all three positive. In the example $g$ is the relative risk aversion divided by wealth and $\chi$ is 1 per cent of wealth, so wealth drops out. The payment comes with a surprise that is independent of all mistakes. Demand is linear, the net supply is zero, and the number of correctors is treated as continuous. If $V_1$ is the mean square of the error without correctors, positive and finite, then in the only equilibrium a mean square of

$$
\min\left(V_1,\thinspace 2\chi g\omega^2\right)
$$

remains.

*Known, and ours.* For one common mistake and normally distributed values the condition that decides who comes was known, for market makers (Grossman and Miller, 1988). Ours is what it leaves of the error for a crowd of any size and any split of the money.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.3; Theorem 7.2 (d) of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:risk`).

*Measurements.* One study points to the market of result 4 instead, in which the amount of money counts: gaps between American government bonds and a package with the same payments tended to narrow in months in which the money of hedge funds grew (Fleckenstein and others, 2014).

*What it does not say.* If correctors are not paid the value but must sell to the next buyer, they can leave far more, or not come at all. The error includes what correctors ask for bearing the risk of the bet, and some would call such a price fair.

### 8. More money against a mistake can make the gap take longer to halve

This is proved for a simplified equation, for a mistake that everybody knows and that fades by itself, when the correctors borrow little, are short of money, and are held back by their own caution. More money then makes the gap smaller at every moment, and lengthens the time in which it halves. Still, the gap is down to any given size sooner, or at the same time. If a limit on what they may hold binds them instead, the gap closes faster than the mistake as long as the limit binds.

*In a market.* A crowd has pushed a price from 100 to 130, and half of the mistake fades in 8.3 months. The bet swings by 25 per cent a year, the bill is 1 per cent of wealth a year, and the risk aversion is 3. With ample money against the mistake the gap is 15.9 points at the start and takes 15.5 months to halve. Ten times that money would change neither number.

*Exactly.* The mistake $f$ fades smoothly at the constant speed $\nu$. Correctors are alike and small, with the relative risk aversion $\gamma$. They pay the share $\chi$ of their wealth a year while they are in, and nothing for each unit held, and no limit on what they may hold binds them. The bet swings by $w$ a year. Mistake, gap and $w$ are shares of the value, so 30 points in the example are 0.3. No day or right closes the gap, and no new money comes from outside. Correctors then ask that the gap fall by $h=w\sqrt{2\gamma\chi}$ a year. Write $x=\nu f/h$. Let $K$ be the wealth of all correctors, and let the others sell shares worth $A$ for a rise of the price by 1, that is by the whole value. Money is ample if $\nu K/(\gamma Aw^2)$ is at least $x-1-\ln x$. With ample money and $x \gt 1$ the gap is

$$
e=\frac{h}{\nu}\left(1+\ln\frac{\nu f}{h}\right)
$$

and if $\nu f \le h$ nobody comes and the gap is the mistake. That the simplified equation is the right one for correctors who borrow little is worked out and not proved.

*Known, and ours.* That a gap can become smaller and live longer at once was known, for another reason (Kondor, 2009), and so was it that beyond a certain amount more money changes nothing (Gromb and Vayanos, 2002). The rule by which correctors come is in substance in Gârleanu and Pedersen (2018). That both signs can stand in one model, by what holds the correctors back, we did not find in print, in a search in which most sources were read in passages only.

*Proof.* [Chapter 8](monograph/how-long/how-long-errors-last.pdf), Section 8.3.5; Theorems 6.1 and 7.1 of [*How long can a mistake last that everybody sees?*](monograph/how-long/background/how-long-can-a-mistake-last.pdf). A reader derived both again, and they passed (ledger, record V-03239); the corrections it asked for were elsewhere in the text.

*Measurements.* Against. By this model a large gap loses the same number of points a year whatever its size, where money is ample. Published figures on closed-end funds [refuted that](#what-failed).

*What it does not say.* Not that money for correction is bad: whoever has to buy meanwhile is better served by the smaller gap. Why a mistake fades, and how fast, is put in and not explained.

### 9. When correctors pay, and not only how much, decides how wrong the price stays

If capacity is hired for good, before the error is seen, the bill fixes the mean square of the error. If it is hired when the error is seen, the bill sets a limit that the error never exceeds. This holds for correctors who know the value and do not mind risk, if outsiders can come unseen, in small amounts and for a finite time; the mean square is met exactly if those already there do not lose together.

*In a market.* Let the cost of capacity be such that an error of 3 per cent just pays it. If capacity is hired for good, the typical error is 3 per cent. If the same capacity can be had at the moment of use, at the same price, no error is ever larger than 3, and for a value that wanders like a random walk the typical error is 1.73. If the value has only two levels, more than 6 per cent apart, next to nothing is left, as a limit that no market reaches.

*Exactly.* With the cost $k$ for a unit of capacity and a unit of time, and trading costs as above, if capacity is hired for good from the first date on by many small correctors who do not lose together, and $V_0 \gt 2k$,

$$
V=2k
$$

and if it is hired at the moment of use, and no outsider can gain by coming, then almost surely, at almost every date

$$
|\mu_t-p_t|\le\sqrt{2k}
$$

Both hold for news of any kind with $V_0 \lt \infty$. If capacity is leased in advance for a limited time, the mean square averaged over the capacity in use is still $2k$, for any news. The mean square over the life of the market is then $2k$ if the market is steady, and can be another number if it is not. For a random walk there is a competitive equilibrium in which the error is spread evenly over that range, so that $V=2k/3$. It is meant as the limit of hire for ever shorter times.

*Known, and ours.* The width of the band and the share of a third were known for a price that is quoted by a fixed rule (Milionis, Moallemi and Roughgarden, 2023). We find them for a price that learns from the orders, and set the kinds of bill side by side.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.7, with a table of fifteen kinds of bill in Section 7.6; Theorem 3.1, Proposition 3.4 and Corollary 3.7 of [*When the terms change*](monograph/how-large/background/when-the-terms-change.pdf). Verified in the ledger (`gl:thm:entry`, `gl:prop:level`, `gl:cor:band`), after corrections.

*Measurements.* We found no study that says which contract real correctors have. So doubling a fee and looking at the error is no simple test of result 1.

*What it does not say.* Which contract a market will have, or that correctors can always get means at the moment of need.

### 10. All who know better can together earn only so much, however clever they are

This holds on average and before fees, for a contract that pays one or nothing, if its price is always the best public forecast. The limit is how much cover the other traders give, times how much there is left to learn.

*In a market.* A contract starts at 50 cents. What the others buy or sell, net, in ways that nobody could foresee, is typically 1,000 contracts. Over its life the mean squared miss of the price falls from 0.25 to 0.16. All who knew more then earn at most 300 dollars together, on average. With a perfect last price the same sum would allow 500.

*Exactly.* Let $M_0$ and $M_1$ be the mean squared miss of the price at the start and just before the payment, and $S$ the root of the expected total variance of the noise. The expected gain $G$ of all informed traders together satisfies

$$
G\le S\sqrt{M_0-M_1}
$$

The public sees the size of the noise at each moment. The noise itself is a run of small independent pushes, new also to those who know the outcome. Its size may answer to prices, news and past trades. Orders are placed at a rate and not in single blocks.

*Known, and ours.* For one trader and a normal value the number was known from Kyle (1985), and that such gains can be read from how price and orders move together is known too. Ours is the limit for all who know together, whatever they know. For news that keeps arriving [Chapter 4](monograph/what-keeps-right/README.md) has a limit for each unit of time.

*Proof.* [Chapter 10](monograph/who-pays/winners-and-losers.pdf), Section 10.7; Theorem 3.2 of [*Who wins, and what can be seen from outside*](monograph/who-pays/background/who-wins.pdf). Verified in the ledger (`wi:thm:contract`).

*Measurements.* With published numbers the limit rules out very little, because the size of the noise is not published. Some rules that use only public records have earned money. In this market they could not, so the price there may not have been the best public forecast, or it was luck or pay for a risk.

*What it does not say.* It fails for somebody who learns of the orders of others before they arrive, and it does not count what can be gained from visible errors.

### 11. Nearly free trading does not make a price right, if the news jumps and one trader alone knows it

This holds in every equilibrium, if the public is not told that a jump has happened. The trader earns more by hiding than by telling, and no way of setting the price can take that gain away.

*In a market.* A share is worth 110 or 90 and switches between the two at equal rates. One trader sees it. As the charge for each unit traded goes to zero, 38.6 per cent of the mean square of the error is still left, so a typical error of 10 falls only to 6.2.

*Exactly.* The value returns to its mean at a constant rate and is moved by news with independent and stationary steps, a finite variance and jumps. One trader who does not mind risk sees it and pays the charge $\kappa$ for each unit traded. The public sees only the total of the orders, and the noise is independent of the news and does not react to the trader. Orders are placed at a rate, and the start has a finite mean square. Then there are numbers $\kappa_0 \gt 0$ and $c \gt 0$, which depend only on the law of the news, such that in every equilibrium with $0 \le \kappa \le \kappa_0$

$$
\liminf_{H\to\infty}\frac{1}{H}\int_0^{H}E(\mu_t-p_t)^2\thinspace dt\ge c
$$

If the news is steady and normal instead, starts from its usual spread, and $k=\kappa^2/2$ is at most $V_0/15$, the long-run error of every equilibrium is at most $3.26\thinspace(kV_0^2)^{1/3}$, which does vanish with the charge. The switching share is a case of its own, with its own theorem.

*Known, and ours.* That steady news is priced almost at once when trading is frequent was known (Chau and Vayanos, 2008), and so was it that one trader may leave a lasting error for some smooth news (Sadzik and Woolnough, 2021). Ours is that hidden jumps leave one in every equilibrium.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.5; Theorem 9.1 of [*When correction stops*](monograph/not-corrected/background/when-correction-stops.pdf), verified in the ledger (`st:thm:jumps`); for the switching share Theorem 6.11 of [Part 6 of the book](proofs/parts/the-theory-part-6-news-that-jumps.pdf); for steady news Theorem 5.31 of [Part 5](proofs/parts/the-theory-part-5-the-cost-of-trading.pdf) (`cr:thm:cube`), verified again in its changed part.

*Measurements.* We know of no study that isolates this in a market.

*What it does not say.* That an equilibrium exists is known here only for the switching share. If a second trader knows the same and can answer at once, accurate prices become possible again. If jumps are small and frequent, little error is left.

### 12. More frequent trading can leave a price less right

This holds for one secret that comes out on a random day, if learning it costs a fee, all can see who has paid it, and nobody decides by lot. Rivals who know the same thing race each other. The faster they can trade, the less there is for two, so only one comes, and one takes their time.

*In a market.* A secret is worth about 707,000 euros to one insider who trades without a pause, and learning it costs 100,000. With 16 auctions in the average life of the secret two people come, and the typical error over that life is 34 per cent of the first. With 256 auctions only one comes, and it is 58 per cent.

*Exactly.* The secret is normal with the variance $\Sigma_0$ and comes out at the rate $\nu$, independent of everything else. Auctions are held at intervals $\Delta$, with independent normal noise, and the price after each is the best public estimate. At least two people could enter. Nobody minds risk, all decide once at the start, and those who enter play the only equilibrium in which orders are linear in the present error. If the fee lies strictly between what each of two would earn and what one alone would earn, exactly one enters, and the mean square of the error over the life of the secret satisfies

$$
\frac{V}{\Sigma_0}=\frac{1}{3}+\frac{11}{9}\thinspace\nu\Delta+O(\Delta^2)
$$

Every fee below what one could earn without a pause lies in that range once auctions are frequent enough.

*Known, and ours.* That two who know the same race each other is due to Holden and Subrahmanyam (1992), and the share of one third to Caldentey and Stacchetti (2010). Ours are how many come, for almost every fee, and what that does to the error.

*Proof.* [Chapter 4](monograph/what-keeps-right/what-keeps-prices-right.pdf), Section 4.3.10; Theorem CC.3 of the [core text](proofs/core-text/the-core-text.pdf), verified in the ledger (`core:thm:III`).

*Measurements.* The chapter names no study that has tested it.

*What it does not say.* Not that frequent trading is bad in general: with either number of insiders held fixed, the price in the example gets better. If nobody can see how many have entered, the range of fees with a single insider shrinks to nothing as auctions become more and more frequent.

## What they say together

What drives a price towards the right value is pay. Whoever knows better earns by trading against the error, and the trade removes it. This force is real, and in our models it is strong: where many people know the value and commit their means before they see the error, a price can end as near to it as the cost and the risk of the work allow, however large the error would be without them (1, 7).

The same force explains why an error can stay. Pay comes from the error, so correction stops while some of it is left. What is left can be small, or it can be most of the error, and the theorems say what decides:

- *what each person knows*, all of the value or a part (2);
- *who pays*, and whether they put up with it (3);
- *how much money* stands on each side, where money is limited (4);
- *how fast* the error goes away by itself, and whether the bill runs meanwhile (6, 8);
- *when* the bill falls due (9);
- *how many* know the same thing (11, 12).

Three things that are often taken as signs of a right price are none in these models: that there are many investors (4), that nobody in the market can beat the price by much (2), and that returns look fair (5). And more of a good thing does not always help. Cheaper correction, more money and more frequent trading each make the price better in some of these markets, and worse, or slower to halve its error, in others (3, 8, 12).

This is not yet one theory. The results on hidden errors belong together, and so in part do those on visible ones. We have no proof that joins the two, and we do not use a result on one kind as an argument about the other.

## What failed

*Our rule for the size of an error could not be confirmed.* For visible errors it divides the yearly cost of holding by the share of the gap that goes away each year. We fixed it and its inputs, and then held it against ten published cases, most of whose outcomes were known to its author. Seven of them bear on visible errors, and we set these apart only after we knew the outcomes. Our rule came within a factor of three in five of the seven, and a plainer one, cost divided by the speed of payment, in four. Our lead rests on two cases that depend on a speed which nobody has measured and which we had set ourselves. Without them the plainer rule does better. No case could test the rule for hidden errors. ([Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.12.)

*Our prediction on how fast large gaps close was refuted.* By result 8 a large gap should lose the same number of points a year whatever its size. Before we collected any figures we wrote down what would count: the yearly gain from betting on closing gaps should grow less than half in proportion to their size. For 462 American and Canadian closed-end funds from 1985 to 2001 it grew more than in proportion. Where the discount is 10 per cent larger, the gain is about 14 per cent larger (our arithmetic from the figures of Flynn, 2005, a working paper, before the costs of trading). The figures cover only funds that still existed in 2001, and the test cannot tell whether the rule failed or our guess about the pay for risk that went into it. It should not be put forward as a law of real gaps. ([Chapter 8](monograph/how-long/how-long-errors-last.pdf), Section 8.3.7.)

*Published changes of cost gave our laws no support.* The laws say with which power an error should grow as correction becomes dearer. For the episodes that we chose, the predictions were powers from one third to one. Three episodes could be read, where we had asked for four, and their powers ran from -1.7 to 0.32. The only published figure we could read that touches hidden errors counted against us, by a rule that we had fixed beforehand: a power of -0.23, with a standard error of 0.11 ([Chapter 7](monograph/how-large/README.md)). No study gives the whole cost of a corrector, so this does not refute the laws. It does refute the claim that published changes of fees and taxes show them. ([*The record*](monograph/open/background/the-record.pdf) and [*Who wins*](monograph/who-pays/background/who-wins.pdf), Section 14.)

[*The record*](monograph/open/background/the-record.pdf) lists more ideas that were false, empty or already known.

## What is not known

- Whether any of these results holds in a real market. What is missing is above all measurements: what correctors pay and when, how much money stands ready, and how alike the mistakes of investors are, weighted by money.
- Whether the correction of a visible error ends itself in any real market. In a model of ours it can, under stated conditions; above all, a sharp fall of the price must teach the crowd and a small one must not, which is assumed and not measured ([Chapter 6](monograph/not-corrected/README.md)). Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later.
- One theory for both kinds of error.
- How large a given error will become, how long it will last, and what will end it. Nobody can say this beforehand, as far as we have found.
- Why people come to share a mistake, and which mistake it will be.

More of them, and what is being tried, is on the page [Open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html). Each chapter ends with its own.

## Where to go on

The [monograph](monograph/README.md) tells all this in fourteen chapters, with the sources in full. [How it is checked](HOW_IT_IS_CHECKED.md) says who read the proofs, and what no machine has checked. The proofs were written and read by AI, and no independent human referee has examined them. If you find a missing condition, an earlier source or an error, please [tell us](CONTRIBUTING.md).
