# 4. What keeps prices right

Who corrects prices, what pays them, and what does that pay limit?

How settled is the answer? *Partly settled.* The reasons why prices can be right are old and well known, and so is the argument that they cannot be perfectly right if knowledge costs money. How much error must remain has no general answer. Ours: an exact answer in a model of errors that only some can see.

Text: Written.

## The question

Three large currency markets were watched from February to September 2004. In each of them the same payment can be reached in two ways, and many times the two ways had different prices. Most of these gaps closed within minutes (Akram, Rime and Sarno, *Journal of International Economics*, 2008; we read a working paper version). Whoever buys the cheaper way and sells the dearer earns the difference, and pushes the two prices together.

Is every wrong price put right like this? A price is right, relative to some information, if it equals what that information leads one to expect of the later payments, discounted for time and for risk. Suppose that a thing is worth 100 in this sense and sells for 80. There are 20 to be earned, but somebody has to hand them over. If nobody ever does, the finder has been right and owns a thing that sells for 80. So the chapter asks how large an error must be to pay for its own correction, and when it is paid at all.

## The short answer

Two things keep prices near the value. The mistakes of many people cancel, and people who know better earn by correcting the rest. The field calls such people *arbitrageurs*, or *informed traders* if they know what the public does not, and what holds them back the *limits of arbitrage*. We say correctors. Each has a condition. Mistakes cancel only as far as they are not alike: the part that all share does not cancel, however many investors there are. And correctors have to be paid. If knowledge costs something, a price that was always right would pay nobody to keep it right.

What we bring is the size of the error that remains, in a model of errors that only some can see. Very many small traders know the value and do not mind risk, and each may hire the means to trade, in one amount for good and at the same cost for each unit. If the error without them would be larger, the average squared error settles at twice that cost, for news of any kind. For a single round of trade this was in substance known. For errors that everybody can see, the cases that we have worked out say that size alone is not enough to pay a corrector. What pays is the speed at which the error goes away, or a day on which the value is paid out.

## What research has found

- *Crowds can be good judges.* At a show in Plymouth 787 people guessed the weight of an ox. The middle guess was 1207 pounds, and the ox weighed 1198 (Galton, *Nature*, 1907).
- *A shared mistake does not cancel.* Let each person be wrong by typically 50 per cent, and let the correlation of any two mistakes be 0.01. The average of ten thousand people is then wrong by 5.02 per cent, and that of a billion by 5.00. In symbols, if each of $N$ people has the same weight, mistakes are zero on average over many cases, a mistake is typically of the size $\sigma$, and any two mistakes have the correlation $\rho$, the mean square of the average mistake is $\sigma^{2}\left(\frac{1-\rho}{N}+\rho\right)$. The first part cancels as the number grows, and the second does not contain the number. The formula is known ([Clemen and Winkler, 1985](https://doi.org/10.1287/opre.33.2.427)). Jack Treynor wrote in 1987 that market efficiency is a premise and not a conclusion ([Treynor, 1987](https://doi.org/10.2469/faj.v43.n3.50)).
- *Competition removes errors.* This is the answer of Eugene Fama ([1965](https://doi.org/10.2469/faj.v21.n5.55)). In the same year he also asked whether the estimates of investors are independent of each other, and saw no strong reason to expect it ([Fama, 1965](https://doi.org/10.1086/294743)).
- *It cannot remove all of them if knowledge costs money.* Otherwise nobody would be paid for finding out (Grossman and Stiglitz, *American Economic Review*, 1980). Albert Kyle built the market in which this is usually studied ([Kyle, 1985](https://doi.org/10.2307/1913210)).
- *Risk and other people's money stand in the way.* A fund manager can be right and still lose the clients before the price comes back ([Shleifer and Vishny, 1997](https://doi.org/10.1111/j.1540-6261.1997.tb03807.x)).
- *Much of what is called an error may be pay for risk.* A test of prices is always also a test of a model of that pay ([Fama, 1991](https://doi.org/10.1111/j.1540-6261.1991.tb04636.x)). Chapter 2 is about this.

Much speaks for prices that are kept right. On average the price of a share seems to take in news about the firm within a day (Fama, 1991), and few actively managed American share funds are good enough to earn back their costs ([Fama and French, 2010](https://doi.org/10.1111/j.1540-6261.2010.01598.x)). Neither finding says that the level of a price is right.

## What we bring

All of this is proved in models, and no human referee has examined the proofs. None of it says that a given real price is wrong, or by how much.

Each result stands first in words and then in symbols. The first four are about hidden errors and start from one market, that of Kyle (1985). The bills differ. The capacity $T$ and its cost belong to the first result alone. The next two hold whatever the correctors pay, and in the fourth there is one fee and trading itself is free.

### The market in symbols

The value at the time $t$ is $\mu_t$. The correctors together order $X_t$ per unit of time. The orders of the others are the noise $\sigma_z\thinspace dZ_t$, where $Z$ is a Brownian motion (small independent pushes, one after the other) and $\sigma_z$ is its strength. It is the plain expected value, with nothing taken off for risk. The public sees only the total flow of orders $Q$, and the price $p_t$ is the value to be expected given the flow so far. So the price is right relative to what the public knows, and its error is hidden:

$$
dQ_t=X_t\thinspace dt+\sigma_z\thinspace dZ_t
$$

$$
p_t=\mathbb{E}\left[\mu_t\mid Q_s,\enspace s\le t\right]
$$

A corrector hires the capacity $T$ once, at the cost $k$ for each unit, and pays $kT$ for it per unit of time. An order $x_t$ costs $\frac{x_t^{2}}{2T}$ to trade. Dates count with weights $w_t$ that do not increase and add up to one: they stand for discounting, or for the chance that the market is still open. The error of the price is the mean square

$$
V=\int_{0}^{\infty}w_t\thinspace\mathbb{E}(\mu_t-p_t)^{2}\thinspace dt
$$

and $V_0$ is what it would be if nobody traded on information. A typical error of 9 per cent is the root of such a mean square. This is Section 4.3.5.

### The error that free entry leaves

The price is the best estimate that the public can make from the orders that it sees. Very many correctors, each of them small, know the value and do not mind risk. Each hires the means to trade once and for good, at the same cost for each unit. One unit lets a person trade at a pace equal to the gap between value and price, and to trade twice as fast costs four times as much. If the error without correctors would be larger, the average squared error is then exactly twice the cost of a unit, whatever the kind of news and however strong the noise (the orders of people who know nothing special). A factor of two was known before us from models of a single round of trade (Verrecchia, *Econometrica*, 1982; [Kyle, 1989](https://doi.org/10.2307/2297551)), where it comes from the fear of risk. Ours is the equality for news of any kind, and that no strategies leave a smaller error and still cover these bills. With another kind of bill, or another cost of trading, something else is left.

In symbols, if $V_0\gt 2k$, there is exactly one equilibrium, and in it

$$
V=2k
$$

If $V_0\le 2k$, nobody comes and the error is $V_0$. The reason for the number is one line. Whatever a corrector orders, the gain from a gap $\mu-p$ is at most

$$
x(\mu-p)-\frac{x^{2}}{2T}\le\frac{T}{2}(\mu-p)^{2}
$$

so a unit of capacity earns at most $\frac{V}{2}$ and costs $k$. People come until the two are equal. What had to be proved is that nothing else enters: not the law of the news, not $\sigma_z$, and not what the correctors remember.

- *Conditions.* The news may follow any law, but does not depend on the noise, and $V_0$ is finite and not zero. The price is the public's best estimate from the flow alone. Correctors know the value as it stands and not the news to come, do not mind risk, and are so many that none of them moves the price alone. Each hires one amount for good, and the others do not see how much.
- *All strategies.* If any number of correctors, small or large, trade by any strategies, and each covers the bills, then $V\ge 2k$. This needs that each hires one amount for good, and that neither who hires nor how much is left to chance.
- *In a real market.* The result says where a market would end if anybody who saw a gain could join at the same cost. In the studies that we found the conditions were never all shown to be met, and several findings do not fit such a market, so whoever uses it for a real one has to show that it is like that. Section 4.4 has them.
- *Where.* Section 4.3.6. The proof is Theorem B.2 in [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf).

### A ceiling on what knowledge can earn

What correctors take in, others lose. If nobody can trade on news before it happens, all correctors together cannot earn more than a limit set by the noise, the news and the error. The limit is on what they take in on average over a long time, before their costs, and it is highest when the price is nearly right. So an accurate price can be dear to trade at. The account of variance behind it is elementary; ours is to read it as a limit for all strategies.

In symbols, let news add variance to the value at the rate $\Sigma$, and let the value return to its usual level at the rate $a$. If the long-run mean square of the error is $V$, all correctors together take in, on average over a long time and before their costs, at most

$$
\sigma_z\sqrt{\Sigma-2aV}
$$

per unit of time. This is highest at $V=0$, a price that is always right. It falls to nothing at $V=\frac{\Sigma}{2a}$, the error with no correction at all.

- *Conditions.* Nobody trades on news before it happens, and the orders of the others tell nothing about the value. The strength $\sigma_z$ is the same at all times, and all mean squares are finite. Over a short time the error at the start adds to the limit; in the long run it counts for nothing. The news may come in jumps. Each unit is counted at its value, so it is taken for granted that the corrector is paid in the end.
- *Where it fails.* If somebody sees the value even a moment ahead, trading is free, and normally distributed news keeps trickling in, there is no ceiling at all.
- *Where.* Section 4.3.8. The proof is Theorem 2.1 in [*When correction stops*](../not-corrected/background/when-correction-stops.pdf).

### The effort that accuracy takes

A second limit says how much must be traded to keep a price near the value. It does not follow from the first and needs a proof of its own. A small error needs large orders, also when knowledge is free. In symbols, let $U$ be the mean square, on average over a long time, of the part of the correctors' orders that the public did not foresee. Then

$$
V\cdot U\ge\sigma_z^{2}\left(\Sigma-2aV\right)
$$

- *Conditions.* This one needs more than the ceiling does. The news is normally distributed and keeps trickling in, as a Brownian motion does, and what is still to come does not depend on anything that somebody knows. If the news comes in lumps, less effort can be enough. After the start the public sees the total flow of orders and nothing else. The noise does not depend on the value, on the news, on what the correctors know, or on what the public knows at the start, all taken together. $V$ is again the average over a long time.
- *Where.* Section 4.3.9. The proof is Theorem CC.2 in [*The core text*](../../proofs/core-text/the-core-text.pdf).

### How many come

Suppose that learning one secret costs a fee, that all who pay it learn the same, and that people see who has come before them and do not decide by lot. The secret comes out by surprise, nobody minds risk, and each trades in proportion to the gap that they see. When trading hardly pauses, one corrector comes and no more, for almost any fee that one could bear. That people who know the same thing race each other was known (Holden and Subrahmanyam, *Journal of Finance*, 1992). In an example, more frequent trading leaves the price less right.

In symbols, let $S$ be the mean square of the public's error about the secret at the start, let the secret come out at the rate $\nu$, so that it lives $\frac{1}{\nu}$ on average, and let trading take place at intervals of the length $\Delta$. For every fee $K$ with

$$
K\lt\sigma_z\sqrt{\frac{S}{2\nu}}
$$

exactly one corrector comes once the intervals are short enough. The right side is what one corrector could earn without a pause. The mean square of the error, averaged over the life of the secret, tends to

$$
\frac{S}{3}\quad\text{as}\quad\Delta\to 0
$$

whatever the fee is, so the typical error is then 58 per cent of the first. The share one third is due to Caldentey and Stacchetti (*Econometrica*, 2010).

- *Conditions.* There is one secret, normally distributed, and it comes out with the same chance at every moment, whatever it is and however people trade. The fee is the only bill: orders cost nothing to trade. It is above zero, and at least two could pay it. People decide once, at the start, whether to pay. Each trades for their own profit.
- *Where it fails.* If people decide by lot, two may meet or nobody may come. If nobody can see how many have entered, the range of fees with a single corrector shrinks to nothing as trading becomes more and more frequent.
- *Where.* Section 4.3.10. The proof is Theorem CC.3 in [*The core text*](../../proofs/core-text/the-core-text.pdf).

### How a crowd can lose a shared mistake

Let the people of a very large crowd lean on one shared mistake to different degrees. Let each know their own degree, how the degrees are spread over the money, and how strong the noise is, and let all the money learn from the price. Then the price can settle where the error vanishes as the noise does. In substance this was known for traders who move the price: by our reading it follows from a theorem of [Lambert, Ostrovsky and Panov (2018)](https://doi.org/10.3982/ECTA12635). For traders who do not move it we did not find it in print, in a search that was not exhaustive. The conditions are strong, and number alone does not do it.

This is another market than the one above, and nobody in it knows better. In symbols, for one shared mistake: what a correct reading of the public facts gives is $\mu$, the mistake is $f$, and a person who leans on it by the degree $\beta$ reads $\mu+\beta f+u$, where $u$ is a mistake of their own. The price is $p$. If the degrees $\beta$ are not all equal over the money, then

$$
\mathbb{E}(p-\mu)^{2}\to 0\quad\text{as}\quad\sigma_z\to 0
$$

where $\sigma_z$ is now the typical size of the noise in supply. This mean square falls slowly, in proportion to $\sigma_z^{2/3}$. If all have the same degree $\beta$, and it is not zero, an error stays however small the noise is. This case is not new: for traders who do not move the price, [Lou and others (2019)](https://doi.org/10.1016/j.jet.2019.05.004) show that the price then comes, as the noise vanishes, as near as all readings together allow. In our symbols:

$$
\mathbb{E}(p-\mu)^{2}\ge\left(\frac{1}{\sigma_0^{2}}+\frac{1}{\beta^{2}\sigma_f^{2}}\right)^{-1}
$$

Here $\sigma_0^{2}$ and $\sigma_f^{2}$ are the variances of $\mu$ and of $f$.

- *Conditions.* Everything is normally distributed and independent, and prices are linear in what people know. The crowd is without end, and no degree is beyond some limit. All the money that trades on a reading learns from the price and draws the right conclusion from it, and readings cost nothing.
- *Where.* Section 4.3.3. The proof is Theorem 8.2 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### What pays for an error that everybody sees

A corrector is paid in one of two ways: the value is handed over, or the price comes round. In an example a thing pays 100 in three years, nobody asks for interest or minds risk, and holding any position costs 3.4 per cent of its price a year. Then nobody has a reason to act at any price between 90.3 and 110.7. The principle is that of Bruce Tuckman and Jean-Luc Vila (*Journal of Finance*, 1992), who have it for a fixed cost per unit; the limits here are for a cost that is a share of the price.

In symbols, let the value $v$ be paid on a day that is $\tau$ years away, and let a position cost the share $h$ of its price a year. If nobody can gain by acting, then

$$
e^{-h\tau}\thinspace v\le p\le e^{h\tau}\thinspace v
$$

Also the other way: from every price between the two limits there is a path on which nobody gains. With $v=100$, $h=0.034$ and $\tau=3$ the limits are 90.3 and 110.7. If nobody knows the day, and such things are paid out at the rate $d$ a year, whatever else happens, the limits with $h\lt d$ are

$$
\frac{d}{d+h}\thinspace v\le p\le\frac{d}{d-h}\thinspace v
$$

With $d=0.25$ they are 88 and 116. If $h\ge d$, there is no upper limit, and the lower one stays. That a contract without a fixed end has a finite price only while the cost of holding stays below the rate of payment is known for perpetual futures (Ackerer, Hugonnier and Jermann, *Mathematical Finance*; we used the working paper of 2024). If nothing is ever paid and the error is not expected to change, every price can stand.

- *Conditions.* Everybody knows the value. Interest is zero, nobody minds risk, and the cost comes on top of any return that people ask for. It falls on what is bought and on what is sold short. If the day is unknown, the price is not expected to grow beyond every limit.
- *Where.* Section 4.3.13. The proof is Theorem 3.1 in [*What helps*](../what-helps/background/what-helps.pdf).

## What the evidence says

Nearly all the studies that we found cannot tell whether our results hold. Nothing refutes a theorem of this chapter, but free entry fares worst. In France lastingly less trading by private investors went with calmer prices, where we expect no change. In America larger price steps made the spread, which small orders pay, wider and prices no worse, where we had predicted worse. A prediction on closed-end funds had failed before. In line with us is one laboratory study in which a mistake that people share stayed in prices; in another it stayed only in part.

| Result | What published studies say |
|---|---|
| What a crowd can learn from the price | *Mixed.* In one laboratory study a shared mistake stayed in the price, as we expected; in another it stayed only in part. Against us, people took much less from prices than in our model. Nobody changed the number of traders while all shared an error. |
| Free entry leaves an error of twice the capacity cost | *Speaks against.* In France lastingly less trading by private investors went with calmer prices, where we expect no change. In America a wider spread did not make prices worse, against our prediction (Chapter 7). No study meets all conditions, so the theorem is not refuted. |
| A ceiling on what correction can earn | *Cannot tell.* Two large field studies find that cheap trading and good prices go together. We expect the opposite, but their conditions differ from ours. Nobody has held the earnings of the informed against such a bound. |
| How many come to the same secret | *Cannot tell.* A secret known to more people enters the price faster, but others said so before us. On whether frequent trading leaves fewer who find out, the studies disagree, and nobody has counted who learns one secret. |
| An error that everybody sees pays by its speed | *Mixed.* One prediction, on closed-end funds, had failed before (Chapter 8). A laboratory study is in line only in part. No study can tell us apart from limits of arbitrage, which expects the same and came first. |
| The step from many to right | *Cannot be observed.* Elementary mathematics, which no observation can fail. Whether people are right on average belongs to Chapter 5. |
| A price stays within the range of opinions | *Cannot be observed.* Elementary mathematics: an average lies within its range. Chapter 5 tells of prices above every opinion, where the conditions fail. |
| What free entry does not see | *Cannot be observed.* The result says itself that the earnings of the best informed do not show the error that is left. |
| Four laws of paid correction | *Cannot be observed.* Three of the four laws are held against studies above. The law of effort needs a quantity that nobody records. |
| Two ways of being paid | *Cannot be observed.* This is bookkeeping, which holds for every trader. |
| When nothing is paid out | *No study found.* One search only, and no study that measures it. The result is not tested. |

Studies so far: speaks against 1, mixed 3, cannot tell 33, in line with it 1. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:42:28 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- How much money stands ready against one given error. We found no count that was made before the price had moved.
- What follows if that money shrinks as the error grows, as it tends to do after losses and in crises.
- One account that covers both the errors that everybody can see and those that only some can see. We have two halves, and they are not joined.
- How many correctors come if each of them knows a different part.
- How alike the mistakes of investors are, weighted by money. It has not been measured for any whole market, as far as we know.
- How much error a firm removes when it sells its own shares while they are dear.
- A test. No result of ours in this chapter has passed one on market data. One prediction that we wrote down beforehand failed: large gaps should shrink by a fixed number of points a year if people come and go freely, and in closed-end funds they do not.

## What is in the chapter

| Part | What it tells |
|---|---|
| 4.1 The question | Four answers of the field to whether wrong prices last, two reasons to trust a price, and the words: right price, visible and hidden error, corrector, capacity cost. |
| 4.2 What is known | What a crowd removes and what it leaves, what Fama wrote, how a price gathers knowledge, and whose money corrects: funds, their lenders, short sellers who publish, and the firm itself. |
| 4.3.1 to 4.3.4 Mistakes that people share | Why the number of investors does not by itself make a price right, what learning from the price can do, and twelve objections with answers. |
| 4.3.5 to 4.3.10 Knowledge that has to be paid for | The model, the error under free entry, what free entry does not see when each corrector knows only a part, the ceiling on earnings, four laws side by side, and how many correctors come. |
| 4.3.11 to 4.3.13 When a corrector is paid | The two ways of being paid, what happens when nothing is paid out, and the bills for betting against an error that everybody sees. |
| 4.4 What the evidence says about our results | What published studies say for and against the five results from which something could be seen, with a table of the main studies. |
| 4.5 What is open | Seven things that the chapter leaves open. |

The text is [what-keeps-prices-right.pdf](what-keeps-prices-right.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.2, 25 December 2026. No result and no number has changed. Section 4.4 now says what has to be shown before our results on free entry are used for a real market. Two paragraphs on the bills for betting against a visible error are shorter, and point to Chapters 6 and 8, which tell the matter in full.

## Background texts

The proofs and further detail stand in these older texts.

| Part | From |
|---|---|
| The question: two reasons why a price should be right | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 1.3; [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Sections 1, 2.2 |
| Mistakes that cancel, and the condition | [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Sections 2.4, 3 and 4, 13.4, 14, 15.3 |
| Learning from the price | [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Section 8 |
| Correction that is paid for: hidden errors | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Sections 2.1 to 2.3; [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf), Sections 2 and 3; [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendix B.2; [*When correction stops*](../not-corrected/background/when-correction-stops.pdf), Section 2; [*What helps*](../what-helps/background/what-helps.pdf), Section 7 |
| Correction that is paid for: visible errors | [*What helps*](../what-helps/background/what-helps.pdf), Sections 1.1, 2 |
| Known: who corrects, and with whose money | [*Whose money corrects a price?*](background/whose-money-corrects-a-price.pdf), Sections 1 and 2, 9 and 10, and in Section 8 the part "Publishing" |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
