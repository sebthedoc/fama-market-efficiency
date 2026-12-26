# 10. Winners and losers

Whose money goes to whom when a price is wrong and when it is corrected?

Consensus in existing literature: *Mostly settled.* It is well documented that active traders as a group earn less than the market after costs, and that few funds earn their clients anything extra after fees. Why people go on trading at a loss is open. Ours: limits, in a model, on what knowledge can earn. They have not been tested.

Text: Written.

## The question

Taiwan records every trade, and so it can be seen who gains. About 450,000 people a year traded within the day between 1992 and 2006. Of those who traded more than a small sum, about 20 per cent gained after costs in a given year. Of all day traders, less than 1 per cent could be expected to gain again the year after (Barber, Lee, Liu and Odean, *Journal of Financial Markets*, 2014; we read the authors' version of 2013).

Counted against what a thing turns out to be worth, and before costs, one person's gain is another's loss. This holds whether prices are right or wrong. A price is wrong if it differs from what some information leads one to expect of the later payments, discounted for time and for risk. The error is *visible* if that information is public, and *hidden* if only some people have it or could get it at a cost. So somebody can gain by knowing what others do not, or by acting on what everybody could see.

Hardly anybody beats the market, and yet somebody has to be paid to keep prices right. The chapter asks who earns more than the required return, how much, and at whose expense.

## The short answer

Few win, and after fees hardly any. Those who pay have other reasons to trade, or are mistaken, and much of what they pay goes to costs and not to winners. The field calls a gain above the required return an *abnormal return*, and people who trade for another reason than knowing more *noise traders*. There is evidence that skill does exist, and that it is paid to the managers of funds and not to their clients. The winners are paid for standing ready to trade, for being first, for knowing more or for bearing a risk, and some are lucky.

What we bring is a limit, in a model, on what all who know can earn together, whatever they know. Take a contract that pays one dollar or nothing, whose price is always the best forecast that the public can make. On average and before fees, those who know earn at most the product of two numbers. One is the typical size of what the others buy or sell, net, in ways that nobody could foresee. The other is the square root of the fall in the average squared miss of the price, from the start to just before the outcome is known. This holds if nobody asks for pay for risk, the size of this noise is public, its unforeseen part is new also to those who know the outcome, orders are placed at a rate and not in single blocks, and nobody sees the orders of others beforehand. For one trader and a normally distributed value the same number was known from [Kyle (1985)](https://doi.org/10.2307/1913210). The limit has not been tested, and with published numbers it rules out very little.

## What research has found

- *After costs, active investors as a group earn less than the market.* If those who only hold the market never trade, this is arithmetic (Sharpe, *Financial Analysts Journal*, 1991; we read the first part of the author's reprint). American investors paid about 0.67 per cent of the market's value a year from 1980 to 2006 to try to beat it (French, *Journal of Finance*, 2008).
- *Those who trade most keep least.* Of 66,465 American households from 1991 to 1996, the fifth that traded most earned 11.4 per cent a year after costs, when the market earned 17.9. In the plain returns nearly the whole difference between the groups is what the trading cost (Barber and Odean, *Journal of Finance*, 2000).
- *The sums can be large.* In Taiwan individual investors as a group lost a sum equal to 2.2 per cent of the national product each year from 1995 to 1999. About a third of it went to other traders, and the rest to brokers and the state (Barber, Lee, Liu and Odean, *Review of Financial Studies*, 2009).
- *Few funds earn anything extra for their clients.* By one estimate about three in four American share funds give after fees what the benchmark gives, one in four less, and 0.6 per cent more, which cannot be told from zero (Barras, Scaillet and Wermers, *Journal of Finance*, 2010; we read the authors' version of 2009). The method has been disputed.
- *There is skill, and it is paid to the managers.* Measured by what it takes from the market, the average American fund shows skill, about 3.2 million dollars a year (Berk and van Binsbergen, *Journal of Financial Economics*, 2015, abstract). Money flows to good funds until their clients earn nothing extra (Berk and Green, *Journal of Political Economy*, 2004).
- *Being first pays a few.* On the London exchange, races to trade against a stale price carried about a fifth of the volume on 44 days in 2015, and six firms took more than four fifths of the wins and losses (Aquilina, Budish and O'Neill, *Quarterly Journal of Economics*, 2022, read in a version of 2020).
- *In India as well, those who trade futures and options lose much.* The clients of 15 large brokers lost 917 billion rupees after costs in the year to March 2026. Roughly seven tenths of it was lost in trading and the rest was costs (Securities and Exchange Board of India, 2026, read in part; the share is our arithmetic).
- *Many losers stop, but those who trade much mostly stay.* In Taiwan 72 to 74 per cent of the trading within the day came from people with a record of losses (Barber and others, *Review of Asset Pricing Studies*, 2020).

Small investors do not always lose. American shares that they buy heavily do better in the following month, which does not say what they earned over a year (Kaniel, Saar and Titman, *Journal of Finance*, 2008, abstract).

## What we bring

The limits are proved in models, and the comparison of two kinds of secret is partly computed. No human referee has examined the proofs, and nothing here has been tested. In these models the price is right relative to public information, so every error is hidden. Nobody asks for pay for risk, and there is no interest. Where the public is mistaken there are gains from visible errors besides, which no limit here counts.

Each result stands first in words and then in symbols.

### The market in symbols

The value at the time $t$ is $\mu_t$. All who know together order $X_t$ per unit of time. The orders of the others are the noise $\sigma_z\thinspace dZ_t$, where $Z$ is a Brownian motion (small independent pushes, one after the other) and $\sigma_z$ is its strength. The public sees the total flow of orders $Q$, and may see more:

$$
dQ_t=X_t\thinspace dt+\sigma_z\thinspace dZ_t
$$

The price $p_t$ is the best estimate of the value that the public can make from its record. The mean square of the error $\mu_t-p_t$ is $V$, and $V_0$ is what it would be if nobody traded on information. The orders have finite mean squares. The noise is news to everybody, also to somebody who knows the whole path of the value and everything that the traders and the public know.

The results differ in what trading costs. The limits count gains before any fees and costs, so they hold whatever trading costs. Of the last two results, the one on a single fact needs that trading is free, and the one on orders that cannot be foreseen needs a cost that grows with the square of the order.

### A limit for a contract that pays one dollar or nothing

Say that it starts at 50 cents, and that the part of the others' net purchase that nobody could foresee is typically 1,000 contracts. Just before the outcome is known, the average squared miss has fallen from 0.25 to 0.16. Then all who know have earned at most 300 dollars on average, before fees. With a perfect last price it would be 500 (invented numbers). So cleverness raises the limit only as far as it makes the last price surer. The conditions are those of the short answer. The limit fails for somebody who learns of the orders of others before they arrive, and where the price is not the best public forecast. That such gains can be read from how price and orders move together was known, from Kyle for one trader and as a measure from Kadan and Manela (preprint, 2026), who also bound the gain by the product of the movements of prices and of orders. Ours is the limit for all who know together, whatever they know.

In symbols, let the outcome $Y$, one or nothing, be paid at the date $H$. The strength of the noise may now change with time, and its size over the whole life of the contract is $S$, where

$$
S^{2}=\mathbb{E}\int_{0}^{H}\sigma_z(t)^{2}\thinspace dt
$$

Let $M_0$ and $M_1$ be the mean of $(Y-p)^{2}$ at the start and just before the payment, and let $G$ be the expected gain of all who know together, before fees. Then

$$
G\le S\sqrt{M_0-M_1}
$$

With $S=1000$, $M_0=0.25$ and $M_1=0.16$ this is 300 dollars, and with $M_1=0$ it is 500.

- *Conditions.* The price is the best public forecast. The public sees how strong the noise is, and the noise is new also to those who know the outcome and all private records. Orders are placed at a rate and not in single blocks, and $S$ and the average amount ordered are finite. The noise may react to prices, to news and to past trades.
- *Where it fails.* If somebody learns of the orders of others before they arrive, or if the price is not the best public forecast.
- *Where.* Section 10.7. The proof is Theorem 3.2 (i) in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### A second limit, from the noise alone

If a largest size of the noise is fixed beforehand, then at a first price of 50 cents all who know gain on average no more than 0.399 times that size. In the example, with a largest size of 1,000 contracts, that is 399 dollars, and then nobody reaches the 500 of the first limit. Without such a cap this is false.

In symbols, let the strength of the noise never exceed a cap $\bar{\sigma}(t)$ that is fixed in advance, and let

$$
\bar{S}^{2}=\int_{0}^{H}\bar{\sigma}(t)^{2}\thinspace dt
$$

If the first price is $p_0$, a number between zero and one, then

$$
G\le\bar{S}\thinspace\varphi\left(\Phi^{-1}(p_0)\right)
$$

where $\varphi$ is the density of the normal distribution and $\Phi$ its distribution function. The factor behind $\bar{S}$ is 0.399 at $p_0=0.5$ and 0.175 at $p_0=0.1$.

- *Conditions.* Those of the limit before, and the cap.
- *Where it fails.* If the size of the noise may depend on the price without a cap. When the others stop trading as the price comes near to zero or one, somebody who knows the outcome can take more.
- *Where.* Section 10.7. The proof is Theorem 3.2 (ii) in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### News that keeps arriving

For the value of a firm there is a limit per unit of time, for noise of the same strength at all times. It fails for somebody who sees the value even a moment ahead, and where the uninformed trade against the news. Chapter 4 has it. For one trader who knows one normally distributed value, that the gain is the noise times a measure of what there is to know is in Kyle (1985).

In symbols, let news add variance to the value at the rate $\Sigma$, and let the value return to its usual level at the rate $a$. Let $\Pi$ be what all who know take in together per unit of time, on average over a long time and before their costs. Then

$$
\Pi\le\sigma_z\sqrt{\Sigma-2aV}
$$

If the price is nearly right, $V$ is near zero, and the limit is near its highest point, $\sigma_z\sqrt{\Sigma}$.

- *Conditions.* The market is that of the symbols above, with $\sigma_z$ the same at all times. The news may be of any kind, also in jumps. Nobody can tell which way the value will move next, apart from the pull to its level. The error at the start has a finite mean square, and the averages over a long time exist.
- *Where.* Section 10.7, and Section 4.3.8 in Chapter 4. The proof is Theorem 3.1 in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### A secret that moves in steps pays less and less

Let a value switch now and then between two levels. As the price gets nearly right, what the secret can earn falls to nothing. If the value drifts all the time, a price that is nearly right keeps paying. This needs noise that has nothing to do with the path of the value, and that nobody foresees that path. It does not say how large the error in a market will be. That a gain is limited by the root of the error times the information gained is an idea from the study of learning by trial (Russo and Van Roy, *Journal of Machine Learning Research*, 2016; Min and Russo, in a conference volume of 2023, for an unknown that changes). In another model of a market, that of Glosten and Milgrom, bounds of an insider's gain by information were known (Touzo, Marsili and Zagier, *Journal of Statistical Mechanics*, 2021; Carmier, a preprint of 2022, [arXiv 2209.15429](https://arxiv.org/abs/2209.15429)). For a trader in a flow of orders we are not aware of an earlier bound that joins the error of the price with the rate of new secrets.

In symbols, let the value take finitely many levels and change $J$ times per unit of time on average. For all strategies, as the error $V$ goes to zero, $\Pi$ is at most

$$
\sigma_z\sqrt{2JV\ln\frac{1}{V}}
$$

times a factor that tends to one. This falls to nothing with $V$. In an example a value of 110 or 90 switches about once a year. When the typical error falls from 5.5 dollars to 2.1 and to 0.6, a simple rule earns 1.23, then 0.69 and then 0.26 a year, in units of the noise times 10 dollars. The most that anybody can earn there may be higher. For a value that drifts, with the same spread and the same pull, the limit of the section before rises towards 2.00: that is the most that anybody can earn, so the two rows of figures are not to be compared with each other. These figures are computed.

- *Conditions.* The value is stationary (its law is the same at all times). The noise after any date is independent of the whole path of the value and of what the traders know at that date. The traders know the future of the value no better than its past tells.
- *Where it fails.* The formula speaks of small errors only. A value that both drifts and jumps keeps the gain alive.
- *Where.* Section 10.8. The proof is Theorem 4.1 in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### Rare great news brings little

If a firm's value is out of the ordinary one time in ten, at most 0.69 of the limit that its variance would allow can be taken. At one time in a thousand it is at most 0.12. The reason is that one strong push in the orders says that the event has happened. This is an average over the waiting: on the day of a surprise the gain can be large.

In symbols, let the value be drawn afresh at random dates that come at the rate $a$. With the chance $\rho$ it is out of the ordinary, by the same amount up or down with equal chances, and otherwise it is at its usual level. Its variance is $V_0$. For every strategy and at every error

$$
\Pi\le 2\sigma_z\sqrt{aV_0\thinspace\rho\ln\left(1+\frac{1}{\rho}\right)}
$$

The variance alone would allow $\sigma_z\sqrt{2aV_0}$. The share of it that is left is

$$
\sqrt{2\rho\ln\left(1+\frac{1}{\rho}\right)}
$$

which is 0.69 at $\rho=0.1$ and 0.12 at $\rho=0.001$. It goes to nothing with $\rho$, although the variance stays the same.

- *Conditions.* Those of the market and of the limit for news that keeps arriving, with $a$ above zero. The gain is counted before what trading costs. The value does not change between those dates, and its usual level is its mean. For other laws of the value the theorem has a longer formula.
- *Where it fails.* If others have promised to trade at old prices, as with an option written long ago, a rare event can pay in full.
- *Where.* Section 10.8. The proof is Proposition 5.1 in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### One fact earns a definite sum

One trader who alone knows one fact, to be announced on a day that nobody can name, earns over the whole wait a sum that grows with the noise, with the size of the fact and with the square root of the mean wait. What pays for years is new knowledge, again and again. The model is that of Kyle. A random day was studied before us by Back and Baruch (*Econometrica*, 2004) for a fact with two outcomes, by Caldentey and Stacchetti (*Econometrica*, 2010) for a normal one, and by Çetin (*Finance and Stochastics*, 2018) for a fact with any law. Ours is that every equilibrium of a wide class gives the same gain.

In symbols, let $V_0$ be the variance of the fact and let the announcement come at the rate $d$, so that the mean wait is $\frac{1}{d}$. In every equilibrium the trader earns, on average,

$$
G=\sigma_z\sqrt{\frac{V_0}{2d}}
$$

- *Conditions.* The fact is normally distributed and known from the start to one trader only. The announcement comes with the same chance at every moment, whatever happened before. Trading is free. The public sees the flow of orders and nothing else, and the price follows from the past flow by a rule. Rules are left out under which the price would swing without limit when the flow is nothing but noise.
- *Where it fails.* With several who know, or with costs of trading, the sum is another.
- *Where.* Section 10.8. The proof is Theorem 7.1 in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### An insider need leave no trace in the total of all orders

If there is one insider, and the cost of an order grows with its square, then in every equilibrium of the model the insider's orders cannot be foreseen, and the total shows no trend and no rhythm. With costs of another form this can fail. For a single round of free trading, that the equilibrium price is the worst rule for the insider was known (Rochet and Vila, *Review of Economic Studies*, 1994), and Monteiro and Tourky (preprint, 2026) have for one normal value that every equilibrium takes the most that can be taken. What is added is trade that goes on, news of any kind, and the cost.

In symbols, at every moment

$$
\mathbb{E}\left[X_t\mid Q_s,\enspace s\le t\right]=0
$$

- *Conditions.* There is one insider, the noise is unrelated to the value, and the public sees the flow of orders and nothing else. An order $x$ costs $\frac{x^{2}}{2T}$ with a fixed $T$. The price follows from the past flow by a rule that is the best estimate given what the insider does. The same rules are left out as for one fact. The news may be of any kind.
- *Where it fails.* If trading is free, a part of the orders that can be foreseen earns nothing, but it is not ruled out. The theorem does not say that an equilibrium exists for each kind of news, and it does not speak of what can be seen in a single account.
- *Where.* Section 10.8. The proof is Theorem 6.1 in [*Who wins, and what can be seen from outside*](background/who-wins.pdf).

### Two weak causes that keep a price wrong together

Let people be mistaken, so that the price is no longer the best forecast. A belief that wins fewer than one new believer for each one who gives it up dies out. Makers who answer the price late, but less strongly than buyers do, bring no lasting swings. Each is harmless alone. Together they can keep the price swinging between too high and too low.

In symbols, let $n$ be the number of new believers that one believer wins by holding the price up, and let $\eta_S$ and $\eta_D$ be the long-run answers of supply and demand to the price. Once units come late enough, small errors grow into swings if

$$
n+\frac{\eta_S}{\eta_D}\gt 1
$$

At one or below they die out, however late the units come. An error that never changes sides needs more: $1+\eta_S/\eta_D$ successors. At the shortest delay that lets swings grow, those who hold a mistake lose, and if $n$ is below one and units wear out at least as fast as believers are won, the late makers lose too. Those gain who only buy less when it is dear and more when it is cheap.

- *What is old.* The sum says that supply answers more strongly than demand does on balance, once the feedback has worked. That is the old condition of the hog cycle. Buyers who only average past prices follow the same equations. That two causes can be calm apart and swing together was shown by Bélair and Mackey (*Journal of Dynamics and Differential Equations*, 1989) for late supply and consumers who remember past prices. The mathematics is in Freedman and Kuang (*Funkcialaj Ekvacioj*, 1991).
- *Conditions.* Small errors. The delay is long against the time that a belief is held, and building times do not differ much. Makers go by today's price. With prompt supply every error would die out.
- *Where it fails.* If large errors win people more readily than small ones, a large error can swing below the border. If units last much longer than beliefs, makers can gain.
- *Not known.* The number $n$ has been measured for no market that we know of, so we name none in which this happens. Several older works on cycles we could not open.
- *Where.* Section 10.8.1. The proofs are in [*Harmless apart, not together*](background/harmless-apart.pdf), Theorem 4.1 and Proposition 6.1.

## What the evidence says

What we say about who pays for correction does not fit all who try to beat a market: by one estimate investors have spent more than ten times what there was to gain, and some very fast traders have kept more than they spent. The evidence on whether an insider leaves a trace in the orders is mixed. Our limits on what those who know can earn have not been tested by any study that we found.

| Result | What published studies say |
|---|---|
| A limit on what all who know can earn together | *Cannot tell.* Not tested. No study that we found prints, for one market, the gains of those who know, the size of the unforeseen orders and the accuracy of the price. |
| Rare great news pays little on average | *Cannot tell.* Not tested. No study that we found compares news of the same total size, or sets rare great news against steady news over the whole wait. |
| One who alone knows one fact: gain and trace | *Mixed.* On the orders the evidence points both ways, more against us than for us. On gains and the expected wait we found no study, and on gains and the size of the fact only a hint against us. |
| The payers pay what correcting costs | *Speaks against.* It does not describe all who try. By one estimate investors spent far more than there was to gain, and some very fast traders kept more than they spent. A market with free entry and capacity alone was not observed. |

Studies so far: speaks against 4, mixed 3, cannot tell 22. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:53:27 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- Whether real gains come near to the limits. Nobody has tested it. What is missing is the size of the trade of the uninformed, market by market.
- Why rules that use only public records have earned money. In our market they could not. It can be luck, pay for a risk, or a sign that the public is mistaken.
- How large an error can grow in a market where some of the pay goes to those who make it larger.
- How much of the money goes to those who bet on the fall, when a price that many could see to be wrong comes back. We had forecast a small part. The forecast is not tested, since no new episode has the figures. No case counts for it, and one known case, the shares of Palm, counts against it. The forecast is open mostly because of a rule of ours that is kind to it: without that rule the known cases alone would have brought it down.
- Why the losers go on, and whether a market learns. Chapter 11 is about this.

## What is in the chapter

| Part | What it tells |
|---|---|
| 10.1 The question | A first sum with one who knows, one who tosses a coin and a dealer; the no-trade theorem; and three answers of the field. |
| 10.2 The accounts add to zero | Why gains and losses cancel before costs, and the two parts of a gain: from a secret, and from what everybody could read. |
| 10.3 Known: how few win | Day traders, funds and published rules. |
| 10.4 Known: who pays, and whether they stay | Households in the United States and Taiwan and clients of brokers in India, what they lose and to whom, and who goes on. |
| 10.5 Known: who the winners are | Pay for standing ready, being first, knowing more and bearing a risk. |
| 10.6 Known: how much the winners take | Two estimates, for American shares and for a betting market, and what they cannot tell. |
| 10.7 What we add: a limit for all who know | The limits for a contract, the outline of the proof, what was known, and what breaks them. |
| 10.8 What we add: which knowledge pays | Secrets that move in steps, rare news, one single fact, and orders that show no trace. Then, for mistaken people, how a weak belief and late supply keep a price wrong together, and who pays. |
| 10.9 What follows, and how sure | A table of what follows for somebody who trades or watches, by kind of error. |
| 10.10 What the evidence says about our results | Published studies held against four results of the chapter: our account of who pays does not fit all who try to beat a market, studies of insiders and orders point both ways, more against us than for us, and neither the limit for all who know nor what rare great news pays has been tested. |
| 10.11 Open | What has not been tested, and six questions for somebody who thinks that they see a gap. |

The text is [winners-and-losers.pdf](winners-and-losers.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.13, 26 December 2026. Two sentences are new, in Sections 10.4 and 10.11, on whether those who lose are the same people year after year. In India those who traded and lost in each of five years were 5 per cent of the traders and bore 31 per cent of the net loss. The background text is *Are the losers the same people?*

## Background texts

The older texts that hold the proofs are listed at the end of the chapter. The main one is [*Who wins, and what can be seen from outside*](background/who-wins.pdf). [*Harmless apart, not together*](background/harmless-apart.pdf) has the proofs for Section 10.8.1. [*Are the losers the same people?*](background/are-the-losers-the-same-people.pdf) asks who goes on losing, and is new in v53.13.

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
