# 12. Remedies

Which rules, contracts and penalties make prices less wrong, and how right should a price be?

Consensus in existing literature: *Little studied.* Rules for markets have mostly been judged by what they do to trading and to swings, and seldom by whether prices came nearer to value. Ours: a theory of how right a price should be when accuracy has to be paid for. It has not been tested.

Text: Written.

## The question

For years the shares of a trust that holds only Bitcoin traded at a price of their own, between 2015 and 2023 at times as much as 142 per cent above and as much as 49 per cent below the Bitcoin behind them. In January 2024 the trust became a fund that redeems its shares. The discount was 8 per cent two weeks before the change and 0.02 per cent five weeks after (annual report of the Grayscale Bitcoin Trust, 2024). Until then a holder had no right to the Bitcoin. That can explain a part of the discount, and how large a part we do not know. The rest was a *visible* error: everybody could read what the trust held.

In 2008 and 2009 thirty countries banned short selling, the sale of borrowed shares by somebody who hopes to buy them back for less. The bans made trading dearer and slowed the news on its way into prices. They did not hold prices up, except perhaps those of American financial shares (Beber and Pagano, *Journal of Finance*, 2013; we read a draft of 2011).

One rule gave holders a right to the value. The other took away a seller. The chapter asks whether rules and institutions can bring prices nearer to value, and whether they should.

## The short answer

The best record has a right to exchange a thing for its value, or to be paid for it, in cases that were chosen when their ends were known. The rules proposed most often act on trading: taxes, margins, halts, and what the field calls *circuit breakers* and *macroprudential policy*. They have mostly been judged by what they do to trading, swings and lending, and seldom by whether prices came nearer to value. So the evidence that any of them does is thin, and leaving prices alone is a defensible answer to a high price.

What we bring is an order of the remedies, by what each does for the one who corrects a price, and a theory about *hidden* errors, those that the public cannot see. The theory holds in models and has not been tested. Where many small correctors who all know the value may each hire the means to trade for good, and those who lose to them go on trading, the market buys accuracy as cheaply as it can be had, but in general not the right amount of it. That traders can learn too much or too little was known. Nobody in such a market weighs what accuracy is worth to those who use prices against what it costs those who lose to the correctors. From another model comes a warning, which does not follow from this: where finding out was only just worth while, and others see who does it, a public report that tells a little more can leave the price far worse. We recommend no remedy.

## What research has found

- *A right to the value has closed gaps.* Receipts of the Chinese firm Huatai stood 25 per cent below the share when they were issued, and close to it within days of becoming exchangeable four months later; on the first day of exchange the share was still 8.1 per cent above the receipt (Feng, Wu and Yuan, a working paper of 2026). How much of that gap was an error is not known. A fixed day is not always enough: American government bonds and a package that paid exactly the same stood up to 20 dollars and more on 100 apart, for years (Fleckenstein, Longstaff and Lustig, *Journal of Finance*, 2014).
- *One restriction was lifted, and known patterns became smaller.* From 2005 to 2007 every third share of a broad American index was freed from a rule on short sales. Return patterns that many read as mispricing then became smaller in the freed shares, by 0.7 to 0.8 per cent a month, mostly in small shares and not significantly in large ones ([Chu, Hirshleifer and Ma, 2020](https://doi.org/10.1111/jofi.12947); we read the abstract, and a draft in part). The experiment has been used for hundreds of outcomes, and most results do not survive a correction for that (Heath and others, *Journal of Finance*, 2023; read in part as a discussion paper).
- *Taxes on trades cut trading.* In France trading in the taxed shares fell by about 10 per cent (Colliard and Hoffmann, *Journal of Finance*, 2017). That such a tax brings a price nearer to a value has not been shown in any market that we read about.
- *Limits on loans slow lending more clearly than they move prices.* So it was across 57 economies (Kuttner and Shim, a working paper of 2013). In Ireland a limit left prices 12 per cent lower against rents where it bound most (Higgins, a working paper of 2024).
- *No halt or auction has been shown to bring a real price nearer to its value.* In one laboratory study a single price for all gave smaller bubbles on the main measure, with five markets for each rule (Güler and others, a working paper of 2025, read in part). In another, halts and closures made no difference, with three markets for each rule, too few to see a modest effect (Ackert, Church and Jayaraman, a working paper of 2001, read in part).
- *Whether a ban on trading by insiders makes prices more right is disputed.* In one model such trading brings news into the price ([Leland, 1992](https://doi.org/10.1086/261843)). In another it can keep others from finding out ([Fishman and Hagerty, 1992](https://doi.org/10.2307/2555435)). We read the abstracts.
- *What information is worth to one trader differs from what it is worth to all.* This is an old point (Hirshleifer, *American Economic Review*, 1971).

## What we bring

There are two things. The order of the remedies is our reading of what others found, and it has not been tested. The rest is proved in models of hidden errors. No human referee has examined the proofs, and as far as we know none of this has been tried on a market. The numbers in the examples are invented. The error is measured by its mean square: to cut it in half makes the typical miss about 29 per cent smaller.

### An order of the remedies

A table asks the same of each remedy: whom does it pay, for what, and does it take the pay from somebody else? The surest ones pay out the value or bring its day nearer: a right to exchange or redeem, a fixed and near day, a flow of payments, cheaper holding. That they close gaps follows by arithmetic if costs are the only obstacle. If another obstacle remains, the removal of one may change nothing. Nine questions about the people who hold a thing help to look before a rule is made. They say where a large error can live, and do not find it. This is told in Sections 12.2 to 12.4.

### The market in symbols

The next four results share this market. The value $\mu_t$ is drawn back to its usual level at the rate $a$, and news adds variance to it at the rate $\Sigma$. Correctors who know the value order against those who trade for other reasons, the *payers*. The payers' orders are a Brownian motion (small independent pushes, one after the other) of the strength $\sigma_z$, which is their volume. The public sees only the total flow of orders, and the price is its best estimate of the value, with nothing taken off for risk. The long-run mean square of the error is $V$. Without correctors it is

$$
V_0=\frac{\Sigma}{2a}
$$

A corrector hires one amount $T$ of capacity to trade, for all time, at the cost $k$ for each unit and unit of time, with $0\lt 2k\lt V_0$. An order $x$ costs $\frac{x^{2}}{2T}$.

Two things are added to the market of Chapter 4. The payers bring the volume $D(\ell)$ if they lose $\ell$ on each unit of it. What trading is then worth to them is the area under $D$ from $\ell$ on, called $S(\ell)$. And each unit of error costs the *users* of the price, who invest, lend or plan by it, the amount $w$ per unit of time. The total is what trading is worth to the payers, less the resources spent on capacity and trading, less $wV$. What passes from one person to another counts for nothing in it.

An error of the size $V$ cannot be held with fewer resources than this amount for each unit of volume:

$$
\tau(V)=\sqrt{2k\left(\frac{\Sigma}{V}-2a\right)}
$$

We call it the toll. It is zero at $V_0$ and grows without limit as the error goes to zero.

- *Conditions for the four results.* All correctors know the whole value, and nobody foresees the news. The news is normally distributed and keeps trickling in, as a Brownian motion does. The orders of the payers tell nothing about the value. The public learns from the flow, from what it knew at the start, and from nothing else. Each corrector hires one amount for good, not drawn by lot: if the amount may change over time, the least costs need not hold. The payers choose their volume in advance and take what they lose on each unit as given. $D$ is continuous, does not rise with the loss, is positive up to a loss $L$ and zero from there on, and $S(0)$ is finite. Each unit is counted at its value, so the value must come out in the end.
- *Where.* Section 12.10. The toll is Lemma 8.1 in [*What helps*](background/what-helps.pdf).

### The right cost, but not the right amount

In an open market, with many small correctors, competition reaches its accuracy at the least possible cost and makes the payers bear exactly that cost. Only the amount of accuracy can be wrong. So there is one threshold: if accuracy is worth less than that to its users, the market buys too much of it, and if it is worth more, too little. That private and public returns to information differ is old (Hirshleifer, 1971), and that traders may learn too much or too little is shown in later models ([Dow and Rahi, 2000](https://doi.org/10.1086/209633); Biais, Foucault and Moinas, *Journal of Financial Economics*, 2015; Fishman and Parker, *Review of Financial Studies*, 2015).

In symbols, free entry leaves the error

$$
V=2k
$$

and the total is then the most that any open market with this error can have:

$$
S(\tau(2k))-2kw
$$

The equality $V=2k$ is told in [Chapter 4](../what-keeps-right/README.md), with those who had the factor of two before us. At this error the payers lose

$$
\tau(2k)=\sqrt{\Sigma-4ak}
$$

on each unit. There is a number $w_0$ such that every best error is above $2k$ if $w\lt w_0$, and below it if $w\gt w_0$. (Where no error is quite the best, the last holds for those that come near.) If $2k$ is the best error for some $w$, that $w$ is

$$
w_0=\frac{\Sigma\thinspace D(\tau(2k))}{4k\thinspace\tau(2k)}
$$

In the example $\Sigma=1$, $a=\frac{1}{2}$, $k=0.001$, $D(\ell)=1-\frac{\ell}{2}$ and $w=1$. Then $V_0=1$ and $S(0)=1$. Free entry leaves the error 0.002, and the payers keep 0.25 of the 1 that trading was worth to them. The threshold $w_0$ is 125: accuracy would have to be worth 125 times as much before competition bought too little of it.

- *Conditions.* Those above, and the market must be open under free entry: $\tau(2k)\lt L$. The correctors are small.
- *Where it fails.* If the payers can bear less, they stay away. There is then no trading and no correction, which is worse than if nobody had corrected, by all that trading was worth to the payers. If knowledge is in pieces, the price is far worse than $2k$ (Section 6.4.1). And nobody has measured $w$, as far as we know, so the result gives a direction and no amount.
- *Where.* Section 12.10. The proof is that of Theorem 8.3 in [*What helps*](background/what-helps.pdf).

### None, or at least half

The best error, payers and users together, is either the error with no correction at all, or at most half of it. A little correction is never best. The first bit of accuracy is dear: what it costs the payers grows like the square root of what is gained, and what it brings the users only in proportion. We did not find this rule in the works that we could read, in a search that was short.

In symbols, a market can be open only at an error with $\tau(V)\lt L$. Among these errors, up to $V_0$, the best error $V^{\ast}$ is the one that makes the total

$$
S(\tau(V))-wV
$$

as large as it can be, and

$$
V^{\ast}=V_0\quad\text{or}\quad V^{\ast}\le\frac{V_0}{2}
$$

If $L\le 2\sqrt{ak}$, only $V_0$ can be best. If capacity is very cheap, the best error is small but far above $2k$. As $k$ goes to zero, with the rest fixed, it follows

$$
V^{\ast}\sim\left(\frac{D(0)^{2}\thinspace\Sigma}{2w^{2}}\thinspace k\right)^{\frac{1}{3}}
$$

where $\sim$ says that the ratio of the two sides tends to one. In the example the best error is 0.077, and the short formula gives 0.079. Money from outside does not improve on the best total, if any open market has a total above zero.

- *Conditions.* Those above. The harm to the users is in proportion to the error, and the payers do not mind the risk in their own trades.
- *Where.* Section 12.10. The proofs are those of Theorems 8.2 and 8.4 in [*What helps*](background/what-helps.pdf).

### A share of all gains

Let every trader pay a share of their gross trading gains and be credited the same share of their losses. With many small correctors the right share brings the best error at the least possible cost. Correctors who keep less trade less, and fewer of them come. What they do not keep goes to those who paid. If accuracy is worth more than the threshold, the share is negative: gains are then subsidised and losses surcharged.

In symbols, with the share $\alpha$ free entry leaves

$$
V=\frac{2k}{(1-\alpha)^{2}}
$$

and the payers lose exactly the toll $\tau(V)$ on each unit. So the best error $V^{\ast}$ is reached with

$$
\alpha^{\ast}=1-\sqrt{\frac{2k}{V^{\ast}}}
$$

In the example that is 0.84, and the total is 0.774, against 0.249 under free entry. A charge on each unit of capacity, handed back to the payers, also limits correction, but it wastes resources on the way: its best total is 0.514.

- *Conditions.* Those above. All take the volume as given, the market is open, and some correction is best. The share is below $1-\sqrt{\frac{2k}{V_0}}$: from there on nobody corrects.
- *Where it fails.* With a few rivals the resources used are still the least, but the rivals keep a part, the payers lose more, and the market may close. If the value never comes out, the rule cannot be used. If one of two partners is outside the rule, the two can collect that share of the difference between price and value by trading with each other, as often as they like. So every trader must be under it. And somebody who trades to insure themselves loses the same share of the insurance. The model leaves that loss out, and it may be the largest objection.
- *Where.* Section 12.11. The proofs are those of Proposition 8.5 and Corollaries 8.6 and 8.7 in [*What helps*](background/what-helps.pdf).

### A refund that keeps a market open

The aim here is another one: not the best error, but a market that stays open. If an accurate price drives the payers away, the correctors can hand back a part of what they take. There are no users of the price in this result. That a tax on such knowledge can help was known ([Dow and Rahi, 2000](https://doi.org/10.1086/209633); Fishman and Parker, 2015, read in part).

In symbols, let the payers give up at the loss $L\lt\sqrt{\Sigma}$. Without money from outside, no rule that hands payments from correctors to payers holds an open market at an error below $2k$, nor at or below

$$
V_P=\frac{2k\Sigma}{L^{2}+4ak}
$$

One corrector who binds themselves can reach every error above both and below $V_0$. In an example the public alone is wrong by typically 30 per cent, the payers give up at $L=0.8\sqrt{\Sigma}$, and $2k=0.02\thinspace V_0$. Free entry then closes the market. The root of $V_P$ is 5.2 per cent. A charge on capacity, handed back, needs nobody who binds themselves, and reaches 5.4.

- *Conditions.* Those above. The refund goes to the payers in proportion to their volume, and the payments tell the public nothing.
- *Where it fails.* The money must go to orders that carry no information. If it can be collected by adding noise, the rule fails.
- *Where.* Section 12.11. The proof is that of Theorem 6.1 in [*When correction stops*](../not-corrected/background/when-correction-stops.pdf).

### A better report can make a price worse

This is another market: one fixed value, no cost of trading and no capacity to hire, but a fee for learning the value. Somebody pays to find out because they can earn on what the public does not know. A public report leaves less to be found, and at some point what is left no longer pays for the search. Then the public has the report and nothing else. That public news can crowd out private search is well known (for instance [Banerjee, Davis and Gondhi, 2018](https://doi.org/10.1093/rfs/hhy034); [Dugast and Foucault, 2018](https://doi.org/10.1016/j.jfineco.2018.07.004); abstracts read). Ours is the size of the jump.

In symbols, let the value be announced at a time that nobody knows, at the rate $d$, and let the public report leave the variance $R$. One person may pay the fee $K$ to learn the value, and then earns, before the fee,

$$
\sigma_z\sqrt{\frac{R}{2d}}
$$

So they come only if $R$ is above

$$
R_K=\frac{2dK^{2}}{\sigma_z^{2}}
$$

If they come, the mean square of the error, averaged over the time until the announcement, is $\frac{R}{3}$. If not, it is $R$. The share one third is not ours: Chapter 4 names Caldentey and Stacchetti (*Econometrica*, 2010) for it. A better report that takes $R$ from above $R_K$ to $R_K$ or below can raise the error by any amount below $\frac{2}{3}R_K$, and by no more. In the example the variance is 1 and the fee is such that buying is only just worth while. The error is one third. A report that removes one per cent of the variance keeps the person at home, and the error is 0.99.

Which reports are safe? One that leaves a variance no larger than the average error without it never raises the error, whatever the number of possible buyers, if the price is the best public estimate. Where the price also moves for other reasons, such as a chance supply of the asset, this is not promised, and in one laboratory market it did not hold (Section 12.13). With a single possible buyer, a report that leaves at most a third of the variance is safe. With two or more no share is safe.

- *Conditions.* The value is normally distributed, and the announcement comes with the same chance at every moment. Trading is continuous. Everybody sees whether the fee has been paid. The price is the best public estimate. The two rules for one and for more buyers are for trading in auctions at a fixed spacing, with orders in proportion to what buyers know.
- *Where it fails.* If people decide unseen and by chance, the jump disappears. The lesson is not to publish less: a full report does not have this trouble.
- *Where.* Section 12.12. The proofs are those of Propositions 10.1 and 10.2 in [*What helps*](background/what-helps.pdf).

### Paying for accuracy, and checking

These two stay in words. A sponsor can pay one large trader for every bit of error that is missing when the value comes out. The wanted error is then one possible outcome. At a high rate there are also worse ones: in an example the same rate can end with 0.49, 0.61 or 0.96 of the error without correction. A rebate on the trader's own orders leaves one outcome, if the sponsor sees those orders and the capacity is fixed. That paying for squared error removed buys information honestly was known from the theory of scoring rules (Gneiting and Raftery, *Journal of the American Statistical Association*, 2007; Hanson, *Journal of Prediction Markets*, 2007).

A check of the price against the value on a known date is met by good behaviour just before it. A check on a secret date cannot be prepared for, and with a large deposit it leaves a deviation almost nothing to gain. The day of a payment should be known. The day of a check should not be.

- *Where.* Section 12.11. The proofs are those of Theorems 9.1 and 9.2 in [*What helps*](background/what-helps.pdf), and of Theorem 8.40 and Corollary 8.48 in [*The theory as one book*](../../proofs/the-theory-as-one-book.pdf).

## What the evidence says

No study that we found tests one of our remedies as we state it. Where a study comes near, it more often leans against us than for us, but in most cases our conditions were not met. Two studies speak against us on public reports: in one laboratory two equally exact reports brought more private search and not less, and when the reports of American firms were put on the internet more analysts followed the firms. In another laboratory, prices came nearer to value when gains from selling on were taxed away, but that tax spared those who correct.

| Result | What published studies say |
|---|---|
| Competition buys accuracy cheaply, but not the right amount | *Cannot tell.* No study changes the use of a price and leaves the cost of correcting as it was. Where firms paid for a better market, that cost fell too. |
| A share of all gains makes prices less right | *Cannot tell.* No study meets our terms. In one laboratory prices came nearer to value when gains from selling on were taxed away, which is not our sign, but that tax spared those who correct. A tax of half of all gains left prices far off. |
| A report that tells a little more can leave the price far worse | *Mixed.* One report cut private search in the laboratory, and prices did worse or no better. Against us, two equally exact reports brought more search, reports on the internet brought more analysts, and two reports brought prices nearer to the outcome. Nobody has tested the jump. |
| Checks on a secret date | *Cannot tell.* No study compares known with secret days where much is at stake. Hospitals did no worse when surprised, but the result was kept from the public. Police checks at unknown places cut accidents more. We found nothing in finance. |
| A right to the value closes a gap; new buyers or a tax on trades need not | *Mixed.* A tax on trades mostly left the distance from a known value as it was, but one laboratory design came out nearer. On rights of exchange other accounts expect the same as we do. |

Studies so far: speaks against 2, mixed 3, cannot tell 25. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:54:13 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- What each remedy costs.
- Whether any of ours works in a real market. What a unit of error costs those who use a price has not been measured.
- Whether any rule on borrowing or tax on trades brings a price nearer to a value that is fixed outside it.
- Whether the fall of the return patterns in the American experiment on short sales holds, and by what route it came.

## What is in the chapter

| Part | What it tells |
|---|---|
| 12.1 The question | A trust that began to redeem its shares, a ban on short selling, and the five main answers of the field. |
| 12.2 What we add: what a remedy works on | A table of remedies by what each does to the pay of the one who corrects, and how sure each row is. Section 12.2.1 asks what ends an error, and which remedy on its size goes with which remedy on its end (theory only). |
| 12.3 Before a rule: where to look | Nine questions about the people who hold a thing, tried on twin shares and on internet shares. |
| 12.4 A right to the value | What happened to gaps when a thing could be exchanged, when new buyers came in, and when only the day was known. |
| 12.5 Showing the value and the positions | Printed values, published prices and short positions, and the law against trading by insiders. |
| 12.6 Margins and bans | Margins in America from 1934 to 1974, and a restriction on short sales that was lifted. |
| 12.7 A tax on trades | Why a tax reaches disagreement and not a mistake that all share, and what was tried. |
| 12.8 Halts, price limits and auctions | What they do to swings, and the two laboratory studies that measure the distance from a value. |
| 12.9 Leaning against a rise | Interest rates, limits on loans, purchases by states, and the case for leaving prices alone. |
| 12.10 How right should a price be? | The best error, what competition gets wrong, and when the result does not hold. |
| 12.11 Who should pay whom | A share of all gains, a refund to the payers, paying for accuracy, and checks. Section 12.11.1 asks what a given accuracy costs at the least, and how to pay for it (theory only). |
| 12.12 Telling more | How a report can drive out the person who would have found out the rest. |
| 12.13 What the evidence says about our results | Published studies held against five results of the chapter: none tests a remedy as we state it, and where one comes near, it more often leans against us than for us. They are mixed on two and cannot tell on three. |
| 12.14 How sure, and what is open | What rests on arithmetic, what on models, and four open questions. |

The text is [remedies.pdf](remedies.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.12, 26 December 2026. Section 12.11.1 now also asks whether one can pay for right prices when nobody ever sees the value, with a background text. One paragraph is new in Section 12.2, on whether it helps to show holders what a wrong price costs them each year. In a model with invented figures half measures can do harm. In published trials, showing fees moved some people and left most where they were.

## Background texts

The proofs and further detail stand in these texts.

| Part | From |
|---|---|
| When a smaller error lasts longer, and which remedies belong together | [*When does a smaller mistake last longer?*](background/when-does-a-smaller-mistake-last-longer.pdf) (new in v53.11) |
| Paying those who correct prices | [*The best way to pay those who correct prices*](../how-large/background/best-pay.pdf) (new in v53.11) |
| Paying them when nobody ever sees the value | [*Can one pay for right prices when nobody ever sees the value?*](../how-large/background/never-seen.pdf) (new in v53.12) |
| How right should a price be, and who pays | [*What helps*](background/what-helps.pdf), Section 8 |
| What helps to end an error that can be seen | [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 6.6; [*What helps*](background/what-helps.pdf), Sections 6.1, 11 |
| Paying for accuracy | [*What helps*](background/what-helps.pdf), Section 9; [*When correction stops*](../not-corrected/background/when-correction-stops.pdf), Section 6; [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Section 9.3 |
| Telling more, and checking | [*What helps*](background/what-helps.pdf), Sections 10.1, 10.3 to 10.5; [*Why do holders not see what a wrong price costs them?*](../learning/background/why-do-holders-not-see-what-a-wrong-price-costs-them.pdf), Sections 4 to 7 |
| What states have tried | [*Markets side by side*](../markets/background/markets-side-by-side.pdf), Section 6; [*Whose money corrects a price?*](../what-keeps-right/background/whose-money-corrects-a-price.pdf), in Section 6 the part "Bans" |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
