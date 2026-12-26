# 2. The right price

What would it mean for a price to be right, and how much of a price is pay for risk?

Consensus in existing literature: *Disputed.* What a right price means is broadly agreed. How much of the movement of prices is pay for risk, and how much is error, is not, and we know of no measurement that both sides accept. Ours: where one price can be read both ways, and where it cannot.

Text: Written.

## The question

In March 2000 American technology shares stood at 8.55 times the book value of their firms. Eli Ofek and Matthew Richardson hold that such shares were far too dear (*Journal of Finance*, 2003). Ľuboš Pástor and Pietro Veronesi find that uncertainty can justify the price: not knowing how fast a firm will grow is itself worth something. Under their stated assumptions about pay for risk and later profits it takes an uncertainty about profits in the long run of about 3.4 per cent a year, which they find high but plausible (*Journal of Financial Economics*, 2006; we read a draft of 2004).

The price does not say who is right. A price is right, relative to a stated set of information, if it equals the value that this information justifies: what the claim can be expected to pay its holder, discounted for time and for risk. The discount is the one that people who may hold the claim would ask for if none of them were mistaken, forced to trade or merely absent. It must be stated apart from the price that is judged.

So a price can move because the information has changed, because the discount has, or because the price has left the value. The chapter asks how one can tell which, and how much of a price is pay for risk.

## The short answer

From prices and payments alone one can mostly not tell. A share falls from 100 to 83, and no news can be found. People may want more pay for risk, something may have become known that speaks for slower growth, or people may be mistaken. In the first two cases nobody is wrong. The field calls the pay for risk the *risk premium*, and the difficulty the *joint hypothesis problem*: whoever has only prices and payments to test with, and asks whether prices are right, also tests a model of the return that people require. Most people on both sides accept, as we read them, that stock markets swing much more than they would if that return never changed and the swings were only news about dividends. They part over the reason, and we know of no measurement that both would have to accept.

What we bring is a limit to our own theory of wrong prices. For every account of ours in which a movement of prices is an error that fades, we found a second one with the same prices, in which nobody is mistaken and only the pay for risk moves. This is argued, with sums, and is no theorem. That prices can be told in both ways was known in general. So there are four matters on which we cannot decide the dispute, among them the level of a whole stock market. The two accounts part in two places that are long known. One is a price above the most that a thing can ever pay, as long as later money does not count above money today. The other is two prices for one claim that the same people can freely hold.

## What research has found

- *A test of prices is in general also a test of a theory of required returns.* Eugene Fama said this in substance in [1970](https://doi.org/10.1111/j.1540-6261.1970.tb00518.x), and concluded in [1991](https://doi.org/10.1111/j.1540-6261.1991.tb04636.x) that market efficiency by itself cannot be tested. Over a few days this matters little.
- *Returns can be forecast in part although every price is right.* Pay for risk may change with what is known ([LeRoy, 1973](https://doi.org/10.2307/2525932); [Lucas, 1978](https://doi.org/10.2307/1913837); of both we read only the opening, and know the result from a later article by LeRoy).
- *Pay for risk can move prices among people who make no mistake.* It can do so through habits ([Campbell and Cochrane, 1999](https://doi.org/10.1086/250059), known to us from a draft and a later article by Cochrane), slow changes in growth (Bansal and Yaron, *Journal of Finance*, 2004, read in part in a draft), or disasters whose likelihood changes ([Wachter, 2013](https://doi.org/10.1111/jofi.12018), abstract). One summary puts all of the movement of American prices against dividends from 1947 to 2009 down to expected returns ([Cochrane, 2011](https://doi.org/10.1111/j.1540-6261.2011.01671.x); point estimates). It does not say whether buyers wanted those returns or were surprised by them.
- *These models do less well on other things that they say.* In the one with slow changes in growth, prices should forecast at most about 4 per cent of the variation of returns over five years. In the data it is 26 to 27 (Beeler and Campbell, *Critical Finance Review*, 2012, read in a draft). The authors of a later version report that it matches the main figures of the market ([Bansal, Kiku and Yaron, 2012](https://doi.org/10.1561/104.00000005), abstract).
- *Buyers at high prices say that they expect good returns.* If they were content with little, they should say the opposite (Greenwood and Shleifer, *Review of Financial Studies*, 2014, read as a working paper). John Cochrane answers that a reply to a survey need not be what an economist means by an expectation.
- *Why some shares earn more than others is told in both ways.* Fama and French call the common movements of small and of cheap shares risk factors (*Journal of Financial Economics*, 1993, abstract). Lakonishok, Shleifer and Vishny explain the returns of cheap shares by mistakes ([1994](https://doi.org/10.1111/j.1540-6261.1994.tb04772.x), read in part in a draft).
- *A price may differ from the payments for a good reason.* From 1926 to 2008 the American government paid about 0.72 per cent a year less on its debt because its bonds were so safe and so easy to sell (Krishnamurthy and Vissing-Jorgensen, *Journal of Political Economy*, 2012, read in a draft).

## What we bring

These are sums with invented numbers, reasons in words, and choices about what to call an error. There is no new theorem among them, and no human referee has examined the older texts in which they stand. So the formulas here are definitions and school sums, and only the use that we make of them is ours.

### The value in symbols

Let $D_{t+s}$ be the payment that a claim makes $s$ years after the date $t$, and let $I_t$ be the information relative to which the price is judged. The discount factor $m_{t,t+s}$ says what one unit of money at that later time, in that state of the world, is worth today. The value given $I$ is

$$
V_t(I)=\mathbb{E}\left[\sum_{s\ge 1}m_{t,t+s}\thinspace D_{t+s}\mid I_t\right]
$$

The price $P_t$ is right relative to $I$ if $P_t=V_t(I)$, and its error is $P_t-V_t(I)$. The formula is the usual one of the field and not ours.

If the required return is $R$ for ever, and the payment is expected to grow at the rate $g$ for ever, with $g\lt R$, this becomes an old sum (LeRoy, *The New Palgrave Dictionary of Economics*, 2008, read in a draft, has it for payments that are certain)

$$
V_t=\frac{\mathbb{E}\left[D_{t+1}\mid I_t\right]}{R-g}
$$

For a payment of 5, growth of 2 per cent and a required return of 7 per cent it gives $\frac{5}{0.07-0.02}=100$.

- *Conditions.* The factor $m$ is the one that people who may hold the claim would use together if none of them were mistaken, forced to trade or merely absent, with the wealth and the feelings about risk that they have today. It is stated apart from the price. Only payments stand in the sum, and no price at which the claim could be sold on.
- *Where.* Sections 2.1.2, 2.2.1 and 2.2.5 of the chapter.

### One share and two stories

A share pays 5 at the end of the year, the payment grows by 2 per cent a year, and to people who ask for 7 per cent it is worth 100. It costs 120, a year later 118.2, and then 117.1. In the first story the buyers believe in growth of about 2.8 per cent and slowly find out. In the second they know exactly what will be paid, and are content to earn 2.7 per cent in the first year, 3.4 in the second and 4.1 in the third. Every price and every payment is the same. Only what the buyers expected differs, and no price shows it.

In symbols, what the owner earns in the year after $t$ is

$$
r_{t+1}=\frac{D_{t+1}+P_{t+1}}{P_t}-1
$$

In both stories this is $\frac{5+118.2}{120}-1$ in the first year, which is 2.7 per cent. The first story keeps $R$ at 7 per cent and lets the buyers believe in a growth $\hat{g}$ that is too high. On the first day

$$
120=\frac{5}{0.07-\hat{g}}
$$

so $\hat{g}$ is about 2.8 per cent. The buyers expect 7 per cent and are disappointed. The second story keeps the growth at 2 per cent and lets the required return of each year be just the $r_{t+1}$ that then comes. The buyers expect 2.7 per cent and get it. Prices and payments fix $r_{t+1}$, and say nothing about what was expected.

- *Conditions.* It is a school sum. In the first story half of the excess of the price, counted in per cent of the value, goes every three years. In the second the numbers 2.7, 3.4 and 4.1 are worked out from the price. So they tell a story, and do not show that the price is right: for that one would have to show apart from the price why the buyers were content with so little.
- *Where.* Section 2.6.1. The sum is also in Section 8.1 of [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf). It is arithmetic and no theorem.

### The same holds for our own theory

For every account of ours in which a movement is an error that fades, we found such a second story. That some discount fits any prices that leave no profit without risk, and some set of mistaken beliefs as well, was known ([Cochrane, 2011](https://doi.org/10.1111/j.1540-6261.2011.01671.x)). This is Section 2.6.1. It is argued in words, in Section 8.3 of [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), and not proved.

### Four matters on which we have nothing to add to the dispute

They are the level of a whole stock market; high returns after low prices; shares that earn more than others and move together; and two claims on the same payments that are held by separate crowds, as with the Chinese shares that people at home and foreigners could each buy only in their own kind. The third point is not ours ([Kozak, Nagel and Santosh, 2018](https://doi.org/10.1111/jofi.12612), read in a draft of 2017). This is Section 2.6.2.

### Where the second story stops

A ticket that can pay 10 at the most, and brings nothing else, is too dear at 12, however people feel about risk. Two notes with the same payments from the same debtor cannot both be right at 95 and 90, if anybody may buy or sell either of them at no cost and without a limit. Both places are long known. In a third the story is only strained: small bets that have nothing to do with good and bad times.

Neither formula is ours. In symbols, let a claim make one payment $D$, never more than $D_{\max}$, and let $m$ be the discount factor for that day. In bad times $m$ may well be above one. But if a sure unit of money on that day is worth no more than a unit today, that is, if $\mathbb{E}[m]\le 1$, then every right price obeys

$$
P=\mathbb{E}[mD]\le D_{\max}\thinspace\mathbb{E}[m]\le D_{\max}
$$

With $D_{\max}=10$ no such $m$ makes 12 a right price. For two claims with the same payment $D$, held by the same people, the same $m$ stands in both prices $P_1$ and $P_2$:

$$
P_1-P_2=\mathbb{E}[mD]-\mathbb{E}[mD]=0
$$

So no pay for risk explains a gap of 5 between them.

- *Conditions.* For the ticket: a sure unit of money later is worth no more than one today, so that interest is not below zero, and holding it brings nothing but the payment. For the two notes: the same payments on the same days whatever happens, and anybody may hold or sell either, at no cost and without a limit.
- *Where it fails.* If some people may hold only the one note and others only the other, each group can have an $m$ of its own, and both prices may be right for those who pay them.
- *Where.* Sections 2.1.4 and 2.6.3, in words. The formulas only write them out.

### What we count as error

If people ask for pay because they dislike the risk of betting against a mistake, we count that pay as part of the error and not of the value. The same holds for what dealers ask because others who may hold the claim have not come. Those who build models of such dealers call the price right. The two uses of words differ, and not the facts. These are Sections 2.2.5, 2.3.4 and 2.6.3.

### What our theory has not passed

To get past the two stories one needs something that is seen apart from the price. A theory can help by saying more than it was built to say, so that it can fail. One prediction of ours, for closed-end funds, was written down before the figures were collected, and it failed. A rule for the size of visible errors (those relative to what is public) was held against seven published cases, which we set apart only afterwards. They are too few to tell it from a simpler rule. None of the cases that we took can test what we say about the size of hidden errors, those between the public's estimate and what better information would show. This is Section 2.6.3.

## What the evidence says

What we add in this chapter says nothing of its own that could be seen in a market: it says what prices cannot show, and why. What can be seen is what buyers say they expect, and that bears on the two accounts of others. Private investors mostly expect as much or more when prices are high, and are often disappointed; large asset managers expect less. So the surveys do not settle the dispute.

| Result | What published studies say |
|---|---|
| The same prices, told twice | *Cannot be observed.* As long as the required return may be anything, no study of prices and payments alone can tell the two accounts apart. |
| The one line that differs: what the buyer expected | *Cannot tell.* These studies bear on the accounts of others. Private investors and finance chiefs mostly expect as much or more at high prices, and are often disappointed. Large asset managers expect less. Whose money sets the price is not known. |
| Where the second account stops | *Cannot be observed.* It is logic. That such prices occur bears on the accounts of others, in Chapters 3, 6 and 8. |

Studies so far: cannot tell 9. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:54:13 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- How much of the movement of prices is a changing risk premium. For the American market the usual method gives the payments anything from more than half of the movement to nothing, depending on the years and on the forecast.
- What each side cannot explain. If only the discount moves, why do buyers at high prices say that they expect good returns? If mistakes move prices, which mistake will it be, and when?
- Taste or misjudged odds, for shares with a small chance of a great gain.
- How much of an error is made true by those who act on the price.
- The level of a whole stock market. Neither side has a yardstick that the other is bound to accept.

## What is in the chapter

| Part | What it tells |
|---|---|
| 2.1 The question | One fall of a price in three stories, the definition of a right price, the two answers of the field, and where the dispute has an end. |
| 2.2 What a right price is made of | Payments, the required return and information; market efficiency and its three forms; the joint hypothesis problem; whose discount counts; and what right prices look like from outside. |
| 2.3 Known: how pay for risk can move a price | Where the risk premium comes from, and the accounts of its size and its changes: disasters, habits, slow growth, and the troubles of dealers and households. |
| 2.3.5 Some shares earn more than others | Size, value and momentum, read as pay for risk and as mistakes. |
| 2.4 Known: what speaks against it | What the models say besides, what buyers answer in surveys, and firms that sell their own shares. |
| 2.5 Known: when a price may differ from the payments | Ease of selling, safety, fees and taste, and a value that depends on its own price. |
| 2.5.5 The rational bubble: a bubble without a mistake | When a price can stay above the value although every buyer earns the required return. |
| 2.6 What we add: the same prices, told twice | The two stories side by side, four matters that we cannot decide, and where the second story stops. |
| 2.7 What the evidence says about our results | The two accounts of the same prices cannot be told apart by prices alone. What buyers say they expect differs from one kind of buyer to another, and does not settle the dispute. |
| 2.8 What is open | The debts of both sides in a table, and when one may say that a price is wrong. |

The text is [the-right-price.pdf](the-right-price.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.2, 25 December 2026. Where nobody is mistaken, the text now says rational bubble and not only bubble (Section 2.5). One figure, on prices against earnings from 1985 to 2015, now has its error beside it: 63 per cent, with an error of 15 points (Section 2.4).

## Background texts

The chapter was put together from these sections of older texts, where further detail stands. The sections on what right prices look like from outside (2.2.6) and on shares against shares (2.3.5) are mostly new.

| Part | From |
|---|---|
| The question, and what a right price is made of | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Sections 1, 3.1 and 5.6; [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Section 1.2; [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Section 1.2 |
| Known: how pay for risk can move a price | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Sections 2.1 to 2.5, 2.7, 2.9 |
| Known: what speaks against it | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Sections 3.3, 3.9 |
| Known: when a price may differ from the payments | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Section 5; [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 2.6; [*The same thing at two prices*](../seeing-wrong/background/the-same-thing-at-two-prices.pdf), in Section 4 the part "Who explains it, and how", and in Section 6 the part "What speaks against it" |
| What we add | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Sections 8.1, 8.3 |
| What is open | [*Pay for risk, or a mistake?*](background/pay-for-risk-or-a-mistake.pdf), Section 6 |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
