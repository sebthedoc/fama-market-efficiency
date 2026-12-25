# 11. Learning

Do errors get smaller over time, and do the same ones return?

How settled is the answer? *Disputed.* In the United States, published trading rules earn less after publication; elsewhere this is disputed. Whether large errors become rarer over time is not known. Ours: a simple model without correctors, in which the error does not die out as long as new mistaken money arrives.

Text: Written.

## The question

A research paper reports a rule for choosing shares, for example to buy those that have risen over the past year and to sell those that have fallen. It is published, and anybody can follow it. For 97 such rules in the United States the gain was 58 per cent lower after publication ([McLean and Pontiff, 2016](https://doi.org/10.1111/jofi.12365); we read the abstract and a draft). Is this a market that learns? A gain that everybody can see ought to be taken. Yet part of the fall shows before the paper is published, and much of the gain stays.

An error is the distance of a price from its value, where the value is what stated information leads one to expect of the later payments, discounted for time and for risk. The chapter asks whether the errors of prices get smaller over time, and whether the same ones return. If markets learnt from their errors, the other chapters would describe a passing state.

## The short answer

Learning can mean four things that are measured in markets, and one can happen without the others. The mistaken lose their money (the field calls this *market selection*). People change what they do. Known rules stop paying (the *decay* of an *anomaly*). Prices come to say more about what things will pay (*price informativeness*). Selection works only on conditions, and slowly. People often take luck for skill. Published rules in the United States keep part of their gain. Prices have become quicker at short horizons, and years ahead they seem to say more about large firms, by most but not all measures. The evidence on whether markets learn about bubbles at all is weak or disputed. No study of a real market that we read measures the distance between price and value in a bubble.

What we bring is little. One thing is a way of reading these findings, and no result: learning needs evidence, and evidence comes at very different speeds. The studies lean against it where it can be tested best. Beside it stand two statements about markets with no correctors (people who trade against an error), in which the price is an average of opinions. However money moves between investors, the price stays within the range of what is believed. And in a simple model in which new mistaken money keeps arriving, mistakes are drawn anew in each period and every position is closed at the public value after one period, an error of a settled size stays, up in one period and down in another.

## What research has found

- *Selection works on conditions.* If a bet can be placed on each thing that might happen, the economy stays within bounds and all are equally patient, traders with correct beliefs come to dominate ([Blume and Easley, 2006](https://doi.org/10.1111/j.1468-0262.2006.00691.x), read in part as a working paper). With other conditions the mistaken can last.
- *It is slow.* In one calibrated model somebody who believes the reward for risk to be one and a half times what it is needs about 400 years to lose half of their share, and with three times about 25 ([Yan, 2008](https://doi.org/10.1287/mnsc.1080.0911), read as a working paper).
- *Losers stop more often, and many stay.* In Taiwan about three quarters of the volume of day trading came from people with a history of losses (Barber and others, *Review of Asset Pricing Studies*, 2020; we read a draft and the abstract).
- *People react to luck.* In India shares in new issues are handed out by lottery. Winners whose shares rose traded their other shares more ([Anagol and others, 2021](https://doi.org/10.1016/j.jfineco.2021.02.003), read as a draft).
- *Bubbles shrink with experience, and newcomers matter.* In the laboratory they are smaller when the same people play again ([Smith, Suchanek and Williams, 1988](https://doi.org/10.2307/1911361), abstract). Where newcomers kept replacing a third or two thirds of the players, bubbles still became smaller, but more slowly ([Xie and Zhang, 2016](https://doi.org/10.1002/soej.12120), abstract). In another study a single late entry did little harm ([Dufwenberg and others, 2005](https://doi.org/10.1257/000282805775014362), read as a working paper).
- *Known rules fade in the United States, and abroad this is disputed.* In a study of 39 markets only the United States declines reliably ([Jacobs and Müller, 2020](https://doi.org/10.1016/j.jfineco.2019.06.004), read as a draft).
- *Prices say more about some firms.* For the 500 large firms of an American index prices came to foretell earnings three and five years ahead better between 1960 and 2010. Most of the rise came before 1990, and for other firms the prices appear to say less than before ([Bai, Philippon and Savov, 2016](https://doi.org/10.1016/j.jfineco.2016.08.005)). With net profit in place of operating earnings the rise is smaller and not statistically clear, and a later study does not find the rise at three years clear.

Much speaks against calling the fall of a rule learning. Rules that were mined from accounting ratios also lost about half, and unless somebody else had found them, nobody had read about them (Chen, Lopez-Lira and Zimmermann, preprint, 2025). A gain may also have been pay for risk, and then there was no error to remove. And a price that people were right to pay on its day can later be seen to have been too high, if they had to learn how fast a firm would grow (Pástor and Veronesi, *Journal of Financial Economics*, 2006, read as a draft). That is no error.

## What we bring

The first point is a reading. The next two are results in simple models, and no human referee has examined their proofs. The last is computed from published tables. Only the two results in the middle have formulas.

### Evidence and its speed

A rule that can be tried on many shares every month gives evidence much faster than a shared mistake about a whole industry, which is tried once, over a decade. The next time the industry is another and many of the people are new. So markets seem to us to learn rules, and to learn a way of erring more slowly or not at all. Even so, twenty years are slow evidence for a single rule, and a clearer picture comes only from many rules together. Evidence is needed and is not enough: some rules went on earning for decades. The thought is near to what is called Samuelson's dictum, that markets are better at the price of one share against another than at the level of them all. This is a reading of the works in the chapter and no theorem (Section 11.9.4). The studies lean against this where it can be tested best. Among published rules the part of its gain that a rule loses hardly depends on how strong the evidence was. Neither of the two studies that say so is a clean test, since the cost of trading was not held fixed, and luck in the old data can hide such learning. And in laboratory markets with no known last day bubbles did not go away, although the same people played the same game three times. So we offer it as a question and not as the explanation (Section 11.10).

### Moving money cannot create an opinion

Suppose that all investors value a share between 10 and 40 per cent too high. However much money moves from the worst of them to the best, the price ends no closer to the value than 10 per cent above it. It holds only if nobody buys merely to sell again to somebody more hopeful, and the evidence on it is mixed. This is plain and adds little to the works on selection.

In symbols, let $v$ be the value that the public information gives, and let $p_t$ be the price at the time $t$. Let $L$ be the lowest and $U$ the highest of the values that investors hold to be right. If these opinions stay as they are, then at every time

$$
\lvert p_t-v\rvert\ge\max(L-v,\enspace v-U,\enspace 0)
$$

in whatever way the money moves among them. In the example $v=100$, $L=110$ and $U=140$, so the price is never less than 10 above the value. If opinions change, the same holds at each time with the lowest and the highest opinion of that time.

- *Conditions.* The price is an average of the opinions held, with weights that are not below zero and add up to one. For several shares at once the range from $L$ to $U$ becomes the set of all averages of the opinions.
- *Where it fails.* Where people also learn from prices, a market can know more than its best member ([Dindo and Massari, 2020](https://doi.org/10.3982/TE3924); not read for this chapter). And if $v$ lies between $L$ and $U$ the limit is zero and says nothing.
- *Where.* Section 11.9.1. The proof is Proposition 9.1 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### With new money the error does not go away

Let new mistaken money arrive each year, let the mistaken lose what their own error costs them, and let each unit of their money that is left over move the price equally. Then their money settles where the losses equal the intake. The error grows with the square root of the intake: to halve it, the intake must fall to a quarter. The number of people does not count, nor how alike they are, as long as no limit on the mistaken money that the crowd can hold binds first.

In symbols, let $A_t$ be the mistaken money in the year $t$, and let $I$ be the new mistaken money that arrives in a year. A person's mistake about the value is typically of the size $\sigma$, any two mistakes have the correlation $\rho$, and $H$ is the sum of the squares of the shares that people have in the money. Each unit of mistaken demand moves the price by $\lambda$. If the loss of each year is put at its mean, then

$$
A_{t+1}=A_t+I-\lambda\sigma^{2}qA_t^{2}
$$

$$
q=(1-\rho)H+\rho
$$

The last part of the first line is what the mistaken lose. If $I\gt 0$ and $\lambda\sigma^{2}qI\lt 1$, there is a steady amount of mistaken money, to which $A_t$ returns from nearby:

$$
\bar{A}=\sqrt{\frac{I}{\lambda\sigma^{2}q}}
$$

At this amount the average gap between price and value is

$$
\sqrt{\frac{2\lambda I}{\pi}}
$$

Neither $\sigma$ nor $\rho$ nor $H$ is left in it. The more alike people are, the faster they lose, and the less of their money is there at any time. An example: each million moves the price by 0.1 per cent, so $\lambda=0.001$, and 16 million arrive each year. The average gap is then 10 per cent, and with 4 million a year it is 5. If nothing arrives, the gap falls to zero in time, as long as the mistaken do not lose more than all they have in the first year.

Settling can take decades: in one example, about 21 years to get two thirds of the way. That is for the intake of 16 million, mistakes of typically 30 per cent, all people erring alike, and a start without any mistaken money.

- *Conditions.* There are no correctors. The mistakes are normally distributed with mean zero and drawn anew each year, always with the same $\sigma$, $\rho$ and $H$. Every position is closed at the value $v$ after one year. The money that people expose to their mistake is given, and their demand grows in proportion to the mistake.
- *Where it fails.* The sum follows average losses. It covers no lasting mistake in one direction. It does not follow who gains what the mistaken lose, so it cannot say whether correctors would grow and remove the error. No study that we found tests it. In a simulation with chance in the losses the average gap was within half a per cent of the formula, as long as people were not very alike and $\lambda\sigma^{2}qI$ was small. If all share one mistake and that number is 0.04, the gap is about 5 per cent below the formula.
- *Where.* Section 11.9.2. The proof is Proposition 9.2 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### How long eleven known rules went on earning

This is computed and no theorem. We computed from published tables how much of its first gain each kept in the twenty years after it became known, or as many as have passed, before costs. The shares run from 14 to 218 per cent, with errors so large that only the two ends of the order mean anything, and even they are a hint. We chose the rules, and they are no sample. This is Section 11.7.4.

## What the evidence says

The chapter's own reading, that markets learn rules faster because evidence on them comes faster, does badly: the part of its gain that a known rule loses hardly depends on how strong the evidence was. That money can only move prices within the range of opinions is arithmetic, but in several markets people paid more than an asset could ever pay. For the size of the error that newcomers keep up, and for losers who stay away, we found no real test.

| Result | What published studies say |
|---|---|
| Moving money cannot create an opinion | *Mixed.* The arithmetic is not touched, but its condition often fails: in a real market and in the laboratory people paid more than an asset could ever pay. Where traders were asked for their opinions, the opinions rose with the price. |
| New mistaken money sets the size of the error | *Cannot tell.* We found no study that sets a steady inflow of mistaken money against the size of the error. Two studies that touch the idea do not follow it neatly: more newcomers did not always mean more error. |
| Losers who learn to stay away can make a price worse | *Cannot tell.* We found no study that lets the uninformed leave step by step and measures the error at each step. So the jump is neither seen nor ruled out. The nearest studies disagree. |
| Rules are learnt faster than ways of erring (a reading, no result) | *Speaks against.* How much of its gain a published rule loses has little to do with how strong the evidence was. In the laboratory practice did not always help, and a changed game brought the bubble back, perhaps because the new conditions make bubbles whoever plays. |

Studies so far: speaks against 5, mixed 2, cannot tell 32. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:54:13 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- How fast those who remember the last bubble are replaced.
- How much of a known rule will survive, said when it is published.
- Whether great errors return because people forget, or because the conditions return.
- Whether the intake of new mistaken money can be measured in one market.
- Whether correctors would take the newcomers' money, and with it the error.

## What is in the chapter

| Part | What it tells |
|---|---|
| 11.1 A rule that everybody can read | What a published rule keeps, and what the chapter adds. |
| 11.2 Do markets become more efficient? | Four meanings of learning and a fifth, the main answers, and what the chapter finds. |
| 11.3 Do the mistaken lose their money? | The conditions under which selection works, and how slow it is. |
| 11.4 Do they leave, and who comes? | Losers who stop and losers who stay, and newcomers without the lesson. |
| 11.5 Do people learn from their own results? | Lotteries, new issues and private investors. |
| 11.6 Do bubbles go when people have seen one? | Laboratory markets, and whether the same errors come back. |
| 11.7 Do known rules stop paying? | What published rules keep, five explanations of the fall, and how long some went on earning. |
| 11.8 Do prices say more? | Seven studies of how much and how quickly prices tell, and why they can differ. |
| 11.9 What we add | Two statements about markets with no correctors, and our reading. |
| 11.10 What the evidence says about our results | Published studies held against three results and a reading of ours: they speak against the reading that rules are learnt faster than ways of erring, are mixed on one result and cannot tell on two. |
| 11.11 How firm, and what is open | Which findings are firm, which are weak or disputed, and four open questions. |

The text is [learning.pdf](learning.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.0, 25 December 2026. It now holds its results against published studies, for and against, in a new Section 11.10. The studies speak against one, are mixed on one and cannot tell on two.

## Background texts

The proofs and further detail stand in these older texts.

| Part | Read |
|---|---|
| The question, what others have found, and what our account says | [*Do markets learn?*](background/do-markets-learn.pdf), Sections 1 to 4, 5.1, 5.4 and 5.5, 6.2, 7 and 8, 9.1, 9.3 and 9.4 |
| Do known patterns fade: more evidence | [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 6; [*Who wins, and what can be seen from outside*](../who-pays/background/who-wins.pdf), in Section 8 the part "What happens to a rule that pays"; [*Results kept from the workshop*](../../findings/from-the-works/results-kept-from-the-workshop.pdf), Section 16.6; [*What trading does to a price*](../going-wrong/background/what-trading-does-to-a-price.pdf), Section 5.2 |
| Do the mistaken disappear: what we add | [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), Section 6.3; [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Section 9 |
| Where it stands | [*Absurd prices*](../going-wrong/background/absurd-prices.pdf), in Section 6 the part "How firm" |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
