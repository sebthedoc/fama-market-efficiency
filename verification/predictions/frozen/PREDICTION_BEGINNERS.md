# Forecast on beginners among those who pay for correction

Written 25 December 2026 by an AI (Lead of Chapter 6), from Theorem B of `BEGINNERS.md`. Second form: the first (sha256 fe9842ab) was never frozen. It said that no search on this question had been made, and that was wrong (see Searches).

## The question for a study

In a market where people come without knowledge, lose and leave, what happens when those who trade against them get better or cheaper means, or worse and dearer ones?

Our model says: each person leaves after losing about the same amount, so the loss for each beginner stays the same. The rival says: people leave after about the same time or the same number of trades, whatever they lose. Then the loss for each beginner moves as much as the loss for each unit of trade.

## What is measured

All numbers are for one group of small traders who lose on average, and compare the years after a change with the years before it.

- `a`: beginners a year (new accounts, or people who trade for the first time), after divided by before.
- `U`: loss to other traders for each unit of value traded, before fees and taxes, after divided by before.
- `W`: loss to other traders for each beginner in the same sense: the loss of the group in a year divided by the beginners in a year, after divided by before.
- `D`: value traded by the group in a year, after divided by before.

Span: the same number of years before and after, at least two each. The first year after the change is left out if the study allows it. If a study prints other spans, take the longest that keeps to this, and say so. If it prints the loss after fees only, it is not used unless the fees can be taken off from its own figures.

## Conditions

1. The change makes trading against the group cheaper or better, or dearer or worse. It does not itself change the fees or taxes that the group pays.
2. There is room for the effect: `U` is at least 1.5, or at most 2/3. With a smaller move the two answers cannot be told apart, and the case is reported and not counted.
3. Arrivals do not fall, and do not jump: `a` lies between 0.9 and 1.5.
4. At least half of the losses of the group are borne by people who quit within the span. If the study does not say, the case can count against us and not for us.

## Point 1, which decides

*`W` stays near 1 although `U` has moved.*

- For: the 95 per cent range of `W` lies wholly between 2/3 and 4/3. By condition 2 it then leaves out `U`.
- Against: the 95 per cent range of `W` leaves out 1 and either contains `U` or lies wholly outside 2/3 to 4/3.
- Undecided: everything else, such as a range that contains both 1 and `U`.
- Without a printed error, or figures from which it follows, a case cannot count for us. It counts against us if `W` is at least as far from 1 as `U`, on either side (as a ratio).

The bounds 2/3 and 4/3 are a choice made now, and not from the theorem.

## Points 2 and 3, which can only count against us

`D` is `a W / U`, so it is no separate evidence. And that trading goes on while beginners keep coming is what others would expect too. So neither can count for us.

- *Trading by the group does not vanish while beginners keep coming.* Against: `D` is below 0.1 while `a` is at least 0.9. For this, conditions 2 and 4 are not needed.
- *Where the group's trading does vanish (`D` below 0.1), beginners have stopped coming.* It is the same test seen from the other side, and is counted once.

## The verdict for the whole

An episode is one change in one market. It counts once, however many studies tell of it. If they differ, the one with the longest span decides, and the others are named.

- It stands if at least two episodes are for it and none is against.
- It falls if two or more are against, whatever is for it.
- Everything else is undecided. One contrary episode is enough to keep it from standing, and is told in the same place as the others.
- No episode that meets the conditions: untested. That is not support.

## What does not count

A ban on trading by the group; a change in its fees or taxes at the same time; numbers of accounts without losses; years in which prices rose so much that `a` is above 1.5.

## Known before this was written

These count against us and never for us, and so does every study named in the folder of the evidence at the time of the freeze, and any other paper on the same traders and years:

- Barber, Lee, Liu, Odean and Zhang (draft of 2017) and the article of 2014 on the same day traders of Taiwan, 1992 to 2006. The group lost in each year, most quit, others came, the share of trading stayed at about 20 per cent from 1995 to 2006, nearly three quarters of the day trading came from people with a record of losses. The theorem was made after we knew the first of these. By the last figure condition 4 may well fail there.
- From the folder of the evidence, seen there and not opened by the writer: Foucault, Sraer and Thesmar 2011 (France, trading made dearer for small traders themselves, so condition 1 fails); Gong, Pan and Shi 2017 (new investors in a warrant); Gao and others 2024 (new investors in China); searches there on the tax cut for day traders in Taiwan in 2017 and on the larger contracts for options in Korea.
- Models: Gerotto, Pellizzari and Tolotti 2025; Lubensky and Smith; Mahani and Bernhardt 2007.

## Searches made before this was written

Times are local (UTC and two hours), 25 December 2026.

- 20:32:06, by the writer, web, for theory, near the question: `model noise traders turnover new entrants replace losing traders attrition sustain informed trading profits market does not break down day traders entry`. The summary showed the model of Gerotto and others (learning alone drives noise traders out, a small rate of replacement keeps many), that of Lubensky (young cohorts look like noise traders), and general remarks on whether noise traders survive. No figure on losses, arrivals or trading in a real market was shown. Nothing was opened.
- Two short searches for theory by the strict reader of `BEGINNERS.md`, before 20:46, told in `r207-first-readings/beginners1/READING.md`. That reader also opened the draft on Taiwan. The findings known to the writer are those in that report.
- By others, for other questions: the logs `evidence/*/SEARCHES.md`.
- The writer's other searches were about people who follow the price and those who trade against them: 20:09:42, 20:09:43 (two), 20:09:54, 20:11:33, 20:11:34 (flows into funds after gains and losses), 20:16:35 and 20:36:44. None was about small traders who lose and leave.

No search for figures on this question has been made by the writer.

## What we expect

Point 1: for, a little better than even, where a case meets the conditions. People differ in what they can lose. We expect few such cases, and perhaps none.
