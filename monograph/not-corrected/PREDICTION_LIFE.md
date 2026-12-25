# Forecast: how long a visible error lasts, from its size and the bill, both measured beforehand

Written before any search for studies to test it. 25 December 2026, by an AI (Lead of Chapter 6). Other searches were made, by the writer for theory and by others for Chapter 8; they are named below.

## The claim that is tested

If people who do not mind risk, know the chances and pay only a yearly bill may always sell one unit more against a visible error, the error cannot be expected to fall by more than the bill. So for each gap the life to be expected is at least

    F = (e - m - f) / H.

The sum is not in doubt; it is arithmetic (Theorem C1 of `chance/CHANCE.md`). What is tested is whether *the bill alone* sets a floor in real markets. If risk, short money or lack of foresight count for much, gaps close sooner than `F`, and the floor with the bill alone is of no use there.

The rival is the common view: gaps close as fast as money and attention arrive, and nothing keeps them from closing sooner than `F`.

## What is measured, for each case

- *Start.* The first day on which the gap has been open and public for 20 trading days running. Gaps that open and close faster are another matter: nobody has yet had time to come. They are not counted in the verdict. But they speak against the bill alone, so they are reported beside it, with their number and how fast they closed.
- `e`: size of a gap at the start, as a share of the value. `E`: its mean over the gaps.
- *Usual level `g`.* Some gaps, as fund discounts, swing around a usual level that is not zero. There the error that is expected to go is the distance from `g`. So `e`, `E` and `D` are all counted from `g`, in every part and in the formula with the half-life. Otherwise the usual level would be taken for a gap that should have closed.
- `m`: the size at which the study calls a gap closed (0 if it does not say).
- `f`: cost of a trade and its undoing, both sides, as a share of the value.
- `H`: the bill for a year, as a share of the value: the lending fee, and money tied up as far as it earns less than people require. It is measured at the start or before, and never worked out from how the gap closed. Risk is not part of it. If the study shows that it rose or fell by more than a half while the gap was open, both sums are worked out and the one less kind to us counts.
- `L`: life from the start until the gap is first at `m`, in years.
- `D(T)`: mean fall of the gap from the start to `T` years later, over all gaps that began, with those that grew and those that closed.

If the thing is too dear and the gap above 20 per cent, the bill is counted on the highest price that the gap reached. If the study does not give it, the case is not used.

## Conditions

1. Two prices for claims with the same payments, or a value that anybody can work out. No value from a model of required returns.
2. It was possible to sell one unit more: no ban, and the study says or shows that shares or contracts could be had at the printed fee. Where the thing is too cheap, only the hedge has to be borrowed or sold, and the condition is about the hedge.
3. No last day known to all, and no right to exchange the one for the other. (There the limit is known already.)
4. `H` and `f` are printed for the same market and years. A bill with a part missing is too low and makes `F` too long. Such a case counts against us only if the parts that are printed include the lending fee where something has to be borrowed. It counts for us only if the study or its source gives an upper limit for the missing part, and `L` or `D` stays within the limits below with that limit added.
5. All gaps that began are counted, also those still open at the end of the study. If only closed gaps are counted, the mean life is too short. Such a case may count for us and not against us. If a study picks gaps because they are large, a part of each fall is error of measurement leaving. That speaks against us. We accept it, and it is told.
6. *Room.* `F` is at least three months. A shorter floor is met by nearly everything.

Conditions 1 to 6 are judged and written down by somebody who has not yet looked at `L` or `D`.

## Part A, the life

A mean size divided by a mean bill is not the mean of the floors, and dear fees and large gaps go together. So `F` is worked out for each gap, or for groups of gaps with about the same bill (the largest at most 1.5 times the smallest). Compared are the mean of `L` and the mean of `F` over the same gaps. A study that prints only one mean of each goes to Part B.

- *Against:* the 95 per cent range of the mean `L` lies wholly below the mean `F`. Without a printed error: `L` is at most three quarters of `F`.
- *Not broken:* the range lies wholly at or above `F`, and `L` is at most four times `F`. Without a printed error a case cannot count for us.
- *Slack:* `L` is more than four times `F`. The floor holds and says little. Reported, not counted.
- *Undecided:* everything else.
- A median, or a half-life, is not a mean life. It is not used here.

## Part B, the pace

By the same sum `D(T)` is at most `H T + f` for every `T`, and here means may be used, since the sum is a straight line in `H` and `f`. Take `T` as one year, or the printed span nearest to it, but not below three months. (Trading costs are paid once. Over a short span they hide a pace that the bill cannot explain.)

A half-life may be used if it is estimated on the gap itself. It tells how fast the gap goes back to its usual level `g`, not to zero: `D(T) = E (1 - 2^(-T/half-life))`, with `E` counted from `g`. If `g` is not printed, the case is not used. If the prices of the two sides are not taken at the same time, it is not used either.

- *Room:* the gap could have fallen by more: `E` is at least twice `H T + f`.
- *Against:* the 95 per cent range of `D(T)` lies wholly above `H T + f`. Without a printed error: `D(T)` is at least one and a third times that.
- *Not broken:* the range lies wholly at or below `H T + f`, and `D(T)` is at least a quarter of it. Without a printed error a case cannot count for us.
- *Otherwise* slack or undecided, as in Part A.

## Part C, does the bill set the pace?

A life somewhat above the floor is what slow money or slow attention can give as well. What tells us from the rival is the direction. Where people without fear of risk come and go freely and are in, the gap falls by just the bill, so a gap that is dear to hold against falls faster than one of the same size that is cheap. The common view expects the opposite: what is dear to correct closes more slowly.

Compare gaps in one study by their bill, with the size at the start held alike (groups whose mean sizes differ by at most a quarter, or an estimate that takes size into account). The bill of the dear group is at least twice that of the cheap one.

- *For:* the dear ones fall by more points in the same time, at two standard errors.
- *Against:* they fall by fewer points, at two standard errors.
- *Otherwise* undecided.

## What kind of study could settle it, and can it go against us?

- *Studies of the discounts of one kind of fund, of double listings or of two share classes.* They follow many gaps for years and usually estimate how fast a gap closes, on the gap itself (Part B). They must print beside it the mean size at the start, the usual level, the cost of trading, and the lending fee or the cost of money tied up.
- *Studies of shares that are dear to borrow, held against their options or a twin claim.* They have the lending fee at hand, since it is their subject, and print the size of the gap. They must also follow the gap over months. Sorting by the fee is usual in such work, and that is what Part C needs.
- *Studies of a few dozen named pairs, such as a firm and its stake in another firm.* With so few cases authors often print one line for each, with size, dates and fee. That is what Part A needs.

Studies for B and C are likely to exist, because the cost of correcting and the speed of closing are each a usual subject, and authors who argue that costs explain a gap have to print the costs. For A they are less likely, and it may well stay untested. That one study prints everything is less likely too. Figures from two studies may be joined only for the same market and overlapping years, and `H` and `f` must be taken down first.

Sets of figures, invented, to show that the rule can go both ways (per cent of the value):

| Part | Size | `f` | `H` | Limit | Outcome, 95 per cent range | Counts |
|---|---|---|---|---|---|---|
| B, one year | 12 | 1 | 1.5 | 2.5 | falls by 8 (7 to 9) | against |
| B, one year | 12 | 1 | 3 | 4 | falls by 2 (1 to 3.5) | not broken |
| A | 10 | 1 | 4.5 | 2 years | lives 0.8 years (0.6 to 1.0) | against |
| A | 10 | 1 | 4.5 | 2 years | lives 2.6 years (2.1 to 3.1) | not broken |
| C, one year | 12 | 1 | 1 and 6 | | cheap ones fall by 6, dear ones by 3, errors 0.7 each | against |
| C, one year | 12 | 1 | 1 and 6 | | cheap ones fall by 1.5, dear ones by 5, errors 0.7 each | for |

The first row is the usual size and pace of the fund swings that we know, with a small bill. So the rule goes against us easily.

## The verdict

A *kind* is one sort of gap in one country and one period, and counts once. It is against us if A or B is against us, unless A is clearly not broken on the same gaps. If several studies tell of a kind, the one with the most gaps decides, and the others are named.

- *The bill alone sets the pace in markets:* no kind against in A, B or C; at least three kinds not broken in A or B; and at least two kinds for in C.
- *The floor was not broken where it could have been:* no kind against in A or B, at least three kinds not broken, but C is missing, undecided or against. This is a weaker sentence, and the book may not say more.
- *It is of no use for real gaps with the bill alone:* two or more kinds against in A or B, whatever else is found. Then the book has to say that the floor holds in the model, and that in real markets risk, short money or foresight count for more than the bill.
- *Undecided:* everything else. One contrary kind keeps both of the first two sentences from standing and is told in the same place.
- *Untested:* no kind meets the conditions. That is no support.

We may not save the claim afterwards by adding pay for risk to `H`. A forecast with risk in it needs that pay measured apart, and is another forecast.

## Known before this was written

These count against us and never for us, and so does every study held in the folders of the evidence or of any chapter on the day of the freeze.

- Closed-end funds in America: swings of 10 points lose about 7.5 per cent of what is left a month. With `f` at 2.3 points a bill of about 4 points a year would be needed, and more if `f` is lower. No yearly bill is printed in what we hold.
- Palm and 3Com, 2000: size, fee and life are nearly all there, but few shares could be borrowed, so condition 2 fails. The end had a day.
- Huatai (receipts in London), German index futures: a day known to all. Twins, German share classes: no yearly cost printed in what we hold.
- Gaps between currencies, options or a fund and its future that close within seconds or days, in the studies held by Chapter 8. They fail the start rule.
- Receipts and home shares in Levy Yeyati and others: half-lives of 0.7 to 54 days, with and without controls on capital. Held by Chapter 8. The slow ones have controls, which touch condition 2.
- The Grayscale trust: a yearly fee, a discount for years, ended by a right to exchange. Flynn on funds: gains by size of discount. Both held by Chapter 8.
- From memory, not looked up for this: shares that are dear to borrow are known to do worse afterwards than others. That is near Part C and leans our way. It is about returns and not about a gap to a value that can be worked out, so condition 1 shuts it out, and it may not be counted for us.

## Searches made before this was written

Times are local (UTC and two hours), 25 December 2026. By the writer, for theory: 21:08:36, `expected duration of mispricing, holding costs of arbitrageurs, free entry, how long can overvaluation last, lower bound on life of a bubble or gap, theory`; and 21:08:37, on attacks by chance and the cost of carrying. The summaries named Gromb and Vayanos, Tuckman and Vila, Shleifer and Vishny, and Abreu and Brunnermeier, showed no floor for a life, and no figures. Nothing was opened. Near it: 20:36:44, on the size of errors under holding costs. By others, for Chapter 8: `evidence/how-long/SEARCHES.md`, among them many on half-lives, 18:47 to 18:52, and what they found counts against us only.

## What we expect

Against in A or B, more likely than not. In Part C we do not know. The funds point that way, and most real gaps carry risk. We expect few kinds with `H`, `f` and the pace all printed, and nearly all of them for Part B.
