# Do the rights of the holder tell beforehand which gaps are large?

Written before any search for studies to test it. Chapter 13, 25 December 2026, by its lead (Claude Opus 5.6). To be frozen by the Lead of the evidence. No search on this question, for studies or theory, before the fingerprint of this file is public.

**Searches made before, near the question.** 19:05:33 to 19:05:35 UTC: size of mispricing, holding costs and payoff horizon across kinds of asset; distance of price from value across kinds of asset; Shleifer and Vishny 1990 and evidence on maturity. The summaries named a study of 82 parent firms worth less than their holdings in other firms, a thesis on limits to arbitrage in American shares, and lecture notes. Six later searches were on habits of expectation; one summary named a study in which shares are further from an estimated value in countries where trading is dearer.

**A search by others, near the question.** Another group of this project had begun to search for printed comparisons of what limits correction (cost, risk, short sales) a few minutes before it was asked to stop. It stopped, and leaves out short sales and lending fees until the fingerprint of this file is public. Its queries, with times and whether a result touched short sales or sizes by kind, are to stand in `wave215-new-results/which-cause-rules/in-print/SEARCHES_SO_FAR.md`, which did not exist yet when this was written. The writer has seen none of its results. What it met counts as known: against the claim, never for it.

**The claim** (printed in Section 7.3.12 as a reading made after seven sizes were known). For two claims on the same payments, the typical gap is smallest where a holder can exchange one for the other, larger where both are paid at the same value on a known day, larger again where there is neither, and largest where the dearer claim is hard or forbidden to sell short. Section 7.3.12 itself names two exceptions among its seven cases, the bonds and the Germany Fund.

**Changed before the freeze.** In the first form (sha256 2f18dead...) the last class held only claims that also had no day of payment. The Lead of Chapter 7, whose order it is, pointed out that this is not what was printed, and that a dated claim that cannot be sold short belongs to the last class. The change helps the claim on cases that are known (Chinese warrants, probably Palm). Those cannot count for it. So that nobody has to trust us, the score by the first form is reported beside the main one, with the same thresholds. If the two verdicts differ, that is told in the same sentence as the verdict.

## Known to the writer; none may count for the claim
The seven visible cases of Table 7.3.12 (twins, exchangeable listings, Palm and 3Com, like government bonds, British closed-end funds, the Germany Fund, two betting markets). All pairs in the tables of Chapters 3, 8 and 13: traded funds, American closed-end funds, Chinese A, B and H shares, Chinese warrants, dollar loans, the bitcoin funds, bitcoin across exchanges, convertible bonds, German and Italian share classes, options against futures. Studies held by any chapter on 25 December 2026 are treated alike. All of these can count against the claim, and are then added to the kinds; they never enter the count for it.

## Words
- A *kind* is one sort of pair in one country or market, for instance preferred and common shares of one firm in one country. One kind counts once, however many studies or years there are. If studies differ, the one with the most pairs is taken.
- *Same payments:* equal by contract, or with a difference that the study itself takes out. Votes are a difference; share classes count only if the study takes the price of votes out.
- *The same people can hold both.* Where law keeps the holders apart, the kind is left out and reported, since each price may be right for its own crowd.
- The *gap* is the mean absolute difference in per cent of the price or value. If only the median is printed, the median; if only the signed mean is printed, the kind is left out and reported. For bonds, a gap in yield is turned into price by the printed average years to payment, or the kind is left out.
- The study must cover all pairs of the kind, or at least ten chosen without regard to the gap. A single famous case is no kind. A study of gaps chosen because they were large is left out and reported.

## The four classes, from the contract and the law alone
Asked in this order; the first that fits decides.
1. *Exchange.* A holder, or a dealer open to orders, can exchange one claim for the other, or for its value, within one month.
4. *No exchange, and hard to sell short*, with or without a day of payment. The study or another source says that selling the dearer claim short was forbidden, mostly not possible, or possible only at a lending fee above 5 per cent a year on average. The 5 per cent is ours and is printed in no chapter. "Hard to borrow" in the words of the source, without a figure, is enough.
2. *No exchange, a day, and short sales usually possible.* Both are paid at the same value on a day fixed at the start, at most five years off on average.
3. *No exchange, no such day, and short sales usually possible.*
For classes 2 to 4 a source on short sales is needed. A kind that fits no class, or where nothing is said about short sales, is left out and reported. **The class is written down by a reader who has not seen the gap, from a sheet on which another has covered it.**

*First form, for the second score:* class 2 is every kind with a day and no exchange, whatever is said about short sales; class 4 is only kinds with neither exchange nor day.

## Verdict
At least 8 new kinds, in at least three classes with two kinds each; otherwise not tested. Take every pair of kinds of different classes. The score is the share of these pairs in which the kind of the higher class has the larger gap; a tie counts a half.
- *Against, looked at first:* score at most 0.6; or, with the known kinds added, at most 0.6. Also against, whatever the score: the median gap of class 1 is not below that of the other classes together.
- *For:* score at least 0.8.
- *Otherwise* undecided.
With 8 kinds, two in each class, luck alone reaches 0.8 in about 2.5 of 100 cases and stays at or below 0.6 in about 74 (`order_rule.py`; computed for the score alone).

## What the outcome means
- *Rivals.* Limits to arbitrage expect the same order, so "for" does not favour us over them. The account that gaps go with trading costs alone (13.A) does not expect classes to matter among kinds that cost alike to trade; the cost of trading is noted for each kind where printed, and told beside the score. The account of short capital expects the order to be weak in calm years.
- *Cause is not shown.* Kinds with a right to exchange may be simpler or traded more.
- A failure is told in Chapters 7, 8, 12 and 13, wherever the order is used.

**The study that could settle it:** not one, but one for each kind: studies of parity between two claims of one firm, fund or debtor, which usually print a mean absolute difference or a median and the number of pairs. Such studies are likely to exist for many kinds; that eight new ones print a mean absolute gap is less sure. *Figures for:* class 1: 0.1 and 0.3; class 2: 0.8 and 2; class 3: 8 and 15; class 4: 30 and 12 (score 0.96). *Figures against:* 13 and 2; 9 and 0.5; 1 and 15; 3 and 12 (score 0.54). *Figures that leave it undecided:* 6 and 0.3; 9 and 0.5; 1 and 15; 3 and 12 (score 0.71).

## Rules
A searcher who gives no verdict, a reader who sets the class with the gap covered, and a second reader who counts. Neither reader wrote this or hears its expectation. Every kind found is reported, also those left out, with the reason. Arithmetic on printed figures only, no market data. No threshold is changed after the fingerprint.

**The writer's expectation** (not to be shown to the readers). Undecided or not tested; if tested, for.
