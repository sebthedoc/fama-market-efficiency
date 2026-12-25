# Frozen rules for the test of P1, P2 and P4

Written 25 December 2026, before any new source was opened. Changes after this point go in the last section, dated, with the reason.

## Prior exposure (the test is not blind)

Before writing this I had read CANDIDATE.md and f3-duration/UNEXPLAINED.md, which says the largest coin company had a premium near 1.03 in January 2026 and was below its coins for about seven months by June 2026. I also carry remembered knowledge of roughly when the other episodes ended. The rules below are therefore chosen to leave little room for judgement, but they are not proof against it.

## Kinds

A kind is defined by what a thing is at birth: its legal form and what it holds. A kind defined or named by its common end is excluded.

1. K1, listed companies whose announced main purpose includes holding bitcoin or another coin.
2. K2, US-listed single-country closed-end funds, window 1989 to 1990.
3. K3, US blank-cheque companies listed 2020 to 2021, premium over the trust account.
4. K4, Chinese put warrants issued in the share reform, from 2005.
5. K5, US equity carve-outs where the parent's stake in the subsidiary was worth more than the parent (window 1996 to 2000).
6. K6, US exchange-quoted trusts or notes without working redemption or creation that traded above their asset value, coin trusts first.

## Choosing members

- Use the widest list printed in a source dated before the kind's end, or a study whose stated sampling rule does not use the outcome (all funds, all issues, all carve-outs of a type in a window).
- K1: firms named as coin holders with a premium in a list or report dated no later than 30 June 2025. K2: all single-country funds in a study's sample. K3, K4: all issues in a study's sample. K5: all cases in a study's table. K6: all trusts of one sponsor that had a quoted premium.
- No member is added or dropped because of when or whether its premium ended. Members that died early, merged or never had a premium are recorded and counted as such.
- Cases picked by the press because they collapsed are recorded as anecdotes and not counted.

## Start and end

- Start: the first date a text gives for the member being of the kind with its price quoted: for K1 the announcement of the coin purpose or the first coin purchase as a listed firm (the later of listing and announcement); for K2, K3, K4, K6 the listing date; for K5 the carve-out date. Where the start of the premium itself is printed, it is recorded in a separate column.
- End: the first date a text gives on which market value was at or below the value of the assets (K1: basic market capitalisation over coin value at or below 1; diluted and enterprise value versions are recorded but not used for the date unless basic is missing, and then marked). Later recoveries do not move the end. For K4, which has no asset value for the premium beyond fundamental value near zero, end is the expiry or the last day a model-free overvaluation is reported, and the two are kept apart. For K5 end is the first day the stub is no longer negative.
- A member still above 1 at the latest date in any text is censored at that date, not given an end.
- A date known only as a month or quarter is taken at its middle and marked.

## Measures

P1. For each kind with at least five dated members: R = standard deviation of end dates divided by standard deviation of start dates, in months; also the two ranges. Holds if R is 0.5 or less. Fails if R is 0.8 or more. Otherwise undecided. If more than a quarter of members are censored, only bounds are given. A kind whose end is set by a printed expiry or distribution date cannot test P1 and is marked "not a test". Because a short window of births can follow from how members were listed, the start spread and the window of the list are reported beside R.

P2 and P4. Spearman rank correlation between the order of ends and (a) own age at the kind's first end, (b) own premium at a common reference date before the kind's first end (or the peak premium if that is all that is printed, marked), (c) own shares sold as a fraction of shares over the period before the end. Needs at least eight members with both values. The prediction (no relation) fails if the absolute value is 0.5 or more; it is called consistent if 0.3 or less, with a note that with few members this is weak support; otherwise undecided. K2 has no share selling to speak of (only rights offers and new funds): record these.

## Changes after freezing

(none to P1, P2 or P4)

## Addition of 25 December 2026: tests T1 and T2 (from ../TWO_OUTCOMES.md, sections 4 and 5)

Added after the rules above, on the lead's later instruction, and after collection had started. By then I had seen: the sample table of Lamont and Thaler; the trading dates of the 18 Chinese put warrants; that GBTC and ETHE went to a discount in February 2021; ETCG's premium and discount summary; that Metaplanet (enterprise basis, October 2025), Strategy (basic basis, November 2025) and Semler (by September 2025) had lost their premiums; rising shares of coin companies below asset value in August to November 2025; some Strategy share sale counts; and the whole of TWO_OUTCOMES.md, including its thresholds. So T1 and T2 are not blind.

Measures. x0 = premium as a part of price at the first date it is printed, 1 - 1/mNAV. f = shares sold since then as a part of shares outstanding at that date (splits removed). S = e times f, where e is the percent price effect of selling one percent of shares, taken from published estimates, never fitted here. Threshold = (1 - sqrt k)/(1 + sqrt k), k = quitting rate over (quitting rate plus early growth rate of holders), counted from holder numbers only.

T1. Holds for a case if the premium ends when S/x0 is within a factor of 2 of the threshold. Fails if the premium is still there with S/x0 of 3 or more (no k can give a threshold above 1), for every printed e that is not zero; "several times" is read as 3. A premium that ends with almost no shares sold (S/x0 under a tenth of the threshold) is recorded as ended by something else. If k cannot be counted, T1 is marked "no inputs" except for the failure rule, which needs no k.
T2. Holds if, across at least eight members, the sum S/x0 at the end varies clearly less (coefficient of variation half or less) than the yearly rate of sales. Otherwise fails or, with too few members, undecided.
Money from the sales buys coins and can feed the premium, which works against T1; a failure of T1 for coin companies is therefore read as a failure of the model without that feedback, not of every version.

## Change after freezing, 25 December 2026

K1 membership. The only list found that is dated by 30 June 2025 and names premiums (Galaxy, as of 30 June) has four firms, under the minimum of five. A Galaxy list dated 30 July 2025 was therefore also used, and both results are reported. The verdict under the rule as frozen is the one for the four-firm list. The change was made after I had seen several end dates.
