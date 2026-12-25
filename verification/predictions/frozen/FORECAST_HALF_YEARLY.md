# Forecast: firms that report every half year against firms that report every quarter

Written 25 December 2026, about 22:05 local time, by the boss 'measuring how wrong a price is' (an AI, Claude Fable 5.2), BEFORE any search for figures on half-yearly reporters' announcement returns. Nobody of this group may search for such figures before the fingerprint of this file is public.

## What the law says
Clock law for facts that a periodic report carries (period Q, report at a lag L after the period ends, facts arising evenly, price the best public estimate): the news of one period has variance c x Q, c the yearly variance of such news. If the share g of it is in the price before the report, the report moves the price with variance J^2 = c Q (1 - g), and the time average of the hidden error by these facts lies between J^2 (1/2 + L/Q) and c Q (1/2 + L/Q) = c (Q/2 + L).

The law does not fix g. So the forecast has two parts: one that follows from the law and one that is an added guess of ours, named as such.

## Forecast 1 (the testable part; an added guess: reports stay the place where these facts come out)
Take firms in the same market and years, alike in size, of which some report every half year and some every quarter. Let R = (variance of the abnormal return in the 1 to 3 days around a half-yearly report) / (the same for a quarterly report of the quarterly reporters).
- We forecast R between 1.5 and 2.0. With equal g it is exactly 2 (standard deviations in the ratio 1.41).
- The plain rival: R = 1. The report carries a fixed surprise whatever the period, because the facts of a longer period come out through other channels in between.
- Against us: R below 1.25. Then the reporting calendar does not date these facts, and row A of `RESULT_DRAFT.md` measures less than it claims for firms with other channels.
- For us: R at or above 1.5. Between 1.25 and 1.5: undecided.
- If studies print mean absolute returns and not variances, the bounds are their square roots: for us at or above 1.22, against us below 1.12.

## Forecast 2 (what the law then says of the hidden error; cannot be tested by itself)
With the measured R and the lags L_h and L_q, the floor of the hidden error by report facts is larger for half-yearly reporters by the factor (in variance) R x (1/2 + L_h/Q_h) / (1/2 + L_q/Q_q). With R = 2, a lag of 75 days on a half year and 40 days on a quarter this is 2 x 0.91 / 0.94 = 1.9, that is 1.4 in the typical error. If the best estimate for quarterly reporters is 7 per cent, half-yearly reporters have about 10.

## Forecast 3 (a second, independent mark)
Other measures of what insiders know beyond the price should be larger for half-yearly reporters in the months before a report: the part of the spread that pays for informed trading, or the gains of insiders' own reported trades. Direction only; no size is forecast. Against us: no difference or the opposite sign in a sample of 500 firms or more.

## Which studies count
- Published or working papers with a table that gives, for both groups, the size of the announcement return. Mandatory regimes count more than chosen ones (a firm that chooses to report quarterly differs in other ways). Changes of the rule for the same firms count most: there R compares the same firms before and after.
- At least 200 firm-reports in each group.
- A study that gives only timeliness or the cost of capital does not test Forecast 1.

## What the writer knew when writing
- The intraperiod timeliness figures of Butler, Kraft and Weiss (2007) for semiannual against quarterly reporters in America, 1950 to 1973 (areas 4.86 against 6.45 in 1951-55, later nearly equal), from `clock-numbers-announce/NUMBERS.md`. They show that prices of half-yearly reporters had the news later in the early years. They are not sizes of announcement returns.
- From memory, unchecked: that Fu, Kraft and Zhang (2012) report less information asymmetry with more frequent reporting. This bears on Forecast 3, whose direction is therefore not blind.
- No figure on the size of announcement returns of half-yearly reporters is known to the writer.
