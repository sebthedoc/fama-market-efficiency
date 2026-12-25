# T6, powers: predictions, written before any outcome was looked up

## Unit
The power is stated for the gap, the square root of the squared error V: b = log(gap after / gap before) / log(cost after / cost before). For V it is 2b.
The cost is the whole cost of the kind that changed. A new tax of 0.2 per cent on a round trip that already cost 0.5 per cent is a factor 1.4, not infinity.

## What our laws give

| change | who corrects | law | power of the gap |
|---|---|---|---|
| charge per trade c | many, all know, news moves by small steps | V = c^2/3 | 1 |
| charge per trade c | one | V about (c^2 V0^2/3)^(1/3) | 1/3 |
| yearly cost k | free entry, all know | V = 2k | 1/2 |
| yearly cost k | free entry, knowledge in m parts | V ~ k^(2/3) V0^(1/3) | 1/3 |
| yearly cost k | one | V = (2k V0^2)^(1/3) | 1/6 |
| either | another obstacle binds: risk with a fixed group, no way to trade across, no short sale | excess does not depend on the cost | 0 |

So over all our laws the power of the gap lies between 0 and 1. Never below 0, never above 1.
Correction to FABLE.md, goal 1: "a response stronger than proportional" is forbidden for the gap, not for V. With a charge and many correctors V has the power 2.

## Which measures can be read as our error
Our error is the distance between the price and the worth while the price is a fair forecast from public facts. Under our laws, returns cannot be forecast from past prices and orders, whatever V is. Hence:
- A. The worth is seen at the same time or later: twin, basket, fund assets, later announcement. In units of price. READABLE.
- B. Reversal of returns over weeks or longer, in units of price. Shows unfair prices, a part of the error in the wide sense. READABLE WITH A RESERVE, reported apart.
- C. Autocorrelation, variance ratio, forecast of the next minutes, the transitory part of a price within the day, delay. NOT READABLE. Not because the time is short only: our laws give zero for it at every V.
A coefficient without unit (an R squared, a slope) is readable only if it can be turned into a ratio of gaps by a formula stated in the source or by V/V0 = 1 - R^2.

## Episodes and predictions

| no | episode | kind | who corrects, what binds | power |
|---|---|---|---|---|
| 1 | United States, sixteenths 1997 and decimals 2001: index future against its shares | charge per trade | many, all know | 1 |
| 2 | United States, decimals 2001: single shares | charge per trade | many or one | 1/3 to 1 |
| 3 | Tick pilot 2016 to 2018, small firms: news in the price before announcements | charge per trade | few, private knowledge | 1/3 (range 1/3 to 1) |
| 4 | France, tax on purchases, August 2012 | charge per trade | many | 1 (range 1/3 to 1) |
| 5 | Italy, tax, March 2013 | charge per trade | many | 1 (range 1/3 to 1) |
| 6 | Sweden, tax 1984, 1986, end 1991 | charge per trade | trade could move to London | 0 to 1, no point prediction: weak test |
| 7 | China, stamp duty 0.1 to 0.3 per cent, 30 May 2007, and back 2008: A against H shares | charge per trade | nobody could trade across | 0 |
| 8 | any change of a yearly cost of knowing with a known factor (data price, fees for research), if one is found | yearly cost | free entry | 1/2 (1/6 to 1/2) |

An episode replaced for lack of data is replaced by kind, not by outcome, and the replacement is listed.

## What counts as dead
Dead by measure: fewer than four episodes have a measure of kind A or B together with a cost factor. This question is asked first.
Dead by number: among readable episodes one has a power clearly below 0 or clearly above 1 (more than two published standard errors), or the powers for one kind of change and one kind of corrector differ by more than their errors allow.
Alive only if at least four are readable, each within two standard errors of its prediction, and the errors are small enough to tell 1/3 from 1. If they are not, the verdict is "cannot decide", which is not a pass.

## Not blind
Known from memory before writing: studies of decimals mostly forecast returns over minutes (kind C); I recall that in the tick pilot a larger tick was reported to go with MORE news in the price before announcements, which would be a power below 0 in episode 3. The prediction above is not bent to it. One objection is noted now, since afterwards it would be an excuse: a tick is paid by those who take an offer to those who post it, so it is not a pure charge, unlike a tax. If episode 3 comes out below 0 it counts against us all the same.
For France, Italy and Sweden I recall falls in volume, no figures on price error. For episodes 1, 7 and 8 I recall no before and after figures.
