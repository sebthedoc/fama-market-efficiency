# Inputs, fixed before the comparison

"own" marks a number that is mine and has no source.

| Input | Value | Source |
|---|---|---|
| phi, yearly fee over wealth | 1.5 % (1.38 to 1.68 in different samples) | [a], search summary |
| volatility of the market | 15 % | [b] |
| volatility of one stock | 32 % (2 % a day) | [c] |
| own volatility of a large stock, its share of the budget | 25 %; 0.986/500 of the own part | s52 (assumed there) |

| Case | value | b | h | e | d or T | Sources |
|---|---|---|---|---|---|---|
| 1 Twin shares | visible | 2 % (cash pays 5, short rebate 3) | 1 (half of each side) | 0 | d = 4.2 % dividend yield | [d]; [e] |
| 2 Same share, convertible | visible | once 0.05 dollars a share of 40 dollars (price own) = 0.13 % | | | one day | [f], [c] |
| 3 Palm against 3Com | visible | 35 % | 1 | 0 | T = 0.75 year from March to the end of 2000 (own, from memory) | FACTS [T2] |
| 4 Treasury against inflation-linked bond | visible | 0 | 0.05 (2.5 % on two sides) | 0 | compared as yield per year | FACTS [T8] |
| 5 Chinese A and B shares | visible | forbidden | | | none | FACTS [T4] |
| 6 Chinese put warrants | visible | forbidden | | | bounded by the strike | FACTS [T5] |
| 7 UK closed-end funds | visible | 0.17 % | 1 | 0.86 % | d = 4.1 % yield | [g], [h] |
| 8 Germany Fund, premium | visible | 4.3 % (mean fee of shares hard to borrow; the fund's own fee unknown) | 1 | 0 | d = 4.2 % (as case 1; own) | [h] |
| 9 Same bet on two exchanges | visible | 3 points once | 1 | 0 | T = 0.25 | FACTS [T9] |
| 10 Bet far from its date, price 70 | hidden | 0 | 1 | 0 | T = 0.25 (own); vol = sqrt(p(1-p)/T) | |
| 11 Whole market | hidden | 0.17 % | 1 | 0 | d = 0.25 (own) | |
| 12 Own part of one large stock | hidden | 0.17 % | 1 | 0 | d = 0.25 (own) | |
| 13 One small stock with correctors of its own | hidden | 4.3 % | 1 | 0 | d = 0.25 (own); full share | [h] |

**Which input nobody can measure.** For the visible cases kappa, the time that mistaken trades last. For the hidden ones d, the time until truth pays. Every size below is proportional to one over these. Published flows without use of price errors were found for the whole market only [b]. For the other twelve cases mistaken trading could not be taken from holdings or flows. Rule C does not use its size, only its duration, and rule B only its split.

[a] Hedge fund fees: https://fortune.com/2016/09/15/hedge-fund-fees-cut/ and other figures in a search summary. [b] Gabaix and Koijen, https://conference.nber.org/conf_papers/f141240.pdf. [c] Kyle and Obizhaeva 2016, benchmark stock. [d] De Jong, Rosenthal, van Dijk 2009, section 3.3, read. [e] US dividend yield, long-run median, https://chartrow.com/sp500/dividend-yield, search summary; used for European twins for want of their own. [f] Broker lists, search summary. [g] Gemmill and Thomas, Warwick working paper 02-119, p. 10, read. [h] D'Avolio 2002, search summary.
