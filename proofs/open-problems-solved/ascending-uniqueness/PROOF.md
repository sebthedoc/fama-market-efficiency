# Uniqueness does not extend to three bidders

Two examples. Part 1 (values 17/2, 13/2, 7/2; small increment; Unconstrained game) is proved in `Fine.lean`.
Part 2 (values 9/2, 5/2, 1/2; coarse increment; both games) is proved in `Main.lean`.

## Part 1. Small increment

Rules as under "Game" in Part 2, with values 17/2, 13/2, 7/2 and bids between 0 and 1. x, y: standing bids
made two rounds and one round ago.

| round | profile A | profile B |
|---|---|---|
| 1 | 61/105 | 1 |
| 2 | 59/63 - y if y <= 61/105, else 16/45 | 1 - y if y <= 3/5, else 2/5 |
| 3, y <= t3 | t3 = 16/45: 0 if (4/5-y)/2 <= (7/2)(1-x-y), else 4/5 - y | t3 = 2/5: 0 if x <= (33-30y)/35, else 2/5 - y |
| 3, y > t3 | 0 if 2/9 <= (7/2)(1-x-y), else 4/9 | 0 if x+y <= 1, else 1 |
| 4, y <= 4/9 (A) | 0 if 7/2 - (9/2)y <= (15/2)(1-x-y), else 7/9 - y | 0 if x+y <= 2/5, else 1 |
| 4, y > 4/9 (A) | 0 if 3/2 <= (15/2)(1-x-y), else 1/3 | as above |
| 5 | with m = 1-y if y <= 1/3, else 2/3: 0 if m <= 3(1-x-y), else m | 0 if 3x <= 2(1-y), else 1 - y |
| 6 | 0 | 0 if x+y <= 1, else 1 |
| 7 | 0 if 3x <= 2(1-y), else 1 - y | 0 if x+y <= 2/3, else 1 |
| 8 | 0 if x+y <= 1, else 1 | 0 |
| 9 | 1 | 1 if x+y < 1, else 0 |
| 10 | 0 if x+y < 1, else 1 | the same |
| 11 on | 1 | 1 |

The values to the three bidders after every state are the function `W` in `Fine.lean`. From round 11 on no
bidder has an old price below her value and a bid of 1 is never accepted, so the value is 0. Rounds 10 to 1
are checked one at a time: the profile's bid gives `W`, and no bid in [0, 1] gives the mover more
(lemmas `eq1` to `eq10`, `le1` to `le10`, each a finite set of linear cases).

The two profiles part in what a bidder does when she can gain nothing herself. In A the late bids of the
whole unit make the auction worthless after the mover passes; in B bidder 1 keeps the chance of getting the
unit back at price 7 or 4, which changes what she demands in earlier rounds.

## Part 2. Coarse increment

## Game

Price of round t is t. Bidder 1 moves in rounds 1, 4, 7, bidder 2 in 2, 5, 8, bidder 3 in 3, 6, 9. Each
starts with a standing quantity 1. The auction ends when the three standing bids sum to at most 1. The
bidder who ends it in round t wins her new bid at price t and the rest at price max(t-3, 0); the other two
win their standing bids at the prices of the rounds in which they made them. Values: 9/2, 5/2, 1/2.

Below, x and y are the standing bids made two rounds and one round ago, w the mover's own previous bid
(the largest she may bid in the Monotonic game).

## The two profiles

| round | profile A | profile B |
|---|---|---|
| 1 | bid 1 | bid 1 |
| 2 (y = a) | max(1-a, 6/7); Monotonic: 1 - a/7 | 1 - a |
| 3 (x = a, y = b) | 0 | 0 if a+b <= 1, else 1 |

From round 4 on both are the same. Let m = 1 - y in the Unconstrained game; in the Monotonic game m = 0 if
y = 1, m = w if x + y < 1, and m = min(w, 1-y) otherwise.

| round | bid |
|---|---|
| 4 | 0 if x+y <= 1 and m/2 <= (7/2)(1-x-y); else m |
| 5 | 0 if x < 1 and x+y <= 1; else Unconstrained: 1; Monotonic: w if w + x >= 1, else 0 |
| 6 | Unconstrained: 1; Monotonic: w if y + w >= 1, else 0 |
| 7 | 0 if x+y < 1; else Unconstrained: 1; Monotonic: w |
| 8 on | Unconstrained: 1; Monotonic: w |

## Why each is an equilibrium (backward)

A history that has not ended has three standing bids with sum above 1 (from round 4 on).

*Round 8 on.* Every old price is at least 5, above all values, so ending pays at most 0. Otherwise the
bids after the mover's never end the auction. Value 0.

*Round 7.* Only bidder 1 has an old price (4) below her value. She takes the rest if it is positive:
(1-x-y)/2. Nothing she bids later is ever accepted.

*Round 6.* Bidder 3 can get nothing positive. In the Unconstrained game she bids 1 and nobody ends. In the
Monotonic game, if y + w >= 1 she stays and bidder 1 cannot end; if not, ending at once is her
smallest loss;
bidding 0 does that, and gives 0 when the other two bids already exceed the unit.

*Round 5.* Bidder 2 ends if the rest (1-x-y) is nonnegative; any other bid wins her nothing or costs her.

*Round 4.* Bidder 1 compares taking the rest now, at price 1, margin 7/2, with bidding m, which bidder 2
then accepts, so bidder 1 wins m at price 4, margin 1/2.

*Round 3.* Bidder 3 (value 1/2) takes the rest at price 0 when a+b <= 1. When a+b > 1 every outcome gives
her at most 0, and she can get exactly 0 both by bidding 0 and by bidding 1. This is the choice that
separates A from B.

*Round 2.* In A (bidder 3 bids 0), bidder 2 gets b at price 2 if bidder 1 then takes the rest, which
bidder 1 does as long as b <= 6/7 (Monotonic: b <= 1 - a/7). So she bids max(1-a, 6/7) (Monotonic:
1 - a/7). In B (bidder 3 blocks when a+b > 1), bidder 2 can get something only with a+b <= 1: b = 1 - a.

*Round 1.* A: bidder 1's payoff is min(7a/2, 1/2) (Monotonic: a/2), so 1 is optimal. B: it is 7a/2, so 1.

## Paths

A: bids 1, 6/7, 0, then bidder 1 bids 0 in round 4: bidder 1 has 1/7 at price 1, bidder 2 has 6/7 at
price 2. Payoffs (1/2, 3/7, 0).

B: bids 1, 0, 0: the auction ends in round 3, bidder 1 has the unit at price 1. Payoffs (7/2, 0, 0).

## Horizon and mixed strategies

`Main.lean` proves the equilibrium property for every last round L >= 7, nothing being awarded if the
auction has not ended by then. Without a last round: a deviation that ends in round T gives the same payoff
as in the game with last round max(T, 7), and one that never ends gives what the game with a large last
round gives, so the same bound holds. A mixed deviation is a mixture of pure ones, so it does not do
better. (These two remarks are not in the Lean file.)
