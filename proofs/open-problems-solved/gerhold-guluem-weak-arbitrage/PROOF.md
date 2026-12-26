# Proof

Put ε = 1; every price and strike scales with ε. The bank account is constant. With two dates every basket has maturity 1, so it is a first-date index j and a sign σ, with point z = k_j - σ and bid b = r_j, plus the cash term c if σ = -1. Index 0 has k = 1, bid S_bid - 2, ask S_ask.

## Example A (c = -2)

Stock 6. First date: calls (3; 5), (15; 2). Second date: call (5; 2).

Points (z, b): (2, 2), (0, 4), (4, 3), (2, 5), (16, 0), (14, 2). Later asks at shifted strikes: 6 at 2, and 2 at 6.

- (5.4) concerns only z strictly between 2 and 6: the point (4, 3), and the line from (2, 6) to (6, 2) is 4 there.
- (5.5): b ≤ ask + (shifted strike - z) in each case with z below: at 2: 4 ≤ 8. At 6: 2 ≤ 6, 4 ≤ 8, 3 ≤ 4, 5 ≤ 6.
- (5.6): b ≤ 6 for z ≥ 2, and b ≤ 2 for z ≥ 6: the points (16, 0) and (14, 2).
- (5.7) fails at (14, 2): 14 > 6, bid 2 = ask 2, not 0.

*Arbitrage in every path* (Lee's stock flip): buy 2/3 of a share, sell the early call with strike 3, buy 1/3 of the later call. Cost 4 - 5 + 2/3 = -1/3. At the first date, with reference price x and bid s ≥ x - 1: if x < 3 sell the 2/3 share, cash 2s/3 > 0. If x ≥ 3 sell one share: cash s - (x - 3) ≥ 2 and a short position of 1/3. At the second date, reference y and ask at most y + 1: the value is at least 2 - (y + 1)/3 + max(y - 5, 0)/3 ≥ 0. So there is a model-independent arbitrage, and by Definition 2.10 no weak arbitrage.

*Each date alone is consistent.* First date: reference price 1 with probability 3/4 and 23 with 1/4 gives call values 5 and 2; the shadow price 1/2 or 45/2 has mean 6. Second date: reference price 7, shadow price 6.

## Example B (c = 2)

Stock bid 4, ask 5. First date: call (4; 1). Second date: call (2; 3).

Points: (2, 4), (0, 2), (5, 3), (3, 1). Later asks: 5 at 2, and 3 at 3.

- (5.4): no point strictly between 2 and 3.
- (5.5): 2 ≤ 7, 2 ≤ 6, 4 ≤ 4.
- (5.6): 4, 3, 1 ≤ 5, and 3, 1 ≤ 3.
- (5.7) fails at (5, 3): 5 > 3, bid 3 = ask 3, not 0.

*Consistent:* the constant price 5 with no spread gives the call values 1 and 3, and 5 lies in [4, 5].

*No weak arbitrage:* in this one-state model all trades in the stock are at 5 and the calls pay their prices, so a self-financing portfolio ends with exactly φ_bank + 5 φ_stock + the calls at their prices. The initial cost is at least that, since the stock is bought at 5 and sold at 4. So the cost is at least the final value, and cost ≤ 0 excludes a gain.
