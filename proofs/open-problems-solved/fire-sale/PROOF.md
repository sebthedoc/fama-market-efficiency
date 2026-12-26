# Proof

Two agents, one asset, each holds half of it. Agent i keeps the share y, the other the share z; the unsold amount is X = (y + z)/2. All numbers below are the same for both agents.

## What is shown

In both games the best response to z is

- f(z) = 3/10 + 2z/3 for 87/100 <= z < 9/10, and
- 1 at z = 9/10, where keeping 1 is strictly better than keeping 9/10.

Since f(z) tends to 9/10 as z rises to 9/10, the best response is not continuous from below. Let both start at 87/100 and move in turn. Every move takes the mover to f of what the other holds. With c_k = 9/10 - (3/100)(2/3)^k we have f(c_k) = c_(k+1), so the state rises to (9/10, 9/10) without reaching it. At the start each wants to increase (f(87/100) = 88/100). The limit is not an equilibrium, because there each would keep 1.

## Game 1: α = 1/2, convex price

p(X) = max( X/5, 4X/5 - 3/50, 24X/5 - 19/5 ), so p(0) = 0 and p(1) = 1. Illiquid assets 1, liabilities 69/100, cap 2.

With these numbers the equity is 14/25 + (p(X)(1 + y) - y)/4, and the cap on leverage is the linear condition p(X) >= y - 6/25.

*z < 9/10.* If the condition holds on the middle piece, y <= f(z). On the last piece it gives 1.4 y >= 3.56 - 2.4 z > 1.4, impossible; on the first piece it gives a smaller y. So f(z) is the largest share allowed. For y <= f = f(z) the price is on the middle piece and 4(e(f) - e(y)) = (f - y)(2(f + y + z)/5 - 33/50) >= 0, since f + z >= 1.75. So f(z) is best, also against selling everything.

*z = 9/10.* p(19/20) = 19/25 = 1 - 6/25: keeping all is allowed, with p(X)(1 + y) - y = 13/25. For any other y this is at most 13/25 on each piece, and at y = 9/10 it is 177/500.

## Game 2: α = 1, increasing price

p(X) = max( min(2X, 40/(81 - 40X)), 4X - 14/5 ), continuous and strictly increasing on [0,1], p(0) = 0. Illiquid assets 4, liabilities 2, cap 9/5.

The equity is 2 + p(X)/2, which rises with y, so the best response is the largest share allowed. The cap is the condition p(X)(9/5 - y) >= 4/5.

*z < 9/10.* If p(X) <= 40/(81 - 40X) the condition gives y <= f(z), with equality allowed. On the last piece p(X)(9/5 - y) < (2y - 1)(9/5 - y) <= 4/5 for y <= 1, so nothing there is allowed.

*z = 9/10.* p(19/20) = 1 and 1 * (9/5 - 1) = 4/5: keeping all is allowed, and the equity is higher than at 9/10.
