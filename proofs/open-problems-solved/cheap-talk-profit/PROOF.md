# Proof

The thought: a seller loses when buyers of very different means are pooled. If a buyer can say something that costs them a high price on some goods and gives them a low price on others, they may say the truth although nothing binds the seller. The trick is to let every message carry the same list of prices, only handed out to the goods in another order.

## The instance
Fix L >= 1 and let K = 2^L - 1 goods stand in a circle. Good k seen from place m has distance a = k - m (mod K, from 0 to K - 1) and class c(a) = floor(log2(a + 1)). So 2^i goods have class i, for i = 0, ..., L - 1.

- Buyer types (m, i): place m, uniform; level i < L, with probability w_i / Z, where w_i = (3/4) 4^(-i) and Z = sum of w_i = 1 - 4^(-L). Type (m, i) values at 2^i each good of class at most i seen from m, and the others at 0.
- Seller types s = 1, ..., K, uniform. Good s costs her 0, any other good 2^L.

Write S_i = w_i + ... + w_(L-1) = 4^(-i) - 4^(-L).

## The equilibrium
The buyer names m. Seller type s then offers only good s, at the price 2^c(s - m). The buyer buys when the value is at least the price.

The message is a best one. Type (m, i) who names m' gets, before knowing s, the average over s of max(0, v_s - 2^c(s - m')). This is at most the average of max(0, 2^i - 2^c(s - m')), which does not depend on m', since a shift only reorders the goods. When m' = m this bound is reached: the goods with a price below 2^i are goods they value at 2^i.

## One bound for every menu
Fix a seller type s and a menu. Let phi(z) be the most that a buyer who values only good s, at z, can get from it (0 if they buy nothing). Then phi >= 0, and phi(z) rises with z with a slope at most 1. Let d_l = phi(2^(l+1)) - phi(2^l), so 0 <= d_l <= 2^l, and phi(2^i) >= d_0 + ... + d_(i-1).

Lemma. A buyer who values good s at 2^i and picks a best line brings a profit of at most d_i - (d_0 + ... + d_(i-1)). A buyer who values good s at 0 brings at most 0.

Proof. Let the line be (x, p), y the sum of x_j over j other than s, W the sum of x_j v_j over the same j, V = 2^L / 2 the bound on all values. So 0 <= W <= V y, and the other goods cost 2 V y. The buyer's payoff is u = x_s 2^i + W - p >= phi(2^i), since a buyer who also values other goods gets at least as much from each line. The same line gives phi(2^(i+1)) >= 2 x_s 2^i - p = u - W + x_s 2^i >= phi(2^i) - W + x_s 2^i, so x_s 2^i <= d_i + W. The profit is p - 2 V y = x_s 2^i + W - u - 2 V y <= d_i + 2 W - phi(2^i) - 2 V y <= d_i - phi(2^i). For value 0: p <= W, so the profit is at most W - 2 V y <= 0. If nothing is bought the profit is 0 = u >= phi(2^i), so phi(2^i) = 0, all d_l with l < i are 0, and d_i >= 0. ∎

Summation by parts. If weights g_i (i < L) have tails T_i = g_i + ... + g_(L-1), then
sum over i from j to L-1 of g_i (d_i - d_0 - ... - d_(i-1)) = sum over i from j to L-1 of d_i (T_i - 2 T_(i+1)) - (d_0 + ... + d_(j-1)) T_j.

## The price is best in every cell
After the message m the seller believes that the place is m. Let j = c(s - m). Levels below j value good s at 0. By the lemma and the summation with T = S, the profit of any menu is at most (1/Z) times the sum over i >= j of d_i (S_i - 2 S_(i+1)). Here S_i - 2 S_(i+1) = 4^(-i)/2 + 4^(-L) > 0 and d_i <= 2^i, so the sum is at most the sum of 2^i S_i - 2^(i+1) S_(i+1), which is 2^j S_j. The posted price 2^j earns exactly 2^j S_j / Z.

## Profit with talk
Averaged over places and seller types it is (1/(K Z)) times the sum over i < L of 2^i · 2^i S_i = sum of (1 - 4^(i-L)) = L - (1 - 4^(-L))/3 >= L - 1/3.

## Profit without talk
For one seller type s, level i values good s for 2^(i+1) - 1 of the K places. By the lemma the profit of any menu is at most (1/(K Z)) times the sum of g_i (d_i - d_0 - ... - d_(i-1)) with g_i = (2^(i+1) - 1) w_i. Its tails are T_i = 3 (2^(-i) - 2^(-L)) - (4^(-i) - 4^(-L)), so T_i - 2 T_(i+1) = 3 · 2^(-L) - 4^(-i)/2 - 4^(-L) < 3 · 2^(-L). With 0 <= d_i <= 2^i the sum is at most 3 · 2^(-L) (2^L - 1) < 3. So without talk the seller earns less than 3/(K Z), whatever menus she posts and whichever best lines the buyer picks.

## Conclusion
The factor is at least (L - 1/3)/3, which has no upper limit. Without talk she can earn something: the price 1 for the own good sells to every type for whom that good has class 0. ∎

Why it grows: with talk each of the L classes of goods brings about the same profit. Without talk a seller must choose one price for a good that is sometimes of one class and sometimes of another, and gets about what a few neighbouring classes bring.
