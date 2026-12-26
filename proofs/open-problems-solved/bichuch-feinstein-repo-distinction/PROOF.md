# Proof: when the two repo settings can differ

**Setting (Bichuch and Feinstein, Sections 2 and 3).** Bank i has a_i of the asset and a shortfall h_i > 0. It sells s_i and borrows the rest at the rate r > 0 against the asset at the price q = g(total). f is the density of the order book, f(0) = 1, positive and strictly decreasing. F(S) is the integral of f from 0 to S. A bank with h_i >= a_i p_i defaults and sells all. Every other bank solves (2.2).

**The order book in another form.** Let V(t) be the sum over all banks of min(s_i, t). In the limit order book (LOB) bank i receives the integral of f(V(t)) over t from 0 to s_i. For ordered sales this is the sum printed in the paper (Lean: `revL_printed`).

**Fact 1.** For any group K of banks, with V_K for its own sum, the integrals of f(V_K(t)) over [0, s_i], added over K, give F(sum of s_i over K). So the group alone would receive the integral of the book. Under VWAP all banks together receive F(total).

**Theorem.** Let r > 0. Take any clearing solution s' under VWAP and any s under LOB. If in neither a bank both sells and leaves a part of its shortfall open, then the totals are equal.

1. Under LOB every bank sells. The first unit brings 1 and a loan of 1 costs 1 + r, so a bank that sold nothing would gain from a small sale. With the assumption, every bank receives exactly h_i.
2. If every bank sells under VWAP too, both totals S have F(S) = sum of h_i, and F is strictly increasing. So they are equal.
3. Suppose bank j sells nothing under VWAP, at the price p. A small sale must not pay, so (1 + r) p <= 1.
4. Let k be a bank that sells under VWAP. If it does not default, s'_k p = h_k with s'_k < a_k, and its lower limit in (2.2) is below s'_k. Selling a little less raises its average price, and since (1 + r) p <= 1 the last units did not pay. So it would sell less, a contradiction. Hence every bank that sells defaults and sells all: s'_k = a_k.
5. Let K be the banks that sell under VWAP. It is not empty, since otherwise p = 1. They receive F(S') = sum of h_k over K. Under LOB the same banks also receive the sum of h_k, but bank j sells beside them (step 1), so they receive strictly less than F(sum of s_k over K). So F(S') < F(sum of s_k over K). But s_k <= a_k = s'_k, so the second is at most F(S'). Contradiction. So step 2 is the only case.

**Solvent banks.** If every bank can always cover its shortfall by selling all, then a bank that defaults has no open part. So the bank named by the theorem does not default, and its open part is a loan: the conjecture in its strict sense (`conjecture_solvent`).

**Where the strict sense fails.** f(x) = 1 - x/250, g(x) = 1/4 - x/1000, r = 1/100, a = (1, 100), h = (0.89676, 101). The large bank can never cover its shortfall, defaults and sells 100. Under VWAP the common price is 0.798, so the small bank defaults too and sells 1: total 101. Under LOB the small bank is done early, at the average price 0.9964. It sells 0.9, receives exactly 0.89676 and borrows nothing: total 100.9. Each setting has only this solution. No bank sells and takes a loan. The totals differ. All of Assumptions 2.1 (3), (4) and 3.1 hold (`default_example`).

**Not treated:** the rate r = 0.
