# Proof: the linearity gap has no bound

One dataset. A buyer has a value τ per unit of data and a budget b. Fix K ≥ 1 and G = 2K. For k = 0, …, K − 1 there are G^(K−1−k) buyers of class k, each with budget G^k and value K·G^k. Every class has the same total budget, G^(K−1).

**A convex price takes every budget.** Cut the data into K equal pieces and let the price rise with slope K·G^l on piece l. A buyer of class k wants the pieces 0, …, k (on piece k value and price are equal, and ties go to the seller). Piece k alone costs (1/K)·K·G^k = G^k, the whole budget. So the budget is spent, and the revenue is K·G^(K−1).

**A linear price takes at most about one class.** Let s be the price of the whole dataset. A buyer pays min(G^k, s) if s ≤ K·G^k, and nothing otherwise. Let k0 be the lowest class that still buys, so s ≤ K·G^k0. A class k = k0 + j with j ≥ 1 pays in all at most G^(K−1−k)·s ≤ G^(K−1)·K/(2K)^j ≤ G^(K−1)/2^j. With class k0 itself the sum is at most 2·G^(K−1).

The ratio is at least K/2, and K is free. ∎

**Small numbers.** 100 buyers with value 3 and budget 1; 10 with value 30 and budget 10; 1 with value 300 and budget 100. The convex price with slopes 3, 30, 300 on the three thirds takes 300. The best linear prices are 3 (takes 133), 30 (130) and 300 (100). The ratio is 300/133, about 2.26 (`check.py`, exact fractions).

**Why.** Under a linear price the seller chooses which class to serve well: a price that empties the large purses shuts out the small ones, and a price that the small ones can pay hardly touches the large ones. A convex price serves every class on a piece of its own.

With n buyers in all, n is about (2K)^(K−1), so in this family the ratio grows like log n / log log n.
