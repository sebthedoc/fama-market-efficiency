# No constant factor for a broker with optimal posted prices

**Result.** For every ε > 0 there is a law on [1, 2b], given to buyer and seller alike, that is regular on both sides and MHR on one side, such that every profit-maximizing posted-price pair has GFT < ε · FB-GFT. Such a pair exists. So the answer to the question of Section 5 is no.

**The law.** b > 2, density f(x) = 1/x² on [1, b] and 1/b² on (b, 2b]; F(x) = 1 − 1/x, then 1 − 1/b + (x − b)/b². It is the distribution used in the paper's proofs of Theorems 1.9 to 1.11, with a = 1.

**Regular and seller-side MHR.**
- x − (1 − F)/f is 0 on [1, b] and 2x − 2b on [b, 2b]: nondecreasing.
- f is nonincreasing, F nondecreasing and positive: f/F is nonincreasing (MHR for a seller), and x + F/f is nondecreasing.

**Price of an optimal broker.** Profit (p − q)(1 − F(p))F(q) is continuous and at most 0 outside [1, 2b]², so a maximizer exists. At (b, 3/2) it is positive, so at an optimum F(q) > 0, q ≥ 1 and p > q. If p < b then (p − q)(1 − F(p)) = 1 − q/p < 1 − q/b = (b − q)(1 − F(b)), so (b, q) earns more. Hence p ≥ b.

**Gains from trade.** A trade needs v ≥ p ≥ b and c ≤ q ≤ v, and v − c ≤ v. So GFT ≤ E[v; v > b] = ∫_b^{2b} v/b² dv = 3/2 (the point v = b has probability 0).

**First best.** E[(v − c)+] ≥ P(c ≤ 3/2) · E[(v − 2)+] ≥ (1/3) ∫_2^b (v − 2)/v² dv ≥ (ln(b/2) − 1)/3.

**Conclusion.** With b = 2·exp(9/(2ε) + 2): FB > 3/(2ε), so GFT ≤ 3/2 < ε · FB.

**The buyer side.** Give both traders the law of 2b + 1 − x, on [1, 2b] again. Profit, GFT and FB at prices (p, q) equal those of the first law at (2b + 1 − q, 2b + 1 − p). Regularity of the two sides is exchanged, and seller MHR becomes buyer MHR (g/(1 − G) nondecreasing). So the same holds.

**Why "one-sided MHR" is covered in both readings.** With F = G: the common law satisfies exactly one of the two hazard conditions (seller's in μ, buyer's in ν). With F and G possibly different (one of them MHR, the other regular): the same pairs are instances.
