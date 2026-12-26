# Competing auctions can have an asymmetric pure-strategy equilibrium in reserve prices

Does a competing-auctions market never have an asymmetric pure-strategy equilibrium in reserve prices?

*Who asked.* Gábor Virág, Competing auctions: Finite markets and convergence, Theoretical Economics 5(2), 2010, 241 to 274 ([10.3982/TE538](https://doi.org/10.3982/TE538)). We read the published open-access PDF. Section 3, page 253 (PDF page 13), footnote 11 says:

"One can show that there is no symmetric pure strategy equilibrium where $r \gt a$ holds. Moreover, our conjecture is that a pure strategy equilibrium with asymmetric reserve prices does not exist, but a proof is unavailable."

In the model of Section 2 (pages 243 to 246), $k$ sellers with zero cost simultaneously post reserve prices for identical objects sold by second-price auction. Then $n$ buyers, whose private values are drawn independently from a continuous distribution with strictly positive density on $[a, a+1]$ ($a \ge 0$), observe the posted reserves and each choose one seller to visit. By Lemma 1 of the article, for any vector of posted reserves there is a unique symmetric buyer visiting equilibrium, characterized for $k=2$ by a cutoff $t \in [r_2, a+1]$: buyers with value below $r_1$ stay out, buyers with value in $[r_1, t)$ visit the lower-reserve seller, and buyers with value above $t$ randomize so that the marginal type $t$ is indifferent between the two auctions.

*The answer.* No. A pure-strategy equilibrium with asymmetric reserve prices can exist. For $k=2$ sellers, $n=2$ buyers, and $a=0$, we construct an explicit continuous, bounded, strictly positive piecewise-linear density $f_0$ on $[0, 1]$ and prove that there exists a pair of reserve prices $(r_1^\ast, r_2^\ast)$ with $0 \lt r_1^\ast \lt r_2^\ast \lt 1$ such that neither seller can gain by deviating to any other reserve price in $[0, 1]$, including matching the rival's reserve (a tie) or posting a reserve high enough to shut the rival out or receive no visits.

*What it means for prices and markets.* When sellers compete by posting minimum prices, buyers trade off a higher entry threshold against thinner competition at the more expensive venue. It is tempting to expect that sellers cannot settle into distinct posted prices in pure strategies, because the lower-priced seller could raise its price toward the rival or the higher-priced seller could undercut. When buyer valuations have separate concentrations separated by a sparse region, however, the lower-priced seller can earn its best return inside the lower concentration while the higher-priced seller captures the upper tail without triggering a profitable deviation by either side. This is a statement about the model and has not been tested on a market.

*An example from the proof.* On the valuation interval $[0, 1]$, let $f_0$ be the continuous piecewise-linear density with knots at
$$0,\; 0.298,\; 0.300,\; 0.400,\; 0.402,\; 0.978,\; 0.980,\; 1$$
and unnormalized heights
$$10^{-4},\; 10^{-4},\; 0.41,\; 0.41,\; 10^{-4},\; 10^{-4},\; 50,\; 50.$$
The total mass is $M = 10919077/10000000$, so after normalizing, $f_0$ is strictly positive everywhere on $[0, 1]$ and lies between $9.158 \times 10^{-5}$ and $45.791$. It has a flat middle bump on $[0.300, 0.400]$, a long flat trough on $[0.402, 0.978]$, and a tall upper bump on $[0.980, 1]$. At the equilibrium,
- Seller 1 posts $r_1^\ast \approx 0.3433$ (strictly inside the middle bump) and earns expected revenue $R_1^\ast \approx 0.4627$.
- Seller 2 posts $r_2^\ast \approx 0.4699$ (strictly inside the trough) and earns expected revenue $R_2^\ast \approx 0.4071$.
- Buyers with values above the cutoff $t^\ast \approx 0.9815$ (strictly inside the upper bump) are indifferent between the two auctions.

Both reserve prices sit in the partial-participation regime $a \lt r_1^\ast \lt r_2^\ast \lt a+1$.

*The exact theorem.* For $k=2$, $n=2$, and $a=0$, let $f_0$ be the normalized density above and let $F(x)=\int_0^x f_0(z)\,dz$. For ordered reserves $0 \le r_1 \le r_2 \le 1$, the unique symmetric buyer cutoff $t$ satisfies $t=r_1$ if $r_1=r_2$, $t=1$ if $r_2=1$, and otherwise either $t \in (r_2, 1)$ solves
$$\left(F(r_1)+\frac{1-F(t)}{2}\right)r_1 + \int_{r_1}^t z f_0(z)\,dz - \left(1-\frac{1-F(t)}{2}\right)r_2 = 0$$
or $t=1$ when the left-hand side is nonpositive at $t=1$. The reduced-form expected revenues `rev₁` and `rev₂` follow equation (2) of Virág (2010, page 245), including the symmetric tie case $r_1=r_2$. The theorem proves that `ValidDensity f0` holds (continuous, strictly positive on $[0, 1]$, unit integral) and that there exist $r_1, r_2 \in (0, 1)$ with $r_1 \lt r_2$ such that at the unique buyer cutoff $t$,
$$r_1 \in \arg\max_{r \in [0,1]} \mathrm{rev}_1(f_0, r, r_2, t(r, r_2)) \quad\text{and}\quad r_2 \in \arg\max_{r \in [0,1]} \mathrm{rev}_2(f_0, r_1, r, t(r_1, r)).$$
In the proof, $r_1 \in (34327515/10^8, 34327536/10^8)$, $r_2 \in (46990490/10^8, 46990493/10^8)$, and $t \in (9814786/10^7, 9814787/10^7)$.

*What it does not say.* The theorem establishes a counterexample for $k=2$, $n=2$, $a=0$ with a piecewise-linear density. It does not say how large the set of distributions with asymmetric pure-strategy equilibria is, nor whether such equilibria occur for $n \ge 3$ or $k \ge 3$, nor whether a smooth ($C^\infty$) density perturbation suffices (though the strict global margins in the certificate leave positive slack). It also does not settle the full-participation case $0 \le r_1 \le a \lt r_2$ for general $(n, k)$ or $0 \lt a \lt 1$ with $r_1=a$.

*Lean.* The theorem to read is `Virag2010Counterexample.asym_psne_exists` in [Main.lean](Main.lean) (commit `95ebb786f`, SHA-256 `5dce633e486c9035b54aea89623c5924a78fba2f726198b145eaad313154eb39`, 6,199 lines). It defines `ValidDensity`, `cdf`, `intZf`, `intZ1mFf`, `indiff`, `IsCutoff`, `R₁Ord`, `R₂Ord`, `rev₁`, `rev₂`, and `IsAsymPSNE` directly from Section 2 of the article, proves `validDensity_f0`, buyer-cutoff uniqueness and existence, equilibrium existence (`eq_exists`), and global optimality across all of $[0, 1]$ for both sellers including ties and shut-out reserves using exact rational certificates and analytical high-reserve closures. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`), no `native_decide`, and no axiom of its own: `#print axioms` names only `propext`, `Classical.choice`, and `Quot.sound`.

*Known before.* Virág (2010) proved that no symmetric pure-strategy equilibrium has $r \gt a$ and gave the buyer-stage characterization (Lemma 1) and revenue formulas (equation (2)). In the same folder (`night/virag-2010-competing-auctions-asymmetric-reserves/Main.lean`), an earlier Lean proof established the complementary partial result that for $k=2, n=2$, no asymmetric pure-strategy equilibrium exists in the full-participation regime ($0 \le r_1 \lt a$, or $r_1 = a$ with $a \ge 1$). The counterexample sits in the partial-participation regime $a \lt r_1 \lt r_2 \lt a+1$.

*How we searched.* On 26 December 2026 we checked the published open-access PDF, citing papers (Riquelme and Ma 2025, Landi, Menicucci and Colucci 2025, Severinov and Virág 2024, Feess, Grund and Walzl 2020, Han 2018, Damianov 2011), Zenodo (0 hits across topic and author queries, with a working sanity check), DataCite (0 hits for exact title, DOI relation, topic 2025–2026, and author 2025–2026), and 14 of 15 frequent depositors (no hits). Named gaps: the DataCite query for creator Yi Yu returned HTTP 502 Bad Gateway, and 6 Crossref requests in the initial status check returned HTTP 429.

*The proof.* The counterexample and global certification are documented in `hunt-sb1/CARD.md`, `hunt-sb1/REPORT.md`, and `hunt-sb1/CHECK.md`, with independent statement check (`PASS`) and second search (`CLEAR`) recorded in `hunt-sb1/verification_record.json`. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
