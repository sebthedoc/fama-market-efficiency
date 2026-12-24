# Independent evaluation: The Price of Being Right, Edition v40.1

Evaluator: Claude Fable 5.2, blind (no prior evaluation or audit report was read). Date: 2026-12-24.

**Basis.** The whole LaTeX bundle was read: `main.tex`, the bibliography and all 57 chapter files. The front matter, ledger, four-laws section, Lean chapter and open problems were read directly; the rest was read in full by seven parallel reader agents that recomputed load-bearing formulas independently. Lean sources and certificate programs are not in the bundle and were not verified.

## Verdict in one paragraph

This is a serious, internally consistent and unusually honest body of mathematical finance. Its organising idea, that residual price error is a budget paying for information, entry, execution capacity and verification, is clear and worth having. The mathematics that could be checked is correct: roughly sixty independent recomputations across all parts reproduced the printed formulas and constants, and no failing proof step was found. The significance is real but narrower than the title and the word "law" suggest. It is a large, carefully scoped family of conditional lower bounds and solved linear-Gaussian models in the Kyle, Back and Grossman-Stiglitz tradition, with about ten new results of independent interest. It is not a model-free theory of the limits of efficiency, and the text says so.

## Scientific quality

*Correctness.* Checks that passed include the Law III root equation and its constants, the Law IV fold and F_c, the Law II floor, the joint-budget identity and y_star, the reverse Pinsker constant L(q_min) (200,000 random draws), rent descent for n up to 39, the hidden-entry constants, the Hermite band structure, the barrier free boundary, the decoy rate constants, the Kyle policy-iteration count for N up to 8, and the benchmark audit bound 0.0074. Two cosmetic discrepancies: a fifth-digit mismatch in one complements remark (0.024302 printed, 0.024310 recomputed) and "7,400 events" against about 7,000 implied by the plan's own power table.

*Proof standard.* Uneven. The Law III core, the joint budget theorem (parts A to C), the hidden-entry frontier, the timing identities and the dispersed-signal existence argument are complete and checkable. Law II in the main chapter is a sketch conditional on a filter-regularity assumption that is proved only in restricted classes. Several later proofs are terse. Some headline numbers rest on uncertified floating point: the uniqueness radii, the 0.28 per cent threshold excess, the sign change near a = 0.15, the generic-cost equilibrium candidates. All of this is labelled.

*Evidence discipline.* This is the strongest feature. The evidence classes, the ledger with its "not claimed; open" column, the record of a proposition that was false in earlier editions, the admission that only 35 of 800 certificate tiles were regenerated, and the statement that Lean checks algebraic cores and no continuous-time object are what a reader needs. Individual statements do not overclaim.

*Empirical part.* Descriptive only, its own quality gate unmet, with an unlocked test plan resting on two non-theorem bridge assumptions. It adds no evidential weight and claims none.

## Novelty

Credit to prior work is careful and specific. Eight 2026 preprint identifiers were fetched and matched; no fabricated reference was found among the 207 entries. Novelty claims are hedged as "targeted search".

Results that appear new and stand on their own:

1. The joint budget identity with a sharp superadditivity constant y_star.
2. The rent-error frontier and positive error floor under hidden entry, valid for all strategies without symmetry.
3. Entry-selected monopoly with non-commuting limits (one third against zero) and the exact disclosure-reversal suprema (2/3 and 1/3).
4. Symmetry and uniqueness in the affine Markov class, and rent descent for every n with dispersed signals.
5. The extremal property of the normal law (phi_star >= 1/3) and the exact-pricing epsilon-equilibrium of order Delta for every finite-variance law.
6. The two-band Hermite linearisation and local uniqueness for n >= 2 insiders.
7. Exact off-path order-flow stealth and the exponential decay of delayed evidence.
8. The capacity fold, the barrier best reply, the score-profile theorem and the sublinear rates F/ln(1/F).
9. The sharp finite-state constant KL <= L(q_min) chi^2.
10. The 2^N fixed points of Kyle policy iteration.

Repackaging or elementary, mostly stated as such: Theorem M (Law I) is an accounting inequality whose content sits in its value hypothesis; the continuous-time dispersed-signal equilibrium is Back-Cao-Willard under a time change; the one-third constant is Caldentey-Stacchetti; the filter appendices verify classical theory; Law II is a Duncan and Van Trees type bound.

Literature gaps for a work with this title: limits of arbitrage (Shleifer-Vishny, De Long et al.), Glosten-Milgrom, Vives, costly state verification (Townsend), computational views of efficiency (Maymin; Hasanhodzic-Lo-Viola), price-informativeness measurement (Bai-Philippon-Savov), sequential rate-distortion bounds close to Law II (Tatikonda-Sahai-Mitter), and Boulatov-Kyle-Livdan on nonlinear equilibria.

## Significance

*What holds up.* The budget framing yields quantitative statements with the right quantifier: bounds over every equilibrium of a class. The hidden-entry floor, the disclosure reversal, the stealth and evidence-decay pair and the joint floor are economically interpretable and usable by others.

*What limits it.*

- The four laws live in four different economies with different error measures. The text calls the synthesis a taxonomy, which is accurate; Law II requires price-taking that Law III violates.
- Law I's hypothesis fails by a factor above two in the power-utility regime (gamma > 1, negative correlation) that is empirically typical.
- Law III needs observed entry, identical perfect information and an exponential deadline; under hidden entry only inequalities survive.
- The Law IV floor 2k belongs to one contract. With capacity on demand the floor is zero for prescribed profiles, none of which is an equilibrium, and existence of any equilibrium of that game is open. Much of the later Law IV material therefore concerns non-equilibrium constructions inside the monograph's own cost model.
- The economically interesting joint statements (how far equilibrium sits above the floor, who under-provides) are numerical.
- Global uniqueness beyond linear classes remains open; the proved radii are small.
- Nothing connects the bounds to data.

*Form.* At about 770 pages the work reads in places as a research log: questions are posed and later withdrawn, superseded remarks remain, and letters carry up to a dozen meanings. Correctness is unaffected, but the best results are hidden and verification is costly. Given the disclosed scale of AI assistance, outside replication of the Lean build and certificates is the most valuable next evidence.

## Overall assessment

Rigour of what is claimed is high, with clearly marked exceptions, and the honesty of scoping is exceptional. Novelty is genuine in ten or so results of moderate depth; none supersedes the canonical models, and several extend them in ways specialists would use. The work is a substantial contribution to the theory of strategic informed trading and costly information and a coherent quantitative reading of the Grossman-Stiglitz idea. It falls short of a general theory of market efficiency: every bound is model-conditional, the laws are not derived in one economy, and the strongest equilibrium statements are confined to linear-Gaussian classes. The title and the vocabulary of "laws" promise more generality than the theorems deliver; the ledger delivers exactly what it states.
