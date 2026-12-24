# Independent evaluation: The Price of Being Right, Edition v40.0

Evaluator: Claude Fable 5.2, blind (no earlier evaluation report was read). Date: 2026-12-24.

Basis: the complete LaTeX source (main file, bibliography, all 57 chapter files, about 2.8 MB). The front matter and Law I chapter were read directly; the remaining chapters and appendices were read in full in nine parallel slices, each with hand or numerical recomputation of selected formulas, constants and tables. The Lean sources and certificate programs are not in the bundle and were not run. Absence of human peer review is not held against the work.

## Summary judgment

A serious, technically competent and unusually honest body of theoretical work on Kyle-type and information-acquisition models, organised around one good idea: residual price error is a budget that must pay for information, trading capacity and verification. The mathematics held up wherever it was recomputed. The novelty is real but local: many sharp, model-specific results, no new method, and no single theorem that changes how the field thinks. The framing as four "laws" and "a quantitative theory of the limits of market efficiency" is stronger than what the text itself proves, and the text says so. In scientific weight it is roughly several solid specialist papers in market microstructure theory, plus a large amount of secondary material, presented as a 770-page research log.

## Correctness

Across all slices more than a hundred statements were recomputed independently, among them the fold and cubic law, the Kalman floor, the root equation and 1/3 limit of the deadline auction, rent descent, the joint-budget identity and y* = 1.9051661, the hidden-entry constants, the reverse Pinsker constant L(q_min), the independent-signal closure equilibrium (against independently solved Riccati equations), the barrier best reply and the decoy rate constants. No mathematical error was found. For a text of this size that is the main reason to take the work seriously.

Caveats on rigour:

- Proof density is uneven. Law I, Law II and parts of chapters 5 and 7 are telegraphic, and several results rest on an assumed filter-regularity package that is discharged only for conditionally Gaussian or scalar classes.
- Some "theorems" are computer-assisted in floating point with ad hoc inflation, not interval arithmetic (the uniqueness radii 0.10 to 0.0026), and several interval certificates cannot be reproduced from the text (765 of 800 tiles of one certificate were not regenerated; some generator programs are not distributed).
- The Lean development (133 modules) certifies algebraic and finite-state cores under stochastic hypotheses. No continuous-time object is formalised. The text states this boundary precisely, but the declaration counts would mislead a reader who skipped it.
- One proposition of earlier editions was false and has been corrected in the open. That is to the author's credit, and also a reminder that a text of this size with no independent check may contain further errors.

## Novelty

Honestly attributed and largely inherited: the Grossman-Stiglitz and Garleanu-Pedersen fee, the Kalman-Bucy floor, Kyle and Back inconspicuousness, the Holden-Subrahmanyam fast-revelation result, the Caldentey-Stacchetti monopoly limit 1/3, the Back-Cao-Willard continuous-time solution, the Back-Baruch binary equilibrium, Cetin's quadratic penalty. Attribution is careful throughout and novelty claims are consistently hedged as resting on targeted searches.

Plausibly new and of interest to specialists:

1. Endogenous entry in the deadline auction: the monopoly window, the non-commuting limits in research cost and auction spacing, and the disclosure-reversal magnitudes (suprema 2/3 and 1/3).
2. The joint budget identity and floor over arbitrary adapted strategies, with the sharp constant y*.
3. The hidden-entry rent-error frontier and the closed-form floor L*(z), which needs no symmetry and no restriction on strategies.
4. Gaussian extremality of the residual 1/3 across all value laws, and the proof of rent descent with dispersed signals (previously only tabulated).
5. The capacity analysis: the fold, the committed versus on-demand boundary, the zero floor and the rate F/ln(1/F) under private randomisation, and the lower bound on the surplus of every equilibrium.
6. The sharp constant in KL <= L(q_min) chi^2 on finite spaces, the n-insider conservation law, and the Hermite two-band structure of the linearised one-shot game.

Gaps in the literature base: price-informativeness measurement (Bai-Philippon-Savov, Weller, Farboodi-Veldkamp), limits of arbitrage (Shleifer-Vishny, De Long et al.), Glosten-Milgrom, Vives, Berk-Green, and Cho-El Karoui on binary single-auction equilibria (possible overlap with the exact binary one-auction result, for which the text admits no search was made). Chau-Vayanos is cited but not engaged where it is closest.

## Significance

The unifying idea is good, but the synthesis is a taxonomy and not a theory: the four laws live in different economies with different error measures, and the text concedes they "are not four faces of one closed-form floor".

- Law I is close to an accounting chain (cost <= receipts <= fees <= gains <= tolerance times squared error over two). Its content sits in the instrumental-value hypothesis, which the monograph itself shows to fail in the empirically typical case (risk aversion above one, negatively correlated forecast and return shocks) by a factor above two.
- Law II is a Kalman variance under an assumed response cap that a Kyle insider violates.
- Law III is the most interesting economics, but it needs one Gaussian fact, identical perfect information, risk-neutral insiders, an exponential deadline, observed entry and pure-strategy selection; the 1/3 vanishes under mixing and is knife-edge at perfect signal correlation.
- Law IV's floor 2k belongs to one contract. The monograph's own later sections remove it, and the sublinear profiles that replace it are proved not to be equilibria. No equilibrium of the on-demand game is known.

The result is a detailed map of where floors exist and where they dissolve inside linear-Gaussian strategic-trading models. That map has value, and the self-refuting sections are among the best. It is not a general quantitative theory of market efficiency, and nothing is tested: the empirical chapter is descriptive and misses its own quality gate, the pre-registered protocol is unrun and by its own simulation underpowered, and identification needs records that essentially no dataset provides.

## Presentation

Scoping, evidence classes and "what is not proved" statements are exemplary. The exposition is the main weakness. The abstract is a single 150-line inventory. The text is sedimentary: superseded results and five generations of floors are retained, edition history ("two editions ago") leaks into the mathematics, core derivations appear two or three times, theorem names are nicknames (M, MU, U, T(E), CAP), and letters such as k, T, kappa and rho carry many meanings. A few stale statements contradict later sections. Few readers will be able to locate the strongest results.

## Overall

Quality: high on correctness and candour, uneven on proof completeness, weak on synthesis. Novelty: genuine, incremental and specialist. Significance: moderate. It is a credible contribution to strategic-trading theory, fit for public release, whose title and "law" vocabulary promise more generality than is delivered. Its impact would rise most from a short self-contained core, engagement with the missing literatures, independent reruns of the certificates, and one executed empirical test.
