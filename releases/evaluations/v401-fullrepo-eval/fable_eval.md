# Independent blind evaluation of "The Price of Being Right", edition v40.1

Evaluator: Claude Fable 5.2, full repository checkout, read-only. Date: 2026-12-24.

## How this evaluation was made

All 57 chapter files of the LaTeX source were read in full by eight parallel readers, each re-deriving the main proofs of its part and testing formulas numerically. Two more audited the Lean tree: about a quarter of the 133 modules at statement or proof level, the rest at header level. The bibliography was scanned. Run here: the claims validators, the G3, G5 and DR6 checks and the Lean keyword scan (all pass), the single-bond certificate (reproduces 0.0073977) and the Certificate 5.22 generators. Not run: `lake build` (it writes into the checkout), the 800-tile regeneration and the longer interval generators. No earlier review was read.

## Verdict

This is a correct, unusually candid and very large body of mid-level theory on the limits of price accuracy in Kyle-Back-type markets. Across roughly sixty theorems whose proofs were re-derived, no mathematical error was found, and every benchmark constant that was recomputed matched. Its significance is that of a thorough quantitative map with a handful of new sharp results. It does not contain a deep theorem, and the four "laws" in its title are weaker than the word suggests. Rigor: about 7.5 of 10. Significance: about 5.5 of 10. Novelty: real in many places but incremental, with one notable gap in positioning.

## Scientific quality

Correctness is the strong side. Law I (the five-term slack decomposition), the Law II entropy balance, the closed-form n-insider equilibrium with a geometric deadline, the capacity fold, the joint budget identity, the round-trip criterion, the evidence-decay bound and the secret-audit duality all hold as stated. Independent code reproduced, among others, y* = 1.9051661677, L*(1) = 0.2721, L_inf(1) = 0.6116, the 2.20 and 2.23 failure factors of Law I, and the benchmark batch equilibrium.

Epistemic labelling is the best feature of the work. Proved, interval-certified, floating-point and open items are kept apart; a false proposition from earlier editions is withdrawn in the open; the monograph publishes its own negative results against Law IV. The claims register and the Lean bridge are accurate: every declaration named in the bridge exists, and about thirty rows compared against the Lean statements match.

Weaknesses in quality:

- Reproducibility is partial. The programs behind the uniqueness radii 0.10 and 0.045 (floating point with ad hoc inflation, margins of 5 to 9 per cent) are not in the repository, 765 of 800 tiles of Certificate 5.25 are not regenerated, the upper endpoint of the bond bracket rests on a reduction that exists only in code, and the empirical pipelines are absent.
- Lean is modest evidence. It guards closed-form algebra and gives real discrete analogues (an N-step Gaussian Kyle equilibrium, the static Law IV game, a finite-state Law I, the sharp constant L(q_min)). It certifies no continuous-time theorem; perhaps 10 to 15 per cent of the difficulty of the headline results is carried by it. A good share of the 73,000 lines is low-value: identities, trichotomies, theorems whose hypotheses contain the conclusion (`SmallBondRegret`, `EvidenceDecayCore`, the core step of `FiniteHorizonZeroShift`), and one header (`EndToEndDiscreteMarket`) that claims more than the module does.
- Some proofs are sketches under assumed regularity (the general entropy balance, the phase theorem for mixed entry, the Riccati closure for independent desks).
- Presentation works against the content: a 1,500-word abstract loaded with edition history, heavy symbol reuse, and the few results that matter are hard to find in 769 pages.

## Significance

The headline laws are elementary once stated. Law I is an accounting inequality whose force sits in the instrumental-value hypothesis, and the monograph itself shows that hypothesis fails for skewed news, for log utility and for power utility with a persistent forecast when risk aversion exceeds one and shocks are negatively correlated, which is the empirically usual case. Law II is, in substance, the causal rate-distortion bound for an Ornstein-Uhlenbeck source against a Gaussian feedback channel, with channel power identified as informed order-flow variance; its "capacity" is a behavioural restriction on price takers, not an information-theoretic limit. The one-third of Law III is the Caldentey-Stacchetti monopoly constant and needs observable entry, identical signals and pure-strategy selection; the work's own hidden-entry analysis removes it. Law IV's 2k floor is a Cauchy-Schwarz break-even for one contract, and the later sections drive the floor to zero under adaptive capacity, leaving the universal content at the revenue cap. Central existence questions stay open: any equilibrium of the on-demand capacity game, hidden entry beyond capped classes, global uniqueness for two or more insiders.

What has lasting value is the second layer. The following appear new and are worth extracting:

- the budget identity over all adapted profiles, the closed-form joint floor and the sharp superadditivity constant y*;
- the model-free batch revenue cap by a Bessel argument;
- the rent-error frontier and floors under hidden entry;
- the splice argument showing that a mark at a known date leaves evidence of order exp(-aD), and the secret-audit minimax package with its two-account bond bound;
- the mimicry bound, the one equilibrium-level statement under capacity on demand;
- the F^2/ln(1/F) law and the decoy rates, sharp results that limit the work's own Law IV;
- exclusion of round trips for two or more insiders on a transition path;
- the Fenchel-Young supersolution giving O(Delta) equilibria for every finite-variance law;
- uniqueness of the smooth Markov equilibrium with transversality derived, and the conservation law for n insiders;
- the sharp constant in KL <= L(q_min) chi^2 on finite simplices, with its equality cases, kernel-checked;
- the observational-equivalence result: public records identify only (a, sigma_z, lambda).

Each is of moderate depth. Together they make a coherent accounting framework inside the linear-Gaussian, risk-neutral class. The empirical chapters and the unrun protocol establish nothing about the theory, and say so.

## Novelty

Attribution to Kyle, Back, Holden-Subrahmanyam, Foster-Viswanathan, Back-Cao-Willard, Back-Baruch, Caldentey-Stacchetti, Cetin, Garleanu-Pedersen and Grossman-Stiglitz is accurate and fair. The clearest gap: Sims and the rational-inattention literature, and the causal rate-distortion literature (Gorbunov-Pinsker, Tatikonda-Sahai-Mitter), appear nowhere in the source or bibliography, although Law II is a finite-capacity tracking bound. Peress and the Kacperczyk-Van Nieuwerburgh-Veldkamp line on information choice are also missing, Verrecchia (1982) is not positioned against Law I, and the reverse chi-squared inequality is not compared with the joint-range literature. Priority searches are targeted, as the text admits, so several "we know of no earlier statement" claims are plausible but unconfirmed.

## Bottom line

As an open, self-auditing research record the work is credible and its mathematics can be trusted where proved. Its contribution is a set of correct, sharp, model-specific results and an honest ledger of where the proposed laws fail, more than the four laws themselves. Its claim to attention would be much stronger if the dozen new results above were isolated from the 769 pages and Law II were placed against the information-theoretic literature it rederives.
