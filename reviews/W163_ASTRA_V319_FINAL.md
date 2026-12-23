## What This Is and Why It Matters

How accurate can prices become when someone has to pay for research and earn that money back by trading? This book argues that faster trading can drive researchers away, and that public disclosure can sometimes make prices worse by driving out the last one. If the proposed bounds hold, they tell us how large those effects can be and when changing market rules might help. The strongest results I checked hold in specific models, but the evidence does not establish how often these effects occur in real markets.

## Verdict

READY_WITH_MINOR_FIXES

Publish as an open working monograph after correcting the statements below. I found no fatal error in the central finite-entry or capacity calculations. The most consequential gaps concern which measure of trading capacity the proof permits and whether a proposed subsidy actually induces entry.

## Is the Research Sound?

Rapid revelation under fixed competition was already established by [Holden and Subrahmanyam (1992), abstract](https://host.kelley.iu.edu/cholden/Holden%20and%20Subrahmanyam%20%281992%29.pdf#page=2) (READ). The interesting step here is making participation respond to speed. RAN from Part I lines 3852–3900, with unit volatility, prior variance and deadline rate, bisection at spacing 10⁻⁶ gives monopoly profit 0.707106 and duopoly profit per buyer 0.00091830. At cost 0.1 only one enters under sequential entry. The respective errors are 0.33333456 and 0.0000021293. The second number explains why the entry rule matters.

RAN through Part II §45, DR6, steps 1–4, conditional on the supplied profit ordering. Exit of the last buyer loses at most 1−f₁, approaching 2/3. Direct exit from two or more loses less than 1/4 by the profit ratio. For a surviving buyer the split at 13/16 bounds the loss by the larger of 1312/2197 and 2360/3549, both below 2/3. Sharpness tunes cost near monopoly profit. It does not describe the vanishing-cost limit.

READ Part II §46 and the source archive’s ERRATA_PART1_V319.md as controlling. In particular, irreversible cancellation alone cannot support the per-date Law I claim in the frozen abstract. A buyer can tolerate a loss today to preserve tomorrow’s access.

## Headline Claims

Part I lines refer to umbrella.tex in monograph/arxiv-clean-src.tar.gz. Part II sections refer to the v31.9 PDF. Lean names omit namespaces. S means only propext, Classical.choice and Quot.sound, with no sorry dependency.

| Claim | Prose location | Lean theorem | Statement matches prose? | Axioms / sorry | Status (RAN/READ/UNVERIFIED) |
|---|---|---|---|---|---|
| I. Twice expenditure | I 131–137, 719–753, II §46.1 | LawICore.lawI_core_headline, twoState_tight_example, twoState_strict_example | Finite expected participation and quadratic demand. Completing the square gives half the weighted squared error. Public conditioning and contract timing require separate arguments. | S | RAN, tight 4=4 and strict 2<4 |
| II. Noise floor | I 1812–1884, 2231–2259 | LawIIFlowBridge.lawII_flow_bridge_headline, twoState_pos_cov_counterexample, EndToEndDiscreteMarket.end_to_end_pricing_error_floor | Finite demand and covariance inequalities plus a separate binary market. Neither derives the continuous entropy bound. | S | RAN cores, READ continuous argument |
| III. Profit descent, ceiling and entry | I 3852–3950, 4064–4083 | LawIIIMonotonicity.agg_strict_anti, pi_strict_anti, oligopoly_ceiling, LawIIISPE.lawIII_spe_headline | Roots supplied to ceiling proof. Finite game assumes decreasing profits. Symmetric mixing alone does not count all subsets. | S | RAN duopoly limiting root 0.530365033700, ceiling 1.836609063785 |
| IV. Cube and collapse | I 5125–5155, 5330–5345, II §46.3 | LawIVCapCore.vcrit_cube_eq, Phi_le_Fc, cap4_free_entry_exact_attainment_iff, w5_params | Peak and cubic identity match. Attainment theorem assumes lower-branch feasibility and a root. Inactivity requires outside selection. | S | RAN |
| Invisible flow | II §1.4.2 A.1–2 | InvisibleRentCore.d02_stability_identity | Algebra assumes nonzero denominators and variance identity. Brownian law is constructed in A.1 and assumed in A.2. | S | RAN identity, READ filtering |
| Disclosure loss | II §45 DR6 | Unbundled per DR6 closing note | Prose only | UNVERIFIED | RAN conditional derivation |
| Causal threshold 3.000235 to 5.224701 | II T4PP-G2(c), causal phase boundary | DuncanKailathCausal.sample_wg0_quartic_unique | Example coefficients (1,2,1,−1,−1) establish uniqueness for one polynomial | S | RAN example, thresholds UNVERIFIED |
| 800 negative tiles | README finding 2 | RationalPartitionG3.checkChain_enclosure_neg_real | Requires actual enclosure on each tile | S | RAN Python partition and five mutations, enclosures UNVERIFIED |

## Findings

| ID | Priority | Location | Issue | Evidence (RAN/READ) | Suggested Fix |
|---|---|---|---|---|---|
| 1 | P1 | I 1837–1843, 1870, 1914–1918, 2016–2029, 2243 | Flow table substitutes E[T²] for the general capacity bound Q̄. | RAN LawIIFlowBridge.lean 399–408. Equal weights, T=(1,3), error magnitudes (1,2) give 18.5 versus 12.5. Q̄=9 works. This refutes the substitution argument, not the dynamic conjecture. | Print Q̄ in the table and specify when the second moment suffices. |
| 2 | P1 | I 1945, 2251–2259, 2467–2475 | Combining two limsup inequalities cannot establish the displayed liminf. Even the subsequence display retains global upper limits. | READ definitions and inference. A lower bound on the largest accumulation point need not constrain the smallest. | Apply the finite-horizon entropy and flow bounds along the same minimizing subsequence and control the endpoint term, or state limsup. |
| 3 | P1 | II §45.7 DR5 opening rule and (d) | Exact subsidy leaves the second buyer indifferent. | RAN π₂−k+(k−π₂)=0. The stated weak-inequality case selects one buyer. The two-buyer welfare calculation therefore lacks implementation. | Select entry at equality explicitly or add a strictly positive o(k²) premium for bounded markup and state an infimum. |
| 4 | P1 | II §45 DR0′ proof, DR4(a), LawIIISPE.lean 64–77 | Infinite pools are included but backward induction starts with the last buyer. The binomial proof also needs finite active support. | READ. Countably many identical positive independent mixing probabilities imply infinitely many entries almost surely. | Separate finite pools, limits of finite games and actual infinite games. Define infinite-count payoffs and prove finite support if retaining the latter. |
| 5 | P2 | II §1.4.2 A1, A.1(3), A.2 | Allowed zero parameters cause undefined divisions. | RAN a=Σ=0 gives γ=0. Integrating V′=−αV² gives log(1+αV₀H)/α. With V₀ also zero, u²/v is 0/0. | Add the limiting formula and handle v=0 separately. |
| 6 | P2 | II §19.6.2.5–6 | Composition explains the sign reversal. Attributing every unmatched observation to short lifetime requires exclusion records. | RAN 6,953 versus 4,374 implies Brier ≈0.12686 for the 2,579 omitted contracts. Matched change is −0.01557. | Report missing quotes, age and matching exclusions separately. |

## Coverage and What Remains Unverified

AI referee, [human-ref] = 0. Reviewed 2026-12-23 at 649bc88d050c300e2f76634d22781e5be5b545ee. RAN in a disposable archive with copied dependencies matching the manifest, Lean 4.36.0 (611c117b), arm64 macOS. LEAN_NUM_THREADS=5 lake build exited 0, “Build completed successfully (18393 jobs).” All 71 targets built with 186 module-system warnings. A comment-stripped search across 79 Lean files found no sorry, admit, axiom, native_decide, unsafe, @[extern] or @[implemented_by]. RAN lake env lean --stdin with 17 #print axioms checks and an explicit two-player game with profits 2,1 and cost 1.5. For the flow headline a singleton with unit weight, tolerance, order and error, T=V=C=a=1, c=2, s=σ_z=2 gives zero covariance and 4<16.

RAN verification/validate_claims_registry.py including seven negative controls and verify_g5_loc_band_repaired.py with mpmath 1.4.1. Part II §44.6 reproduced 20/20 Regime II and 0/20 Regime I, live upper bound 0.0109828038513762880167850. Comparing 346 formatted bounds to exact binary endpoints found no inward rounding. The baseline is supplied in upstream/verify_gaussodd_iv_ub.py 75–76 and another interval imported at driver line 473. Their derivations remain UNVERIFIED.

RAN w99_ncsr_205_merged.json ambiguity count and w133_ncen_probe.json 30–32 arithmetic, 10,557/11,688 = 90.3234%, 1,131 unresolved. Raw SEC linkage, prediction-market timestamps, look-ahead and filtering remain UNVERIFIED. I examined the four laws and disclosure arguments most closely, sampled filtering, numerical and empirical sections, and did not open the review archive, most web pages or every proof body. The surveillance multiplier, remaining appendices and broader priority claims remain UNVERIFIED.
