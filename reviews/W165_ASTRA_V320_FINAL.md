## What This Is and Why It Matters

Someone has to pay to learn what an asset is worth. If trading on that knowledge pays too little, researchers may leave and prices may become less accurate. This book asks how large the remaining errors must be, when faster trading makes them worse, and whether anyone watching trades can detect profitable deviations. Reliable answers would help exchanges assess changes in trading speed and disclosure. Several calculations hold under the book’s assumptions, but the evidence does not establish a universal limit for real markets.

## Verdict
READY_WITH_MINOR_FIXES

Publish as a conditional theory and an open working monograph after correcting the numerical enclosures and public interpretations below. I found no central mathematical failure in the portions checked. The public package supports independent verification of selected proofs and calculations, with substantial gaps in empirical reproduction.

## Is the Research Sound?

READ the frozen Part I subject to the cover and Part II §46. The §46.1 correction is essential. RAN its two-period example. Gains of ½ and 2 against fees of 1 each leave total surplus ½, yet the first date loses ½. Irreversible exit cannot establish pointwise participation. The finite proof sums individual surplus after completing the square (LawICore.lean:134–151,440–509).

RAN the key disclosure calculation in §45.4. With t the square root of the monopoly root, substitution gives f₁=(1+t−t²)/(t²(1+2t)). The numerator decreases and denominator increases on (1/√2,1), giving limit ⅓. The other jumps are bounded by ¼ or by max(1312/2197,2360/3549) under I5. Thus the ⅔ supremum comes from losing the last entrant. It does not describe the cheap-entry limit.

READ [Caldentey and Stacchetti, p. 245](https://pages.stern.nyu.edu/~rcaldent/papers/Abstract-Econometrica-InsiderTrading.pdf) on random-deadline trading and [NBER working paper 22893, p. 12](https://www.nber.org/system/files/working_papers/w22893/w22893.pdf#page=12) on Brownian aggregate order flow in equilibrium. The distinctive questions here concern endogenous entry and deviations at fixed capacity. In A.1, subtracting the private filter estimate makes the projected drift vanish. Fixed quadratic variation then gives the noise law. The price cancellation separately needs public conditioning and integrability. Priority beyond these comparisons remains UNVERIFIED.

## Headline Claims

S means RAN `#print axioms` with only propext, Classical.choice and Quot.sound, no sorry. Lean locations use file stems under lean/cited/standalone or lean/modules. Status applies only to the indicated check.

| Claim | Prose location | Lean theorem | Statement matches prose? | Axioms / sorry | Status (RAN/READ/UNVERIFIED) |
|---|---|---|---|---|---|
| Cost floor | Part I M, II §46.1–2 | LawICore:702 lawI_core_headline | Finite expected inequality given individual participation. No dynamic contract reduction | S | RAN |
| Noise floor | MU, §46.5–6 | LawIIFlowBridge:667 lawII_flow_bridge_headline | Finite flow bound assumes response bound and nonpositive covariance. Filtering and subsequence argument external | S | RAN core |
| Profit descent and ceiling | II §15.0.4.2 | LawIIIMonotonicity:776,824 oligopoly_ceiling, lawIII_strict_monotonicity_headline | Yes for specified roots, positive scales, every q in (0,1). Root existence proved | S | RAN |
| One entrant, ⅓ versus zero | Part I E, II §45 | LawIIISPE:66–95,171,673,758 lawIII_spe_headline | Strict cost window and count-based pure strategies. Vspe defines ⅓. The limit requires separate analysis | S | RAN game, READ limits |
| Disclosure jump | II §45.4 | No bundled DR6 proof, §45.4 closing note | Conditional on I1–I5 | — | RAN algebra |
| Cubic and collapse | CAP, §46.3 | LawIVCapCore:524,725,1073 vcrit_cube_eq, no_informative_profile_of_F_gt_Fc, cap3_monopoly_eq_vcrit | Yes for the envelope and monopoly root. Substituting V₀=Σ/(2a) gives V₁³=2kV₀². No dynamic adjustment theorem | S | RAN |
| Invisible profit and delayed evidence | II §1.4.2.2, A.1 | InvisibleRentCore:507 witness5_alt_beats_comm, EvidenceDecayCore:469 W_rev_strictAnti | Payoff comparison and decay only. Neither proves Brownian path-law equality | S | RAN cores, READ A.1 |
| Tail reversal | II §42.1 | H2EllipticalReversal:437 witness5_nu_crit_exists_in_613_614, DuncanKailathCausal:328 w5_duncan_kailath_iQ_exact | Coarse (6.13,6.14) crossing and Fisher value, separate from physical thresholds | S | RAN cores, thresholds UNVERIFIED |
| Minimax and 800 tiles | II §44.4 | OddMinimaxCeiling:512 bracket_crossing_with_antitone, RationalPartitionG3:246 checkChain_enclosure_neg_real | Conditional on endpoint values or enclosures | S | RAN |
| Forecast and fund panels | II §§19.6.2,41.1 | MurphyDecomposition:495 weighted_paired_dm_eq_delta_brier, SeriesConsistentCancel:444 w104_all_8_cancel_strictly_neg | Identity and signs of supplied intervals only | S | RAN summaries |

## Findings

| ID | Priority | Location | Issue | Evidence (RAN/READ) | Suggested Fix |
|---|---|---|---|---|---|
| 1 | P1 | README.md:9, docs/index.html:35, Part I abstract lines 141–165 | Real-world impossibility exceeds every-equilibrium claims within specific classes. | READ. Positive spending, finite precision or costly capacity do substantive work. | State the conditions in the opening. |
| 2 | P1 | docs/falsification.html:147–156, II §42.1 | The page treats obedience below 5.2247 as a refutation while the book leaves 3, 4 and 5 indeterminate. Matching a bet-arrival exponent also does not test insider-count elasticity to cost. | READ the proposed tests. RAN 1−(0.306873/0.859109)²=87.24%, a loss of squared sensitivity, not a measured information share. | Separate failure to certify from impossibility. Label exponent parallels as analogies. |
| 3 | P1 | II §15.0.4.2 endpoints, LawIIIMonotonicity:42–51 | Claimed outward intervals collapse to incorrect singletons. C₂ exceeds 1.8366090637847935676661651 and C₃ falls below 1.097460787199764811987653676. | RAN 220 rational bisections on ((n+1)r−1)²−r³(1+(n−1)r)² from 1/(n+1) to 2/3. Compared C²=r(1+√r)²/(1−r) by squaring at both endpoints. | Extend C₂ upward and C₃ downward one last place. Regenerate all derived intervals. Rounded headlines survive. |
| 4 | P1 | II §44.4, OddMinimaxCeiling:426–435,483–521 | The reported width 7.80e−31 cannot be independently recovered from the public Lean result. | READ literal gap constants and width 0.2. RAN theorem assumes matching endpoint values and antitonicity. | Ship the Krawczyk calculation and distinguish its precision from the Lean bracket beside the number. |
| 5 | P2 | II §19.6.2.1, §9.7.0.3 | Adjacent score components invite reconstruction of the raw score. | RAN 0.00265−0.22086+0.24735=0.02914 versus 0.02892. Earlier text specifies binning. | Label the binned components locally. |

## Coverage and What Remains Unverified

AI referee, [human-ref] = 0. Reviewed 2026-12-23 at ae6e18bd0748e12968a6a406f9a0b0285abc83d9. RAN in disposable copies. Stopped the redundant cold build and used cached dependencies with fresh project targets. Lean 4.36.0 (611c117bfa), Mathlib fc4f59e5. `lake build` exited 0, “Build completed successfully (18393 jobs).” All 71 targets built with 186 module advisories. Searched all 79 Lean sources for sorry, admit, axiom, native_decide, unsafe, @[extern], @[implemented_by]. No active hits. Checked 21 declarations via stdin, including LawICore:658–678 tight and strict examples. Applied the headline to the tight economy with costs ½ and 1½, both sides 4. LawIVCapCore:1257 supplies equilibrium brackets. LawIIISPE:66–95 admits N=2, profits 2,1,0 and cost 1½.

RAN README:82–84 with mpmath 1.4.1. Registry passed 132 bindings and rejected seven controls. G3 passed 800 tiles, zero gap, worst upper −2.154087429e−11, six mutations rejected. G5 reproduced 20/20 versus 0/20 and upper 0.0109828038513762880167850 (verify_g5_loc_band_repaired.py:904–977). G1 ledger rectangle sums gave 93.4827% definite, 35 rectangles, no positive-area overlaps. READ W120 and W106 summaries only. Original quadrature and tile generation UNVERIFIED.

RAN §19.6.2 quartile weighting (Kalshi 0.028916), matched Polymarket change −0.01557 and implied unmatched score 0.12686. W99 linkage_summary and merged verdict yield 90.32% Broad, 76.66% Style and one of eight intervals negative throughout. Both coverage gates fail. Raw selection, timestamp leakage, exclusions, inference and W104 optimization remain UNVERIFIED.

Examined the listed algebra, disclosure proof and public checks in depth. Sampled continuous-time arguments, empirical tables and site pages. Did not open prior reviews, most ancillary proofs individually, or the full bibliography. No independent audit of every kernel constant or historical mutation.
