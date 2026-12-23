# Canonical Final Referee Prompt (Edition v31.5)

This file holds the single, standardized, **verbatim** final referee prompt to be sent **identically** to every v31.5 referee: **Carbon**, **Fable 5.2**, and (only after explicit user authorization) **Astra**. Do not tailor, paraphrase, or edit the fenced block below between referees. Any edition-specific filenames or SHA-256 hashes may be supplied in a separate cover message outside the verbatim prompt, or verified directly from the manifest.

---

## Verbatim Referee Prompt

````text
You are an independent, adversarial senior referee auditing Open Working Monograph Edition v31.5 ("The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency", 570 pp. = 1 cover + 183 Part I frozen archive commit 58ec4a53 + 386 Part II addendum).

ROLE AND CONSTRAINTS
- Mode: STRICTLY READ-ONLY on all directories, PDFs, Lean 4 files, registries, docs/, docs_ready/, master, and live site/. Do not edit, rebuild, commit, or push anything.
- Compute: Zero heavy compute. You may inspect files, extract text, verify checksums, and run lightweight sanity checks only.
- Framing: This is an open monograph published on GitHub and arXiv as one unified, self-contained package with code, Lean 4 proofs, and logs. Do not recommend splitting it into journal papers or trimming for page limits.
- Epistemic rule: Do NOT flatter us and do NOT issue a blanket "breakthrough" or "unconditional" label. Never fabricate claims, bounds, or citations. Mark anything you cannot verify directly as UNVERIFIED. Preserve the distinction between [AI-peer-check], [indep-deriv], [Lean], [NUM], and [human-ref].
- Note: [human-ref] = 0. Your review is an AI senior-referee audit, NOT human peer review.

WHAT TO AUDIT

1. Final v31.5 PDF Monograph (cover, Part I boundary, Part II, manifest, Lean #1-#53)
   - Verify SHA-256 hashes, page accounting (570 pp. = 1 + 183 + 386), zero LaTeX/text corruption, zero undefined references, and zero /Users/ or file:// leaks.
   - Check internal consistency across the Cover, Part II summary/status tables, and detailed sections for all T4P-G1..G5 and T4PP-G1..G5 results.
   - Check Lean 4 suite accounting (#1-#53): 53 historical / 52 active modules (excluding retired #5), 31,894 total lines / 31,433 active lines, 1,920/1,920 declarations axiom-audited, 196/196 mutations killed, 0/0 errors/warnings, restricted strictly to {propext, Classical.choice, Quot.sound}.
   - Note that Part I (183 pp., frozen commit 58ec4a53) is preserved verbatim; verify that legacy tags in Part I are honestly disclosed and reconciled in Part II rather than misrepresented as newly rewritten.

2. Exact Scopes, Quantifiers, and Wording Safeguards
   Verify that EVERY item below is stated accurately, without overclaiming, dropping quantifiers, or rounding certified upper bounds in the wrong direction:
   - T4PP-G1 (2D area-conservation Ledger v3.2 on [0, 1] x [2.05, 30.0], 35 disjoint rects, 0 overlaps, exact area 559/20 = 27.95): 99.0739% non-OPEN must explicitly separate definite-sign 93.4827% (FEAS 80.1820% + INFEAS 13.3007%) from COLLAR_IFT 5.5912% and OPEN 0.9261% (0.258847). Confirm COLLAR_IFT is NOT counted as FEAS and that the analytic tail [0.85, 1.00] x [30.0, inf) stays outside the denominator.
   - T4PP-G5 (W143 repaired live executable filter-localization and band certificate, mp.iv.dps = 90, w143_g5_loc_band_repaired.json): L_on_tilt = 132.0; confirm the prior W130 canonical-Q drift discrepancy 9.7124e-23 (which omitted the open-loop e^{-34a} canonical-Q washout mean shift) is explicitly retired/superseded and replaced by the strictly more conservative live canonical-Q [a,b] bound drift_disc_ab.hi <= 2.6692e-18 (exact 2.66916247590468e-18), at-a TV <= 1.4248e-18 (exact 1.424789268715944e-18), total loc. penalty <= 4.0940e-18 (exact 4.093951744620624e-18, 3.93x below 1.6077e-17), and UB_W5_L4.hi(2e-13) = 0.0109828038513762880167849 < 0.0109828038513763; confirm STRICT-CS (64,256) and TV_to_CARE 2x algebra fixes are applied. Verify 20/20 contiguous rational subintervals per band with conservatively outward-rounded slopes: Regime II [1.5e-13, 2.5e-13] UNCONDITIONAL 20/20 worst <= -3.622e-5 (exact -3.622407792157998e-5; noting W135 cross-check 2.0339e-18 / -4.8106e-5); Regime I [0.8e-11, 1.2e-11]: 0/20 unconditional, CONDITIONAL_ON_W97_TW35 (depends on Wave-97 T_w = 3.5s tail weight; MUST NOT be labeled unconditional). Check whether discrete archived endpoints are clearly distinguished from repaired W143/W135-corrected values, and flag any overclaim if unformalized prose inequalities are presented as formally proved.
   - T4P-G3 (continuum certificate): 800/800 PASS on exact [9/50, 11/50] (measure 1/25, gap = 0/1, OPEN = 0, annulus_area = 0, max D_ub.b = -2.154087429e-11) PLUS the conservative 22 duplicate boundary-pair note (822 raw rows deduplicated to 800 canonical tiles; 18 pairs differ in max_D_ub_b; both values archived and the conservative larger upper bound reported; worst tile [0.19085, 0.19090] outside discrepancy strip [0.20100, 0.20190]).
   - T4P-G2(1) Hotfix 0: audited at dps = 65 (scoped to localized impulse on [0, 1], stationary two-sided observations), z_fin.a = 7.64367770238848146 > z_B* = 7.64361909970277173, margin +5.860e-5 (+5.860268571e-5 with L^2 Cauchy-Schwarz cross-cost and (1+t) Chernoff lower tail).
   - T4P-G4 (finite-H): repaired unconditional threshold H_{0,star}* = 160 (L_0* = 80.0; H = 159 fails at +9.1683e-10 > 0; r_loc = 0; lam_min >= 100.005488).
   - T4PP-G3 (empirical N-CSR linkage + W133 probe): merged Broad 90.32% (10,557/11,688; 0/1,141 unmapped; 3/8 verified Manski < 0; 6/8 row LP < 0; common-b LP 7/8 < 0 with [P5, P95] fallback and 8/8 < 0 pure / unrestricted cancellation) PLUS the W133 offline honest NO on Form N-CEN Item C.3(b) (NOT Item C.7): 0/296 returnInfo/othInd tags in cached Form N-PORT-P XMLs (37 CIKs), and schema-based note only (no N-CEN XML fetched) that Item C.3(b) reports tracking difference for index funds only; zero-heuristic ceiling without separate Form 485BPOS/497 prospectus parsing.
   - T4PP-G4 (bounded clawback & Pareto): F_{H^2}* deters 2p_max_defl by 1,009.4x dG; MUST NOT claim bounded clawback vs. 1/B is refuted. Check Szego dual (dv_sm >= -0.0143127, dG <= +0.0303224) and confirm random-P / simultaneous minimax stay tagged [OPEN].
   - Lean #53 scope wording (RationalPartitionG3.lean): confirm the text says Lean #53 proves partition-checker soundness (checkChain_iff, checkChain_enclosure_neg_real) under explicit external per-tile enclosure hypotheses and discharges worst tile 217 ([3817/20000, 1909/10000]) and tiles 216-218 in Lean, while the 800/800 canonical tiles are checked by the exact-Fraction Python mirror (check_g3_800_lean.py), NOT evaluated inside Lean itself.
   - [human-ref] = 0: confirm zero external human peer review is stated plainly everywhere and never implied.

3. claims_registry_v32.json and docs_ready/ Consistency
   - Inspect claims_registry_v32.json (including CLM-G4-FINITEH-160 and CLM-T4PPG3-NCSR-9032, corrected superseded_by links for RET-H0-STAR-146 and RET-BROAD-8875, retired 9.7124e-23 G5 drift bound, SHA-256 verification, and open_obligations). Check for any version drift (e.g., whether Ledger v3.2 vs. v3.1 numbers or repaired G5/Lean #53 open obligations match v31.5).
   - Inspect the staged docs_ready/ companion site for:
     * 0 stale numbers (e.g., 569 pp., 385-page addendum, 47 modules, H_0* = 146, pre-v3.2 98.785% / 93.377% / 1.215%, 88.75%, retired 9.7124e-23, v31.2/v31.3/v31.4 presented as current).
     * 0 overclaims (no UNCONDITIONAL_PASS, no Regime I labeled unconditional, no blanket "Tier 4 Verified" / "VERIFIED TODAY" without edition attribution).
     * 0 /Users/ or file:// leaks.
     * 0 internal wave tags (wave NN / Waves NN) in public-facing pages.
     * Honest attribution of Back (1992) / Kyle (1985) and prior AI reviews (differentiating pre-canonical audits from this v31.5 round).

REQUIRED OUTPUT STRUCTURE (exact headings, no omissions)

## Verdict
One exact token only on the first line: READY_TO_PUBLISH | READY_WITH_MINOR_FIXES | HOLD
Follow with 2-4 concise sentences justifying the verdict.

## P0/P1/P2 Findings Table
| ID | Priority | File / Page / Line | Exact Issue | Concrete Fix | Verification Needed |
|---|---|---|---|---|---|
(Use P0 = release blocker / mathematical or factual falsehood, P1 = substantive scope/consistency/rounding defect, P2 = minor/cosmetic hygiene. If none in a category, state so explicitly.)

## Verified Claims Check
Concise table confirming each audited item above (PDF/Lean totals, T4P-G1..G5, T4PP-G1..G5, W133 N-CEN Item C.3(b), Lean #53, [human-ref]=0, claims_registry_v32.json, docs_ready/) as PASS, PASS_WITH_QUALIFICATION, FAIL, or UNVERIFIED with the exact evidence checked.

## Remaining Honest Limits
Bullet list of genuinely open mathematical, empirical, formalization, and review limits (including [human-ref] = 0, unformalized prose inequalities, Wave-97 T_w = 3.5s tail weight behind Regime I, partial-ID/regulatory ceilings, and any [OPEN] goals).

## Top-3 Post-Release Note
Exactly 3 prioritized, concrete items for post-v31.5 work (theory, formalization, or empirical follow-up).
````
