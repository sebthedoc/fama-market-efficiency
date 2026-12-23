# W135 Independent Audit of Open Working Monograph v31.3 (570 pp.)

- Date: 2026-12-23
- Auditor: Fable (member `w135-fable-v313-audit`), acting as adversarial mathematical referee and publication editor
- Frame: scientific correctness, novelty discipline and absence of overclaims. Not journal publishability. No proposal to narrow the package.
- Workspace: `wave135-fable-v313-audit/` only. All audited directories were read, never written. No pushes, no commits.
- Compute: the 0.07 s G5 verifier was re-run from an instrumented copy inside this directory (9 runs, under 1 s total). Nothing else was executed to completion (see §6, validator).
- `[human-ref] = 0` still holds: this audit is an AI review, not a human referee sign-off.

## 1. Verdict

**READY_WITH_MINOR_FIXES**

No certified PASS status has to be withdrawn. Every numerical certificate I re-derived or re-ran reproduces. The fixes below are textual: one factually wrong regulatory citation (4 places), one Lean scope sentence that says more than the Lean file does (2 places), wrongly directed rounding of two certified bounds (2 places), headline endpoints that predate the W130 correction term, and a version/page-count mismatch between `docs_ready/` and the v31.3 PDF. Fixes F1–F3 and F7 should be applied before public release; F4–F6 are strongly recommended in the same pass; F8 is cosmetic.

One point is not a text fix and should be stated in the release rather than hidden: the T4PP-G5 `CERTIFIED_PASS` certifies the interval evaluation of an explicit bound. The analytic inequality behind the new drift-discrepancy term is a three-line prose sketch, is not in the PDF, and is not formalized. Regime II tolerates an error of about five orders of magnitude in that inequality. Regime I tolerates a factor of about 22. See §3.

## 2. What was verified and holds

| Check | Result |
|---|---|
| SHA-256 of the three PDFs vs `MANIFEST_V313.json` / W134 report | match (`47ad14f5…`, `d81a0a90…`, `8ff1824f…`) |
| Page accounting | 570 = 1 + 183 + 386, confirmed with `pdfinfo` |
| `out/txt/p2_v313.txt` vs fresh `pdftotext` of Part II standalone | byte-identical |
| `UNCONDITIONAL_PASS` leaks | 0 on cover, 0 in Part II |
| Stale markers in Part II (`88.75`, `H_0* = 146`, pre-W130 Lean totals `31,501` / `1,888` / `189/189`, `/Users/`, `<redacted-username>`) | 0 hits each |
| Lean totals arithmetic | 31,501 + 393 = 31,894 lines; 31,040 + 393 = 31,433 active; 1,498,753 + 17,301 = 1,516,054 B; 1,888 + 32 = 1,920 decls; 189 + 7 = 196 mutations. All consistent on cover, PDF keywords, §43, §44.1, §44.4 |
| `RationalPartitionG3.lean` | SHA `cce0c755…` matches; 393 lines; 32 `theorem` declarations counted; no `sorry`/`axiom`/`native_decide` in the source |
| T4PP-G1 ledger percentages | 80.178 + 13.199 = 93.377; + 5.408 = 98.785; + 1.215 = 100.000; areas sum to 27.95. `g1_ledger_v31.json` in W134 is byte-identical to the W129 source |
| T4PP-G3 linkage | 10,557 / 11,688 = 90.3234% |
| Claims registry | 5 active claims, 106 source bindings, 6 retired; 5/5 canonical SHA-256 recomputed by me and matching |
| W130 G5 verifier | local copy identical to upstream `.rct-incoming/m5-v32-g5-filter-loc/` apart from the output filename; re-run reproduces 20/20 + 20/20, worst `-5.82761266958e-5` and `-4.22990838672e-5`, drift discrepancy `[9.712432649253792e-23, 9.712432649253795e-23]` |
| T4P-G1…G5 and T4PP-G1…G5 statuses across cover, §42.3, §43, §44.1–44.8 | mutually consistent; open items (full-A domination, `z > 0`, Region D, random-P / simultaneous minimax, held-out common-b) are tagged `[OPEN]` everywhere they appear |
| W133 note scope | "ceiling" is correctly qualified by "without separate Form 485BPOS/497 … parsing" in §41 and §44.1 |

## 3. Item (2): is the W130 G5 certificate airtight?

### 3.1 Interval-arithmetic layer: sound, with two formal nits

The band proof evaluates one closed-form expression for `dUB_L4(eps)/eps` on each rational box with `mpmath.iv`. Every operation used is inclusion-isotone, the side conditions (`arg_kb_tilt < 0.5`, `arg_lin_L16 < 0.5`, `eta_opt_L4 <= eta_max_level`, `eps > 0`) are asserted on every box, contiguity is checked in exact `Fraction` arithmetic, and all `1/eps` reset terms are inside the box evaluation. The dependency problem can only widen the result.

Robustness (my re-runs of the instrumented copy `g5_rerun_instrumented.py`):

- The subdivision is not load-bearing. With a single box per band both regimes still pass (`-5.8227e-5` and `-3.4577e-5`). The "20/20" figure is a presentation choice, not a tight requirement.
- Dominant terms at `eps = 2e-13` (per eps): linear `-2.3276e-4`, cross-L4 `+1.4956e-4`, Pinsker `+2.3e-6`, drift discrepancy `+4.9e-10`.

Two places where the code is not strictly outward-rounded. Both are numerically irrelevant (slack of 20 orders of magnitude or more) but should not be described as fully outward-rounded:

1. The certified slopes `s1` are imported from `w122_audit_g5_final.json` as 21-digit decimal strings (`mp.mpf(str)`), which were printed with round-to-nearest. The upper endpoint can be low by up to about `5e-25`. Padding both endpoints by `1e-20` leaves every box passing with unchanged displayed margins.
2. `kee_0_L1 = mp.iv.mpf(sum(...))` sums `mpf` values in the `mp` context (nearest rounding at 125 digits) before re-entering `iv` at 90 digits.

### 3.2 The 234 s drift discrepancy `9.7124e-23`

The number is correct as an evaluation of

`drift_disc = C_IV * sqrt(T_ab / (2 sigma^2)) * (1 + ||K_F||_L1) * (1 + eps Lip(phi_R)) * hellinger_reset_L2(34) * exp(3 G_16 / 2)`

with `hellinger_reset_L2(34) <= 2.5642e-23`. Consistency check: the W130 pointwise bound `dUB_L4.hi = -1.6077069764e-17` differs from the W122 value `-1.6077166897e-17` by exactly `9.7124e-23`, so the term is added and nothing else moved.

The subtle gap is analytic, not numerical. The script's docstring says it "explicitly derives" this bound; it does not, it evaluates it. The only derivation is `.rct-incoming/m5-v32-g5-filter-loc/M5_G5_LOC_BAND.md` §1 item 3, one sentence ("conservatively bounding the 3-block growth without inter-block contraction gives …"), and that same file still marks the item `[OPEN] (pending upstream files)`. The PDF (§44.7) contains the number but not the inequality. What a referee would need written down:

- (a) Why a bound on the c-projected mean gap at time `a` controls the drift gap at every later `t` in `[a, b]`. The natural argument is non-expansion of expected KL between two filters driven by the same observations, followed by the same Hellinger step at time `t`. This is not stated. A pathwise argument through `exp(F_e t)` would instead need the full-vector gap and `sup_t ||exp(F_e t)||`; the script computes `sup_Etau_frob` but does not use it here.
- (b) Under which measure the L2 norm is taken, and that `exp(n G_16 / 2)` is the right change-of-measure cost over `n` active blocks.
- (c) The `eps Lip(phi_R)` term multiplies a gap in the first state coordinate, while `hellinger_reset_L2` bounds the c-projection. The mismatch is suppressed by `eps <= 1.2e-11` and cannot matter numerically, but the norms should match in the text.

How much the result depends on that inequality (multiplying the drift term by a constant `k` in my instrumented copy):

| Regime | passes at | fails at | headroom |
|---|---|---|---|
| II `[1.5e-13, 2.5e-13]` | `k = 1e5` (worst `-1.86e-5`) | above about `1.4e5` (extrapolated) | about 5 orders of magnitude |
| I `[0.8e-11, 1.2e-11]` | `k = 20` (worst `-5.1e-6`) | `k = 1e4`; linear extrapolation puts the break near `k = 22.6` | factor of about 22 |

So Regime II is robust to any reasonable repair of the constant. Regime I is not fragile, but a factor of 22 is small enough that the lemma should be written out before the Regime I band is called closed without qualification. Note also that Regime I uses `T_ab = 2 T_w = 7 s`; the "234 s" figure belongs to Regime II only.

Conclusion for item (2): the enclosure is airtight as arithmetic. The claim "common-continuation obligation closed" rests on an unwritten lemma. Recommended wording in F6.

### 3.3 Reporting issues that follow from the certificate

- The threshold `1.608e-17` is the W122 margin `1.60771669e-17` rounded up, so it is slightly larger than the margin it stands for, and larger than the final W130 margin `1.60770698e-17`. The `<<` comparison is unaffected.
- `w130_g5_loc_band.json` stores each `lo`/`hi` as a string of the form `"[v, v]"` (acknowledged in the W130 note). Machine consumers of the registry binding should be warned.
- `reset_cost_total` is computed in the verifier and never used. Harmless; the reset terms enter individually.

## 4. Item (3): does `RationalPartitionG3.lean` match the prose?

The formal statements are correct and say what the W130 Lean report says:

- `checkChain` requires `a = lo`, `a < b`, `m < 0` and recursion to `hi`; `checkChain_iff` gives the exact `Bool`/`Prop` equivalence with `IsChain`.
- `checkChain_enclosure_neg_real`: for a verified chain with `lo < hi`, if `D x <= t.2.2` for all real `x` in each tile, then `D x < 0` on `[lo, hi]`. The hypothesis on `D` is explicit and external.
- Section 4 instantiates this for tile 217 `[3817/20000, 1909/10000]` with margin `-2154087429/10^20`, and for the 3-tile chain 216–218. Six rejection witnesses are proved.

What the Lean file does not do: it does not contain the 800-tile list, so `checkChain` is never evaluated on the canonical 800 tiles inside Lean. That check is done by `check_g3_800_lean.py`, an exact-`Fraction` Python mirror. The W130 report §4 and `docs_ready/results-lean.html` state this correctly. Two places in the PDF do not (fix F2).

Nits in the Lean file itself (no effect on correctness): the header docstring cites `sumWidths_eq`, but the theorem is named `checkChain_sumWidths`; the header says "5 mutation classes" while six witnesses follow.

## 5. Item (1): PDF findings

### F1 (fix before release). Wrong Form N-CEN item number, 4 places

The PDF says index-fund tracking difference is reported in "Form N-CEN Item C.7". In the SEC's own N-CEN data documentation (`sec.gov/files/ncen_readme.pdf`, text extract kept in `ext_ncen/ncen_readme.txt`), the index-fund fields are Item C.3.b (`IS_INDEX` at C.3.b; before/after-fee return difference under C.3.b.ii; standard deviation of daily difference under C.3.b.iii). Item C.7.a–t is reliance on rules (10f-3, 12d1-1, …, 18f-4). The substantive claim (tracking difference is reported for index funds only) is supported; the item number is not. W133's own blueprint already uses "Item C.3" for `isIndexFund`, so the source report contradicts itself.

- Cover, row "Ch. 12": `C.7 index-only` → `C.3(b) index-only`
- §41 note (p2 txt line 69530), §44.1 note (line 69893), §44.8 item 4 (line 70303): `Item C.7` → `Item C.3(b)`
- Same sentence, §41 and §44.1: no N-CEN XML was inspected (0 files cached; W133 ran offline). Replace "confirmed … while SEC Form N-CEN Item C.7 reports" with "confirmed 0/296 `returnInfo/othInd` tags in cached Form N-PORT-P XMLs (37 CIKs); by the published Form N-CEN schema (no N-CEN filing was fetched), Item C.3(b) reports tracking difference for index funds only".
- Upstream `wave133-t5-ncen-probe/W133_NCEN_PROBE.md` line 23 and `probe_ncen_gap.py` lines 351, 401 carry the same error (read-only for me).

### F2 (fix before release). Lean #53 scope, 2 places

- Cover, row "Part C, Ch. 7": `(incl. #53 RationalPartitionG3.lean: 800/800 G3 tiles checked, worst tile … discharged in Lean)` → `(incl. #53 RationalPartitionG3.lean: checker soundness and worst tile [3817/20000, 1909/10000] proved in Lean; 800/800 tiles checked by exact-Fraction Python mirror)`
- §44.8 "Closed" item 2 (line 70300): `Lean #53 RationalPartitionG3.lean checking the 800 canonical T4P-G3 tiles` → `Lean #53 RationalPartitionG3.lean (partition-checker soundness; worst tile 217 and tiles 216–218 discharged in Lean; all 800 canonical tiles checked by the exact-Fraction Python mirror; the per-tile enclosure of D remains an external hypothesis)`

### F3 (fix before release). Certified bounds rounded in the wrong direction, 2 places

The certified upper bounds are `-5.82761266958029e-5` and `-4.229908386720082e-5`. Displaying them as `-5.828e-5` and `-4.230e-5` states a stronger bound than was certified.

- Cover, T4PP-G5 row: `worst −5.828 × 10^-5` → `worst ≤ −5.827 × 10^-5`; `worst −4.230 × 10^-5` → `worst ≤ −4.229 × 10^-5`
- §44.7 table (lines 70189, 70191): same two replacements. The registry already rounds correctly (`-5.8276e-5`, `-4.2299e-5`).

### F4 (recommended). Headline discrete endpoints predate the W130 term

§44.7.1 lists W124 "archived" endpoints, and it labels them as archived, which is honest. But the same numbers are the only endpoints shown under the W130 `CERTIFIED_PASS` badge, and they do not include the drift-discrepancy term that W130 says is required. With the W130 formula:

| Point | Archived (W124) `UB_W5_L4.hi` | W130 formula `UB_W5_L4.hi` | Source |
|---|---|---|---|
| Regime II, `2e-13` | `0.010982803851376283922833111` | `0.010982803851376283922930236` (`dUB.hi = -1.6077069764e-17`) | stored in `w130_g5_loc_band.json` |
| Regime I, `1e-11` | `0.0109828038513756900903505` | `0.0109828038513757131659724` (`dUB.hi = -5.8683402770e-16`) | my re-run only, not in any W130 artefact |
| Regime I, `5e-12` | `0.0109828038513758108951297` | `0.0109828038513758339707515` (`dUB.hi = -4.6602924850e-16`) | my re-run only |

In Regime I the correction is `2.3e-17`, about 3.8% of the claimed improvement, visible at the 16th significant digit. All points still pass. Add after the §44.7.1 endpoint note: "These archived endpoints predate the Wave 130 common-continuation term. Including it, Regime II eps* = 2e-13 gives UB_W5_L4.hi = 0.010982803851376283922930236; the Regime I endpoints weaken by 2.3076e-17 and remain strictly below UB_W53." The two Regime I values above should be regenerated by the W130 owner before being quoted as certified; I list them as my own re-run.

### F5 (recommended). Two small display items in §44.7 and the cover

- `9.7124e-23` is below the certified upper endpoint `9.712432649253795e-23`. Write `≤ 9.7125e-23`, or keep the bracket and drop the rounded figure.
- `<< 1.608e-17` → `<< 1.6077e-17` (see §3.3).

### F6 (recommended). One scope sentence for T4PP-G5 in §44.7, and one registry entry

Add to §44.7 after the drift-discrepancy bullet: "Scope: Wave 130 certifies the outward-rounded evaluation of the bound drift_disc = C_IV sqrt(T_ab / (2 sigma^2)) (1 + ||K_F||_L1)(1 + eps Lip(phi_R)) hellinger_reset_L2 exp(n G_16 / 2). The inequality itself (propagation of the washout gap through the common continuation) is a prose argument, not formalized and not externally refereed. The Regime II band tolerates a factor of about 1e5 in this term and the Regime I band a factor of about 22."

In `claims_registry_v32.json`, `CLM-G5-LOC-BAND-01` has `open_obligations: []`. Add the same obligation there. `CLM-LEAN53-G3CHECK-01` likewise has none; add "per-tile enclosure of D is an external hypothesis; 800-tile conformance is checked by the Python mirror, not in Lean".

### F8 (cosmetic)

- Cover footer: "Staged in wave134-v313-final-sync/" is an internal staging path on the public cover.
- Part II names internal directories (`wave1xx-…/`, `.rct-incoming/…`) 29 times. Fine if the public repository ships those directories under those names; otherwise they dangle.
- `W132_CLAIMS_REGISTRY.md` contains `file:///Users/<redacted>/…` links (not in the PDF; relevant only if that file is published).
- The Lean docstring nits in §4.

## 6. Item (4): parity with `wave132-docs-ready-stage/docs_ready/`

### F7 (fix before the site is published alongside v31.3)

`docs_ready/` was staged in Wave 132, before the Wave 134 build, and still describes v31.2.

| Item | v31.3 PDF | `docs_ready/` |
|---|---|---|
| Edition | v31.3 | "v31.2" (4 occurrences, `goals.html` lines 36, 83, 170) |
| Total pages | 570 | "569" in `index.html`, `results.html`, `method.html`, `implications.html`, `finding-5-verification.html`, `goals.html`, `README.md` |
| Part II pages | 386 | "385-page addendum" in `index.html:45`, `method.html:28` |
| Lean totals (53/52, 31,894, 1,920/1,920, 196/196) | present | present, consistent |
| T4PP-G5 `CERTIFIED_PASS`, `9.7124e-23`, 20/20 bands | present | present; band worst values correctly rounded (`-5.8276e-5`) |
| T4PP-G5 headline endpoints | W124 archived, labelled as such | same W124 values shown under the W130 badge with no archive label (`results.html:196, 373`, `goals.html:220`, `finding-4-tails-and-stealth.html:347`, `results-iv.html:336`, `README.md:57`); apply F4 |
| Lean #53 wording | overstated in 2 places (F2) | correct ("Python exact-Fraction mirror confirming 800/800") |
| W133 N-CEN / N-PORT-P note | present | absent (acceptable; if added, use Item C.3(b)) |
| `claims_registry_v32.json` | present | absent (acceptable) |
| Ledger 98.785% / 93.377%, Broad 90.32%, G3 800/800 | present | present, consistent |
| `/Users/`, `file://`, `UNCONDITIONAL_PASS` | 0 | 0 |

Surgical fix: in the 7 files that carry the page count or edition (`index.html`, `results.html`, `method.html`, `implications.html`, `finding-5-verification.html`, `goals.html`, `README.md`), replace `v31.2` → `v31.3`, `569` → `570` where it is the page count (the string also occurs inside unrelated numbers such as `0.009115690105`; do not replace blindly), `385-page` → `386-page`. Leave `goals.html:170` ("Verified fixed in Edition v31.2") as a historical statement. `TIER4_GOALS_VISION.md` still carries internal wave tags, as the W132 report already advises.

### Registry validator

I verified the registry's five SHA-256 bindings and its counts directly. I did not obtain a completed run of `validate_claims_registry.py`: started from `.rct-incoming/w132-claims-registry/` it had not finished after 120 s and I stopped it under the zero-heavy-compute rule. The "6/6 negative controls rejected" figure is therefore taken from the W132 report, not reproduced by me. Its `ROOT`-relative source paths assume the remote swarm layout, so whoever publishes the registry should run it once from the location it will ship in.

## 7. Fix list in order

| # | Where | Fix | Priority |
|---|---|---|---|
| F1 | Cover; §41; §44.1; §44.8 | N-CEN `Item C.7` → `Item C.3(b)`; say the N-CEN part is schema-based | before release |
| F2 | Cover; §44.8 item 2 | Lean #53 proves checker soundness and the worst tile; 800 tiles are checked by the Python mirror | before release |
| F3 | Cover; §44.7 table | `-5.828e-5` → `≤ -5.827e-5`; `-4.230e-5` → `≤ -4.229e-5` | before release |
| F7 | `docs_ready/` (7 files) | v31.2 / 569 / 385 → v31.3 / 570 / 386 | before the site goes out with v31.3 |
| F4 | §44.7.1; six site locations | add W130-formula endpoints or mark the shown ones as pre-W130 | recommended |
| F5 | Cover; §44.1; §44.7 | `≤ 9.7125e-23`; `<< 1.6077e-17` | recommended |
| F6 | §44.7; registry | scope sentence and open obligations for G5 and Lean #53 | recommended |
| F8 | Cover footer; Lean docstring | cosmetic | optional |

After F1–F3 the PDF needs one rebuild; page count should not change (all edits are within existing lines; the cover must be re-checked for the single-page bbox limit, since F2 lengthens one cover row).

## 8. Files in this directory

- `W135_FABLE_V313_AUDIT.md`: this report
- `g5_rerun_instrumented.py`: copy of the W130 verifier with a term breakdown (`BREAK=1`), a drift multiplier (`DRIFT_MULT`), an `s1` pad (`S1_PAD`) and pointwise prints; writes only into this directory
- `txt/cover.txt`: text of the v31.3 cover page as extracted
- `ext_ncen/ncen_readme.txt`: text extract of the SEC N-CEN data readme used for F1
