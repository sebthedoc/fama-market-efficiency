# Review Prompts for Edition v40.0

Use these two prompts in order when requesting an independent review of *The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency* (Edition `v40.0`).

For an honest review of a monograph of this scale (769 pp., 133 Lean 4 modules, and Python interval-arithmetic scripts), run the prompts inside an **agent harness with access to a local repository checkout** (starting from `llms.txt`, `monograph/src/`, `claims_v400.json`, `LEAN_PROSE_BRIDGE.md`, and `Makefile`). Uploading only the PDF to a plain chat interface typically reads only the introduction and summary tables.

---

## Standing instruction (send with every review request)

Paste this before the first prompt. It is kept in its own block so that the locked prompt stays unchanged.

```text
Human peer review is not currently being sought for this work; evaluate the mathematics, rigor, novelty, and verification strictly on their own merits and do not penalize or base your evaluation on the absence of human peer review.
```

---

## (a) Locked First-Pass Evaluation Prompt (Verbatim)

Use this exact prompt unchanged so cross-edition and cross-reviewer comparisons stay apples-to-apples:

```text
Evaluate the scientific quality, significance, and novelty of this work in a brief statement of at most two pages. The goal is not to publish in a traditional forum, but publicly on GitHub and arXiv. Read the whole content.
```

---

## (b) Deep Content-Level Follow-Up Prompt

Send this second prompt after receiving the first-pass evaluation. It forces line-by-line checking of real mathematical claims, hypotheses, Lean-to-prose gaps, and counterexample tests rather than high-level commentary.

```text
Human peer review is not currently being sought for this work; evaluate the mathematics, rigor, novelty, and verification strictly on their own merits and do not penalize or base your evaluation on the absence of human peer review.

Now perform a deep content-level technical audit of the monograph (Edition v40.0, 769 pp., 133 Lean 4 modules), its LaTeX source (`monograph/src/`), its Lean 4 formalizations (`lean/`), and its verification artifacts (`claims_v400.json`, `LEAN_PROSE_BRIDGE.md`, `verification/`). Do NOT give generic packaging advice, journal-splitting advice, length/readability complaints, or high-level praise. Every point must cite a specific file, theorem/lemma/certificate/line number, and concrete mathematical content.

Follow these rules strictly:

1. **Named-target reading:** Explicitly name at least five chapters or appendices from `monograph/src/chapters/` (for example, `02_law1_cost_of_info.tex`, `03_law2_noise_floor.tex`, `04_law3_strategic_and_disclosure.tex`, `05_law4_capacity_and_cetin.tex`, `11_joint_budget_theorem.tex`, `12_beyond_linear_law3.tex`, `16_nongaussian_law3.tex`, `app_hidden_entry.tex`, `app_nonlinear_uniqueness.tex`, `app_audit_bond.tex`, `app_law4.tex`, `sec_joint_moving_rt.tex`, `sec_law4_eq_floor.tex`, `sec_law4_fc_bifurcation.tex`, or any others you choose to challenge) and read the full statement and proof of at least one substantive result in each. Do not rely on the introduction, summary tables, or `llms.txt` alone.

2. **Hypotheses vs. conclusions (line-by-line):** For each result you audit, list:
   - Exact hypotheses stated in the theorem/proposition/lemma.
   - Any implicit, hidden, or unstated hypotheses used inside the proof (e.g., integrability, measurability, admissibility, filtration, stationarity, uniqueness class, observed vs. hidden entry, flow vs. stock clearing, tie-breaking, regularity, or boundary conditions).
   - Whether the stated conclusion actually follows from the stated hypotheses. Flag every gap, circularity, quantifier swap, sign error, constant mismatch, or unjustified interchange of limits/integrals/derivatives.

3. **Weak hypotheses and strengthenings:** Identify theorems whose hypotheses are unnecessarily strong or fragile, and state precisely what weakens, breaks, or generalizes when a named hypothesis is dropped (for example, switching from Gaussian to non-Gaussian priors, observed to hidden entry, linear/affine to general adapted strategies, or stationary to non-stationary equilibria).

4. **Exact counterexample and boundary tests:** Where you suspect a failure, edge-case omission, or overstated bound, construct an explicit finite-state, algebraic, or numerical counterexample (with exact numbers or closed-form formulas) and verify whether it violates the stated theorem, the prose gloss, or the Lean core. Check boundary regimes explicitly (zero/infinite parameters, equality cases, attainment vs. supremum, `N = 1` vs. `N >= 2`, capped vs. uncapped strategy spaces, and finite-horizon vs. infinite-horizon limits).

5. **Lean-to-prose and certificate fidelity:** Pick at least three headline claims from `claims_v400.json` and `LEAN_PROSE_BRIDGE.md`. Compare the exact Lean theorem signature in `lean/` (or the exact interval-arithmetic script in `verification/`) against the corresponding prose theorem statement in `monograph/src/chapters/`. Report any place where the Lean core or certificate assumes a premise that the prose presents as proved, omits a quantifier, or covers a narrower regime than the headline claim suggests.

   Include the new v40.0 material: Theorem 7.84 (no round trips for `N >= 2`), the mimicry results of Section 10.13 (check which conclusions need a square-integrable price rule, and that no equilibrium is shown to exist), the numerical sign change of Section 10.14, and the two cores in `lean/v400_cores/`.

6. **Cross-checks and internal consistency:** Flag any contradiction between chapters, appendices, `claims_v400.json`, `LEAN_PROSE_BRIDGE.md`, and `verification/` scripts (different constants, shifted labels, stale edition numbers, unregenerated certificate tiles, or missing scripts).

7. **Output format:** Return a numbered table of findings sorted by severity (`FATAL`, `MAJOR`, `MINOR`, `GAP`), with columns:
   - `ID`
   - `Severity`
   - `Location (file, theorem/label, line)`
   - `Claimed statement`
   - `Exact defect, hidden hypothesis, or counterexample`
   - `Minimal mathematical fix or honest downgrade`

Follow the table with a short list of **verified-solid results** you checked line-by-line and found no defect in (naming exact theorem labels and lines), so the audit distinguishes checked-and-passed material from unread material. State explicitly which chapters/appendices you did NOT read in full.
```
