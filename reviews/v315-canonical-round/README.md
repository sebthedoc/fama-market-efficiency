# Canonical v31.5 Review Round

This directory archives the three independent AI senior-referee audits executed against the consolidated public `main` snapshot at commit `14882944` (`148829441de65846e3871a34dcb50392eea6bb46`). These are AI audits, not human peer review (`[human-ref] = 0`).

- **Carbon** canonical `v31.5` report: `W147_CARBON_V315_CANONICAL.md` (verdict: `READY_WITH_MINOR_FIXES`, `P0 = 0`; audited `14882944` using the exact identical verbatim `../prompts/REFEREE_PROMPT_V315.md`, block SHA-256 `0be8f107b9a1af06be572d1462fc3b5257df56206b992744d60a118f49eddaef`).
- **Fable 5.2** canonical `v31.5` report: `W147_FABLE_V315_CANONICAL.md` (verdict: `HOLD` on packaging/sync items; audited `14882944` using the exact identical verbatim `../prompts/REFEREE_PROMPT_V315.md`, block SHA-256 `0be8f107b9a1af06be572d1462fc3b5257df56206b992744d60a118f49eddaef`).
- **Fable 5.2** full-repo audit: `W147_FABLE_FULL_REPO_AUDIT.md` (verdict: `HOLD` on repo-root/packaging blockers; audited full repo root at `14882944`).

## Remediation & Hygiene Notes

- All release blockers and precision items flagged by these three audits were fixed in commits `6f627642` (patched Lean `#43-#45`, standalone verification scripts, `docs/` PDF, packaging fixes) and `810efa44` (outward rounding of `lam_min >= 100.005487`, G5 point vs. full Regime II band maxima, `Item C.3(b)` registry rehash, root `README.md` `[human-ref] = 0` wording, and `docs/reviews.html` attribution).
- Real local host paths and usernames quoted in `W147_FABLE_FULL_REPO_AUDIT.md` were replaced with `<redacted>` / `<redacted-username>` placeholders. Mathematical content, numerical checks, and verdicts are untouched.
- External human peer review remains zero (`[human-ref] = 0`).
