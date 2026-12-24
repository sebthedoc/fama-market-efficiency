# Check programs of the texts added in v41.2

They go with `monograph/new-results/` and `monograph/core-text/`; the programs of v41.1 are in the folders `v411_*`.
`check_charge_sharp.py` evaluates its two tables in exact rational arithmetic. In `v412_flat_score/`,
`flat_certify.py`, `best_score_certify.py` and `flat_consequences.py` check in interval arithmetic constants that are part
of the proofs of Corollary CH.9 and Theorems CH.11 to CH.13 of the core text, and `consequences_interval.py` checks the
five inequalities of Theorem N11.6 of the new results (assuming that the library exponential is accurate to 2e-15);
`best_score.py` is the floating-point search that they import. The others are in floating point and no proof rests on
them. Each folder holds a program with its saved output (`.out`); run it from its own folder with the
packages of `verification/requirements-v411.txt`.
