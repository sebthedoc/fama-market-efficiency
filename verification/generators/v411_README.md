# Check programs of the new results of v41.1

Checks of statements in `monograph/new-results/`, in floating point unless said otherwise. They support the text.
Except `check_demand_constants.py` (interval arithmetic, part of the proof of Theorem N11.6), no proof rests on them.
The folders `v411_*` hold each program with its saved output (`.out`).

```sh
python3 -m venv .venv-v411 && .venv-v411/bin/pip install -r verification/requirements-v411.txt
cd verification/generators/v411_one_trader && ../../../.venv-v411/bin/python -B check_theta.py
```

Run a program from its own folder. `v411_completeness/check_ladder.py` takes a part as argument; the saved output is
that of `A1`, `A2`, `A4`, `A8`, `B` and `C` in this order. `v411_several_traders/entry_check.py` likewise: parts `1` to `5` in this order. Programs that call a convex solver may print a warning
about solver accuracy.
