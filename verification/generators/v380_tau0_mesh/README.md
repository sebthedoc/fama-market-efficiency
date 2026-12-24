# Mesh, domain, seed and time-step study at the threshold benchmark (Editions v38.0--v39.0)

- `mesh_study.py`, `latfilt.c`: lattice Bayes filter and the runs of the mesh table.
  Compile the kernel first: `cc -O3 -shared -fPIC -o latfilt.dylib latfilt.c`.
- `mesh_main.out`, `mesh_main.json`: stored output and block means of all eleven runs (including
  quarter-mesh `dx = 0.00625` on `[-8, 8]` and halved time step `dt = 1.25e-4`).
- `verify_tau0_ceiling.py`, `verify_tau0_ceiling.out`: 21 verification checks on the eleven stored
  runs, kernel moment diagnostics, and the pooled `(20, 1.15)` estimate `0.56006 (0.00002)`.
- `scanB_dx.out`, `scanB_dx.json`: the earlier half-mesh runs quoted with the table.
- `delay_limit_check.py`, `delay_limit_check.out`: prices with and without delay on one path.

All numbers are floating point; none is an interval certificate.
