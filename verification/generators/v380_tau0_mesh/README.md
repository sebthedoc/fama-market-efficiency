# Mesh and seed study at the threshold benchmark (Edition v38.0)

- `mesh_study.py`, `latfilt.c`: lattice Bayes filter and the runs of the mesh table.
  Compile the kernel first: `cc -O3 -shared -fPIC -o latfilt.dylib latfilt.c`.
- `mesh_main.out`, `mesh_main.json`: stored output of the nine runs.
- `scanB_dx.out`, `scanB_dx.json`: the earlier half-mesh runs quoted with the table.
- `delay_limit_check.py`, `delay_limit_check.out`: prices with and without delay on one path.

All numbers are floating point; none is an interval certificate.
