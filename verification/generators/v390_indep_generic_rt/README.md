# Independent private signals at generic costs, and transition-path round trips (Edition v39.0)

- `indep_core.py`: market Kalman-Bucy filter, exact LQG best response (`K -> K+1` dimension law),
  balanced realisation, marginal capacity/precision costs, and best-response hierarchy.
- `rt_core.py`: exact tridiagonal chain recursion for `Q <= 0`, gap certificate, and transition
  identities.
- `jbs_core.py`: batch transition-path solver.
- `verify_indep_generic_rt.py`: validation at 9 closure points, 27-point hierarchy grid, 7 solved
  equilibria at generic costs (including `N = 4, 5` positive net rents and research-share checks),
  18-point capacity scan, 26 benchmark transition paths (including `Delta = 0.005` and `0.0025`),
  and 958 random transition economies.
- `verify_indep_generic_rt.out`: stored output (353 checks, 0 failures).

All numbers are floating point; none is an interval certificate.
