# Round trips on the transition path with a moving fundamental (Edition v40.0)

- `rtu_core.py`: the planar recursion, its inverse, the stationary state and its stable manifold.
- `verify_moving_rt_uniq.py`: identities and implications of the section on random one-step states, the
  scalar bound and the tridiagonal test on stable manifolds, the solution that violates the gap
  certificate (G1) with one insider, and the evidence on uniqueness.
- `ref/`: the Newton solver of the preceding edition, used for one cross-check.
- `verify_moving_rt_uniq.out`: stored output (37 checks, 0 failures; about two minutes on four cores).

All numbers are floating point. The violation of (G1) is not interval-certified.

- `g1_range.py`, `g1_range.out`: the two ends of the range of the gap variance in which (G1) fails, by root
  search along the stable manifold: 284.27 and 8168.52. The line "violated for gamma_t between 285.4 and
  8142.0" in `verify_moving_rt_uniq.out` gives the outermost points of a grid inside that range.
