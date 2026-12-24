# Round trips on the transition path with a moving fundamental (Edition v40.0)

- `rtu_core.py`: the planar recursion, its inverse, the stationary state and its stable manifold.
- `verify_moving_rt_uniq.py`: identities and implications of the section on random one-step states, the
  scalar bound and the tridiagonal test on stable manifolds, the solution that violates the gap
  certificate (G1) with one insider, and the evidence on uniqueness.
- `ref/`: the Newton solver of the preceding edition, used for one cross-check.
- `verify_moving_rt_uniq.out`: stored output (35 checks, 0 failures; about two minutes on four cores).

All numbers are floating point. The violation of (G1) is not interval-certified.
