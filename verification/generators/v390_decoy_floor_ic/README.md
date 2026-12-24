# Push decoys, logarithmic variance rate, and incentive checks (Edition v39.0)

- `verify_decoy_floor_ic.py`: burst calculus, 16-filter exact Bayesian mixture price check,
  discrete-time closed-loop simulation, exact-tracking reduced-diffusion rate checks (`F / ln(1/F)`
  at both proof parameters and locally optimised parameters), speed-limit and Gaussian-coupling
  checks, always-fake and zero-impact deviation checks, coin-game payoffs, and Back hold benchmark.
- `verify_decoy_floor_ic.out`: stored output (40 checks, 0 failures).

All numbers are floating-point quadrature or Monte Carlo; none is an interval certificate.
