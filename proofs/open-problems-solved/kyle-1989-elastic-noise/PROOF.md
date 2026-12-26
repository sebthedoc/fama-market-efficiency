# Kyle (1989) with noise demand z - eps p: proof on paper

**Claim.** N informed, M uninformed, N + M >= 1, risk aversion rho_I, rho_U >= 0, tau_v, tau_e, sigma_z^2 > 0. For EVERY eps > 0 there is exactly one symmetric linear equilibrium, except when N = 0, rho_U = 0 and M >= 2 (then none). Kyle suspected it for small eps.

Notation: n = N-1, f = n b^2/(n b^2 + s), g = N b^2/(N b^2 + s), s = sigma_z^2 tau_e; t_I = tau_v + tau_e + n tau_e f, t_U = tau_v + N tau_e g; G = N gI + M gU + eps, R = G - gI, T = G - gU.

**Equations (N >= 1).** From optimality for every signal and every residual supply:
(1) b (t_I + rho_I R) = tau_e (1-f) R; (2) gI = b t_I/tau_e - f R; (3) gU (t_U + rho_U T) = T (t_U - g tau_e G/b); 2/R + rho_I/t_I > 0, 2/T + rho_U/t_U >= 0; b > 0; intercepts zero.
Put h = 1 - f - b rho_I/tau_e and k = h - f. Then R = b t_I/(tau_e h), gI = k R, G = R (1+k), M gU = R (1 - n k) - eps.

**Signs.** (a) R < 0 gives -1 < k < -f, so G < 0, gU < 0, but (3) then makes gU > 0. So R > 0, h > 0, G > 0. (b) gI <= 0 gives g tau_e G/b >= g t_I/f > t_U, so gU < 0. If T < 0, then gU = G - T > 0, so gI > 0, so T = N gI + (M-1) gU + eps > 0. So T > 0. (c) 1 - n k >= 0: otherwise gU < 0, but g tau_e G/b < t_U, since t_I/tau_e = tau_v/tau_e + 1 + n f, (1 + n f)(1+k) - N h = (1-f)(1 - n k) < 0 and g (1+k) <= f + k.

**Uniqueness.** With b: f, g, t_I, t_U rise, h and k fall; R, G/b = (t_I/tau_e)(1 + (1-f)/h) and G rise; gU and q = gU/T rise. Write (3) as tau_v q - tau_v + g tau_e (G/b - N(1-q)) + rho_U gU = 0. At a solution K = G/b - N(1-q) > 0 (for q <= 0 by the equation, for q > 0 by the identity in (c)). So the left side is larger at any larger b.

**Existence (M >= 1).** Multiply (3) by h^2: continuous in b >= 0, negative at 0. Up to the point where h = 0 (or for b large if h = 1 always) either T reaches zero, where it is positive, or it is positive near the end. M = 0: R(1 - n k) = eps, the same argument.

**N = 0.** gU (tau_v + rho_U T) = tau_v T, T = (M-1) gU + eps: a quadratic with one positive root if rho_U > 0; gU < 0 impossible.

Known before: Vives (2011) for N = 2, M = 0, rho_I = 0 and for N = 0, M >= 2, rho_U > 0.
