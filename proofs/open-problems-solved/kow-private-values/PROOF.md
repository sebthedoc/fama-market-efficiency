# Conjecture 2 of Kyle, Obizhaeva and Wang (2018, Appendix C): the proof on paper

**Setting.** N >= 3 traders; r, A, alpha_D, sigma_D, alpha_G, sigma_G, tau_I, pi_J > 0. The unknowns are k > 0, Omega, tau_0, tau with (C4), (C9), (C10), and gamma_P, psi_SS, psi_Sn, psi_nn with (C65)-(C69). By their Theorem 7 an equilibrium with trade is a solution with gamma_P > 0 and gamma_S > 0. We add psi_nn <= 0 (step 0).

**Notation.** M0 = 1 + (N-1)/(1+k^2), R = r + alpha_G + tau, b' = r/2 + alpha_G + tau, y = psi_Sn, p = N(1+k^2)/(2(N-1)), x = p psi_nn, g = gamma_P (N-1)/(rA), so gamma_S = g psi_SS, and l = R (N - (N-2)k^2)/(2(N+k^2)).

**0. Why psi_nn <= 0.** At zero inventory and equal money the value is -exp(psi_0 + psi_M M + psi_nn h^2/2), h = H_n - H_{-n}. A trader without inventory may never trade, and that is worth the same at every h. If psi_nn > 0, the value falls without bound in h and never trading is better for large h. So an equilibrium has psi_nn <= 0. The authors choose the same root: "Take the negative root, which implies private signals have positive value" (p. C-23).

**1. Two of the equations.** (C22), (C4), (C9) give (tau_I^{1/2} + a^ tau_0^{1/2}) tau_I^{1/2} M0 = tau. The sum of (C67) and (C68) is then (C70), so y < 0. (C67) minus (C66) is (C71). What is left of (C67) is

  gamma_S = x - l.

**2. Only if.** gamma_S > 0 and x <= 0 give l < 0, that is k^2 > N/(N-2).

**3. The other two.** (C69) is g y^2 = 4 x (x - b')/p. (C65) is gamma_S (gamma_S + r/2) = g S with

  S = r^2A^2 sigma_D^2/(2(r+alpha_D)^2) + (1+a^^2+k^2) y^2/2 + ((1+k^2)/(N-1)+a^^2)(N-2)^2 y^2/8 - rA a^ sigma_D N y/(2(r+alpha_D)) + a^^2 (N-2) y^2/2.

Every term is non-negative because y < 0, and 4S > 2(1+k^2) y^2 > p y^2. Together: x is a zero of

  q(x) = (x-l)(x-l+r/2) p y^2 - 4 S x (x-b').

**4. If.** Let l < 0. Then q(l) = -4 S l (l-b') < 0 and q(0) = -l(-l+r/2) p y^2 > 0. There is a zero x in (l, 0). It gives psi_nn = x/p < 0, g > 0, gamma_S = x - l > 0, and all five equations hold. (The other zero is positive, since the leading coefficient of q is negative. So this is the only solution with psi_nn <= 0, as the authors found numerically. This remark is on paper only.)

**5. The two signs alone do not suffice in any market.** For every k one has l < b'. Then q(b') > 0 and q(x) -> -infinity, because 4S > p y^2. A zero x > b' gives a solution with gamma_P > 0, gamma_S > 0 and psi_nn > 0. By step 0 it is not an equilibrium.

**6. The weight k exists and is unique.** (C71) reads pi_J = H(k), with u = 1/Omega the positive root of u(u - b(k)) = sigma_G^2/sigma_D^2 and b(k) = 2 alpha_G + tau_I + (N-1) tau_I/(1+k^2). H is continuous, H(0) = 0, and H(k) >= const * k because Omega grows with k. H is strictly increasing: H^2 is a constant times k^2 (u - alpha_G + r)^2/u, and for k_1 < k_2 the inequality is reduced to two polynomial inequalities (`mono_core` in the Lean file). With s = (k_2^2-k_1^2)/(1+k_1^2), m = (N-1)tau_I/(1+k_2^2), d = u_1-u_2, q = u_2-alpha_G+r one has 0 < d <= m s, and (1+s) q^2 u_1 - (q+d)^2 u_2 is the sum of s q^2 u_2 + d q^2 - 2 q d u_2, s d (q^2 - m u_2) and d u_2 (m s - d), each non-negative.

**7. Exogenous form.** H is increasing, so k^2 > N/(N-2) if and only if pi_J > H((N/(N-2))^{1/2}). At that k, b = 2 alpha_G + (N/2) tau_I, Omega is (C46) and the bound is (C45).

**Numbers.** `check.py`, 1,500 random markets with 40 digits: the two forms of the condition and the existence of the solution agreed in all (746 with, 754 without), largest residual of the five equations 1.5e-29.
