# The price is always dampened: 0 < C_G < 1

Source: Kyle, Obizhaeva, Wang, Review of Economic Studies 85(1), 2018. Equation numbers (A..) are theirs.

## Statement
Let N >= 3, tau_L >= 0 (the paper allows tau_H > tau_L >= 0) and all other parameters be positive. Let (A57)-(A62) hold with gamma_P > 0, gamma_S > 0 and Q = [[psi_nn, psi_nx],[psi_nx, psi_xx]] <= 0. Then 0 < C_G < 1, with C_G as in (A49).

Why this is their question. By their Theorem 3 every equilibrium with trade solves these equations with gamma_P, gamma_S > 0. Q <= 0 because a trader may stop trading for ever: with no inventory the value of that does not depend on the signals, and the equilibrium value may not be lower at any signals.
Only this direction (equilibrium gives a solution) is used; that a solution is an equilibrium is not needed.

## Notation (as in ../kow-existence/PROOF.md)
t_0, t_H, t_L are the square roots of tau_0, tau_H, tau_L; tau = tau_0 + tau_H + (N-1) tau_L; B = t_H + (N-1) t_L; g = alpha_G.
l = r/2 + g, C = l + tau, omega = C + l; h = t_H - t_L; Delta = ((N-2)/2) t_H - (N-1) t_L; j = N/(N-1);
P = t_H + ((N-2)/2) t_L + t_0^2 N/(2B); n_0 = 1/(1 + N t_0^2/B^2).
From the existence proof: with kappa > 0 (kappa is proportional to gamma_P psi_Sn^2) and T, d the trace and the root of the determinant of the positive square root K^{1/2},

    d^2 = C^2 l^2 + kappa (j l^2 + omega h^2),    T^2 = C^2 + l^2 + j kappa + 2d,
    e (C^2 + CT + d) n_0 = omega kappa B^2/(N-1),  e = CT - C^2 - d,

and the existence condition Delta > 0 holds, so t_H > t_L and h > 0.

## Step 1: a formula for C_G
Add the two equations for psi_Sn, (A58) and (A59), in the reduced form. The terms with gamma_S and with kappa cancel, and

    C_G = (r+g) N G / (2 B^2 D),   G = e n_0 N + omega B^2 > 0,   D = (N/2)(C^2 + d + rT/2) - omega B P.

## Step 2: what has to be shown
It is enough that X := 2 B^2 D - (r+g) N G > 0. Then D > 0, so C_G > 0, and C_G < 1.
Put s = C^2 + CT + d. Since r + g = r/2 + l and N tau - 2PB = 2 h Delta,

    s X / B^2 = N [ s (d - C l) - l j omega kappa ] + N (r/2) [ s (T - omega) - j omega kappa ] + 2 s omega h Delta.

## Step 3: the two brackets are not negative
Let R = sqrt(C^2 + j kappa) >= C. Dropping omega h^2 in d^2 gives d >= l R. Then T^2 >= (R + l)^2, so T >= R + l. Hence

    s >= C^2 + C(R + l) + l R = (C + R) omega,   d - C l >= l (R - C),   T - omega >= R - C,

and (C+R)(R-C) = j kappa. So s (d - C l) >= l j omega kappa and s (T - omega) >= j omega kappa.

## Step 4
The last term 2 s omega h Delta is positive, because Delta > 0 and h > 0. So X > 0. QED

## What it says
For t_H = t_L the two brackets are exactly zero. The whole gap between C_G and 1 comes from h = t_H - t_L, how much more a trader trusts his own signal than those of the others, and from Delta, how far disagreement exceeds what trade needs.

## The condition Q <= 0
It cannot be left out. The market N = 3, tau_H = tau_L = tau_0 = 1, r = A = alpha_D = sigma_D = 1, alpha_G = 9/8, sigma_G = 5/2 has a solution of (A57)-(A62) with gamma_P, gamma_S > 0 and C_G = 1. There Q is not <= 0 and the trader would do better never to trade, so it is not an equilibrium. (In Lean: `no_dampening_from_signs_alone`.)

## Check by computer
20,000 random markets with Delta > 0 and random kappa over 12 orders of magnitude, 60 digits: the identity of Step 2 to 1e-54, no violation of the lower bound for X in Steps 2 to 4 or of 0 < C_G < 1.
