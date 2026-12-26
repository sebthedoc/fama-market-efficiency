# Proof (Explicit Witness): `hk-two-radii`

The answer to Proskurnikov and Zabarianska (`arXiv:2611.21656v1`, Section 6.3, item 4) is **YES**.

## Witness (14 agents, 2 radii, minimal period 51)
We group 14 unweighted agents into 5 groups with multiplicities $w = [3, 1, 7, 2, 1]$ (summing to $14$):
- Group 0 (3 agents: `0, 1, 2`): fixed at $0$, radius $r = 1/8$.
- Group 1 (1 agent: `3`): radius $R = 9/17$.
- Group 2 (7 agents: `4..10`): radius $r = 1/8$.
- Group 3 (2 agents: `11, 12`): radius $R = 9/17$.
- Group 4 (1 agent: `13`): fixed at $1$, radius $r = 1/8$.

Agents in the same group start at the same position and have the same confidence radius, so by symmetry they occupy the same position at every time step $t \in \mathbb{N}$ and act as weight $w_g$ in every neighborhood average.

## Neighborhood sequence (only 4 distinct graphs)
- $t = 0..8$ (9 steps): $N_0 = \{0\}, N_1 = \{0,1,2,3\}, N_2 = \{2,3\}, N_3 = \{1,2,3,4\}, N_4 = \{4\}$.
- $t = 9$ (1 step): $N_0 = \{0\}, N_1 = \{0,1,2,3,4\}, N_2 = \{2,3\}, N_3 = \{1,2,3,4\}, N_4 = \{4\}$.
- $t = 10..44$ (35 steps): $N_0 = \{0\}, N_1 = \{0,1,2,3,4\}, N_2 = \{1,2,3\}, N_3 = \{1,2,3,4\}, N_4 = \{4\}$.
- $t = 45$ (1 step): $N_0 = \{0\}, N_1 = \{0,1,2,3\}, N_2 = \{1,2,3\}, N_3 = \{1,2,3,4\}, N_4 = \{4\}$.
- $t = 46..50$ (5 steps): $N_0 = \{0\}, N_1 = \{0,1,2,3\}, N_2 = \{2,3\}, N_3 = \{1,2,3,4\}, N_4 = \{4\}$.

## Exact periodic point & radii intervals
Solving the linear periodic closure equation $x(51) = x(0)$ for this neighborhood sequence gives a unique orbit up to affine scaling ($x_0 = 0, x_4 = 1$). Exact rational coordinates for all $t = 0..50$ share a single common denominator $D$ (143 digits), listed in `Main.lean`.

The exact open feasible intervals for the two radii are:
- $r \in (0.1219012040,\ 0.1287080766)$, which strictly contains $r = 1/8 = 0.125$.
- $R \in (0.5290358308,\ 0.5295790705)$, which strictly contains $R = 9/17 \approx 0.5294117647$.

All $51 \times 14 \times 14 = 9{,}996$ distance comparisons $|x_j(t) - x_i(t)| \le \rho_i$ vs. $> \rho_i$ are **strict**, with minimum margin $\approx 1.67306 \times 10^{-4}$.

## Independent verification
1. Python exact `fractions.Fraction` verification of the **standalone 14-agent unweighted** trajectory: exact closure at $t = 51$, minimal period $51$, all $9{,}996$ comparisons strict.
2. Lean 4.36 kernel verification in `Main.lean` via `decide` (no `native_decide`, no `sorry`, no new axioms), including the exact group-expansion lemmas `expand_nb_count` and `expand_nb_sum` connecting the 5-group orbit to the unweighted 14-agent update.
