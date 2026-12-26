# Debt and bubble under aggregate uncertainty (Hirano and Toda, arXiv 2508.16002v3)

## 0. The statement that answers the sentence (fixed before the proof, 26 December 2026)

The sentence (Section 6, p. 36): "With aggregate uncertainty, government debt can be safe while land is risky, so
the two are no longer perfect substitutes. Hirano and Toda (2025b) show that land overvaluation remains necessary
with aggregate uncertainty, but extending the debt–bubble equivalence and the welfare results to that setting
remains open."

We read it as: do Lemma 2.2 and the debt clause of Theorem 2 hold when there is aggregate uncertainty, land is
risky and the government rolls over one-period *safe* debt at zero primary balance (D_{t+1} = R_t D_t, R_t the safe
rate known at t), everything else as in the paper?

* Lemma 2.2, first claim: "an equilibrium with positive infinite debt rollover exists if and only if the
  corresponding economy without government debt has a bubbly equilibrium."
* Lemma 2.2, second claim: "every issuance D0 ∈ (0, B0] is feasible", with the same allocation and interest rates.
* Theorem 2: every equilibrium is asymptotically bubbly and Pareto efficient, and for every D0 ∈ (0, B0] there is
  a rollover equilibrium with the same allocation.

The stochastic setting is the one the sentence points to, Hirano and Toda (2025b) (arXiv 2307.00349v4, Section 4.1):
two-period overlapping generations, one cohort of mass one born each date, utility
(1−β) log c_y + β E_t log c_o, one unit of labour when young and none when old, land in unit supply held by the
initial old, output F(A_H H, A_X X) with F neoclassical and elasticity of substitution above one (Assumptions 1
and 2), and E Σ (A_H/A_X)^{1/σ−1} < ∞ (their (4.7)). Government debt is added as in Section 2.4 of 2508.16002.

## 1. Answer

1. **The "if" direction and "every D0" are false.** There is such an economy, satisfying Assumptions 1, 2 and (4.7)
   of 2025b and Assumptions 3, 5 and Ra < Gr < G of 2025a/this paper *on every path*, in which the equilibrium
   without debt is unique, bubbly (the bubble is at least half the land price in every state) and conditionally
   Pareto efficient, and in which **no equilibrium with D0 > 0 safe debt exists at all**.
2. So the debt clause of Theorem 2 fails under aggregate uncertainty, while its other conclusions hold in this economy.
3. **The "only if" direction survives.** A rollover equilibrium gives an equilibrium without debt whose bubble is
   at least D > 0 (consolidation).
4. **The exact condition.** With complete one-step markets, let B be the bubble of an equilibrium without debt and
   M the compounded safe rate along the history (M = 1 at date 0). Safe debt D0 can replace part of the bubble with
   the same allocation if and only if D0·M(h) ≤ B(h) at every history h. Every D0 ∈ (0, B0] can, if and only if
   B(h) = B0·M(h) at every h, that is, the bubble itself is riskless.

5. **Efficiency in the whole model of 2025b** (any β in (0,1), any F, any shocks): the equilibrium is conditionally
   Pareto efficient (3.5). Its overvaluation under (4.7) is their Theorem 1.

Not claimed: anything for general (non-log) preferences under uncertainty.

## 2. The economy

A history h is a finite string of L/H; |h| is its date. Each child has probability 1/2, shocks independent.
F(x, y) = ((√x + √y)/2)² (CES, elasticity σ = 2). A_X = 1, A_H(h) = s(h)², where s(∅) = 4 and
s(hb) = s(h)·g(|h|, b), g(t, L) = 2, g(t, H) = 2(t+2)/(t+1).

Competitive factor prices at H = X = 1: wage w = s(s+1)/4, land rent r = (s+1)/4.

Assumptions on every path: s(hb)/s(h) → 2 and w(hb)/w(h) → 4 (the shocks die out), so G = 4, Gr = 2, Ra = 0
because the old have no income; λ = s² gives Assumption 5. Σ (A_H)^{−1/2} = Σ 1/s ≤ 1/2 (s at least doubles).

## 3. Proofs

### 3.1 No debt: unique equilibrium, bubbly
Scaling the whole portfolio, the young's saving S solves max (1−β) log(w−S) + β log S + const, so S = βw
whatever the returns. Take β = 1/2. With x = 1: P = w/2, unique. It is optimal (concavity).
One-step state price of child c: m = β c_y/((1−β) c_o') = (w/2)/(w_c/2 + r_c) ≤ w/w_c.
Fundamental value V = lim V_K, V_0 = 0, V_{K+1}(h) = E m (r_c + V_K(c)). By induction V_K(h) ≤ w(h)/s(h):
m (r_c + V_K(c)) ≤ (w/w_c)(r_c + w_c/s_c) = 2w/s_c ≤ w/s, since r_c/w_c = 1/s_c and s_c ≥ 2s.
So V ≤ w/4 and B = P − V ≥ w/4 = P/2 > 0.

### 3.2 No safe debt
In an equilibrium with debt the young hold x = 1 and d = D(h). Scaling gives P^e + D = w/2 at every h. The first
order condition in d, with old consumption at child c equal to P^e_c + r_c + R D = w_c/2 + r_c (because
D_c = R D), gives 1/R = E (w/2)/(w_c/2 + r_c) ≤ E w/w_c. Put u_b = w_{hb}/w_h. Then
u_L/u_H = g_L (g_L s + 1)/(g_H (g_H s + 1)) ≤ g_L/g_H = (t+1)/(t+2), t = |h|, and
R ≥ 2/(1/u_L + 1/u_H) = u_L · 2/(1 + u_L/u_H) ≥ u_L · (1 + 1/(2t+3)).
Along the path LLL…, D_t/w_t therefore grows by at least 1 + 1/(2t+3) at each date, and
Π_{k<t}(1 + 1/(2k+3)) ≥ 1 + Σ_{k<t} 1/(2k+3) → ∞. But P^e > 0 requires D_t < w_t/2. So D0 = 0. ∎

### 3.3 The exact condition
P^e := P − D satisfies the land pricing recursion P^e = Σ q (P^e_c + r_c) automatically, because D = Σ q D_c for
safe debt (D_c = R D, Σ q = 1/R). A nonnegative solution of the recursion is at least V (induction on V_K).
So P^e ≥ 0 forces D ≤ P − V = B. Conversely D ≤ B gives P^e ≥ V ≥ 0. With complete markets the consolidated
position has the same payoffs and cost, so budget sets and allocation are unchanged.
For "every D0 ∈ (0, B0]": take D0 = B0, so B ≥ B0 M everywhere. f = B/M satisfies f(h) = Σ (q R) f(c) with
positive weights summing to one, and f ≥ f(∅). So, by induction from the root, f(c) = f(∅) at every child. ∎

### 3.4 Efficiency
A reallocation moves τ(h) from the young to the old alive at h. The initial old need τ(∅) ≥ 0, generation h needs
(1/2) log(c_y − τ) + (1/2) E log(c_o(c) + τ(c)) not lower, c_y = w/2, c_o = w/2 + r. Put z = τ/c_o. Since c_o ≥ c_y
and τ < c_y, z < 1. The condition gives E z(c) ≥ E log(1 + z(c)) ≥ −log(1 − τ/c_y), and if z(h) > 0 the right side
is at least z(h) + z(h)²/2. So some child has z(c) ≥ z(h) + z(h)²/2; iterating, z(h_k) ≥ z(h) + k z(h)²/2 → ∞,
against z < 1. So z ≤ 0 everywhere. Then z(∅) = 0, and 0 ≤ E z(c) with all z(c) ≤ 0 gives z(c) = 0, and so on:
τ ≡ 0. ∎

### 3.5 Efficiency for every β, F and shocks
(Derivation first written by the reader of statements, checked and put into Lean by the solver.) c_y = (1−β)w,
c_o = βw + r (Proposition 1 of 2025b). Move τ_t from young to old, y = τ/c_y < 1, z = τ/c_o, so
−1 < z < c_y/c_o ≤ (1−β)/β. Generation t not worse off: β E_t log(1+z') ≥ −(1−β) log(1−y), hence
β E_t z' ≥ −(1−β) log(1−y). Where τ > 0, the right side is at least (1−β)(y + y²/2) and y ≥ βz/(1−β), so
E_t z' ≥ z + β z²/(2(1−β)). Hence if P(z_t ≥ ε) > 0 then P(z_{t+1} ≥ ε + cε²) > 0, c = β/(2(1−β)), and by
repetition z passes its bound. So z ≤ 0 everywhere. The initial old give z_0 = 0; where z_t = 0,
E_t z' ≥ 0 with z' ≤ 0, so z' = 0. ∎ Unequal treatment inside a cohort and waste reduce to this by concavity of log.

## 4. Remarks
* With constant probabilities of a permanent high or low growth factor (any i.i.d. non-degenerate growth) the same
  argument works, with a fixed factor above one instead of 1 + 1/(2t+3). The vanishing shocks are used so that the
  paper's limit conditions (Assumptions 3 and 5) hold literally on every path.
* If the government may issue state-contingent debt D = θB, the equivalence is the known one (compare Hellwig and
  Lorenzoni 2009). The failure is about safe debt, which is what the sentence names.

`check.py` checks the inequalities of 3.1 and 3.2 in exact rationals on a small tree.
