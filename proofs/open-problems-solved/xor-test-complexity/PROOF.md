# Proof: only XOR and its negation have maximal test complexity

26 December 2026. The same proof is checked in `Main.lean`; the names in brackets are the lemmas there.

## Statement

Uniform distribution on the assignments of v_1, ..., v_n. A test of v_i gives the right answer with probability 1/2 + α_i, 0 < α_i <= 1/2. Payoffs g > 0 > b with q = (b+g)/(2(b-g)) >= 0, that is g + b <= 0. The complexity of φ is the least k for which some strategy with k tests has positive expected payoff.

Theorem. The complexity exists for every φ. If φ is neither equivalent to XOR(v_1, ..., v_n) nor to its negation, its complexity is strictly smaller than that of XOR. So the formulae of maximal complexity are exactly XOR and its negation.

## 1. From strategies to sequences (`mem_enough_iff`)

For a sequence S of tests and outcomes let u_i(x) be the probability of the outcomes of the tests of v_i when v_i = x (u_i = 1 if v_i is not tested). The weight of S under A is the product of the u_i(A_i). Put

- σ_i = u_i(T) + u_i(F), δ_i = u_i(T) - u_i(F),
- Z(S) = sum over A of the weight = product of the σ_i,
- D_φ(S) = sum over A of the weight times +1 if φ(A) is true, -1 if false.

Guessing the better value after S is worth 2^{-n} ((g+b) Z + (g-b)|D_φ|)/2. A strategy with k tests has an expected payoff that is a sum over its outcome sequences, and a strategy may guess after one sequence only. So k tests are enough for φ if and only if some S of length k has

(1)  -(g+b) Z(S) < (g-b) |D_φ(S)|.

For XOR the sum factors: |D_XOR(S)| = product of the |δ_i| (`D_xor`).

## 2. A formula other than XOR has a pair of neighbours with the same value (`xor_or_not_of_forall`)

If the value of φ changed whenever one variable is changed, φ would be XOR or its negation. So there are a variable v_j and an assignment a with φ(a[j:=T]) = φ(a[j:=F]).

## 3. Fewer tests (`core`, `fewer_tests`)

Let S satisfy (1) for XOR, of length k. The left side is not negative, so every δ_i is nonzero; hence every variable is tested in S. Remove all tests of v_j. For a sign pattern s let S_s be the remaining sequence with the outcomes of v_i reversed for each i with s_i = T. Each S_s is shorter than S, and Z(S_s) = 2 ∏_{i≠j} σ_i for every s.

Take the numbers c(s) = ∏ c_i(s_i) with c_j(F) = 1, c_j(T) = 0, and for i ≠ j, c_i(F) = u_i(a_i), c_i(T) = -u_i(¬a_i). For i ≠ j

  Σ_{s_i} c_i(s_i) u_i(x xor s_i) = u_i(a_i)² - u_i(¬a_i)² if x = a_i, and 0 if x = ¬a_i.

So only the two assignments a[j:=T], a[j:=F] are left in the sum over A. They have the same sign, and

  |Σ_s c(s) D_φ(S_s)| = 2 ∏_{i≠j} |δ_i| σ_i.

Since Σ_s |c(s)| = ∏_{i≠j} σ_i, some s has

(2)  |D_φ(S_s)| >= 2 ∏_{i≠j} |δ_i|.

From (1) for XOR and |δ_j| <= σ_j, after division by σ_j > 0:

  -(g+b) ∏_{i≠j} σ_i < (g-b) ∏_{i≠j} |δ_i|.

Twice this, with (2), is (1) for φ and S_s. So φ needs at least as many tests fewer as v_j had in S, and that is at least one.

## 4. The complexity exists (`xor_enough`, `enough_nonempty`)

Test every variable m times, all outcomes T. Then |δ_i|/σ_i tends to 1 as m grows, and -(g+b) < g-b because g > 0. So (1) holds for XOR for a large m. For the other formulae use step 3. The negation of a formula has the same complexity as the formula (`enough_not`).
