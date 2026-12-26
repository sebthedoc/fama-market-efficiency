# Proof: XOR is hardest also when a guess must be made

26 December 2026. The same proof is checked in `Main.lean`; names in brackets are the lemmas there.

## Statement

Uniform distribution on the assignments of v_1, ..., v_n. A test of v_i gives the right answer with probability 1/2 + α_i, 0 <= α_i <= 1/2. After exactly k tests, chosen adaptively, the agent must guess the truth value of φ: payoff g > 0 if right, b < 0 if wrong. The complexity of φ is the least k for which some strategy has a positive expected payoff (infinity if there is none).

Theorem. If k tests are enough for XOR(v_1, ..., v_n), they are enough for every formula φ. So the complexity is maximal for XOR, and for its negation.

## 1. The value of a guess (`guess_value`)

After a sequence S of tests and outcomes let u_i(x) >= 0 be the probability of the outcomes of the tests of v_i when v_i = x. Write f(A) = +1 if φ(A) is true and -1 if not, Z = ∏(u_i(T) + u_i(F)), D_φ = Σ_A f(A) ∏ u_i(A_i). Up to the factor 2^{-n}, the better guess is worth ((g+b) Z + (g-b)|D_φ|)/2. For XOR, |D_XOR| = ∏|u_i(T) - u_i(F)| (`abs_sum_xor`).

## 2. Averaging over sign patterns (`spread`)

For an assignment s let D_φ(s) = Σ_A f(A) ∏ u_i(A_i xor s_i): the outcomes of v_i are read reversed when s_i = T. Then

(1)  Σ_s |D_φ(s)| >= 2^n ∏|u_i(T) - u_i(F)|.

Put l_i(F) = u_i(F), l_i(T) = -u_i(T), and E(s) = Σ_B f(B) ∏ l_i(B_i xor s_i). For one variable, Σ_{s_i} u_i(x xor s_i) l_i(y xor s_i) is u_i(F)² - u_i(T)² if x = y and 0 if not. Since f² = 1,

  Σ_s D_φ(s) E(s) = 2^n ∏ (u_i(F)² - u_i(T)²).

Also |E(s)| <= ∏ (u_i(T) + u_i(F)) = Z. Hence Z Σ_s |D_φ(s)| >= 2^n Z ∏ |u_i(T) - u_i(F)|. Divide by Z if Z > 0. If Z = 0, some u_i is zero at both values and the right side of (1) is 0.

## 3. From one strategy to 2^n strategies (`transfer`)

Let σ be a strategy for XOR. For each s let τ_s follow σ, but read an outcome o of a test of v_i as o xor s_i, and at the end guess the better value for φ. Because P(o xor s_i | v_i = x) = P(o | v_i = x xor s_i), each path of σ appears in τ_s with the weights u_i(x xor s_i). The number Z is the same for all s. Summing (1) over the paths of σ, with g - b >= 0:

  Σ_s payoff(φ, τ_s) >= 2^n payoff(XOR, σ).

So if σ has a positive expected payoff for XOR, some τ_s has one for φ, with the same number of tests. The negation of XOR has the same complexity as XOR: guess the opposite (`enough_not_xor`).

## 4. Two remarks, on paper only

- If all α_i > 0, the complexity is finite for every φ: with enough tests of each variable the probability of a right guess tends to 1, and g > 0.
- Here other formulae can tie with XOR, so the theorem for agents who may stay silent, that only XOR and its negation are maximal, does not carry over. Example: n = 2, α = (1/2, 1/2), threshold q = (b+g)/(2(b-g)) with 1/4 <= q < 1/2. For v_1 ∧ v_2 one test gives a right guess with probability 3/4 = 1/2 + 1/4 at best, which is not above 1/2 + q; two tests give certainty. So its complexity is 2, the same as for XOR.
