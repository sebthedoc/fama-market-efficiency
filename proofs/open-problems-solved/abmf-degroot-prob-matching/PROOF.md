# Adequate learning without probability matching: a counterexample to the conjecture of Arieli, Babichenko and Mueller-Frank

Written by an AI, 26 December 2026. The Lean file `Main.lean` in this directory states and checks Theorem 1 below in full, with the limit.

## 1. The model and the conjecture

Source: I. Arieli, Y. Babichenko, M. Mueller-Frank, *Sequential Naive Learning*. Two versions were read: arXiv:2101.02897v1 (8 January 2021) and the version dated 16 February 2024 on SSRN (abstract 3753401, 26 pages). The model is the same in both; where they differ it is said.

There are two states, 0 and 1, and two actions, 0 and 1. Agents act one after another. Each agent sees how many agents before chose 0 and how many chose 1, and a private signal `s` drawn from `F_ω` in state `ω`, independently across agents. The process starts from a record with at least one action of each kind (2021: the record (1,1); 2024: any record `(m,k)` with `m, k > 0`). Write `p(s)` for the probability of state 1 given `s` under the even prior.

An agent who sees a share `x` of actions 1 forms the prior `g(x)`, where `g : [0,1] → [0,1]` is increasing and continuous (*size-invariant* formation; `g(x) = x` is DeGroot, or proportional, formation). The agent then forms the posterior by Bayes' rule,

    y = p g(x) / ( p g(x) + (1 − p)(1 − g(x)) ),

and plays action 1 with probability `σ(y)`, where the *decision rule* `σ : [0,1] → [0,1]` is (weakly) increasing, continuous at 0 and 1, and left-continuous everywhere or right-continuous everywhere in between (`σ(y) = y` is probability matching). No symmetry is asked of `g` or `σ`.

*Adequate learning* (2021, Definition 2): for every information structure in which `F_0` and `F_1` are absolutely continuous with respect to each other, `P(a_t = ω) → 1`. *Universal asymptotic learning* (2024, Definition 2): the same for every information structure with `F_0 ≠ F_1`. The second asks more, since it allows signals that reveal the state.

*Observational equivalence to (id, id)*: conditional on each state the action process under `(g, σ)` has the same distribution as under `g = id`, `σ = id` (2021: the same chance of action 1 for every share, state and information structure).

The conjecture. 2021, Section 6, p. 20:

> "one may conjecture that observational equivalence with DeGroot prior formation paired with probability matching is a necessary condition for adequate learning within the class of size-invariant prior formation functions."

2024, Section 4, p. 15:

> "We conjecture that observational equivalence with proportional social belief formation paired with probability matching is a necessary condition for universal asymptotic learning within the class of size-invariant social belief formation functions."

## 2. The result

Let

    g(x) = x² / ( x² + (1 − x)² ),        σ(y) = √y / ( √y + √(1 − y) ).

Both are continuous and strictly increasing maps of [0,1] onto [0,1], so the pair meets every condition that either version sets.

**Theorem 1.** (i) For every information structure with `F_0 ≠ F_1`, every starting record with at least one action of each kind and every prior probability of the state, under the pair `(g, σ)` the probability that agent `t` plays the action equal to the state tends to 1. (ii) The pair is not observationally equivalent to (id, id). So the conjecture fails in both versions.

In words: the agent trusts the crowd more than DeGroot does (the prior odds are the square of the odds of the shares), and then plays action 1 less sharply than probability matching does (the odds of playing 1 are the square root of the posterior odds). The two changes cancel for the crowd and halve the weight of the private signal, and learning still happens under every information structure.

## 3. Proof

Fix an information structure. Let `ν = (F_0 + F_1)/2`, the law of the signal under the even prior. Then `F_1` has density `2p` and `F_0` has density `2(1 − p)` with respect to `ν`, `0 ≤ p ≤ 1`, `∫ p dν = 1/2`, and `ν(p ≠ 1/2) > 0` because `F_0 ≠ F_1`. Put `r = √p` and `q = √(1 − p)`, so `r² + q² = 1`.

**Step 1 (what the agent does).** For `0 < x < 1` the prior is `g(x) ∈ (0,1)`, the posterior is `p x² / (p x² + (1 − p)(1 − x)²)`, and `σ` turns it into

    A(x, s) = x r / ( x r + (1 − x) q ).

The denominator is positive since `r` and `q` are not both 0. A signal that reveals state 1 (`p = 1`) gives `A = 1`, one that reveals state 0 gives `A = 0`.

**Step 2 (the drift).** Let `f_1(x) = ∫ 2p A dν` and `f_0(x) = ∫ 2(1 − p) A dν` be the probabilities of action 1 at share `x` in state 1 and in state 0. Let

    d = ∫ (r − q)² dν = ∫ ( √p − √(1 − p) )² dν,

twice the squared Hellinger distance of `F_0` and `F_1`. Then `0 < d ≤ 1`, and for every `0 < x < 1`

    f_1(x) ≥ x + d x(1 − x),        f_0(x) ≤ x − d x(1 − x).                (1)

Proof. With `D = x r + (1 − x) q > 0`, these identities hold for all `r, q`:

    2r² A − [ 2r² x + x(1−x)(r² − q²) + x(1−x)(r − q)² ] = 2 x (1−x)² (r − q)² r / D ≥ 0,
    [ 2q² x + x(1−x)(r² − q²) − x(1−x)(r − q)² ] − 2q² A = 2 x² (1−x) (r − q)² q / D ≥ 0.

Integrate against `ν` and use `∫ 2r² dν = ∫ 2q² dν = 1` and `∫ (r² − q²) dν = 0`: (1) follows. `d > 0` because `r ≠ q` where `p ≠ 1/2`, and `d ≤ 1` because `(r − q)² ≤ r² + q² = 1`.

**Step 3 (learning in state 1).** Let `k` and `m` be the numbers of actions 1 and 0 on the record, `n = k + m`, `x = k/n`. In state 1 the next action is 1 with probability `f = f_1(k/n)`. Put `c = d/2`, `λ = (d − c)/(1 + c)`, so `0 < λ < 1`, and

    W(k, m) = m / (k − 1 + λ).

Claim: `f W(k+1, m) + (1 − f) W(k, m+1) ≤ (1 − c/n) W(k, m)` for all `k, m ≥ 1`.

Proof. With `a = k + λ` and `b = k − 1 + λ`, the right side minus the left side is `(1/b) [ f (m + a)/a − 1 − c m/n ]`, so the claim is `f (n + λ) n ≥ a (n + c m)`. By (1), `f n² ≥ k n + d k m`. And

    (k n + d k m)(n + λ) − a n (n + c m) = m [ n ( (d − c) k − λ − λ c ) + d k λ ] ≥ 0,

because `(d − c) k ≥ d − c = λ (1 + c)` for `k ≥ 1`.

By induction on the number of steps, the expected value of `W` after `t` steps from the record `(k_0, m_0)` is at most `W(k_0, m_0) ∏_{i<t} (1 − c/(k_0 + m_0 + i))`, which tends to 0 because the harmonic series diverges. Since `k − 1 + λ ≤ n`, the share of zeros `m/n` is at most `W`. So the expected share of actions 1 tends to 1, and the probability that the next agent plays 1, which is the expected value of `f_1(x) ≥ x`, tends to 1.

**Step 4 (state 0).** Swap the names of the two actions: the share of zeros `x' = 1 − x` moves with `f'(x') = 1 − f_0(1 − x') ≥ x' + d x'(1 − x')` by (1). Step 3 applies word for word. So in state 0 the probability that agent `t` plays 0 tends to 1.

The prior probability of the state only mixes the two cases. This proves (i).

**Step 5 (not equivalent).** Take two signals with `p = 4/5` and `p = 1/5`, each of probability 1/2 under the even prior. At `x = 1/2` in state 1 the pair `(g, σ)` plays 1 with probability `(4/5)(2/3) + (1/5)(1/3) = 3/5`, and (id, id) with probability `(4/5)(4/5) + (1/5)(1/5) = 17/25`. From the record (1,1) this is the chance of the first action, so the two processes differ in distribution. From another starting record the share 1/2 is reached with positive probability under both rules, so they differ there too (this last sentence is not in the Lean file). This proves (ii).

## 4. Remarks

1. Step 3 does not use the limit theorem for urns of Hill, Lane and Sudderth (1980), on which the proof of Theorem 1 in the source rests. It is a direct bound, and it gives a speed: the expected share of wrong actions is at most `W(k_0, m_0) ∏_{i<t} (1 − d/(2(k_0 + m_0 + i)))`, of the order `t^(−d/2)`.
2. The same Step 3 gives the sufficiency half of Theorem 1 of the source by another route, since for (id, id) the drift has the same form with another constant. Not written out here.
3. The pair of the theorem is one of a family: prior odds `(x/(1−x))^β` and decision odds `o^(1/β)`. Only `β = 2` is proved here; the others have not been examined.

## 5. What is not claimed

Which pairs `(g, σ)` learn under every information structure is not settled here: that question of the source stays open.
