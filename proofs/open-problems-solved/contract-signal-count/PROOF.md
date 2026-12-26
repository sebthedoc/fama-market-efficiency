# Proof: the number of signals is the number of states

Notation: d states, prior μ. For a signal s put w_k = μ(k) π(s given k), a vector in R^d.

## d signals are enough

Take a feasible mechanism with signals s, contracts p^s, actions a(s). Let v_s in R^d be the vector
w of signal s and V_s the principal's utility earned on s. The incentive constraints of s and V_s
are linear in π(s given ·). Multiplying the column π(· given s) by λ_s ≥ 0 therefore keeps the
constraints of s and multiplies V_s by λ_s. The result is a signalling scheme exactly when
Σ_s λ_s v_s = μ.

λ = 1 satisfies this. If more than d of the λ_s are positive, the corresponding v_s are linearly
dependent: Σ z_s v_s = 0 with z ≠ 0 supported on them. Signs can be chosen so that Σ z_s V_s ≥ 0 and
some z_s < 0. (Where this needs the sign with z ≥ 0, every signal with z_s > 0 has v_s = 0 because
v ≥ 0, so V_s = 0 and Σ z_s V_s = 0; the sign can be turned.) Move λ along z until a first weight
reaches zero. The value does not fall and the support shrinks. In the end at most d signals remain.
In a state of prior zero send one of them.

This is the Carathéodory argument of Kamenica and Gentzkow (2011, online appendix, Proposition 4).

## d signals are needed

States k = 0, …, d−1, t_k = 1/4 + k/(4d), distinct numbers in [1/4, 1/2). Two outcomes, reward 1 on
outcome 0 and 0 on outcome 1. Opt-out: cost 0, outcome 0 with probability t_k − 1/4. Work: cost 1/16,
outcome 0 with probability 2 t_k − 1/4. Any full-support prior.

Revealing k: the cheapest contract that makes work a best response pays 1/(16 t_k) on outcome 0.
The principal then gets best_k = 2 t_k − 3/8 + 1/(64 t_k), which is more than t_k − 1/4, the most
obtainable with the opt-out.

Any signal s, contract (p0, p1) ≥ 0. Put W = Σ w_k, T = Σ w_k t_k, U = Σ w_k / t_k.

- Opt-out taken: the principal gets at most Σ w_k (t_k − 1/4) ≤ Σ w_k best_k, strictly if W > 0.
- Work taken: the incentive constraint is (p0 − p1) T ≥ W/16, and the principal gets
  (2T − W/4)(1 − (p0 − p1)) − W p1 ≤ 2T − 3W/8 + W²/(64 T).
  By Cauchy-Schwarz W² ≤ T U, so this is at most 2T − 3W/8 + U/64 = Σ w_k best_k, with equality
  only if t_k is the same for all k with w_k > 0, that is, if s carries one state only.

Summing over s gives value ≤ Σ μ_k best_k, the value of full revelation. So full revelation is
optimal, and in an optimal mechanism every signal carries one state only. Every state is sent with
some signal, so at least d signals are sent.

More actions: copies of the work action. More outcomes: outcomes of probability zero.

## One action or one outcome

Saying nothing and paying nothing keeps the agent on the opt-out. With one outcome, or one action,
the expected reward does not depend on what the agent does, and payments are non-negative, so no
mechanism does better.
