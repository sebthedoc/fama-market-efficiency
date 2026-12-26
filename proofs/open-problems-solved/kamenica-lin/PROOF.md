# Proof: committing to a curve has value only if randomizing on the curve has

Setting. States Ω, actions A, messages M, all finite; prior μ with μ(ω) > 0. Sender u_S is arbitrary. Receiver u_R satisfies partitional-unique-response (PUR): after learning only that the state lies in a non-empty set, no two actions are equally good. For a fixed interior prior, PUR fails only on finitely many proper hyperplanes, so it holds for almost every u_R in the cube [0,1]^(A×Ω).

**Claim.** If the curve payoff exceeds the cheap-talk payoff, it exceeds the curve partitional payoff.

The best partitional curve payoff is reached, since under PUR there are only finitely many such payoffs, and at least one (babbling). Let (σ,ρ) reach it, where state ω sends f(ω). By PUR and Receiver's best response, one action is strictly best after each used message, and ρ takes it for sure. Let v(m,ω) be Sender's payoff in state ω after m. Unused messages are answered like some used one. This changes nothing on the path.

For states x, y let w(x,y) = v(f(y),x) − v(f(x),x): what x gains by sending y's message.

**1. Prices.** Let c ≥ 0 be a circulation on Ω (as much flows out of every state as into it). If each x moves the small mass εc(x,y) from its own message to y's, the message distribution stays the same, and Sender gains ε Σ c(x,y) w(x,y). As σ is optimal on its curve, this is at most 0 for every circulation. Hence there are prices p with p(x) + w(x,y) ≤ p(y) for all x, y. (The Lean file proves this by induction on the number of states.)

**2. No gain anywhere.** If w ≤ 0 everywhere, no state prefers another message. So (σ,ρ) with the unused messages answered as above is a cheap-talk equilibrium with the same payoff.

**3. Some gain.** Let w be positive somewhere. Among the pairs with w > 0 (where p(y) − p(x) > 0) let t be the largest w(x,y)/(p(y) − p(x)); then 0 < t ≤ 1. Put q = t p.
- The prices q also satisfy q(x) + w(x,y) ≤ q(y): where w > 0 by the choice of t; where w ≤ 0 because t(p(y) − p(x)) ≥ 0 or t(p(y) − p(x)) ≥ p(y) − p(x) ≥ w.
- For the maximal pair (x0,y0) there is equality, and w(x0,y0) > 0.
- States with the same message have the same q.

Let σ' be σ, except that x0 sends f(y0) with probability ε.
- *Sender.* Every message in use by a state under σ' maximizes v(m,ω) − q(m) over all messages m. The q-part of the payoff depends only on the message distribution. So σ' is optimal on its own curve.
- *Receiver.* The best actions were strictly best, so they stay best for small ε.
- *Payoff.* It rises by ε μ(x0) w(x0,y0) > 0.

So (σ',ρ) is a curve equilibrium that pays more than the best partitional one.

**End.** In case 2 the partitional curve payoff is at most the cheap-talk payoff, which is below the curve payoff. In case 3 it is below the curve payoff directly. ∎
