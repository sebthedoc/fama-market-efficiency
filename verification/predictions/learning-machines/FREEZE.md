# Frozen before any learning run (S8, T7)

**Market.** Each period the value g is +1 or -1 with even odds. N machines know g; machine i orders a_i g, a_i from a grid. The flow is Q = g*sum(a) + sigma*z. The price is the best public forecast tanh(A Q/sigma^2), with A the running mean of gQ over past periods (public). g is then revealed. Pay a_i(1 - g p) - kappa a_i. With capacity rented at k and cost x^2/(2T) the best capacity gives kappa = sqrt(2k), so this is the smallest market with a rent. sigma = 1.
**Exact marks** (bench.py). Competitive error V = kappa. One-period Nash with N: V(1 - s^2/N) = kappa, s the total order. Cartel: max s(V(s) - kappa).
Index D = (V - V_nash)/(V_cartel - V_nash): 0 Nash, 1 cartel, negative towards competition.
**Learners.** QS: Q-learning, state = last price error in 5 classes, discount .95. QB: the same without state or discount. AV: explore-then-exploit with sample averages. EX: Exp3 (bandit, multiplicative weights). HG: Hedge, sees what every order would have earned. (Default: 15 orders from 0.8 of the cartel share to 1.2 of the competitive share.)
**Tuning, one at a time from a default:** learning rate, exploration, start values, grid (narrow, wide from 0), noise in the pay (drawn or averaged). N = 2, 3, 5, 10; kappa = .1 and .3; 20 sessions each.
**Verdict rule.**
1. Dead (nothing to explain) if every learner has mean |D| < 0.15 at every N in its default.
2. Dead (tuning) if for the Q-learners, at fixed N and kappa, the mean D over the tuning grid ranges over more than 0.5, or changes sign.
3. Dead (known) if what survives is only: learners without regret go to Nash, Q-learners stay above, and Dou, Goldstein and Ji already show the latter by N and by tuning.
4. Alive only if some line that can be read off the learner beforehand (what it sees, how long it remembers) sorts all runs into D near 0 and D well above 0, and V falls with N by a rate that does not depend on tuning inside a class.
Runs go once. A run that has not settled is reported as such, not repeated with other settings.
