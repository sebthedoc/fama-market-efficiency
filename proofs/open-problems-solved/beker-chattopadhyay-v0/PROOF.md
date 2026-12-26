# Beker and Chattopadhyay, footnote 14: an equilibrium on V0 in which an agent vanishes

## Statement
For every beta in (0,1) there is an economy with two states, one riskless real bond (r = 1), logarithmic
utilities, common discount factor beta, common and correct beliefs, aggregate endowment in [4/5, 4/3],
both individual endowments at least (1-beta)/20 at every date on every path, and an IDC equilibrium in which
(i) var(y_{t+1}/y_t | F_t) is positive at every date and tends to 0 on every path, so V0 is the whole space;
(ii) the consumption of agent 2 tends to 0 almost surely.

## Construction
States are independent fair coin tosses xi_1, xi_2, ... in {+1,-1} (A.1 with p = 1/2).
Put a = (1-beta)/4, eta_t = a / sqrt(t), R_0 = 1, R_t = R_{t-1} (1 + xi_t eta_t). R is a positive martingale.
Consumption: c1_0 = c2_0 = 1/2 and, for t >= 1,
    c2_t = R_{t-1} / (1 + R_{t-1}),      c1_t = 1 / ((1 + R_{t-1}) (1 + xi_t eta_t)).
Then c2_t / c1_t = R_t at every date. Z_t = c1_t + c2_t = (R_{t-1} + 1/(1+xi_t eta_t)) / (1 + R_{t-1})
lies in [1/(1+eta_t), 1/(1-eta_t)], inside [4/5, 4/3].
Bond price: q_t = beta c2_t / c2_{t+1} (c2_{t+1} is known at t). For t >= 1,
q_t = beta (1+R_t) / ((1+R_{t-1})(1+xi_t eta_t)), and q_0 = beta. Hence
beta (1-a)/(1+a) <= q_t <= beta (1+a)/(1-a) <= (1+beta)/2 < 1.

Portfolios: theta1_t = d s(R_t), theta2_t = -theta1_t, d = 1/10, where s(x) = 1 if x < 1/2, -1 if x > 2,
and 0 otherwise. Endowments are what the budget constraints require, with theta_{-1} = 0:
    z1_t = c1_t + q_t theta1_t - theta1_{t-1},     z2_t = c2_t - q_t theta1_t + theta1_{t-1}.
So z1 + z2 = c1 + c2 = Z and both markets clear.

## Endowments are uniformly positive
Date 0: s(1) = 0, so z_i = 1/2. For t >= 1 write (s', s) = (s(R_{t-1}), s(R_t)) and f = q_t s - s'.
Then z1 = c1 + d f, z2 = c2 - d f. Since R_t/R_{t-1} is in [3/4, 5/4], s never jumps between 1 and -1.
- (0,0): f = 0; R_{t-1} in [1/2,2] gives c2 >= 1/3, c1 >= 4/15.
- (1,1): f = q-1; z2 >= d(1-q) ; R_{t-1} < 1/2 gives c1 >= 8/15, so z1 >= 8/15 - d.
- (1,0): f = -1; z2 >= d; z1 >= 8/15 - d.
- (0,1): f = q; z1 >= c1 >= 4/15; z2 >= 1/3 - d.
- (-1,-1): f = 1-q; z1 >= d(1-q); R_{t-1} > 2 gives c2 >= 2/3, so z2 >= 2/3 - d.
- (-1,0): f = 1; z1 >= d; z2 >= 2/3 - d.
- (0,-1): f = -q; z2 >= c2 >= 1/3; z1 >= 4/15 - d.
In every case z_i >= d (1 - (1+beta)/2) = (1-beta)/20.

## Euler equations
c2_{t+1} is F_t-measurable, so beta c2_t E[1/c2_{t+1} | F_t] = q_t by definition.
For agent 1, E[1/c1_{t+1} | F_t] = (1+R_t) E[1 + xi_{t+1} eta_{t+1}] = 1 + R_t, and
beta c1_t (1+R_t) = beta c2_t (1+R_t)/R_t = beta c2_t / c2_{t+1} = q_t.

## Each c_i is an IDC maximiser
c_i is in BC(q; z_i): it is bounded, theta_i is adapted, |theta_i| <= d and q is bounded.
Its lifetime utility is finite: c_i <= 4/3 and c_i >= exp(-C (t+1)) since R_t is between (3/4)^t and (5/4)^t.
Let (c', theta') be any other pair in the budget set of i. If c' is zero at some date and history, its
utility is minus infinity. Otherwise, with D_t = theta'_t - theta_{i,t} and D_{-1} = 0,
log c'_t - log c_t <= (c'_t - c_t)/c_t <= (D_{t-1} - q_t D_t)/c_t.
Summing with beta^t E over t <= T and using the Euler equation (D_t is F_t-measurable), all terms cancel
except - beta^T E[q_T D_T / c_{i,T}]. q D is bounded because q theta' is bounded by the definition of BC.
E[1/c1_T] = E[1 + R_{T-1}] = 2 and E[1/c2_T] = 1 + E[1/R_{T-1}] <= 1 + (1 - a^2)^{-(T-1)}.
beta < 1 - a^2, so beta^T E[1/c_{i,T}] -> 0. Hence no budget feasible c' does better.

## Agent 2 vanishes
P(exists s >= N with R_s >= e) <= E[min(1, R_N/e)] (maximal inequality for a positive martingale, from date N)
<= E[sqrt(R_N)] / sqrt(e). Since (sqrt(1+h) + sqrt(1-h))/2 <= 1 - h^2/8,
E[sqrt(R_N)] <= prod_{t<=N} (1 - eta_t^2/8) -> 0 because the sum of eta_t^2 = a^2 / t diverges.
So almost surely R_t -> 0, hence c2_t = R_{t-1}/(1+R_{t-1}) -> 0, and c1_t = Z_t - c2_t -> 1.

## V0
y_t = u2'(c2_t)/u1'(c1_t) = c1_t/c2_t = 1/R_t, so y_{t+1}/y_t = 1/(1 + xi_{t+1} eta_{t+1}). It takes two
distinct values with probability 1/2 each and both tend to 1, on every path. P1 = P2, so this is the ratio in V0.

## What the example does not cover
The endowments are functions of the whole history, not of a finite state Markov chain. That is needed:
Theorem 2 of the paper excludes agent 2 vanishing for most finite state Markov endowments.
