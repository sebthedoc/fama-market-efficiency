# One thing, many takers, and a price that is lost: the bound for a known or chosen order

Let $v_1, \dots, v_n$ be arbitrary independent non-negative random variables arriving in order $1, 2, \dots, n$.
For every $t \ge 0$, define:
$$q_i(t) := \mathbb{P}(v_i > t), \qquad Q(t) := \sum_{i=1}^n q_i(t) \in [0, n],$$
$$U_i(t) := \mathbb{E}[(v_i - t)_+], \qquad S(t) := \sum_{i=1}^n U_i(t) = \int_t^\infty Q(s)\, ds.$$

## Step 1: Bellman Telescoping Inequality

Let $V_i$ be the optimal expected consumer surplus of an online posted-price mechanism starting at agent $i$ (with $V_{n+1} = 0$). By rejecting agent $i$ (posting an arbitrarily large price), $V_i \ge V_{i+1}$, hence $V_{i+1} \le V_1$ for all $i$. By optimality of the threshold posted to agent $i$, for every $t \ge 0$:
$$V_i \ge U_i(t) + (1 - q_i(t)) V_{i+1}.$$
Rearranging and using $V_{i+1} \le V_1$ and $q_i(t) \ge 0$:
$$U_i(t) \le (V_i - V_{i+1}) + q_i(t) V_{i+1} \le (V_i - V_{i+1}) + V_1 q_i(t).$$
Summing over $i = 1, \dots, n$ telescopes $(V_i - V_{i+1})$ to $V_1 - V_{n+1} = V_1$, yielding:
$$S(t) \le V_1 (1 + Q(t)) \qquad \forall\, t \ge 0.$$

## Step 2: Convex-Combination Bound & Exponential Decay

Assume $V_1 > 0$ (if $V_1 = 0$, then $S(0) \le 0$, so $\mathbb{E}[\max_i v_i] = 0$). Fix any $K > 0$ and set $c := \frac{K}{K + 1}$.
Whenever $S(t) \ge V_1 (1 + K)$, the inequality $S(t) \le V_1(1 + Q(t))$ implies both $Q(t) \ge K$ and $Q(t) \ge S(t)/V_1 - 1$. Taking their convex combination with weights $c$ and $1 - c$:
$$Q(t) \ge c\!\left(\frac{S(t)}{V_1} - 1\right) + (1 - c) K = \frac{K}{K + 1} \cdot \frac{S(t)}{V_1} = c \cdot \frac{S(t)}{V_1}.$$
On any interval of length $\Delta \ge 0$ where $Q$ is constant and $S_{\mathrm{next}} = S - \Delta Q \ge V_1(1 + K)$:
$$S_{\mathrm{next}} \le S\!\left(1 - \frac{c \Delta}{V_1}\right) \le S \cdot \exp\!\left(-\frac{c \Delta}{V_1}\right),$$
so:
$$\Delta \le \frac{V_1}{c} \ln\!\left(\frac{S}{S_{\mathrm{next}}}\right) = V_1\!\left(1 + \frac{1}{K}\right) \ln\!\left(\frac{S}{S_{\mathrm{next}}}\right).$$

## Step 3: Splitting at $S(t) = V_1 (1 + K)$

By the union bound, $\mathbb{E}[\max_i v_i] = \int_0^\infty \mathbb{P}(\max_i v_i > s)\, ds \le \int_0^\infty \min(1, Q(s))\, ds$.
Splitting at the point where $S$ crosses $V_1(1 + K)$ (if $S(0) \le V_1(1 + K)$, the bound holds directly since $\int_0^\infty \min(1, Q) \le S(0)$):
- Above the crossing, the remaining integral of $\min(1, Q) \le Q$ is at most $V_1(1 + K)$.
- Below the crossing, $\min(1, Q) \le 1$, and summing the interval bound from Step 2 telescopes the logarithms to at most $V_1(1 + 1/K) \ln(S(0) / (V_1(1 + K)))$.
- Since $S(0) \le V_1(1 + Q(0)) \le V_1(n + 1)$, we obtain:
$$\mathbb{E}\!\left[\max_i v_i\right] \le V_1\!\left(\left(1 + \frac{1}{K}\right) \ln(n + 1) + (1 + K)\right).$$

## Step 4: Choice of $K$

Setting $K := \sqrt{\ln(n + 1)}$ gives:
$$\left(1 + \frac{1}{K}\right) \ln(n + 1) + (1 + K) = \ln(n + 1) + 2\sqrt{\ln(n + 1)} + 1 = \left(\sqrt{\ln(n + 1)} + 1\right)^2,$$
which satisfies $\frac{(\sqrt{\ln(n+1)} + 1)^2}{\ln n} \to 1$ as $n \to \infty$, i.e., $(1 + o(1))\ln n$.
The prices are computed backward from the last person, so they use the order. Since the bound holds for every order, it covers the sequential environment with a single item, and the oblivious one if the order is known when the prices are set. Prices fixed without knowing the order are not covered.
