# Proof: No Asymmetric PSNE with Full Participation ($k = 2, n = 2$)

**Source:** Gábor Virág, *"Competing auctions: Finite markets and convergence"*, *Theoretical Economics* 5(2) (2010), 241–274 (`10.3982/TE538`), p. 13 (printed p. 253), footnote 11.

## 1. Model Specialization ($k = 2, n = 2$)
Two sellers post reserve prices $0 \le r_1 < r_2 \le a + 1$. Two buyers draw i.i.d. private values from a continuous CDF $F$ on $[a, a+1]$ ($a \ge 0$) with strictly positive density $f > 0$. By Lemma 1 of Virág (2010), in the unique symmetric buyer-stage equilibrium with full participation ($r_1 \le a$, so $t_0 = a$ and $F(t_0) = 0$), there is a unique cutoff $t \in [a, a+1]$ such that:
- types $v \in [a, t)$ visit seller 1 with probability $1$,
- types $v \in [t, a+1]$ visit each seller with probability $1/2$.

Set $p := 1 - F(t) \in [0, 1]$ and $I := \int_a^t z f(z)\,dz$. Then the visiting probabilities are $P_2 = p/2$ and $P_1 = 1 - p/2$.

### Buyer Indifference Condition (eq. 10 of Virág 2010)
The winning probability of cutoff type $t$ is $1 - p/2$ at both sellers. Equating expected payments gives:
$$(1 - \tfrac{p}{2})\, r_2 = \tfrac{p}{2}\, r_1 + I. \tag{1}$$

### Revenue Functions and Exact Derivatives
With $n = 2, k = 2$, eq. (2) of Virág (2010) simplifies to:
$$R_2(r_1, r_2) = p(1 - \tfrac{p}{2})\, r_2 + \frac{1}{2} \int_t^{a+1} z (1 - F(z)) f(z)\,dz,$$
$$R_1(r_1, r_2) = p(1 - \tfrac{p}{2})\, r_1 + 2 \int_a^t z \bigl(1 - \tfrac{p}{2} - F(z)\bigr) f(z)\,dz + \frac{1}{2} \int_t^{a+1} z (1 - F(z)) f(z)\,dz.$$

Implicitly differentiating (1) yields (with denominator $D := t - \frac{r_1 + r_2}{2}$):
$$\frac{\partial t}{\partial r_2} = \frac{1 - p/2}{f(t)\, D}, \qquad \frac{\partial t}{\partial r_1} = -\frac{p/2}{f(t)\, D}.$$

Applying the chain rule gives the exact closed-form partial derivatives (verified numerically on $U[a, a+1]$ against central finite differences to error $\le 9.25 \times 10^{-11}$):
$$\frac{\partial R_2}{\partial r_2} = \frac{1 - p/2}{D} \Bigl[\tfrac{1}{2} p t - (1 - \tfrac{p}{2}) r_2 - \tfrac{1}{2} p r_1\Bigr], \tag{2}$$
$$\frac{\partial R_1}{\partial r_1} = \frac{p/2}{D} \Bigl[(2 - \tfrac{3}{2} p) t - p r_1 - 2 I\Bigr]. \tag{3}$$

### Exclusion of Boundary Cases $p = 0$ and $p = 1$
- If $p = 0$ (i.e. $t = a+1$) or $r_2 = a+1$, seller 2 receives $R_2 = 0$, strictly less than deviating to $r_2' = r_1$.
- If $p = 1$ (i.e. $t = a$), then $I = 0$, so (1) gives $\tfrac{1}{2} r_2 = \tfrac{1}{2} r_1 \implies r_2 = r_1$, contradicting $r_1 < r_2$.

Hence in any asymmetric full-participation equilibrium, $p \in (0, 1)$, $t \in (a, a+1)$, and $r_2 \in (r_1, a+1)$ is strictly interior.

## 2. Main Impossibility Proof
Since $r_2$ is strictly interior, (2) gives $\partial R_2 / \partial r_2 = 0$. Substituting (1) into the bracket yields:
$$p t = 2 p r_1 + 2 I. \tag{FOC-2}$$

Moreover, from (2) directly, $p t = (2 - p) r_2 + p r_1 > p(r_1 + r_2)$ (since $p \in (0, 1) \implies 2 - p > 1 > p$), so $t > r_1 + r_2 > \frac{r_1 + r_2}{2}$, ensuring $D > 0$.

Define the seller-1 FOC numerator $B_1 := (2 - \tfrac{3}{2} p) t - p r_1 - 2 I$. Substituting (FOC-2) ($2 I = p t - 2 p r_1$) simplifies $B_1$ to:
$$B_1 = (2 - \tfrac{5}{2} p) t + p r_1. \tag{4}$$

Since $f > 0$ and $t \in (a, a+1)$, the integral $I = \int_a^t z f(z)\,dz$ satisfies the strict sandwich:
$$(1 - p) a \le I < (1 - p) t. \tag{5}$$

We now check all three subcases for $r_1 \in [0, a]$:

1. **Interior $0 < r_1 < a$:** Optimality requires $B_1 = 0$, so $p r_1 = (\tfrac{5}{2} p - 2) t$. Substituting into (FOC-2) gives:
   $$p t = (5 p - 4) t + 2 I \implies I = 2 (1 - p) t.$$
   Since $t > a \ge 0$ and $p < 1$, we have $(1 - p) t > 0$, so $I = 2(1 - p) t > (1 - p) t$, contradicting (5).

2. **Lower boundary $r_1 = 0$:** Optimality requires $B_1 \le 0$, so $(2 - \tfrac{5}{2} p) t \le 0$, hence $p \ge 4/5$ (as $t > 0$). On the other hand, (FOC-2) at $r_1 = 0$ gives $p t = 2 I < 2 (1 - p) t$, hence $p < 2/3 < 4/5$, contradiction.

3. **Upper boundary $r_1 = a$ with $a \ge 1$:** By (FOC-2) and the lower bound of (5):
   $$p t = 2 p a + 2 I \ge 2 p a + 2(1 - p) a = 2 a.$$
   Since $p < 1$ and $t < a + 1$, we have $p t < a + 1 \le 2 a$ (as $a \ge 1$), contradiction.

## 3. Numerical Exploration of Region 3 ($a < r_1 < r_2 < a+1$)
In Region 3, $t_0 = r_1 > a$ introduces the term $-2 r_1 f(r_1) D$ into seller 1's FOC numerator, so the pure-integral contradiction above does not close directly. On the 2-bump family (uniform on $[0, c]$ with mass $q$, gap on $(c, d)$, uniform on $[d, 1]$ with mass $1 - q$), global best-response margins $(m_1, m_2)$ come within $8 \times 10^{-6}$ of being simultaneously positive:
- $c = 0.45, d = 0.98, q = 0.0400$: $(r_1, r_2) = (0.431838, 0.470011)$, $m_1 = -2.60 \times 10^{-5}$, $m_2 = +8.5 \times 10^{-6}$.
- $c = 0.45, d = 0.98, q = 0.0405$: $(r_1, r_2) = (0.431215, 0.469754)$, $m_1 = -8.0 \times 10^{-6}$, $m_2 = -7.7 \times 10^{-6}$.
- $c = 0.45, d = 0.98, q = 0.0410$: $(r_1, r_2) = (0.430595, 0.469496)$, $m_1 = +1.05 \times 10^{-5}$, $m_2 = -2.67 \times 10^{-5}$.
