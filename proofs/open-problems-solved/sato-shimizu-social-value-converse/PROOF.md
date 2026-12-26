# Proof: Disproof of the Converse of Theorem 2 (Sato & Shimizu, JET 2026)

**Source:** Hiroto Sato and Konan Shimizu, *"Value of Information in Social Learning"*, `arXiv:2503.05015v4 [econ.TH]` (30 Jul 2026); *Journal of Economic Theory*, Vol. 237, 106232 (Oct 2026), Section 3 (PDF p. 15) and Section 6 (PDF p. 23).

**Open question:**
> "As a remark, we do not know whether the converse of Theorem 2 holds, or how close this sufficient condition is to being necessary in general."

**Answer:** **No.** The converse of Theorem 2 is **false**, for every full-support prior $\mu_0 \in (0, 1)$.

---

## 1. Counterexample

Let $\Omega = \{L, H\}$ and fix any full-support prior $\mu_0 \in (0, 1)$.

Define $\pi' : \Omega \to \Delta(\{s_l', s_h'\})$ as the symmetric binary signal with error probability $p' = \frac{1}{4}$:
$$\pi'(s_l' \mid L) = \pi'(s_h' \mid H) = \frac{3}{4}, \qquad \pi'(s_h' \mid L) = \pi'(s_l' \mid H) = \frac{1}{4}.$$

Define $\pi : \Omega \to \Delta(\{s_0, s_l, s_h, s_1\})$ as the mixture of full information (weight $\lambda = \frac{2}{5}$) and the symmetric binary signal with error probability $p = \frac{1}{10}$ (weight $1 - \lambda = \frac{3}{5}$):

| State | $s_0$ | $s_l$ | $s_h$ | $s_1$ |
|---|---:|---:|---:|---:|
| $H$ | $0$ | $\frac{3}{50}$ | $\frac{27}{50}$ | $\frac{2}{5}$ |
| $L$ | $\frac{2}{5}$ | $\frac{27}{50}$ | $\frac{3}{50}$ | $0$ |

For every full-support prior $\mu_0 \in (0, 1)$:
- $s_0$ yields posterior $\mu = 0$ (since $\pi(s_0|H)=0 < \frac{2}{5} = \pi(s_0|L)$),
- $s_1$ yields posterior $\mu = 1$ (since $\pi(s_1|L)=0 < \frac{2}{5} = \pi(s_1|H)$),
- $s_l$ and $s_h$ yield strictly interior posteriors $\mu \in (0, 1)$ (since both states assign strictly positive probability to each).

Hence $\pi(\mu = 0 \mid L) = \pi(\mu = 1 \mid H) = \frac{2}{5}$.

---

## 2. Theorem 2's sufficient condition fails strictly

By Proposition 2 of Sato & Shimizu (2026), there exists $\pi''$ with $\mathrm{supp}(\mu'') = \{0, \mu_0, 1\}$ and $\pi \succsim_B \pi'' \succsim_B \pi'$ if and only if
$$1 - \sum_{s \in \mathrm{supp}(\pi')} \min\{\pi'(s|L), \pi'(s|H)\} \le \min\{\pi(\mu=0|L), \pi(\mu=1|H)\}.$$
Here:
$$\mathrm{LHS} = 1 - \left(\frac{1}{4} + \frac{1}{4}\right) = \frac{1}{2}, \qquad \mathrm{RHS} = \frac{2}{5}.$$
Since $\frac{1}{2} > \frac{2}{5}$, no such mixture $\pi''$ exists.

---

## 3. Proof that $\pi \succsim_S \pi'$ holds

By Theorem 1 of Sato & Shimizu (2026), $\pi \succsim_S \pi'$ holds iff for every decision problem $\mathcal{D} = (A, u)$, every agent $i \ge 1$, and every equilibrium $\boldsymbol{\sigma}^*$ under $(\mathcal{D}, \pi)$,
$$V_i^{\mathcal{D}}(\pi, \boldsymbol{\sigma}^*) \ge \overline{V}_i^{\mathcal{D}}(\pi').$$

### Case $i = 1$
Define the garbling $G : \{s_0, s_l, s_h, s_1\} \to \Delta(\{s_l', s_h'\})$ by:
- $G(s_l' \mid s_0) = 1,\; G(s_h' \mid s_0) = 0$;
- $G(s_l' \mid s_1) = 0,\; G(s_h' \mid s_1) = 1$;
- $G(s_l' \mid s_l) = \frac{29}{48},\; G(s_h' \mid s_l) = \frac{19}{48}$;
- $G(s_l' \mid s_h) = \frac{19}{48},\; G(s_h' \mid s_h) = \frac{29}{48}$.

All entries lie in $[0, 1]$, every row sums to $1$, and:
- $\sum_s \pi(s|L) G(s_h'|s) = \frac{27}{50}\cdot\frac{19}{48} + \frac{3}{50}\cdot\frac{29}{48} = \frac{513 + 87}{2400} = \frac{1}{4} = \pi'(s_h'|L)$,
- $\sum_s \pi(s|L) G(s_l'|s) = \frac{2}{5} + \frac{27}{50}\cdot\frac{29}{48} + \frac{3}{50}\cdot\frac{19}{48} = \frac{3}{4} = \pi'(s_l'|L)$,
and symmetrically for state $H$. Thus $\pi \succsim_B \pi'$, so for every $\mathcal{D}$,
$$V_1^{\mathcal{D}}(\pi, \boldsymbol{\sigma}^*) = \overline{V}_1^{\mathcal{D}}(\pi) \ge \overline{V}_1^{\mathcal{D}}(\pi').$$

### Case $i \ge 2$
Let $\pi''$ be the mixture of full and no information with $\mathrm{supp}(\mu'') = \{0, \mu_0, 1\}$ and $\pi''(\mu'' = 0|L) = \pi''(\mu'' = 1|H) = \frac{2}{5}$ (and $\pi''(\mu'' = \mu_0|\omega) = \frac{3}{5}$).

1. **Lower bound on $V_i^{\mathcal{D}}(\pi, \boldsymbol{\sigma}^*)$:**
   Since $\min\{\pi(\mu=0|L), \pi(\mu=1|H)\} = \frac{2}{5} = 1 - \frac{3}{5}$, **Lemma 8** of Sato & Shimizu (2026) gives, for every $\mathcal{D}$, every $i \ge 1$, and every equilibrium $\boldsymbol{\sigma}^*$ under $(\mathcal{D}, \pi)$,
   $$V_i^{\mathcal{D}}(\pi, \boldsymbol{\sigma}^*) \ge \overline{V}_i^{\mathcal{D}}(\pi'').$$
   (Moreover, `lemma8_recurrence_bound` in `Main.lean` verifies the recurrence yielding $\overline{V}_i^{\mathcal{D}}(\pi'') = (1 - (\frac{3}{5})^i) U_{\mathrm{full}} + (\frac{3}{5})^i U_0$.)

2. **Upper bound on $\overline{V}_i^{\mathcal{D}}(\pi')$ via product Blackwell dominance:**
   The $i$-fold conditionally independent product $(\pi'')^{\otimes i}$ reveals the true state whenever at least one of the $i$ draws is conclusive, which happens with probability $1 - (\frac{3}{5})^i$ in each state, and reveals nothing (posterior $\mu_0$) otherwise. Hence $(\pi'')^{\otimes i}$ is a mixture of full and no information with conclusive probability $1 - (\frac{3}{5})^i$.

   By **Proposition 2** of Sato & Shimizu (2026) applied to $(\pi'')^{\otimes i}$ and $(\pi')^{\otimes i}$, we have $(\pi'')^{\otimes i} \succsim_B (\pi')^{\otimes i}$ if and only if
   $$1 - \sum_{s' \in \{s_l', s_h'\}^i} \min\!\left\{(\pi')^{\otimes i}(s'|L),\; (\pi')^{\otimes i}(s'|H)\right\} \le 1 - \left(\frac{3}{5}\right)^i,$$
   equivalently (grouping by the number $k$ of $s_h'$ signals):
   $$\left(\frac{3}{5}\right)^i \le \Omega(i) := \sum_{k=0}^{i} \binom{i}{k} \min\!\left\{\left(\frac{1}{4}\right)^k \left(\frac{3}{4}\right)^{i-k},\; \left(\frac{3}{4}\right)^k \left(\frac{1}{4}\right)^{i-k}\right\}.$$

3. **Elementary proof that $(\frac{3}{5})^i \le \Omega(i)$ for all $i \ge 2$:**
   - **$i = 2$:** $\Omega(2) = \frac{1}{16} + \frac{6}{16} + \frac{1}{16} = \frac{1}{2} > \frac{9}{25} = (\frac{3}{5})^2$.
   - **Odd $i = 2m + 1$ ($m \ge 1$):** Retaining only the two central terms $k = m$ and $k = m + 1$,
     $$\Omega(2m+1) \ge a_m := 2 \binom{2m+1}{m} \left(\frac{1}{4}\right)^{m+1} \left(\frac{3}{4}\right)^m.$$
     We prove $a_m \ge (\frac{3}{5})^{2m+1}$ by induction on $m \ge 1$:
     - Base ($m = 1$): $a_1 = 2 \cdot 3 \cdot \frac{1}{16} \cdot \frac{3}{4} = \frac{9}{32} > \frac{27}{125} = (\frac{3}{5})^3$ (since $9 \cdot 125 = 1125 > 864 = 27 \cdot 32$).
     - Step ($m \to m + 1$): using $\binom{2m+3}{m+1}(m+2) = 2(2m+3)\binom{2m+1}{m}$,
       $$\frac{a_{m+1}}{a_m} = \frac{2(2m+3)}{m+2} \cdot \frac{3}{16} = \frac{3(2m+3)}{8(m+2)} \ge \frac{5}{8} > \frac{9}{25} = \left(\frac{3}{5}\right)^2$$
       (since $3(2m+3) = 6m+9 \ge 5m+10 = 5(m+2)$ for all $m \ge 1$, and $5 \cdot 25 = 125 > 72 = 9 \cdot 8$).
   - **Even $i = 2m + 2$ ($m \ge 1$):** Retaining only the single central term $k = m + 1$ and using Pascal's identity $\binom{2m+2}{m+1} = 2\binom{2m+1}{m}$,
     $$\Omega(2m+2) \ge b_m := \binom{2m+2}{m+1} \left(\frac{1}{4}\right)^{m+1} \left(\frac{3}{4}\right)^{m+1} = \frac{3}{4} a_m > \frac{3}{5} \left(\frac{3}{5}\right)^{2m+1} = \left(\frac{3}{5}\right)^{2m+2}.$$

Therefore $(\pi'')^{\otimes i} \succsim_B (\pi')^{\otimes i}$ for every $i \ge 2$, which implies $\overline{V}_i^{\mathcal{D}}(\pi'') \ge \overline{V}_i^{\mathcal{D}}(\pi')$ for every decision problem $\mathcal{D}$ and every $i \ge 2$. Combining with Lemma 8 gives
$$V_i^{\mathcal{D}}(\pi, \boldsymbol{\sigma}^*) \ge \overline{V}_i^{\mathcal{D}}(\pi'') \ge \overline{V}_i^{\mathcal{D}}(\pi') \qquad \forall i \ge 2,\; \forall \mathcal{D},\; \forall \boldsymbol{\sigma}^*.$$

Together with the $i = 1$ case ($\pi \succsim_B \pi'$), Theorem 1 yields $\pi \succsim_S \pi'$, contradicting the converse of Theorem 2. $\square$

The file `Main.lean` proves the whole statement from the definitions. It does not use Theorem 1, Proposition 2 or Lemma 8 of the paper.
