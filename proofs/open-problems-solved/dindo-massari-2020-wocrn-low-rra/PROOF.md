# Counterexample Proof: Theorem 2 of Dindo and Massari (2020) Fails for CRRA `γ = 1/100`

> **Status:** Complete self-contained proof closing all six gaps identified in the statement check. Formalized with zero hypotheses in Lean 4 (`Main.lean`, `DindoMassariLowRRA.dindoMassari_2020_full_result` and `DindoMassariLowRRA.ceEconomy_example_nonvacuous`, zero `sorry`, zero `native_decide`, standard axioms only).

---

## 1. Economy, Hypotheses A1–A5, and Main Theorem

Fix:
- **State space:** `S = {u, d}`, true i.i.d. measure `P(u) = P(d) = 1/2`.
- **Agents:** `I = {1, 2, 3}`, common discount factor **`β := 1/10 ∈ (0, 1)`**.
- **Preferences:** identical CRRA utility `u(c) = c^{1-γ}/(1 - γ)` with **`γ := 1/100`**, writing **`m := 1/γ = 100`**.
- **Constant endowments (independent of `t` and `ᾱ`):**
  $$w_1 := 10^{-6}, \qquad w_2 := \frac{1 - 10^{-6}}{2}, \qquad w_3 := \frac{1 - 10^{-6}}{2},$$
  so `e_t = w_1 + w_2 + w_3 = 1` for all `t ≥ 0` (`F = f = 1 > 0`).
- **Dogmatic beliefs:** `π¹(u) = 1/10`, `π²(u) = 9/10`, `π³(u) = 2/5` (and `π^i(d) = 1 - π^i(u)`).
- **Belief formation (Definition 4, p. 1633):** For each `ᾱ ∈ (0, ᾱ₀]` with **`ᾱ₀ := 8 × 10^{-5}`**,
  - `Î = {1, 2}` relies on `p^{RN}` with `α¹ = α² = ᾱ`:
    $$p^1_t(u) = (1 - \bar{\alpha}) r_t + \tfrac{1}{10}\bar{\alpha}, \qquad p^2_t(u) = (1 - \bar{\alpha}) r_t + \tfrac{9}{10}\bar{\alpha}.$$
  - Agent 3 (`BIP`) has exogenous beliefs `α³ = 1`: `p³_t(u) = 2/5`.

### 1.1 Verification of A1–A5 and Theorem 2
- **A1** (p. 1631): `u(c) = c^{99/100}/(99/100)` is `C¹`, strictly increasing, strictly concave, and satisfies the Inada condition `\lim_{c→0⁺} u'(c) = +∞`.
- **A2** (p. 1631): Constant endowments summing to `e_t = 1` (`F = f = 1 > 0`).
- **A3** (p. 1631): Dogmatic beliefs lie in `[1/10, 9/10] ⊂ (0, 1)`. By Lemma 1 below, `r_t ∈ (1/10, 9/10)` at every node, so all equilibrium beliefs `p^i_t(σ)` stay in `[1/10, 9/10] ⊂ (0, 1)`.
- **A4** (p. 1631): Common discount factor `β = 1/10 ∈ (0, 1)`.
- **BIP (Definition 5):** `d(½ || ⅖) = ½ ln(25/24) ≈ 0.020411 < 0.510826 = ½ ln(25/9) = d(½ || 1/10) = d(½ || 9/10)`, so `BIP = {3}`.
- **A5** (p. 1642, reading the page image where the text layer drops `≠`): `Ī := BIP ∪ {i ∈ I : α^i ≠ 1} = {1, 2, 3}` (all three agents). Both A5(i) (constant aggregate endowment and all agents in `Ī` have CRRA utility) and A5(ii) (identical CRRA `γ = 1/100`) hold.
- **Theorem 2 hypothesis** (p. 1644): `Î = {1, 2}` relies on `p^{RN}` with `α¹ = α² = ᾱ ∈ (0, ᾱ]`, and `P = 1/2 = ½ π¹ + ½ π² ∈ Conv(Î)`. Only `γ^i ≥ 1` is violated.

### 1.2 Main Result
Let `\underline{d}(P \| p^{RN}_{\bar{\alpha}}) := \liminf_{T→∞} \frac{1}{T} \sum_{t=0}^{T-1} d(P \| p^{RN}_{t,\bar{\alpha}})`.

**Theorem.** For the family of economies `(E_{ᾱ})_{ᾱ ∈ (0, ᾱ₀]}` above, **in every competitive equilibrium** at each `ᾱ ∈ (0, ᾱ₀]`, there exist explicit constants `c' > 0` and `η := 2(0.09 / 32)² = 1.582 × 10^{-5} > 0` (both independent of `ᾱ`) such that
$$P\!\left(\underline{d}\!\left(P \| p^{RN}_{\bar{\alpha}}\right) \ge \eta\right) \ge 1 - \exp\!\left(-\frac{c'}{\bar{\alpha}}\right) \xrightarrow[\bar{\alpha} \to 0]{} 1.$$
Consequently, along **every** sequence `ᾱ_n → 0` in `(0, ᾱ₀]`, the conclusion `\lim_{ᾱ→0} d̄(P \| p^{RN}_{ᾱ}) = 0` `P`-a.s. of Theorem 2 is **false** (and fails in probability and in `L¹` as well).

*(Note: both boundaries `{φ¹ = 0}` and `{φ³ = 0}` are locally stable; from other endowments the same market can reach the accurate consensus of Theorem 2.)*

---

## 2. Equilibrium at Each Date: Existence, Uniqueness, and Recursion (Gap 1)

At any node `σ^t` with strictly positive consumption shares `φ_t = (φ¹_t, φ²_t, φ³_t) ∈ int(Δ³)` (since `e_t = 1`, `c^i_t = φ^i_t`), the CRRA first-order conditions for the Arrow–Debreu state prices `q(σ | σ^t)` give (Dindo & Massari 2020, Appendix A, Lemma 10, pp. 1658–1659):
$$q(\sigma \mid \sigma^t) = \beta \left(\sum_{i=1}^3 \varphi^i_t\, p^i_t(\sigma)^{m}\right)^{1/m}, \qquad \frac{\varphi^i_{t+1}}{\varphi^j_{t+1}} = \frac{\varphi^i_t}{\varphi^j_t}\left(\frac{p^i_t(\sigma_t)}{p^j_t(\sigma_t)}\right)^{m}, \tag{1}$$
with risk-neutral probability `r_t := p^{RN}_t(u) = q(u | σ^t) / (q(u | σ^t) + q(d | σ^t))`.

**Lemma 1 (Uniqueness and range of `r_t`).** Given any `φ ∈ Δ³` and `α_1, α_2, α_3 ∈ (0, 1]`, there is a **unique** risk-neutral probability `r ∈ (0, 1)` solving (1), and it lies strictly in `(1/10, 9/10)`. Moreover, with `v := φ¹/φ²`, if `v ≤ 1` then `r ∈ (2/5, 9/10)` strictly.

*Proof.* The equation `r / (1 - r) = (∑ φ_i p_i(r)^m)^{1/m} / (∑ φ_i (1 - p_i(r))^m)^{1/m}` is equivalent to
$$\Psi(r) := \sum_{i=1}^3 \varphi_i \left[\left(\frac{p_i(r)}{r}\right)^m - \left(\frac{1 - p_i(r)}{1 - r}\right)^m\right] = 0, \qquad p_i(r) = (1 - \alpha_i) r + \alpha_i \pi_i.$$
For every `i` with `α_i > 0`:
- `p_i(r)/r = 1 - α_i + α_i π_i / r` is strictly decreasing in `r`,
- `(1 - p_i(r))/(1 - r) = 1 - α_i + α_i (1 - π_i)/(1 - r)` is strictly increasing in `r`.
Hence `Ψ` is continuous and **strictly decreasing** on `(0, 1)`.
- At `r ≤ 1/10`: `p_i(r) ≥ r` for all `i` (strictly for `i = 2, 3`), so `Ψ(1/10) > 0`.
- At `r ≥ 9/10`: `p_i(r) ≤ r` for all `i` (strictly for `i = 1, 3`), so `Ψ(9/10) < 0`.
Thus `Ψ` has a unique zero `r ∈ (1/10, 9/10)`.

Finally, at `r = 2/5`, Agent 3's term in `Ψ(2/5)` is identically `0` (since `π³ = 2/5`). Writing `p²(2/5) = 2/5 + ᾱ/2`, `p¹(2/5) = 2/5 - 3ᾱ/10`:
$$\frac{\Psi(2/5)}{\varphi_2} = \left[\bigl(1 + \tfrac{5}{4}\bar{\alpha}\bigr)^m - \bigl(1 - \tfrac{5}{6}\bar{\alpha}\bigr)^m\right] - v\left[\bigl(1 + \tfrac{1}{2}\bar{\alpha}\bigr)^m - \bigl(1 - \tfrac{3}{4}\bar{\alpha}\bigr)^m\right].$$
For `t > 0`, `((1 + 5t/4)^m - (1 - 5t/6)^m) - ((1 + t/2)^m - (1 - 3t/4)^m) > 0` because term-by-term `(1 + 5t/4)^m > (1 + t/2)^m` and `(1 - 5t/6)^m < (1 - 3t/4)^m`.
Hence for **every** `v ≤ 1` and **every** `ᾱ ∈ (0, 1)`, `Ψ(2/5) > 0`, forcing **`r ∈ (2/5, 9/10)` strictly**! ∎

*Note on the `ᾱ → 0` limit equation (fixing the factor `1/γ` noted in `STATEMENT_CHECK.md`).* On `{φ¹ = 0}` (`v = 0`), setting `u = φ³ / (ᾱ φ²)` and expanding `(r + ᾱ(0.9 - r))^{1/γ}` to first order gives the exact relation
$$u = \frac{1}{\gamma} \cdot \frac{9/10 - r}{r(1 - r)\bigl[\bigl(\frac{3/5}{1 - r}\bigr)^{1/\gamma} - \bigl(\frac{2/5}{r}\bigr)^{1/\gamma}\bigr]}, \qquad r \in (2/5, 9/10).$$
With `z = γ ln(φ³ / (ᾱ φ²))`, this reads `e^{m z} = m (9/10 - r) / (r(1-r)[(0.6/(1-r))^m - (0.4/r)^m])`.

### 2.1 Coordinates and One-Step Drifts
Define
$$v_t := \frac{\varphi^1_t}{\varphi^2_t}, \qquad x_t := \ln v_t, \qquad z_t := \gamma \ln\frac{\varphi^3_t}{\bar{\alpha}\,\varphi^2_t} = \frac{1}{m}\ln\frac{\varphi^3_t}{\bar{\alpha}\,\varphi^2_t},$$
$$g(r) := \frac{\tfrac{1}{2} - r}{r(1 - r)}, \qquad k := \frac{0.8}{\gamma} = 80.$$
From (1), the exact one-step updates are:
- `z_{t+1} - z_t = -ln(p²_t(σ_t) / π³(σ_t))`, i.e. `-ln(p²_t(u)/0.4)` on `u` and `-ln(p²_t(d)/0.6)` on `d`.
- `x_{t+1} - x_t = m ln(p¹_t(σ_t) / p²_t(σ_t))`.

Since `p¹_t(u) = r_t + ᾱ(0.1 - r_t)` and `p²_t(u) = r_t + ᾱ(0.9 - r_t)`, writing `p¹/p² = 1 - 0.8 ᾱ / p²` and `(1-p¹)/(1-p²) = 1 + 0.8 ᾱ / (1-p²)`, for `ᾱ ≤ 1/16` and all `r_t ∈ (0.1, 0.9)` we have `|0.8 ᾱ / p²| ≤ 8 ᾱ ≤ 1/2` and `|0.8 ᾱ / (1-p²)| ≤ 8 ᾱ ≤ 1/2`. Using `|ln(1 + t) - t| ≤ t²` for `|t| ≤ 1/2`:
- `|x_{t+1} - x_t| ≤ m · 12 ᾱ = 1200 ᾱ` uniformly in `z, v`.
- Taking expectation under `P(u) = P(d) = 1/2` and using `|1/p² - 1/r| ≤ ᾱ / 0.01`, `|1/(1-p²) - 1/(1-r)| ≤ ᾱ / 0.01`:
  $$E[\Delta x_t \mid \mathcal{F}_t] = -k\bar{\alpha}\, g(r_t) + R_t, \qquad |R_t| \le 5528\,\bar{\alpha}^2 \quad\text{uniformly on } r_t \in (2/5, 9/10). \tag{2}$$
  Indeed, on `p² ∈ (0.4, 0.9)` and `1 - p² ∈ (0.1, 0.6)`, we have `0.8/p² ≤ 2`, `0.8/(1 - p²) ≤ 8`, `|p² - r| = ᾱ(0.9 - r) ≤ 0.5 ᾱ`, `0.5/(r p²) ≤ 0.5/0.16 = 3.125 < 3.2`, and `0.5/((1 - r)(1 - p²)) ≤ 0.5/0.01 = 50`. Using `|ln(1 + t) - t| ≤ t²` for `|t| ≤ 1/2` gives:
  $$|R_t| \le \frac{m}{2}(4 + 64)\bar{\alpha}^2 + m \cdot 0.4\,(3.2 + 50)\bar{\alpha}^2 = (3400 + 2128)\bar{\alpha}^2 = 5528\,\bar{\alpha}^2.$$
  For `ᾱ ≤ ᾱ₀ = 8 × 10^{-5}`, `5528 ᾱ² ≤ 0.44224 ᾱ < 2.5 ᾱ = ¼ k ᾱ c`.

---

## 3. Joining Starting Shares to Constant Endowments (Gap 6)

Recall `β = 1/10`, `w_1 = 10^{-6}`, `w_2 = w_3 = (1 - 10^{-6})/2`. A competitive equilibrium exists by Dindo & Massari (2020, Appendix C).

**Lemma 2 (Uniform initial-share bounds for every equilibrium).** In **every** competitive equilibrium at any `ᾱ ∈ (0, ᾱ₀]` (`ᾱ₀ = 8 × 10^{-5}`), the date-0 consumption shares `φ_0 = c_0` satisfy:
1. `φ¹_0 ≤ 50/41 · 10^{-6} < 1.25 × 10^{-6}`,
2. `φ²_0 ≥ 1/4` and `φ³_0 ≥ 1/4`,
3. `x_0 = ln(φ¹_0 / φ²_0) ≤ ln(10^{-4}) - 1`,
4. `z_0 = (1/100) ln(φ³_0 / (ᾱ φ²_0)) ≥ 2/25 = 0.08`.

*Proof.* By Lemma 1, `r_t ∈ (1/10, 9/10)` at every node, so `p^i_t(σ) ∈ [1/10, 9/10]` for all `i, t, σ`. From (1),
$$q(\sigma \mid \sigma^t) = \beta \left(\sum_{i=1}^3 \varphi^i_t p^i_t(\sigma)^m\right)^{1/m} \le \beta \max_i p^i_t(\sigma) \le 0.9\,\beta,$$
so the one-period bond price satisfies **`q(u | σ^t) + q(d | σ^t) ≤ 1.8 β = 0.18`** (correcting `1.5 β` from `STATEMENT_CHECK.md` as noted in `ROUTE_CHECK.md` §7). Therefore
$$\sum_{t=1}^\infty \sum_{\sigma^t} Q(\sigma^t) \le \sum_{t=1}^\infty (0.18)^t = \frac{9}{41} < 0.22, \qquad 1 \le \sum_{t=0}^\infty \sum_{\sigma^t} Q(\sigma^t) \le \frac{50}{41} < 1.22.$$
Since `0 ≤ c^i(σ^t) ≤ e_t = 1` at every node, agent `i`'s budget constraint `∑_{t≥0} ∑_{σ^t} Q(σ^t) c^i(σ^t) = w_i ∑_{t≥0} ∑_{σ^t} Q(σ^t)` immediately yields:
- `φ¹_0 = c¹_0 ≤ (50/41) w_1 < 1.25 × 10^{-6}`.
- For `i ∈ {2, 3}`: `φ^i_0 = c^i_0 ≥ w_i - 9/41 > 0.499999 - 0.22 > 0.27 > 1/4`.

Hence `φ¹_0 / φ²_0 < 5 × 10^{-6} < e^{-1} · 10^{-4}`, giving `x_0 ≤ ln(10^{-4}) - 1`, and `φ³_0 / φ²_0 > 1/4`, so for all `ᾱ ≤ ᾱ₀ = 8 × 10^{-5}`:
$$z_0 = \frac{1}{100}\ln\frac{\varphi^3_0}{\bar{\alpha}\,\varphi^2_0} > \frac{1}{100}\ln\frac{1}{4\bar{\alpha}_0} = \frac{1}{100}\ln 3125 = \frac{8.047}{100} > 0.08. \qquad\square$$

---

## 4. Explicit 3-Piece Linear Corrector and Uniform Control of `r` (Gaps 2 & 3)

Define the explicit **3-piece linear** corrector `H : ℝ → (-∞, 0]`:
$$H(z) := \begin{cases} 0, & z \ge \tfrac{2}{25}\; (= 0.08), \\[4pt] 35\bigl(z - \tfrac{2}{25}\bigr), & 0 \le z < \tfrac{2}{25}, \\[4pt] 10\bigl(z - \tfrac{2}{25}\bigr) - 2, & z < 0. \end{cases}$$
Equivalently, `H(z) = 10 min(0, z - 2/25) + 25 max(-2/25, min(0, z - 2/25))`.
It has four key properties:
1. **Continuous** (at `z = 0`, both pieces equal `-14/5 = -2.8`; at `z = 2/25`, both equal `0`).
2. **Non-positive** (`H(z) ≤ 0` everywhere) and **`H(z) = 0` for all `z ≥ 0.08`**.
3. **Globally 35-Lipschitz** on `ℝ` (slopes in `{0, 10, 35}` — no Hölder cusp!).
4. **Uniformly bounded increment:** since `|Δz_t| ≤ ln 6` on `r ∈ (2/5, 9/10)`, `|H(z_{t+1}) - H(z_t)| ≤ 35 ln 6 < 63`.

Set **`v_0 := 10^{-4}`** and define
$$J(z, v, \bar{\alpha}) := g(r(z, v, \bar{\alpha})) + \tfrac{1}{2}\bigl(H(z^+) + H(z^-)\bigr) - H(z),$$
where `z⁺ = z - ln(p²(r)/0.4)` and `z⁻ = z - ln((1 - p²(r))/0.6)`.

**Proposition 3 (Uniform lower bound on `J`).** For every `z ∈ ℝ`, every `v ∈ [0, v_0]` (`v_0 = 10^{-4}`), and every `ᾱ ∈ (0, ᾱ₀]` (`ᾱ₀ = 8 × 10^{-5}`):
$$J(z, v, \bar{\alpha}) \ge c := \frac{1}{8} = 0.125.$$

*Proof.* First note that for any `v ∈ [0, 1]` and `ᾱ ∈ [0, 1)`, Lemma 1 gives `r(z, v, ᾱ) ∈ (2/5, 9/10)` strictly. On this range, Agent 3's coefficient `(0.4/r)^m - (0.6/(1-r))^m` in `Ψ(r)` is strictly negative, so `r(z, v, ᾱ)` is **strictly decreasing in `z`** for every `(v, ᾱ)`.

**Step A: Analytic perturbation representation of `Ψ(r) = 0`.**
Define the limit right-hand side
$$G_0(r) := \frac{m(9/10 - r)}{r(1 - r)\bigl[u(r)^m - w(r)^m\bigr]}, \qquad u(r) := \frac{3/5}{1 - r} > 1 > \frac{2/5}{r} =: w(r) > 0,$$
so that `r_0(z) = r(z, 0, 0)` solves `e^{m z} = G_0(r_0)`. Differentiating `-ln G_0(r)` for any `r ∈ (0.4, 0.9)` gives
$$-\frac{d}{dr}\ln G_0(r) = \left(\frac{1}{0.9 - r} - \frac{1}{1 - r} + \frac{1}{r}\right) + m\,\frac{u^m/(1 - r) + w^m/r}{u^m - w^m} > \frac{m}{1 - r} > \frac{100}{0.6} = \frac{500}{3}, \tag{P1}$$
since `0.9 - r < 1 - r` and `u^m > u^m - w^m > 0`.

For `v ∈ [0, 10^{-4}]` and `ᾱ ∈ (0, 8 × 10^{-5}]`, rewrite `Ψ(r) = 0` as
$$e^{m z} = G_0(r)\bigl(1 + \varepsilon(r, v, \bar{\alpha})\bigr),$$
where
$$1 + \varepsilon(r, v, \bar{\alpha}) = \underbrace{\frac{(p^2(r)/r)^m - ((1 - p^2(r))/(1 - r))^m}{m\bar{\alpha}\,\frac{0.9 - r}{r(1 - r)}}}_{1 + \varepsilon_2(r, \bar{\alpha})} - v\,\frac{r - 0.1}{0.9 - r}\underbrace{\frac{((1 - p^1(r))/(1 - r))^m - (p^1(r)/r)^m}{m\bar{\alpha}\,\frac{r - 0.1}{r(1 - r)}}}_{1 + \varepsilon_1(r, \bar{\alpha})}.$$
- Write `c_1 := (0.9 - r)/r ∈ (0, 5/4]` and `c_2 := (0.9 - r)/(1 - r) ∈ (0, 5/6]`. Using `0 ≤ (1+x)^m - 1 - mx ≤ \frac{m(m-1)}{2} x² (1+x)^{m-2}` (with `m = 100`, `ᾱ c_1 ≤ 10^{-4}`, `(1 + ᾱ c_1)^{98} < 1.01`) and `0 ≤ my - (1 - (1-y)^m) ≤ \frac{m(m-1)}{2} y²`:
  $$|\varepsilon_2(r, \bar{\alpha})| \le \frac{4950\,\bar{\alpha}^2 (1.01 c_1^2 + c_2^2)}{100\,\bar{\alpha}(c_1 + c_2)} \le 49.5 \cdot 1.01 \cdot 1.25\,\bar{\alpha} < 63\,\bar{\alpha} \le 0.00504 < 0.006.$$
- Write `d_1 := (r - 0.1)/r ∈ (3/4, 8/9]` and `d_2 := (r - 0.1)/(1 - r) ∈ (1/2, 8]`. Since `(1 + ᾱ d_2)^m - 1 ≤ m ᾱ d_2 (1 + ᾱ d_2)^{m-1}` (with `ᾱ d_2 ≤ 6.4 × 10^{-4}`, `(1 + ᾱ d_2)^{99} < 1.07`) and `1 - (1 - ᾱ d_1)^m ≤ m ᾱ d_1`:
  $$0 < 1 + \varepsilon_1(r, \bar{\alpha}) \le 1.07.$$

Therefore, for **every** `r ∈ (0.4, 0.89]`, `v ∈ [0, 10^{-4}]`, and `ᾱ ∈ (0, 8 × 10^{-5}]`, we have `v(r - 0.1)/(0.9 - r) ≤ 10^{-4} · 0.8/0.01 = 0.008`, hence
$$|\varepsilon(r, v, \bar{\alpha})| \le 0.006 + 0.008 \cdot 1.07 < 0.015, \qquad \bigl|\ln(1 + \varepsilon(r, v, \bar{\alpha}))\bigr| \le 0.016. \tag{P2}$$

**Step B: Three-region lower bound for all `z ∈ ℝ, v ∈ [0, 10^{-4}], ᾱ ∈ (0, 8 × 10^{-5}]`.**
1. *Left tail `z ≤ -1.60`:* Since `ln G_0(0.88) = 100 z_0(0.88) = -158.0025`, (P2) gives `ln(G_0(0.88)(1 + ε)) ≥ -158.02 > -160 ≥ m z`, so by monotonicity `r(z, v, ᾱ) > 0.88`. Note that `H(u) ≥ 10(u - 0.08) - 2` holds for all `u ≤ 0.28` (in particular for all `u < 0.20`), and here `z⁺ < z < 0 < 0.20` and `z⁻ ≤ z + ln 6 ≤ -1.60 + 1.7918 = 0.1918 < 0.20`, with equality at `z < 0`. Since `d(½ || p²(r)) ≥ d(½ || r)` for `p²(r) ≥ r > 1/2`:
   $$J(z, v, \bar{\alpha}) \ge g(r) + 10\bigl(d(\tfrac{1}{2} \| r) - d(\tfrac{1}{2} \| \tfrac{2}{5})\bigr) =: h(r).$$
   On `[0.88, 0.9]`, `h'(r) = (r(1-r)(10r - 4) - 1/2) / (r(1-r))²`, whose numerator has derivative `(1 - 2r)(10r - 4) + 10 r(1-r) < -0.76 · 4.8 + 1.06 < -2.5 < 0`. Hence `h` attains its minimum on `[0.88, 0.9]` at an endpoint:
   $$J(z, v, \bar{\alpha}) \ge \min\{h(0.88),\, h(0.90)\} = \min\{+0.506418,\, +0.459702\} > +0.459 > \frac{1}{8}.$$
2. *Right tail `z ≥ 0.10`:* Since `ln G_0(0.40003) = 100 z_0(0.40003) = +9.7223`, (P2) gives `ln(G_0(0.40003)(1 + ε)) < 9.74 < 10.0 ≤ m z`, so `r(z, v, ᾱ) < 0.40003`. Then `p²(r) ≤ r + 0.5 ᾱ < 0.40007`, so `z⁺ ≥ 0.10 - ln(0.40007/0.4) > 0.0998 > 0.08` and `z⁻ > z > 0.08`. Thus `H(z) = H(z⁺) = H(z⁻) = 0`, and
   $$J(z, v, \bar{\alpha}) = g(r) \ge g(0.40003) > +0.416 > \frac{1}{8}.$$
3. *Middle region `z ∈ [-1.60, 0.10]`:* Here `r_0(z) ≤ r_0(-1.60) ≈ 0.882252 < 0.89`, and at `r = 0.89`, `ln G_0(0.89) = -167.3211`, so `ln(G_0(0.89)(1 + ε)) < -167.30 < -160 ≤ m z`, giving `r(z, v, ᾱ) < 0.89` as well. By the mean value theorem, (P1), and (P2):
   $$|r(z, v, \bar{\alpha}) - r_0(z)| = \frac{|\ln G_0(r) - \ln G_0(r_0)|}{|(\ln G_0)'(\xi)|} \le \frac{0.016}{500/3} = 0.000096 < 10^{-4}$$
   for **every** `z ∈ [-1.60, 0.10]`, **every** `v ∈ [0, 10^{-4}]`, and **every** `ᾱ ∈ (0, 8 × 10^{-5}]`.
   On `r ∈ (0.4, 0.9)`, `|g'(r)| = (r² - r + 0.5)/(r(1-r))² ≤ 0.41/0.09² < 51`, `H` is `35`-Lipschitz, `|z⁺ - z⁺_0| ≤ 2.5(|r - r_0| + 0.5 ᾱ)`, and `|z⁻ - z⁻_0| ≤ 10(|r - r_0| + 0.5 ᾱ)`, so
   $$|J(z, v, \bar{\alpha}) - J(z, 0, 0)| \le 51|r - r_0| + \frac{35}{2}(2.5 + 10)\bigl(|r - r_0| + 0.5\bar{\alpha}\bigr) < 270|r - r_0| + 110\bar{\alpha}.$$
   In `verify_certificate_100.py` (which uses Python 64-bit IEEE-754 floating point, not directed-rounding rationals), partitioning `[-1.60, 0.10]` into `N = 8000` monotone subintervals gives `J(z, 0, 0) ≥ +0.174598` (worst subinterval `[-0.4081, -0.4079]`, with `r_0(-1.60) ≈ 0.882252`, `r_0(0.10) ≈ 0.400023`). Combining with `|r - r_0| < 10^{-4}` and `ᾱ ≤ 8 × 10^{-5}` gives:
   $$J(z, v, \bar{\alpha}) \ge 0.174598 - (270 \times 10^{-4} + 110 \times 8 \times 10^{-5}) = +0.138798 > \frac{1}{8} = 0.125,$$
   leaving a safety margin of `> +0.013` over `1/8`. ∎

---

## 5. Supermartingale, Exit Probability, and Divergence (Gaps 4 & 5)

Set `k := 0.8/γ = 80`, `c := 1/8`, and define
$$N_t := x_t - k\bar{\alpha}\, H(z_t), \qquad \tau := \inf\{t \ge 0 : x_t > \ln v_0\}.$$

1. **Lower bound:** Since `H ≤ 0`, **`N_t ≥ x_t`** everywhere.
2. **Negative drift before `τ`:** On `{t < τ}` (`v_t ≤ v_0 = 10^{-4}`), by (2) and Proposition 3:
   $$E[\Delta N_t \mid \mathcal{F}_t] = -k\bar{\alpha}\, J(z_t, v_t, \bar{\alpha}) + R_t \le -k\bar{\alpha} c + 5528\bar{\alpha}^2 \le -\frac{1}{2} k\bar{\alpha} c = -5\bar{\alpha}$$
   for all `ᾱ ≤ ᾱ₀ = 8 × 10^{-5}` (since `5528 ᾱ₀ = 0.44224 < 5`).
3. **Uniform step bound before `τ`:** On `{t < τ}`, `r_t ∈ (0.4, 0.9)`, so `|Δx_t| ≤ 100 ln(1 + 8 ᾱ) ≤ 800 ᾱ`, and `|ΔH(z_t)| ≤ 35 ln 6 < 63`. Hence
   $$|\Delta N_t| \le |\Delta x_t| + k\bar{\alpha}|\Delta H(z_t)| \le (800 + 80 \cdot 63)\bar{\alpha} < 6000\,\bar{\alpha} =: C\bar{\alpha}.$$
4. **Exponential supermartingale & exit probability:** Set
   $$c' := \min\!\left(\frac{1}{C},\; \frac{k c}{2 C^2}\right) = \frac{5}{3.6 \times 10^7} = \frac{1}{7.2 \times 10^6} > 0, \qquad s := \frac{c'}{\bar{\alpha}}.$$
   Then `|s ΔN_t| ≤ c' C ≤ 1` on `{t < τ}`. Using `e^y ≤ 1 + y + y²` for `|y| ≤ 1`:
   $$E\bigl[e^{s \Delta N_t} \mid \mathcal{F}_t\bigr] \le 1 + s E[\Delta N_t \mid \mathcal{F}_t] + s^2 E[(\Delta N_t)^2 \mid \mathcal{F}_t] \le 1 - \frac{k c}{2} c' + C^2 (c')^2 \le 1.$$
   Thus `M_t := exp(s N_{t ∧ τ})` is a nonnegative supermartingale. By Lemma 2, `z_0 ≥ 0.08` (so `H(z_0) = 0`) and `x_0 ≤ ln v_0 - 1`, hence `N_0 = x_0 ≤ ln v_0 - 1`. On `{τ ≤ t}`, `N_τ ≥ x_τ > ln v_0`. Therefore:
   $$P(\tau \le t)\, e^{s \ln v_0} \le E[M_t] \le M_0 = e^{s N_0} \le e^{s(\ln v_0 - 1)} \implies P(\tau \le t) \le e^{-s} = e^{-c'/\bar{\alpha}}.$$
   Letting `t → ∞` by monotone convergence gives:
   $$P(\tau < \infty) \le \exp\!\left(-\frac{c'}{\bar{\alpha}}\right) \xrightarrow[\bar{\alpha} \to 0]{} 0. \tag{3}$$

5. **Lower bound on `\underline{d}(P || p^{RN}_{ᾱ})`:**
   Let `M_t^{(1)} := N_t - N_0 - ∑_{j=0}^{t-1} E[ΔN_j | F_j]` and `M_t^{(2)} := x_t - x_0 - ∑_{j=0}^{t-1} E[Δx_j | F_j]` be martingales with uniformly bounded increments (stopped at `τ`, bounded by `2 C ᾱ` and `1600 ᾱ` respectively). By Azuma–Hoeffding, for any `δ > 0`, `P(|M_{t∧τ}^{(i)}| ≥ δ t) ≤ 2 exp(-δ² t / (2 B_i²))` is summable in `t`, so by Borel–Cantelli `M_{t∧τ}^{(i)} / t → 0` `P`-a.s.

   On `{τ = ∞}`:
   - `limsup_{t→∞} (N_t - N_0) / t ≤ -½ k ᾱ c` `P`-a.s., and since `x_t ≤ N_t`, `limsup_{t→∞} (x_t - x_0) / t ≤ -½ k ᾱ c`.
   - From (2), `x_t - x_0 = -k ᾱ ∑_{j=0}^{t-1} g(r_j) + ∑_{j=0}^{t-1} R_j + M_t^{(2)}`, with `|R_j| ≤ 5528 ᾱ² ≤ ¼ k ᾱ c` for all `ᾱ ≤ ᾱ₀ = 8 × 10^{-5}`. Dividing by `-k ᾱ < 0` flips `limsup` to `liminf` and `≤` to `≥`:
     $$\liminf_{t \to \infty} \frac{1}{t}\sum_{j=0}^{t-1} g(r_j) \ge \frac{c}{2} - \frac{5528}{k}\,\bar{\alpha} \ge \frac{c}{4} = \frac{1}{32} > 0 \qquad P\text{-a.s. on } \{\tau = \infty\}.$$
   - For every `r ∈ (0.1, 0.9)`, `r(1 - r) ≥ 0.09`, so `g(r) = (½ - r)/(r(1-r)) ≤ |½ - r|/0.09`. By Pinsker's inequality `d(½ || r) ≥ 2(½ - r)²` and Jensen's inequality:
     $$\underline{d}(P \| p^{RN}_{\bar{\alpha}}) = \liminf_{t \to \infty} \frac{1}{t}\sum_{j=0}^{t-1} d(\tfrac{1}{2} \| r_j) \ge 2\left(\liminf_{t \to \infty} \frac{1}{t}\sum_{j=0}^{t-1} |\tfrac{1}{2} - r_j|\right)^2 \ge 2\left(0.09 \cdot \frac{c}{4}\right)^2 = 2\left(\frac{0.09}{32}\right)^2 =: \eta > 0$$
     `P`-a.s. on `{τ = ∞}`, where `η ≈ 1.582 × 10^{-5}` is **independent of `ᾱ`**.

6. **Limit over `ᾱ → 0` (Gap 5):**
   For **every** sequence `ᾱ_n → 0` in `(0, ᾱ₀]`, let `E_n := {\underline{d}(P || p^{RN}_{ᾱ_n}) ≥ η}`. By (3), `P(E_n) ≥ 1 - e^{-c'/ᾱ_n} → 1`. By reverse Fatou's lemma:
   $$P\!\left(\limsup_{n \to \infty} E_n\right) \ge \limsup_{n \to \infty} P(E_n) = 1.$$
   Hence on a set of full probability, `d̄(P || p^{RN}_{ᾱ_n}) ≥ \underline{d}(P || p^{RN}_{ᾱ_n}) ≥ η > 0` for infinitely many `n`, contradicting `\lim_{ᾱ→0} d̄(P || p^{RN}_{ᾱ}) = 0` `P`-a.s. (and also contradicting convergence in probability and in `L¹`). ∎
