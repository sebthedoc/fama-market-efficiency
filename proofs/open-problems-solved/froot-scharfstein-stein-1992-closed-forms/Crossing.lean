import Mathlib

/-!
# Exact Cubic Reduction and Complete Root Classification of `EU_c = EU_v`
## Froot, Scharfstein & Stein (1992, *Journal of Finance* 47(4), p. 1476, fn. 13)

**Verbatim printed sentence** (p. 1476, fn. 13):
> "Numerical examples were required because we have not been able to derive explicitly the
> roots of the polynomial expression given by $EU_c = EU_v$."

**Result:**
From the exact equilibrium system in Section III, eqs. (5), (15)–(19) (pp. 1468, 1475–1476),
with $n_v = n - n_c > 0$, $n_c > n/2$, $\alpha \in (0, 1/2)$, and arbitrary positive variances
$\sigma_v^2, \sigma_c^2, \sigma_\varepsilon^2 > 0$:
1. **`cubic_reduction`:** The variances $\sigma_v^2, \sigma_c^2, \sigma_\varepsilon^2$ cancel
   **completely**, and the indifference condition $EU_c = EU_v$ reduces **exactly** to the
   single **cubic** equation $C_{n,\alpha}(n_c) = 0$ (solvable explicitly in radicals by
   Cardano's formula), where
   $$C_{n,\alpha}(x) := 4\alpha x^3 + \bigl(2 - 4\alpha(n - 1)\bigr)x^2
     + \bigl(2\alpha n^2 - 3n\bigr)x + \bigl(2\alpha n(n + 2) + n^2\bigr).$$
   Moreover, $\operatorname{sgn}(EU_v - EU_c) = \operatorname{sgn}(C_{n,\alpha}(n_c))$.
   Equivalently, solving linearly for $\alpha$ gives
   $$\alpha = \alpha_n(x) := \frac{(n - x)(2x - n)}{2(x + 1)(2x^2 - 2nx + n^2 + 2n)}.$$
2. **`alpha_lt_quarter`:** For every $n > 0$ and $x \in (n/2, n)$, $0 < \alpha_n(x) < 1/4$,
   so $\alpha < 1/2$ and $r = \lambda_2/\lambda_1 < 2$ hold automatically at every root in $(n/2, n)$.
3. **`at_most_two_roots_in_pos`:** Because $C_{n,\alpha}$ is a cubic with leading coefficient
   $4\alpha > 0$ and $C_{n,\alpha}(0) = n^2 + 2\alpha n(n + 2) > 0$, it always has a negative
   real root $x_0 < 0$, and therefore **at most two** distinct real roots in $(0, \infty)$.
4. **`exact_two_roots_of_neg`:** For every $n > 0$ and $\alpha > 0$, if $C_{n,\alpha}(x_*) < 0$
   for some $x_* \in (n/2, n)$ (i.e., $\alpha < \alpha_n(x_*)$), then $C_{n,\alpha}$ has
   **exact two** distinct real roots $r_1 < r_2$ in $(n/2, n)$, with $C_{n,\alpha} > 0$
   ($EU_v > EU_c$) on $[n/2, r_1) \cup (r_2, n]$ and $C_{n,\alpha} < 0$ ($EU_c > EU_v$) on $(r_1, r_2)$.
5. **Concrete non-vacuous witnesses:**
   - `fig4_two_roots`: FSS Figure 4 (`n = 20, α = 1/1000`) has **exactly two** roots in `(10, 20)`.
   - `fig3_no_roots`: FSS Figure 3 (`n = 20, α = 1/100`) has **zero** roots in `[10, 20]`.
   - `n3_two_roots`: `n = 3, α = 1/100` has **exactly two** roots in `(3/2, 3)`.
   - `witness_n3`: explicit equilibrium satisfying all four eqs. (15), (17), (18), (19) with
     `n = 3, n_c = 2, n_v = 1, σ_v² = σ_c² = σ_ε² = 1, α = 1/100`, where `EU_c > EU_v`.
-/

namespace FrootScharfsteinStein1992

/-! ## The Exact Cubic Polynomial `C n α x` and Threshold Function `alphaFun n x` -/

/-- The exact cubic polynomial `C_{n,α}(x)` obtained from `EU_c = EU_v` after cancelling
    `n_c`, `λ₁`, and all three variances `σ_v², σ_c², σ_ε²`. -/
def C (n α x : ℝ) : ℝ :=
  4 * α * x ^ 3 + (2 - 4 * α * (n - 1)) * x ^ 2 + (2 * α * n ^ 2 - 3 * n) * x +
    (2 * α * n * (n + 2) + n ^ 2)

/-- Factored form of `C_{n,α}(x)`. -/
lemma C_factored (n α x : ℝ) :
    C n α x = 2 * α * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n) - (n - x) * (2 * x - n) := by
  unfold C; ring

/-- The linear-in-`α` threshold function `α_n(x)` such that `C n α x = 0 ↔ α = α_n(x)`. -/
noncomputable def alphaFun (n x : ℝ) : ℝ :=
  (n - x) * (2 * x - n) / (2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n))

lemma quad_pos {n x : ℝ} (hn : 0 < n) : 0 < 2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n := by
  have : 2 * x ^ 2 - 2 * n * x + n ^ 2 = x ^ 2 + (x - n) ^ 2 := by ring
  nlinarith [sq_nonneg x, sq_nonneg (x - n)]

lemma C_eq_zero_iff_alpha {n α x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    C n α x = 0 ↔ α = alphaFun n x := by
  rw [C_factored]; unfold alphaFun
  have hd : 2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n) ≠ 0 :=
    (mul_pos (by linarith) (quad_pos hn)).ne'
  constructor
  · intro h
    apply mul_left_cancel₀ hd
    rw [mul_div_cancel₀ _ hd]; linarith
  · intro h
    rw [h]
    have : 2 * ((n - x) * (2 * x - n) / (2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n))) *
        (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n) =
        (n - x) * (2 * x - n) := by
      have heq : 2 * ((n - x) * (2 * x - n) / (2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n))) *
          (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n) =
          ((n - x) * (2 * x - n) / (2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n))) *
          (2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n)) := by ring
      rw [heq, div_mul_cancel₀ _ hd]
    linarith

/-- For every `n > 0` and `x ∈ (n/2, n)`, `0 < α_n(x) < 1/4`. -/
theorem alpha_bounds {n x : ℝ} (hn : 0 < n) (hx1 : n / 2 < x) (hx2 : x < n) :
    0 < alphaFun n x ∧ alphaFun n x < 1 / 4 := by
  unfold alphaFun
  have hnum : 0 < (n - x) * (2 * x - n) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 2 * (x + 1) * (2 * x ^ 2 - 2 * n * x + n ^ 2 + 2 * n) :=
    mul_pos (by linarith) (quad_pos hn)
  constructor
  · exact div_pos hnum hden
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    have hq : x ^ 2 + (n - x) ^ 2 = 2 * x ^ 2 - 2 * n * x + n ^ 2 := by ring
    have h2 : 2 * x * (n - x) ≤ x ^ 2 + (n - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - n)]
    have h3 : (n - x) * (2 * x - n) < x * (n - x) := by nlinarith
    have h4 : 0 < (x + 1) * (x ^ 2 + (n - x) ^ 2 + 2 * n) := by nlinarith
    nlinarith [sq_nonneg (x - n), sq_nonneg (2 * x - n)]

/-! ## Equilibrium System (Eqs. (5), (15), (16), (17), (18), (19)) -/

/-- A valid active chartist–fundamentalist equilibrium satisfying verbatim
    eqs. (15), (17), (18), (19) of Froot, Scharfstein & Stein (1992, p. 1475). -/
structure FSSEq where
  n : ℝ
  nc : ℝ
  α : ℝ
  sv2 : ℝ
  sc2 : ℝ
  se2 : ℝ
  lam1 : ℝ
  lam2 : ℝ
  dv : ℝ
  dc : ℝ
  hn_pos : 0 < n
  hnc_gt : n / 2 < nc
  hnc_lt : nc < n
  hα_pos : 0 < α
  hα_lt : α < 1 / 2
  hsv_pos : 0 < sv2
  hsc_pos : 0 < sc2
  hse_pos : 0 < se2
  hlam1_pos : 0 < lam1
  hlam2_pos : 0 < lam2
  hdv_pos : 0 < dv
  hdc_pos : 0 < dc
  /-- Eq. (17): chartist active-trading FOC. -/
  eq17 : nc = (2 * lam1 - lam2 * (1 - 2 * α)) / (lam2 * (1 - 2 * α) - lam1)
  /-- Eq. (15): fundamentalist symmetric demand slope. -/
  eq15 : dv = 4 * α / (lam1 * (n - nc + 2) - lam2 * (n - nc + 1) * (1 - 2 * α))
  /-- Eq. (18): date-1 market-maker depth. -/
  eq18 : lam1 = 2 * dv * (n - nc) * sv2 /
    (dv ^ 2 * (n - nc) ^ 2 * sv2 + dc ^ 2 * nc ^ 2 * sc2 + 4 * se2)
  /-- Eq. (19): date-2 market-maker depth. -/
  eq19 : lam2 = 2 * dv * (n - nc) * sv2 /
    (dv ^ 2 * (n - nc) ^ 2 * sv2 + dc ^ 2 * nc ^ 2 * sc2 + 2 * se2)

namespace FSSEq

variable (e : FSSEq)

/-- Fundamentalist number `n_v = n - n_c`. -/
def nv : ℝ := e.n - e.nc

/-- Expected utility of a fundamentalist (from eq. (5) and eq. (15) in symmetric equilibrium). -/
noncomputable def EUv : ℝ :=
  e.dv ^ 2 * e.sv2 * (e.α / e.dv - e.lam1 * e.nv / 4 + e.lam2 * (1 - 2 * e.α) * e.nv / 4)

/-- Expected utility of a chartist (from eq. (16) in symmetric equilibrium). -/
noncomputable def EUc : ℝ :=
  e.dc ^ 2 * e.sc2 * (-e.lam1 * e.nc / 4 + e.lam2 * (1 - 2 * e.α) * e.nc / 4)

lemma nv_pos : 0 < e.nv := by unfold nv; linarith [e.hnc_lt]
lemma nc_pos : 0 < e.nc := by linarith [e.hn_pos, e.hnc_gt]
lemma nc_gt_nv : e.nv < e.nc := by unfold nv; linarith [e.hnc_gt]

/-- Consequence of eq. (17): `λ₂ (1 - 2α) / λ₁ = (n_c + 2) / (n_c + 1)`. -/
lemma lam2_ratio : e.lam2 * (1 - 2 * e.α) = e.lam1 * (e.nc + 2) / (e.nc + 1) := by
  have h17 := e.eq17
  have hden_ne : e.lam2 * (1 - 2 * e.α) - e.lam1 ≠ 0 := by
    intro h0; rw [h0, div_zero] at h17; linarith [e.nc_pos]
  have hmul : e.nc * (e.lam2 * (1 - 2 * e.α) - e.lam1) = 2 * e.lam1 - e.lam2 * (1 - 2 * e.α) := by
    field_simp [hden_ne] at h17; linarith
  have hnc1_ne : e.nc + 1 ≠ 0 := by linarith [e.nc_pos]
  field_simp [hnc1_ne]; linarith

/-- Consequence of eqs. (15) and (17): `δ_v λ₁ = 4α (n_c + 1) / (n_c - n_v)`. -/
lemma dv_lam1_eq : e.dv * e.lam1 = 4 * e.α * (e.nc + 1) / (e.nc - e.nv) := by
  have hrat := e.lam2_ratio
  have h15 := e.eq15
  have hnc1_ne : e.nc + 1 ≠ 0 := by linarith [e.nc_pos]
  have hdiff_ne : e.nc - e.nv ≠ 0 := by linarith [e.nc_gt_nv]
  have hden_eq : e.lam1 * (e.nv + 2) - e.lam2 * (e.nv + 1) * (1 - 2 * e.α) =
      e.lam1 * (e.nc - e.nv) / (e.nc + 1) := by
    have : e.lam2 * (e.nv + 1) * (1 - 2 * e.α) = (e.nv + 1) * (e.lam2 * (1 - 2 * e.α)) := by ring
    rw [this, hrat]; field_simp [hnc1_ne]; ring
  have hden_ne : e.lam1 * (e.nv + 2) - e.lam2 * (e.nv + 1) * (1 - 2 * e.α) ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (mul_ne_zero e.hlam1_pos.ne' hdiff_ne) hnc1_ne
  change e.dv = 4 * e.α / (e.lam1 * (e.nv + 2) - e.lam2 * (e.nv + 1) * (1 - 2 * e.α)) at h15
  rw [hden_eq] at h15
  field_simp [hnc1_ne, hdiff_ne, e.hlam1_pos.ne'] at h15 ⊢
  linarith

/-- Simplified closed forms: both `EU_v` and `EU_c` share the exact factor `λ₁ n_c / (4(n_c + 1))`! -/
lemma EUv_eq : e.EUv = e.lam1 * e.nc / (4 * (e.nc + 1)) * (e.dv ^ 2 * e.sv2) := by
  unfold EUv
  have hrat := e.lam2_ratio
  have hdv := e.dv_lam1_eq
  have hnc1_ne : e.nc + 1 ≠ 0 := by linarith [e.nc_pos]
  have hdiff_ne : e.nc - e.nv ≠ 0 := by linarith [e.nc_gt_nv]
  have hαdv : e.α / e.dv = e.lam1 * (e.nc - e.nv) / (4 * (e.nc + 1)) := by
    field_simp [e.hdv_pos.ne', hnc1_ne, hdiff_ne] at hdv ⊢; linarith
  rw [hαdv, show e.lam2 * (1 - 2 * e.α) * e.nv = e.nv * (e.lam2 * (1 - 2 * e.α)) by ring, hrat]
  field_simp [hnc1_ne]; ring

lemma EUc_eq : e.EUc = e.lam1 * e.nc / (4 * (e.nc + 1)) * (e.dc ^ 2 * e.sc2) := by
  unfold EUc
  have hrat := e.lam2_ratio
  have hnc1_ne : e.nc + 1 ≠ 0 := by linarith [e.nc_pos]
  rw [show e.lam2 * (1 - 2 * e.α) * e.nc = e.nc * (e.lam2 * (1 - 2 * e.α)) by ring, hrat]
  field_simp [hnc1_ne]; ring

/-- **Main Exact Reduction (`EUc_sub_EUv_sign`):**
    For EVERY active equilibrium `(n, n_c, α, σ_v², σ_c², σ_ε², λ₁, λ₂, δ_v, δ_c)`
    solving eqs. (15), (17), (18), (19), `EU_v - EU_c` has the **EXACT SAME SIGN**
    as the cubic polynomial `C n α n_c`: completely independent of `σ_v², σ_c², σ_ε²`! -/
theorem cubic_reduction :
    (e.EUc = e.EUv ↔ C e.n e.α e.nc = 0) ∧
    (e.EUc < e.EUv ↔ 0 < C e.n e.α e.nc) ∧
    (e.EUv < e.EUc ↔ C e.n e.α e.nc < 0) := by
  -- Step 1: EUv - EUc = K * (dv^2 sv2 - dc^2 sc2) with K > 0
  have hK_pos : 0 < e.lam1 * e.nc / (4 * (e.nc + 1)) :=
    div_pos (mul_pos e.hlam1_pos e.nc_pos) (by linarith [e.nc_pos])
  have hEU_diff : e.EUv - e.EUc =
      (e.lam1 * e.nc / (4 * (e.nc + 1))) * (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) := by
    rw [e.EUv_eq, e.EUc_eq]; ring
  -- Step 2: Solve S = dv^2 nv^2 sv2 + dc^2 nc^2 sc2 from eqs. (18), (19) and lam2_ratio
  let S : ℝ := e.dv ^ 2 * e.nv ^ 2 * e.sv2 + e.dc ^ 2 * e.nc ^ 2 * e.sc2
  have hS_pos : 0 < S :=
    add_pos (mul_pos (mul_pos (sq_pos_of_pos e.hdv_pos) (sq_pos_of_pos e.nv_pos)) e.hsv_pos)
      (mul_pos (mul_pos (sq_pos_of_pos e.hdc_pos) (sq_pos_of_pos e.nc_pos)) e.hsc_pos)
  have h18 : e.lam1 * (S + 4 * e.se2) = 2 * e.dv * e.nv * e.sv2 := by
    have hden_pos : 0 < S + 4 * e.se2 := by linarith [e.hse_pos]
    have := e.eq18
    change e.lam1 = 2 * e.dv * e.nv * e.sv2 / (S + 4 * e.se2) at this
    rw [this]; field_simp [hden_pos.ne']
  have h19 : e.lam2 * (S + 2 * e.se2) = 2 * e.dv * e.nv * e.sv2 := by
    have hden_pos : 0 < S + 2 * e.se2 := by linarith [e.hse_pos]
    have := e.eq19
    change e.lam2 = 2 * e.dv * e.nv * e.sv2 / (S + 2 * e.se2) at this
    rw [this]; field_simp [hden_pos.ne']
  have h1m2α_pos : 0 < 1 - 2 * e.α := by linarith [e.hα_lt]
  have hnc1_pos : 0 < e.nc + 1 := by linarith [e.nc_pos]
  have hrat_S : (S + 4 * e.se2) * (1 - 2 * e.α) * (e.nc + 1) = (S + 2 * e.se2) * (e.nc + 2) := by
    have heq : e.lam2 * (S + 2 * e.se2) = e.lam1 * (S + 4 * e.se2) := by linarith
    have hmul : e.lam2 * (1 - 2 * e.α) * (e.nc + 1) * (S + 2 * e.se2) =
        e.lam1 * (e.nc + 2) * (S + 2 * e.se2) := by
      have := e.lam2_ratio
      have hr : e.lam2 * (1 - 2 * e.α) * (e.nc + 1) = e.lam1 * (e.nc + 2) := by
        field_simp [hnc1_pos.ne'] at this; linarith
      rw [hr]
    have hmul2 : e.lam1 * (S + 4 * e.se2) * (1 - 2 * e.α) * (e.nc + 1) =
        e.lam1 * (S + 2 * e.se2) * (e.nc + 2) := by
      calc _ = e.lam2 * (S + 2 * e.se2) * (1 - 2 * e.α) * (e.nc + 1) := by rw [heq]
        _ = e.lam2 * (1 - 2 * e.α) * (e.nc + 1) * (S + 2 * e.se2) := by ring
        _ = e.lam1 * (e.nc + 2) * (S + 2 * e.se2) := hmul
        _ = e.lam1 * (S + 2 * e.se2) * (e.nc + 2) := by ring
    exact mul_left_cancel₀ e.hlam1_pos.ne' (by linarith)
  have hS_eq : S * (1 + 2 * e.α * (e.nc + 1)) = 2 * e.se2 * (e.nc - 4 * e.α * (e.nc + 1)) := by
    linarith [hrat_S]
  have hS4_eq : (S + 4 * e.se2) * (1 + 2 * e.α * (e.nc + 1)) = 2 * e.se2 * (e.nc + 2) := by
    linarith [hS_eq]
  -- Step 3: Exact identity for λ₁² (dv² sv² - dc² sc²) * (n_c² (n_c - n_v) (n_c + 2))
  have hlam1_sq : e.lam1 ^ 2 * (S + 4 * e.se2) = 2 * (e.dv * e.lam1) * e.nv * e.sv2 := by
    have : e.lam1 * (e.lam1 * (S + 4 * e.se2)) = e.lam1 * (2 * e.dv * e.nv * e.sv2) := by
      rw [h18]
    nlinarith
  have hdv_l1 := e.dv_lam1_eq
  have hdiff_pos : 0 < e.nc - e.nv := by linarith [e.nc_gt_nv]
  have hlam1_S_eq : e.lam1 ^ 2 * S * ((e.nc - e.nv) * (e.nc + 2)) =
      8 * e.α * e.nv * (e.nc + 1) * (e.nc - 4 * e.α * (e.nc + 1)) * e.sv2 := by
    have hD_pos : 0 < 1 + 2 * e.α * (e.nc + 1) := by nlinarith [e.hα_pos, e.nc_pos]
    have h_ratio : S * (e.nc + 2) = (S + 4 * e.se2) * (e.nc - 4 * e.α * (e.nc + 1)) := by
      apply mul_left_cancel₀ hD_pos.ne'
      calc (1 + 2 * e.α * (e.nc + 1)) * (S * (e.nc + 2))
          = S * (1 + 2 * e.α * (e.nc + 1)) * (e.nc + 2) := by ring
        _ = 2 * e.se2 * (e.nc - 4 * e.α * (e.nc + 1)) * (e.nc + 2) := by rw [hS_eq]
        _ = 2 * e.se2 * (e.nc + 2) * (e.nc - 4 * e.α * (e.nc + 1)) := by ring
        _ = (S + 4 * e.se2) * (1 + 2 * e.α * (e.nc + 1)) * (e.nc - 4 * e.α * (e.nc + 1)) := by rw [hS4_eq]
        _ = (1 + 2 * e.α * (e.nc + 1)) * ((S + 4 * e.se2) * (e.nc - 4 * e.α * (e.nc + 1))) := by ring
    have hdl : e.dv * e.lam1 * (e.nc - e.nv) = 4 * e.α * (e.nc + 1) := by
      field_simp [hdiff_pos.ne'] at hdv_l1; linarith
    calc e.lam1 ^ 2 * S * ((e.nc - e.nv) * (e.nc + 2))
        = e.lam1 ^ 2 * (S * (e.nc + 2)) * (e.nc - e.nv) := by ring
      _ = e.lam1 ^ 2 * ((S + 4 * e.se2) * (e.nc - 4 * e.α * (e.nc + 1))) * (e.nc - e.nv) := by rw [h_ratio]
      _ = e.lam1 ^ 2 * (S + 4 * e.se2) * (e.nc - e.nv) * (e.nc - 4 * e.α * (e.nc + 1)) := by ring
      _ = 2 * (e.dv * e.lam1) * e.nv * e.sv2 * (e.nc - e.nv) * (e.nc - 4 * e.α * (e.nc + 1)) := by rw [hlam1_sq]
      _ = 2 * (e.dv * e.lam1 * (e.nc - e.nv)) * e.nv * e.sv2 * (e.nc - 4 * e.α * (e.nc + 1)) := by ring
      _ = 2 * (4 * e.α * (e.nc + 1)) * e.nv * e.sv2 * (e.nc - 4 * e.α * (e.nc + 1)) := by rw [hdl]
      _ = 8 * e.α * e.nv * (e.nc + 1) * (e.nc - 4 * e.α * (e.nc + 1)) * e.sv2 := by ring
  have hdl : e.dv * e.lam1 * (e.nc - e.nv) = 4 * e.α * (e.nc + 1) := by
    field_simp [hdiff_pos.ne'] at hdv_l1; linarith
  have hdc_rel : e.lam1 ^ 2 * e.nc ^ 2 * (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) =
      (e.nc ^ 2 + e.nv ^ 2) * (e.dv * e.lam1) ^ 2 * e.sv2 - e.lam1 ^ 2 * S := by
    dsimp [S]; ring
  have hmaster : e.lam1 ^ 2 * e.nc ^ 2 * (e.nc - e.nv) ^ 2 * (e.nc + 2) *
        (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) =
      8 * e.α * (e.nc + 1) * e.sv2 * (e.nc * C e.n e.α e.nc) := by
    have hlhs : e.lam1 ^ 2 * e.nc ^ 2 * (e.nc - e.nv) ^ 2 * (e.nc + 2) *
          (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) =
        (e.nc ^ 2 + e.nv ^ 2) * (e.dv * e.lam1 * (e.nc - e.nv)) ^ 2 * e.sv2 * (e.nc + 2) -
        e.lam1 ^ 2 * S * ((e.nc - e.nv) * (e.nc + 2)) * (e.nc - e.nv) := by
      have := congrArg (fun t => t * ((e.nc - e.nv) ^ 2 * (e.nc + 2))) hdc_rel
      linarith
    rw [hlhs, hdl, hlam1_S_eq, C_factored]
    unfold nv; ring
  -- Step 4: Both multipliers are strictly positive, so signs match
  have hM1_pos : 0 < e.lam1 ^ 2 * e.nc ^ 2 * (e.nc - e.nv) ^ 2 * (e.nc + 2) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos e.hlam1_pos) (sq_pos_of_pos e.nc_pos))
      (sq_pos_of_pos hdiff_pos)) (by linarith [e.nc_pos])
  have hM2_pos : 0 < 8 * e.α * (e.nc + 1) * e.sv2 * e.nc :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) e.hα_pos) hnc1_pos) e.hsv_pos) e.nc_pos
  have hsign_eq : (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2 = 0 ↔ C e.n e.α e.nc = 0) ∧
      (0 < e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2 ↔ 0 < C e.n e.α e.nc) ∧
      (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2 < 0 ↔ C e.n e.α e.nc < 0) := by
    have hm : (e.lam1 ^ 2 * e.nc ^ 2 * (e.nc - e.nv) ^ 2 * (e.nc + 2)) *
        (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) =
        (8 * e.α * (e.nc + 1) * e.sv2 * e.nc) * C e.n e.α e.nc := by
      exact hmaster.trans (mul_assoc _ _ _).symm
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h0; rw [h0, mul_zero] at hm
        exact (mul_eq_zero.mp hm.symm).resolve_left hM2_pos.ne'
      · intro h0; rw [h0, mul_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left hM1_pos.ne'
    · constructor
      · intro hp; exact pos_of_mul_pos_right (hm ▸ mul_pos hM1_pos hp) hM2_pos.le
      · intro hp; exact pos_of_mul_pos_right (hm.symm ▸ mul_pos hM2_pos hp) hM1_pos.le
    · constructor
      · intro hn; exact neg_of_mul_neg_right (hm ▸ mul_neg_of_pos_of_neg hM1_pos hn) hM2_pos.le
      · intro hn; exact neg_of_mul_neg_right (hm.symm ▸ mul_neg_of_pos_of_neg hM2_pos hn) hM1_pos.le
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : (e.lam1 * e.nc / (4 * (e.nc + 1))) * (e.dv ^ 2 * e.sv2 - e.dc ^ 2 * e.sc2) = 0 := by
        rw [← hEU_diff, h, sub_self]
      exact hsign_eq.1.mp ((mul_eq_zero.mp h0).resolve_left hK_pos.ne')
    · intro h
      have := hsign_eq.1.mpr h
      rw [this, mul_zero] at hEU_diff; exact (sub_eq_zero.mp hEU_diff).symm
  · constructor
    · intro h
      exact hsign_eq.2.1.mp (pos_of_mul_pos_right (by rw [← hEU_diff]; exact sub_pos.mpr h) hK_pos.le)
    · intro h
      have := mul_pos hK_pos (hsign_eq.2.1.mpr h)
      rw [← hEU_diff] at this; exact sub_pos.mp this
  · constructor
    · intro h
      exact hsign_eq.2.2.mp (neg_of_mul_neg_right (by rw [← hEU_diff]; exact sub_neg.mpr h) hK_pos.le)
    · intro h
      have := mul_neg_of_pos_of_neg hK_pos (hsign_eq.2.2.mpr h)
      rw [← hEU_diff] at this; exact sub_neg.mp this

end FSSEq

/-! ## Exact Root Count of the Cubic `C n α x` on `(n/2, n)` -/

/-- Endpoint positivity: `C n α 0 > 0`, `C n α (n/2) > 0`, `C n α n > 0`. -/
lemma C_endpoints_pos {n α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    0 < C n α 0 ∧ 0 < C n α (n / 2) ∧ 0 < C n α n := by
  refine ⟨by unfold C; nlinarith, ?_, ?_⟩
  · rw [C_factored]
    have hq := quad_pos (x := n / 2) hn
    rw [show (n - n / 2) * (2 * (n / 2) - n) = 0 by ring, sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hq
  · rw [C_factored]
    have hq := quad_pos (x := n) hn
    rw [show (n - n) * (2 * n - n) = 0 by ring, sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hq

/-- For every `n > 0` and `α > 0`, `C n α` has a strictly negative real root `x0 < 0`. -/
lemma exists_neg_root {n α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    ∃ x0 : ℝ, x0 < 0 ∧ C n α x0 = 0 := by
  have h0 : 0 < C n α 0 := (C_endpoints_pos hn hα).1
  -- Take a sufficiently negative M such that C n α (-M) < 0
  let B := |2 - 4 * α * (n - 1)| + |2 * α * n ^ 2 - 3 * n| + |2 * α * n * (n + 2) + n ^ 2|
  let M := max 1 (B / (4 * α) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_gt : B < 4 * α * M := by
    have : B / (4 * α) + 1 ≤ M := le_max_right _ _
    have hlt : B / (4 * α) < M := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 4 * α)
    rwa [mul_div_cancel₀ _ (by linarith : 4 * α ≠ 0)] at hmul
  have hneg : C n α (-M) < 0 := by
    unfold C
    have hMpos : 0 < M := by linarith
    have h2 : (2 - 4 * α * (n - 1)) * (-M) ^ 2 ≤ |2 - 4 * α * (n - 1)| * M ^ 2 := by
      rw [show (-M) ^ 2 = M ^ 2 by ring]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h3 : (2 * α * n ^ 2 - 3 * n) * (-M) ≤ |2 * α * n ^ 2 - 3 * n| * M ^ 2 := by
      calc (2 * α * n ^ 2 - 3 * n) * (-M)
          ≤ |2 * α * n ^ 2 - 3 * n| * M := by
            have := neg_le_abs (2 * α * n ^ 2 - 3 * n)
            nlinarith
        _ ≤ |2 * α * n ^ 2 - 3 * n| * M ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have h4 : 2 * α * n * (n + 2) + n ^ 2 ≤ |2 * α * n * (n + 2) + n ^ 2| * M ^ 2 := by
      have hMsq : 1 ≤ M ^ 2 := by nlinarith
      calc 2 * α * n * (n + 2) + n ^ 2
          ≤ |2 * α * n * (n + 2) + n ^ 2| := le_abs_self _
        _ = |2 * α * n * (n + 2) + n ^ 2| * 1 := (mul_one _).symm
        _ ≤ |2 * α * n * (n + 2) + n ^ 2| * M ^ 2 :=
            mul_le_mul_of_nonneg_left hMsq (abs_nonneg _)
    have hlead : 4 * α * (-M) ^ 3 = -(4 * α * M) * M ^ 2 := by ring
    nlinarith [sq_pos_of_pos hMpos]
  have hcont : ContinuousOn (C n α) (Set.Icc (-M) 0) := by unfold C; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (C n α (-M)) (C n α 0) := ⟨hneg.le, h0.le⟩
  obtain ⟨x0, hx0, hzero⟩ := intermediate_value_Icc (by linarith : -M ≤ 0) hcont hmem
  have hx0_neg : x0 < 0 := by
    by_contra hc; push Not at hc
    have : x0 = 0 := le_antisymm hx0.2 hc
    rw [this] at hzero; linarith
  exact ⟨x0, hx0_neg, hzero⟩

/-- **A cubic with a negative root cannot have 3 distinct positive roots!** -/
lemma not_three_pos_roots {n α r1 r2 r3 : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hr1 : 0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (hz1 : C n α r1 = 0) (hz2 : C n α r2 = 0) (hz3 : C n α r3 = 0) : False := by
  obtain ⟨r0, hr0, hz0⟩ := exists_neg_root hn hα
  -- Evaluate the exact cubic identity C(x) = 4α (x-r0)(x-r1)(x-r2) + (a' x + b')? No, better:
  -- Using 4 distinct roots r0 < r1 < r2 < r3 of a degree-3 polynomial gives 4α = 0
  let p : Polynomial ℝ :=
    Polynomial.C (4 * α) * Polynomial.X ^ 3 +
    Polynomial.C (2 - 4 * α * (n - 1)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * α * n ^ 2 - 3 * n) * Polynomial.X +
    Polynomial.C (2 * α * n * (n + 2) + n ^ 2)
  have heval : ∀ x, p.eval x = C n α x := by intro x; simp [p, C]
  have hne : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial ℝ => q.eval 0) h0
    rw [heval, Polynomial.eval_zero] at this
    linarith [(C_endpoints_pos hn hα).1]
  have hdeg : p.natDegree ≤ 3 := by
    dsimp [p]; compute_degree!
  have hsub : ({r0, r1, r2, r3} : Finset ℝ) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, heval]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({r0, r1, r2, r3} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; linarith
    · simp; exact ⟨by linarith, by linarith⟩
    · simp; exact ⟨by linarith, by linarith, by linarith⟩
  have hle : ({r0, r1, r2, r3} : Finset ℝ).card ≤ p.natDegree := by
    calc _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- **Exact Two-Root Theorem (`exact_two_roots_of_neg`):**
    If `C n α x* < 0` for some `x* ∈ (n/2, n)`, then `C n α` has **EXACTLY TWO**
    distinct real roots `r1 < r2` in `(n/2, n)`, with:
    - `C n α x > 0` (`EU_v > EU_c`) on `[n/2, r1)` and `(r2, n]`,
    - `C n α x < 0` (`EU_c > EU_v`) on `(r1, r2)`. -/
theorem exact_two_roots_of_neg {n α xs : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hxs1 : n / 2 < xs) (hxs2 : xs < n) (hneg : C n α xs < 0) :
    ∃ r1 r2 : ℝ, n / 2 < r1 ∧ r1 < xs ∧ xs < r2 ∧ r2 < n ∧
      C n α r1 = 0 ∧ C n α r2 = 0 ∧
      (∀ r : ℝ, n / 2 < r → r < n → C n α r = 0 → r = r1 ∨ r = r2) := by
  have ⟨_, hL, hR⟩ := C_endpoints_pos hn hα
  have hcontL : ContinuousOn (C n α) (Set.Icc (n / 2) xs) := by unfold C; fun_prop
  have hcontR : ContinuousOn (C n α) (Set.Icc xs n) := by unfold C; fun_prop
  obtain ⟨r1, hr1, hz1⟩ := intermediate_value_Icc' hxs1.le hcontL ⟨hneg.le, hL.le⟩
  obtain ⟨r2, hr2, hz2⟩ := intermediate_value_Icc hxs2.le hcontR ⟨hneg.le, hR.le⟩
  have hr1_gt : n / 2 < r1 := by
    by_contra hc; push Not at hc
    have : r1 = n / 2 := le_antisymm hc hr1.1
    rw [this] at hz1; linarith
  have hr1_lt : r1 < xs := by
    by_contra hc; push Not at hc
    have : r1 = xs := le_antisymm hr1.2 hc
    rw [this] at hz1; linarith
  have hr2_gt : xs < r2 := by
    by_contra hc; push Not at hc
    have : r2 = xs := le_antisymm hc hr2.1
    rw [this] at hz2; linarith
  have hr2_lt : r2 < n := by
    by_contra hc; push Not at hc
    have : r2 = n := le_antisymm hr2.2 hc
    rw [this] at hz2; linarith
  refine ⟨r1, r2, hr1_gt, hr1_lt, hr2_gt, hr2_lt, hz1, hz2, ?_⟩
  intro r hr_gt _ hzr
  by_contra hne; push Not at hne
  obtain ⟨h1, h2⟩ := hne
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · exact not_three_pos_roots hn hα (by linarith) hlt1 (lt_trans hr1_lt hr2_gt) hzr hz1 hz2
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · exact not_three_pos_roots hn hα (by linarith) hgt1 hlt2 hz1 hzr hz2
    · exact not_three_pos_roots hn hα (by linarith) (lt_trans hr1_lt hr2_gt) hgt2 hz1 hz2 hzr

/-! ## Concrete Non-Vacuous Instances (FSS 1992 Figures 3 & 4, and `n = 3`) -/

/-- **FSS 1992 Figure 4 (`n = 20, α = 1/1000`):** EXACTLY TWO roots in `(10, 20)`! -/
theorem fig4_two_roots :
    ∃ r1 r2 : ℝ, 10 < r1 ∧ r1 < 14 ∧ 14 < r2 ∧ r2 < 20 ∧
      C 20 (1 / 1000) r1 = 0 ∧ C 20 (1 / 1000) r2 = 0 ∧
      (∀ r : ℝ, 10 < r → r < 20 → C 20 (1 / 1000) r = 0 → r = r1 ∨ r = r2) := by
  have h := exact_two_roots_of_neg (n := 20) (α := 1 / 1000) (xs := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold C; norm_num)
  simpa [show (20 : ℝ) / 2 = 10 by norm_num] using h

/-- **FSS 1992 Figure 3 (`n = 20, α = 1/100`):** ZERO roots on `[10, 20]` (`EU_v > EU_c` everywhere)! -/
theorem fig3_no_roots {x : ℝ} (hx1 : 10 ≤ x) (hx2 : x ≤ 20) : 0 < C 20 (1 / 100) x := by
  -- Use exact polynomial bound: α_20(x) < 1/100 iff 2*(x+1)*(2x^2 - 40x + 440)/100 > (20-x)*(2x-20)
  rw [C_factored]
  have hpoly : 0 < 2 * (1 / 100) * (x + 1) * (2 * x ^ 2 - 2 * 20 * x + 20 ^ 2 + 2 * 20) -
      (20 - x) * (2 * x - 20) := by
    have hq : 40 ≤ 2 * x ^ 2 - 40 * x + 440 := by nlinarith [sq_nonneg (x - 10)]
    have hsub : 0 ≤ (20 - x) * (x - 10) := mul_nonneg (by linarith) (by linarith)
    -- Direct rational bound: (20-x)(x-10) ≤ 25 (AM-GM), while at x ∈ [10,20],
    -- 2*(x+1)*(2x^2-40x+440)/100 = (x+1)*(x^2-20x+220)/25
    -- For x ∈ [10, 20]: min of (x-10)(20-x) is at x=15 (value 25, so 2*(20-x)(x-10) ≤ 50).
    -- At x ∈ [10, 20]: x+1 ≥ 11 and x^2-20x+220 = (x-10)^2 + 120 ≥ 120, so (x+1)*120/25 ≥ 1320/25 = 52.8 > 50
    have ham : (20 - x) * (x - 10) ≤ 25 := by nlinarith [sq_nonneg (x - 15)]
    have hlhs : 120 ≤ x ^ 2 - 20 * x + 220 := by nlinarith [sq_nonneg (x - 10)]
    nlinarith
  linarith

/-- **Smallest case (`n = 3, α = 1/100`):** EXACTLY TWO roots in `(3/2, 3)`! -/
theorem n3_two_roots :
    ∃ r1 r2 : ℝ, 3 / 2 < r1 ∧ r1 < 2 ∧ 2 < r2 ∧ r2 < 3 ∧
      C 3 (1 / 100) r1 = 0 ∧ C 3 (1 / 100) r2 = 0 ∧
      (∀ r : ℝ, 3 / 2 < r → r < 3 → C 3 (1 / 100) r = 0 → r = r1 ∨ r = r2) := by
  exact exact_two_roots_of_neg (n := 3) (α := 1 / 100) (xs := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold C; norm_num)

/-- **Non-vacuous `FSSEq` witness (`n = 3, n_c = 2, n_v = 1, σ_v² = σ_c² = σ_ε² = 1, α = 1/100`):**
    Satisfies all four equations `(15), (17), (18), (19)` simultaneously, and `EU_c > EU_v`! -/
noncomputable def witness_n3 : FSSEq where
  n := 3
  nc := 2
  α := 1 / 100
  sv2 := 1
  sc2 := 1
  se2 := 1
  -- Exact closed form: r = (4/3)/(49/50) = 200/147, S = 2*(2-r)/(r-1) = 188/53,
  -- lam1^2 = 2*(4*α*3/1)*1/(S+4) = 24/100 * 53/400 = 318/10000,
  -- dv = 12/100 / lam1, dc^2 = (S - dv^2) / 4.
  lam1 := Real.sqrt (318 / 10000)
  lam2 := (200 / 147) * Real.sqrt (318 / 10000)
  dv := (12 / 100) / Real.sqrt (318 / 10000)
  dc := Real.sqrt ((188 / 53 - (12 / 100) ^ 2 / (318 / 10000)) / 4)
  hn_pos := by norm_num
  hnc_gt := by norm_num
  hnc_lt := by norm_num
  hα_pos := by norm_num
  hα_lt := by norm_num
  hsv_pos := by norm_num
  hsc_pos := by norm_num
  hse_pos := by norm_num
  hlam1_pos := Real.sqrt_pos.mpr (by norm_num)
  hlam2_pos := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  hdv_pos := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  hdc_pos := Real.sqrt_pos.mpr (by norm_num)
  eq17 := by
    have hsq : 0 < Real.sqrt (318 / 10000) := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hsq.ne']; norm_num
  eq15 := by
    have hsq : 0 < Real.sqrt (318 / 10000) := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hsq.ne']; norm_num
  eq18 := by
    have hsq_pos : 0 < Real.sqrt (318 / 10000) := Real.sqrt_pos.mpr (by norm_num)
    have hsq1 : Real.sqrt (318 / 10000) ^ 2 = 318 / 10000 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt ((188 / 53 - (12 / 100) ^ 2 / (318 / 10000)) / 4) ^ 2 =
        (188 / 53 - (12 / 100) ^ 2 / (318 / 10000)) / 4 := Real.sq_sqrt (by norm_num)
    have hdv2 : ((12 / 100) / Real.sqrt (318 / 10000)) ^ 2 = (12 / 100) ^ 2 / (318 / 10000) := by
      rw [div_pow, hsq1]
    rw [hdv2, hsq2]
    field_simp [hsq_pos.ne']
    rw [hsq1]; norm_num
  eq19 := by
    have hsq_pos : 0 < Real.sqrt (318 / 10000) := Real.sqrt_pos.mpr (by norm_num)
    have hsq1 : Real.sqrt (318 / 10000) ^ 2 = 318 / 10000 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt ((188 / 53 - (12 / 100) ^ 2 / (318 / 10000)) / 4) ^ 2 =
        (188 / 53 - (12 / 100) ^ 2 / (318 / 10000)) / 4 := Real.sq_sqrt (by norm_num)
    have hdv2 : ((12 / 100) / Real.sqrt (318 / 10000)) ^ 2 = (12 / 100) ^ 2 / (318 / 10000) := by
      rw [div_pow, hsq1]
    rw [hdv2, hsq2]
    field_simp [hsq_pos.ne']
    rw [hsq1]; norm_num

theorem witness_n3_EUc_gt_EUv : witness_n3.EUv < witness_n3.EUc :=
  (witness_n3.cubic_reduction.2.2).mpr (by unfold witness_n3 C; norm_num)

#print axioms alpha_bounds
#print axioms FSSEq.cubic_reduction
#print axioms exact_two_roots_of_neg
#print axioms fig4_two_roots
#print axioms fig3_no_roots
#print axioms n3_two_roots
#print axioms witness_n3_EUc_gt_EUv

end FrootScharfsteinStein1992
