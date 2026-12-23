import Mathlib

set_option autoImplicit false

/-!
# Wave 53 — NonGaussianOrderParam (23rd Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` of the exact algebraic core of
`wave53-nongaussian-theorem/W53_NONGAUSSIAN_TRANSFER.md` (the Tier 4++
Non-Gaussian Transfer Theorem):

1. **Product-experiment feasibility floor:**
   - `mu_max_prod n mu_max := (1 + mu_max) ^ n - 1`
   - `B_feas n g mu_max := g / ((1 + mu_max) ^ n - 1)`
   - `mu_max_prod_pos`, `B_feas_pos` (strict positivity for `g > 0, mu_max > 0, n ≥ 1`)
   - `B_feas_strictAnti` (strict antitonicity in `n ≥ 1`)
   - `B_feas_le_of_le` (monotonicity for `1 ≤ m ≤ n`)
   - `B_feas_one` (`B_feas 1 g mu_max = g / mu_max`)
   - `B_feas_le_linear_rate` (`B_feas n g mu_max ≤ g / (n * mu_max)` via Bernoulli)
   - `B_feas_tendsto_zero_eps` (`∀ eps > 0, ∃ N, ∀ n ≥ N, B_feas n g mu_max < eps`)
   - `prod_feas_floor_iff` (`mu_max_prod n mu_max * B < g ↔ B < B_feas n g mu_max`)

2. **Universal IC-infeasibility & cliff-edge wall:**
   - `dualObj g B C z mu E_P E_div := g - mu * B - C * E_P - z * E_div`
   - `singleDualObj g B z mu E_div := dualObj g B 0 z mu 0 E_div`
   - `ic_infeasible_defect_pos`: if `C = 0`, `E_div = 0`, `g > mu_max * B`, then
     `dualObj g B C z mu_max E_P E_div > 0` for all `z ≥ 0` (and in fact all `z : ℝ`).
   - `invisible_dev_defect_pos`: two-channel corollary when `E_P = 0`.
   - `cliff_edge_wall_exact`: if `p_max > 0` and `E_div mu ≥ p_max * (mu_max - mu)` on
     `[0, mu_max]`, then `B ≥ B_feas 1 g mu_max` and `z ≥ B_feas 1 g mu_max / p_max`
     (= `g / (mu_max * p_max)`) imply `singleDualObj g B z mu (E_div mu) ≤ 0` for all
     `mu ∈ [0, mu_max]`.
   - `cliff_edge_wall_global`: same conclusion for all `mu ≥ 0` when `E_div mu ≥ 0`
     for `mu ≥ mu_max`.
   - `cliff_edge_wall_of_ge_g_div_pmax`: corollary when `mu_max ≥ 1`, proving the
     simpler threshold `z ≥ g / p_max` suffices once `B ≥ B_feas 1 g mu_max`.
   - `cliff_edge_wall_tight`: at `B = B_feas 1 g mu_max` and `z = B_feas 1 g mu_max / p_max`,
     the linear lower bound `E_div mu = p_max * (mu_max - mu)` yields dual defect `0`
     identically on `[0, mu_max]`, and any strictly smaller `z` gives positive defect at `mu = 0`.

3. **Kurtosis-is-not-the-order-parameter witness:**
   - Explicit Witness 5 rational constants:
     `G_W5 := 101486958585591724 / 10^18`,
     `B_W5 := 69676862997311709 / 10^18`,
     `mu_max_lap := 151589 / 100000`,
     `kurt_gsm := 16959 / 1000`, `kurt_lap := 3`.
   - Proves `kurt_gsm > 16`, `kurt_lap = 3`, `B_feas_gsm = 0`,
     `B_feas 1 G_W5 mu_max_lap > 669 / 10000`.
   - Proves strict IC-feasibility dominance of the high-kurtosis heavy-tailed family
     over the bounded-LR family at `B = 1 / 20` (where the bounded-LR family has
     strictly positive dual defect for all `z ≥ 0`).
   - Product-experiment semantic witness showing `B_feas 2 < B_feas 1` and
     `B_feas 4 < 1 / 100` for Laplace Witness 5 parameters.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave53
namespace NonGaussianOrderParam

/-! ## Section 1: Product-experiment feasibility floor -/

/-- Effective critical multiplier for an `n`-fold product experiment. -/
def mu_max_prod (n : ℕ) (mu_max : ℝ) : ℝ :=
  (1 + mu_max) ^ n - 1

/-- Universal participation-budget feasibility floor for an `n`-fold product experiment. -/
noncomputable def B_feas (n : ℕ) (g mu_max : ℝ) : ℝ :=
  g / ((1 + mu_max) ^ n - 1)

lemma one_lt_one_add {mu_max : ℝ} (hmu : 0 < mu_max) :
    1 < 1 + mu_max := by
  linarith

lemma mu_max_prod_pos {n : ℕ} {mu_max : ℝ} (hmu : 0 < mu_max) (hn : 1 ≤ n) :
    0 < mu_max_prod n mu_max := by
  unfold mu_max_prod
  have h1 : 1 < 1 + mu_max := one_lt_one_add hmu
  have hpow : 1 < (1 + mu_max) ^ n := one_lt_pow₀ h1 (by omega)
  linarith

lemma mu_max_prod_one (mu_max : ℝ) :
    mu_max_prod 1 mu_max = mu_max := by
  unfold mu_max_prod
  ring

lemma mu_max_prod_strictMono {m n : ℕ} {mu_max : ℝ} (hmu : 0 < mu_max) (hmn : m < n) :
    mu_max_prod m mu_max < mu_max_prod n mu_max := by
  unfold mu_max_prod
  have h1 : 1 < 1 + mu_max := one_lt_one_add hmu
  have hpow : (1 + mu_max) ^ m < (1 + mu_max) ^ n := pow_lt_pow_right₀ h1 hmn
  linarith

/-- Bernoulli-type linear lower bound on the product multiplier:
    `n * mu_max ≤ (1 + mu_max) ^ n - 1`. -/
lemma linear_le_mu_max_prod (n : ℕ) {mu_max : ℝ} (hmu : 0 ≤ mu_max) :
    (n : ℝ) * mu_max ≤ mu_max_prod n mu_max := by
  unfold mu_max_prod
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow_nonneg : 0 ≤ (1 + mu_max) ^ k := by positivity
    have hpow_ge_one : 1 ≤ (1 + mu_max) ^ k := one_le_pow₀ (by linarith)
    push_cast
    calc
      ((k : ℝ) + 1) * mu_max = (k : ℝ) * mu_max + mu_max := by ring
      _ ≤ ((1 + mu_max) ^ k - 1) + mu_max := by linarith
      _ ≤ ((1 + mu_max) ^ k - 1) + mu_max * (1 + mu_max) ^ k := by
          have : mu_max ≤ mu_max * (1 + mu_max) ^ k :=
            le_mul_of_one_le_right hmu hpow_ge_one
          linarith
      _ = (1 + mu_max) ^ (k + 1) - 1 := by ring

/-- Strict positivity of `B_feas n g mu_max` for `g > 0`, `mu_max > 0`, `n ≥ 1`. -/
theorem B_feas_pos {n : ℕ} {g mu_max : ℝ}
    (hg : 0 < g) (hmu : 0 < mu_max) (hn : 1 ≤ n) :
    0 < B_feas n g mu_max := by
  unfold B_feas
  exact div_pos hg (mu_max_prod_pos hmu hn)

/-- Exact single-mark specialization: `B_feas 1 g mu_max = g / mu_max`. -/
theorem B_feas_one (g mu_max : ℝ) :
    B_feas 1 g mu_max = g / mu_max := by
  unfold B_feas
  ring

/-- Strict antitonicity of `B_feas n g mu_max` in `n ≥ 1`. -/
theorem B_feas_strictAnti {m n : ℕ} {g mu_max : ℝ}
    (hg : 0 < g) (hmu : 0 < mu_max) (hm : 1 ≤ m) (hmn : m < n) :
    B_feas n g mu_max < B_feas m g mu_max := by
  unfold B_feas
  have hden_m : 0 < (1 + mu_max) ^ m - 1 := mu_max_prod_pos hmu hm
  have hden_lt : (1 + mu_max) ^ m - 1 < (1 + mu_max) ^ n - 1 :=
    mu_max_prod_strictMono hmu hmn
  exact div_lt_div_of_pos_left hg hden_m hden_lt

/-- Non-strict antitonicity of `B_feas n g mu_max` for `1 ≤ m ≤ n`. -/
theorem B_feas_le_of_le {m n : ℕ} {g mu_max : ℝ}
    (hg : 0 < g) (hmu : 0 < mu_max) (hm : 1 ≤ m) (hmn : m ≤ n) :
    B_feas n g mu_max ≤ B_feas m g mu_max := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (B_feas_strictAnti hg hmu hm hlt)

/-- Quantitative `O(1/n)` upper bound on the product-experiment feasibility floor. -/
theorem B_feas_le_linear_rate {n : ℕ} {g mu_max : ℝ}
    (hg : 0 < g) (hmu : 0 < mu_max) (hn : 1 ≤ n) :
    B_feas n g mu_max ≤ g / ((n : ℝ) * mu_max) := by
  unfold B_feas
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlin_pos : 0 < (n : ℝ) * mu_max := mul_pos hn_pos hmu
  have hle : (n : ℝ) * mu_max ≤ (1 + mu_max) ^ n - 1 :=
    linear_le_mu_max_prod n (le_of_lt hmu)
  exact div_le_div_of_nonneg_left (le_of_lt hg) hlin_pos hle

/-- Vanishing feasibility floor: `B_feas n g mu_max → 0` as `n → ∞` (ε-N formulation). -/
theorem B_feas_tendsto_zero_eps {g mu_max : ℝ}
    (hg : 0 < g) (hmu : 0 < mu_max) :
    ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B_feas n g mu_max < eps := by
  intro eps heps
  obtain ⟨k, hk⟩ := exists_nat_gt (g / (eps * mu_max))
  refine ⟨max 1 k, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 k) hn
  have hkn : k ≤ n := le_trans (le_max_right 1 k) hn
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hgt : g / (eps * mu_max) < (n : ℝ) := lt_of_lt_of_le hk hk_le_n
  have heps_mu_pos : 0 < eps * mu_max := mul_pos heps hmu
  have hmul : g < (n : ℝ) * (eps * mu_max) := (div_lt_iff₀ heps_mu_pos).mp hgt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hlin_pos : 0 < (n : ℝ) * mu_max := mul_pos hn_pos hmu
  have hdiv : g / ((n : ℝ) * mu_max) < eps := by
    rw [div_lt_iff₀ hlin_pos]
    linarith
  exact lt_of_le_of_lt (B_feas_le_linear_rate hg hmu hn1) hdiv

/-- Exact feasibility-floor equivalence for an `n`-fold product experiment. -/
theorem prod_feas_floor_iff {n : ℕ} {g B mu_max : ℝ}
    (hmu : 0 < mu_max) (hn : 1 ≤ n) :
    mu_max_prod n mu_max * B < g ↔ B < B_feas n g mu_max := by
  unfold B_feas
  have hden : 0 < mu_max_prod n mu_max := mu_max_prod_pos hmu hn
  change mu_max_prod n mu_max * B < g ↔ B < g / mu_max_prod n mu_max
  rw [lt_div_iff₀ hden]
  ring_nf

/-! ## Section 2: Universal IC-infeasibility & cliff-edge wall -/

/-- Two-channel dual IC defect objective `g - μ B - C E_P - z E_div`. -/
def dualObj (g B C z mu E_P E_div : ℝ) : ℝ :=
  g - mu * B - C * E_P - z * E_div

/-- Single-channel audit dual IC defect objective (`C = 0`). -/
def singleDualObj (g B z mu E_div : ℝ) : ℝ :=
  dualObj g B 0 z mu 0 E_div

/-- Universal IC-infeasibility defect positivity: when `C = 0`, `E_div = 0` at `mu = mu_max`,
    and `g > mu_max * B`, the dual objective is strictly positive for every `z ≥ 0`. -/
theorem ic_infeasible_defect_pos {g B C z mu_max E_P E_div : ℝ}
    (hC : C = 0)
    (hE : E_div = 0)
    (_hz : 0 ≤ z)
    (hgap : mu_max * B < g) :
    0 < g - mu_max * B - C * E_P - z * E_div := by
  subst hC hE
  linarith

/-- Two-channel corollary for purely invisible deviations (`E_P = 0`). -/
theorem invisible_dev_defect_pos {g B C z mu_max E_P E_div : ℝ}
    (hEP : E_P = 0)
    (hE : E_div = 0)
    (hgap : mu_max * B < g) :
    0 < dualObj g B C z mu_max E_P E_div := by
  unfold dualObj
  subst hEP hE
  linarith

/-- Equivalence between the single-mark gap `mu_max * B < g` and `B < B_feas 1 g mu_max`. -/
theorem single_feas_floor_iff {g B mu_max : ℝ} (hmu : 0 < mu_max) :
    mu_max * B < g ↔ B < B_feas 1 g mu_max := by
  rw [B_feas_one, lt_div_iff₀ hmu]
  ring_nf

/-- Sharp cliff-edge wall theorem (W53 Lemma 1.3):
    If `0 ≤ g`, `p_max > 0`, and `E_div mu ≥ p_max * (mu_max - mu)` on `[0, mu_max]`,
    then once `B ≥ B_feas 1 g mu_max` and `z ≥ B_feas 1 g mu_max / p_max`
    (= `g / (mu_max * p_max)`), the single-channel dual objective is nonpositive
    throughout `[0, mu_max]`. -/
theorem cliff_edge_wall_exact {g B z mu_max p_max : ℝ} {E_div : ℝ → ℝ}
    (hg : 0 ≤ g)
    (hmu_max : 0 < mu_max)
    (hp_max : 0 < p_max)
    (hB : B_feas 1 g mu_max ≤ B)
    (hz : B_feas 1 g mu_max / p_max ≤ z)
    (hE_lb : ∀ mu : ℝ, 0 ≤ mu → mu ≤ mu_max → p_max * (mu_max - mu) ≤ E_div mu)
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ mu_max) :
    singleDualObj g B z mu (E_div mu) ≤ 0 := by
  unfold singleDualObj dualObj
  rw [B_feas_one] at hB hz
  have hB_end : g ≤ mu_max * B := by
    have := (div_le_iff₀ hmu_max).mp hB
    linarith
  have hz_end : g ≤ z * p_max * mu_max := by
    have h1 : g / mu_max ≤ z * p_max := (div_le_iff₀ hp_max).mp hz
    exact (div_le_iff₀ hmu_max).mp h1
  have hz_nonneg : 0 ≤ z := by
    have h0 : 0 ≤ g / mu_max / p_max :=
      div_nonneg (div_nonneg hg (le_of_lt hmu_max)) (le_of_lt hp_max)
    exact le_trans h0 hz
  have hE := hE_lb mu hmu0 hmu1
  have hzE : z * (p_max * (mu_max - mu)) ≤ z * E_div mu :=
    mul_le_mul_of_nonneg_left hE hz_nonneg
  have hcomb :
      (mu / mu_max) * (g - mu_max * B) + (1 - mu / mu_max) * (g - z * p_max * mu_max) ≤ 0 := by
    have ht0 : 0 ≤ mu / mu_max := div_nonneg hmu0 (le_of_lt hmu_max)
    have ht1 : 0 ≤ 1 - mu / mu_max := by
      have : mu / mu_max ≤ 1 := (div_le_one hmu_max).mpr hmu1
      linarith
    have ha : (mu / mu_max) * (g - mu_max * B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
    have hb : (1 - mu / mu_max) * (g - z * p_max * mu_max) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht1 (by linarith)
    linarith
  have hident :
      g - mu * B - z * (p_max * (mu_max - mu)) =
        (mu / mu_max) * (g - mu_max * B) + (1 - mu / mu_max) * (g - z * p_max * mu_max) := by
    field_simp [ne_of_gt hmu_max]
    ring
  linarith

/-- Global cliff-edge wall theorem: if in addition `E_div mu ≥ 0` for `mu ≥ mu_max`,
    then `singleDualObj g B z mu (E_div mu) ≤ 0` holds for every `mu ≥ 0`. -/
theorem cliff_edge_wall_global {g B z mu_max p_max : ℝ} {E_div : ℝ → ℝ}
    (hg : 0 ≤ g)
    (hmu_max : 0 < mu_max)
    (hp_max : 0 < p_max)
    (hB : B_feas 1 g mu_max ≤ B)
    (hz : B_feas 1 g mu_max / p_max ≤ z)
    (hE_lb : ∀ mu : ℝ, 0 ≤ mu → mu ≤ mu_max → p_max * (mu_max - mu) ≤ E_div mu)
    (hE_nonneg : ∀ mu : ℝ, mu_max ≤ mu → 0 ≤ E_div mu)
    {mu : ℝ} (hmu0 : 0 ≤ mu) :
    singleDualObj g B z mu (E_div mu) ≤ 0 := by
  by_cases hle : mu ≤ mu_max
  · exact cliff_edge_wall_exact hg hmu_max hp_max hB hz hE_lb hmu0 hle
  · have hlt : mu_max < mu := lt_of_not_ge hle
    unfold singleDualObj dualObj
    rw [B_feas_one] at hB hz
    have hB_end : g ≤ mu_max * B := by
      have := (div_le_iff₀ hmu_max).mp hB
      linarith
    have hB_nonneg : 0 ≤ B := by
      have h0 : 0 ≤ g / mu_max := div_nonneg hg (le_of_lt hmu_max)
      exact le_trans h0 hB
    have hz_nonneg : 0 ≤ z := by
      have h0 : 0 ≤ g / mu_max / p_max :=
        div_nonneg (div_nonneg hg (le_of_lt hmu_max)) (le_of_lt hp_max)
      exact le_trans h0 hz
    have hmuB : mu_max * B ≤ mu * B := mul_le_mul_of_nonneg_right (le_of_lt hlt) hB_nonneg
    have hzE : 0 ≤ z * E_div mu := mul_nonneg hz_nonneg (hE_nonneg mu (le_of_lt hlt))
    linarith

/-- Corollary for `1 ≤ mu_max`: the simpler finite wall `z ≥ g / p_max` dominates
    the exact wall `B_feas 1 g mu_max / p_max` and suffices for all `B ≥ B_feas`. -/
theorem cliff_edge_wall_of_ge_g_div_pmax {g B z mu_max p_max : ℝ} {E_div : ℝ → ℝ}
    (hg : 0 ≤ g)
    (hmu_max : 1 ≤ mu_max)
    (hp_max : 0 < p_max)
    (hB : B_feas 1 g mu_max ≤ B)
    (hz : g / p_max ≤ z)
    (hE_lb : ∀ mu : ℝ, 0 ≤ mu → mu ≤ mu_max → p_max * (mu_max - mu) ≤ E_div mu)
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ mu_max) :
    singleDualObj g B z mu (E_div mu) ≤ 0 := by
  have hmu_pos : 0 < mu_max := lt_of_lt_of_le zero_lt_one hmu_max
  have hz_sharp : B_feas 1 g mu_max / p_max ≤ z := by
    rw [B_feas_one]
    have h1 : g / mu_max ≤ g := div_le_self hg hmu_max
    have h2 : g / mu_max / p_max ≤ g / p_max :=
      div_le_div_of_nonneg_right h1 (le_of_lt hp_max)
    exact le_trans h2 hz
  exact cliff_edge_wall_exact hg hmu_pos hp_max hB hz_sharp hE_lb hmu0 hmu1

/-- Exact wall tightness: at `B = B_feas 1 g mu_max` and `z = B_feas 1 g mu_max / p_max`,
    the linear lower bound `E_div mu = p_max * (mu_max - mu)` gives dual defect `0`
    identically on `[0, mu_max]`. -/
theorem cliff_edge_wall_tight {g mu_max p_max mu : ℝ}
    (hmu_max : 0 < mu_max)
    (hp_max : 0 < p_max) :
    singleDualObj g (B_feas 1 g mu_max) (B_feas 1 g mu_max / p_max) mu
      (p_max * (mu_max - mu)) = 0 := by
  unfold singleDualObj dualObj
  rw [B_feas_one]
  field_simp [ne_of_gt hmu_max, ne_of_gt hp_max]
  ring

/-- Sharpness of the wall: at `B = B_feas 1 g mu_max`, any `z < B_feas 1 g mu_max / p_max`
    leaves a strictly positive dual defect at `mu = 0`. -/
theorem cliff_edge_wall_strict_below {g z mu_max p_max : ℝ}
    (hmu_max : 0 < mu_max)
    (hp_max : 0 < p_max)
    (hz : z < B_feas 1 g mu_max / p_max) :
    0 < singleDualObj g (B_feas 1 g mu_max) z 0 (p_max * mu_max) := by
  unfold singleDualObj dualObj
  rw [B_feas_one] at hz
  have h1 : z * p_max < g / mu_max := (lt_div_iff₀ hp_max).mp hz
  have h2 : z * p_max * mu_max < g := (lt_div_iff₀ hmu_max).mp h1
  linarith

/-! ## Section 3: Kurtosis-is-not-the-order-parameter witness -/

/-- Witness 5 target deviation gain `G ≈ 0.101486958585591724`. -/
noncomputable def G_W5 : ℝ := 101486958585591724 / 1000000000000000000

/-- Witness 5 participation budget `B ≈ 0.069676862997311709`. -/
noncomputable def B_W5 : ℝ := 69676862997311709 / 1000000000000000000

/-- Laplace critical multiplier at Witness 5 secret-uniform SNR (`1.51589`). -/
noncomputable def mu_max_lap : ℝ := 151589 / 100000

/-- Excess kurtosis of the 2-point contaminated normal (`κ = 25, ε = 0.05`). -/
noncomputable def kurt_gsm : ℝ := 16959 / 1000

/-- Excess kurtosis of the Laplace distribution. -/
def kurt_lap : ℝ := 3

/-- Asymptotic feasibility floor of an unbounded-LR heavy-tailed family (`μ_max = +∞`). -/
def B_feas_gsm : ℝ := 0

/-- Tight budget witness (`0.05`) separating unbounded-LR GSM from Laplace. -/
noncomputable def B_tight : ℝ := 1 / 20

/-- High-kurtosis GSM family satisfies `kurt > 16` while Laplace has `kurt = 3`. -/
theorem gsm_kurtosis_gt_16 : (16 : ℝ) < kurt_gsm := by
  unfold kurt_gsm
  norm_num

theorem laplace_kurtosis_eq_three : kurt_lap = 3 := by
  rfl

theorem gsm_kurtosis_gt_laplace : kurt_lap < kurt_gsm := by
  unfold kurt_lap kurt_gsm
  norm_num

/-- Laplace Witness 5 single-mark feasibility floor strictly exceeds `0.0669`. -/
theorem laplace_B_feas_gt_00669 : (669 : ℝ) / 10000 < B_feas 1 G_W5 mu_max_lap := by
  rw [B_feas_one]
  unfold G_W5 mu_max_lap
  norm_num

/-- Strict IC-feasibility dominance: the high-kurtosis family (`kurt > 16`, `B_feas = 0`)
    has strictly lower feasibility floor than Laplace (`kurt = 3`, `B_feas > 0.0669`). -/
theorem kurtosis_not_order_param_floor :
    kurt_lap < kurt_gsm ∧
    B_feas_gsm = 0 ∧
    B_feas_gsm < B_feas 1 G_W5 mu_max_lap ∧
    (669 : ℝ) / 10000 < B_feas 1 G_W5 mu_max_lap := by
  refine ⟨gsm_kurtosis_gt_laplace, rfl, ?_, laplace_B_feas_gt_00669⟩
  unfold B_feas_gsm
  linarith [laplace_B_feas_gt_00669]

/-- Explicit budget witness `B = 0.05` where the high-kurtosis family is strictly
    above its feasibility floor (`0 < 0.05`) while Laplace is strictly below its
    floor (`0.05 < B_feas_lap`), yielding positive dual defect for all `z ≥ 0`. -/
theorem kurtosis_not_order_param_witness (z : ℝ) (hz : 0 ≤ z) :
    B_feas_gsm < B_tight ∧
    B_tight < B_feas 1 G_W5 mu_max_lap ∧
    0 < singleDualObj G_W5 B_tight z mu_max_lap 0 := by
  have h1 : B_feas_gsm < B_tight := by
    unfold B_feas_gsm B_tight
    norm_num
  have h2 : B_tight < B_feas 1 G_W5 mu_max_lap := by
    rw [B_feas_one]
    unfold B_tight G_W5 mu_max_lap
    norm_num
  have h3 : 0 < singleDualObj G_W5 B_tight z mu_max_lap 0 := by
    unfold singleDualObj
    exact ic_infeasible_defect_pos rfl rfl hz (by
      unfold G_W5 B_tight mu_max_lap
      norm_num)
  exact ⟨h1, h2, h3⟩

/-- Concrete Laplace product-experiment witness: doubling marks strictly lowers
    the feasibility floor, and `n = 4` independent marks push it below `0.01`. -/
theorem laplace_prod_experiment_witness :
    B_feas 2 G_W5 mu_max_lap < B_feas 1 G_W5 mu_max_lap ∧
    B_feas 4 G_W5 mu_max_lap < (1 : ℝ) / 100 := by
  constructor
  · exact B_feas_strictAnti (by unfold G_W5; norm_num) (by unfold mu_max_lap; norm_num)
      (by omega) (by omega)
  · unfold B_feas G_W5 mu_max_lap
    norm_num

/-- Verification-timing separation witness (W53 §4): at Laplace terminal `D = 0`,
    `B_feas ≈ 0.103865 > B_W5`, making terminal auditing strictly infeasible at `B_W5`. -/
theorem laplace_terminal_D0_infeasible (z : ℝ) (hz : 0 ≤ z) :
    let mu_D0 : ℝ := 9771 / 10000
    B_W5 < B_feas 1 G_W5 mu_D0 ∧
    0 < singleDualObj G_W5 B_W5 z mu_D0 0 := by
  intro mu_D0
  have hfloor : B_W5 < B_feas 1 G_W5 mu_D0 := by
    rw [B_feas_one]
    unfold B_W5 G_W5
    dsimp only [mu_D0]
    norm_num
  have hdef : 0 < singleDualObj G_W5 B_W5 z mu_D0 0 := by
    unfold singleDualObj
    exact ic_infeasible_defect_pos rfl rfl hz (by
      unfold G_W5 B_W5
      dsimp only [mu_D0]
      norm_num)
  exact ⟨hfloor, hdef⟩

end NonGaussianOrderParam
end Wave53
