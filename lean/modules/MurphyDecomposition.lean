import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Wave 67 — Exact Algebraic Identities of Murphy (1973) & Multi-Horizon Calibration

Standalone Lean 4 formalization (32nd module) of the exact algebraic identities
used in `wave63-kalshi-horizons/W63_HORIZON_CALIBRATION.md` and
`wave63-kalshi-horizons/analyze_horizons.py`:

1. **Exact Bernoulli variance floor & nonnegativity** (`q * (1 - q) ≤ 1 / 4`
   for all `q : ℝ`, equality iff `q = 1 / 2`, nonnegativity on `[0, 1]`,
   symmetry, and `ℚ` counterparts).
2. **Exact no-arbitrage slack identity** for binary outcomes `y ∈ {0, 1}`:
   `D_M = Brier - E[q(1-q)] = E[(y-q)^2 - q(1-q)]`
   `= E[y(1-2q) + q(2q-1)] = E[(y-q)(1-2q)]`,
   plus the per-bin calibration vanishing corollary.
3. **Exact finite-sample Murphy (1973) Brier decomposition**:
   - Within-bin orthogonal split:
     `∑ w_i (q_k - y_i)^2 = (∑ w_i) (q_k - o_k)^2 + ∑ w_i (o_k - y_i)^2`
   - Law of total variance for empirical rates:
     `RES + ∑ w_k o_k (1 - o_k) = UNC`
   - Exact grouped decomposition: `Brier = REL - RES + UNC`
   - Exact varying-within-bin decomposition matching `analyze_horizons.py`:
     `Brier = REL_exact - RES + UNC`, plus the exact gap `REL_exact - REL_binned`.
4. **Exact paired horizon decomposition** for matched markets `(q1, q2, y, c)`:
   - `ΔBrier = Δ[q(1-q)] + Δexcess`
   - `ΔD_M = ΔBrier` (cost-invariance when `c` is market-constant)
   - Price-convergence factorizations in terms of `q1 - q2`
   - Finite-sample / weighted-mean paired identities.
5. **Concrete semantic witnesses** over `ℝ` and `ℚ` (proved by `norm_num`,
   no `native_decide`).

Strict hygiene: `set_option autoImplicit false`, zero `sorry`/`admit`/`axiom`/
`native_decide`/`unsafe`/`extern`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Wave67.MurphyDecomposition

/-! ## Section 1: Exact Bernoulli Variance Floor & Nonnegativity -/

/-- Bernoulli variance (irreducible uncertainty term) `q * (1 - q)` over `ℝ`. -/
def bernoulliVar (q : ℝ) : ℝ := q * (1 - q)

/-- Exact variance floor/ceiling: `q * (1 - q) ≤ 1 / 4` for all `q : ℝ`. -/
theorem bernoulliVar_le_quarter (q : ℝ) : bernoulliVar q ≤ 1 / 4 := by
  unfold bernoulliVar
  have h : 1 / 4 - q * (1 - q) = (q - 1 / 2) ^ 2 := by ring
  nlinarith [sq_nonneg (q - 1 / 2)]

/-- Equality `q * (1 - q) = 1 / 4` holds if and only if `q = 1 / 2`. -/
theorem bernoulliVar_eq_quarter_iff (q : ℝ) : bernoulliVar q = 1 / 4 ↔ q = 1 / 2 := by
  unfold bernoulliVar
  constructor
  · intro h
    have hsq : (q - 1 / 2) ^ 2 = 0 := by linarith
    have hz : q - 1 / 2 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [h]
    norm_num

/-- Nonnegativity `0 ≤ q * (1 - q)` on the closed unit interval `[0, 1]`. -/
theorem bernoulliVar_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bernoulliVar q := by
  unfold bernoulliVar
  exact mul_nonneg hq0 (sub_nonneg.mpr hq1)

/-- Strict positivity `0 < q * (1 - q)` on the open unit interval `(0, 1)`. -/
theorem bernoulliVar_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < bernoulliVar q := by
  unfold bernoulliVar
  exact mul_pos hq0 (sub_pos.mpr hq1)

/-- Symmetry under complementation: `(1 - q) * (1 - (1 - q)) = q * (1 - q)`. -/
theorem bernoulliVar_symm (q : ℝ) : bernoulliVar (1 - q) = bernoulliVar q := by
  unfold bernoulliVar
  ring

/-- Bernoulli variance over `ℚ`. -/
def bernoulliVarQ (q : ℚ) : ℚ := q * (1 - q)

/-- Exact variance ceiling over `ℚ`: `q * (1 - q) ≤ 1 / 4` for all `q : ℚ`. -/
theorem bernoulliVarQ_le_quarter (q : ℚ) : bernoulliVarQ q ≤ 1 / 4 := by
  unfold bernoulliVarQ
  nlinarith [sq_nonneg (q - 1 / 2)]

/-- Nonnegativity over `ℚ`: `0 ≤ q * (1 - q)` for `q ∈ [0, 1]`. -/
theorem bernoulliVarQ_nonneg {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bernoulliVarQ q := by
  unfold bernoulliVarQ
  exact mul_nonneg hq0 (sub_nonneg.mpr hq1)


/-! ## Section 2: Exact No-Arbitrage Slack Identity -/

/-- Excess Brier error above the irreducible Bernoulli variance: `(y - q)^2 - q*(1 - q)`. -/
def excessErr (y q : ℝ) : ℝ := (y - q) ^ 2 - q * (1 - q)

/-- Idempotent form (`y^2 = y`) of the excess error identity. -/
theorem excessErr_eq_linear_of_idemp (y q : ℝ) (hy : y ^ 2 = y) :
    excessErr y q = (y - q) * (1 - 2 * q) := by
  unfold excessErr
  linear_combination hy

/-- For binary outcomes `y ∈ {0, 1}`, `y^2 = y`. -/
theorem binary_sq_eq_self {y : ℝ} (hy : y = 0 ∨ y = 1) : y ^ 2 = y := by
  rcases hy with rfl | rfl <;> norm_num

/-- Pointwise no-arbitrage slack identity (factored form):
    `(y - q)^2 - q*(1 - q) = (y - q) * (1 - 2*q)` for `y ∈ {0, 1}`. -/
theorem excessErr_eq_linear (y q : ℝ) (hy : y = 0 ∨ y = 1) :
    excessErr y q = (y - q) * (1 - 2 * q) :=
  excessErr_eq_linear_of_idemp y q (binary_sq_eq_self hy)

/-- Pointwise no-arbitrage slack identity (expanded form):
    `(y - q)^2 - q*(1 - q) = y*(1 - 2*q) + q*(2*q - 1)` for `y ∈ {0, 1}`. -/
theorem excessErr_eq_expanded (y q : ℝ) (hy : y = 0 ∨ y = 1) :
    excessErr y q = y * (1 - 2 * q) + q * (2 * q - 1) := by
  rw [excessErr_eq_linear y q hy]
  ring

/-- Pointwise Brier score decomposition into irreducible variance plus excess error:
    `(y - q)^2 = q*(1 - q) + (y - q)*(1 - 2*q)` for `y ∈ {0, 1}`. -/
theorem brier_pointwise_split (y q : ℝ) (hy : y = 0 ∨ y = 1) :
    (y - q) ^ 2 = bernoulliVar q + (y - q) * (1 - 2 * q) := by
  have h := excessErr_eq_linear y q hy
  unfold excessErr at h
  unfold bernoulliVar
  linarith

/-- Weighted finite-sample excess error identity (factored form):
    `Brier - E[q*(1-q)] = E[(y - q) * (1 - 2*q)]`. -/
theorem weighted_excess_eq_linear {ι : Type*} (s : Finset ι) (w y q : ι → ℝ)
    (hbin : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    (∑ i ∈ s, w i * (y i - q i) ^ 2) - (∑ i ∈ s, w i * bernoulliVar (q i)) =
      ∑ i ∈ s, w i * ((y i - q i) * (1 - 2 * q i)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := excessErr_eq_linear (y i) (q i) (hbin i hi)
  unfold excessErr at h
  unfold bernoulliVar
  linear_combination w i * h

/-- Weighted finite-sample excess error identity (expanded form):
    `Brier - E[q*(1-q)] = E[y*(1 - 2*q) + q*(2*q - 1)]`. -/
theorem weighted_excess_eq_expanded {ι : Type*} (s : Finset ι) (w y q : ι → ℝ)
    (hbin : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    (∑ i ∈ s, w i * (y i - q i) ^ 2) - (∑ i ∈ s, w i * bernoulliVar (q i)) =
      ∑ i ∈ s, w i * (y i * (1 - 2 * q i) + q i * (2 * q i - 1)) := by
  rw [weighted_excess_eq_linear s w y q hbin]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Constant-cost no-arbitrage slack `D_M` identity:
    `Brier - E[q*(1-q)] = (Brier - 2*c) - (E[q*(1-q)] - 2*c)` pointwise in each summand. -/
theorem dm_slack_shift_invariant {ι : Type*} (s : Finset ι) (w y q : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, w i * ((y i - q i) ^ 2 - 2 * c)) -
      (∑ i ∈ s, w i * (bernoulliVar (q i) - 2 * c)) =
      (∑ i ∈ s, w i * (y i - q i) ^ 2) - (∑ i ∈ s, w i * bernoulliVar (q i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- When a bin has constant forecast `p` and is empirically calibrated
    (`∑ w_i * y_i = (∑ w_i) * p`), the weighted excess error vanishes identically. -/
theorem calibrated_bin_excess_zero {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (p : ℝ)
    (hbin : ∀ i ∈ s, y i = 0 ∨ y i = 1)
    (hcal : ∑ i ∈ s, w i * y i = (∑ i ∈ s, w i) * p) :
    (∑ i ∈ s, w i * (y i - p) ^ 2) - (∑ i ∈ s, w i * bernoulliVar p) = 0 := by
  rw [weighted_excess_eq_linear s w y (fun _ => p) hbin]
  have hfact : ∑ i ∈ s, w i * ((y i - p) * (1 - 2 * p)) =
      (1 - 2 * p) * ((∑ i ∈ s, w i * y i) - (∑ i ∈ s, w i) * p) := by
    calc ∑ i ∈ s, w i * ((y i - p) * (1 - 2 * p))
        = ∑ i ∈ s, (1 - 2 * p) * (w i * y i - w i * p) := by
            refine Finset.sum_congr rfl ?_; intro i _; ring
      _ = (1 - 2 * p) * ∑ i ∈ s, (w i * y i - w i * p) := by
            rw [← Finset.mul_sum]
      _ = (1 - 2 * p) * ((∑ i ∈ s, w i * y i) - (∑ i ∈ s, w i) * p) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hfact, hcal, sub_self, mul_zero]

/-- Excess error identity over `ℚ` for binary `y ∈ {0, 1}`. -/
theorem excessErrQ_eq_linear (y q : ℚ) (hy : y = 0 ∨ y = 1) :
    (y - q) ^ 2 - q * (1 - q) = (y - q) * (1 - 2 * q) := by
  rcases hy with rfl | rfl <;> ring


/-! ## Section 3: Exact Finite-Sample Murphy (1973) Brier Decomposition -/

/-- Weighted reliability term `REL = ∑_{k ∈ K} w_k * (p_k - o_k)^2`. -/
def murphyREL {κ : Type*} (K : Finset κ) (w p o : κ → ℝ) : ℝ :=
  ∑ k ∈ K, w k * (p k - o k) ^ 2

/-- Weighted resolution term `RES = ∑_{k ∈ K} w_k * (o_k - p̄)^2`. -/
def murphyRES {κ : Type*} (K : Finset κ) (w o : κ → ℝ) : ℝ :=
  let pBar := ∑ k ∈ K, w k * o k
  ∑ k ∈ K, w k * (o k - pBar) ^ 2

/-- Uncertainty term `UNC = p̄ * (1 - p̄)` where `p̄ = ∑_{k ∈ K} w_k * o_k`. -/
def murphyUNC {κ : Type*} (K : Finset κ) (w o : κ → ℝ) : ℝ :=
  let pBar := ∑ k ∈ K, w k * o k
  pBar * (1 - pBar)

/-- Nonnegativity of `REL` for nonnegative bin weights. -/
theorem murphyREL_nonneg {κ : Type*} (K : Finset κ) (w p o : κ → ℝ)
    (hw : ∀ k ∈ K, 0 ≤ w k) : 0 ≤ murphyREL K w p o :=
  Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)

/-- Nonnegativity of `RES` for nonnegative bin weights. -/
theorem murphyRES_nonneg {κ : Type*} (K : Finset κ) (w o : κ → ℝ)
    (hw : ∀ k ∈ K, 0 ≤ w k) : 0 ≤ murphyRES K w o :=
  Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)

/-- Nonnegativity of `UNC` when bin weights are nonnegative, sum to 1, and `o_k ∈ [0, 1]`. -/
theorem murphyUNC_nonneg {κ : Type*} (K : Finset κ) (w o : κ → ℝ)
    (hw : ∀ k ∈ K, 0 ≤ w k) (hw1 : ∑ k ∈ K, w k = 1)
    (ho0 : ∀ k ∈ K, 0 ≤ o k) (ho1 : ∀ k ∈ K, o k ≤ 1) :
    0 ≤ murphyUNC K w o := by
  unfold murphyUNC
  have hp0 : 0 ≤ ∑ k ∈ K, w k * o k :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (ho0 k hk)
  have hp1 : ∑ k ∈ K, w k * o k ≤ 1 := by
    calc ∑ k ∈ K, w k * o k
        ≤ ∑ k ∈ K, w k * 1 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (ho1 k hk) (hw k hk)
      _ = ∑ k ∈ K, w k := by simp
      _ = 1 := hw1
  exact mul_nonneg hp0 (sub_nonneg.mpr hp1)

/-- Weighted orthogonal split within a single bin:
    if `∑_{i ∈ B} u_i * y_i = (∑_{i ∈ B} u_i) * o`, then for any bin forecast `q`,
    `∑ u_i * (q - y_i)^2 = (∑ u_i) * (q - o)^2 + ∑ u_i * (o - y_i)^2`. -/
theorem weighted_within_bin_split {ι : Type*} (B : Finset ι) (u y : ι → ℝ) (q o : ℝ)
    (hmean : ∑ i ∈ B, u i * y i = (∑ i ∈ B, u i) * o) :
    ∑ i ∈ B, u i * (q - y i) ^ 2 =
      (∑ i ∈ B, u i) * (q - o) ^ 2 + ∑ i ∈ B, u i * (o - y i) ^ 2 := by
  have hcross : ∑ i ∈ B, u i * (2 * (q - o) * (o - y i)) = 0 := by
    calc ∑ i ∈ B, u i * (2 * (q - o) * (o - y i))
        = 2 * (q - o) * ∑ i ∈ B, (u i * o - u i * y i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_; intro i _; ring
      _ = 2 * (q - o) * ((∑ i ∈ B, u i) * o - ∑ i ∈ B, u i * y i) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by rw [hmean, sub_self, mul_zero]
  have hexpand : ∑ i ∈ B, u i * (q - y i) ^ 2 =
      (∑ i ∈ B, u i * (q - o) ^ 2) + (∑ i ∈ B, u i * (o - y i) ^ 2) +
        (∑ i ∈ B, u i * (2 * (q - o) * (o - y i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_; intro i _; ring
  rw [hexpand, hcross, add_zero, ← Finset.sum_mul]

/-- Unweighted (equal-weight) orthogonal split within a single bin. -/
theorem within_bin_split {ι : Type*} (B : Finset ι) (y : ι → ℝ) (q o : ℝ)
    (hmean : ∑ i ∈ B, y i = (B.card : ℝ) * o) :
    ∑ i ∈ B, (q - y i) ^ 2 =
      (B.card : ℝ) * (q - o) ^ 2 + ∑ i ∈ B, (o - y i) ^ 2 := by
  have h := weighted_within_bin_split B (fun _ => 1) y q o (by simpa using hmean)
  simpa using h

/-- Exact binary empirical variance identity:
    for binary `y_i ∈ {0, 1}` with weighted mean `o`,
    `∑ u_i * (o - y_i)^2 = (∑ u_i) * (o * (1 - o))`. -/
theorem weighted_binary_variance_eq {ι : Type*} (B : Finset ι) (u y : ι → ℝ) (o : ℝ)
    (hbin : ∀ i ∈ B, y i = 0 ∨ y i = 1)
    (hmean : ∑ i ∈ B, u i * y i = (∑ i ∈ B, u i) * o) :
    ∑ i ∈ B, u i * (o - y i) ^ 2 = (∑ i ∈ B, u i) * (o * (1 - o)) := by
  have hstep : ∑ i ∈ B, u i * (o - y i) ^ 2 =
      ∑ i ∈ B, (u i * o ^ 2 + (1 - 2 * o) * (u i * y i)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hy : y i ^ 2 = y i := binary_sq_eq_self (hbin i hi)
    linear_combination u i * hy
  rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmean]
  ring

/-- Exact law of total variance at the bin level:
    `RES + ∑ w_k * o_k * (1 - o_k) = UNC` whenever `∑ w_k = 1`. -/
theorem murphy_total_variance {κ : Type*} (K : Finset κ) (w o : κ → ℝ)
    (hw1 : ∑ k ∈ K, w k = 1) :
    murphyRES K w o + ∑ k ∈ K, w k * (o k * (1 - o k)) = murphyUNC K w o := by
  unfold murphyRES murphyUNC
  set pBar := ∑ k ∈ K, w k * o k with hpBar_def
  rw [← Finset.sum_add_distrib]
  have hstep : ∑ k ∈ K, (w k * (o k - pBar) ^ 2 + w k * (o k * (1 - o k))) =
      ∑ k ∈ K, ((1 - 2 * pBar) * (w k * o k) + w k * pBar ^ 2) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hpBar_def, hw1]
  ring

/-- **Exact finite-sample Murphy (1973) Brier decomposition (grouped forecasts):**
    For bin weights `w_k` summing to 1, bin forecasts `p_k`, and bin empirical rates `o_k`,
    `∑ w_k * ((p_k - o_k)^2 + o_k * (1 - o_k)) = REL - RES + UNC`. -/
theorem murphy_brier_decomp_grouped {κ : Type*} (K : Finset κ) (w p o : κ → ℝ)
    (hw1 : ∑ k ∈ K, w k = 1) :
    ∑ k ∈ K, w k * ((p k - o k) ^ 2 + o k * (1 - o k)) =
      murphyREL K w p o - murphyRES K w o + murphyUNC K w o := by
  have htv := murphy_total_variance K w o hw1
  unfold murphyREL
  rw [show ∑ k ∈ K, w k * ((p k - o k) ^ 2 + o k * (1 - o k)) =
      (∑ k ∈ K, w k * (p k - o k) ^ 2) + (∑ k ∈ K, w k * (o k * (1 - o k))) by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_; intro k _; ring]
  linarith

/-- **Exact finite-sample Murphy (1973) Brier decomposition (observation-level):**
    For any finite collection of bins `K`, observation sets `B k`, weights `u k i`
    with bin total `w k = ∑_{i ∈ B k} u k i`, `∑_{k ∈ K} w k = 1`, binary outcomes
    `y k i ∈ {0, 1}`, bin empirical mean `o k`, and constant-per-bin forecast `p k`:
    `∑_k ∑_{i ∈ B k} u k i * (p k - y k i)^2 = REL - RES + UNC`. -/
theorem murphy_brier_decomp_obs {κ ι : Type*} (K : Finset κ) (B : κ → Finset ι)
    (u y : κ → ι → ℝ) (p o : κ → ℝ)
    (hw1 : ∑ k ∈ K, (∑ i ∈ B k, u k i) = 1)
    (hbin : ∀ k ∈ K, ∀ i ∈ B k, y k i = 0 ∨ y k i = 1)
    (hmean : ∀ k ∈ K, ∑ i ∈ B k, u k i * y k i = (∑ i ∈ B k, u k i) * o k) :
    ∑ k ∈ K, ∑ i ∈ B k, u k i * (p k - y k i) ^ 2 =
      murphyREL K (fun k => ∑ i ∈ B k, u k i) p o -
      murphyRES K (fun k => ∑ i ∈ B k, u k i) o +
      murphyUNC K (fun k => ∑ i ∈ B k, u k i) o := by
  let w : κ → ℝ := fun k => ∑ i ∈ B k, u k i
  calc ∑ k ∈ K, ∑ i ∈ B k, u k i * (p k - y k i) ^ 2
      = ∑ k ∈ K, (w k * (p k - o k) ^ 2 + ∑ i ∈ B k, u k i * (o k - y k i) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          exact weighted_within_bin_split (B k) (u k) (y k) (p k) (o k) (hmean k hk)
    _ = ∑ k ∈ K, w k * ((p k - o k) ^ 2 + o k * (1 - o k)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [weighted_binary_variance_eq (B k) (u k) (y k) (o k) (hbin k hk) (hmean k hk)]
          ring
    _ = murphyREL K w p o - murphyRES K w o + murphyUNC K w o :=
          murphy_brier_decomp_grouped K w p o hw1

/-- Exact `REL_exact` term used in `wave63-kalshi-horizons/analyze_horizons.py`
    when forecasts `q k i` vary inside each bin `B k`. -/
def murphyRELExact {κ ι : Type*} (K : Finset κ) (B : κ → Finset ι)
    (u y q : κ → ι → ℝ) (o : κ → ℝ) : ℝ :=
  ∑ k ∈ K, ∑ i ∈ B k, u k i * ((y k i - q k i) ^ 2 - (y k i - o k) ^ 2)

/-- **Exact Murphy decomposition with varying within-bin forecasts**
    (exact match to `analyze_horizons.py` line 260):
    `Brier = REL_exact - RES + UNC`. -/
theorem murphy_brier_decomp_varying {κ ι : Type*} (K : Finset κ) (B : κ → Finset ι)
    (u y q : κ → ι → ℝ) (o : κ → ℝ)
    (hw1 : ∑ k ∈ K, (∑ i ∈ B k, u k i) = 1)
    (hbin : ∀ k ∈ K, ∀ i ∈ B k, y k i = 0 ∨ y k i = 1)
    (hmean : ∀ k ∈ K, ∑ i ∈ B k, u k i * y k i = (∑ i ∈ B k, u k i) * o k) :
    ∑ k ∈ K, ∑ i ∈ B k, u k i * (y k i - q k i) ^ 2 =
      murphyRELExact K B u y q o -
      murphyRES K (fun k => ∑ i ∈ B k, u k i) o +
      murphyUNC K (fun k => ∑ i ∈ B k, u k i) o := by
  let w : κ → ℝ := fun k => ∑ i ∈ B k, u k i
  have htv := murphy_total_variance K w o hw1
  have hwithin : ∑ k ∈ K, ∑ i ∈ B k, u k i * (y k i - o k) ^ 2 =
      ∑ k ∈ K, w k * (o k * (1 - o k)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hsym : ∑ i ∈ B k, u k i * (y k i - o k) ^ 2 =
        ∑ i ∈ B k, u k i * (o k - y k i) ^ 2 := by
      refine Finset.sum_congr rfl ?_; intro i _; ring
    rw [hsym, weighted_binary_variance_eq (B k) (u k) (y k) (o k) (hbin k hk) (hmean k hk)]
  have hdiff : ∑ k ∈ K, ∑ i ∈ B k, u k i * (y k i - q k i) ^ 2 =
      murphyRELExact K B u y q o + ∑ k ∈ K, ∑ i ∈ B k, u k i * (y k i - o k) ^ 2 := by
    unfold murphyRELExact
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hdiff, hwithin]
  linarith

/-- When `q k i` is constant within each bin (`q k i = p k`), `REL_exact = REL_binned`. -/
theorem murphyRELExact_eq_REL_of_const {κ ι : Type*} (K : Finset κ) (B : κ → Finset ι)
    (u y : κ → ι → ℝ) (p o : κ → ℝ)
    (hmean : ∀ k ∈ K, ∑ i ∈ B k, u k i * y k i = (∑ i ∈ B k, u k i) * o k) :
    murphyRELExact K B u y (fun k _ => p k) o =
      murphyREL K (fun k => ∑ i ∈ B k, u k i) p o := by
  unfold murphyRELExact murphyREL
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hsq : ∑ i ∈ B k, u k i * ((y k i - p k) ^ 2 - (y k i - o k) ^ 2) =
      ∑ i ∈ B k, (u k i * (p k - o k) ^ 2 + 2 * (o k - p k) * (u k i * y k i - u k i * o k)) := by
    refine Finset.sum_congr rfl ?_; intro i _; ring
  rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hmean k hk, sub_self, mul_zero, add_zero]

/-- **Exact gap between `REL_exact` and `REL_binned`** when forecasts `q k i` vary around
    their bin mean `qBar k` (explaining the difference in Wave 63's JSON output). -/
theorem murphyRELExact_sub_REL_binned {κ ι : Type*} (K : Finset κ) (B : κ → Finset ι)
    (u y q : κ → ι → ℝ) (qBar o : κ → ℝ)
    (hmean : ∀ k ∈ K, ∑ i ∈ B k, u k i * y k i = (∑ i ∈ B k, u k i) * o k)
    (hqmean : ∀ k ∈ K, ∑ i ∈ B k, u k i * q k i = (∑ i ∈ B k, u k i) * qBar k) :
    murphyRELExact K B u y q o - murphyREL K (fun k => ∑ i ∈ B k, u k i) qBar o =
      ∑ k ∈ K, ∑ i ∈ B k,
        u k i * ((q k i - qBar k) ^ 2 - 2 * (y k i - o k) * (q k i - qBar k)) := by
  rw [← murphyRELExact_eq_REL_of_const K B u y qBar o hmean]
  unfold murphyRELExact
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [← Finset.sum_sub_distrib]
  have hstep : ∑ i ∈ B k,
      (u k i * ((y k i - q k i) ^ 2 - (y k i - o k) ^ 2) -
       u k i * ((y k i - qBar k) ^ 2 - (y k i - o k) ^ 2)) =
      ∑ i ∈ B k,
        (u k i * ((q k i - qBar k) ^ 2 - 2 * (y k i - o k) * (q k i - qBar k)) +
         2 * (qBar k - o k) * (u k i * q k i - u k i * qBar k)) := by
    refine Finset.sum_congr rfl ?_; intro i _; ring
  rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hqmean k hk, sub_self, mul_zero, add_zero]


/-! ## Section 4: Exact Paired Horizon Decomposition -/

/-- Paired Brier difference `ΔBrier = (y - q1)^2 - (y - q2)^2`. -/
def deltaBrier (q1 q2 y : ℝ) : ℝ := (y - q1) ^ 2 - (y - q2) ^ 2

/-- Paired irreducible variance difference `Δ[q(1-q)] = q1*(1-q1) - q2*(1-q2)`. -/
def deltaQ1Q (q1 q2 : ℝ) : ℝ := bernoulliVar q1 - bernoulliVar q2

/-- Paired excess error difference `Δexcess = excess(y, q1) - excess(y, q2)`. -/
def deltaExcess (q1 q2 y : ℝ) : ℝ := excessErr y q1 - excessErr y q2

/-- Paired `D_M` difference with market-level cost proxy `c`. -/
def deltaDM (q1 q2 y c : ℝ) : ℝ :=
  ((y - q1) ^ 2 - 2 * c) - ((y - q2) ^ 2 - 2 * c)

/-- **Exact pointwise paired horizon decomposition:**
    `ΔBrier = Δ[q(1-q)] + Δexcess` for all real `(q1, q2, y)`. -/
theorem paired_horizon_decomp (q1 q2 y : ℝ) :
    deltaBrier q1 q2 y = deltaQ1Q q1 q2 + deltaExcess q1 q2 y := by
  unfold deltaBrier deltaQ1Q deltaExcess excessErr bernoulliVar
  ring

/-- **Exact cost-invariance of paired `D_M`:**
    when `c` is market-constant across horizons (`T-24h` vs `T-168h`), `ΔD_M = ΔBrier`. -/
theorem paired_dm_eq_delta_brier (q1 q2 y c : ℝ) :
    deltaDM q1 q2 y c = deltaBrier q1 q2 y := by
  unfold deltaDM deltaBrier
  ring

/-- Linearized paired excess error identity for binary outcomes `y ∈ {0, 1}`. -/
theorem paired_excess_linear (q1 q2 y : ℝ) (hy : y = 0 ∨ y = 1) :
    deltaExcess q1 q2 y = (y - q1) * (1 - 2 * q1) - (y - q2) * (1 - 2 * q2) := by
  unfold deltaExcess
  rw [excessErr_eq_linear y q1 hy, excessErr_eq_linear y q2 hy]

/-- Price-convergence factorization of `ΔBrier`. -/
theorem deltaBrier_factor (q1 q2 y : ℝ) :
    deltaBrier q1 q2 y = (q1 - q2) * (q1 + q2 - 2 * y) := by
  unfold deltaBrier
  ring

/-- Price-convergence factorization of `Δ[q(1-q)]`. -/
theorem deltaQ1Q_factor (q1 q2 : ℝ) :
    deltaQ1Q q1 q2 = (q1 - q2) * (1 - q1 - q2) := by
  unfold deltaQ1Q bernoulliVar
  ring

/-- Price-convergence factorization of `Δexcess` for binary `y ∈ {0, 1}`. -/
theorem deltaExcess_factor (q1 q2 y : ℝ) (hy : y = 0 ∨ y = 1) :
    deltaExcess q1 q2 y = (q1 - q2) * (2 * (q1 + q2) - 2 * y - 1) := by
  rw [paired_excess_linear q1 q2 y hy]
  ring

/-- **Exact weighted finite-sample paired horizon decomposition:**
    `∑ w_i * ΔBrier_i = ∑ w_i * Δ[q(1-q)]_i + ∑ w_i * Δexcess_i`. -/
theorem weighted_paired_horizon_decomp {ι : Type*} (s : Finset ι) (w q1 q2 y : ι → ℝ) :
    ∑ i ∈ s, w i * deltaBrier (q1 i) (q2 i) (y i) =
      (∑ i ∈ s, w i * deltaQ1Q (q1 i) (q2 i)) +
      (∑ i ∈ s, w i * deltaExcess (q1 i) (q2 i) (y i)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [paired_horizon_decomp]
  ring

/-- **Exact weighted finite-sample `ΔD_M = ΔBrier`** for matched markets with
    market-constant cost proxy `c i`. -/
theorem weighted_paired_dm_eq_delta_brier {ι : Type*} (s : Finset ι) (w q1 q2 y c : ι → ℝ) :
    ∑ i ∈ s, w i * deltaDM (q1 i) (q2 i) (y i) (c i) =
      ∑ i ∈ s, w i * deltaBrier (q1 i) (q2 i) (y i) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [paired_dm_eq_delta_brier]


/-! ## Section 5: Concrete Semantic Witnesses (Zero `native_decide`) -/

/-- Witness 1: Variance ceiling attained at `q = 1/2` and strictly slack at `q = 1/4`. -/
theorem witness_variance_floor :
    bernoulliVar (1 / 2) = 1 / 4 ∧ bernoulliVar (1 / 4) = 3 / 16 ∧ bernoulliVar (1 / 4) < 1 / 4 := by
  unfold bernoulliVar
  norm_num

/-- Witness 2: Binary no-arbitrage slack identity at `(y, q) = (1, 1/4)` and `(0, 1/4)`. -/
theorem witness_excess_err :
    excessErr 1 (1 / 4) = 3 / 8 ∧
    (1 - (1 / 4 : ℝ)) * (1 - 2 * (1 / 4)) = 3 / 8 ∧
    excessErr 0 (1 / 4) = -1 / 8 ∧
    (0 - (1 / 4 : ℝ)) * (1 - 2 * (1 / 4)) = -1 / 8 := by
  unfold excessErr
  norm_num

/-- Witness 3: Concrete 2-bin Murphy (1973) decomposition with exact rational arithmetic.
    Bin 0: `w = 1/2, p = 1/4, o = 1/2`. Bin 1: `w = 1/2, p = 3/4, o = 1`.
    `p̄ = 3/4`, `UNC = 3/16`, `RES = 1/16`, `REL = 1/16`, `Brier = 3/16 = 1/16 - 1/16 + 3/16`. -/
theorem witness_murphy_two_bin :
    let K : Finset (Fin 2) := Finset.univ
    let w : Fin 2 → ℝ := fun _ => 1 / 2
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let o : Fin 2 → ℝ := ![1 / 2, 1]
    murphyREL K w p o = 1 / 16 ∧
    murphyRES K w o = 1 / 16 ∧
    murphyUNC K w o = 3 / 16 ∧
    ∑ k ∈ K, w k * ((p k - o k) ^ 2 + o k * (1 - o k)) =
      murphyREL K w p o - murphyRES K w o + murphyUNC K w o := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [murphyREL, Fin.sum_univ_two]; norm_num
  · simp [murphyRES, Fin.sum_univ_two]; norm_num
  · simp [murphyUNC, Fin.sum_univ_two]; norm_num
  · exact murphy_brier_decomp_grouped Finset.univ (fun _ => 1 / 2) ![1 / 4, 3 / 4] ![1 / 2, 1]
      (by simp)

/-- Witness 4: Concrete paired horizon step `(q2 = 1/2 → q1 = 1/4, y = 0, c = 1/100)`.
    `ΔBrier = -3/16`, `Δ[q(1-q)] = -1/16`, `Δexcess = -1/8`, `ΔD_M = ΔBrier`. -/
theorem witness_paired_horizon :
    deltaBrier (1 / 4) (1 / 2) 0 = -3 / 16 ∧
    deltaQ1Q (1 / 4) (1 / 2) = -1 / 16 ∧
    deltaExcess (1 / 4) (1 / 2) 0 = -1 / 8 ∧
    deltaDM (1 / 4) (1 / 2) 0 (1 / 100) = deltaBrier (1 / 4) (1 / 2) 0 ∧
    deltaBrier (1 / 4) (1 / 2) 0 = deltaQ1Q (1 / 4) (1 / 2) + deltaExcess (1 / 4) (1 / 2) 0 := by
  unfold deltaBrier deltaQ1Q deltaExcess deltaDM excessErr bernoulliVar
  norm_num

/-- Witness 5: Concrete `ℚ` variance ceiling witness. -/
theorem witness_rat_variance :
    bernoulliVarQ (1 / 2) = 1 / 4 ∧ bernoulliVarQ (1 / 3) = 2 / 9 ∧ bernoulliVarQ (1 / 3) ≤ 1 / 4 := by
  unfold bernoulliVarQ
  norm_num

end Wave67.MurphyDecomposition

/-! ## Section 6: Axiom Checks -/
#print axioms Wave67.MurphyDecomposition.bernoulliVar_le_quarter
#print axioms Wave67.MurphyDecomposition.bernoulliVar_eq_quarter_iff
#print axioms Wave67.MurphyDecomposition.bernoulliVar_nonneg
#print axioms Wave67.MurphyDecomposition.bernoulliVarQ_le_quarter
#print axioms Wave67.MurphyDecomposition.excessErr_eq_linear
#print axioms Wave67.MurphyDecomposition.excessErr_eq_expanded
#print axioms Wave67.MurphyDecomposition.brier_pointwise_split
#print axioms Wave67.MurphyDecomposition.weighted_excess_eq_linear
#print axioms Wave67.MurphyDecomposition.weighted_excess_eq_expanded
#print axioms Wave67.MurphyDecomposition.calibrated_bin_excess_zero
#print axioms Wave67.MurphyDecomposition.murphy_total_variance
#print axioms Wave67.MurphyDecomposition.murphy_brier_decomp_grouped
#print axioms Wave67.MurphyDecomposition.murphy_brier_decomp_obs
#print axioms Wave67.MurphyDecomposition.murphy_brier_decomp_varying
#print axioms Wave67.MurphyDecomposition.murphyRELExact_eq_REL_of_const
#print axioms Wave67.MurphyDecomposition.murphyRELExact_sub_REL_binned
#print axioms Wave67.MurphyDecomposition.paired_horizon_decomp
#print axioms Wave67.MurphyDecomposition.paired_dm_eq_delta_brier
#print axioms Wave67.MurphyDecomposition.paired_excess_linear
#print axioms Wave67.MurphyDecomposition.weighted_paired_horizon_decomp
#print axioms Wave67.MurphyDecomposition.weighted_paired_dm_eq_delta_brier
#print axioms Wave67.MurphyDecomposition.witness_murphy_two_bin
#print axioms Wave67.MurphyDecomposition.witness_paired_horizon
