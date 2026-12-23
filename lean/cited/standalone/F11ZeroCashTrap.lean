import Mathlib

/-!
# F11 Zero-Cash Trap, `v_c > v_d` Ordering, and Exact Integer-`m` Threshold

Formalization of Deliverable (3) of Wave 30 Lean 4, covering:

1. **`v_c > v_d` ordering and direction of motion at `v_d`** (`wave27-aap-f11-fix/f11_fix.md`, §1):
   strict monotonicity of `Φ₊` yields `v_d < v_c` from `Φ₊(v_d) = F < F_c = Φ₊(v_c)`,
   moving up toward `v_c` (`V' > 0`) forces strictly negative cash flow (`R' < 0`),
   and the algebraic completion-of-squares support inequalities (Lemma F11-fix.1).

2. **General discrete Grönwall lemma & F11 zero-cash trap inequality**
   (`wave27-aap-f11-fix/f11_fix.md`, Theorem F11-fix.2):
   induction-based discrete Grönwall bound `a n ≤ α * (1 + c)^n`, its homogeneous
   vanishing corollary, and the discrete F11 zero-cash trapping theorem
   (no upward escape `V n ≤ v_d`, periodic trapping `V i = v_d` and `R N = 0`,
   return-time impossibility after visiting below `v_d`, and cash cap `R n ≤ -q (V n)`).

3. **Exact integer-`m` threshold `uStar rho = rho^2 / (4 * (rho - 1))`**
   (`wave28-aap-f07-f10-patch/f11_int_m.md`, Theorem F11.3;
   `wave29-aap-g15-g22/g20_general_f11_threshold.md`, Theorem G20.1 & Corollary G20.2):
   `uStar rho ≥ 1` with equality iff `rho = 2`, strict antitonicity on `(1, 2]`,
   blow-up as `rho → 1⁺`, the exact three-regime existence characterization for
   `∃ m : ℕ, 0 < m ∧ gainFn m u rho > 0`, uniqueness of `m = 1` near threshold,
   and the weighted Jensen inequality underlying Theorem G20.1.

4. **Concrete semantic witnesses** for `rho ∈ {3/2, 5/4, 2}`, pass/fail around
   the threshold and `2 * uStar`, subcritical failure at `rho = 1`, Scenario C2
   sign separation (`m = 2` vs `m = 4`), and a concrete trapped trajectory.
-/

set_option autoImplicit false

namespace F11ZeroCashTrap

open scoped BigOperators

/-! ## Section 1: `v_c > v_d` Ordering and High-Branch Support Inequalities -/

/-- If `Φ` is strictly increasing on `S` containing `v_d, v_c`, with `Φ v_d = F`,
    `Φ v_c = F_c`, and `F < F_c`, then `v_d < v_c` (i.e. `v_c > v_d`). -/
theorem vc_gt_vd
    {Φ : ℝ → ℝ} {S : Set ℝ} {v_d v_c F F_c : ℝ}
    (hmono : StrictMonoOn Φ S)
    (hd : v_d ∈ S) (hc : v_c ∈ S)
    (hΦd : Φ v_d = F) (hΦc : Φ v_c = F_c)
    (hF : F < F_c) :
    v_d < v_c := by
  by_contra h
  push Not at h
  rcases h.eq_or_lt with heq | hlt
  · linarith [heq ▸ hΦc]
  · have : Φ v_c < Φ v_d := hmono hc hd hlt
    linarith

/-- Sign of `V' = A * (1 - r^2)` matches `1 - r` for `A > 0` and `r ≥ 0`. -/
theorem Vdot_pos_iff_r_lt_one {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r) :
    0 < A * (1 - r ^ 2) ↔ r < 1 := by
  constructor
  · intro h
    have h1 : 0 < 1 - r ^ 2 := (mul_pos_iff_of_pos_left hA).mp h
    nlinarith
  · intro h
    have h1 : 0 < 1 - r ^ 2 := by nlinarith
    exact mul_pos hA h1

/-- Moving up toward `v_c` (`V' > 0`) at `V = v_d` forces strictly negative cash flow
    `R' = (r - 1) * F < 0`. -/
theorem move_up_implies_neg_cash_flow {A F r : ℝ}
    (hA : 0 < A) (hF : 0 < F) (hr : 0 ≤ r)
    (hVdot : 0 < A * (1 - r ^ 2)) :
    (r - 1) * F < 0 := by
  have hrlt : r < 1 := (Vdot_pos_iff_r_lt_one hA hr).mp hVdot
  have : r - 1 < 0 := by linarith
  exact mul_neg_of_neg_of_pos this hF

/-- Stationary control (`V' = 0`) at `V = v_d` forces `r = 1` and zero cash flow `R' = 0`. -/
theorem stationary_implies_zero_cash_flow {A F r : ℝ}
    (hA : 0 < A) (hr : 0 ≤ r)
    (hVdot : A * (1 - r ^ 2) = 0) :
    r = 1 ∧ (r - 1) * F = 0 := by
  have h1 : 1 - r ^ 2 = 0 := (mul_eq_zero.mp hVdot).resolve_left (ne_of_gt hA)
  have hr1 : r = 1 := by nlinarith
  exact ⟨hr1, by simp [hr1]⟩

/-- Moving down away from `v_c` (`V' < 0`) at `V = v_d` forces strictly positive cash flow
    `R' = (r - 1) * F > 0`. -/
theorem move_down_implies_pos_cash_flow {A F r : ℝ}
    (hA : 0 < A) (hF : 0 < F) (hr : 0 ≤ r)
    (hVdot : A * (1 - r ^ 2) < 0) :
    0 < (r - 1) * F := by
  have h1 : 1 - r ^ 2 < 0 := by nlinarith
  have hrgt : 1 < r := by nlinarith
  exact mul_pos (by linarith) hF

/-- Key quadratic inequality for the high-branch support bound (Lemma F11-fix.1):
    `1 - r ≥ (1 - r^2) / 2` for all `r : ℝ`. -/
theorem high_branch_linear_le_quad (r : ℝ) :
    (1 - r ^ 2) / 2 ≤ 1 - r := by
  nlinarith [sq_nonneg (1 - r)]

/-- High-branch support inequality (Lemma F11-fix.1):
    for `A > 0`, `Φ_pos ≥ 0`, and any `r : ℝ`,
    `r * Φ_pos ≤ Φ_pos - (Φ_pos / (2 * A)) * (A * (1 - r^2))`. -/
theorem high_branch_support_ineq {A Φ_pos r : ℝ} (hA : 0 < A) (hΦ : 0 ≤ Φ_pos) :
    r * Φ_pos ≤ Φ_pos - Φ_pos / (2 * A) * (A * (1 - r ^ 2)) := by
  have hne : A ≠ 0 := ne_of_gt hA
  have hlin : (1 - r ^ 2) / 2 ≤ 1 - r := high_branch_linear_le_quad r
  have hmul : Φ_pos * ((1 - r ^ 2) / 2) ≤ Φ_pos * (1 - r) :=
    mul_le_mul_of_nonneg_left hlin hΦ
  have heq : Φ_pos / (2 * A) * (A * (1 - r ^ 2)) = Φ_pos * ((1 - r ^ 2) / 2) := by
    field_simp [hne]
  linarith

/-- High-branch profit completion-of-squares identity (Lemma F11-fix.1):
    for `T > 0`, `V > 0`, `k ≥ 0`, `σ_z : ℝ`, `s : ℝ`,
    `σ_z * s * (1 - √(2 * k / V)) - (σ_z * s - k * T - σ_z^2 * s^2 / (2 * T * V))`
    `= (σ_z * s / √(2 * T * V) - √(k * T))^2 ≥ 0`. -/
theorem high_branch_profit_le {σ_z s k T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hk : 0 ≤ k) :
    σ_z * s - k * T - σ_z ^ 2 * s ^ 2 / (2 * T * V) ≤
      σ_z * s * (1 - Real.sqrt (2 * k / V)) := by
  have h2TV : 0 < 2 * T * V := by positivity
  have hkT : 0 ≤ k * T := by positivity
  have hsqrt_prod :
      Real.sqrt (2 * T * V) * Real.sqrt (k * T) = T * V * Real.sqrt (2 * k / V) := by
    rw [← Real.sqrt_mul h2TV.le]
    have harg : 2 * T * V * (k * T) = (T * V) ^ 2 * (2 * k / V) := by
      field_simp [ne_of_gt hV]
    rw [harg, Real.sqrt_mul (sq_nonneg (T * V)), Real.sqrt_sq (by positivity)]
  have hsq : 0 ≤ (σ_z * s / Real.sqrt (2 * T * V) - Real.sqrt (k * T)) ^ 2 := sq_nonneg _
  have hsqrt_ne : Real.sqrt (2 * T * V) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2TV)
  have hsqrt_sq : Real.sqrt (2 * T * V) ^ 2 = 2 * T * V := Real.sq_sqrt h2TV.le
  have hkT_sq : Real.sqrt (k * T) ^ 2 = k * T := Real.sq_sqrt hkT
  have hcross :
      2 * (σ_z * s / Real.sqrt (2 * T * V)) * Real.sqrt (k * T) =
        σ_z * s * Real.sqrt (2 * k / V) := by
    have h1 :
        2 * (σ_z * s / Real.sqrt (2 * T * V)) * Real.sqrt (k * T) =
          2 * σ_z * s * (Real.sqrt (2 * T * V) * Real.sqrt (k * T)) / (Real.sqrt (2 * T * V) ^ 2) := by
      field_simp [hsqrt_ne]
    rw [h1, hsqrt_prod, hsqrt_sq]
    field_simp [ne_of_gt hT, ne_of_gt hV]
  have hexpand :
      (σ_z * s / Real.sqrt (2 * T * V) - Real.sqrt (k * T)) ^ 2 =
        σ_z ^ 2 * s ^ 2 / (2 * T * V) - σ_z * s * Real.sqrt (2 * k / V) + k * T := by
    rw [sub_sq, div_pow, mul_pow, hsqrt_sq, hkT_sq, hcross]
  linarith

/-- Low-branch support inequality (Lemma F11-fix.1, `0 < V ≤ 2 * k`, `0 < T ≤ B`). -/
theorem low_branch_support_ineq {σ_z s k T B V : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hTB : T ≤ B) (hV : 0 < V) (hV2k : V ≤ 2 * k) :
    σ_z * s - k * T - σ_z ^ 2 * s ^ 2 / (2 * T * V) ≤
      s ^ 2 * (σ_z ^ 2 / B * (1 / (4 * k) - 1 / (2 * V))) := by
  have hB : 0 < B := lt_of_lt_of_le hT hTB
  have hstep1 : σ_z * s - k * T ≤ σ_z ^ 2 * s ^ 2 / (4 * k * T) := by
    have hsq : 0 ≤ (σ_z * s - 2 * k * T) ^ 2 := sq_nonneg _
    have h4kT : 0 < 4 * k * T := by positivity
    rw [le_div_iff₀ h4kT]
    nlinarith
  have hdiff_nonpos : 1 / (4 * k) - 1 / (2 * V) ≤ 0 := by
    have hle : 1 / (4 * k) ≤ 1 / (2 * V) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hinv_le : 1 / B ≤ 1 / T := one_div_le_one_div_of_le hT hTB
  have hstep2 :
      σ_z ^ 2 / T * (1 / (4 * k) - 1 / (2 * V)) ≤
        σ_z ^ 2 / B * (1 / (4 * k) - 1 / (2 * V)) := by
    have h1 : σ_z ^ 2 / B ≤ σ_z ^ 2 / T := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (sq_nonneg σ_z)
    exact mul_le_mul_of_nonpos_right h1 hdiff_nonpos
  have hstep3 :
      σ_z ^ 2 * s ^ 2 / (4 * k * T) - σ_z ^ 2 * s ^ 2 / (2 * T * V) =
        s ^ 2 * (σ_z ^ 2 / T * (1 / (4 * k) - 1 / (2 * V))) := by
    field_simp [ne_of_gt hk, ne_of_gt hT, ne_of_gt hV]
  have hmul :
      s ^ 2 * (σ_z ^ 2 / T * (1 / (4 * k) - 1 / (2 * V))) ≤
        s ^ 2 * (σ_z ^ 2 / B * (1 / (4 * k) - 1 / (2 * V))) :=
    mul_le_mul_of_nonneg_left hstep2 (sq_nonneg s)
  linarith

/-! ## Section 2: Discrete Grönwall Lemma and Zero-Cash Trap Inequality -/

/-- General discrete Grönwall inequality (by strong induction on `n`):
    if `0 ≤ a n`, `0 ≤ α`, `0 ≤ c`, and `a n ≤ α + c * ∑ i ∈ range n, a i` for all `n`,
    then `a n ≤ α * (1 + c)^n` for all `n`. -/
theorem discrete_gronwall
    {a : ℕ → ℝ} {α c : ℝ}
    (hc : 0 ≤ c)
    (hrec : ∀ n, a n ≤ α + c * ∑ i ∈ Finset.range n, a i) :
    ∀ n, a n ≤ α * (1 + c) ^ n := by
  have hsum : ∀ n, α + c * ∑ i ∈ Finset.range n, a i ≤ α * (1 + c) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : a k ≤ α * (1 + c) ^ k := le_trans (hrec k) ih
      rw [Finset.sum_range_succ, mul_add]
      have hcalc : α * (1 + c) ^ k + c * (α * (1 + c) ^ k) = α * (1 + c) ^ (k + 1) := by
        ring
      have hck : c * a k ≤ c * (α * (1 + c) ^ k) := mul_le_mul_of_nonneg_left hk hc
      linarith
  intro n
  exact le_trans (hrec n) (hsum n)

/-- Homogeneous discrete Grönwall lemma (`α = 0`):
    if `0 ≤ a n`, `0 ≤ c`, and `a n ≤ c * ∑ i ∈ range n, a i` for all `n`,
    then `a n = 0` for all `n`. -/
theorem discrete_gronwall_zero
    {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hc : 0 ≤ c)
    (hrec : ∀ n, a n ≤ c * ∑ i ∈ Finset.range n, a i) :
    ∀ n, a n = 0 := by
  intro n
  have hle : a n ≤ 0 := by
    simpa using discrete_gronwall (a := a) (α := 0) (c := c) hc
      (fun k => by simpa using hrec k) n
  exact le_antisymm hle (ha n)

/-- Step-size discrete Grönwall lemma:
    if `0 ≤ x n`, `c₀ > 0`, `0 ≤ L`, `0 ≤ h`, and `c₀ * x n ≤ L * h * ∑ i ∈ range n, x i`,
    then `x n = 0` for all `n`. -/
theorem discrete_gronwall_step_zero
    {x : ℕ → ℝ} {c₀ L h : ℝ}
    (hx : ∀ n, 0 ≤ x n) (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hrec : ∀ n, c₀ * x n ≤ L * h * ∑ i ∈ Finset.range n, x i) :
    ∀ n, x n = 0 := by
  apply discrete_gronwall_zero (c := L * h / c₀) hx (by positivity)
  intro n
  have := hrec n
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
  linarith

/-- Discrete F11 zero-cash trap: global no-upward-escape (`V n ≤ v_d` for all `n`). -/
theorem zero_cash_trap_no_escape
    {V R : ℕ → ℝ} {H_B q : ℝ → ℝ} {v_d F c₀ L h : ℝ}
    (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hsupp : ∀ n, R n + q (V n) ≤ h * ∑ i ∈ Finset.range n, (H_B (V i) - F))
    (hbelow : ∀ v, v < v_d → H_B v - F < 0)
    (habove_H : ∀ v, v_d ≤ v → H_B v - F ≤ L * (v - v_d))
    (habove_q : ∀ v, v_d ≤ v → c₀ * (v - v_d) ≤ q v) :
    ∀ n, V n ≤ v_d := by
  let x : ℕ → ℝ := fun n => max (V n - v_d) 0
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n => le_max_right _ _
  have hpoint : ∀ v, H_B v - F ≤ L * max (v - v_d) 0 := by
    intro v
    by_cases hv : v < v_d
    · have h1 : H_B v - F < 0 := hbelow v hv
      have h2 : 0 ≤ L * max (v - v_d) 0 := mul_nonneg hL (le_max_right _ _)
      linarith
    · push Not at hv
      have h1 : H_B v - F ≤ L * (v - v_d) := habove_H v hv
      have h2 : max (v - v_d) 0 = v - v_d := max_eq_left (by linarith)
      rw [h2]; exact h1
  have hrec : ∀ n, c₀ * x n ≤ L * h * ∑ i ∈ Finset.range n, x i := by
    intro n
    have hsum_le :
        h * ∑ i ∈ Finset.range n, (H_B (V i) - F) ≤
          L * h * ∑ i ∈ Finset.range n, x i := by
      have hs : ∑ i ∈ Finset.range n, (H_B (V i) - F) ≤ ∑ i ∈ Finset.range n, L * x i :=
        Finset.sum_le_sum fun i _ => hpoint (V i)
      rw [← Finset.mul_sum] at hs
      have := mul_le_mul_of_nonneg_left hs hh
      linarith
    by_cases hV : V n < v_d
    · have hx0 : x n = 0 := max_eq_right (by linarith)
      rw [hx0, mul_zero]
      exact mul_nonneg (mul_nonneg hL hh) (Finset.sum_nonneg fun i _ => hx_nonneg i)
    · push Not at hV
      have hxn : x n = V n - v_d := max_eq_left (by linarith)
      rw [hxn]
      have hq : c₀ * (V n - v_d) ≤ q (V n) := habove_q (V n) hV
      have hRn : 0 ≤ R n := hR_nonneg n
      have hsp := hsupp n
      linarith
  have hx0 : ∀ n, x n = 0 := discrete_gronwall_step_zero hx_nonneg hc₀ hL hh hrec
  intro n
  have : max (V n - v_d) 0 = 0 := hx0 n
  have hle : V n - v_d ≤ 0 := le_trans (le_max_left _ _) (le_of_eq this)
  linarith

/-- Discrete F11 periodic trapping: if `V N = v_d` under the zero-cash trap assumptions
    and `q v_d = 0`, then `V i = v_d` for every `i < N` and `R N = 0`. -/
theorem zero_cash_trap_periodic
    {V R : ℕ → ℝ} {H_B q : ℝ → ℝ} {v_d F c₀ L h : ℝ} {N : ℕ}
    (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hh : 0 < h)
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hqd : q v_d = 0)
    (hsupp : ∀ n, R n + q (V n) ≤ h * ∑ i ∈ Finset.range n, (H_B (V i) - F))
    (hbelow : ∀ v, v < v_d → H_B v - F < 0)
    (habove_H : ∀ v, v_d ≤ v → H_B v - F ≤ L * (v - v_d))
    (habove_q : ∀ v, v_d ≤ v → c₀ * (v - v_d) ≤ q v)
    (hper : V N = v_d) :
    (∀ i, i < N → V i = v_d) ∧ R N = 0 := by
  have hle : ∀ n, V n ≤ v_d :=
    zero_cash_trap_no_escape hc₀ hL hh.le hR_nonneg hsupp hbelow habove_H habove_q
  have hterm_nonpos : ∀ i ∈ Finset.range N, H_B (V i) - F ≤ 0 := by
    intro i _
    rcases (hle i).eq_or_lt with heq | hlt
    · rw [heq]; linarith [habove_H v_d (le_refl v_d)]
    · exact le_of_lt (hbelow (V i) hlt)
  have hsum_nonpos : ∑ i ∈ Finset.range N, (H_B (V i) - F) ≤ 0 :=
    Finset.sum_nonpos hterm_nonpos
  have hsp := hsupp N
  rw [hper, hqd, add_zero] at hsp
  have hRN0 : R N = 0 := by
    have hmul_nonpos : h * ∑ i ∈ Finset.range N, (H_B (V i) - F) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh.le hsum_nonpos
    linarith [hR_nonneg N]
  have hsum0 : ∑ i ∈ Finset.range N, (H_B (V i) - F) = 0 := by
    have : 0 ≤ h * ∑ i ∈ Finset.range N, (H_B (V i) - F) := by linarith
    nlinarith
  have hall_eq : ∀ i, i < N → V i = v_d := by
    intro i hi
    have hmem : i ∈ Finset.range N := Finset.mem_range.mpr hi
    have hzero : H_B (V i) - F = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp hsum0 i hmem
    rcases (hle i).eq_or_lt with heq | hlt
    · exact heq
    · linarith [hbelow (V i) hlt]
  exact ⟨hall_eq, hRN0⟩

/-- Discrete F11 return-time impossibility: if a trajectory visits strictly below `v_d`
    at some `i < N`, it cannot return to `V N = v_d` while remaining prefix-solvent. -/
theorem zero_cash_trap_no_return
    {V R : ℕ → ℝ} {H_B q : ℝ → ℝ} {v_d F c₀ L h : ℝ} {N i : ℕ}
    (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hh : 0 < h)
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hqd : q v_d = 0)
    (hsupp : ∀ n, R n + q (V n) ≤ h * ∑ j ∈ Finset.range n, (H_B (V j) - F))
    (hbelow : ∀ v, v < v_d → H_B v - F < 0)
    (habove_H : ∀ v, v_d ≤ v → H_B v - F ≤ L * (v - v_d))
    (habove_q : ∀ v, v_d ≤ v → c₀ * (v - v_d) ≤ q v)
    (hi : i < N) (hvisit : V i < v_d) (hret : V N = v_d) :
    False := by
  have ⟨hall, _⟩ :=
    zero_cash_trap_periodic hc₀ hL hh hR_nonneg hqd hsupp hbelow habove_H habove_q hret
  linarith [hall i hi]

/-- Cash upper bound during any downward excursion under the zero-cash trap:
    `R n ≤ -q (V n)` for all `n`. -/
theorem zero_cash_trap_cash_bound
    {V R : ℕ → ℝ} {H_B q : ℝ → ℝ} {v_d F c₀ L h : ℝ}
    (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hsupp : ∀ n, R n + q (V n) ≤ h * ∑ i ∈ Finset.range n, (H_B (V i) - F))
    (hbelow : ∀ v, v < v_d → H_B v - F < 0)
    (habove_H : ∀ v, v_d ≤ v → H_B v - F ≤ L * (v - v_d))
    (habove_q : ∀ v, v_d ≤ v → c₀ * (v - v_d) ≤ q v) :
    ∀ n, R n ≤ -q (V n) := by
  have hle : ∀ n, V n ≤ v_d :=
    zero_cash_trap_no_escape hc₀ hL hh hR_nonneg hsupp hbelow habove_H habove_q
  intro n
  have hsum_nonpos : ∑ i ∈ Finset.range n, (H_B (V i) - F) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases (hle i).eq_or_lt with heq | hlt
    · rw [heq]; linarith [habove_H v_d (le_refl v_d)]
    · exact le_of_lt (hbelow (V i) hlt)
  have hsp := hsupp n
  have hmul : h * ∑ i ∈ Finset.range n, (H_B (V i) - F) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh hsum_nonpos
  linarith

/-! ## Section 3: Exact F11 Integer-`m` Threshold Function -/

/-- Dimensionless F11 integer-excursion threshold function `rho^2 / (4 * (rho - 1))`,
    where `rho = r / r_c ∈ (1, 2]`. -/
noncomputable def uStar (rho : ℝ) : ℝ := rho ^ 2 / (4 * (rho - 1))

/-- Normalized F11 equal-visit leading-order net gain `g_m(u, rho)`. -/
noncomputable def gainFn (m u rho : ℝ) : ℝ :=
  if m * rho / (2 * u) < 1 then
    m * (rho - 1) - m ^ 2 * rho ^ 2 / (4 * u)
  else
    u - m

/-- Concave occupation gain function `φ(α) = 2α - α^2`. -/
def phi (α : ℝ) : ℝ := 2 * α - α ^ 2

/-- Exact excess identity: `uStar rho - 1 = (rho - 2)^2 / (4 * (rho - 1))`. -/
theorem uStar_sub_one {rho : ℝ} (h : 1 < rho) :
    uStar rho - 1 = (rho - 2) ^ 2 / (4 * (rho - 1)) := by
  unfold uStar
  have hne : 4 * (rho - 1) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- `uStar rho ≥ 1` for all `rho > 1`. -/
theorem uStar_ge_one {rho : ℝ} (h : 1 < rho) : 1 ≤ uStar rho := by
  have heq := uStar_sub_one h
  have hpos : 0 < 4 * (rho - 1) := by linarith
  have hnn : 0 ≤ (rho - 2) ^ 2 / (4 * (rho - 1)) := div_nonneg (sq_nonneg _) hpos.le
  linarith

/-- `uStar rho > 0` for all `rho > 1`. -/
theorem uStar_pos {rho : ℝ} (h : 1 < rho) : 0 < uStar rho :=
  lt_of_lt_of_le one_pos (uStar_ge_one h)

/-- Minimum uniqueness: for `rho > 1`, `uStar rho = 1 ↔ rho = 2`. -/
theorem uStar_eq_one_iff {rho : ℝ} (h : 1 < rho) :
    uStar rho = 1 ↔ rho = 2 := by
  have heq := uStar_sub_one h
  have hpos : 0 < 4 * (rho - 1) := by linarith
  constructor
  · intro h1
    have hzero : (rho - 2) ^ 2 / (4 * (rho - 1)) = 0 := by linarith
    have hsq : (rho - 2) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hpos)
    have : rho - 2 = 0 := eq_zero_of_pow_eq_zero hsq
    linarith
  · intro h2
    rw [h2]
    norm_num [uStar]

/-- For `rho ∈ (1, 2)`, `uStar rho > 1` strictly. -/
theorem uStar_gt_one_of_lt_two {rho : ℝ} (h1 : 1 < rho) (h2 : rho < 2) :
    1 < uStar rho := by
  have hge := uStar_ge_one h1
  have hne : uStar rho ≠ 1 := fun heq => by
    have := (uStar_eq_one_iff h1).mp heq
    linarith
  exact lt_of_le_of_ne hge hne.symm

/-- Exact algebraic difference factorization for `uStar`. -/
theorem uStar_diff {r₁ r₂ : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) :
    uStar r₁ - uStar r₂ =
      (r₂ - r₁) * (1 - (r₁ - 1) * (r₂ - 1)) / (4 * (r₁ - 1) * (r₂ - 1)) := by
  unfold uStar
  have hne1 : r₁ - 1 ≠ 0 := by linarith
  have hne2 : r₂ - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]
  ring

/-- `uStar` is strictly decreasing on `(1, 2]`. -/
theorem uStar_strictAntiOn : StrictAntiOn uStar (Set.Ioc 1 2) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hdiff := uStar_diff hr₁.1 hr₂.1
  have hnum1 : 0 < r₂ - r₁ := by linarith
  have hnum2 : 0 < 1 - (r₁ - 1) * (r₂ - 1) := by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  have hden : 0 < 4 * (r₁ - 1) * (r₂ - 1) := by nlinarith [hr₁.1, hr₂.1]
  have hpos : 0 < (r₂ - r₁) * (1 - (r₁ - 1) * (r₂ - 1)) / (4 * (r₁ - 1) * (r₂ - 1)) :=
    div_pos (mul_pos hnum1 hnum2) hden
  linarith

/-- Exact Laurent decomposition at `rho = 1 + ε` (`ε ≠ 0`). -/
theorem uStar_decomp {ε : ℝ} (hε : ε ≠ 0) :
    uStar (1 + ε) = 1 / (4 * ε) + 1 / 2 + ε / 4 := by
  unfold uStar
  field_simp [hε]
  ring

/-- Blow-up as `rho → 1⁺`: `uStar rho` is arbitrarily large just above `1`. -/
theorem uStar_blowup (M : ℝ) :
    ∃ δ > 0, ∀ rho : ℝ, 1 < rho → rho < 1 + δ → M < uStar rho := by
  let K : ℝ := max M 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine ⟨1 / (4 * K), by positivity, fun rho h1 h2 => ?_⟩
  have hε : 0 < rho - 1 := by linarith
  have hε_lt : rho - 1 < 1 / (4 * K) := by linarith
  have hlow : 1 / (4 * (rho - 1)) < uStar rho := by
    have hd := uStar_decomp (ε := rho - 1) (ne_of_gt hε)
    have hadd : 1 + (rho - 1) = rho := by ring
    rw [hadd] at hd
    linarith
  have hK_lt : K < 1 / (4 * (rho - 1)) := by
    have hmul : 4 * K * (rho - 1) < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * K)).mp hε_lt
      linarith
    rw [lt_div_iff₀ (by positivity : 0 < 4 * (rho - 1))]
    linarith
  linarith [le_max_left M 1]

/-- Reserve-binding branch positivity equivalence for any `m > 0`, `u > 0`, `rho > 1`. -/
theorem binding_gain_pos_iff {m u rho : ℝ} (hm : 0 < m) (hu : 0 < u) (hrho : 1 < rho) :
    0 < m * (rho - 1) - m ^ 2 * rho ^ 2 / (4 * u) ↔ m * uStar rho < u := by
  unfold uStar
  have h4u : 0 < 4 * u := by positivity
  have h4r : 0 < 4 * (rho - 1) := by linarith
  constructor
  · intro h
    have h1 : m ^ 2 * rho ^ 2 / (4 * u) < m * (rho - 1) := by linarith
    have h2 : m ^ 2 * rho ^ 2 < m * (rho - 1) * (4 * u) := (div_lt_iff₀ h4u).mp h1
    rw [mul_div_assoc', div_lt_iff₀ h4r]
    nlinarith
  · intro h
    rw [mul_div_assoc', div_lt_iff₀ h4r] at h
    have h2 : m ^ 2 * rho ^ 2 < m * (rho - 1) * (4 * u) := by nlinarith
    have h1 : m ^ 2 * rho ^ 2 / (4 * u) < m * (rho - 1) := (div_lt_iff₀ h4u).mpr h2
    linarith

/-- Reserve-binding branch nonnegativity equivalence for any `m > 0`, `u > 0`, `rho > 1`. -/
theorem binding_gain_nonneg_iff {m u rho : ℝ} (hm : 0 < m) (hu : 0 < u) (hrho : 1 < rho) :
    0 ≤ m * (rho - 1) - m ^ 2 * rho ^ 2 / (4 * u) ↔ m * uStar rho ≤ u := by
  unfold uStar
  have h4u : 0 < 4 * u := by positivity
  have h4r : 0 < 4 * (rho - 1) := by linarith
  constructor
  · intro h
    have h1 : m ^ 2 * rho ^ 2 / (4 * u) ≤ m * (rho - 1) := by linarith
    have h2 : m ^ 2 * rho ^ 2 ≤ m * (rho - 1) * (4 * u) := (div_le_iff₀ h4u).mp h1
    rw [mul_div_assoc', div_le_iff₀ h4r]
    nlinarith
  · intro h
    rw [mul_div_assoc', div_le_iff₀ h4r] at h
    have h2 : m ^ 2 * rho ^ 2 ≤ m * (rho - 1) * (4 * u) := by nlinarith
    have h1 : m ^ 2 * rho ^ 2 / (4 * u) ≤ m * (rho - 1) := (div_le_iff₀ h4u).mpr h2
    linarith

/-- Equivalence with the `m ≤ u / uStar rho` form of the threshold. -/
theorem binding_gain_nonneg_iff_m_le {m u rho : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hrho : 1 < rho) :
    0 ≤ m * (rho - 1) - m ^ 2 * rho ^ 2 / (4 * u) ↔ m ≤ u / uStar rho := by
  rw [binding_gain_nonneg_iff hm hu hrho, le_div_iff₀ (uStar_pos hrho)]

/-- Subcritical reserve (`rho ≤ 1`): no positive integer `m` achieves positive gain. -/
theorem f11_subcritical_neg {m : ℕ} {u rho : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hrho : rho ≤ 1) :
    gainFn (m : ℝ) u rho < 0 := by
  unfold gainFn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  split_ifs with hbind
  · have h1 : (m : ℝ) * (rho - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)
    by_cases hrho0 : rho = 0
    · rw [hrho0]
      norm_num
      exact hm
    · have h2 : 0 < (m : ℝ) ^ 2 * rho ^ 2 / (4 * u) := by positivity
      linarith
  · push Not at hbind
    have h2u : 0 < 2 * u := by positivity
    have h1 : 2 * u ≤ (m : ℝ) * rho := by simpa using (le_div_iff₀ h2u).mp hbind
    have h2 : (m : ℝ) * rho ≤ (m : ℝ) := by nlinarith
    linarith

/-- Intermediate reserve (`1 < rho ≤ 2`): for every positive integer `m`,
    `gainFn m u rho > 0 ↔ u > m * uStar rho`. -/
theorem f11_intermediate_m_pos_iff {m : ℕ} {u rho : ℝ}
    (hm : 0 < m) (hu : 0 < u) (h1 : 1 < rho) (h2 : rho ≤ 2) :
    0 < gainFn (m : ℝ) u rho ↔ (m : ℝ) * uStar rho < u := by
  unfold gainFn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2u : 0 < 2 * u := by positivity
  split_ifs with hbind
  · exact binding_gain_pos_iff hm_pos hu h1
  · push Not at hbind
    have hle1 : 2 * u ≤ (m : ℝ) * rho := by simpa using (le_div_iff₀ h2u).mp hbind
    have hle2 : u ≤ (m : ℝ) := by nlinarith
    constructor
    · intro hpos; linarith
    · intro hgt
      have hge1 : 1 ≤ uStar rho := uStar_ge_one h1
      have : (m : ℝ) ≤ (m : ℝ) * uStar rho := by nlinarith
      linarith

/-- **Theorem F11.3 (Case 2, Intermediate reserve `1 < rho ≤ 2`)**:
    there exists `m : ℕ` with `m > 0` and `gainFn m u rho > 0` iff `u > uStar rho`. -/
theorem f11_threshold_iff_intermediate {u rho : ℝ}
    (hu : 0 < u) (h1 : 1 < rho) (h2 : rho ≤ 2) :
    (∃ m : ℕ, 0 < m ∧ 0 < gainFn (m : ℝ) u rho) ↔ uStar rho < u := by
  constructor
  · rintro ⟨m, hm, hgain⟩
    have hgt : (m : ℝ) * uStar rho < u :=
      (f11_intermediate_m_pos_iff hm hu h1 h2).mp hgain
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hpos : 0 < uStar rho := uStar_pos h1
    nlinarith
  · intro hgt
    refine ⟨1, one_pos, ?_⟩
    rw [f11_intermediate_m_pos_iff one_pos hu h1 h2]
    simpa using hgt

/-- Near threshold (`uStar rho < u ≤ 2 * uStar rho`), `m = 1` is the **unique**
    positive integer achieving strictly positive leading-order gain. -/
theorem f11_unique_m_one_near_threshold {u rho : ℝ}
    (hu : 0 < u) (h1 : 1 < rho) (h2 : rho ≤ 2)
    (hgt : uStar rho < u) (hle : u ≤ 2 * uStar rho) :
    0 < gainFn 1 u rho ∧ ∀ m : ℕ, 2 ≤ m → gainFn (m : ℝ) u rho ≤ 0 := by
  constructor
  · have h := (f11_intermediate_m_pos_iff one_pos hu h1 h2).mpr (by simpa using hgt)
    simpa using h
  · intro m hm
    by_contra hpos
    push Not at hpos
    have hm_pos : 0 < m := by omega
    have hmul : (m : ℝ) * uStar rho < u :=
      (f11_intermediate_m_pos_iff hm_pos hu h1 h2).mp hpos
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    have huStar_pos : 0 < uStar rho := uStar_pos h1
    nlinarith

/-- **Theorem F11.3 (Case 3, Unconstraining reserve `rho > 2`)**:
    there exists `m : ℕ` with `m > 0` and `gainFn m u rho > 0` iff `u > 1`. -/
theorem f11_threshold_iff_unconstraining {u rho : ℝ}
    (hu : 0 < u) (hrho : 2 < rho) :
    (∃ m : ℕ, 0 < m ∧ 0 < gainFn (m : ℝ) u rho) ↔ 1 < u := by
  constructor
  · rintro ⟨m, hm, hgain⟩
    unfold gainFn at hgain
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    split_ifs at hgain with hbind
    · have hquad : ∀ α : ℝ, 2 * α - α ^ 2 ≤ 1 := fun α => by nlinarith [sq_nonneg (1 - α)]
      have hα := hquad ((m : ℝ) * rho / (2 * u))
      have hrel :
          (m : ℝ) * (rho - 1) - (m : ℝ) ^ 2 * rho ^ 2 / (4 * u) =
            u * (2 * ((m : ℝ) * rho / (2 * u)) - ((m : ℝ) * rho / (2 * u)) ^ 2) - (m : ℝ) := by
        field_simp [ne_of_gt hu]
        ring
      linarith [mul_le_mul_of_nonneg_left hα hu.le]
    · linarith
  · intro hgt
    refine ⟨1, one_pos, ?_⟩
    unfold gainFn
    have h1 : 1 < rho := by linarith
    split_ifs with hbind
    · rw [Nat.cast_one]
      rw [binding_gain_pos_iff one_pos hu h1]
      rw [one_mul]
      have h2u : 0 < 2 * u := by positivity
      have hrho_lt : rho < 2 * u := by
        have := (div_lt_one h2u).mp (by simpa using hbind)
        linarith
      have hcmp : uStar rho < rho / 2 := by
        unfold uStar
        rw [div_lt_div_iff₀ (by linarith : 0 < 4 * (rho - 1)) two_pos]
        nlinarith
      linarith
    · simpa using sub_pos.mpr hgt

/-- Exact weighted Jensen variance identity for `φ(α) = 2α - α^2` (Theorem G20.1). -/
theorem weighted_jensen_phi_eq {ι : Type*} (s : Finset ι) (u α : ι → ℝ)
    (hU : ∑ i ∈ s, u i ≠ 0) :
    let U := ∑ i ∈ s, u i
    let αbar := (∑ i ∈ s, u i * α i) / U
    ∑ i ∈ s, u i * phi (α i) = U * phi αbar - ∑ i ∈ s, u i * (α i - αbar) ^ 2 := by
  dsimp only
  set U := ∑ i ∈ s, u i
  set αbar := (∑ i ∈ s, u i * α i) / U
  have hsum_α : ∑ i ∈ s, u i * α i = U * αbar := by
    dsimp only [αbar]
    field_simp [hU]
  have hlin : ∀ i, u i * phi (α i) =
      u i * phi αbar + 2 * (1 - αbar) * (u i * α i - αbar * u i) - u i * (α i - αbar) ^ 2 := by
    intro i; unfold phi; ring
  calc
    ∑ i ∈ s, u i * phi (α i)
        = ∑ i ∈ s, (u i * phi αbar + 2 * (1 - αbar) * (u i * α i - αbar * u i)
            - u i * (α i - αbar) ^ 2) := Finset.sum_congr rfl fun i _ => hlin i
    _ = ∑ i ∈ s, u i * phi αbar
          + 2 * (1 - αbar) * ∑ i ∈ s, (u i * α i - αbar * u i)
          - ∑ i ∈ s, u i * (α i - αbar) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = U * phi αbar - ∑ i ∈ s, u i * (α i - αbar) ^ 2 := by
        have hzero : ∑ i ∈ s, (u i * α i - αbar * u i) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_α]
          ring
        rw [hzero, mul_zero, add_zero, ← Finset.sum_mul]

/-- Weighted Jensen inequality for `φ(α) = 2α - α^2` (Theorem G20.1). -/
theorem weighted_jensen_phi_le {ι : Type*} (s : Finset ι) (u α : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hU : 0 < ∑ i ∈ s, u i) :
    let U := ∑ i ∈ s, u i
    let αbar := (∑ i ∈ s, u i * α i) / U
    ∑ i ∈ s, u i * phi (α i) ≤ U * phi αbar := by
  dsimp only
  have h := weighted_jensen_phi_eq s u α (ne_of_gt hU)
  dsimp only at h
  have hvar : 0 ≤ ∑ i ∈ s, u i * (α i - (∑ j ∈ s, u j * α j) / ∑ j ∈ s, u j) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
  linarith

/-! ## Section 4: Concrete Semantic Witnesses -/

/-- Threshold value at `rho = 3/2`: `uStar (3/2) = 9/8` (`1.125`). -/
theorem witness_uStar_three_halves : uStar (3 / 2) = 9 / 8 := by
  unfold uStar; norm_num

/-- Threshold value at `rho = 5/4`: `uStar (5/4) = 25/16` (`1.5625`). -/
theorem witness_uStar_five_quarters : uStar (5 / 4) = 25 / 16 := by
  unfold uStar; norm_num

/-- Threshold value at `rho = 2`: `uStar 2 = 1`. -/
theorem witness_uStar_two : uStar 2 = 1 := by
  unfold uStar; norm_num

/-- Strict ordering across the three benchmark ratios `2 > 3/2 > 5/4`. -/
theorem witness_uStar_strict_order :
    uStar 2 < uStar (3 / 2) ∧ uStar (3 / 2) < uStar (5 / 4) := by
  rw [witness_uStar_two, witness_uStar_three_halves, witness_uStar_five_quarters]
  norm_num

/-- Exact boundary witness at `rho = 3/2`, `u = 9/8`, `m = 1`: gain is identically `0`. -/
theorem witness_boundary_three_halves : gainFn 1 (9 / 8) (3 / 2) = 0 := by
  unfold gainFn; norm_num

/-- Pass witness just above threshold at `rho = 3/2`, `u = 5/4`: `m = 1` succeeds and `m = 2` fails. -/
theorem witness_pass_unique_m_one :
    0 < gainFn 1 (5 / 4) (3 / 2) ∧ gainFn 2 (5 / 4) (3 / 2) < 0 := by
  unfold gainFn; norm_num

/-- Fail witness just below threshold at `rho = 3/2`, `u = 1`: NO positive integer `m` passes. -/
theorem witness_fail_below_threshold :
    ∀ m : ℕ, 0 < m → gainFn (m : ℝ) 1 (3 / 2) ≤ 0 := by
  intro m hm
  by_contra h
  push Not at h
  have hgt : uStar (3 / 2) < 1 :=
    (f11_threshold_iff_intermediate one_pos (by norm_num) (by norm_num)).mp ⟨m, hm, h⟩
  rw [witness_uStar_three_halves] at hgt
  norm_num at hgt

/-- Subcritical boundary failure witness at `rho = 1`: all `m ≥ 1` and all `u > 0` fail. -/
theorem witness_subcritical_one_fails :
    ∀ m : ℕ, 0 < m → ∀ u : ℝ, 0 < u → gainFn (m : ℝ) u 1 < 0 :=
  fun _ hm _ hu => f11_subcritical_neg hm hu (le_refl 1)

/-- Scenario C2 separation witness (`rho = 3/2`, `u = 7/2 ≈ 3.433`):
    `m = 2` yields strictly positive gain `5/14 > 0`, whereas `m = 4` yields `-4/7 < 0`. -/
theorem witness_scenario_c2_m2_vs_m4 :
    gainFn 2 (7 / 2) (3 / 2) = 5 / 14 ∧ gainFn 4 (7 / 2) (3 / 2) = -4 / 7 := by
  unfold gainFn; norm_num

/-- Concrete semantic witness for the discrete zero-cash trap:
    linear `H_B v = v`, `F = 1`, `v_d = 1`, `q v = v - 1`, `c₀ = 1`, `L = 1`, `h = 1/2`. -/
theorem witness_zero_cash_trap_linear {V R : ℕ → ℝ}
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hsupp : ∀ n, R n + (V n - 1) ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (V i - 1)) :
    ∀ n, V n ≤ 1 :=
  zero_cash_trap_no_escape (H_B := fun v => v) (q := fun v => v - 1)
    (c₀ := 1) (L := 1) (h := 1 / 2) (v_d := 1) (F := 1)
    one_pos zero_le_one (by norm_num) hR_nonneg hsupp
    (fun v hv => by linarith) (fun v _ => by linarith) (fun v _ => by linarith)

/-- Concrete `vc_gt_vd` witness on `Φ v = 3 * v` with `F = 1 < 2 = F_c`. -/
theorem witness_vc_gt_vd_linear : (1 / 3 : ℝ) < (2 / 3 : ℝ) :=
  vc_gt_vd (Φ := fun v => 3 * v) (S := Set.univ) (F := 1) (F_c := 2)
    (fun _ _ _ _ h => by linarith) (Set.mem_univ _) (Set.mem_univ _)
    (by norm_num) (by norm_num) (by norm_num)

end F11ZeroCashTrap
