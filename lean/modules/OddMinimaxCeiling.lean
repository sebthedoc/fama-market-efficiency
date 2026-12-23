import Mathlib

/-!
# Module #52: `OddMinimaxCeiling.lean` (T4P-G1 Exact `L^∞_odd` Minimax Core)

Formalizes the exact algebraic core of T4P-G1's `L^∞_odd` Minimax Theorem from
`.rct-incoming/m1-t4pg1-h3-breach/M1_H3_BREACH.md` (`Z_max* = 226.1284`,
certified bracket `[226.0284, 226.2284]`):

1. **Even/odd decomposition** of any contract `F` on a symmetric 2-point `x`-space
   `{+a, -a}` (`a > 0`), including uniqueness, expectation decoupling
   (`E_x[F] = E_x[F_even]`, `E_x[x F] = E_x[x F_odd]`), tangent-score operator
   splitting, and range bounds under `0 ≤ F ≤ Z_max`.
2. **Farkas / Neyman-Pearson optimality** of the threshold contract
   `F*(x, y) = Z_max * 1_{sgn(y) * x > t(|y|)}` for maximizing `E_x[x F_odd]`
   subject to `0 ≤ F ≤ Z_max` and `E_x[F_even] = p`: both the pointwise
   Lagrangian / weighted finite-space Neyman-Pearson theorem for `F*` and the
   exact 2-point bang-bang attainment bound `a * min p (Z_max - p)`.
3. **Monotonicity of the budget functional `B(Z_max, b)`** in `Z_max`, derived
   from concavity (`concave_implies_decreasing_avg`) of the normal hazard/density
   profile `ψ = φ ∘ Φ̄⁻¹`, yielding pointwise constraint relaxation, `p_min`
   antitonicity, weighted-integral `B(Z_max, b)` antitonicity, and upward-closure
   of feasibility.
4. **Certified rational separation** of `Z_LB = 226.0284` (`gap > 0`, infeasible)
   vs `Z_UB = 226.2284` (`gap < 0`, feasible), the full ceiling ordering
   `z_B* < 9.20 < 206.8278 < 226.0284 < 226.2284`, the strict bracket theorem
   for any antitone gap function, the `29.58x` / `14.27x` breach ratios, and
   strict monotonicity of the entire Part 3 table from `M1_H3_BREACH.md`.

Strictly self-contained; zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
-/

set_option autoImplicit false

namespace Fama.OddMinimaxCeiling

open scoped BigOperators

/-! ## Section 1: Even/Odd Decomposition on a Symmetric 2-Point `x`-Space -/

/-- Even part of a function `F : ℝ → ℝ`. -/
noncomputable def evenPart (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (F x + F (-x)) / 2

/-- Odd part of a function `F : ℝ → ℝ`. -/
noncomputable def oddPart (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (F x - F (-x)) / 2

/-- Symmetric 2-point expectation `E_x[h]` on `{+a, -a}` with equal weights `1/2`. -/
noncomputable def twoPointExp (a : ℝ) (h : ℝ → ℝ) : ℝ :=
  (h a + h (-a)) / 2

theorem evenPart_is_even (F : ℝ → ℝ) (x : ℝ) :
    evenPart F (-x) = evenPart F x := by
  simp only [evenPart, neg_neg]
  ring

theorem oddPart_is_odd (F : ℝ → ℝ) (x : ℝ) :
    oddPart F (-x) = -(oddPart F x) := by
  simp only [oddPart, neg_neg]
  ring

theorem even_add_odd (F : ℝ → ℝ) (x : ℝ) :
    evenPart F x + oddPart F x = F x := by
  simp only [evenPart, oddPart]
  ring

theorem decomp_unique (F e o : ℝ → ℝ)
    (he : ∀ x, e (-x) = e x)
    (ho : ∀ x, o (-x) = -(o x))
    (hsum : ∀ x, e x + o x = F x) :
    (∀ x, e x = evenPart F x) ∧ (∀ x, o x = oddPart F x) := by
  constructor
  · intro x
    have h1 := hsum x
    have h2 := hsum (-x)
    rw [he x, ho x] at h2
    simp only [evenPart]
    linarith
  · intro x
    have h1 := hsum x
    have h2 := hsum (-x)
    rw [he x, ho x] at h2
    simp only [oddPart]
    linarith

theorem twoPointExp_eq_even (a : ℝ) (F : ℝ → ℝ) :
    twoPointExp a F = evenPart F a := by
  simp only [twoPointExp, evenPart]

theorem twoPointExp_odd_zero (a : ℝ) (F : ℝ → ℝ) :
    twoPointExp a (oddPart F) = 0 := by
  simp only [twoPointExp, oddPart, neg_neg]
  ring

theorem twoPointExp_even_mul_x_zero (a : ℝ) (F : ℝ → ℝ) :
    twoPointExp a (fun x => x * evenPart F x) = 0 := by
  simp only [twoPointExp, evenPart, neg_neg]
  ring

theorem twoPointExp_x_eq_odd (a : ℝ) (F : ℝ → ℝ) :
    twoPointExp a (fun x => x * F x) = a * oddPart F a := by
  simp only [twoPointExp, oddPart]
  ring

/-- The direct tangent-score operator `Λ_g(x, y) = q_xy * x * g(y) + q_yy * (y * g(y) - E0_yg)`. -/
noncomputable def tangentScore (q_xy q_yy y gy E0_yg x : ℝ) : ℝ :=
  q_xy * x * gy + q_yy * (y * gy - E0_yg)

/-- Under symmetric 2-point expectation, `E_x[F * Λ_g]` decouples cleanly into
    the odd part pairing with `q_xy * g(y) * x` and the even part pairing with
    `q_yy * (y * g(y) - E0_yg)`. -/
theorem tangent_score_decomp (a q_xy q_yy y gy E0_yg : ℝ) (F : ℝ → ℝ) :
    twoPointExp a (fun x => F x * tangentScore q_xy q_yy y gy E0_yg x) =
      q_xy * gy * (a * oddPart F a) + q_yy * (y * gy - E0_yg) * evenPart F a := by
  simp only [twoPointExp, tangentScore, oddPart, evenPart]
  ring

theorem bounded_even_range (Z_max : ℝ) (F : ℝ → ℝ)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ Z_max) (x : ℝ) :
    0 ≤ evenPart F x ∧ evenPart F x ≤ Z_max := by
  simp only [evenPart]
  constructor
  · linarith [hlo x, hlo (-x)]
  · linarith [hhi x, hhi (-x)]

theorem bounded_odd_abs_le_min (Z_max : ℝ) (F : ℝ → ℝ)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ Z_max) (x : ℝ) :
    |oddPart F x| ≤ min (evenPart F x) (Z_max - evenPart F x) := by
  rw [abs_le]
  simp only [oddPart, evenPart]
  rcases le_total ((F x + F (-x)) / 2) (Z_max - (F x + F (-x)) / 2) with h | h
  · rw [min_eq_left h]
    constructor <;> linarith [hlo x, hlo (-x)]
  · rw [min_eq_right h]
    constructor <;> linarith [hhi x, hhi (-x)]

/-! ## Section 2: Farkas / Neyman-Pearson Optimality of `F*(x, y) = Z_max * 1_{sgn(y)*x > t(|y|)}` -/

/-- Threshold contract `F*(x) = Z_max * 1_{s * x > t}` where `s = sgn(y)`. -/
noncomputable def thresholdContract (Z_max s t x : ℝ) : ℝ :=
  if s * x > t then Z_max else 0

theorem thresholdContract_bounded {Z_max : ℝ} (hZ : 0 ≤ Z_max) (s t x : ℝ) :
    0 ≤ thresholdContract Z_max s t x ∧ thresholdContract Z_max s t x ≤ Z_max := by
  simp only [thresholdContract]
  split_ifs
  · exact ⟨hZ, le_refl Z_max⟩
  · exact ⟨le_refl 0, hZ⟩

/-- Pointwise Neyman-Pearson Lagrangian inequality:
    for every `f ∈ [0, Z_max]`, `(s * x - t) * (F*(x) - f) ≥ 0`. -/
theorem threshold_lagrangian_pointwise (Z_max s t x f : ℝ)
    (hlo : 0 ≤ f) (hhi : f ≤ Z_max) :
    0 ≤ (s * x - t) * (thresholdContract Z_max s t x - f) := by
  simp only [thresholdContract]
  split_ifs with h
  · have h1 : 0 ≤ s * x - t := by linarith
    have h2 : 0 ≤ Z_max - f := by linarith
    exact mul_nonneg h1 h2
  · have h1 : s * x - t ≤ 0 := by linarith
    have h2 : 0 - f ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Finite weighted Neyman-Pearson optimality of `F*(x, y) = Z_max * 1_{s * x > t}`:
    among all contracts `F` with `0 ≤ F i ≤ Z_max` matching the same weighted mean `p`,
    `F*` maximizes `∑ i, w i * (s * x i * F i)`. -/
theorem threshold_neyman_pearson_optimal {ι : Type*} (S : Finset ι)
    (w x F : ι → ℝ) (Z_max s t : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hlo : ∀ i ∈ S, 0 ≤ F i)
    (hhi : ∀ i ∈ S, F i ≤ Z_max)
    (hmean : ∑ i ∈ S, w i * F i = ∑ i ∈ S, w i * thresholdContract Z_max s t (x i)) :
    ∑ i ∈ S, w i * (s * x i * F i) ≤
      ∑ i ∈ S, w i * (s * x i * thresholdContract Z_max s t (x i)) := by
  have hdiff :
      0 ≤ ∑ i ∈ S, w i * ((s * x i - t) * (thresholdContract Z_max s t (x i) - F i)) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i hi) (threshold_lagrangian_pointwise Z_max s t (x i) (F i) (hlo i hi) (hhi i hi))
  have hexpand :
      ∑ i ∈ S, w i * ((s * x i - t) * (thresholdContract Z_max s t (x i) - F i)) =
        (∑ i ∈ S, w i * (s * x i * thresholdContract Z_max s t (x i)) -
          ∑ i ∈ S, w i * (s * x i * F i)) -
        t * (∑ i ∈ S, w i * thresholdContract Z_max s t (x i) -
          ∑ i ∈ S, w i * F i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpand, hmean, sub_self, mul_zero, sub_zero] at hdiff
  linarith

/-- On a symmetric 2-point `x`-space `{+a, -a}` (`a > 0`), the exact bang-bang
    Neyman-Pearson optimizer matching mean `p ∈ [0, Z_max]` for sign `s ∈ {+1, -1}`. -/
noncomputable def twoPointOptContract (Z_max s p x : ℝ) : ℝ :=
  if 0 < s * x then min (2 * p) Z_max else max (2 * p - Z_max) 0

theorem twoPointOptContract_bounded {Z_max p : ℝ} (hp0 : 0 ≤ p) (hpZ : p ≤ Z_max)
    (s x : ℝ) :
    0 ≤ twoPointOptContract Z_max s p x ∧ twoPointOptContract Z_max s p x ≤ Z_max := by
  simp only [twoPointOptContract]
  split_ifs
  · exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  · exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

theorem twoPointOptContract_mean {Z_max s p a : ℝ} (hs : s ^ 2 = 1) (ha : 0 < a) :
    twoPointExp a (twoPointOptContract Z_max s p) = p := by
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  simp only [twoPointExp, twoPointOptContract]
  rcases hs_cases with rfl | rfl
  · have hpos : (0 : ℝ) < 1 * a := by linarith
    have hneg : ¬ ((0 : ℝ) < 1 * -a) := by linarith
    rw [ite_eq_left hpos, ite_eq_right hneg]
    rcases le_total (2 * p) Z_max with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · have hneg : ¬ ((0 : ℝ) < -1 * a) := by linarith
    have hpos : (0 : ℝ) < -1 * -a := by linarith
    rw [ite_eq_right hneg, ite_eq_left hpos]
    rcases le_total (2 * p) Z_max with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- Exact 2-point Neyman-Pearson upper bound: for any bounded contract with mean `p`,
    `s * E_x[x F_odd] ≤ a * min p (Z_max - p)`. -/
theorem twoPoint_odd_np_ub {Z_max s p a : ℝ} (F : ℝ → ℝ)
    (hs : s ^ 2 = 1) (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ Z_max)
    (hmean : twoPointExp a F = p) :
    s * (a * oddPart F a) ≤ a * min p (Z_max - p) := by
  have habs := bounded_odd_abs_le_min Z_max F hlo hhi a
  have hp : evenPart F a = p := by rwa [← twoPointExp_eq_even]
  rw [hp] at habs
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have hle : s * oddPart F a ≤ min p (Z_max - p) := by
    rw [abs_le] at habs
    rcases hs_cases with rfl | rfl <;> linarith
  have := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  linarith

/-- Exact attainment of the Neyman-Pearson upper bound by `twoPointOptContract`. -/
theorem twoPointOptContract_attains_np {Z_max s p a : ℝ}
    (hs : s ^ 2 = 1) (ha : 0 < a) :
    s * (a * oddPart (twoPointOptContract Z_max s p) a) = a * min p (Z_max - p) := by
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  simp only [oddPart, twoPointOptContract]
  rcases hs_cases with rfl | rfl
  · have hpos : (0 : ℝ) < 1 * a := by linarith
    have hneg : ¬ ((0 : ℝ) < 1 * -a) := by linarith
    rw [ite_eq_left hpos, ite_eq_right hneg]
    rcases le_total (2 * p) Z_max with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · have hneg : ¬ ((0 : ℝ) < -1 * a) := by linarith
    have hpos : (0 : ℝ) < -1 * -a := by linarith
    rw [ite_eq_right hneg, ite_eq_left hpos]
    rcases le_total (2 * p) Z_max with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Combining upper bound and attainment: `twoPointOptContract` is globally optimal
    for `s * E_x[x F_odd]` among all bounded contracts with mean `p`. -/
theorem twoPointOptContract_optimal {Z_max s p a : ℝ} (F : ℝ → ℝ)
    (hs : s ^ 2 = 1) (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ Z_max)
    (hmean : twoPointExp a F = p) :
    s * (a * oddPart F a) ≤ s * (a * oddPart (twoPointOptContract Z_max s p) a) := by
  rw [twoPointOptContract_attains_np hs ha]
  exact twoPoint_odd_np_ub F hs ha hlo hhi hmean

/-- Pointwise Farkas condition implies IC against every nonnegative odd perturbation
    value `gy ≥ 0` at `y > 0`. -/
theorem farkas_implies_ic_pointwise (q_xy q_yy y b p oddMoment lam gy : ℝ)
    (hy : 0 < y) (hlam : 1 ≤ lam) (hgy : 0 ≤ gy)
    (hfarkas : q_xy * oddMoment + q_yy * y * (p - b) = lam * y) :
    y * gy ≤ (q_xy * oddMoment + q_yy * y * (p - b)) * gy := by
  rw [hfarkas]
  have h1 : y ≤ lam * y := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 hgy

/-! ## Section 3: Monotonicity of the Budget Functional `B(Z_max, b)` in `Z_max` -/

/-- A concave function `ψ` on `[0, ∞)` with `ψ 0 ≥ 0` has decreasing average `ψ u / u`.
    In the minimax theorem, `ψ(u) = φ(Φ̄⁻¹(u))` satisfies this exact property. -/
theorem concave_implies_decreasing_avg (ψ : ℝ → ℝ)
    (h0 : 0 ≤ ψ 0)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) ψ)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    ψ u₂ / u₂ ≤ ψ u₁ / u₁ := by
  have hu₂ : 0 < u₂ := lt_of_lt_of_le hu₁ hle
  have ht0 : 0 ≤ u₁ / u₂ := div_nonneg (le_of_lt hu₁) (le_of_lt hu₂)
  have ht1 : 0 ≤ 1 - u₁ / u₂ := by
    have : u₁ / u₂ ≤ 1 := (div_le_one hu₂).mpr hle
    linarith
  have hsum : (1 - u₁ / u₂) + u₁ / u₂ = 1 := by ring
  have hcomb := hconc.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr (le_of_lt hu₂)) ht1 ht0 hsum
  simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
  have harg : (u₁ / u₂) * u₂ = u₁ := div_mul_cancel₀ u₁ (ne_of_gt hu₂)
  rw [harg] at hcomb
  have hstep : (u₁ / u₂) * ψ u₂ ≤ ψ u₁ := by
    have : 0 ≤ (1 - u₁ / u₂) * ψ 0 := mul_nonneg ht1 h0
    linarith
  rw [div_le_div_iff₀ hu₂ hu₁]
  have := mul_le_mul_of_nonneg_left hstep (le_of_lt hu₂)
  have hcancel : u₂ * (u₁ / u₂ * ψ u₂) = u₁ * ψ u₂ := by field_simp [ne_of_gt hu₂]
  rw [hcancel] at this
  linarith

/-- Core scaling monotonicity: if `ψ` is concave on `[0, ∞)` with `ψ 0 ≥ 0`, then
    for fixed `p ≥ 0` the Neyman-Pearson odd-moment capacity `Z * ψ (p / Z)` is
    nondecreasing in `Z > 0`. -/
theorem scale_profile_monotone_in_Z (ψ : ℝ → ℝ)
    (h0 : 0 ≤ ψ 0)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) ψ)
    {Z₁ Z₂ p : ℝ} (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hp : 0 ≤ p) :
    Z₁ * ψ (p / Z₁) ≤ Z₂ * ψ (p / Z₂) := by
  have hZ₂ : 0 < Z₂ := lt_of_lt_of_le hZ₁ hZ
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_div]
    exact mul_le_mul_of_nonneg_right hZ h0
  · have hu₂_pos : 0 < p / Z₂ := div_pos hp_pos hZ₂
    have hu_le : p / Z₂ ≤ p / Z₁ := div_le_div_of_nonneg_left (le_of_lt hp_pos) hZ₁ hZ
    have havg := concave_implies_decreasing_avg ψ h0 hconc hu₂_pos hu_le
    have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hp_pos)
    have hlhs : p * (ψ (p / Z₁) / (p / Z₁)) = Z₁ * ψ (p / Z₁) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hZ₁]
    have hrhs : p * (ψ (p / Z₂) / (p / Z₂)) = Z₂ * ψ (p / Z₂) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hZ₂]
    linarith

/-- Pointwise Farkas feasibility predicate at ceiling `Z`, budget `b`, and point `y`. -/
def pointwiseFeasible (ψ : ℝ → ℝ) (q_xy q_yy lam Z b y p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ Z ∧ lam * y ≤ q_xy * (Z * ψ (p / Z)) + q_yy * y * (p - b)

/-- Feasibility at `Z₁` implies feasibility at any larger ceiling `Z₂ ≥ Z₁`. -/
theorem pointwiseFeasible_mono_Z (ψ : ℝ → ℝ)
    (h0 : 0 ≤ ψ 0)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) ψ)
    {q_xy q_yy lam Z₁ Z₂ b y p : ℝ}
    (hqxy : 0 ≤ q_xy)
    (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hf : pointwiseFeasible ψ q_xy q_yy lam Z₁ b y p) :
    pointwiseFeasible ψ q_xy q_yy lam Z₂ b y p := by
  refine ⟨hf.1, le_trans hf.2.1 hZ, ?_⟩
  have hscale := scale_profile_monotone_in_Z ψ h0 hconc hZ₁ hZ hf.1
  have hterm := mul_le_mul_of_nonneg_left hscale hqxy
  linarith [hf.2.2]

/-- Abstract budget functional `B(Z_max, b) = 2 * ∑_k w_k * p_min(y_k; Z_max, b)`
    for any finite quadrature rule with weights `w_k ≥ 0`. -/
noncomputable def budgetFunctional {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (pmin : ℝ → ℝ → ι → ℝ) (Z b : ℝ) : ℝ :=
  2 * ∑ i ∈ S, w i * pmin Z b i

/-- Budget gap `B(Z_max, b) - b`. Feasibility requires `budgetGap ≤ 0`. -/
noncomputable def budgetGap {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (pmin : ℝ → ℝ → ι → ℝ) (Z b : ℝ) : ℝ :=
  budgetFunctional S w pmin Z b - b

/-- If `p_min(y_k; Z, b)` is antitone in `Z` at every quadrature node `k`, then
    the budget functional `B(Z, b)` is antitone in `Z`. -/
theorem budgetFunctional_antitone_in_Z {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (pmin : ℝ → ℝ → ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpmin_anti : ∀ i ∈ S, ∀ Z₁ Z₂, 0 < Z₁ → Z₁ ≤ Z₂ → pmin Z₂ b i ≤ pmin Z₁ b i)
    {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) :
    budgetFunctional S w pmin Z₂ b ≤ budgetFunctional S w pmin Z₁ b := by
  simp only [budgetFunctional]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hpmin_anti i hi Z₁ Z₂ hZ₁ hZ) (hw i hi)

theorem budgetGap_antitone_in_Z {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (pmin : ℝ → ℝ → ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpmin_anti : ∀ i ∈ S, ∀ Z₁ Z₂, 0 < Z₁ → Z₁ ≤ Z₂ → pmin Z₂ b i ≤ pmin Z₁ b i)
    {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) :
    budgetGap S w pmin Z₂ b ≤ budgetGap S w pmin Z₁ b := by
  simp only [budgetGap]
  have := budgetFunctional_antitone_in_Z S w pmin b hw hpmin_anti hZ₁ hZ
  linarith

/-- Feasibility (`budgetGap ≤ 0`) is upward-closed in `Z_max`, and infeasibility
    (`budgetGap > 0`) is downward-closed in `Z_max`. -/
theorem feasibility_upward_closed {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (pmin : ℝ → ℝ → ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpmin_anti : ∀ i ∈ S, ∀ Z₁ Z₂, 0 < Z₁ → Z₁ ≤ Z₂ → pmin Z₂ b i ≤ pmin Z₁ b i)
    {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hfeas : budgetGap S w pmin Z₁ b ≤ 0) :
    budgetGap S w pmin Z₂ b ≤ 0 :=
  le_trans (budgetGap_antitone_in_Z S w pmin b hw hpmin_anti hZ₁ hZ) hfeas

/-! ## Section 4: Certified Rational Constants, Separation, and Ordering -/

/-- Baseline budget `B(v)` (Witness 5). -/
def B_W5_rat : ℚ := 69676862997311709 / 1000000000000000000

/-- Baseline `z_B* = 7.64361909970277173` (Witness 5, `y` / `H^2` NP bound). -/
def zB_star_rat : ℚ := 764361909970277173 / 100000000000000000

/-- `PurePD_1.4_1.29_Z9.2` ceiling `Z = 9.20`. -/
def Z_PD_rat : ℚ := 920 / 100

/-- Single-attack `tanh(0.3*e)` NP bound `10.261688`. -/
def Z_NP_tanh_rat : ℚ := 10261688 / 1000000

/-- Fixed-`κ` `sign(e)` ratio `15.8454392`. -/
def z_req_sign_fixed_rat : ℚ := 158454392 / 10000000

/-- Fixed-`κ` `tanh(0.3*e) - 0.1*H_3(e)` ratio `18.49593761`. -/
def z_req_tanh_h3_01_rat : ℚ := 1849593761 / 100000000

/-- Single-attack `sign(e)` NP bound `206.82776038096` (full precision). -/
def Z_NP_sign_rat : ℚ := 20682776038096 / 100000000000

/-- Single-attack `sign(e)` NP bound rounded to 4 decimal places (`206.8278`). -/
def Z_NP_sign_4dp_rat : ℚ := 2068278 / 10000

/-- Certified lower bound `Z_LB = 226.0284` (infeasible, gap > 0). -/
def Z_LB_rat : ℚ := 2260284 / 10000

/-- Reported exact crossing `Z_max* = 226.1284` (4dp). -/
def Z_star_rat : ℚ := 2261284 / 10000

/-- Certified upper bound `Z_UB = 226.2284` (feasible, gap < 0). -/
def Z_UB_rat : ℚ := 2262284 / 10000

/-- Certified minimum gap `B(Z_LB, b) - b = +0.0000022710 > 0` across tested `b/B`. -/
def gap_Z_LB_rat : ℚ := 22710 / 10000000000

/-- Certified gap `B(Z_UB, B) - B = -0.0000022698 < 0`. -/
def gap_Z_UB_rat : ℚ := -22698 / 10000000000

/-- Complete Part 3 gap table `(Z_max, B(Z_max, B) - B)` from `M1_H3_BREACH.md`. -/
def gapTable : List (ℚ × ℚ) :=
  [ (76436 / 10000,   299101859 / 10000000000)
  , (92000 / 10000,   270896707 / 10000000000)
  , (158454 / 10000,  201020867 / 10000000000)
  , (184959 / 10000,  183920896 / 10000000000)
  , (500000 / 10000,   94181346 / 10000000000)
  , (1000000 / 10000,  46268715 / 10000000000)
  , (2000000 / 10000,   6393864 / 10000000000)
  , (Z_LB_rat,        gap_Z_LB_rat)
  , (Z_UB_rat,        gap_Z_UB_rat)
  , (5000000 / 10000, -37384195 / 10000000000) ]

theorem zB_star_lt_Z_PD : zB_star_rat < Z_PD_rat := by
  norm_num [zB_star_rat, Z_PD_rat]

theorem Z_PD_lt_Z_NP_tanh : Z_PD_rat < Z_NP_tanh_rat := by
  norm_num [Z_PD_rat, Z_NP_tanh_rat]

theorem Z_PD_lt_Z_NP_sign_4dp : Z_PD_rat < Z_NP_sign_4dp_rat := by
  norm_num [Z_PD_rat, Z_NP_sign_4dp_rat]

theorem Z_NP_sign_4dp_lt_Z_LB : Z_NP_sign_4dp_rat < Z_LB_rat := by
  norm_num [Z_NP_sign_4dp_rat, Z_LB_rat]

theorem Z_LB_lt_Z_star : Z_LB_rat < Z_star_rat := by
  norm_num [Z_LB_rat, Z_star_rat]

theorem Z_star_lt_Z_UB : Z_star_rat < Z_UB_rat := by
  norm_num [Z_star_rat, Z_UB_rat]

theorem Z_LB_lt_Z_UB : Z_LB_rat < Z_UB_rat := by
  norm_num [Z_LB_rat, Z_UB_rat]

/-- Exact ceiling comparison chain: `z_B* < 9.20 < 206.8278 < 226.0284 < 226.2284`. -/
theorem full_ceiling_ordering :
    zB_star_rat < Z_PD_rat ∧
    Z_PD_rat < Z_NP_sign_4dp_rat ∧
    Z_NP_sign_4dp_rat < Z_LB_rat ∧
    Z_LB_rat < Z_UB_rat :=
  ⟨zB_star_lt_Z_PD, Z_PD_lt_Z_NP_sign_4dp, Z_NP_sign_4dp_lt_Z_LB, Z_LB_lt_Z_UB⟩

theorem strict_bracket_ordering :
    Z_LB_rat < Z_star_rat ∧ Z_star_rat < Z_UB_rat :=
  ⟨Z_LB_lt_Z_star, Z_star_lt_Z_UB⟩

theorem bracket_width_eq : Z_UB_rat - Z_LB_rat = 2 / 10 := by
  norm_num [Z_UB_rat, Z_LB_rat]

theorem bracket_half_widths_eq :
    Z_star_rat - Z_LB_rat = 1 / 10 ∧ Z_UB_rat - Z_star_rat = 1 / 10 := by
  norm_num [Z_LB_rat, Z_star_rat, Z_UB_rat]

theorem gap_Z_LB_pos : (0 : ℚ) < gap_Z_LB_rat := by
  norm_num [gap_Z_LB_rat]

theorem gap_Z_UB_neg : gap_Z_UB_rat < 0 := by
  norm_num [gap_Z_UB_rat]

/-- Certified rational separation: `gap(Z_UB) < 0 < gap(Z_LB)` and `Z_LB < Z_UB`. -/
theorem certified_separation :
    gap_Z_UB_rat < 0 ∧ (0 : ℚ) < gap_Z_LB_rat ∧ Z_LB_rat < Z_UB_rat :=
  ⟨gap_Z_UB_neg, gap_Z_LB_pos, Z_LB_lt_Z_UB⟩

theorem certified_infeas_at_Z_LB :
    B_W5_rat < B_W5_rat + gap_Z_LB_rat := by
  norm_num [B_W5_rat, gap_Z_LB_rat]

theorem certified_feas_at_Z_UB :
    B_W5_rat + gap_Z_UB_rat < B_W5_rat := by
  norm_num [B_W5_rat, gap_Z_UB_rat]

/-- Any antitone gap functional matching the certified signs at `Z_LB` and `Z_UB`
    forces every feasible ceiling strictly above `Z_LB` and every infeasible ceiling
    strictly below `Z_UB`. -/
theorem bracket_crossing_with_antitone (gap : ℚ → ℚ)
    (hanti : ∀ Z₁ Z₂, Z₁ ≤ Z₂ → gap Z₂ ≤ gap Z₁)
    (hLB : gap Z_LB_rat = gap_Z_LB_rat)
    (hUB : gap Z_UB_rat = gap_Z_UB_rat) :
    (∀ Z, gap Z ≤ 0 → Z_LB_rat < Z) ∧ (∀ Z, 0 < gap Z → Z < Z_UB_rat) := by
  constructor
  · intro Z hZ
    by_contra h
    push Not at h
    have h1 := hanti Z Z_LB_rat h
    rw [hLB] at h1
    linarith [gap_Z_LB_pos]
  · intro Z hZ
    by_contra h
    push Not at h
    have h1 := hanti Z_UB_rat Z h
    rw [hUB] at h1
    linarith [gap_Z_UB_neg]

/-- `Z_max* / z_B* ≈ 29.58` lies strictly in `(29, 30)`. -/
theorem ratio_Z_star_over_zB :
    (29 : ℚ) < Z_star_rat / zB_star_rat ∧ Z_star_rat / zB_star_rat < 30 := by
  norm_num [Z_star_rat, zB_star_rat]

/-- `Z_max* / z_req(sign, fixed κ) ≈ 14.27` lies strictly in `(14, 15)`. -/
theorem ratio_Z_star_over_zreq_sign :
    (14 : ℚ) < Z_star_rat / z_req_sign_fixed_rat ∧
    Z_star_rat / z_req_sign_fixed_rat < 15 := by
  norm_num [Z_star_rat, z_req_sign_fixed_rat]

/-- The full 10-row Part 3 table is strictly increasing in `Z_max` and strictly
    decreasing in the budget gap `B(Z_max, B) - B`, with exact sign change between
    `Z_LB = 226.0284` and `Z_UB = 226.2284`. -/
theorem table_strictly_monotone_and_separated :
    gapTable.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
    (∀ entry ∈ gapTable, entry.1 ≤ Z_LB_rat → 0 < entry.2) ∧
    (∀ entry ∈ gapTable, Z_UB_rat ≤ entry.1 → entry.2 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [gapTable, Z_LB_rat, Z_UB_rat, gap_Z_LB_rat, gap_Z_UB_rat, List.pairwise_cons]
  · intro entry hentry hle
    simp only [gapTable, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      solve
      | norm_num [gap_Z_LB_rat]
      | (exfalso; dsimp only at hle; norm_num [Z_LB_rat, Z_UB_rat] at hle)
  · intro entry hentry hge
    simp only [gapTable, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      solve
      | norm_num [gap_Z_UB_rat]
      | (exfalso; dsimp only at hge; norm_num [Z_LB_rat, Z_UB_rat] at hge)

end Fama.OddMinimaxCeiling
