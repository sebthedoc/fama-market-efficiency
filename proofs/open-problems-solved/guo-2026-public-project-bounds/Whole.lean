import Mathlib

/-!
# Tightness of Lemma 4.2 and polynomial improvement of Lemma 4.6 (Guo 2026)

Self-contained Lean 4 formalization answering Remark 6.2 of Mingyu Guo,
*"Asymptotically Optimal Public Project Redistribution without Bounded Precision:
A Complex-Analytic Proof"*, `arXiv:2610.10995v1 [cs.GT]` (7 October 2026):

> "The allowance b_{n,m} = 1/H_m + 4m 2^m / n has two terms, one from each of
> the two lemmas. ... Improving the replacement cost from m 2^m to a polynomial
> in m would allow m of order a power of n and improve the rate to 1/log n ...
> We do not know whether either bound is tight for this construction."

This file combines both halves unconditionally with no external hypotheses:
1. **`lemma46_polynomial_bound`** (Lemma 4.6 is **not** tight): for every
   `n ≥ 3`, every `θ : Fin n → ℝ` with `∀ i, 0 ≤ θ i`, and every `m ≥ 1`,
   `|Φ(θ) - g_m| ≤ 2 m² s / n²`, improving `4 m 2^m s / n²` to `2 m² s / n²`.
2. **`lemma42_tight_mult` / `lemma42_tight_harmonic`** (Lemma 4.2 **is** tight
   up to a constant factor): for every `m ≥ 2` and every `n ≥ 3` divisible by
   `2^k` (`k = ⌈log₂ m⌉`), there exists `θ ∈ [0, 1]^n` with `total θ = 1` and
     `|errE θ m (total θ)| ≥ 2 / (3 π² k) · (s / n) ≥ 1 / (3 π²) · (s / (n H_m))`.
   The best constant in Lemma 4.2 is **not** settled.
3. **`lemma42_rate_lower`** (unconditional consequence, not part of the printed
   question): combining (1) and (2), for every `K ≥ 36` with `n = 2^K` and
   `m = 2^(K/3)` there exists `θ ∈ [0, 1]^n` with `total θ = 1` and
   `|G(s) - Φ(θ)| ≥ 1 / (3 π² K n)`.
-/

noncomputable section

namespace Guo2026Whole

open Set MeasureTheory Real Finset BigOperators Filter Topology

/-- Helper: integrability of a finite sum (avoids Mathlib lemma-name drift). -/
private lemma my_integrable_sum {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact sum_insert ha
    rw [this]; exact h1.add h2

/-- Helper: integral of a finite sum (avoids Mathlib lemma-name drift). -/
private lemma my_integral_sum {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      my_integrable_sum (fun i hi => hf i (mem_insert_of_mem hi))
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact sum_insert ha
    rw [hfun, integral_add h1 h2, sum_insert ha, ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- Helper: continuity of a finite sum. -/
private lemma my_continuous_sum {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact sum_insert ha
    rw [this]; exact h1.add h2

/-- Shortfall function `G(t) = max (1 - t) 0`. -/
def G (t : ℝ) : ℝ := max (1 - t) 0

/-- Total report `s = ∑ i, θ i`. -/
def total {n : ℕ} (θ : Fin n → ℝ) : ℝ := ∑ i : Fin n, θ i

/-- Leave-one-out total `s_{-i} = s - θ i`. -/
def totalDrop {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : ℝ := total θ - θ i

/-- Full-list fill-in operator `(A f)(t) = (1/n) ∑ j, f(t + θ j)`. -/
def opA {n : ℕ} (θ : Fin n → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, f (t + θ j)

/-- Full-list trade operator `(T f)(t) = (1/n²) ∑ j, ∑ l, f(t - θ j + θ l)`. -/
def opT {n : ℕ} (θ : Fin n → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, f (t - θ j + θ l)

/-- Leave-one-out fill-in operator `A_{-i}`. -/
def opADrop {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ univ.erase i, f (t + θ j)

/-- Leave-one-out trade operator `T_{-i}`. -/
def opTDrop {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, f (t - θ j + θ l)

/-- Error operator `E_k = (I - T)^k G`. -/
def errE {n : ℕ} (θ : Fin n → ℝ) : ℕ → ℝ → ℝ
  | 0, t => G t
  | k + 1, t => errE θ k t - opT θ (errE θ k) t

/-- Leave-one-out error operator `E_{k,-i} = (I - T_{-i})^k G`. -/
def errEDrop {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : ℕ → ℝ → ℝ
  | 0, t => G t
  | k + 1, t => errEDrop θ i k t - opTDrop θ i (errEDrop θ i k) t

/-- Cumulative error-corrected function `F_m = ∑_{k=0}^{m-1} E_k`. -/
def cumF {n : ℕ} (θ : Fin n → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range m, errE θ k t

/-- Leave-one-out cumulative function `F_{m,-i} = ∑_{k=0}^{m-1} E_{k,-i}`. -/
def cumFDrop {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range m, errEDrop θ i k t

/-- Aggregate full-list estimate `g_m = (T F_m)(s)`. -/
def gVal {n : ℕ} (θ : Fin n → ℝ) (m : ℕ) : ℝ :=
  opT θ (cumF θ m) (total θ)

/-- Agent `i`'s admissible estimate `φ(θ_{-i}) = (A_{-i} F_{m,-i})(s_{-i})`. -/
def phiAgent {n : ℕ} (θ : Fin n → ℝ) (m : ℕ) (i : Fin n) : ℝ :=
  opADrop θ i (cumFDrop θ i m) (totalDrop θ i)

/-- Aggregate admissible estimate `Φ(θ) = (1/n) ∑ i, φ(θ_{-i})`. -/
def Phi {n : ℕ} (θ : Fin n → ℝ) (m : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, phiAgent θ m i

/-! ### Symbols `u(ω)` and `v_i(ω)` -/

/-- Full-list symbol `u(ω) = (1/n²) ∑_{j,l} (1 - cos(ω(θ_j - θ_l)))`. -/
def symU {n : ℕ} (θ : Fin n → ℝ) (ω : ℝ) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, (1 - cos (ω * (θ j - θ l)))

/-- Leave-one-out symbol `v_i(ω) = (1/(n-1)²) ∑_{j,l ≠ i} (1 - cos(ω(θ_j - θ_l)))`. -/
def symV {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (ω : ℝ) : ℝ :=
  (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ *
    ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l)))

/-- Generic finite-set version of `u(ω)`. -/
def symSet {α : Type*} (S : Finset α) (x : α → ℝ) (ω : ℝ) : ℝ :=
  ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (x j - x l)))

lemma symSet_nonneg {α : Type*} (S : Finset α) (x : α → ℝ) (ω : ℝ) :
    0 ≤ symSet S x ω := by
  unfold symSet
  apply mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
  apply sum_nonneg; intro j _
  apply sum_nonneg; intro l _
  linarith [cos_le_one (ω * (x j - x l))]

lemma symSet_le_one {α : Type*} (S : Finset α) (x : α → ℝ) (ω : ℝ) :
    symSet S x ω ≤ 1 := by
  by_cases hS : S.card = 0
  · simp [symSet, hS]
  · have hpos : 0 < (S.card : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))
    unfold symSet
    have hsum : ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) =
        (∑ j ∈ S, cos (ω * x j)) ^ 2 + (∑ j ∈ S, sin (ω * x j)) ^ 2 := by
      have expand : ∀ j l, cos (ω * (x j - x l)) =
          cos (ω * x j) * cos (ω * x l) + sin (ω * x j) * sin (ω * x l) := by
        intro j l; rw [mul_sub, cos_sub]
      simp_rw [expand, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
    have hcos_nn : 0 ≤ ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) := by
      rw [hsum]; positivity
    have hsplit : ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (x j - x l))) =
        (S.card : ℝ) ^ 2 - ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) := by
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hsplit]
    have : ((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) ^ 2 - ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l))) =
        1 - ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) := by
      field_simp [ne_of_gt hpos]
    rw [this]
    have : 0 ≤ ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) :=
      mul_nonneg (inv_nonneg.mpr hpos.le) hcos_nn
    linarith

lemma symU_eq_symSet {n : ℕ} (θ : Fin n → ℝ) (ω : ℝ) :
    symU θ ω = symSet univ θ ω := by
  simp [symU, symSet]

lemma symV_eq_symSet {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (ω : ℝ) :
    symV θ i ω = symSet (univ.erase i) θ ω := by
  simp [symV, symSet, card_erase_of_mem (mem_univ i)]

lemma symU_nonneg {n : ℕ} (θ : Fin n → ℝ) (ω : ℝ) : 0 ≤ symU θ ω := by
  rw [symU_eq_symSet]; exact symSet_nonneg _ _ _

lemma symU_le_one {n : ℕ} (θ : Fin n → ℝ) (ω : ℝ) : symU θ ω ≤ 1 := by
  rw [symU_eq_symSet]; exact symSet_le_one _ _ _

lemma symV_nonneg {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (ω : ℝ) : 0 ≤ symV θ i ω := by
  rw [symV_eq_symSet]; exact symSet_nonneg _ _ _

lemma symV_le_one {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) (ω : ℝ) : symV θ i ω ≤ 1 := by
  rw [symV_eq_symSet]; exact symSet_le_one _ _ _

/-! ### Elementary inequality `|a^k - b^k| ≤ k |a - b|` on `[0, 1]` -/

lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b|
  | 0 => by simp
  | k + 1 => by
    have ih := abs_pow_sub_pow_le ha0 ha1 hb0 hb1 k
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [hsplit]
    calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
        ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ = a * |a ^ k - b ^ k| + |a - b| * b ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 k)]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * 1 := by
          apply add_le_add
          · exact mul_le_mul ha1 ih (abs_nonneg _) (by norm_num)
          · exact mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (abs_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-! ### Classical integral `(1/π) ∫_0^∞ (1 - cos(ω x)) / ω² dω = |x| / 2` -/

/-- Elementary bound `1 - y^2 / 2 ≤ cos y` for all `y : ℝ`. -/
lemma one_sub_sq_div_two_le_cos (y : ℝ) : 1 - y ^ 2 / 2 ≤ cos y := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ cos t := by
    intro t ht
    have hmono : MonotoneOn (fun x : ℝ => cos x - (1 - x ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact (differentiable_cos.sub (differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro x hx
        rw [interior_Ici] at hx
        have hd : HasDerivAt (fun u : ℝ => cos u - (1 - u ^ 2 / 2)) (-sin x + x) x := by
          have h1 := Real.hasDerivAt_cos x
          have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-x) x := by
            have := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
            convert this using 1; ring
          convert h1.sub h2 using 1; ring
        rw [hd.deriv]
        linarith [Real.sin_le hx.le]
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
    simp at this
    linarith
  rcases le_total 0 y with h | h
  · exact hnonneg y h
  · have := hnonneg (-y) (by linarith)
    simpa [cos_neg] using this

/-- Integrability of `ω ↦ (1 - cos(ω x)) / ω²` on `(0, ∞)`. -/
lemma integrableOn_one_sub_cos_div_sq (x : ℝ) :
    IntegrableOn (fun ω : ℝ => (1 - cos (ω * x)) / ω ^ 2) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun ω : ℝ => (1 - cos (ω * x)) / ω ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_const.sub (continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn.div
      (continuous_pow 2).continuousOn (fun ω (hω : ω ∈ Ioi (0 : ℝ)) =>
        ne_of_gt (sq_pos_of_pos hω))).aestronglyMeasurable measurableSet_Ioi
  have h1 : IntegrableOn (fun ω : ℝ => (1 - cos (ω * x)) / ω ^ 2) (Set.Ioc 0 1) volume := by
    refine (integrableOn_const (C := x ^ 2 / 2) (hs := by simp)).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
    have hnn : 0 ≤ 1 - cos (ω * x) := by linarith [cos_le_one (ω * x)]
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg ω)), div_le_iff₀ (sq_pos_of_pos hω.1)]
    have hcos := one_sub_sq_div_two_le_cos (ω * x)
    linarith
  have h2 : IntegrableOn (fun ω : ℝ => (1 - cos (ω * x)) / ω ^ 2) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
      |>.const_mul 2).mono' (hmeas.mono_set (Ioi_subset_Ioi (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    have hω1 : 1 < ω := hω
    have hω0 : 0 < ω := by linarith
    have hnn : 0 ≤ 1 - cos (ω * x) := by linarith [cos_le_one (ω * x)]
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg ω))]
    have htop : 1 - cos (ω * x) ≤ 2 := by linarith [neg_one_le_cos (ω * x)]
    calc (1 - cos (ω * x)) / ω ^ 2 ≤ 2 / ω ^ 2 := div_le_div_of_nonneg_right htop (sq_nonneg ω)
      _ = 2 * ω ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hω0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have hunion : Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hunion]
  exact h1.union h2

set_option maxHeartbeats 800000 in
/-- Key value at `x = 1`: `∫_0^∞ (1 - cos ω) / ω² dω = π / 2`, proved via the
Laplace regularizer `f(ε) = ∫_0^∞ e^{-εω} (1 - cos ω) / ω² dω`. -/
lemma integral_one_sub_cos_div_sq_one :
    ∫ ω in Ioi (0 : ℝ), (1 - cos ω) / ω ^ 2 = π / 2 := by
  let f : ℝ → ℝ := fun ε => ∫ ω in Ioi (0 : ℝ), exp (-ε * ω) * ((1 - cos ω) / ω ^ 2)
  let g : ℝ → ℝ := fun ε => -∫ ω in Ioi (0 : ℝ), exp (-ε * ω) * ((1 - cos ω) / ω)
  let h : ℝ → ℝ := fun ε => ∫ ω in Ioi (0 : ℝ), exp (-ε * ω) * (1 - cos ω)
  have hbase : IntegrableOn (fun ω : ℝ => (1 - cos ω) / ω ^ 2) (Ioi 0) volume := by
    simpa using integrableOn_one_sub_cos_div_sq 1
  -- Auxiliary integrability of ω ↦ exp(-δ*ω) * (1 - cos ω) / ω^p for δ > 0, p ∈ {0, 1, 2}.
  have hint_exp : ∀ δ : ℝ, 0 < δ → IntegrableOn (fun ω : ℝ => exp (-δ * ω)) (Ioi 0) volume :=
    fun δ hδ => integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_h : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun ω : ℝ => exp (-ε * ω) * (1 - cos ω)) (Ioi 0) volume := by
    intro ε hε
    refine ((hint_exp ε hε).const_mul 2).mono' ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub continuous_cos)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      have hnn : 0 ≤ 1 - cos ω := by linarith [cos_le_one ω]
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnn)]
      have htop : 1 - cos ω ≤ 2 := by linarith [neg_one_le_cos ω]
      nlinarith [exp_pos (-ε * ω)]
  have hint_g : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun ω : ℝ => exp (-ε * ω) * ((1 - cos ω) / ω)) (Ioi 0) volume := by
    intro ε hε
    refine ((hint_exp ε hε).const_mul 2).mono' ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuous_const.sub continuous_cos).continuousOn.div continuous_id.continuousOn
          (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt hω))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      have hω0 : 0 < ω := hω
      have hnn : 0 ≤ 1 - cos ω := by linarith [cos_le_one ω]
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (div_nonneg hnn hω0.le))]
      have hbd : (1 - cos ω) / ω ≤ 2 := by
        rw [div_le_iff₀ hω0]
        by_cases h1 : ω ≤ 1
        · have := one_sub_sq_div_two_le_cos ω; nlinarith
        · linarith [neg_one_le_cos ω]
      nlinarith [exp_pos (-ε * ω)]
  -- Closed form of h(ε) = 1/ε - ε/(ε² + 1).
  have hh_eq : ∀ ε : ℝ, 0 < ε → h ε = 1 / ε - ε / (ε ^ 2 + 1) := by
    intro ε hε
    dsimp only [h]
    let H : ℝ → ℝ := fun ω => -exp (-ε * ω) / ε - exp (-ε * ω) * (sin ω - ε * cos ω) / (ε ^ 2 + 1)
    have hderiv : ∀ ω ∈ Ioi (0 : ℝ), HasDerivAt H (exp (-ε * ω) * (1 - cos ω)) ω := by
      intro ω _
      have he : HasDerivAt (fun x : ℝ => exp (-ε * x)) (-ε * exp (-ε * ω)) ω := by
        simpa [mul_comm] using ((hasDerivAt_id ω).const_mul (-ε)).exp
      have hs : HasDerivAt (fun x : ℝ => sin x - ε * cos x) (cos ω + ε * sin ω) ω := by
        convert (Real.hasDerivAt_sin ω).sub ((Real.hasDerivAt_cos ω).const_mul ε) using 1; ring
      have h1 : HasDerivAt (fun x : ℝ => -exp (-ε * x) / ε) (exp (-ε * ω)) ω := by
        convert (he.neg).div_const ε using 1; field_simp [ne_of_gt hε]
      have h2 : HasDerivAt (fun x : ℝ => exp (-ε * x) * (sin x - ε * cos x) / (ε ^ 2 + 1))
          (exp (-ε * ω) * cos ω) ω := by
        convert (he.mul hs).div_const (ε ^ 2 + 1) using 1
        have hden : ε ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      convert h1.sub h2 using 1; ring
    have hlim_top : Tendsto H atTop (nhds 0) := by
      have hexp0 : Tendsto (fun ω : ℝ => exp (-ε * ω)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have h1 : Tendsto (fun ω : ℝ => -exp (-ε * ω) / ε) atTop (nhds 0) := by
        simpa using hexp0.neg.div_const ε
      have h2 : Tendsto (fun ω : ℝ => exp (-ε * ω) * (sin ω - ε * cos ω) / (ε ^ 2 + 1)) atTop (nhds 0) := by
        have hbd : ∀ ω : ℝ, ‖exp (-ε * ω) * (sin ω - ε * cos ω) / (ε ^ 2 + 1)‖ ≤
            (1 + ε) / (ε ^ 2 + 1) * exp (-ε * ω) := by
          intro ω
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
              abs_of_pos (by positivity : 0 < ε ^ 2 + 1)]
          have htri : |sin ω - ε * cos ω| ≤ 1 + ε := by
            calc |sin ω - ε * cos ω| ≤ |sin ω| + |ε * cos ω| := abs_sub _ _
              _ = |sin ω| + ε * |cos ω| := by rw [abs_mul, abs_of_pos hε]
              _ ≤ 1 + ε * 1 := add_le_add (abs_sin_le_one ω) (mul_le_mul_of_nonneg_left (abs_cos_le_one ω) hε.le)
              _ = 1 + ε := by ring
          calc exp (-ε * ω) * |sin ω - ε * cos ω| / (ε ^ 2 + 1)
              ≤ exp (-ε * ω) * (1 + ε) / (ε ^ 2 + 1) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (exp_pos _).le) (by positivity)
            _ = (1 + ε) / (ε ^ 2 + 1) * exp (-ε * ω) := by ring
        exact squeeze_zero_norm hbd (by simpa using hexp0.const_mul ((1 + ε) / (ε ^ 2 + 1)))
      simpa [H] using h1.sub h2
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto
      (by
        have hcont : Continuous H := by
          dsimp only [H]
          exact ((continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const ε).sub
            (((continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (continuous_sin.sub (continuous_const.mul continuous_cos))).div_const _)
        exact hcont.continuousWithinAt)
      hderiv (hint_h ε hε) hlim_top
    rw [hval]; dsimp only [H]; simp [sin_zero, cos_zero]; field_simp [ne_of_gt hε]; ring
  -- Helper: (1 - cos ω) / ω ≤ 2 for ω > 0.
  have hbound_g : ∀ ω : ℝ, 0 < ω → (1 - cos ω) / ω ≤ 2 := by
    intro ω hω0
    rw [div_le_iff₀ hω0]
    by_cases h1 : ω ≤ 1
    · have := one_sub_sq_div_two_le_cos ω; nlinarith
    · linarith [neg_one_le_cos ω]
  -- Derivative f' = g on (0, ∞).
  have hfg : ∀ ε : ℝ, 0 < ε → HasDerivAt f (g ε) ε := by
    intro ε hε
    have hmem : Ioi (ε / 2) ∈ nhds ε := isOpen_Ioi.mem_nhds (show ε / 2 < ε by linarith)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun x ω => exp (-x * ω) * ((1 - cos ω) / ω ^ 2))
      (F' := fun x ω => -exp (-x * ω) * ((1 - cos ω) / ω))
      (x₀ := ε)
      (s := Ioi (ε / 2))
      (bound := fun ω => 2 * exp (-(ε / 2) * ω))
      hmem
      (by filter_upwards [hmem] with x _
          exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((continuous_const.sub continuous_cos).continuousOn.div (continuous_pow 2).continuousOn
              (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt (sq_pos_of_pos hω)))).aestronglyMeasurable measurableSet_Ioi)
      (by refine hbase.mono' ?_ ?_
          · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              ((continuous_const.sub continuous_cos).continuousOn.div (continuous_pow 2).continuousOn
                (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt (sq_pos_of_pos hω)))).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
            have hω0 : 0 < ω := hω
            have hnn : 0 ≤ (1 - cos ω) / ω ^ 2 := div_nonneg (by linarith [cos_le_one ω]) (sq_nonneg ω)
            rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnn)]
            have he1 : exp (-ε * ω) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hε, hω0])
            exact mul_le_of_le_one_left hnn he1)
      (by exact ((continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul
            ((continuous_const.sub continuous_cos).continuousOn.div continuous_id.continuousOn
              (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt hω))).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω x hx
          have hx' : ε / 2 < x := hx
          have hω0 : 0 < ω := hω
          have hnn : 0 ≤ (1 - cos ω) / ω := div_nonneg (by linarith [cos_le_one ω]) hω0.le
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _), abs_of_nonneg hnn]
          have he : exp (-x * ω) ≤ exp (-(ε / 2) * ω) := exp_le_exp.mpr (by nlinarith)
          have hb := hbound_g ω hω0
          calc exp (-x * ω) * ((1 - cos ω) / ω)
              ≤ exp (-(ε / 2) * ω) * 2 := mul_le_mul he hb hnn (exp_pos _).le
            _ = 2 * exp (-(ε / 2) * ω) := by ring)
      ((hint_exp (ε / 2) (by linarith)).const_mul 2)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω x _
          have hω0 : 0 < ω := hω
          have he : HasDerivAt (fun u : ℝ => exp (-u * ω)) (-ω * exp (-x * ω)) x := by
            simpa [mul_comm] using ((hasDerivAt_id x).neg.mul_const ω).exp
          convert he.mul_const ((1 - cos ω) / ω ^ 2) using 1
          field_simp [ne_of_gt hω0])
    have hEq_f : (fun n : ℝ => ∫ a in Ioi (0 : ℝ), exp (-n * a) * ((1 - cos a) / a ^ 2)) = f := rfl
    have hEq_g : ∫ a in Ioi (0 : ℝ), -exp (-ε * a) * ((1 - cos a) / a) = g ε := by
      dsimp only [g]
      have : (fun a : ℝ => -exp (-ε * a) * ((1 - cos a) / a)) =
          fun a : ℝ => -(exp (-ε * a) * ((1 - cos a) / a)) := by funext a; ring
      rw [this, integral_neg]
    have h2 := hres.2
    rw [hEq_f, hEq_g] at h2
    exact h2
  -- Derivative g' = h on (0, ∞).
  have hgh : ∀ ε : ℝ, 0 < ε → HasDerivAt g (h ε) ε := by
    intro ε hε
    have hmem : Ioi (ε / 2) ∈ nhds ε := isOpen_Ioi.mem_nhds (show ε / 2 < ε by linarith)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x ω => -exp (-x * ω) * ((1 - cos ω) / ω))
      (F' := fun x ω => exp (-x * ω) * (1 - cos ω))
      (bound := fun ω => 2 * exp (-(ε / 2) * ω))
      hmem
      (by filter_upwards [hmem] with x _
          exact ((continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul
            ((continuous_const.sub continuous_cos).continuousOn.div continuous_id.continuousOn
              (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt hω))).aestronglyMeasurable measurableSet_Ioi)
      (by have := (hint_g ε hε).neg
          refine this.congr ?_
          filter_upwards with ω; dsimp only [Pi.neg_apply]; ring)
      (by exact ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.sub continuous_cos)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω x hx
          have hx' : ε / 2 < x := hx
          have hω0 : 0 < ω := hω
          have hnn : 0 ≤ 1 - cos ω := by linarith [cos_le_one ω]
          rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnn)]
          have he : exp (-x * ω) ≤ exp (-(ε / 2) * ω) := exp_le_exp.mpr (by nlinarith)
          have htop : 1 - cos ω ≤ 2 := by linarith [neg_one_le_cos ω]
          calc exp (-x * ω) * (1 - cos ω)
              ≤ exp (-(ε / 2) * ω) * 2 := mul_le_mul he htop hnn (exp_pos _).le
            _ = 2 * exp (-(ε / 2) * ω) := by ring)
      ((hint_exp (ε / 2) (by linarith)).const_mul 2)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω x _
          have hω0 : 0 < ω := hω
          have he : HasDerivAt (fun u : ℝ => -exp (-u * ω)) (ω * exp (-x * ω)) x := by
            have h1 : HasDerivAt (fun u : ℝ => -u * ω) (-ω) x := by
              simpa using (hasDerivAt_id x).neg.mul_const ω
            have h2 := (h1.exp).neg
            convert h2 using 1; ring
          convert he.mul_const ((1 - cos ω) / ω) using 1
          field_simp [ne_of_gt hω0])
    have h2 := hres.2
    have hEq_f : (fun n : ℝ => ∫ a in Ioi (0 : ℝ), -exp (-n * a) * ((1 - cos a) / a)) = g := by
      funext x; dsimp only [g]
      have : (fun a : ℝ => -exp (-x * a) * ((1 - cos a) / a)) =
          fun a : ℝ => -(exp (-x * a) * ((1 - cos a) / a)) := by funext a; ring
      rw [this, integral_neg]
    have hEq_h : ∫ a in Ioi (0 : ℝ), exp (-ε * a) * (1 - cos a) = h ε := rfl
    rw [hEq_f, hEq_h] at h2
    exact h2
  -- Closed form of g(ε) = Real.log ε - Real.log (ε² + 1) / 2.
  let G0 : ℝ → ℝ := fun ε => Real.log ε - Real.log (ε ^ 2 + 1) / 2
  have hg_eq : ∀ ε : ℝ, 0 < ε → g ε = G0 ε := by
    have hconst : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun ε => g ε - G0 ε) 0 x := by
      intro x hx
      have hx0 : 0 < x := hx
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const 1
      have h3 : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + 1) / 2)
          ((2 * x / (x ^ 2 + 1)) / 2) x :=
        (h1.log (by positivity)).div_const 2
      have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
      have hdG0 : HasDerivAt G0 (1 / x - x / (x ^ 2 + 1)) x := by
        convert hlog.sub h3 using 1; field_simp [ne_of_gt hx0]
      have hd := (hgh x hx0).sub hdG0
      rw [hh_eq x hx0, sub_self] at hd
      exact hd
    have heq_const : ∀ x y : ℝ, 0 < x → 0 < y → g x - G0 x = g y - G0 y := by
      intro x y hx hy
      have hdiff : DifferentiableOn ℝ (fun ε => g ε - G0 ε) (Ioi 0) :=
        fun z hz => (hconst z hz).differentiableAt.differentiableWithinAt
      have hcont : ContinuousOn (fun ε => g ε - G0 ε) (Ioi 0) := hdiff.continuousOn
      have hmono : MonotoneOn (fun ε => g ε - G0 ε) (Ioi 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont (by rwa [interior_Ioi])
          (fun z hz => by rw [interior_Ioi] at hz; rw [(hconst z hz).deriv])
      have hanti : AntitoneOn (fun ε => g ε - G0 ε) (Ioi 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont (by rwa [interior_Ioi])
          (fun z hz => by rw [interior_Ioi] at hz; rw [(hconst z hz).deriv])
      rcases le_total x y with h | h
      · exact le_antisymm (hmono hx hy h) (hanti hx hy h)
      · exact le_antisymm (hanti hy hx h) (hmono hy hx h)
    have hg_top : Tendsto g atTop (nhds 0) := by
      have hbd : ∀ ε : ℝ, 1 ≤ ε → ‖g ε‖ ≤ 2 / ε := by
        intro ε hε
        have hε0 : 0 < ε := by linarith
        dsimp only [g]; rw [Real.norm_eq_abs, abs_neg]
        calc |∫ ω in Ioi (0 : ℝ), exp (-ε * ω) * ((1 - cos ω) / ω)|
            ≤ ∫ ω in Ioi (0 : ℝ), |exp (-ε * ω) * ((1 - cos ω) / ω)| := abs_integral_le_integral_abs
          _ ≤ ∫ ω in Ioi (0 : ℝ), 2 * exp (-ε * ω) := by
              apply integral_mono_of_nonneg
              · filter_upwards with ω; exact abs_nonneg _
              · exact (hint_exp ε hε0).const_mul 2
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
                have hω0 : 0 < ω := hω
                rw [abs_of_nonneg (mul_nonneg (exp_pos _).le
                  (div_nonneg (by linarith [cos_le_one ω]) hω0.le))]
                have := hbound_g ω hω0; nlinarith [exp_pos (-ε * ω)]
          _ = 2 / ε := by
              rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ε < 0) 0]
              simp; field_simp [ne_of_gt hε0]
      exact squeeze_zero_norm' (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ε hε; exact hbd ε hε)
        (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    have hG0_top : Tendsto G0 atTop (nhds 0) := by
      have heq : ∀ ε : ℝ, 0 < ε → G0 ε = -Real.log (1 + 1 / ε ^ 2) / 2 := by
        intro ε hε
        dsimp only [G0]
        have h1 : (ε ^ 2 + 1) / ε ^ 2 = 1 + 1 / ε ^ 2 := by field_simp [ne_of_gt hε]
        have hlog : Real.log (1 + 1 / ε ^ 2) = Real.log (ε ^ 2 + 1) - 2 * Real.log ε := by
          rw [← h1, Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
        linarith
      have ht : Tendsto (fun ε : ℝ => 1 + 1 / ε ^ 2) atTop (nhds 1) := by
        have hsq : Tendsto (fun ε : ℝ => ε ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hinv : Tendsto (fun ε : ℝ => 1 / ε ^ 2) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsq
        simpa using tendsto_const_nhds.add hinv
      have hlog0 : Tendsto (fun ε : ℝ => -Real.log (1 + 1 / ε ^ 2) / 2) atTop (nhds 0) := by
        have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht
        simpa [Real.log_one] using this.neg.div_const 2
      exact hlog0.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε; exact (heq ε hε).symm)
    have hdiff_top : Tendsto (fun ε => g ε - G0 ε) atTop (nhds 0) := by
      simpa using hg_top.sub hG0_top
    intro ε hε
    have hc0 : g ε - G0 ε = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy; exact heq_const ε y hε hy)) hdiff_top
    linarith
  -- Closed form of f(ε) = π/2 + ε * G0 ε - arctan ε.
  let F0 : ℝ → ℝ := fun ε => π / 2 + ε * G0 ε - Real.arctan ε
  have hf_eq : ∀ ε : ℝ, 0 < ε → f ε = F0 ε := by
    have hconst : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun ε => f ε - F0 ε) 0 x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hdF0 : HasDerivAt F0 (G0 x) x := by
        have hG0d : HasDerivAt G0 (1 / x - x / (x ^ 2 + 1)) x := by
          have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
          have h2 : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * x) x := by
            simpa using (hasDerivAt_pow 2 x).add_const 1
          have h3 : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + 1) / 2)
              ((2 * x / (x ^ 2 + 1)) / 2) x :=
            (h2.log (by positivity)).div_const 2
          convert h1.sub h3 using 1; field_simp [ne_of_gt hx0]
        have harc := Real.hasDerivAt_arctan x
        have hden : x ^ 2 + 1 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun ε : ℝ => π / 2 + ε * G0 ε - Real.arctan ε)
            (0 + (1 * G0 x + x * (1 / x - x / (x ^ 2 + 1))) - 1 / (1 + x ^ 2)) x :=
          ((hasDerivAt_const x (π / 2)).add ((hasDerivAt_id x).mul hG0d)).sub harc
        convert h1 using 1
        field_simp [ne_of_gt hx0, hden]; ring
      have hd := (hfg x hx0).sub hdF0
      rw [hg_eq x hx0, sub_self] at hd
      exact hd
    have heq_const : ∀ x y : ℝ, 0 < x → 0 < y → f x - F0 x = f y - F0 y := by
      intro x y hx hy
      have hdiff : DifferentiableOn ℝ (fun ε => f ε - F0 ε) (Ioi 0) :=
        fun z hz => (hconst z hz).differentiableAt.differentiableWithinAt
      have hcont : ContinuousOn (fun ε => f ε - F0 ε) (Ioi 0) := hdiff.continuousOn
      have hmono : MonotoneOn (fun ε => f ε - F0 ε) (Ioi 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont (by rwa [interior_Ioi])
          (fun z hz => by rw [interior_Ioi] at hz; rw [(hconst z hz).deriv])
      have hanti : AntitoneOn (fun ε => f ε - F0 ε) (Ioi 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont (by rwa [interior_Ioi])
          (fun z hz => by rw [interior_Ioi] at hz; rw [(hconst z hz).deriv])
      rcases le_total x y with h | h
      · exact le_antisymm (hmono hx hy h) (hanti hx hy h)
      · exact le_antisymm (hanti hy hx h) (hmono hy hx h)
    have hf_top : Tendsto f atTop (nhds 0) := by
      have hbd : ∀ ε : ℝ, 1 ≤ ε → ‖f ε‖ ≤ 1 / (2 * ε) := by
        intro ε hε
        have hε0 : 0 < ε := by linarith
        dsimp only [f]; rw [Real.norm_eq_abs]
        calc |∫ ω in Ioi (0 : ℝ), exp (-ε * ω) * ((1 - cos ω) / ω ^ 2)|
            ≤ ∫ ω in Ioi (0 : ℝ), |exp (-ε * ω) * ((1 - cos ω) / ω ^ 2)| := abs_integral_le_integral_abs
          _ ≤ ∫ ω in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-ε * ω) := by
              apply integral_mono_of_nonneg
              · filter_upwards with ω; exact abs_nonneg _
              · exact (hint_exp ε hε0).const_mul (1 / 2)
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
                have hω0 : 0 < ω := hω
                have hnn : 0 ≤ (1 - cos ω) / ω ^ 2 := div_nonneg (by linarith [cos_le_one ω]) (sq_nonneg ω)
                rw [abs_of_nonneg (mul_nonneg (exp_pos _).le hnn)]
                have hbd2 : (1 - cos ω) / ω ^ 2 ≤ 1 / 2 := by
                  rw [div_le_iff₀ (sq_pos_of_pos hω0)]
                  linarith [one_sub_sq_div_two_le_cos ω]
                nlinarith [exp_pos (-ε * ω)]
          _ = 1 / (2 * ε) := by
              rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ε < 0) 0]
              simp; field_simp [ne_of_gt hε0]
      exact squeeze_zero_norm' (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ε hε; exact hbd ε hε)
        (by
          have h2e : Tendsto (fun ε : ℝ => 2 * ε) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
          exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2e)
    have hF0_top : Tendsto F0 atTop (nhds 0) := by
      have heG0_top : Tendsto (fun ε : ℝ => ε * G0 ε) atTop (nhds 0) := by
        have hbd : ∀ ε : ℝ, 0 < ε → ‖ε * G0 ε‖ ≤ 1 / (2 * ε) := by
          intro ε hε
          have hG0_eq : G0 ε = -Real.log (1 + 1 / ε ^ 2) / 2 := by
            dsimp only [G0]
            have h1 : (ε ^ 2 + 1) / ε ^ 2 = 1 + 1 / ε ^ 2 := by field_simp [ne_of_gt hε]
            have hlog : Real.log (1 + 1 / ε ^ 2) = Real.log (ε ^ 2 + 1) - 2 * Real.log ε := by
              rw [← h1, Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
            linarith
          rw [hG0_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hε, abs_div, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog_nn : 0 ≤ Real.log (1 + 1 / ε ^ 2) :=
            Real.log_nonneg (by linarith [div_nonneg (zero_le_one' ℝ) (sq_nonneg ε)])
          rw [abs_of_nonneg hlog_nn]
          have hlog_le : Real.log (1 + 1 / ε ^ 2) ≤ 1 / ε ^ 2 := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ε ^ 2)]
          calc ε * (Real.log (1 + 1 / ε ^ 2) / 2)
              ≤ ε * ((1 / ε ^ 2) / 2) := by
                apply mul_le_mul_of_nonneg_left (by linarith) hε.le
            _ = 1 / (2 * ε) := by field_simp [ne_of_gt hε]
        exact squeeze_zero_norm' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε; exact hbd ε hε)
          (by
            have h2e : Tendsto (fun ε : ℝ => 2 * ε) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
            exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2e)
      have harc_top : Tendsto Real.arctan atTop (nhds (π / 2)) :=
        Real.tendsto_arctan_atTop.mono_right (by exact nhdsWithin_le_nhds)
      have hres := ((tendsto_const_nhds (x := π / 2)).add heG0_top).sub harc_top
      simpa [F0] using hres
    have hdiff_top : Tendsto (fun ε => f ε - F0 ε) atTop (nhds 0) := by
      simpa using hf_top.sub hF0_top
    intro ε hε
    have hc0 : f ε - F0 ε = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy; exact heq_const ε y hε hy)) hdiff_top
    linarith
  -- Let ε ↓ 0 by dominated convergence on f(ε) and continuity on F0(ε).
  have hf_zero : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (∫ ω in Ioi (0 : ℝ), (1 - cos ω) / ω ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (1 - cos ω) / ω ^ 2) ?_ ?_ hbase ?_
    · filter_upwards with ε
      exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuous_const.sub continuous_cos).continuousOn.div (continuous_pow 2).continuousOn
          (fun ω (hω : ω ∈ Ioi (0 : ℝ)) => ne_of_gt (sq_pos_of_pos hω)))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      have hnn : 0 ≤ (1 - cos ω) / ω ^ 2 := div_nonneg (by linarith [cos_le_one ω]) (sq_nonneg ω)
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnn)]
      have he1 : exp (-ε * ω) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hε.out, hω.out])
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      have ht : Tendsto (fun ε : ℝ => exp (-ε * ω)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        have hc : Continuous (fun ε : ℝ => exp (-ε * ω)) :=
          continuous_exp.comp (continuous_id.neg.mul continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ht.mul_const ((1 - cos ω) / ω ^ 2)
  have hF0_zero : Tendsto F0 (nhdsWithin 0 (Ioi 0)) (nhds (π / 2)) := by
    have hmul_zero : Tendsto (fun ε : ℝ => ε * G0 ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε * Real.log ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using Real.continuous_mul_log.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => ε * (Real.log (ε ^ 2 + 1) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun ε : ℝ => ε * (Real.log (ε ^ 2 + 1) / 2)) :=
          continuous_id.mul (((continuous_pow 2 |>.add continuous_const).log (fun x => by
            have : 0 < x ^ 2 + 1 := by positivity
            exact ne_of_gt this)).div_const 2)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [G0, mul_sub] using h1.sub h2
    have harc_zero : Tendsto Real.arctan (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa [Real.arctan_zero] using (Real.continuous_arctan.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [F0] using (tendsto_const_nhds.add hmul_zero).sub harc_zero
  exact tendsto_nhds_unique hf_zero
    (hF0_zero.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hf_eq ε hε).symm))

/-- Key classical integral identity: `(1/π) ∫_0^∞ (1 - cos(ω x)) / ω² dω = |x| / 2`. -/
lemma integral_one_sub_cos_div_sq (x : ℝ) :
    π⁻¹ * ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * x)) / ω ^ 2 = |x| / 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have habs : 0 < |x| := abs_pos.mpr hx
    have hcos_abs : ∀ ω : ℝ, cos (ω * x) = cos (ω * |x|) := by
      intro ω
      rcases lt_or_gt_of_ne hx with h | h
      · rw [abs_of_neg h, mul_neg, cos_neg]
      · rw [abs_of_pos h]
    have hsubst : ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * x)) / ω ^ 2 =
        |x| * ∫ u in Ioi (0 : ℝ), (1 - cos u) / u ^ 2 := by
      have h1 : ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * x)) / ω ^ 2 =
          ∫ ω in Ioi (0 : ℝ), |x| ^ 2 * ((1 - cos (|x| * ω)) / (|x| * ω) ^ 2) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
        have hω0 : 0 < ω := hω
        rw [hcos_abs ω, mul_comm ω |x|]
        field_simp [ne_of_gt habs, ne_of_gt hω0]
      rw [h1, integral_const_mul]
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => (1 - cos u) / u ^ 2) 0 habs
      simp only [mul_zero, smul_eq_mul] at hsc
      rw [hsc]; field_simp [ne_of_gt habs]
    rw [hsubst, integral_one_sub_cos_div_sq_one]
    field_simp [ne_of_gt Real.pi_pos]

/-! ### Generic finite-set trade operator and its Fourier representation -/

def opTSet {α : Type*} (S : Finset α) (x : α → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, f (t - x j + x l)

def errESet {α : Type*} (S : Finset α) (x : α → ℝ) : ℕ → ℝ → ℝ
  | 0, t => G t
  | k + 1, t => errESet S x k t - opTSet S x (errESet S x k) t

lemma integrableOn_symSet_div_sq {α : Type*} (S : Finset α) (x : α → ℝ) :
    IntegrableOn (fun ω : ℝ => symSet S x ω / ω ^ 2) (Ioi 0) volume := by
  have heq : (fun ω : ℝ => symSet S x ω / ω ^ 2) =
      fun ω : ℝ => ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (x j - x l))) / ω ^ 2 := by
    funext ω; unfold symSet
    rw [mul_div_assoc, sum_div]
    congr 1; refine sum_congr rfl (fun j _ => by rw [sum_div])
  rw [heq]
  refine Integrable.const_mul ?_ _
  exact my_integrable_sum (fun j _ => my_integrable_sum (fun l _ =>
    integrableOn_one_sub_cos_div_sq (x j - x l)))

lemma integral_symSet_div_sq {α : Type*} (S : Finset α) (x : α → ℝ) :
    π⁻¹ * ∫ ω in Ioi (0 : ℝ), symSet S x ω / ω ^ 2 =
      ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, |x j - x l| / 2 := by
  have heq : (fun ω : ℝ => symSet S x ω / ω ^ 2) =
      fun ω : ℝ => ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (x j - x l))) / ω ^ 2 := by
    funext ω; unfold symSet
    rw [mul_div_assoc, sum_div]
    congr 1; refine sum_congr rfl (fun j _ => by rw [sum_div])
  rw [heq, integral_const_mul]
  rw [my_integral_sum (fun j _ => my_integrable_sum (fun l _ =>
    integrableOn_one_sub_cos_div_sq (x j - x l)))]
  simp_rw [my_integral_sum (fun l _ => integrableOn_one_sub_cos_div_sq _)]
  rw [← mul_assoc, mul_comm π⁻¹, mul_assoc, mul_sum]
  congr 1; refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum]; refine sum_congr rfl (fun l _ => integral_one_sub_cos_div_sq (x j - x l))

lemma symSet_cos_avg {α : Type*} (S : Finset α) (x : α → ℝ) (hS : S.Nonempty) (ω a : ℝ) :
    ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, cos (ω * (a + x j - x l)) =
      cos (ω * a) * (1 - symSet S x ω) := by
  have hpos : (S.card : ℝ) ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (Nat.cast_pos.mpr hS.card_pos))
  have htrig : ∀ j l, cos (ω * (a + x j - x l)) =
      cos (ω * a) * cos (ω * (x j - x l)) - sin (ω * a) * sin (ω * (x j - x l)) := by
    intro j l
    have : ω * (a + x j - x l) = ω * a + ω * (x j - x l) := by ring
    rw [this, cos_add]
  simp_rw [htrig, sum_sub_distrib, ← mul_sum]
  have hsin_zero : ∑ j ∈ S, ∑ l ∈ S, sin (ω * (x j - x l)) = 0 := by
    have hneg : ∑ j ∈ S, ∑ l ∈ S, sin (ω * (x j - x l)) =
        -(∑ j ∈ S, ∑ l ∈ S, sin (ω * (x j - x l))) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      congr 1; ext l
      rw [← sum_neg_distrib]
      congr 1; ext j
      have : ω * (x j - x l) = -(ω * (x l - x j)) := by ring
      rw [this, sin_neg]
    linarith
  rw [hsin_zero, mul_zero, sub_zero]
  have hcos_eq : ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) =
      1 - symSet S x ω := by
    unfold symSet
    have hsplit : ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (x j - x l))) =
        (S.card : ℝ) ^ 2 - ∑ j ∈ S, ∑ l ∈ S, cos (ω * (x j - x l)) := by
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hsplit]
    field_simp [hpos]
    ring
  rw [← mul_assoc, mul_comm ((S.card : ℝ) ^ 2)⁻¹, mul_assoc, hcos_eq]

lemma integrableOn_symSet_pow_cos {α : Type*} (S : Finset α) (x : α → ℝ)
    (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    IntegrableOn (fun ω : ℝ => symSet S x ω ^ k * cos (ω * (1 - t)) / ω ^ 2) (Ioi 0) volume := by
  refine (integrableOn_symSet_div_sq S x).mono' ?_ ?_
  · have hcont : Continuous (fun ω : ℝ => symSet S x ω ^ k * cos (ω * (1 - t))) := by
      unfold symSet
      refine (Continuous.pow ?_ k).mul (continuous_cos.comp (continuous_id.mul continuous_const))
      apply continuous_const.mul
      exact my_continuous_sum (fun j _ =>
        my_continuous_sum (fun l _ =>
          continuous_const.sub (continuous_cos.comp (continuous_id.mul continuous_const))))
    exact (hcont.continuousOn.div (continuous_pow 2).continuousOn
      (fun ω hω => by have : (0 : ℝ) < ω := hω; positivity)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ω)]
    have hu0 := symSet_nonneg S x ω
    have hu1 := symSet_le_one S x ω
    have hpow : symSet S x ω ^ k ≤ symSet S x ω := by
      simpa using pow_le_pow_of_le_one hu0 hu1 hk
    have hnum : |symSet S x ω ^ k| * |cos (ω * (1 - t))| ≤ symSet S x ω := by
      rw [abs_of_nonneg (pow_nonneg hu0 k)]
      calc symSet S x ω ^ k * |cos (ω * (1 - t))|
          ≤ symSet S x ω ^ k * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg hu0 k)
        _ = symSet S x ω ^ k := mul_one _
        _ ≤ symSet S x ω := hpow
    exact div_le_div_of_nonneg_right hnum (sq_nonneg ω)

/-- Fourier representation of `(I - T_S)^k G` for all `k ≥ 1`. -/
lemma errESet_fourier {α : Type*} (S : Finset α) (x : α → ℝ) (hS : S.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ,
      errESet S x k t =
        -(π⁻¹ * ∫ ω in Ioi (0 : ℝ), symSet S x ω ^ k * cos (ω * (1 - t)) / ω ^ 2)
  | 0, hk, _ => by omega
  | 1, _, t => by
    have hpos : (S.card : ℝ) ^ 2 ≠ 0 :=
      ne_of_gt (sq_pos_of_pos (Nat.cast_pos.mpr hS.card_pos))
    change G t - opTSet S x G t = _
    have hG_eq : ∀ y : ℝ, G y = (1 - y) / 2 + |1 - y| / 2 := by
      intro y; unfold G
      rcases le_total 0 (1 - y) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have hlin : opTSet S x (fun y => (1 - y) / 2) t = (1 - t) / 2 := by
      unfold opTSet
      have hsum : ∑ j ∈ S, ∑ l ∈ S, (1 - (t - x j + x l)) / 2 =
          (S.card : ℝ) ^ 2 * ((1 - t) / 2) := by
        have hdiff : ∑ j ∈ S, ∑ l ∈ S, (x j - x l) = 0 := by
          simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          rw [← mul_sum]; ring
        have : ∀ j l, (1 - (t - x j + x l)) / 2 = (1 - t) / 2 + (x j - x l) / 2 := by
          intro j l; ring
        simp_rw [this, sum_add_distrib, ← sum_div, hdiff, zero_div, add_zero,
          sum_const, nsmul_eq_mul]
        ring
      rw [hsum]; field_simp [hpos]
    have hdiff : G t - opTSet S x G t =
        |1 - t| / 2 - ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, |1 - (t - x j + x l)| / 2 := by
      rw [hG_eq t]
      have : opTSet S x G t = (1 - t) / 2 +
          ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, |1 - (t - x j + x l)| / 2 := by
        rw [← hlin]; unfold opTSet
        simp_rw [hG_eq, sum_add_distrib, mul_add]
      rw [this]; ring
    rw [hdiff, ← integral_one_sub_cos_div_sq (1 - t)]
    simp_rw [← integral_one_sub_cos_div_sq, ← mul_sum]
    have hpull : ∀ j ∈ S,
        ∑ l ∈ S, ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * (1 - (t - x j + x l)))) / ω ^ 2 =
        ∫ ω in Ioi (0 : ℝ), ∑ l ∈ S, (1 - cos (ω * (1 - (t - x j + x l)))) / ω ^ 2 :=
      fun j _ => (my_integral_sum (fun l _ => integrableOn_one_sub_cos_div_sq _)).symm
    have hpull2 :
        ∑ j ∈ S, ∑ l ∈ S, ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * (1 - (t - x j + x l)))) / ω ^ 2 =
        ∫ ω in Ioi (0 : ℝ), ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (1 - (t - x j + x l)))) / ω ^ 2 := by
      rw [sum_congr rfl hpull]
      exact (my_integral_sum (fun j _ =>
        my_integrable_sum (fun l _ => integrableOn_one_sub_cos_div_sq _))).symm
    rw [hpull2, ← mul_assoc, mul_comm ((S.card : ℝ) ^ 2)⁻¹, mul_assoc]
    rw [← integral_const_mul ((S.card : ℝ) ^ 2)⁻¹]
    rw [← mul_sub, ← integral_sub (integrableOn_one_sub_cos_div_sq (1 - t))
      ((my_integrable_sum (fun j _ =>
        my_integrable_sum (fun l _ => integrableOn_one_sub_cos_div_sq _))).const_mul _)]
    rw [← neg_mul, neg_mul, ← mul_neg, ← integral_neg]
    congr 1; apply integral_congr_ae
    filter_upwards with ω
    have harg : ∀ j l, 1 - (t - x j + x l) = (1 - t) + x j - x l := by intro j l; ring
    have hsub_eq : ∑ j ∈ S, ∑ l ∈ S, (1 - cos (ω * (1 - (t - x j + x l)))) / ω ^ 2 =
        ((S.card : ℝ) ^ 2 - ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) / ω ^ 2 := by
      simp_rw [harg, ← sum_div]
      congr 1
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hsub_eq]
    have hcos_avg := symSet_cos_avg S x hS ω (1 - t)
    have hsub_div : ((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) ^ 2 -
        ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) =
        1 - cos (ω * (1 - t)) * (1 - symSet S x ω) := by
      rw [mul_sub, inv_mul_cancel₀ hpos, hcos_avg]
    rw [pow_one, show ((S.card : ℝ) ^ 2)⁻¹ * (((S.card : ℝ) ^ 2 -
          ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) / ω ^ 2) =
        (((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) ^ 2 -
          ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l)))) / ω ^ 2 by ring, hsub_div]
    ring
  | k + 2, _, t => by
    have ih := errESet_fourier S x hS (k + 1) (by omega)
    change errESet S x (k + 1) t - opTSet S x (errESet S x (k + 1)) t = _
    rw [ih t]
    unfold opTSet
    simp_rw [ih, sum_neg_distrib, mul_neg, sub_neg_eq_add]
    have hpull : ∀ j ∈ S,
        ∑ l ∈ S, ∫ ω in Ioi (0 : ℝ), symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 =
        ∫ ω in Ioi (0 : ℝ), ∑ l ∈ S, symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 :=
      fun j _ => (my_integral_sum (fun l _ => integrableOn_symSet_pow_cos S x (k + 1) (by omega) _)).symm
    have hpull2 :
        ∑ j ∈ S, ∑ l ∈ S, ∫ ω in Ioi (0 : ℝ), symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 =
        ∫ ω in Ioi (0 : ℝ), ∑ j ∈ S, ∑ l ∈ S, symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 := by
      rw [sum_congr rfl hpull]
      exact (my_integral_sum (fun j _ =>
        my_integrable_sum (fun l _ => integrableOn_symSet_pow_cos S x (k + 1) (by omega) _))).symm
    have hEq_lhs : -(π⁻¹ * ∫ ω in Ioi (0 : ℝ), symSet S x ω ^ (k + 1) * cos (ω * (1 - t)) / ω ^ 2) +
        ((S.card : ℝ) ^ 2)⁻¹ * (π⁻¹ * ∫ ω in Ioi (0 : ℝ), ∑ j ∈ S, ∑ l ∈ S,
          symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2) =
        -(π⁻¹ * ∫ ω in Ioi (0 : ℝ),
          (symSet S x ω ^ (k + 1) * cos (ω * (1 - t)) / ω ^ 2 -
            ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S,
              symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2)) := by
      rw [integral_sub (integrableOn_symSet_pow_cos S x (k + 1) (by omega) t)
        ((my_integrable_sum (fun j _ =>
          my_integrable_sum (fun l _ => integrableOn_symSet_pow_cos S x (k + 1) (by omega) _))).const_mul _)]
      rw [integral_const_mul]
      ring
    have hsum_eq_ω : ∀ ω : ℝ,
        ∑ j ∈ S, ∑ l ∈ S, symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 =
        symSet S x ω ^ (k + 1) * (∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) / ω ^ 2 := by
      intro ω
      have harg : ∀ j l, 1 - (t - x j + x l) = (1 - t) + x j - x l := by intro j l; ring
      simp_rw [harg, ← sum_div, ← mul_sum]
    have hfact : ∀ ω : ℝ,
        ((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S,
          symSet S x ω ^ (k + 1) * cos (ω * (1 - (t - x j + x l))) / ω ^ 2 =
        symSet S x ω ^ (k + 1) * (cos (ω * (1 - t)) * (1 - symSet S x ω)) / ω ^ 2 := by
      intro ω
      rw [hsum_eq_ω ω]
      have hc := symSet_cos_avg S x hS ω (1 - t)
      have hrw : ((S.card : ℝ) ^ 2)⁻¹ *
          (symSet S x ω ^ (k + 1) * ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) =
          symSet S x ω ^ (k + 1) *
            (((S.card : ℝ) ^ 2)⁻¹ * ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) := by ring
      rw [show ((S.card : ℝ) ^ 2)⁻¹ * (symSet S x ω ^ (k + 1) *
            (∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l))) / ω ^ 2) =
          (((S.card : ℝ) ^ 2)⁻¹ * (symSet S x ω ^ (k + 1) *
            ∑ j ∈ S, ∑ l ∈ S, cos (ω * ((1 - t) + x j - x l)))) / ω ^ 2 by ring, hrw, hc]
    simp_rw [← mul_sum]
    rw [hpull2, hEq_lhs]
    congr 2
    apply integral_congr_ae
    filter_upwards with ω
    rw [hfact ω]
    ring

lemma errE_eq_errESet {n : ℕ} (θ : Fin n → ℝ) : ∀ k t, errE θ k t = errESet univ θ k t
  | 0, _ => rfl
  | k + 1, t => by
    simp only [errE, errESet, opT, opTSet, card_univ, Fintype.card_fin]
    simp_rw [errE_eq_errESet θ k]

lemma errEDrop_eq_errESet {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    ∀ k t, errEDrop θ i k t = errESet (univ.erase i) θ k t
  | 0, _ => rfl
  | k + 1, t => by
    simp only [errEDrop, errESet, opTDrop, opTSet, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
    simp_rw [errEDrop_eq_errESet θ i k]

/-! ### Lemma 3: Self-contained bound `|E_k(t)| ≤ s / n` -/

lemma abs_errE_le {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |errE θ k t| ≤ total θ / (n : ℝ) := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact univ_nonempty
  rw [errE_eq_errESet, errESet_fourier univ θ hne k hk t, abs_neg, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have hbound : |∫ ω in Ioi (0 : ℝ), symSet univ θ ω ^ k * cos (ω * (1 - t)) / ω ^ 2| ≤
      ∫ ω in Ioi (0 : ℝ), symSet univ θ ω / ω ^ 2 := by
    calc |∫ ω in Ioi (0 : ℝ), symSet univ θ ω ^ k * cos (ω * (1 - t)) / ω ^ 2|
        ≤ ∫ ω in Ioi (0 : ℝ), |symSet univ θ ω ^ k * cos (ω * (1 - t)) / ω ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω in Ioi (0 : ℝ), symSet univ θ ω / ω ^ 2 := by
          apply integral_mono_of_nonneg
          · filter_upwards with ω; exact abs_nonneg _
          · exact integrableOn_symSet_div_sq univ θ
          · filter_upwards with ω
            rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ω)]
            have hu0 := symSet_nonneg univ θ ω
            have hu1 := symSet_le_one univ θ ω
            rw [abs_of_nonneg (pow_nonneg hu0 k)]
            apply div_le_div_of_nonneg_right _ (sq_nonneg ω)
            calc symSet univ θ ω ^ k * |cos (ω * (1 - t))|
                ≤ symSet univ θ ω ^ k * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg hu0 k)
              _ = symSet univ θ ω ^ k := mul_one _
              _ ≤ symSet univ θ ω := by simpa using pow_le_pow_of_le_one hu0 hu1 hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc π⁻¹ * |∫ ω in Ioi (0 : ℝ), symSet univ θ ω ^ k * cos (ω * (1 - t)) / ω ^ 2|
      ≤ π⁻¹ * ∫ ω in Ioi (0 : ℝ), symSet univ θ ω / ω ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.pi_pos.le)
    _ = ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, |θ j - θ l| / 2 := by
        simpa [card_univ, Fintype.card_fin] using integral_symSet_div_sq univ θ
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, (θ j + θ l) / 2 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
        apply sum_le_sum; intro j _
        apply sum_le_sum; intro l _
        have : |θ j - θ l| ≤ θ j + θ l := by
          rw [abs_le]; constructor <;> linarith [hθ j, hθ l]
        linarith
    _ = total θ / (n : ℝ) := by
        unfold total
        have hsum : ∑ j : Fin n, ∑ l : Fin n, (θ j + θ l) / 2 =
            (n : ℝ) * ∑ i : Fin n, θ i := by
          simp_rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
          rw [← mul_sum]
          ring
        rw [hsum]; field_simp [ne_of_gt hn_pos]

/-! ### Term I exact identity: `(1/n) ∑ i (A - A_{-i}) F_m (s_{-i}) = (1/(n-1)) ∑_{k=1}^m E_k(s)` -/

lemma term1_identity {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ) (m : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (opA θ (cumF θ m) (totalDrop θ i) -
        opADrop θ i (cumF θ m) (totalDrop θ i)) =
      (((n - 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ range m, errE θ (k + 1) (total θ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_i : ∀ i : Fin n,
      opA θ (cumF θ m) (totalDrop θ i) - opADrop θ i (cumF θ m) (totalDrop θ i) =
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ *
          ∑ j : Fin n, (cumF θ m (total θ) - cumF θ m (total θ - θ i + θ j)) := by
    intro i
    unfold opA opADrop
    have hsplit : ∑ j : Fin n, cumF θ m (totalDrop θ i + θ j) =
        cumF θ m (total θ) + ∑ j ∈ univ.erase i, cumF θ m (totalDrop θ i + θ j) := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1; unfold totalDrop; ring_nf
    have hsum_eq : ∑ j : Fin n, (cumF θ m (total θ) - cumF θ m (total θ - θ i + θ j)) =
        (n : ℝ) * cumF θ m (total θ) - ∑ j : Fin n, cumF θ m (totalDrop θ i + θ j) := by
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      congr 1
    rw [hsum_eq, hsplit]
    have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
    rw [hcard]; ring
  simp_rw [hdiff_i, ← mul_sum]
  have hLHS : (n : ℝ)⁻¹ * (((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, (cumF θ m (total θ) - cumF θ m (total θ - θ i + θ j))) =
      ((n - 1 : ℕ) : ℝ)⁻¹ * (cumF θ m (total θ) - opT θ (cumF θ m) (total θ)) := by
    unfold opT
    have hsum : ∑ i : Fin n, ∑ j : Fin n, (cumF θ m (total θ) - cumF θ m (total θ - θ i + θ j)) =
        (n : ℝ) ^ 2 * cumF θ m (total θ) -
          ∑ i : Fin n, ∑ j : Fin n, cumF θ m (total θ - θ i + θ j) := by
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      ring
    rw [hsum]; field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  rw [hLHS]; congr 1
  unfold cumF opT
  have hswap : ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, ∑ k ∈ range m, errE θ k (total θ - θ j + θ l) =
      ∑ k ∈ range m, ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, errE θ k (total θ - θ j + θ l) := by
    have h1 : ∀ j : Fin n, ∑ l : Fin n, ∑ k ∈ range m, errE θ k (total θ - θ j + θ l) =
        ∑ k ∈ range m, ∑ l : Fin n, errE θ k (total θ - θ j + θ l) := fun _ => sum_comm
    rw [sum_congr rfl (fun j _ => h1 j), sum_comm, mul_sum]
  rw [hswap, ← sum_sub_distrib]
  rfl

/-! ### Lemma 4: Difference between `E_k` and `E_{k,-i}` -/

lemma symU_sub_symV {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ) (i : Fin n) (ω : ℝ) :
    symU θ ω - symV θ i ω =
      2 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) -
      (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
        ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  unfold symU symV
  set S2 := ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l)))
  set S1 := ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j)))
  have hsplit : ∑ j : Fin n, ∑ l : Fin n, (1 - cos (ω * (θ j - θ l))) = 2 * S1 + S2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have h1 : ∑ l : Fin n, (1 - cos (ω * (θ i - θ l))) = S1 := by
      rw [← add_sum_erase _ _ (mem_univ i)]; simp [S1]
    have h2 : ∑ j ∈ univ.erase i, ∑ l : Fin n, (1 - cos (ω * (θ j - θ l))) = S1 + S2 := by
      have hrow : ∀ j ∈ univ.erase i,
          ∑ l : Fin n, (1 - cos (ω * (θ j - θ l))) =
            (1 - cos (ω * (θ i - θ j))) + ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l))) := by
        intro j _
        rw [← add_sum_erase univ (fun l => 1 - cos (ω * (θ j - θ l))) (mem_univ i)]
        have hcos : cos (ω * (θ j - θ i)) = cos (ω * (θ i - θ j)) := by
          rw [show ω * (θ j - θ i) = -(ω * (θ i - θ j)) by ring, cos_neg]
        rw [hcos]
      rw [sum_congr rfl hrow, sum_add_distrib]
    rw [h1, h2]; ring
  rw [hsplit]
  field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  rw [hcard]; ring

lemma abs_errE_sub_errEDrop_le {n : ℕ} (hn : 3 ≤ n) (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (i : Fin n) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |errE θ k t - errEDrop θ i k t| ≤
      (k : ℝ) / (n : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i +
        (2 * (n : ℝ) - 1) / ((n - 1 : ℕ) : ℝ) * totalDrop θ i) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne1 : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  have hne2 : (univ.erase i).Nonempty := by
    have : 0 < (univ.erase i).card := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    exact card_pos.mp this
  rw [errE_eq_errESet, errEDrop_eq_errESet,
      errESet_fourier univ θ hne1 k hk t, errESet_fourier (univ.erase i) θ hne2 k hk t]
  simp_rw [← symU_eq_symSet, ← symV_eq_symSet]
  set f1 : ℝ → ℝ := fun ω => symU θ ω ^ k * cos (ω * (1 - t)) / ω ^ 2
  set f2 : ℝ → ℝ := fun ω => symV θ i ω ^ k * cos (ω * (1 - t)) / ω ^ 2
  have hf1 : IntegrableOn f1 (Ioi 0) volume := by
    simpa [f1, symU_eq_symSet] using integrableOn_symSet_pow_cos univ θ k hk t
  have hf2 : IntegrableOn f2 (Ioi 0) volume := by
    simpa [f2, symV_eq_symSet] using integrableOn_symSet_pow_cos (univ.erase i) θ k hk t
  set g1 : ℝ → ℝ := fun ω => 2 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) / ω ^ 2
  set g2 : ℝ → ℝ := fun ω => (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
      ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l))) / ω ^ 2
  have hg1 : IntegrableOn g1 (Ioi 0) volume :=
    (my_integrable_sum (fun j _ => integrableOn_one_sub_cos_div_sq _)).const_mul _
  have hg2 : IntegrableOn g2 (Ioi 0) volume :=
    (my_integrable_sum (fun j _ =>
      my_integrable_sum (fun l _ => integrableOn_one_sub_cos_div_sq _))).const_mul _
  have hdiff_eq : -(π⁻¹ * ∫ ω in Ioi (0 : ℝ), f1 ω) - -(π⁻¹ * ∫ ω in Ioi (0 : ℝ), f2 ω) =
      π⁻¹ * ∫ ω in Ioi (0 : ℝ), (f2 ω - f1 ω) := by
    rw [integral_sub hf2 hf1]; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have hstep : |∫ ω in Ioi (0 : ℝ), (f2 ω - f1 ω)| ≤ (k : ℝ) * ∫ ω in Ioi (0 : ℝ), (g1 ω + g2 ω) := by
    rw [← integral_const_mul]
    calc |∫ ω in Ioi (0 : ℝ), (f2 ω - f1 ω)|
        ≤ ∫ ω in Ioi (0 : ℝ), |f2 ω - f1 ω| := abs_integral_le_integral_abs
      _ ≤ ∫ ω in Ioi (0 : ℝ), (k : ℝ) * (g1 ω + g2 ω) := by
          apply integral_mono_of_nonneg
          · filter_upwards with ω; exact abs_nonneg _
          · exact (hg1.add hg2).const_mul _
          · filter_upwards with ω
            have hpw : |f2 ω - f1 ω| = |(symV θ i ω ^ k - symU θ ω ^ k) * cos (ω * (1 - t))| / ω ^ 2 := by
              dsimp only [f1, f2]; rw [← sub_div, ← sub_mul, abs_div, abs_of_nonneg (sq_nonneg ω)]
            rw [hpw]
            have hpow := abs_pow_sub_pow_le (symV_nonneg θ i ω) (symV_le_one θ i ω)
              (symU_nonneg θ ω) (symU_le_one θ ω) k
            have hnum : |(symV θ i ω ^ k - symU θ ω ^ k) * cos (ω * (1 - t))| ≤
                (k : ℝ) * |symU θ ω - symV θ i ω| := by
              rw [abs_mul]
              calc |symV θ i ω ^ k - symU θ ω ^ k| * |cos (ω * (1 - t))|
                  ≤ |symV θ i ω ^ k - symU θ ω ^ k| * 1 :=
                    mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
                _ = |symV θ i ω ^ k - symU θ ω ^ k| := mul_one _
                _ ≤ (k : ℝ) * |symV θ i ω - symU θ ω| := hpow
                _ = (k : ℝ) * |symU θ ω - symV θ i ω| := by rw [abs_sub_comm]
            have huv : |symU θ ω - symV θ i ω| / ω ^ 2 ≤ g1 ω + g2 ω := by
              rw [symU_sub_symV (by omega : 2 ≤ n) θ i ω]
              have htri : |2 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) -
                  (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
                    ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l)))| ≤
                  2 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) +
                  (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
                    ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l))) := by
                have hc1 : 0 ≤ 2 / (n : ℝ) ^ 2 := by positivity
                have hc2 : 0 ≤ (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) := by
                  apply div_nonneg _ (by positivity)
                  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                  linarith
                have hs1 : 0 ≤ ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) :=
                  sum_nonneg (fun j _ => by linarith [cos_le_one (ω * (θ i - θ j))])
                have hs2 : 0 ≤ ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l))) :=
                  sum_nonneg (fun j _ => sum_nonneg (fun l _ => by linarith [cos_le_one (ω * (θ j - θ l))]))
                exact le_trans (abs_sub _ _) (by
                  rw [abs_of_nonneg (mul_nonneg hc1 hs1), abs_of_nonneg (mul_nonneg hc2 hs2)])
              calc _ ≤ (2 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, (1 - cos (ω * (θ i - θ j))) +
                      (2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
                        ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (1 - cos (ω * (θ j - θ l)))) / ω ^ 2 :=
                    div_le_div_of_nonneg_right htri (sq_nonneg ω)
                _ = g1 ω + g2 ω := by
                    dsimp only [g1, g2]
                    rw [add_div, mul_div_assoc, mul_div_assoc, sum_div, sum_div]
                    congr 2; refine sum_congr rfl (fun j _ => by rw [sum_div])
            calc |(symV θ i ω ^ k - symU θ ω ^ k) * cos (ω * (1 - t))| / ω ^ 2
                ≤ ((k : ℝ) * |symU θ ω - symV θ i ω|) / ω ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg ω)
              _ = (k : ℝ) * (|symU θ ω - symV θ i ω| / ω ^ 2) := mul_div_assoc _ _ _
              _ ≤ (k : ℝ) * (g1 ω + g2 ω) := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg k)
  have heval1 : π⁻¹ * ∫ ω in Ioi (0 : ℝ), g1 ω =
      1 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, |θ i - θ j| := by
    dsimp only [g1]
    rw [integral_const_mul, my_integral_sum (fun j _ => integrableOn_one_sub_cos_div_sq _)]
    rw [← mul_assoc, mul_comm π⁻¹, mul_assoc, mul_sum]
    simp_rw [integral_one_sub_cos_div_sq, ← sum_div]
    ring
  have heval2 : π⁻¹ * ∫ ω in Ioi (0 : ℝ), g2 ω =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
        ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, |θ j - θ l| := by
    dsimp only [g2]
    rw [integral_const_mul, my_integral_sum (fun j _ =>
      my_integrable_sum (fun l _ => integrableOn_one_sub_cos_div_sq _))]
    simp_rw [my_integral_sum (fun l _ => integrableOn_one_sub_cos_div_sq _)]
    rw [← mul_assoc, mul_comm π⁻¹, mul_assoc, mul_sum]
    have hinner_eq : ∀ j ∈ univ.erase i,
        π⁻¹ * ∑ l ∈ univ.erase i, ∫ ω in Ioi (0 : ℝ), (1 - cos (ω * (θ j - θ l))) / ω ^ 2 =
        (∑ l ∈ univ.erase i, |θ j - θ l|) / 2 := by
      intro j _
      rw [mul_sum]
      simp_rw [integral_one_sub_cos_div_sq, ← sum_div]
    rw [sum_congr rfl hinner_eq, ← sum_div]
    ring
  have hb1 : ∑ j ∈ univ.erase i, |θ i - θ j| ≤ ((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i := by
    have : ∑ j ∈ univ.erase i, |θ i - θ j| ≤ ∑ j ∈ univ.erase i, (θ i + θ j) :=
      sum_le_sum (fun j _ => by rw [abs_le]; constructor <;> linarith [hθ i, hθ j])
    refine le_trans this ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
    have hdrop : ∑ j ∈ univ.erase i, θ j = totalDrop θ i := by
      unfold totalDrop total; linarith [add_sum_erase univ θ (mem_univ i)]
    rw [hdrop]
  have hb2 : ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, |θ j - θ l| ≤
      2 * ((n - 1 : ℕ) : ℝ) * totalDrop θ i := by
    have : ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, |θ j - θ l| ≤
        ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, (θ j + θ l) :=
      sum_le_sum (fun j _ => sum_le_sum (fun l _ => by
        rw [abs_le]; constructor <;> linarith [hθ j, hθ l]))
    refine le_trans this ?_
    simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
    rw [← mul_sum]
    have hdrop : ∑ j ∈ univ.erase i, θ j = totalDrop θ i := by
      unfold totalDrop total; linarith [add_sum_erase univ θ (mem_univ i)]
    simp_rw [hdrop]; linarith
  calc π⁻¹ * |∫ ω in Ioi (0 : ℝ), (f2 ω - f1 ω)|
      ≤ π⁻¹ * ((k : ℝ) * ∫ ω in Ioi (0 : ℝ), (g1 ω + g2 ω)) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr Real.pi_pos.le)
    _ = (k : ℝ) * ((π⁻¹ * ∫ ω in Ioi (0 : ℝ), g1 ω) + (π⁻¹ * ∫ ω in Ioi (0 : ℝ), g2 ω)) := by
        have hadd : ∫ ω in Ioi (0 : ℝ), (g1 ω + g2 ω) =
            (∫ ω in Ioi (0 : ℝ), g1 ω) + ∫ ω in Ioi (0 : ℝ), g2 ω := integral_add hg1 hg2
        rw [hadd]; ring
    _ = (k : ℝ) * (1 / (n : ℝ) ^ 2 * ∑ j ∈ univ.erase i, |θ i - θ j| +
          (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
            ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, |θ j - θ l|) := by
        congr 1; exact congrArg₂ (· + ·) heval1 heval2
    _ ≤ (k : ℝ) * (1 / (n : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i) +
          (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2) *
            (2 * ((n - 1 : ℕ) : ℝ) * totalDrop θ i)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hb1 (by positivity)
        · exact mul_le_mul_of_nonneg_left hb2 (div_nonneg (by
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn
            linarith) (by positivity))
    _ = (k : ℝ) / (n : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i +
          (2 * (n : ℝ) - 1) / ((n - 1 : ℕ) : ℝ) * totalDrop θ i) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]

/-! ### Main theorem: polynomial replacement-cost bound `|Φ(θ) - g_m| ≤ 2 m² s / n²` -/

theorem lemma46_polynomial_bound {n : ℕ} (hn : 3 ≤ n) (θ : Fin n → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) {m : ℕ} (hm : 1 ≤ m) :
    |Phi θ m - gVal θ m| ≤ 2 * (m : ℝ) ^ 2 * total θ / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  -- Rewrite g_m as (1/n) ∑ i (A F_m)(s_{-i}).
  have hgm : gVal θ m = (n : ℝ)⁻¹ * ∑ i : Fin n, opA θ (cumF θ m) (totalDrop θ i) := by
    unfold gVal opT opA totalDrop total
    simp_rw [← mul_sum]
    ring
  -- Two-term decomposition: g_m - Φ = Term I + Term II.
  set termI : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (opA θ (cumF θ m) (totalDrop θ i) -
      opADrop θ i (cumF θ m) (totalDrop θ i))
  set termII : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (opADrop θ i (cumF θ m) (totalDrop θ i) -
      opADrop θ i (cumFDrop θ i m) (totalDrop θ i))
  have hdecomp : gVal θ m - Phi θ m = termI + termII := by
    rw [hgm]; unfold Phi phiAgent; dsimp only [termI, termII]
    rw [← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_add_distrib]
    congr 1; refine sum_congr rfl (fun i _ => by ring)
  -- Bound Term I using exact identity + Lemma 3.
  have htermI : |termI| ≤ (m : ℝ) * total θ / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    dsimp only [termI]
    rw [term1_identity (by omega : 2 ≤ n) θ m, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn1_pos.le)]
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * |∑ k ∈ range m, errE θ (k + 1) (total θ)|
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ range m, |errE θ (k + 1) (total θ)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn1_pos.le)
      _ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ _k ∈ range m, (total θ / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn1_pos.le)
          exact sum_le_sum (fun k _ => abs_errE_le (by omega) θ hθ (by omega) (total θ))
      _ = (m : ℝ) * total θ / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, card_range]
          field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  -- Bound Term II using Lemma 4.
  have htermII : |termII| ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) * total θ / (n : ℝ) ^ 2 := by
    dsimp only [termII]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hinner : ∀ i : Fin n,
        |opADrop θ i (cumF θ m) (totalDrop θ i) - opADrop θ i (cumFDrop θ i m) (totalDrop θ i)| ≤
        ∑ k ∈ range m, (k : ℝ) / (n : ℝ) ^ 2 *
          (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i +
            (2 * (n : ℝ) - 1) / ((n - 1 : ℕ) : ℝ) * totalDrop θ i) := by
      intro i
      unfold opADrop
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn1_pos.le)]
      calc ((n - 1 : ℕ) : ℝ)⁻¹ *
            |∑ j ∈ univ.erase i, (cumF θ m (totalDrop θ i + θ j) -
              cumFDrop θ i m (totalDrop θ i + θ j))|
          ≤ ((n - 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ univ.erase i, |cumF θ m (totalDrop θ i + θ j) -
              cumFDrop θ i m (totalDrop θ i + θ j)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn1_pos.le)
        _ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ _j ∈ univ.erase i,
            ∑ k ∈ range m, (k : ℝ) / (n : ℝ) ^ 2 *
              (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i +
                (2 * (n : ℝ) - 1) / ((n - 1 : ℕ) : ℝ) * totalDrop θ i) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn1_pos.le)
            apply sum_le_sum; intro j _
            unfold cumF cumFDrop
            rw [← sum_sub_distrib]
            refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
            intro k _
            by_cases hk : k = 0
            · subst hk; simp [errE, errEDrop]
            · exact abs_errE_sub_errEDrop_le hn θ hθ i (Nat.pos_of_ne_zero hk) _
        _ = _ := by
            rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
            field_simp [ne_of_gt hn1_pos]
            refine sum_congr rfl (fun k _ => by ring)
    have hsum_drop : ∑ i : Fin n, totalDrop θ i = ((n - 1 : ℕ) : ℝ) * total θ := by
      unfold totalDrop
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      rw [hcard]; unfold total; ring
    have hsum_k : ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hnat : (∑ k ∈ range m, k) * 2 = m * (m - 1) := Finset.sum_range_id_mul_two m
      have hcast : (∑ k ∈ range m, (k : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
        have h1 : ((∑ k ∈ range m, k : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum] at h1
        rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at h1
        exact h1
      linarith
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (opADrop θ i (cumF θ m) (totalDrop θ i) -
            opADrop θ i (cumFDrop θ i m) (totalDrop θ i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |opADrop θ i (cumF θ m) (totalDrop θ i) -
            opADrop θ i (cumFDrop θ i m) (totalDrop θ i)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k ∈ range m, (k : ℝ) / (n : ℝ) ^ 2 *
            (((n - 1 : ℕ) : ℝ) * θ i + totalDrop θ i +
              (2 * (n : ℝ) - 1) / ((n - 1 : ℕ) : ℝ) * totalDrop θ i) :=
          mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hinner i)) (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * ((∑ k ∈ range m, (k : ℝ)) / (n : ℝ) ^ 2 *
            ((4 * (n : ℝ) - 3) * total θ)) := by
          simp_rw [← sum_mul, ← sum_div]
          rw [← mul_sum]
          congr 2
          simp_rw [sum_add_distrib, ← mul_sum, hsum_drop]
          rw [show ∑ i : Fin n, θ i = total θ from rfl]
          field_simp [ne_of_gt hn1_pos]; rw [hcard]; ring
      _ = (m : ℝ) * ((m : ℝ) - 1) * (4 * (n : ℝ) - 3) * total θ / (2 * (n : ℝ) ^ 3) := by
          rw [hsum_k]; field_simp [ne_of_gt hn_pos]
      _ ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) * total θ / (n : ℝ) ^ 2 := by
          have hs_nn : 0 ≤ total θ := sum_nonneg (fun i _ => hθ i)
          have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hm)
          have hcoef : (4 * (n : ℝ) - 3) ≤ 4 * (n : ℝ) := by linarith
          have hnum : (m : ℝ) * ((m : ℝ) - 1) * (4 * (n : ℝ) - 3) * total θ ≤
              (m : ℝ) * ((m : ℝ) - 1) * (4 * (n : ℝ)) * total θ := by
            have h1 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg m) hm1
            have h2 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * total θ := mul_nonneg h1 hs_nn
            nlinarith
          calc _ ≤ (m : ℝ) * ((m : ℝ) - 1) * (4 * (n : ℝ)) * total θ / (2 * (n : ℝ) ^ 3) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = 2 * (m : ℝ) * ((m : ℝ) - 1) * total θ / (n : ℝ) ^ 2 := by
                field_simp [ne_of_gt hn_pos]; ring
  -- Combine Term I and Term II.
  have hs_nn : 0 ≤ total θ := sum_nonneg (fun i _ => hθ i)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  calc |Phi θ m - gVal θ m|
      = |gVal θ m - Phi θ m| := abs_sub_comm _ _
    _ = |termI + termII| := by rw [hdecomp]
    _ ≤ |termI| + |termII| := abs_add_le _ _
    _ ≤ (m : ℝ) * total θ / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) +
          2 * (m : ℝ) * ((m : ℝ) - 1) * total θ / (n : ℝ) ^ 2 := add_le_add htermI htermII
    _ ≤ 2 * (m : ℝ) ^ 2 * total θ / (n : ℝ) ^ 2 := by
        have hstep : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by rw [hcard]; linarith
        have htermI' : (m : ℝ) * total θ / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤
            2 * (m : ℝ) * total θ / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (sq_pos_of_pos hn_pos)]
          have : 0 ≤ (m : ℝ) * total θ * (n : ℝ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hs_nn) hn_pos.le
          nlinarith [hstep, this]
        have halg : 2 * (m : ℝ) * total θ / (n : ℝ) ^ 2 +
            2 * (m : ℝ) * ((m : ℝ) - 1) * total θ / (n : ℝ) ^ 2 =
            2 * (m : ℝ) ^ 2 * total θ / (n : ℝ) ^ 2 := by ring
        linarith [htermI', halg]

#print axioms lemma46_polynomial_bound


/-- The `m`-th harmonic number `H_m = ∑_{j=1}^m 1/j` as a real number. -/
def harmonicR (m : ℕ) : ℝ := ∑ j ∈ range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-! ### Elementary inequalities: `(1 - 1/m)^m ≥ 1/4` and `H_m ≥ k / 2` -/

lemma one_sub_inv_pow_ge_quarter : ∀ m : ℕ, 2 ≤ m → ((1 : ℝ) - 1 / (m : ℝ)) ^ m ≥ 1 / 4 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hstep : (1 - 1 / (m : ℝ)) ^ m ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
      have hratio : (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) / (1 - 1 / (m : ℝ)) ^ m =
          (m : ℝ) / ((m : ℝ) + 1) * (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := by
        have hden : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        have hmp1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hmp1]
        have h1 : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
        have h2 : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp
        have h3 : 1 + 1 / ((m : ℝ) ^ 2 - 1) = (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1) := by
          field_simp [hden]; ring
        rw [h1, h2, h3, pow_succ, div_pow, div_pow, div_pow]
        have hm2_eq : ((m : ℝ) ^ 2 - 1) ^ m = ((m : ℝ) - 1) ^ m * ((m : ℝ) + 1) ^ m := by
          rw [← mul_pow]; congr 1; ring
        have hm2_pow : ((m : ℝ) ^ 2) ^ m = (m : ℝ) ^ m * (m : ℝ) ^ m := by
          rw [← mul_pow]; congr 1; ring
        rw [hm2_eq, hm2_pow]
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos,
          ne_of_gt (by positivity : 0 < (m : ℝ) + 1)]
      have hbern : 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m :=
        one_add_mul_le_pow (by
          have : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
          have : 0 ≤ 1 / ((m : ℝ) ^ 2 - 1) := by positivity
          linarith) m
      have hge1 : 1 ≤ (m : ℝ) / ((m : ℝ) + 1) * (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := by
        have h1 : ((m : ℝ) + 1) / (m : ℝ) ≤ 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) := by
          have hden : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
          have halg : 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) - ((m : ℝ) + 1) / (m : ℝ) =
              1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
            field_simp [ne_of_gt hm_pos, ne_of_gt hden]; ring
          have : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by positivity
          linarith
        have h2 : ((m : ℝ) + 1) / (m : ℝ) ≤ (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := le_trans h1 hbern
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m : ℝ) / ((m : ℝ) + 1))
        calc (1 : ℝ) = (m : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) := by
              field_simp [ne_of_gt hm_pos, ne_of_gt (by positivity : 0 < (m : ℝ) + 1)]
          _ ≤ _ := this
      have hpos_den : 0 < (1 - 1 / (m : ℝ)) ^ m :=
        pow_pos (by rw [sub_pos, div_lt_one hm_pos]; linarith) m
      rw [← hratio, one_le_div hpos_den] at hge1
      exact hge1
    linarith

lemma harmonicR_two_pow_ge : ∀ r : ℕ, 1 + (r : ℝ) / 2 ≤ harmonicR (2 ^ r)
  | 0 => by simp [harmonicR]
  | r + 1 => by
    have ih := harmonicR_two_pow_ge r
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hsplit : harmonicR (2 ^ (r + 1)) =
        harmonicR (2 ^ r) + ∑ j ∈ range (2 ^ r), (1 : ℝ) / ((2 ^ r + j + 1 : ℕ) : ℝ) := by
      unfold harmonicR; rw [hpow, sum_range_add]
    have htail : (1 : ℝ) / 2 ≤ ∑ j ∈ range (2 ^ r), (1 : ℝ) / ((2 ^ r + j + 1 : ℕ) : ℝ) := by
      have hle : ∑ _j ∈ range (2 ^ r), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤
          ∑ j ∈ range (2 ^ r), (1 : ℝ) / ((2 ^ r + j + 1 : ℕ) : ℝ) := by
        apply sum_le_sum; intro j hj
        rw [Finset.mem_range] at hj
        apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        exact_mod_cast (show 2 ^ r + j + 1 ≤ 2 ^ (r + 1) by omega)
      have hval : ∑ _j ∈ range (2 ^ r), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) = 1 / 2 := by
        rw [sum_const, nsmul_eq_mul, card_range]
        have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        rw [hpow]; push_cast; field_simp [ne_of_gt hp]; ring
      linarith
    rw [hsplit]; push_cast at htail ⊢; linarith

lemma harmonicR_mono {a b : ℕ} (hab : a ≤ b) : harmonicR a ≤ harmonicR b := by
  unfold harmonicR
  apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
  intro j _ _; positivity

lemma clog_le_two_harmonicR {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) / 2 ≤ harmonicR m := by
  set k := Nat.clog 2 m
  have hk_pos : 1 ≤ k := by
    by_contra h; push Not at h
    have hk0 : k = 0 := by omega
    have : m ≤ 2 ^ 0 := by rw [← hk0]; exact Nat.le_pow_clog (by norm_num) m
    omega
  have hle : 2 ^ (k - 1) ≤ m := by
    have hlt : 2 ^ (k - 1) < m := by
      have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega : k - 1 < k)
      exact this
    omega
  have h1 : 1 + ((k - 1 : ℕ) : ℝ) / 2 ≤ harmonicR (2 ^ (k - 1)) := harmonicR_two_pow_ge (k - 1)
  have h2 : harmonicR (2 ^ (k - 1)) ≤ harmonicR m := harmonicR_mono hle
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
  linarith

/-! ### The binomial report profile and its exact cosine symbol -/

/-- The binomial report profile for `k ≥ 1`, `n = r * 2^k`: for each `j ∈ {0, …, k}`,
`choose k j * r` agents report `2j / (k n)`. Represented using the equivalence
`Fin n ≃ Fin r × (Fin k → Bool)` where `j` is the number of `true` coordinates! -/
def binomVal (k n : ℕ) (b : Fin k → Bool) : ℝ :=
  2 * ((univ.filter (fun i : Fin k => b i = true)).card : ℝ) / ((k : ℝ) * (n : ℝ))

lemma binomVal_mem_Icc {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (b : Fin k → Bool) :
    binomVal k n b ∈ Icc (0 : ℝ) 1 := by
  unfold binomVal
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcard : ((univ.filter (fun i : Fin k => b i = true)).card : ℝ) ≤ k := by
    exact_mod_cast (le_trans (card_filter_le _ _) (by simp))
  constructor
  · positivity
  · rw [div_le_one (mul_pos hk_pos hn_pos)]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- Average of `binomVal k n` over `b : Fin k → Bool` equals `1 / n`. -/
lemma binomVal_avg {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ b : Fin k → Bool, binomVal k n b = (2 ^ k : ℝ) / (n : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold binomVal
  rw [← sum_div, ← mul_sum]
  have hsum_card : ∑ b : Fin k → Bool, ((univ.filter (fun i : Fin k => b i = true)).card : ℝ) =
      (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    have h1 : ∀ b : Fin k → Bool,
        ((univ.filter (fun i : Fin k => b i = true)).card : ℝ) =
          ∑ i : Fin k, if b i = true then (1 : ℝ) else 0 := by
      intro b; simp
    simp_rw [h1]
    rw [sum_comm]
    have hinner : ∀ i : Fin k,
        ∑ b : Fin k → Bool, (if b i = true then (1 : ℝ) else 0) = (2 : ℝ) ^ (k - 1) := by
      intro i
      rw [sum_ite, sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero]
      -- Count functions `b : Fin k → Bool` with `b i = true`: bijection with `Finset.univ.erase i → Bool`
      have hcard_eq : (univ.filter (fun b : Fin k → Bool => b i = true)).card = 2 ^ (k - 1) := by
        let e : {b : Fin k → Bool // b i = true} ≃ ({j : Fin k // j ≠ i} → Bool) :=
          { toFun := fun b j => b.1 j.1
            invFun := fun f => ⟨fun j => if h : j = i then true else f ⟨j, h⟩, by simp⟩
            left_inv := fun b => by
              ext j; by_cases h : j = i
              · subst h; simp [b.2]
              · simp [h]
            right_inv := fun f => by ext j; simp [j.2] }
        rw [show (univ.filter (fun b : Fin k → Bool => b i = true)).card =
            Fintype.card {b : Fin k → Bool // b i = true} from (Fintype.card_subtype _).symm]
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
        have hsub : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hsub]
      exact_mod_cast hcard_eq
    rw [sum_congr rfl (fun i _ => hinner i), sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [hsum_card]
  have hp : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ]; ring
  rw [hp]; field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]

/-- Exact characteristic function identity over `Fin k → Bool`:
`∑ b, exp(i * α * popcount(b)) = (1 + exp(i * α))^k`. -/
lemma sum_bool_exp_popcount (k : ℕ) (α : ℝ) :
    ∑ b : Fin k → Bool, Complex.exp (Complex.I * (α : ℂ) *
      ((univ.filter (fun i : Fin k => b i = true)).card : ℂ)) =
    (1 + Complex.exp (Complex.I * (α : ℂ))) ^ k := by
  have hprod : ∀ b : Fin k → Bool,
      Complex.exp (Complex.I * (α : ℂ) *
        ((univ.filter (fun i : Fin k => b i = true)).card : ℂ)) =
      ∏ i : Fin k, if b i = true then Complex.exp (Complex.I * (α : ℂ)) else 1 := by
    intro b
    have hcard : ((univ.filter (fun i : Fin k => b i = true)).card : ℂ) =
        ∑ i : Fin k, if b i = true then (1 : ℂ) else 0 := by simp
    rw [hcard, mul_sum, Complex.exp_sum]
    refine prod_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  simp_rw [hprod]
  have hfact := Fintype.prod_sum (fun (_i : Fin k) (c : Bool) =>
    if c = true then Complex.exp (Complex.I * (α : ℂ)) else (1 : ℂ))
  rw [hfact.symm]
  simp [Fintype.card_fin, add_comm]

/-- Exact symbol formula for the binomial profile:
`1 - symSet univ θ ω = cos(ω / (k n))^(2k)`. -/
lemma binom_one_sub_symSet {k r n : ℕ} (_hk : 1 ≤ k) (hr : 1 ≤ r) (hn_eq : n = r * 2 ^ k)
    (e : Fin n ≃ Fin r × (Fin k → Bool)) (ω : ℝ) :
    1 - symSet univ (fun i : Fin n => binomVal k n (e i).2) ω =
      cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k) := by
  set θ : Fin n → ℝ := fun i => binomVal k n (e i).2
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hr (by positivity)
    exact Nat.cast_pos.mpr this
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_cast : (n : ℝ) = (r : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hn_eq
  -- Rewrite 1 - symSet as ‖(1/n) ∑ exp(i ω θ)‖².
  have hnorm_eq : 1 - symSet univ θ ω =
      Complex.normSq (((n : ℂ)⁻¹) * ∑ i : Fin n, Complex.exp (Complex.I * ((ω * θ i : ℝ) : ℂ))) := by
    have hre : ((n : ℝ) ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n, cos (ω * (θ j - θ l)) =
        1 - symSet univ θ ω := by
      unfold symSet; simp only [card_univ, Fintype.card_fin]
      have hsplit : ∑ j : Fin n, ∑ l : Fin n, (1 - cos (ω * (θ j - θ l))) =
          (n : ℝ) ^ 2 - ∑ j : Fin n, ∑ l : Fin n, cos (ω * (θ j - θ l)) := by
        simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]; ring
      rw [hsplit]; field_simp [ne_of_gt hn_pos]; ring
    rw [← hre]
    have hcos_sum : ∑ j : Fin n, ∑ l : Fin n, cos (ω * (θ j - θ l)) =
        (∑ j : Fin n, cos (ω * θ j)) ^ 2 + (∑ j : Fin n, sin (ω * θ j)) ^ 2 := by
      have expand : ∀ j l, cos (ω * (θ j - θ l)) =
          cos (ω * θ j) * cos (ω * θ l) + sin (ω * θ j) * sin (ω * θ l) := by
        intro j l; rw [mul_sub, cos_sub]
      simp_rw [expand, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
    rw [hcos_sum]
    have hre_c : (∑ i : Fin n, Complex.exp (Complex.I * ((ω * θ i : ℝ) : ℂ))).re =
        ∑ i : Fin n, cos (ω * θ i) := by
      rw [Complex.re_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have him_c : (∑ i : Fin n, Complex.exp (Complex.I * ((ω * θ i : ℝ) : ℂ))).im =
        ∑ i : Fin n, sin (ω * θ i) := by
      rw [Complex.im_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [Complex.normSq_mul]
    rw [show Complex.normSq (∑ i : Fin n, Complex.exp (Complex.I * ((ω * θ i : ℝ) : ℂ))) =
        (∑ i : Fin n, cos (ω * θ i)) ^ 2 + (∑ i : Fin n, sin (ω * θ i)) ^ 2 by
      rw [Complex.normSq_apply, hre_c, him_c]; ring]
    have hinv : Complex.normSq ((n : ℂ)⁻¹) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [map_inv₀, Complex.normSq_natCast]; ring
    rw [hinv]
  rw [hnorm_eq]
  -- Evaluate the sum over Fin n via the equivalence e : Fin n ≃ Fin r × (Fin k → Bool).
  set α : ℝ := 2 * ω / ((k : ℝ) * (n : ℝ))
  have hsum_e : ∑ i : Fin n, Complex.exp (Complex.I * ((ω * θ i : ℝ) : ℂ)) =
      (r : ℂ) * (1 + Complex.exp (Complex.I * (α : ℂ))) ^ k := by
    rw [Fintype.sum_equiv e _ (fun p => Complex.exp (Complex.I * ((ω * binomVal k n p.2 : ℝ) : ℂ)))
      (fun i => rfl)]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ _j : Fin r,
        ∑ b : Fin k → Bool, Complex.exp (Complex.I * ((ω * binomVal k n b : ℝ) : ℂ)) =
        (1 + Complex.exp (Complex.I * (α : ℂ))) ^ k := by
      intro _
      have harg : ∀ b : Fin k → Bool,
          Complex.I * ((ω * binomVal k n b : ℝ) : ℂ) =
          Complex.I * (α : ℂ) * ((univ.filter (fun i : Fin k => b i = true)).card : ℂ) := by
        intro b; unfold binomVal; dsimp only [α]; push_cast; ring
      simp_rw [harg]
      exact sum_bool_exp_popcount k α
    rw [sum_congr rfl (fun j _ => hconst j), sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [hsum_e]
  -- Compute normSq of (1 + exp(i α)) = 4 cos²(α / 2).
  have hnorm_one_add : Complex.normSq (1 + Complex.exp (Complex.I * (α : ℂ))) =
      4 * cos (α / 2) ^ 2 := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add]
    have hcos_dbl : cos α = 2 * cos (α / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this; exact this
    have hpyth := Real.sin_sq_add_cos_sq α
    nlinarith
  rw [Complex.normSq_mul, Complex.normSq_mul, map_pow, hnorm_one_add]
  have halpha_half : α / 2 = ω / ((k : ℝ) * (n : ℝ)) := by dsimp only [α]; ring
  rw [halpha_half]
  have hpref : Complex.normSq ((n : ℂ)⁻¹) * Complex.normSq (r : ℂ) * (4 : ℝ) ^ k = 1 := by
    rw [map_inv₀, Complex.normSq_natCast, Complex.normSq_natCast]
    rw [hn_cast, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp [ne_of_gt hr_pos, ne_of_gt h2k_pos]
  calc Complex.normSq ((n : ℂ)⁻¹) * (Complex.normSq (r : ℂ) * (4 * cos (ω / ((k : ℝ) * (n : ℝ))) ^ 2) ^ k)
      = (Complex.normSq ((n : ℂ)⁻¹) * Complex.normSq (r : ℂ) * (4 : ℝ) ^ k) *
          (cos (ω / ((k : ℝ) * (n : ℝ))) ^ 2) ^ k := by rw [mul_pow]; ring
    _ = 1 * cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k) := by rw [hpref, ← pow_mul]
    _ = cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k) := one_mul _

/-! ### Main theorems -/

/-- **Theorem 1 (Lemma 4.2 tightness, in terms of `k = ⌈log₂ m⌉`).**
For every `m ≥ 2` and every `n ≥ 3` divisible by `2^k`, there is a report
profile `θ ∈ [0, 1]^n` with `total θ = 1` and
`|errE θ m (total θ)| ≥ 2 / (3 π² k) · (total θ / n)`. -/
theorem lemma42_tight_mult {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hdvd : 2 ^ Nat.clog 2 m ∣ n) :
    ∃ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧
      total θ = 1 ∧
      2 / (3 * π ^ 2 * (Nat.clog 2 m : ℝ)) * (total θ / (n : ℝ)) ≤
        |errE θ m (total θ)| := by
  set k := Nat.clog 2 m
  have hk : 1 ≤ k := by
    by_contra h; push Not at h
    have hk0 : k = 0 := by omega
    have : m ≤ 2 ^ 0 := by rw [← hk0]; exact Nat.le_pow_clog (by norm_num) m
    omega
  obtain ⟨r, hn_eq_mul⟩ := hdvd
  have hn_eq : n = r * 2 ^ k := by linarith
  have hr : 1 ≤ r := by
    by_contra h; push Not at h
    have hr0 : r = 0 := by omega
    rw [hr0, zero_mul] at hn_eq; omega
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (Fin r × (Fin k → Bool)) := by
    simp [Fintype.card_prod, Fintype.card_bool, hn_eq]
  let e : Fin n ≃ Fin r × (Fin k → Bool) := Fintype.equivOfCardEq hcard_eq
  let θ : Fin n → ℝ := fun i => binomVal k n (e i).2
  have hθ_mem : ∀ i, θ i ∈ Icc (0 : ℝ) 1 := fun i => binomVal_mem_Icc hk hn (e i).2
  have htotal : total θ = 1 := by
    unfold total
    rw [Fintype.sum_equiv e _ (fun p => binomVal k n p.2) (fun _ => rfl), Fintype.sum_prod_type]
    have h1 := binomVal_avg hk (by omega : 1 ≤ n)
    rw [sum_congr rfl (fun _ _ => h1), sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    have hn_cast : (n : ℝ) = (r : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hn_eq
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hn_cast]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < (r : ℝ) * (2 : ℝ) ^ k)]
  refine ⟨θ, hθ_mem, htotal, ?_⟩
  rw [htotal]
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rw [errE_eq_errESet, errESet_fourier univ θ hne m (by omega) 1]
  simp only [sub_self, mul_zero, cos_zero, mul_one]
  have hsym : ∀ ω : ℝ, symSet univ θ ω = 1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k) := by
    intro ω
    have := binom_one_sub_symSet hk hr hn_eq e ω
    linarith
  simp_rw [hsym]
  have hint_full : IntegrableOn (fun ω : ℝ => (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2)
      (Ioi 0) volume := by
    have h := integrableOn_symSet_pow_cos univ θ m (by omega) 1
    simpa [hsym] using h
  have hkn_pos : 0 < (k : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (by omega))
  -- Lower bound the nonnegative integral by restricting to [k n π/4, k n 3π/4].
  have hnn : ∀ ω ∈ Ioi (0 : ℝ),
      0 ≤ (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 := by
    intro ω _
    apply div_nonneg _ (sq_nonneg ω)
    apply pow_nonneg
    have hcs : cos (ω / ((k : ℝ) * (n : ℝ))) ^ 2 ≤ 1 := cos_sq_le_one _
    rw [pow_mul]
    linarith [pow_le_one₀ (sq_nonneg (cos (ω / ((k : ℝ) * (n : ℝ))))) hcs (n := k)]
  have hI_nonneg : 0 ≤ ∫ ω in Ioi (0 : ℝ),
      (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi hnn
  rw [abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le), abs_of_nonneg hI_nonneg]
  set a : ℝ := (k : ℝ) * (n : ℝ) * (π / 4)
  set b : ℝ := (k : ℝ) * (n : ℝ) * (3 * π / 4)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith [hkn_pos, Real.pi_pos]
  have hsub_set : Icc a b ⊆ Ioi (0 : ℝ) := fun ω hω => lt_of_lt_of_le ha_pos hω.1
  have hrestrict : ∫ ω in Icc a b,
      (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 ≤
      ∫ ω in Ioi (0 : ℝ),
      (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 :=
    setIntegral_mono_set hint_full (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Eventually.of_forall hsub_set)
  have hpw_lb : ∀ ω ∈ Icc a b,
      (1 / 4 : ℝ) * (1 / ω ^ 2) ≤ (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 := by
    intro ω hω
    set v : ℝ := ω / ((k : ℝ) * (n : ℝ))
    have hv1 : π / 4 ≤ v := by
      dsimp only [v, a] at *; rw [le_div_iff₀ hkn_pos]; linarith [hω.1]
    have hv2 : v ≤ 3 * π / 4 := by
      dsimp only [v, b] at *; rw [div_le_iff₀ hkn_pos]; linarith [hω.2]
    have hcos_sq : cos v ^ 2 ≤ 1 / 2 := by
      have hcos_abs : |cos v| ≤ Real.sqrt 2 / 2 := by
        rw [abs_le]
        constructor
        · have h1 : -cos (π / 4) = cos (3 * π / 4) := by
            rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub]
          have hanti : cos (3 * π / 4) ≤ cos v :=
            strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hv2
          rw [← h1, Real.cos_pi_div_four] at hanti; exact hanti
        · have hanti : cos v ≤ cos (π / 4) :=
            strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hv1
          rw [Real.cos_pi_div_four] at hanti; exact hanti
      have hsq : |cos v| ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
      rw [sq_abs] at hsq
      have hrhs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hcos_pow : cos v ^ (2 * k) ≤ 1 / (m : ℝ) := by
      rw [pow_mul]
      calc (cos v ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) hcos_sq k
        _ = 1 / (2 ^ k : ℝ) := by rw [one_div, inv_pow, one_div]
        _ ≤ 1 / (m : ℝ) := by
            apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
            exact_mod_cast (Nat.le_pow_clog (by norm_num : 1 < 2) m)
    have hterm : (1 / 4 : ℝ) ≤ (1 - cos v ^ (2 * k)) ^ m :=
      le_trans (one_sub_inv_pow_ge_quarter m hm)
        (pow_le_pow_left₀ (by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm
          rw [sub_nonneg, div_le_one (by positivity)]; linarith) (by linarith) m)
    calc (1 / 4 : ℝ) * (1 / ω ^ 2) = (1 / 4 : ℝ) / ω ^ 2 := by ring
      _ ≤ (1 - cos v ^ (2 * k)) ^ m / ω ^ 2 := div_le_div_of_nonneg_right hterm (sq_nonneg ω)
  have hint_inv_sq : ∫ ω in Icc a b, (1 : ℝ) / ω ^ 2 = 8 / (3 * π * ((k : ℝ) * (n : ℝ))) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hd : ∀ ω ∈ uIcc a b, HasDerivAt (fun x : ℝ => -1 / x) (1 / ω ^ 2) ω := by
      intro ω hω
      rw [uIcc_of_le hab] at hω
      have hω_pos : 0 < ω := lt_of_lt_of_le ha_pos hω.1
      convert (hasDerivAt_inv (ne_of_gt hω_pos)).neg using 1
      · funext x; simp [neg_div]
      · ring
    have hcont : ContinuousOn (fun ω : ℝ => (1 : ℝ) / ω ^ 2) (Icc a b) :=
      continuousOn_const.div (continuous_pow 2).continuousOn
        (fun ω hω => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha_pos hω.1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (ContinuousOn.intervalIntegrable_of_Icc hab hcont)]
    dsimp only [a, b]; field_simp [ne_of_gt hkn_pos, ne_of_gt Real.pi_pos]; ring
  have hlow : (1 / 4 : ℝ) * (8 / (3 * π * ((k : ℝ) * (n : ℝ)))) ≤
      ∫ ω in Icc a b, (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 := by
    rw [← hint_inv_sq, ← integral_const_mul]
    have hcont_l : ContinuousOn (fun ω : ℝ => (1 / 4 : ℝ) * (1 / ω ^ 2)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_const.div (continuous_pow 2).continuousOn
        (fun ω hω => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha_pos hω.1))))
    exact setIntegral_mono_on hcont_l.integrableOn_Icc (hint_full.mono_set hsub_set)
      measurableSet_Icc hpw_lb
  calc 2 / (3 * π ^ 2 * (k : ℝ)) * (1 / (n : ℝ))
      = π⁻¹ * ((1 / 4 : ℝ) * (8 / (3 * π * ((k : ℝ) * (n : ℝ))))) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hkn_pos]; ring
    _ ≤ π⁻¹ * ∫ ω in Icc a b, (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ π⁻¹ * ∫ ω in Ioi (0 : ℝ), (1 - cos (ω / ((k : ℝ) * (n : ℝ))) ^ (2 * k)) ^ m / ω ^ 2 :=
        mul_le_mul_of_nonneg_left hrestrict (inv_nonneg.mpr Real.pi_pos.le)

/-- **Theorem 2 (Lemma 4.2 tightness, in terms of the harmonic number `H_m`).**
For every `m ≥ 2` and every `n ≥ 3` divisible by `2^(Nat.clog 2 m)`, there
exists `θ ∈ [0, 1]^n` with `total θ = 1` and
`|errE θ m (total θ)| ≥ 1 / (3 π²) · (total θ / (n H_m))`. -/
theorem lemma42_tight_harmonic {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hdvd : 2 ^ Nat.clog 2 m ∣ n) :
    ∃ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧
      total θ = 1 ∧
      1 / (3 * π ^ 2) * (total θ / ((n : ℝ) * harmonicR m)) ≤
        |errE θ m (total θ)| := by
  obtain ⟨θ, hθ, htot, hlb⟩ := lemma42_tight_mult hm hn hdvd
  refine ⟨θ, hθ, htot, le_trans ?_ hlb⟩
  have hk_le : (Nat.clog 2 m : ℝ) ≤ 2 * harmonicR m := by linarith [clog_le_two_harmonicR hm]
  have hk_pos : (0 : ℝ) < Nat.clog 2 m := by
    have : 1 ≤ Nat.clog 2 m := by
      by_contra h; push Not at h
      have hk0 : Nat.clog 2 m = 0 := by omega
      have : m ≤ 2 ^ 0 := by rw [← hk0]; exact Nat.le_pow_clog (by norm_num) m
      omega
    exact Nat.cast_pos.mpr this
  have hH_pos : 0 < harmonicR m := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [htot]
  calc 1 / (3 * π ^ 2) * (1 / ((n : ℝ) * harmonicR m))
      = 2 / (3 * π ^ 2 * (2 * harmonicR m)) * (1 / (n : ℝ)) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hn_pos, ne_of_gt hH_pos]
    _ ≤ 2 / (3 * π ^ 2 * (Nat.clog 2 m : ℝ)) * (1 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [sq_pos_of_pos Real.pi_pos]

/-- **Theorem 3 (Rate lower bound along `n = 2^K`, `m = 2^(K/3)`).**
Combining `lemma46_polynomial_bound` and `lemma42_tight_mult` unconditionally,
for every `K ≥ 36` with `n = 2^K` and
`m = 2^(K/3)` there exists `θ ∈ [0, 1]^n` with `total θ = 1` and
`|G (total θ) - Phi θ m| ≥ 1 / (3 π² K n)`. -/
theorem lemma42_rate_lower {K : ℕ} (hK : 36 ≤ K) :
    let n := 2 ^ K
    let m := 2 ^ (K / 3)
    ∃ θ : Fin n → ℝ,
      (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧
      total θ = 1 ∧
      1 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) ≤ |G (total θ) - Phi θ m| := by
  intro n m
  have hm_ge2 : 2 ≤ m := by
    have : 1 ≤ K / 3 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K / 3) := Nat.pow_le_pow_right (by norm_num) this
  have hclog : Nat.clog 2 m = K / 3 := by
    exact Nat.clog_pow 2 (K / 3) (by norm_num)
  have hdvd : 2 ^ Nat.clog 2 m ∣ n := by
    rw [hclog]; exact Nat.pow_dvd_pow 2 (Nat.div_le_self K 3)
  have hn_ge3 : 3 ≤ n := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨θ, hθ, htot, hlb⟩ := lemma42_tight_mult hm_ge2 hn_ge3 hdvd
  refine ⟨θ, hθ, htot, ?_⟩
  have hgm_eq : G (total θ) - gVal θ m = errE θ m (total θ) := by
    have htel : ∀ r : ℕ, G (total θ) - gVal θ r = errE θ r (total θ) := by
      intro r
      induction r with
      | zero => simp [gVal, cumF, opT, errE]
      | succ r ih =>
        have : gVal θ (r + 1) = gVal θ r + opT θ (errE θ r) (total θ) := by
          unfold gVal cumF opT
          dsimp only
          simp_rw [sum_range_succ, sum_add_distrib, mul_add]
        rw [this, errE]; linarith
    exact htel m
  have hrep_θ := lemma46_polynomial_bound hn_ge3 θ (fun i => (hθ i).1) (by omega : 1 ≤ m)
  have htri : |errE θ m (total θ)| - |Phi θ m - gVal θ m| ≤ |G (total θ) - Phi θ m| := by
    have heq : errE θ m (total θ) = (G (total θ) - Phi θ m) + (Phi θ m - gVal θ m) := by
      rw [← hgm_eq]; ring
    have htri0 := abs_add_le (G (total θ) - Phi θ m) (Phi θ m - gVal θ m)
    rw [← heq] at htri0; linarith
  have hk_le_K : (Nat.clog 2 m : ℝ) ≤ (K : ℝ) := by
    rw [hclog]; exact_mod_cast Nat.div_le_self K 3
  have hk_pos : (0 : ℝ) < Nat.clog 2 m := by
    rw [hclog]; exact Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hm_cube : (m : ℝ) ^ 3 ≤ (n : ℝ) := by
    have : m ^ 3 ≤ n := by
      dsimp only [m, n]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega : K / 3 * 3 ≤ K)
    exact_mod_cast this
  have hpi_sq_le : π ^ 2 ≤ 10 := by
    have : π < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hn_large : 6 * π ^ 2 * (K : ℝ) ≤ (m : ℝ) := by
    have hm_ge : 60 * (K : ℝ) ≤ (m : ℝ) := by
      have hq_bound : ∀ q : ℕ, 12 ≤ q → 60 * (3 * q + 2) ≤ 2 ^ q := by
        intro q hq
        induction q, hq using Nat.le_induction with
        | base => norm_num
        | succ q hq ih =>
          rw [pow_succ]; omega
      have : 60 * K ≤ 2 ^ (K / 3) := by
        have h1 := hq_bound (K / 3) (by omega)
        omega
      exact_mod_cast this
    nlinarith [hpi_sq_le, hK_pos]
  have hgap : 2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
    calc 2 * (m : ℝ) ^ 2 * (3 * π ^ 2 * (K : ℝ) * (n : ℝ))
        = (6 * π ^ 2 * (K : ℝ)) * (m : ℝ) ^ 2 * (n : ℝ) := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hn_pos.le
          exact mul_le_mul_of_nonneg_right hn_large (sq_nonneg _)
      _ = (m : ℝ) ^ 3 * (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hm_cube hn_pos.le
      _ = 1 * (n : ℝ) ^ 2 := by ring
  rw [htot] at hlb hrep_θ
  have hlb' : 2 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) ≤ |errE θ m (total θ)| := by
    rw [htot]
    refine le_trans ?_ hlb
    calc 2 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ))
        = 2 / (3 * π ^ 2 * (K : ℝ)) * (1 / (n : ℝ)) := by ring
      _ ≤ 2 / (3 * π ^ 2 * (Nat.clog 2 m : ℝ)) * (1 / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hk_le_K (by positivity))
  have hrep' : |Phi θ m - gVal θ m| ≤ 2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    simpa [mul_one] using hrep_θ
  have hhalf : 2 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) - 1 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) =
      1 / (3 * π ^ 2 * (K : ℝ) * (n : ℝ)) := by ring
  linarith

#print axioms lemma42_tight_mult
#print axioms lemma42_tight_harmonic
#print axioms lemma42_rate_lower

end Guo2026Whole
