import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Admissibility of the 1-subGaussian exponential supermartingale over nonatomic laws

Open problem stated by Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter Koolen in
*"Admissible anytime-valid sequential inference must rely on nonnegative martingales"*,
arXiv:2009.03167v3 (5 November 2022), end of Section 9:

> "Despite the substantial progress made above, it remains unclear to us whether (23) is
> admissible for the class of all nonatomic 1-subGaussian distributions, that is continuous
> distributions which may or may not have densities with respect to the Lebesgue measure.
> (...) We do conjecture that admissibility continues to hold, but a formal proof evades us
> at the present moment."

Here (23) is the exponential supermartingale `e_t = exp (∑_{i=1}^t X_i - t / 2)`.

## Strategy of the proof

Rather than perturbing a standard Gaussian `N(0, 1)` by collapsing an interval `(a, b)` to an
atom at its conditional mean `x̄` (Lemma 38 of the paper), we perturb a slightly shrunk
Gaussian `N(0, σ²)` with `σ² = 1 - exp(M²) * ε³` by replacing its mass on a mean-matched
interval `(a, b) ⊂ [-M, M]` of length `ε` around a two-sided support point `x̄` of the
improvement set `S_δ = {x : g x - f x ≥ δ}` with a *nonatomic* probability measure `ν`
supported on `S_δ ∩ (a, b)` having mean `x̄`.

The slight variance shrinkage `1 - σ² = exp(M²) * ε³` absorbs the entire MGF discrepancy
`p * (E_ν[exp(λ X)] - E[exp(λ X) | X ∈ (a, b)])` for *all* `λ ∈ ℝ` simultaneously, while
losing only `O(ε³)` in `E[f(X)]` compared to the `Ω(δ * ε)` gain on `S_δ`.

## Contents of this file

1. `two_sided_support_full_measure`: every finite nonatomic Borel measure on `ℝ` puts full
   measure on its two-sided support points.
2. `exists_nonatomic_mean_on_Ioo`: on any open interval `(a, b)` with `a < x̄ < b` and
   positive `μ`-mass on both `(a, x̄)` and `(x̄, b)`, there exists a nonatomic probability
   measure `ν ≪ μ` supported on `(a, b)` with mean `x̄`.
3. `exists_gaussian_interval_mean`: for any nondegenerate centered Gaussian `N(0, v)`, any
   `x̄ ∈ ℝ`, and any `ε > 0`, there exists `a ∈ (x̄ - ε, x̄)` such that the conditional mean
   of `N(0, v)` on `(a, a + ε)` equals `x̄`.
4. `perturb_isNonatomic1SubGaussian`: the perturbed measure `perturbMeasure v a ε ν` with
   `v = 1 - exp(M²) * ε³` is a nonatomic, centered, 1-subGaussian probability measure.
5. `perturb_integral_ge`: quantitative lower bound on `∫ h d(perturbMeasure v a ε ν)`.
6. `subgaussian_eprocess_admissible_one_step`: admissibility of `e_1 = exp(X_1 - 1/2)` for all
   nonatomic centered 1-subGaussian laws.
7. `subgaussian_eprocess_admissible_one_step_randomized`: extension allowing an independent
   randomization device `U`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace SubgaussianNonatomic

/-- Single-step factor `f(x) = exp(x - 1/2)` of the subGaussian supermartingale (23). -/
def f (x : ℝ) : ℝ := Real.exp (x - 1 / 2)

lemma f_pos (x : ℝ) : 0 < f x := Real.exp_pos _

lemma f_nonneg (x : ℝ) : 0 ≤ f x := (f_pos x).le

lemma measurable_f : Measurable f := by
  unfold f
  fun_prop

/-- A probability measure `μ` on `ℝ` is a centered, nonatomic, 1-subGaussian law:
it has no atoms, mean `0`, and its moment generating function satisfies
`∫ exp (l * x) dμ ≤ exp (l^2 / 2)` for all `l ∈ ℝ`. -/
structure IsNonatomic1SubGaussian (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  noAtoms : NullSingletonClass μ
  integrable_id : Integrable id μ
  integral_id_eq_zero : ∫ x, x ∂μ = 0
  integrable_exp_mul : ∀ l : ℝ, Integrable (fun x => Real.exp (l * x)) μ
  mgf_le : ∀ l : ℝ, ∫ x, Real.exp (l * x) ∂μ ≤ Real.exp (l ^ 2 / 2)

lemma IsNonatomic1SubGaussian.integrable_f {μ : Measure ℝ} (hμ : IsNonatomic1SubGaussian μ) :
    Integrable f μ := by
  have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
    ext x
    unfold f
    rw [← Real.exp_add]
    ring_nf
  rw [heq]
  exact (hμ.integrable_exp_mul 1).const_mul _

lemma IsNonatomic1SubGaussian.integral_f_le_one {μ : Measure ℝ} (hμ : IsNonatomic1SubGaussian μ) :
    ∫ x, f x ∂μ ≤ 1 := by
  have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
    ext x
    unfold f
    rw [← Real.exp_add]
    ring_nf
  rw [heq, integral_const_mul]
  calc Real.exp (-1 / 2) * ∫ x, Real.exp (1 * x) ∂μ
      ≤ Real.exp (-1 / 2) * Real.exp (1 ^ 2 / 2) := by
        gcongr
        exact hμ.mgf_le 1
    _ = Real.exp (-1 / 2 + 1 ^ 2 / 2) := (Real.exp_add _ _).symm
    _ = 1 := by norm_num

lemma integrable_id_gaussianReal (v : ℝ≥0) : Integrable id (gaussianReal 0 v) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  have h' := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1)
  refine (h.add h').mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h1 : x ≤ Real.exp (1 * x) := by
      rw [one_mul]; linarith [Real.add_one_le_exp x]
    linarith [Real.exp_pos ((-1 : ℝ) * x)]
  · push Not at hx
    rw [abs_of_neg hx]
    have h1 : -x ≤ Real.exp ((-1 : ℝ) * x) := by
      have : (-1 : ℝ) * x = -x := by ring
      rw [this]; linarith [Real.add_one_le_exp (-x)]
    linarith [Real.exp_pos ((1 : ℝ) * x)]

/-- Every centered Gaussian `N(0, v)` with `0 < v ≤ 1` is nonatomic, centered, and 1-subGaussian. -/
lemma gaussianReal_isNonatomic1SubGaussian {v : ℝ≥0} (hv0 : v ≠ 0) (hv1 : (v : ℝ) ≤ 1) :
    IsNonatomic1SubGaussian (gaussianReal 0 v) where
  isProb := inferInstance
  noAtoms := by
    constructor
    intro x
    exact gaussianReal_absolutelyContinuous 0 hv0 (Real.volume_singleton (a := x))
  integrable_id := integrable_id_gaussianReal v
  integral_id_eq_zero := by simp
  integrable_exp_mul := fun l => integrable_exp_mul_gaussianReal l
  mgf_le := fun l => by
    have hmgf := mgf_gaussianReal (μ := 0) (v := v) (p := gaussianReal 0 v) (X := id)
      (by simp) l
    change ∫ x, Real.exp (l * x) ∂gaussianReal 0 v ≤ Real.exp (l ^ 2 / 2)
    simpa [mgf] using hmgf.le.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg l]))

/-! ### Part 0: Elementary exponential Taylor bounds -/

/-- For all `u : ℝ`, `exp u - 1 - u ≤ u^2 / 2 * exp (max 0 u)`. -/
lemma exp_sub_one_sub_le (u : ℝ) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 * Real.exp (max 0 u) := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_right hu]
    have hmono' : MonotoneOn (fun t => Real.exp t * (t ^ 2 / 2 + t - 1) + 1) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have ht0 : 0 ≤ t := by
          rw [interior_Ici] at ht; exact ht.le
        have hd : deriv (fun s => Real.exp s * (s ^ 2 / 2 + s - 1) + 1) t =
            Real.exp t * (t ^ 2 / 2 + 2 * t) := by
          have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
          have h2 : HasDerivAt (fun s => s ^ 2 / 2 + s - 1) (t + 1) t := by
            have hpow : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
              have := (hasDerivAt_pow 2 t).div_const 2
              convert this using 1; norm_num
            have := (hpow.add (hasDerivAt_id t)).sub_const 1
            exact this
          have h3 : HasDerivAt (fun s => Real.exp s * (s ^ 2 / 2 + s - 1) + 1)
              (Real.exp t * (t ^ 2 / 2 + t - 1) + Real.exp t * (t + 1)) t :=
            (h1.mul h2).add_const 1
          rw [h3.deriv]; ring
        rw [hd]
        positivity
    have hmono : MonotoneOn (fun t => t ^ 2 / 2 * Real.exp t - (Real.exp t - 1 - t)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have ht0 : 0 ≤ t := by
          rw [interior_Ici] at ht; exact ht.le
        have hd : deriv (fun s => s ^ 2 / 2 * Real.exp s - (Real.exp s - 1 - s)) t =
            Real.exp t * (t ^ 2 / 2 + t - 1) + 1 := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have := (hasDerivAt_pow 2 t).div_const 2
            convert this using 1; norm_num
          have h2 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
          have h3 : HasDerivAt (fun s => Real.exp s - 1 - s) (Real.exp t - 1) t :=
            ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
          have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.exp s - (Real.exp s - 1 - s))
              ((t * Real.exp t + t ^ 2 / 2 * Real.exp t) - (Real.exp t - 1)) t :=
            (h1.mul h2).sub h3
          rw [h4.deriv]; ring
        rw [hd]
        have h0 := hmono' (show (0 : ℝ) ∈ Ici 0 by simp) ht0 ht0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          add_zero, zero_sub, mul_neg, mul_one, Real.exp_zero, neg_add_cancel] at h0
        exact h0
    have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hu hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      Real.exp_zero, sub_self] at h0
    linarith
  · push Not at hu
    rw [max_eq_left hu.le, Real.exp_zero, mul_one]
    have hmono : MonotoneOn (fun t => t ^ 2 / 2 - (Real.exp (-t) - 1 + t)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : deriv (fun s => s ^ 2 / 2 - (Real.exp (-s) - 1 + s)) t =
            Real.exp (-t) - 1 + t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have := (hasDerivAt_pow 2 t).div_const 2
            convert this using 1; norm_num
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            have := HasDerivAt.exp (hasDerivAt_neg t)
            simpa using this
          have h3 : HasDerivAt (fun s => Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t :=
            (h2.sub_const 1).add (hasDerivAt_id t)
          have h4 : HasDerivAt (fun s => s ^ 2 / 2 - (Real.exp (-s) - 1 + s))
              (t - (-Real.exp (-t) + 1)) t := h1.sub h3
          rw [h4.deriv]; ring
        rw [hd]
        linarith [Real.add_one_le_exp (-t)]
    have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show 0 ≤ -u by linarith) (by linarith)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, sub_self, add_zero, neg_neg] at h0
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [hsq] at h0
    linarith

/-- Second-order Taylor upper bound for `x ↦ exp (l * x)` on `[-M, M]` around `xbar`. -/
lemma exp_mul_taylor_upper {l xbar M ε x : ℝ} (hε : 0 ≤ ε)
    (hxbar : |xbar| ≤ M) (hx : |x| ≤ M) (hdist : |x - xbar| ≤ ε) :
    Real.exp (l * x) - Real.exp (l * xbar) - l * Real.exp (l * xbar) * (x - xbar) ≤
      l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by
  have h1 := exp_sub_one_sub_le (l * (x - xbar))
  have hfac : Real.exp (l * x) - Real.exp (l * xbar) - l * Real.exp (l * xbar) * (x - xbar) =
      Real.exp (l * xbar) * (Real.exp (l * (x - xbar)) - 1 - l * (x - xbar)) := by
    have : Real.exp (l * x) = Real.exp (l * xbar) * Real.exp (l * (x - xbar)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [hfac]
  have hmax : l * xbar + max 0 (l * (x - xbar)) ≤ |l| * M := by
    by_cases h : l * (x - xbar) ≤ 0
    · rw [max_eq_left h, add_zero]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxbar (abs_nonneg l))
    · push Not at h
      rw [max_eq_right h.le]
      have : l * xbar + l * (x - xbar) = l * x := by ring
      rw [this]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg l))
  have hsq : (l * (x - xbar)) ^ 2 ≤ l ^ 2 * ε ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
    nlinarith [abs_nonneg (x - xbar), sq_abs (x - xbar)]
  calc Real.exp (l * xbar) * (Real.exp (l * (x - xbar)) - 1 - l * (x - xbar))
      ≤ Real.exp (l * xbar) * ((l * (x - xbar)) ^ 2 / 2 * Real.exp (max 0 (l * (x - xbar)))) := by
        gcongr
    _ = (l * (x - xbar)) ^ 2 / 2 * Real.exp (l * xbar + max 0 (l * (x - xbar))) := by
        rw [Real.exp_add]; ring
    _ ≤ (l ^ 2 * ε ^ 2) / 2 * Real.exp (|l| * M) := by
        gcongr
    _ = l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by ring

/-- Jensen's inequality for `x ↦ exp (l * x)` under a probability measure. -/
lemma exp_mul_integral_le_integral_exp_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (l : ℝ) (hid : Integrable id μ) (hexp : Integrable (fun x => Real.exp (l * x)) μ) :
    Real.exp (l * ∫ x, x ∂μ) ≤ ∫ x, Real.exp (l * x) ∂μ := by
  have h1 : l * ∫ x, x ∂μ = ∫ x, l * x ∂μ := (integral_const_mul l id).symm
  rw [h1]
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (by filter_upwards with _; simp) (hid.const_mul l) hexp

/-! ### Part 1: Two-sided support points of a finite nonatomic Borel measure -/

/-- A point `x ∈ ℝ` is a two-sided support point of `μ` if every open interval `(x - r, x)`
and `(x, x + r)` with `r > 0` has strictly positive `μ`-measure. -/
def twoSidedSupport (μ : Measure ℝ) : Set ℝ :=
  {x : ℝ | ∀ r : ℝ, 0 < r → 0 < μ (Ioo (x - r) x) ∧ 0 < μ (Ioo x (x + r))}

lemma measure_left_null_eq_zero (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo (x - r) x) = 0} = 0 := by
  let L : ℚ → Set ℝ := fun q => {x : ℝ | (q : ℝ) < x ∧ μ (Ioo (q : ℝ) x) = 0}
  have hsub : {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo (x - r) x) = 0} ⊆ ⋃ q : ℚ, L q := by
    intro x ⟨r, hr, hμr⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - r < x by linarith)
    refine mem_iUnion.mpr ⟨q, hq2, ?_⟩
    exact measure_mono_null (Ioo_subset_Ioo hq1.le le_rfl) hμr
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  by_cases hne : (L q).Nonempty
  · by_cases hbdd : BddAbove (L q)
    · let s := sSup (L q)
      have hs_eq : μ (Ioo (q : ℝ) s) = 0 := by
        obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hne hbdd
        have hIoo_sub : Ioo (q : ℝ) s ⊆ ⋃ n : ℕ, Ioo (q : ℝ) (u n) := by
          intro x ⟨hxq, hxs⟩
          have hev := (tendsto_order.mp hu_tend).1 x hxs
          obtain ⟨n, hn⟩ := hev.exists
          exact mem_iUnion.mpr ⟨n, hxq, hn⟩
        exact measure_mono_null hIoo_sub (measure_iUnion_null fun n => (hu_mem n).2)
      have hLsub : L q ⊆ Ioo (q : ℝ) s ∪ {s} := by
        intro x hx
        rcases eq_or_lt_of_le (le_csSup hbdd hx) with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hx.1, hlt⟩
      exact measure_mono_null hLsub (measure_union_null hs_eq (measure_singleton s))
    · have hLsub : L q ⊆ ⋃ n : ℕ, Ioo (q : ℝ) (q + n : ℝ) := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_gt (x - q)
        exact mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
      refine measure_mono_null hLsub (measure_iUnion_null fun n => ?_)
      have hnotub : ¬ (∀ y ∈ L q, y ≤ (q : ℝ) + n) := by
        intro h; exact hbdd ⟨(q : ℝ) + n, h⟩
      push Not at hnotub
      obtain ⟨y, hy, hyn⟩ := hnotub
      exact measure_mono_null (Ioo_subset_Ioo le_rfl hyn.le) hy.2
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

lemma measure_right_null_eq_zero (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo x (x + r)) = 0} = 0 := by
  let R : ℚ → Set ℝ := fun q => {x : ℝ | x < (q : ℝ) ∧ μ (Ioo x (q : ℝ)) = 0}
  have hsub : {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo x (x + r)) = 0} ⊆ ⋃ q : ℚ, R q := by
    intro x ⟨r, hr, hμr⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
    refine mem_iUnion.mpr ⟨q, hq1, ?_⟩
    exact measure_mono_null (Ioo_subset_Ioo le_rfl hq2.le) hμr
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  by_cases hne : (R q).Nonempty
  · by_cases hbdd : BddBelow (R q)
    · let s := sInf (R q)
      have hs_eq : μ (Ioo s (q : ℝ)) = 0 := by
        obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
        have hIoo_sub : Ioo s (q : ℝ) ⊆ ⋃ n : ℕ, Ioo (u n) (q : ℝ) := by
          intro x ⟨hxs, hxq⟩
          have hev := (tendsto_order.mp hu_tend).2 x hxs
          obtain ⟨n, hn⟩ := hev.exists
          exact mem_iUnion.mpr ⟨n, hn, hxq⟩
        exact measure_mono_null hIoo_sub (measure_iUnion_null fun n => (hu_mem n).2)
      have hRsub : R q ⊆ Ioo s (q : ℝ) ∪ {s} := by
        intro x hx
        rcases eq_or_lt_of_le (csInf_le hbdd hx) with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, hx.1⟩
      exact measure_mono_null hRsub (measure_union_null hs_eq (measure_singleton s))
    · have hRsub : R q ⊆ ⋃ n : ℕ, Ioo ((q : ℝ) - n) (q : ℝ) := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_gt ((q : ℝ) - x)
        exact mem_iUnion.mpr ⟨n, by linarith, hx.1⟩
      refine measure_mono_null hRsub (measure_iUnion_null fun n => ?_)
      have hnotlb : ¬ (∀ y ∈ R q, (q : ℝ) - n ≤ y) := by
        intro h; exact hbdd ⟨(q : ℝ) - n, h⟩
      push Not at hnotlb
      obtain ⟨y, hy, hyn⟩ := hnotlb
      exact measure_mono_null (Ioo_subset_Ioo hyn.le le_rfl) hy.2
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Every nonatomic measure on `ℝ` puts full measure on its two-sided support points. -/
theorem two_sided_support_full_measure (μ : Measure ℝ) [NullSingletonClass μ] :
    μ (twoSidedSupport μ)ᶜ = 0 := by
  have hsub : (twoSidedSupport μ)ᶜ ⊆
      {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo (x - r) x) = 0} ∪
      {x : ℝ | ∃ r : ℝ, 0 < r ∧ μ (Ioo x (x + r)) = 0} := by
    intro x hx
    simp only [twoSidedSupport, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or,
      not_lt, nonpos_iff_eq_zero] at hx
    rcases hx with ⟨r, hr, h | h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  exact measure_mono_null hsub
    (measure_union_null (measure_left_null_eq_zero μ) (measure_right_null_eq_zero μ))

/-! ### Part 2: Nonatomic probability measure on `(a, b)` with prescribed mean -/

/-- Given a finite nonatomic measure `μ` on `ℝ` and `a < xbar < b` with positive `μ`-mass
on both `(a, xbar)` and `(xbar, b)`, there exists a nonatomic probability measure `ν ≪ μ`
supported on `(a, b)` with mean `xbar`. -/
theorem exists_nonatomic_mean_on_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a xbar b : ℝ} (ha : a < xbar) (hb : xbar < b)
    (hL : 0 < μ (Ioo a xbar)) (hR : 0 < μ (Ioo xbar b)) :
    ∃ ν : Measure ℝ,
      IsProbabilityMeasure ν ∧
      NullSingletonClass ν ∧
      ν (Ioo a b)ᶜ = 0 ∧
      ν ≪ μ ∧
      Integrable id ν ∧
      ∫ x, x ∂ν = xbar := by
  let pL : ℝ≥0∞ := μ (Ioo a xbar)
  let pR : ℝ≥0∞ := μ (Ioo xbar b)
  have hpL_ne_top : pL ≠ ∞ := measure_ne_top μ _
  have hpR_ne_top : pR ≠ ∞ := measure_ne_top μ _
  have hpL_ne_zero : pL ≠ 0 := hL.ne'
  have hpR_ne_zero : pR ≠ 0 := hR.ne'
  let νL : Measure ℝ := pL⁻¹ • μ.restrict (Ioo a xbar)
  let νR : Measure ℝ := pR⁻¹ • μ.restrict (Ioo xbar b)
  haveI hProbL : IsProbabilityMeasure νL := by
    constructor
    simp [νL, pL, ENNReal.inv_mul_cancel hpL_ne_zero hpL_ne_top]
  haveI hProbR : IsProbabilityMeasure νR := by
    constructor
    simp [νR, pR, ENNReal.inv_mul_cancel hpR_ne_zero hpR_ne_top]
  haveI hNoAtomL : NullSingletonClass νL := by
    constructor; intro x
    have h0 : μ ({x} ∩ Ioo a xbar) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [νL, Measure.restrict_apply (measurableSet_singleton x), h0]
  haveI hNoAtomR : NullSingletonClass νR := by
    constructor; intro x
    have h0 : μ ({x} ∩ Ioo xbar b) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [νR, Measure.restrict_apply (measurableSet_singleton x), h0]
  have hSuppL : νL (Ioo a xbar)ᶜ = 0 := by
    simp [νL, Measure.restrict_apply measurableSet_Ioo.compl]
  have hSuppR : νR (Ioo xbar b)ᶜ = 0 := by
    simp [νR, Measure.restrict_apply measurableSet_Ioo.compl]
  have hIntL : Integrable id νL := by
    refine (integrable_const (max |a| |xbar|)).mono' measurable_id.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂νL, x ∈ Ioo a xbar := by
      rw [ae_iff]; exact hSuppL
    filter_upwards [hae] with x hx
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self xbar, le_max_left |a| |xbar|,
      le_max_right |a| |xbar|, hx.1, hx.2]
  have hIntR : Integrable id νR := by
    refine (integrable_const (max |xbar| |b|)).mono' measurable_id.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂νR, x ∈ Ioo xbar b := by
      rw [ae_iff]; exact hSuppR
    filter_upwards [hae] with x hx
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le xbar, le_abs_self b, le_max_left |xbar| |b|,
      le_max_right |xbar| |b|, hx.1, hx.2]
  let mL : ℝ := ∫ x, x ∂νL
  let mR : ℝ := ∫ x, x ∂νR
  have hmL_lt : mL < xbar := by
    have hae : ∀ᵐ x ∂νL, x ∈ Ioo a xbar := by
      rw [ae_iff]; exact hSuppL
    have hae_pos : ∀ᵐ x ∂νL, 0 < xbar - x := hae.mono fun x hx => by linarith [hx.2]
    have hpos : 0 < ∫ x, (xbar - x) ∂νL := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h => h.le)
        ((integrable_const xbar).sub hIntL)).mpr ?_
      have h1 : νL {x | 0 < xbar - x} = 1 := by
        refine (prob_compl_eq_zero_iff (measurableSet_lt measurable_const
          (measurable_const.sub measurable_id))).mp ?_
        have h := ae_iff.mp hae_pos
        exact h
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = νL {x | 0 < xbar - x} := h1.symm
        _ ≤ νL (Function.support fun x => xbar - x) :=
            measure_mono fun x hx => ne_of_gt hx
    have heq : ∫ x, (xbar - x) ∂νL = xbar - mL := by
      change ∫ x, (xbar - id x) ∂νL = xbar - mL
      rw [integral_sub (integrable_const xbar) hIntL]
      simp [mL]
    linarith
  have hmR_gt : xbar < mR := by
    have hae : ∀ᵐ x ∂νR, x ∈ Ioo xbar b := by
      rw [ae_iff]; exact hSuppR
    have hae_pos : ∀ᵐ x ∂νR, 0 < x - xbar := hae.mono fun x hx => by linarith [hx.1]
    have hpos : 0 < ∫ x, (x - xbar) ∂νR := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h => h.le)
        (hIntR.sub (integrable_const xbar))).mpr ?_
      have h1 : νR {x | 0 < x - xbar} = 1 := by
        refine (prob_compl_eq_zero_iff (measurableSet_lt measurable_const
          (measurable_id.sub_const xbar))).mp ?_
        have h := ae_iff.mp hae_pos
        exact h
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = νR {x | 0 < x - xbar} := h1.symm
        _ ≤ νR (Function.support fun x => x - xbar) :=
            measure_mono fun x hx => ne_of_gt hx
    have heq : ∫ x, (x - xbar) ∂νR = mR - xbar := by
      change ∫ x, (id x - xbar) ∂νR = mR - xbar
      rw [integral_sub hIntR (integrable_const xbar)]
      simp [mR]
    linarith
  have hden : 0 < mR - mL := by linarith
  let θ : ℝ := (mR - xbar) / (mR - mL)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = (xbar - mL) / (mR - mL) := by simp [θ]; field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hden.le
  let ν : Measure ℝ := ENNReal.ofReal θ • νL + ENNReal.ofReal (1 - θ) • νR
  refine ⟨ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    simp [ν, ← ENNReal.ofReal_add hθ0 hθ1]
  · constructor; intro x
    simp [ν, measure_singleton x]
  · have hLsub : νL (Ioo a b)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (Ioo_subset_Ioo le_rfl hb.le)) hSuppL
    have hRsub : νR (Ioo a b)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (Ioo_subset_Ioo ha.le le_rfl)) hSuppR
    simp [ν, hLsub, hRsub]
  · intro s hs
    have h1 : νL s = 0 := by
      have : μ.restrict (Ioo a xbar) s = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hs])) (by simp)
      simp [νL, this]
    have h2 : νR s = 0 := by
      have : μ.restrict (Ioo xbar b) s = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hs])) (by simp)
      simp [νR, this]
    simp [ν, h1, h2]
  · exact (hIntL.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hIntR.smul_measure ENNReal.ofReal_ne_top)
  · change ∫ x, id x ∂(ENNReal.ofReal θ • νL + ENNReal.ofReal (1 - θ) • νR) = xbar
    rw [integral_add_measure (hIntL.smul_measure ENNReal.ofReal_ne_top)
        (hIntR.smul_measure ENNReal.ofReal_ne_top)]
    have hL_eq : ∫ x, id x ∂(ENNReal.ofReal θ • νL) = θ * mL := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hθ0, smul_eq_mul]; rfl
    have hR_eq : ∫ x, id x ∂(ENNReal.ofReal (1 - θ) • νR) = (1 - θ) * mR := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hθ1, smul_eq_mul]; rfl
    rw [hL_eq, hR_eq]
    simp [θ]; field_simp; ring

/-! ### Part 3: Truncated Gaussian mean matching -/

/-- For any nondegenerate centered Gaussian `N(0, v)`, any `xbar ∈ ℝ`, and any `ε > 0`,
there exists `a ∈ (xbar - ε, xbar)` such that the conditional mean of `N(0, v)` on
`(a, a + ε)` equals `xbar`. -/
theorem exists_gaussian_interval_mean {v : ℝ≥0} (hv0 : v ≠ 0) (xbar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, a ∈ Ioo (xbar - ε) xbar ∧
      ∫ x in Ioo a (a + ε), x ∂gaussianReal 0 v =
        xbar * (gaussianReal 0 v).real (Ioo a (a + ε)) := by
  let γ := gaussianReal 0 v
  let g : ℝ → ℝ := fun a => ∫ x in Ioo a (a + ε), (x - xbar) ∂γ
  have hInt : Integrable (fun x : ℝ => x - xbar) γ :=
    (integrable_id_gaussianReal v).sub (integrable_const xbar)
  have hcont : Continuous g := by
    have hEq : ∀ a, g a = ∫ x in a..(a + ε), (x - xbar) * gaussianPDFReal 0 v x := by
      intro a
      dsimp only [g, γ]
      rw [gaussianReal_of_var_ne_zero 0 hv0,
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
          (by filter_upwards with x; exact gaussianPDF_lt_top) (fun x => x - xbar) measurableSet_Ioo]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : a ≤ a + ε)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      change (gaussianPDF 0 v x).toReal * (x - xbar) = (x - xbar) * gaussianPDFReal 0 v x
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
    have hφcont : Continuous (fun x => (x - xbar) * gaussianPDFReal 0 v x) := by
      unfold gaussianPDFReal; fun_prop
    have hEq_fun : g = fun a => (∫ x in (0 : ℝ)..(a + ε), (x - xbar) * gaussianPDFReal 0 v x) -
        ∫ x in (0 : ℝ)..a, (x - xbar) * gaussianPDFReal 0 v x := by
      ext a
      rw [hEq a]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hφcont.intervalIntegrable 0 a) (hφcont.intervalIntegrable a (a + ε))
      linarith
    rw [hEq_fun]
    exact ((intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => hφcont.intervalIntegrable a b) 0).comp
      (continuous_id.add continuous_const)).sub
      (intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => hφcont.intervalIntegrable a b) 0)
  have hleft : g (xbar - ε) < 0 := by
    simp only [g]
    have heq : ∫ x in Ioo (xbar - ε) (xbar - ε + ε), (x - xbar) ∂γ =
        - ∫ x in Ioo (xbar - ε) xbar, (xbar - x) ∂γ := by
      rw [show xbar - ε + ε = xbar by ring, ← integral_neg]
      congr 1; ext x; ring
    rw [heq, neg_lt_zero]
    dsimp only [γ]
    rw [gaussianReal_of_var_ne_zero 0 hv0,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
        (by filter_upwards with x; exact gaussianPDF_lt_top) (fun x => xbar - x) measurableSet_Ioo]
    have hpos : 0 < ∫ x in Ioo (xbar - ε) xbar, (xbar - x) * gaussianPDFReal 0 v x := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : xbar - ε ≤ xbar)]
      refine intervalIntegral.integral_pos (by linarith : xbar - ε < xbar) ?_ ?_ ?_
      · have : Continuous (fun x => (xbar - x) * gaussianPDFReal 0 v x) := by
          unfold gaussianPDFReal; fun_prop
        exact this.continuousOn
      · intro x hx
        exact mul_nonneg (by linarith [hx.2]) (gaussianPDFReal_nonneg 0 v x)
      · exact ⟨xbar - ε / 2, ⟨by linarith, by linarith⟩,
          mul_pos (by linarith) (gaussianPDFReal_pos 0 v _ hv0)⟩
    convert hpos using 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    change (gaussianPDF 0 v x).toReal * (xbar - x) = (xbar - x) * gaussianPDFReal 0 v x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
  have hright : 0 < g xbar := by
    dsimp only [g, γ]
    rw [gaussianReal_of_var_ne_zero 0 hv0,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
        (by filter_upwards with x; exact gaussianPDF_lt_top) (fun x => x - xbar) measurableSet_Ioo]
    have hpos : 0 < ∫ x in Ioo xbar (xbar + ε), (x - xbar) * gaussianPDFReal 0 v x := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : xbar ≤ xbar + ε)]
      refine intervalIntegral.integral_pos (by linarith : xbar < xbar + ε) ?_ ?_ ?_
      · have : Continuous (fun x => (x - xbar) * gaussianPDFReal 0 v x) := by
          unfold gaussianPDFReal; fun_prop
        exact this.continuousOn
      · intro x hx
        exact mul_nonneg (by linarith [hx.1]) (gaussianPDFReal_nonneg 0 v x)
      · exact ⟨xbar + ε / 2, ⟨by linarith, by linarith⟩,
          mul_pos (by linarith) (gaussianPDFReal_pos 0 v _ hv0)⟩
    convert hpos using 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    change (gaussianPDF 0 v x).toReal * (x - xbar) = (x - xbar) * gaussianPDFReal 0 v x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Ioo (by linarith : xbar - ε ≤ xbar)
    hcont.continuousOn ⟨hleft, hright⟩
  refine ⟨a, ha_mem, ?_⟩
  dsimp only [g] at ha_eq
  have hsub := integral_sub (μ := γ.restrict (Ioo a (a + ε)))
    (integrable_id_gaussianReal v).integrableOn
    (integrable_const xbar).integrableOn
  change ∫ x in Ioo a (a + ε), (x - xbar) ∂γ =
    ∫ x in Ioo a (a + ε), x ∂γ - ∫ _ in Ioo a (a + ε), xbar ∂γ at hsub
  rw [hsub] at ha_eq
  simp only [setIntegral_const, smul_eq_mul] at ha_eq
  linarith

/-! ### Part 4: Shrunk Gaussian perturbation is nonatomic, centered, and 1-subGaussian -/

/-- Perturb `N(0, v)` by replacing its mass on `(a, a + ε)` with the measure `ν` scaled by
the Gaussian mass of `(a, a + ε)`. -/
def perturbMeasure (v : ℝ≥0) (a ε : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (gaussianReal 0 v).restrict (Ioo a (a + ε))ᶜ +
    (gaussianReal 0 v (Ioo a (a + ε))) • ν

/-- Upper and lower bounds on the Gaussian mass of `(a, a + ε) ⊂ [-M, M]` when `1/2 ≤ v ≤ 1`. -/
lemma gaussianReal_Ioo_bounds {v : ℝ≥0} {a ε M : ℝ}
    (hv_lo : (1 : ℝ) / 2 ≤ (v : ℝ)) (hv_hi : (v : ℝ) ≤ 1)
    (hε : 0 < ε) (hsub : Ioo a (a + ε) ⊆ Icc (-M) M) (hM : 0 ≤ M) :
    Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi) * ε ≤ (gaussianReal 0 v).real (Ioo a (a + ε)) ∧
    (gaussianReal 0 v).real (Ioo a (a + ε)) ≤ ε := by
  have hv0 : v ≠ 0 := by
    intro h; subst h; norm_num at hv_lo
  have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 v x =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    intro x
    simp [gaussianPDFReal]
  have hmeas_eq : (gaussianReal 0 v).real (Ioo a (a + ε)) =
      ∫ x in Ioo a (a + ε), gaussianPDFReal 0 v x := by
    have hφ_meas : AEStronglyMeasurable (gaussianPDFReal 0 v) (volume.restrict (Ioo a (a + ε))) :=
      (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 v)).aestronglyMeasurable
    rw [Measure.real, gaussianReal_of_var_ne_zero 0 hv0,
      withDensity_apply _ measurableSet_Ioo]
    simp_rw [gaussianPDF]
    exact (integral_eq_lintegral_of_nonneg_ae
      (by filter_upwards with x; exact gaussianPDFReal_nonneg 0 v x) hφ_meas).symm
  have hφ_int : IntegrableOn (gaussianPDFReal 0 v) (Ioo a (a + ε)) volume := by
    have hcont : Continuous (gaussianPDFReal 0 v) := by unfold gaussianPDFReal; fun_prop
    exact (hcont.continuousOn.integrableOn_Icc (a := a) (b := a + ε)).mono_set Ioo_subset_Icc_self
  constructor
  · rw [hmeas_eq]
    have hlow : ∀ x ∈ Ioo a (a + ε),
        Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi) ≤ gaussianPDFReal 0 v x := by
      intro x hx
      rw [hpdf_eq x]
      have hxM : x ^ 2 ≤ M ^ 2 := by
        have := hsub hx
        nlinarith [this.1, this.2]
      have hexp : Real.exp (-M ^ 2) ≤ Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hv2 : 1 ≤ 2 * (v : ℝ) := by linarith
        calc -M ^ 2 ≤ -x ^ 2 := by linarith
          _ ≤ -x ^ 2 / (2 * (v : ℝ)) := by
              rw [le_div_iff₀ (by linarith)]
              nlinarith [sq_nonneg x]
      have hsq : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ Real.sqrt (2 * Real.pi) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      calc Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi)
          = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
            gcongr
    have hvol : volume.real (Ioo a (a + ε)) = ε := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hε.le]
    calc Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi) * ε
        = ∫ _ in Ioo a (a + ε), (Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi)) := by
          simp [hvol, mul_comm]
      _ ≤ ∫ x in Ioo a (a + ε), gaussianPDFReal 0 v x :=
          setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioo]))
            hφ_int measurableSet_Ioo hlow
  · rw [hmeas_eq]
    have hup : ∀ x ∈ Ioo a (a + ε), gaussianPDFReal 0 v x ≤ 1 := by
      intro x _
      rw [hpdf_eq x]
      have h1 : Real.exp (-x ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by linarith)
      have h2 : 1 ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_gt_three]
      calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
          ≤ 1⁻¹ * 1 := by gcongr
        _ = 1 := by norm_num
    have hvol : volume.real (Ioo a (a + ε)) = ε := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hε.le]
    calc ∫ x in Ioo a (a + ε), gaussianPDFReal 0 v x
        ≤ ∫ _ in Ioo a (a + ε), (1 : ℝ) :=
          setIntegral_mono_on hφ_int (integrableOn_const (hs := by simp [Real.volume_Ioo]))
            measurableSet_Ioo hup
      _ = ε := by simp [hvol]

/-- Key theorem: replacing `N(0, v)` with `v = 1 - exp(M²) * ε³` on a mean-matched interval
`(a, a + ε) ⊂ [-M, M]` by any nonatomic probability measure `ν` supported on `(a, a + ε)`
with the same mean `xbar` yields a nonatomic, centered, 1-subGaussian probability measure. -/
theorem perturb_isNonatomic1SubGaussian {R ε xbar a : ℝ} {ν : Measure ℝ}
    (hR : 0 ≤ R) (hxbar : xbar ∈ Icc (-R) R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (ha_mem : a ∈ Ioo (xbar - ε) xbar)
    (hmean_match : ∫ x in Ioo a (a + ε), x ∂gaussianReal 0 ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩ =
      xbar * (gaussianReal 0 ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩).real (Ioo a (a + ε)))
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν_supp : ν (Ioo a (a + ε))ᶜ = 0)
    (hν_int : Integrable id ν)
    (hν_mean : ∫ x, x ∂ν = xbar) :
    IsNonatomic1SubGaussian
      (perturbMeasure ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩ a ε ν) := by
  let M : ℝ := R + 1
  have hM : 0 ≤ M := by linarith
  let v : ℝ≥0 := ⟨1 - Real.exp (M ^ 2) * ε ^ 3, by linarith⟩
  have hv_lo : (1 : ℝ) / 2 ≤ (v : ℝ) := by change (1 : ℝ) / 2 ≤ 1 - Real.exp (M ^ 2) * ε ^ 3; linarith
  have hv_hi : (v : ℝ) ≤ 1 := by
    change 1 - Real.exp (M ^ 2) * ε ^ 3 ≤ 1
    nlinarith [Real.exp_pos (M ^ 2), pow_nonneg hε0.le 3]
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  let γ := gaussianReal 0 v
  let A : Set ℝ := Ioo a (a + ε)
  have hA_meas : MeasurableSet A := measurableSet_Ioo
  have hsub : A ⊆ Icc (-M) M := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, ha_mem.1, ha_mem.2, hxbar.1, hxbar.2]
  have hxbar_M : |xbar| ≤ M := abs_le.mpr ⟨by linarith [hxbar.1], by linarith [hxbar.2]⟩
  have hA_dist : ∀ x ∈ A, |x| ≤ M ∧ |x - xbar| ≤ ε := by
    intro x hx
    refine ⟨abs_le.mpr (hsub hx), abs_le.mpr ?_⟩
    constructor <;> linarith [hx.1, hx.2, ha_mem.1, ha_mem.2]
  have hp_bounds := gaussianReal_Ioo_bounds hv_lo hv_hi hε0 hsub hM
  have hp_ne_top : γ A ≠ ∞ := measure_ne_top γ A
  have hp_pos : 0 < γ.real A := by
    refine lt_of_lt_of_le ?_ hp_bounds.1
    positivity
  have hγ_sub := gaussianReal_isNonatomic1SubGaussian hv0 hv_hi
  haveI hγ_noatom : NullSingletonClass γ := hγ_sub.noAtoms
  have hν_ae : ∀ᵐ x ∂ν, x ∈ A := by rw [ae_iff]; exact hν_supp
  refine
    { isProb := by
        constructor
        change ((γ.restrict Aᶜ + (γ A) • ν) univ) = 1
        simp only [Measure.add_apply, Measure.restrict_apply_univ,
          Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [add_comm, measure_add_measure_compl hA_meas, measure_univ]
      noAtoms := by
        constructor; intro x
        change ((γ.restrict Aᶜ + (γ A) • ν) {x}) = 0
        have h0 : γ ({x} ∩ Aᶜ) = 0 :=
          measure_mono_null inter_subset_left (measure_singleton x)
        simp [Measure.restrict_apply (measurableSet_singleton x), h0, measure_singleton x]
      integrable_id := by
        exact (hγ_sub.integrable_id.restrict).add_measure (hν_int.smul_measure hp_ne_top)
      integral_id_eq_zero := by
        change ∫ x, id x ∂(γ.restrict Aᶜ + (γ A) • ν) = 0
        rw [integral_add_measure hγ_sub.integrable_id.restrict (hν_int.smul_measure hp_ne_top),
          integral_smul_measure, smul_eq_mul]
        change ∫ x in Aᶜ, x ∂γ + γ.real A * ∫ x, x ∂ν = 0
        rw [hν_mean, show γ.real A * xbar = ∫ x in A, x ∂γ by rw [hmean_match, mul_comm]]
        have htot : ∫ x in A, x ∂γ + ∫ x in Aᶜ, x ∂γ = ∫ x, x ∂γ := by
          exact integral_add_compl hA_meas hγ_sub.integrable_id
        linarith [hγ_sub.integral_id_eq_zero]
      integrable_exp_mul := fun l => by
        have hν_exp : Integrable (fun x => Real.exp (l * x)) ν := by
          refine (integrable_const (Real.exp (|l| * M))).mono'
            (by fun_prop : Measurable (fun x => Real.exp (l * x))).aestronglyMeasurable ?_
          filter_upwards [hν_ae] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          exact (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_dist x hx).1 (abs_nonneg l))
        exact (hγ_sub.integrable_exp_mul l).restrict.add_measure (hν_exp.smul_measure hp_ne_top)
      mgf_le := fun l => by
        have hν_exp : Integrable (fun x => Real.exp (l * x)) ν := by
          refine (integrable_const (Real.exp (|l| * M))).mono'
            (by fun_prop : Measurable (fun x => Real.exp (l * x))).aestronglyMeasurable ?_
          filter_upwards [hν_ae] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          exact (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_dist x hx).1 (abs_nonneg l))
        change ∫ x, Real.exp (l * x) ∂(γ.restrict Aᶜ + (γ A) • ν) ≤ Real.exp (l ^ 2 / 2)
        rw [integral_add_measure (hγ_sub.integrable_exp_mul l).restrict
            (hν_exp.smul_measure hp_ne_top),
          integral_smul_measure, smul_eq_mul]
        have hdecomp : ∫ x in Aᶜ, Real.exp (l * x) ∂γ =
            ∫ x, Real.exp (l * x) ∂γ - ∫ x in A, Real.exp (l * x) ∂γ := by
          have := integral_add_compl hA_meas (hγ_sub.integrable_exp_mul l)
          linarith
        rw [hdecomp]
        have hγ_mgf : ∫ x, Real.exp (l * x) ∂γ = Real.exp (l ^ 2 * (v : ℝ) / 2) := by
          have := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) l
          change ∫ x, Real.exp (l * x) ∂γ = _ at this
          rw [this]; congr 1; ring
        -- Jensen lower bound on E_γ[exp(l*X) | A]
        have hp_ne_zero : γ A ≠ 0 := by
          intro h0
          have : γ.real A = 0 := by simp [Measure.real, h0]
          linarith
        let γA : Measure ℝ := (γ A)⁻¹ • γ.restrict A
        haveI hProbA : IsProbabilityMeasure γA := by
          constructor
          simp [γA, ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top]
        have hγA_mean : ∫ x, x ∂γA = xbar := by
          rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hmean_match]
          change (γ.real A)⁻¹ * (xbar * γ.real A) = xbar
          field_simp [hp_pos.ne']
        have hγA_jensen : Real.exp (l * xbar) ≤ (γ.real A)⁻¹ * ∫ x in A, Real.exp (l * x) ∂γ := by
          have hj := exp_mul_integral_le_integral_exp_mul (μ := γA) l
            (hγ_sub.integrable_id.restrict.smul_measure (ENNReal.inv_ne_top.mpr (by
              intro h0; simp [Measure.real, h0] at hp_pos)))
            ((hγ_sub.integrable_exp_mul l).restrict.smul_measure (ENNReal.inv_ne_top.mpr (by
              intro h0; simp [Measure.real, h0] at hp_pos)))
          rw [hγA_mean] at hj
          simpa [γA, integral_smul_measure, ENNReal.toReal_inv, Measure.real] using hj
        have hA_lower : γ.real A * Real.exp (l * xbar) ≤ ∫ x in A, Real.exp (l * x) ∂γ := by
          calc γ.real A * Real.exp (l * xbar)
              ≤ γ.real A * ((γ.real A)⁻¹ * ∫ x in A, Real.exp (l * x) ∂γ) := by gcongr
            _ = ∫ x in A, Real.exp (l * x) ∂γ := by field_simp [hp_pos.ne']
        -- Taylor upper bound on E_ν[exp(l*X)]
        have hν_upper : ∫ x, Real.exp (l * x) ∂ν ≤
            Real.exp (l * xbar) + l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by
          have hpt : ∀ᵐ x ∂ν, Real.exp (l * x) ≤
              Real.exp (l * xbar) + l * Real.exp (l * xbar) * (x - xbar) +
                l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by
            filter_upwards [hν_ae] with x hx
            linarith [exp_mul_taylor_upper (l := l) hε0.le hxbar_M (hA_dist x hx).1 (hA_dist x hx).2]
          have hIntRhs : Integrable (fun x =>
              Real.exp (l * xbar) + l * Real.exp (l * xbar) * (x - xbar) +
                l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) ν :=
            ((integrable_const _).add ((hν_int.sub (integrable_const _)).const_mul _)).add
              (integrable_const _)
          calc ∫ x, Real.exp (l * x) ∂ν
              ≤ ∫ x, (Real.exp (l * xbar) + l * Real.exp (l * xbar) * (x - xbar) +
                  l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) ∂ν :=
                integral_mono_ae hν_exp hIntRhs hpt
            _ = Real.exp (l * xbar) + l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by
                have hlin : Integrable (fun x => l * Real.exp (l * xbar) * (x - xbar)) ν :=
                  (hν_int.sub (integrable_const _)).const_mul _
                have hzero : ∫ x, (x - xbar) ∂ν = 0 := by
                  have hsub := integral_sub hν_int (integrable_const xbar)
                  change ∫ x, (x - xbar) ∂ν = ∫ x, x ∂ν - ∫ _ : ℝ, xbar ∂ν at hsub
                  rw [hsub, hν_mean]; simp
                have h1 := integral_add (integrable_const (Real.exp (l * xbar))) hlin
                have h2 := integral_add ((integrable_const (Real.exp (l * xbar))).add hlin)
                  (integrable_const (l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2))
                change ∫ x, (Real.exp (l * xbar) + l * Real.exp (l * xbar) * (x - xbar) +
                    l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) ∂ν = _ at h2
                rw [h2]
                change ∫ x, (Real.exp (l * xbar) + l * Real.exp (l * xbar) * (x - xbar)) ∂ν + _ = _ at *
                rw [h1, integral_const_mul, hzero]
                simp
        -- Combine with AM-GM and 1 + u ≤ exp u
        have hamgm : |l| * M ≤ M ^ 2 + l ^ 2 * (v : ℝ) / 2 := by
          nlinarith [sq_nonneg (|l| / 2 - M), sq_abs l, sq_nonneg l]
        have hdiff_bound : (γ A).toReal * (∫ x, Real.exp (l * x) ∂ν - Real.exp (l * xbar)) ≤
            Real.exp (l ^ 2 / 2) - Real.exp (l ^ 2 * (v : ℝ) / 2) := by
          have hp_le : (γ A).toReal ≤ ε := hp_bounds.2
          have h1 : ∫ x, Real.exp (l * x) ∂ν - Real.exp (l * xbar) ≤
              l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2 := by linarith
          have h2 : (γ A).toReal * (l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) ≤
              l ^ 2 * (1 - (v : ℝ)) / 2 * Real.exp (l ^ 2 * (v : ℝ) / 2) := by
            have hv_eq : 1 - (v : ℝ) = Real.exp (M ^ 2) * ε ^ 3 := by
              change 1 - (1 - Real.exp (M ^ 2) * ε ^ 3) = _; ring
            rw [hv_eq]
            calc (γ A).toReal * (l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2)
                ≤ ε * (l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) := by gcongr
              _ = l ^ 2 * ε ^ 3 / 2 * Real.exp (|l| * M) := by ring
              _ ≤ l ^ 2 * ε ^ 3 / 2 * Real.exp (M ^ 2 + l ^ 2 * (v : ℝ) / 2) := by gcongr
              _ = l ^ 2 * (Real.exp (M ^ 2) * ε ^ 3) / 2 * Real.exp (l ^ 2 * (v : ℝ) / 2) := by
                  rw [Real.exp_add]; ring
          have h3 : l ^ 2 * (1 - (v : ℝ)) / 2 ≤ Real.exp (l ^ 2 * (1 - (v : ℝ)) / 2) - 1 := by
            linarith [Real.add_one_le_exp (l ^ 2 * (1 - (v : ℝ)) / 2)]
          calc (γ A).toReal * (∫ x, Real.exp (l * x) ∂ν - Real.exp (l * xbar))
              ≤ (γ A).toReal * (l ^ 2 / 2 * Real.exp (|l| * M) * ε ^ 2) := by gcongr
            _ ≤ l ^ 2 * (1 - (v : ℝ)) / 2 * Real.exp (l ^ 2 * (v : ℝ) / 2) := h2
            _ ≤ (Real.exp (l ^ 2 * (1 - (v : ℝ)) / 2) - 1) * Real.exp (l ^ 2 * (v : ℝ) / 2) := by
                gcongr
            _ = Real.exp (l ^ 2 / 2) - Real.exp (l ^ 2 * (v : ℝ) / 2) := by
                have he : Real.exp (l ^ 2 * (1 - (v : ℝ)) / 2) * Real.exp (l ^ 2 * (v : ℝ) / 2) =
                    Real.exp (l ^ 2 / 2) := by
                  rw [← Real.exp_add]; congr 1; ring
                linarith
        change ∫ x, Real.exp (l * x) ∂γ - ∫ x in A, Real.exp (l * x) ∂γ +
            (γ A).toReal * ∫ x, Real.exp (l * x) ∂ν ≤ Real.exp (l ^ 2 / 2)
        rw [hγ_mgf]
        have hA_lower' : (γ A).toReal * Real.exp (l * xbar) ≤ ∫ x in A, Real.exp (l * x) ∂γ :=
          hA_lower
        linarith }

/-! ### Part 5: Quantitative lower bound on the expectation under `perturbMeasure` -/

/-- Lower bound on `∫ h d(perturbMeasure ...)` when `h ≥ c * f` everywhere and `h ≥ c * f + δ`
on `S` with `ν Sᶜ = 0`. -/
theorem perturb_integral_ge {R ε xbar a c δ : ℝ} {ν : Measure ℝ} {h : ℝ → ℝ} {S : Set ℝ}
    (hR : 0 ≤ R) (hxbar : xbar ∈ Icc (-R) R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (ha_mem : a ∈ Ioo (xbar - ε) xbar)
    (hmean_match : ∫ x in Ioo a (a + ε), x ∂gaussianReal 0 ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩ =
      xbar * (gaussianReal 0 ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩).real (Ioo a (a + ε)))
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν_supp : ν (Ioo a (a + ε))ᶜ = 0)
    (hν_int : Integrable id ν)
    (hν_mean : ∫ x, x ∂ν = xbar)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h_int : Integrable h (perturbMeasure ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩ a ε ν))
    (h_ge : ∀ x, c * f x ≤ h x)
    (h_boost : ∀ x ∈ S, c * f x + δ ≤ h x)
    (hν_S : ν Sᶜ = 0) :
    c + Real.exp (-(R + 1) ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε -
        c * ((Real.exp ((R + 1) ^ 2) + Real.exp (R + 1 / 2)) / 2) * ε ^ 3 ≤
      ∫ x, h x ∂perturbMeasure ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩ a ε ν := by
  let M : ℝ := R + 1
  have hM : 0 ≤ M := by linarith
  let v : ℝ≥0 := ⟨1 - Real.exp (M ^ 2) * ε ^ 3, by linarith⟩
  have hv_lo : (1 : ℝ) / 2 ≤ (v : ℝ) := by change (1 : ℝ) / 2 ≤ 1 - Real.exp (M ^ 2) * ε ^ 3; linarith
  have hv_hi : (v : ℝ) ≤ 1 := by
    change 1 - Real.exp (M ^ 2) * ε ^ 3 ≤ 1
    nlinarith [Real.exp_pos (M ^ 2), pow_nonneg hε0.le 3]
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  let γ := gaussianReal 0 v
  let A : Set ℝ := Ioo a (a + ε)
  have hA_meas : MeasurableSet A := measurableSet_Ioo
  have hsub : A ⊆ Icc (-M) M := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, ha_mem.1, ha_mem.2, hxbar.1, hxbar.2]
  have hxbar_M : |xbar| ≤ M := abs_le.mpr ⟨by linarith [hxbar.1], by linarith [hxbar.2]⟩
  have hA_dist : ∀ x ∈ A, |x| ≤ M ∧ |x - xbar| ≤ ε := by
    intro x hx
    refine ⟨abs_le.mpr (hsub hx), abs_le.mpr ?_⟩
    constructor <;> linarith [hx.1, hx.2, ha_mem.1, ha_mem.2]
  have hp_bounds := gaussianReal_Ioo_bounds hv_lo hv_hi hε0 hsub hM
  have hp_ne_top : γ A ≠ ∞ := measure_ne_top γ A
  have hp_pos : 0 < γ.real A := lt_of_lt_of_le (by positivity) hp_bounds.1
  have hγ_sub := gaussianReal_isNonatomic1SubGaussian hv0 hv_hi
  have hν_ae : ∀ᵐ x ∂ν, x ∈ A := by rw [ae_iff]; exact hν_supp
  have hν_S_ae : ∀ᵐ x ∂ν, x ∈ S := by rw [ae_iff]; exact hν_S
  have hν_f : Integrable f ν := by
    refine (integrable_const (Real.exp (M - 1 / 2))).mono' measurable_f.aestronglyMeasurable ?_
    filter_upwards [hν_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (f_pos x)]
    apply Real.exp_le_exp.mpr
    linarith [(hsub hx).2]
  -- Split the integral of h under perturbMeasure
  have h_int_Ac : Integrable h (γ.restrict Aᶜ) :=
    (integrable_add_measure.mp h_int).1
  have h_int_ν : Integrable h ν := by
    have hsm := (integrable_add_measure.mp h_int).2
    have hp_ne_zero : γ A ≠ 0 := by
      intro h0
      have : γ.real A = 0 := by simp [Measure.real, h0]
      linarith
    exact (integrable_smul_measure hp_ne_zero hp_ne_top).mp hsm
  unfold perturbMeasure
  rw [integral_add_measure h_int_Ac (h_int_ν.smul_measure hp_ne_top),
    integral_smul_measure, smul_eq_mul]
  -- Lower bound on A^c: h ≥ c * f
  have hAc_ge : c * ∫ x in Aᶜ, f x ∂γ ≤ ∫ x in Aᶜ, h x ∂γ := by
    rw [← integral_const_mul]
    exact integral_mono (hγ_sub.integrable_f.const_mul c).restrict h_int_Ac h_ge
  -- Lower bound on ν: h ≥ c * f + δ
  have hν_ge : c * ∫ x, f x ∂ν + δ ≤ ∫ x, h x ∂ν := by
    calc c * ∫ x, f x ∂ν + δ
        = ∫ x, (c * f x + δ) ∂ν := by
          rw [integral_add (hν_f.const_mul c) (integrable_const δ), integral_const_mul]
          simp
      _ ≤ ∫ x, h x ∂ν :=
          integral_mono_ae ((hν_f.const_mul c).add (integrable_const δ)) h_int_ν
            (hν_S_ae.mono fun x hx => h_boost x hx)
  -- E_γ[f] = exp((v - 1) / 2) ≥ 1 - exp(M^2) * ε^3 / 2
  have hγ_f_eq : ∫ x, f x ∂γ = Real.exp (((v : ℝ) - 1) / 2) := by
    have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
      ext x; unfold f; rw [← Real.exp_add]; ring_nf
    rw [heq, integral_const_mul]
    have hmgf : ∫ x, Real.exp (1 * x) ∂γ = Real.exp ((v : ℝ) / 2) := by
      have := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
      change ∫ x, Real.exp (1 * x) ∂γ = _ at this
      rw [this]; congr 1; ring
    rw [hmgf, ← Real.exp_add]; congr 1; ring
  have hγ_f_lb : 1 - Real.exp (M ^ 2) * ε ^ 3 / 2 ≤ ∫ x, f x ∂γ := by
    rw [hγ_f_eq]
    have : ((v : ℝ) - 1) / 2 = -(Real.exp (M ^ 2) * ε ^ 3 / 2) := by
      change (1 - Real.exp (M ^ 2) * ε ^ 3 - 1) / 2 = _; ring
    rw [this]
    linarith [Real.add_one_le_exp (-(Real.exp (M ^ 2) * ε ^ 3 / 2))]
  -- Jensen lower bound on E_ν[f]
  have hν_f_lb : f xbar ≤ ∫ x, f x ∂ν := by
    have hj := exp_mul_integral_le_integral_exp_mul (μ := ν) 1 hν_int (by
      have heq : (fun x => Real.exp (1 * x)) = fun x => Real.exp (1 / 2) * f x := by
        ext x; unfold f; rw [← Real.exp_add]; ring_nf
      rw [heq]; exact hν_f.const_mul _)
    rw [hν_mean, one_mul] at hj
    have hfeq : ∫ x, f x ∂ν = Real.exp (-1 / 2) * ∫ x, Real.exp (1 * x) ∂ν := by
      have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
        ext x; unfold f; rw [← Real.exp_add]; ring_nf
      rw [heq, integral_const_mul]
    rw [hfeq]
    calc f xbar = Real.exp (-1 / 2) * Real.exp xbar := by unfold f; rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1 / 2) * ∫ x, Real.exp (1 * x) ∂ν := by gcongr
  -- Taylor upper bound on ∫_A f dγ
  have hγA_f_ub : ∫ x in A, f x ∂γ ≤
      γ.real A * (f xbar + Real.exp (R + 1 / 2) / 2 * ε ^ 2) := by
    have hpt : ∀ x ∈ A, f x ≤
        f xbar + f xbar * (x - xbar) + Real.exp (R + 1 / 2) / 2 * ε ^ 2 := by
      intro x hx
      have ht := exp_mul_taylor_upper (l := 1) hε0.le hxbar_M (hA_dist x hx).1 (hA_dist x hx).2
      have hf_eq : f x - f xbar - f xbar * (x - xbar) =
          Real.exp (-1 / 2) * (Real.exp (1 * x) - Real.exp (1 * xbar) -
            1 * Real.exp (1 * xbar) * (x - xbar)) := by
        unfold f
        have h1 : Real.exp (x - 1 / 2) = Real.exp (-1 / 2) * Real.exp (1 * x) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : Real.exp (xbar - 1 / 2) = Real.exp (-1 / 2) * Real.exp (1 * xbar) := by
          rw [← Real.exp_add]; ring_nf
        rw [h1, h2]; ring
      have hmul : Real.exp (-1 / 2) * (1 ^ 2 / 2 * Real.exp (|1| * M) * ε ^ 2) =
          Real.exp (R + 1 / 2) / 2 * ε ^ 2 := by
        have hM_eq : -1 / 2 + M = R + 1 / 2 := by unfold M; ring
        calc Real.exp (-1 / 2) * (1 ^ 2 / 2 * Real.exp (|1| * M) * ε ^ 2)
            = (Real.exp (-1 / 2) * Real.exp M) / 2 * ε ^ 2 := by simp; ring
          _ = Real.exp (-1 / 2 + M) / 2 * ε ^ 2 := by rw [← Real.exp_add]
          _ = Real.exp (R + 1 / 2) / 2 * ε ^ 2 := by rw [hM_eq]
      have := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-1 / 2)).le
      linarith
    have hIntRhs : IntegrableOn (fun x =>
        f xbar + f xbar * (x - xbar) + Real.exp (R + 1 / 2) / 2 * ε ^ 2) A γ :=
      ((integrable_const _).add (((integrable_id_gaussianReal v).sub (integrable_const _)).const_mul _)).add
        (integrable_const _) |>.integrableOn
    calc ∫ x in A, f x ∂γ
        ≤ ∫ x in A, (f xbar + f xbar * (x - xbar) + Real.exp (R + 1 / 2) / 2 * ε ^ 2) ∂γ :=
          setIntegral_mono_on hγ_sub.integrable_f.integrableOn hIntRhs hA_meas hpt
      _ = γ.real A * (f xbar + Real.exp (R + 1 / 2) / 2 * ε ^ 2) := by
          have hlin : IntegrableOn (fun x => f xbar * (x - xbar)) A γ :=
            (((integrable_id_gaussianReal v).sub (integrable_const _)).const_mul _).integrableOn
          have hzero : ∫ x in A, (x - xbar) ∂γ = 0 := by
            have hsub := integral_sub (μ := γ.restrict A)
              (integrable_id_gaussianReal v).integrableOn
              (integrable_const xbar).integrableOn
            change ∫ x in A, (x - xbar) ∂γ = ∫ x in A, x ∂γ - ∫ _ in A, xbar ∂γ at hsub
            rw [hsub, hmean_match]
            simp only [setIntegral_const, smul_eq_mul]
            change xbar * γ.real A - γ.real A * xbar = 0
            ring
          have h1 := integral_add (μ := γ.restrict A)
            ((integrable_const (f xbar) : Integrable _ γ).integrableOn (s := A)) hlin
          have h2 := integral_add (μ := γ.restrict A)
            (((integrable_const (f xbar) : Integrable _ γ).integrableOn (s := A)).add hlin)
            ((integrable_const (Real.exp (R + 1 / 2) / 2 * ε ^ 2) : Integrable _ γ).integrableOn (s := A))
          change ∫ x in A, (f xbar + f xbar * (x - xbar) +
              Real.exp (R + 1 / 2) / 2 * ε ^ 2) ∂γ = _ at h2
          rw [h2]
          change ∫ x in A, (f xbar + f xbar * (x - xbar)) ∂γ + _ = _
          rw [h1, integral_const_mul, hzero]
          simp [setIntegral_const, smul_eq_mul]
          ring
  -- Put everything together
  have hdecomp : ∫ x in Aᶜ, f x ∂γ = ∫ x, f x ∂γ - ∫ x in A, f x ∂γ := by
    have := integral_add_compl hA_meas hγ_sub.integrable_f; linarith
  have hp_lo_δ : Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε ≤ γ.real A * δ := by
    have := mul_le_mul_of_nonneg_right hp_bounds.1 hδ
    linarith
  have hp_hi_err : γ.real A * (Real.exp (R + 1 / 2) / 2 * ε ^ 2) ≤
      Real.exp (R + 1 / 2) / 2 * ε ^ 3 := by
    have := mul_le_mul_of_nonneg_right hp_bounds.2 (show 0 ≤ Real.exp (R + 1 / 2) / 2 * ε ^ 2 by positivity)
    linarith
  change _ ≤ ∫ x in Aᶜ, h x ∂γ + γ.real A * ∫ x, h x ∂ν
  calc c + Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε -
        c * ((Real.exp (M ^ 2) + Real.exp (R + 1 / 2)) / 2) * ε ^ 3
      ≤ c * (1 - Real.exp (M ^ 2) * ε ^ 3 / 2) + γ.real A * δ -
        c * (γ.real A * (Real.exp (R + 1 / 2) / 2 * ε ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hp_hi_err hc
          linarith
    _ ≤ c * (∫ x, f x ∂γ - ∫ x in A, f x ∂γ) + γ.real A * (c * f xbar + δ) := by
          have h1 := mul_le_mul_of_nonneg_left hγ_f_lb hc
          have h2 := mul_le_mul_of_nonneg_left hγA_f_ub hc
          linarith
    _ ≤ c * ∫ x in Aᶜ, f x ∂γ + γ.real A * (c * ∫ x, f x ∂ν + δ) := by
          rw [hdecomp]
          gcongr
    _ ≤ ∫ x in Aᶜ, h x ∂γ + γ.real A * ∫ x, h x ∂ν := by
          gcongr

/-! ### Part 6: Admissibility of `e_1 = exp(X_1 - 1/2)` over nonatomic 1-subGaussian laws -/

/-- **Main Theorem (one-step, non-randomized):**
The exponential supermartingale factor `f(x) = exp(x - 1/2)` is admissible for the class
of all nonatomic, centered, 1-subGaussian probability measures on `ℝ`. -/
theorem subgaussian_eprocess_admissible_one_step
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_valid : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q →
      Integrable g Q ∧ ∫ x, g x ∂Q ≤ 1)
    (hg_ge : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q → Q {x | g x < f x} = 0) :
    ∀ Q₁ : Measure ℝ, IsNonatomic1SubGaussian Q₁ → Q₁ {x | f x < g x} = 0 := by
  intro Q₁ hQ₁
  by_contra hpos
  have hQ₁_pos : 0 < Q₁ {x | f x < g x} := pos_iff_ne_zero.mpr hpos
  -- Step 1: find δ = 1/(n+1) > 0 and R : ℕ such that S := {x | f x + δ ≤ g x} ∩ [-R, R] has Q₁ S > 0
  have hcover : {x | f x < g x} ⊆
      ⋃ p : ℕ × ℕ, {x | f x + 1 / ((p.1 : ℝ) + 1) ≤ g x} ∩ Icc (-(p.2 : ℝ)) (p.2 : ℝ) := by
    intro x hx
    change f x < g x at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < g x - f x by linarith)
    obtain ⟨r, hr⟩ := exists_nat_ge |x|
    refine mem_iUnion.mpr ⟨(n, r), ?_, abs_le.mp hr⟩
    change f x + 1 / ((n : ℝ) + 1) ≤ g x
    linarith
  have hex_pair : ∃ p : ℕ × ℕ,
      0 < Q₁ ({x | f x + 1 / ((p.1 : ℝ) + 1) ≤ g x} ∩ Icc (-(p.2 : ℝ)) (p.2 : ℝ)) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ p : ℕ × ℕ,
        Q₁ ({x | f x + 1 / ((p.1 : ℝ) + 1) ≤ g x} ∩ Icc (-(p.2 : ℝ)) (p.2 : ℝ)) = 0 :=
      fun p => le_antisymm (hall p) (by simp)
    exact hQ₁_pos.ne' (measure_mono_null hcover (measure_iUnion_null hzero))
  obtain ⟨⟨n, r⟩, hS_pos⟩ := hex_pair
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let R : ℝ := r
  have hR : 0 ≤ R := Nat.cast_nonneg r
  let S : Set ℝ := {x | f x + δ ≤ g x} ∩ Icc (-R) R
  have hS_meas : MeasurableSet S :=
    (measurableSet_le (measurable_f.add measurable_const) hg_meas).inter measurableSet_Icc
  -- Step 2: define μ := Q₁.restrict S and pick a two-sided support point xbar ∈ [-R, R]
  let μ : Measure ℝ := Q₁.restrict S
  have hμ_fin : IsFiniteMeasure μ := by
    have := hQ₁.isProb
    dsimp [μ]; infer_instance
  have hμ_noatom : NullSingletonClass μ := by
    have := hQ₁.noAtoms
    constructor; intro x
    have h0 : Q₁ ({x} ∩ S) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [μ, Measure.restrict_apply (measurableSet_singleton x), h0]
  have hμ_supp_compl : μ Sᶜ = 0 := by
    simp [μ, Measure.restrict_apply hS_meas.compl]
  have hμ_good : (μ (twoSidedSupport μ ∩ S)ᶜ) = 0 := by
    rw [compl_inter]
    exact measure_union_null (two_sided_support_full_measure μ) hμ_supp_compl
  have hgood_nonempty : (twoSidedSupport μ ∩ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have : μ univ = 0 := by simpa [hemp] using hμ_good
    have hμ_univ : μ univ = Q₁ S := by simp [μ]
    rw [hμ_univ] at this
    exact hS_pos.ne' this
  obtain ⟨xbar, hxbar_supp, hxbar_S⟩ := hgood_nonempty
  have hxbar_Icc : xbar ∈ Icc (-R) R := hxbar_S.2
  -- Step 3: choose ε ∈ (0, 1] small enough that both the subGaussian condition and gain > 0 hold
  let M : ℝ := R + 1
  let c₁ : ℝ := Real.exp (-M ^ 2) / Real.sqrt (2 * Real.pi)
  let c₂ : ℝ := (Real.exp (M ^ 2) + Real.exp (R + 1 / 2)) / 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let ε₀ : ℝ := min 1 (min (1 / (2 * Real.exp (M ^ 2))) (c₁ * δ / (2 * c₂)))
  have hε₀ : 0 < ε₀ := by positivity
  let ε : ℝ := ε₀ / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : ε₀ ≤ 1 := min_le_left _ _
    dsimp only [ε]; linarith
  have hsmall : Real.exp (M ^ 2) * ε ^ 3 ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * Real.exp (M ^ 2)) := by
      have : ε₀ ≤ 1 / (2 * Real.exp (M ^ 2)) := (min_le_right 1 _).trans (min_le_left _ _)
      dsimp only [ε]; linarith
    have hcube : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
    calc Real.exp (M ^ 2) * ε ^ 3
        ≤ Real.exp (M ^ 2) * ε := by gcongr
      _ ≤ Real.exp (M ^ 2) * (1 / (2 * Real.exp (M ^ 2))) := by gcongr
      _ = 1 / 2 := by field_simp [(Real.exp_pos (M ^ 2)).ne']
  have hgain_pos : 1 < 1 + c₁ * δ * ε - c₂ * ε ^ 3 := by
    have h1 : ε < c₁ * δ / (2 * c₂) := by
      have : ε₀ ≤ c₁ * δ / (2 * c₂) := (min_le_right 1 _).trans (min_le_right _ _)
      dsimp only [ε]; linarith
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h2 : c₂ * ε ^ 2 < c₁ * δ := by
      calc c₂ * ε ^ 2 ≤ c₂ * ε := by nlinarith
        _ < c₂ * (c₁ * δ / (2 * c₂)) := by gcongr
        _ = c₁ * δ / 2 := by field_simp [hc₂.ne']
        _ < c₁ * δ := by linarith [mul_pos hc₁ hδ]
    nlinarith
  -- Step 4: construct the shrunk Gaussian mean-matched interval and nonatomic measure ν
  let v : ℝ≥0 := ⟨1 - Real.exp (M ^ 2) * ε ^ 3, by linarith⟩
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 - Real.exp (M ^ 2) * ε ^ 3 = 0 at hv_eq
    linarith
  obtain ⟨a, ha_mem, hmean_match⟩ := exists_gaussian_interval_mean hv0 xbar hε0
  have ha_lt : a < xbar := ha_mem.2
  have hb_gt : xbar < a + ε := by linarith [ha_mem.1]
  have hμL : 0 < μ (Ioo a xbar) := by
    have := (hxbar_supp (xbar - a) (by linarith)).1
    simpa [sub_sub_cancel] using this
  have hμR : 0 < μ (Ioo xbar (a + ε)) := by
    have := (hxbar_supp (a + ε - xbar) (by linarith)).2
    simpa [add_sub_cancel] using this
  obtain ⟨ν, hν_prob, hν_noatom, hν_supp, hν_ac, hν_int, hν_mean⟩ :=
    exists_nonatomic_mean_on_Ioo μ ha_lt hb_gt hμL hμR
  haveI := hν_prob
  haveI := hν_noatom
  have hν_S : ν Sᶜ = 0 := hν_ac hμ_supp_compl
  -- Step 5: assemble Q* and derive 1 < ∫ g dQ* ≤ 1
  let Qstar : Measure ℝ := perturbMeasure v a ε ν
  have hQstar : IsNonatomic1SubGaussian Qstar :=
    perturb_isNonatomic1SubGaussian hR hxbar_Icc hε0 hε1 hsmall ha_mem hmean_match
      hν_supp hν_int hν_mean
  obtain ⟨hg_int, hg_le_one⟩ := hg_valid Qstar hQstar
  -- Replace g with g' := max g f (which equals g Q*-a.s. and satisfies f ≤ g' everywhere)
  let g' : ℝ → ℝ := fun x => max (g x) (f x)
  have hg'_ae : g' =ᵐ[Qstar] g := by
    have hge_ae : ∀ᵐ x ∂Qstar, f x ≤ g x := by
      rw [ae_iff]
      simpa [not_le] using hg_ge Qstar hQstar
    filter_upwards [hge_ae] with x hx
    exact max_eq_left hx
  have hg'_int : Integrable g' Qstar := hg_int.congr hg'_ae.symm
  have hlb := perturb_integral_ge hR hxbar_Icc hε0 hε1 hsmall ha_mem hmean_match
    hν_supp hν_int hν_mean (c := 1) (δ := δ) (h := g') (S := S)
    zero_le_one hδ.le hg'_int
    (fun x => by simp [g'])
    (fun x hx => by
      simp only [g', one_mul]
      exact (hx.1).trans (le_max_left _ _))
    hν_S
  rw [integral_congr_ae hg'_ae] at hlb
  have : 1 + c₁ * δ * ε - c₂ * ε ^ 3 ≤ ∫ x, g x ∂Qstar := by
    simpa [c₁, c₂, M] using hlb
  linarith

/-- **Main Theorem (one-step, allowing independent randomization `U`):**
If `g(X_1, U)` uses an independent randomization variable `U ~ ρ`, integrating out `U`
reduces directly to `subgaussian_eprocess_admissible_one_step`. -/
theorem subgaussian_eprocess_admissible_one_step_randomized
    {ΩU : Type*} [MeasurableSpace ΩU] {ρ : Measure ΩU} [IsProbabilityMeasure ρ]
    {g : ℝ × ΩU → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_valid : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q →
      Integrable g (Q.prod ρ) ∧ ∫ p, g p ∂(Q.prod ρ) ≤ 1)
    (hg_ge : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q →
      (Q.prod ρ) {p | g p < f p.1} = 0) :
    ∀ Q₁ : Measure ℝ, IsNonatomic1SubGaussian Q₁ →
      (Q₁.prod ρ) {p | f p.1 < g p} = 0 := by
  let gtilde : ℝ → ℝ := fun x => ∫ u, g (x, u) ∂ρ
  have hgtilde_meas : Measurable gtilde :=
    (hg_meas.stronglyMeasurable (f := Function.uncurry fun x u => g (x, u))).integral_prod_right.measurable
  have hgtilde_nonneg : ∀ x, 0 ≤ gtilde x :=
    fun x => integral_nonneg fun u => hg_nonneg (x, u)
  have hgtilde_valid : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q →
      Integrable gtilde Q ∧ ∫ x, gtilde x ∂Q ≤ 1 := by
    intro Q hQ
    haveI := hQ.isProb
    obtain ⟨hInt, hLe⟩ := hg_valid Q hQ
    refine ⟨hInt.integral_prod_left, ?_⟩
    rw [← integral_prod _ hInt]
    exact hLe
  have hgtilde_ge : ∀ Q : Measure ℝ, IsNonatomic1SubGaussian Q →
      Q {x | gtilde x < f x} = 0 := by
    intro Q hQ
    haveI := hQ.isProb
    obtain ⟨hInt, _⟩ := hg_valid Q hQ
    have hprod_ae : ∀ᵐ x ∂Q, ∀ᵐ u ∂ρ, f x ≤ g (x, u) :=
      Measure.ae_ae_of_ae_prod (by
        have h : (Q.prod ρ) {p : ℝ × ΩU | ¬ f p.1 ≤ g p} = 0 := by
          simpa [not_le] using hg_ge Q hQ
        exact ae_iff.mpr h)
    have hInt_ae : ∀ᵐ x ∂Q, Integrable (fun u => g (x, u)) ρ :=
      hInt.prod_right_ae
    have hge_ae : ∀ᵐ x ∂Q, f x ≤ gtilde x := by
      filter_upwards [hprod_ae, hInt_ae] with x hfu hIx
      calc f x = ∫ _ : ΩU, f x ∂ρ := by simp
        _ ≤ ∫ u, g (x, u) ∂ρ := integral_mono_ae (integrable_const _) hIx hfu
    simpa [not_le] using ae_iff.mp hge_ae
  intro Q₁ hQ₁
  haveI := hQ₁.isProb
  have hQ₁_eq : Q₁ {x | f x < gtilde x} = 0 :=
    subgaussian_eprocess_admissible_one_step hgtilde_meas hgtilde_nonneg hgtilde_valid hgtilde_ge
      Q₁ hQ₁
  obtain ⟨hInt₁, _⟩ := hg_valid Q₁ hQ₁
  have hdiff_nonneg : ∀ᵐ p ∂(Q₁.prod ρ), 0 ≤ g p - f p.1 := by
    have := hg_ge Q₁ hQ₁
    rw [show {p : ℝ × ΩU | g p < f p.1} = {p | ¬ (0 ≤ g p - f p.1)} by ext p; simp [sub_nonneg]] at this
    exact ae_iff.mpr this
  have hdiff_int : Integrable (fun p => g p - f p.1) (Q₁.prod ρ) :=
    hInt₁.sub (hQ₁.integrable_f.comp_fst ρ)
  have hdiff_zero : ∫ p, (g p - f p.1) ∂(Q₁.prod ρ) = 0 := by
    rw [integral_prod _ hdiff_int]
    have hzero_ae : ∀ᵐ x ∂Q₁, ∫ u, (g (x, u) - f x) ∂ρ = 0 := by
      have hInt_ae : ∀ᵐ x ∂Q₁, Integrable (fun u => g (x, u)) ρ := hInt₁.prod_right_ae
      have hprod_ae : ∀ᵐ x ∂Q₁, ∀ᵐ u ∂ρ, f x ≤ g (x, u) :=
        Measure.ae_ae_of_ae_prod (by
          have h : (Q₁.prod ρ) {p : ℝ × ΩU | ¬ f p.1 ≤ g p} = 0 := by
            simpa [not_le] using hg_ge Q₁ hQ₁
          exact ae_iff.mpr h)
      have hgt_le : ∀ᵐ x ∂Q₁, gtilde x ≤ f x := by
        rw [ae_iff]
        simpa [not_le] using hQ₁_eq
      filter_upwards [hInt_ae, hprod_ae, hgt_le] with x hIx hfu hle
      have heq : ∫ u, (g (x, u) - f x) ∂ρ = gtilde x - f x := by
        rw [integral_sub hIx (integrable_const _)]
        simp [gtilde]
      have hge : 0 ≤ gtilde x - f x := by
        have : f x ≤ gtilde x := by
          calc f x = ∫ _ : ΩU, f x ∂ρ := by simp
            _ ≤ ∫ u, g (x, u) ∂ρ := integral_mono_ae (integrable_const _) hIx hfu
        linarith
      linarith
    exact integral_eq_zero_of_ae hzero_ae
  have hdiff_ae_zero : ∀ᵐ p ∂(Q₁.prod ρ), g p - f p.1 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero
  have hle_ae : ∀ᵐ p ∂(Q₁.prod ρ), g p ≤ f p.1 :=
    hdiff_ae_zero.mono fun p hp => by linarith
  have : (Q₁.prod ρ) {p | ¬ g p ≤ f p.1} = 0 := ae_iff.mp hle_ae
  simpa [not_le] using this

#print axioms subgaussian_eprocess_admissible_one_step
#print axioms subgaussian_eprocess_admissible_one_step_randomized

/-! ### Part 7: General horizon `t ∈ ℕ₀` (Theorem 2 of `PROOF.md`)

We now extend the one-step admissibility theorem to arbitrary finite horizons `t ∈ ℕ₀`
and to discrete-time e-processes `(e'_t)_{t ∈ ℕ₀}` over the class of conditionally
nonatomic, centered, 1-subGaussian laws, following the paper's own definitions in
Sections 4.2, 5.2, and 9 of Ramdas, Ruf, Larsson, and Koolen (arXiv:2009.03167v3).
-/

/-! #### 7.1 Strict monotonicity and measurability of the mean-matching interval endpoint -/

/-- The conditional mean of `N(0, v)` on `(a, a + ε)` is strictly increasing in `a`. -/
lemma gaussian_interval_mean_strictMono {v : ℝ≥0} (hv0 : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    StrictMono fun a : ℝ =>
      (∫ x in a..(a + ε), x * gaussianPDFReal 0 v x) /
        (∫ x in a..(a + ε), gaussianPDFReal 0 v x) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 v
  let N : ℝ → ℝ := fun a => ∫ x in a..(a + ε), x * φ x
  let D : ℝ → ℝ := fun a => ∫ x in a..(a + ε), φ x
  have hφ_cont : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have hxφ_cont : Continuous (fun x => x * φ x) := continuous_id.mul hφ_cont
  have hφ_pos : ∀ x, 0 < φ x := fun x => gaussianPDFReal_pos 0 v x hv0
  have hD_pos : ∀ a, 0 < D a := fun a =>
    intervalIntegral.integral_pos (by linarith : a < a + ε) hφ_cont.continuousOn
      (fun x _ => (hφ_pos x).le) ⟨a + ε / 2, ⟨by linarith, by linarith⟩, hφ_pos _⟩
  have hN_deriv : ∀ a, HasDerivAt N ((a + ε) * φ (a + ε) - a * φ a) a := by
    intro a
    have h1 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..b, x * φ x) ((a + ε) * φ (a + ε)) (a + ε) :=
      intervalIntegral.integral_hasDerivAt_right (hxφ_cont.intervalIntegrable _ _)
        (hxφ_cont.stronglyMeasurableAtFilter _ _) hxφ_cont.continuousAt
    have h2 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..(b + ε), x * φ x) ((a + ε) * φ (a + ε)) a := by
      have := h1.comp a ((hasDerivAt_id a).add_const ε)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..b, x * φ x) (a * φ a) a :=
      intervalIntegral.integral_hasDerivAt_right (hxφ_cont.intervalIntegrable _ _)
        (hxφ_cont.stronglyMeasurableAtFilter _ _) hxφ_cont.continuousAt
    have hEq : N = fun b => (∫ x in (0 : ℝ)..(b + ε), x * φ x) - ∫ x in (0 : ℝ)..b, x * φ x := by
      ext b
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hxφ_cont.intervalIntegrable 0 b) (hxφ_cont.intervalIntegrable b (b + ε))
      dsimp only [N]; linarith
    rw [hEq]
    exact h2.sub h3
  have hD_deriv : ∀ a, HasDerivAt D (φ (a + ε) - φ a) a := by
    intro a
    have h1 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..b, φ x) (φ (a + ε)) (a + ε) :=
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable _ _)
        (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
    have h2 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..(b + ε), φ x) (φ (a + ε)) a := by
      have := h1.comp a ((hasDerivAt_id a).add_const ε)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun b => ∫ x in (0 : ℝ)..b, φ x) (φ a) a :=
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable _ _)
        (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
    have hEq : D = fun b => (∫ x in (0 : ℝ)..(b + ε), φ x) - ∫ x in (0 : ℝ)..b, φ x := by
      ext b
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hφ_cont.intervalIntegrable 0 b) (hφ_cont.intervalIntegrable b (b + ε))
      dsimp only [D]; linarith
    rw [hEq]
    exact h2.sub h3
  apply strictMono_of_deriv_pos
  intro a
  have hquot := (hN_deriv a).div (hD_deriv a) (hD_pos a).ne'
  have hfun_eq : (fun x : ℝ => (∫ y in x..(x + ε), y * gaussianPDFReal 0 v y) /
      ∫ y in x..(x + ε), gaussianPDFReal 0 v y) = fun x => N x / D x := rfl
  change 0 < deriv (fun x => N x / D x) a
  have hderiv : deriv (fun x => N x / D x) a =
      (((a + ε) * φ (a + ε) - a * φ a) * D a - N a * (φ (a + ε) - φ a)) / D a ^ 2 :=
    hquot.deriv
  rw [hderiv]
  have hlo : a * D a < N a := by
    have hpos : 0 < ∫ x in a..(a + ε), (x - a) * φ x :=
      intervalIntegral.integral_pos (by linarith : a < a + ε)
        ((continuous_id.sub continuous_const).mul hφ_cont).continuousOn
        (fun x hx => mul_nonneg (by linarith [hx.1]) (hφ_pos x).le)
        ⟨a + ε / 2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (hφ_pos _)⟩
    have hsplit : ∫ x in a..(a + ε), (x - a) * φ x = N a - a * D a := by
      have : (fun x => (x - a) * φ x) = fun x => x * φ x - a * φ x := by ext x; ring
      rw [this, intervalIntegral.integral_sub (hxφ_cont.intervalIntegrable _ _)
          ((hφ_cont.const_mul a).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    linarith
  have hhi : N a < (a + ε) * D a := by
    have hpos : 0 < ∫ x in a..(a + ε), (a + ε - x) * φ x :=
      intervalIntegral.integral_pos (by linarith : a < a + ε)
        ((continuous_const.sub continuous_id).mul hφ_cont).continuousOn
        (fun x hx => mul_nonneg (by linarith [hx.2]) (hφ_pos x).le)
        ⟨a + ε / 2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (hφ_pos _)⟩
    have hsplit : ∫ x in a..(a + ε), (a + ε - x) * φ x = (a + ε) * D a - N a := by
      have : (fun x => (a + ε - x) * φ x) = fun x => (a + ε) * φ x - x * φ x := by ext x; ring
      rw [this, intervalIntegral.integral_sub ((hφ_cont.const_mul (a + ε)).intervalIntegrable _ _)
          (hxφ_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    linarith
  have hnum_pos : 0 < ((a + ε) * φ (a + ε) - a * φ a) * D a - N a * (φ (a + ε) - φ a) := by
    have heq : ((a + ε) * φ (a + ε) - a * φ a) * D a - N a * (φ (a + ε) - φ a) =
        φ (a + ε) * ((a + ε) * D a - N a) + φ a * (N a - a * D a) := by ring
    rw [heq]
    exact add_pos (mul_pos (hφ_pos _) (by linarith)) (mul_pos (hφ_pos _) (by linarith))
  exact div_pos hnum_pos (sq_pos_of_pos (hD_pos a))

/-- The unique left endpoint `a ∈ (xbar - ε, xbar)` matching the truncated Gaussian mean `xbar`. -/
def gaussianIntervalLeft {v : ℝ≥0} (hv0 : v ≠ 0) {ε : ℝ} (hε : 0 < ε) (xbar : ℝ) : ℝ :=
  Classical.choose (exists_gaussian_interval_mean hv0 xbar hε)

lemma gaussianIntervalLeft_mem {v : ℝ≥0} (hv0 : v ≠ 0) {ε : ℝ} (hε : 0 < ε) (xbar : ℝ) :
    gaussianIntervalLeft hv0 hε xbar ∈ Ioo (xbar - ε) xbar :=
  (Classical.choose_spec (exists_gaussian_interval_mean hv0 xbar hε)).1

lemma gaussianIntervalLeft_mean {v : ℝ≥0} (hv0 : v ≠ 0) {ε : ℝ} (hε : 0 < ε) (xbar : ℝ) :
    ∫ x in Ioo (gaussianIntervalLeft hv0 hε xbar) (gaussianIntervalLeft hv0 hε xbar + ε),
        x ∂gaussianReal 0 v =
      xbar * (gaussianReal 0 v).real
        (Ioo (gaussianIntervalLeft hv0 hε xbar) (gaussianIntervalLeft hv0 hε xbar + ε)) :=
  (Classical.choose_spec (exists_gaussian_interval_mean hv0 xbar hε)).2

/-- `gaussianIntervalLeft` is strictly increasing, hence Borel measurable. -/
lemma measurable_gaussianIntervalLeft {v : ℝ≥0} (hv0 : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Measurable (gaussianIntervalLeft hv0 hε) := by
  have hstrict := gaussian_interval_mean_strictMono hv0 hε
  have hval : ∀ xbar : ℝ,
      (∫ x in gaussianIntervalLeft hv0 hε xbar..(gaussianIntervalLeft hv0 hε xbar + ε),
          x * gaussianPDFReal 0 v x) /
        (∫ x in gaussianIntervalLeft hv0 hε xbar..(gaussianIntervalLeft hv0 hε xbar + ε),
          gaussianPDFReal 0 v x) = xbar := by
    intro xbar
    let a := gaussianIntervalLeft hv0 hε xbar
    have hnum : ∫ x in a..(a + ε), x * gaussianPDFReal 0 v x =
        ∫ x in Ioo a (a + ε), x ∂gaussianReal 0 v := by
      have ha_le : a ≤ a + ε := by linarith
      rw [gaussianReal_of_var_ne_zero 0 hv0,
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
          (by filter_upwards with x; exact gaussianPDF_lt_top) (fun x => x) measurableSet_Ioo]
      have h1 : ∫ x in a..(a + ε), x * gaussianPDFReal 0 v x =
          ∫ x in Ioc a (a + ε), x * gaussianPDFReal 0 v x := intervalIntegral.integral_of_le ha_le
      rw [h1, ← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      change x * gaussianPDFReal 0 v x = (gaussianPDF 0 v x).toReal * x
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
    have hden : ∫ x in a..(a + ε), gaussianPDFReal 0 v x =
        (gaussianReal 0 v).real (Ioo a (a + ε)) := by
      have ha_le : a ≤ a + ε := by linarith
      have hφ_meas : AEStronglyMeasurable (gaussianPDFReal 0 v) (volume.restrict (Ioo a (a + ε))) :=
        (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 v)).aestronglyMeasurable
      rw [Measure.real, gaussianReal_of_var_ne_zero 0 hv0, withDensity_apply _ measurableSet_Ioo,
        intervalIntegral.integral_of_le ha_le, integral_Ioc_eq_integral_Ioo]
      simp_rw [gaussianPDF]
      exact integral_eq_lintegral_of_nonneg_ae
        (by filter_upwards with x; exact gaussianPDFReal_nonneg 0 v x) hφ_meas
    have hD_pos : 0 < ∫ x in a..(a + ε), gaussianPDFReal 0 v x :=
      intervalIntegral.integral_pos (by linarith : a < a + ε)
        (by unfold gaussianPDFReal; fun_prop : Continuous _).continuousOn
        (fun x _ => gaussianPDFReal_nonneg 0 v x)
        ⟨a + ε / 2, ⟨by linarith, by linarith⟩, gaussianPDFReal_pos 0 v _ hv0⟩
    rw [hnum, hden, gaussianIntervalLeft_mean hv0 hε xbar]
    rw [← hden]
    field_simp [hD_pos.ne']
  have hmono : Monotone (gaussianIntervalLeft hv0 hε) := by
    intro x₁ x₂ hx
    by_contra hlt
    push Not at hlt
    have := hstrict hlt
    dsimp only at this
    rw [hval x₂, hval x₁] at this
    linarith
  exact hmono.measurable

/-! #### 7.2 Section kernels and probability mixtures of nonatomic 1-subGaussian laws -/

/-- Restrict a Markov kernel `κ : Kernel Ω ℝ` fiberwise to a measurable set `B ⊆ Ω × ℝ`. -/
def sectionKernel {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsSFiniteKernel κ]
    (B : Set (Ω × ℝ)) (hB : MeasurableSet B) : Kernel Ω ℝ where
  toFun y := (κ y).restrict (Prod.mk y ⁻¹' B)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hEq : (fun y : Ω => (κ y).restrict (Prod.mk y ⁻¹' B) E) =
        fun y : Ω => ∫⁻ x, (B ∩ (univ ×ˢ E)).indicator (fun _ => (1 : ℝ≥0∞)) (y, x) ∂(κ y) := by
      ext y
      have hmeas_sec : MeasurableSet (Prod.mk y ⁻¹' B) := hB.preimage measurable_prodMk_left
      rw [Measure.restrict_apply hE]
      have : (fun x : ℝ => (B ∩ (univ ×ˢ E)).indicator (fun _ => (1 : ℝ≥0∞)) (y, x)) =
          (E ∩ Prod.mk y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x
        simp only [indicator, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage]
        by_cases h1 : (y, x) ∈ B <;> by_cases h2 : x ∈ E <;> simp [h1, h2]
      rw [this, lintegral_indicator (hE.inter hmeas_sec)]
      simp
    rw [hEq]
    exact Measurable.lintegral_kernel_prod_right
      (measurable_const.indicator (hB.inter (MeasurableSet.univ.prod hE)))

lemma sectionKernel_apply {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsSFiniteKernel κ]
    (B : Set (Ω × ℝ)) (hB : MeasurableSet B) (y : Ω) :
    sectionKernel κ B hB y = (κ y).restrict (Prod.mk y ⁻¹' B) := rfl

lemma sectionKernel_isFinite {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsMarkovKernel κ]
    (B : Set (Ω × ℝ)) (hB : MeasurableSet B) :
    IsFiniteKernel (sectionKernel κ B hB) :=
  ⟨1, ENNReal.one_lt_top, fun y => by
    rw [sectionKernel_apply]
    exact (Measure.restrict_apply_le _ _).trans (by simp)⟩

/-- Helper: for any finite kernel `μ : Kernel Ω ℝ` and measurable functions `u, v : α → ℝ`
and `g : α → Ω`, the map `p ↦ μ (g p) (E ∩ Ioo (u p) (v p))` is measurable. -/
lemma measurable_kernel_inter_Ioo {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Kernel Ω ℝ) [IsSFiniteKernel μ] {g : α → Ω} (hg : Measurable g)
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable fun p : α => μ (g p) (E ∩ Ioo (u p) (v p)) := by
  let μ' : Kernel α ℝ := μ.comap g hg
  haveI : IsSFiniteKernel μ' := inferInstance
  have hS : MeasurableSet {q : α × ℝ | q.2 ∈ E ∧ u q.1 < q.2 ∧ q.2 < v q.1} :=
    (hE.preimage measurable_snd).inter
      ((measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hv.comp measurable_fst)))
  have hEq : (fun p : α => μ (g p) (E ∩ Ioo (u p) (v p))) =
      fun p : α => ∫⁻ x, ({q : α × ℝ | q.2 ∈ E ∧ u q.1 < q.2 ∧ q.2 < v q.1}).indicator
        (fun _ => (1 : ℝ≥0∞)) (p, x) ∂(μ' p) := by
    ext p
    have hsec : MeasurableSet (E ∩ Ioo (u p) (v p)) := hE.inter measurableSet_Ioo
    have : (fun x : ℝ => ({q : α × ℝ | q.2 ∈ E ∧ u q.1 < q.2 ∧ q.2 < v q.1}).indicator
        (fun _ => (1 : ℝ≥0∞)) (p, x)) =
        (E ∩ Ioo (u p) (v p)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x
      simp only [indicator, mem_ofPred_eq, mem_inter_iff, mem_Ioo]
      by_cases h1 : x ∈ E <;> by_cases h2 : u p < x <;> by_cases h3 : x < v p <;> simp [h1, h2, h3]
    rw [this, lintegral_indicator hsec]
    simp only [lintegral_const, one_mul, μ', Kernel.comap_apply, Measure.restrict_apply_univ]
  rw [hEq]
  exact Measurable.lintegral_kernel_prod_right (measurable_const.indicator hS)

/-- The set of pairs `(y, xbar)` such that `xbar ∈ twoSidedSupport (μ y)` is jointly measurable. -/
lemma measurableSet_twoSidedSupport {Ω : Type*} [MeasurableSpace Ω]
    (μ : Kernel Ω ℝ) [IsSFiniteKernel μ] :
    MeasurableSet {p : Ω × ℝ | p.2 ∈ twoSidedSupport (μ p.1)} := by
  have hEq : {p : Ω × ℝ | p.2 ∈ twoSidedSupport (μ p.1)} =
      ⋂ n : ℕ,
        {p : Ω × ℝ | 0 < μ p.1 (univ ∩ Ioo (p.2 - 1 / ((n : ℝ) + 1)) p.2)} ∩
        {p : Ω × ℝ | 0 < μ p.1 (univ ∩ Ioo p.2 (p.2 + 1 / ((n : ℝ) + 1)))} := by
    ext ⟨y, x⟩
    simp only [mem_ofPred_eq, twoSidedSupport, mem_iInter, mem_inter_iff, univ_inter]
    constructor
    · intro h n
      exact h (1 / ((n : ℝ) + 1)) (by positivity)
    · intro h r hr
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      obtain ⟨hL, hR⟩ := h n
      exact ⟨lt_of_lt_of_le hL (measure_mono (Ioo_subset_Ioo (by linarith) le_rfl)),
             lt_of_lt_of_le hR (measure_mono (Ioo_subset_Ioo le_rfl (by linarith)))⟩
  rw [hEq]
  refine MeasurableSet.iInter fun n => ?_
  have hmL : Measurable fun p : Ω × ℝ =>
      μ p.1 (univ ∩ Ioo (p.2 - 1 / ((n : ℝ) + 1)) p.2) :=
    measurable_kernel_inter_Ioo μ measurable_fst
      (measurable_snd.sub measurable_const) measurable_snd MeasurableSet.univ
  have hmR : Measurable fun p : Ω × ℝ =>
      μ p.1 (univ ∩ Ioo p.2 (p.2 + 1 / ((n : ℝ) + 1))) :=
    measurable_kernel_inter_Ioo μ measurable_fst
      measurable_snd (measurable_snd.add measurable_const) MeasurableSet.univ
  exact (measurableSet_lt measurable_const hmL).inter (measurableSet_lt measurable_const hmR)

/-- Bochner integral against a probability mixture `μmix.bind η`. -/
lemma integral_bind_eq {α : Type*} [MeasurableSpace α]
    {μmix : Measure α} [IsProbabilityMeasure μmix] {η : α → Measure ℝ}
    (hη_meas : Measurable η) (hη_prob : ∀ a, IsProbabilityMeasure (η a))
    {g : ℝ → ℝ} (hg_int : Integrable g (μmix.bind η)) :
    ∫ x, g x ∂(μmix.bind η) = ∫ a, ∫ x, g x ∂(η a) ∂μmix := by
  let κ : Kernel α ℝ := Kernel.mk η hη_meas
  haveI : IsMarkovKernel κ := ⟨hη_prob⟩
  have hbind : μmix.bind η = (μmix ⊗ₘ κ).snd := by
    ext s hs
    rw [Measure.bind_apply hs hη_meas.aemeasurable, Measure.snd,
      Measure.map_apply measurable_snd hs,
      show (Prod.snd : α × ℝ → ℝ) ⁻¹' s = univ ×ˢ s by ext ⟨a, b⟩; simp,
      Measure.compProd_apply (MeasurableSet.univ.prod hs)]
    simp [κ]
  have hInt_prod : Integrable (fun p : α × ℝ => g p.2) (μmix ⊗ₘ κ) := by
    have h1 : Integrable g (μmix ⊗ₘ κ).snd := by rwa [← hbind]
    exact h1.comp_measurable measurable_snd
  have hg_aem : AEStronglyMeasurable g ((μmix ⊗ₘ κ).map Prod.snd) := by
    change AEStronglyMeasurable g (μmix ⊗ₘ κ).snd
    rw [← hbind]
    exact hg_int.aestronglyMeasurable
  rw [hbind, Measure.snd, integral_map measurable_snd.aemeasurable hg_aem]
  exact integral_compProd hInt_prod

/-- A probability mixture `μmix.bind η` of nonatomic, centered, 1-subGaussian laws is itself
nonatomic, centered, and 1-subGaussian. -/
lemma isNonatomic1SubGaussian_bind {α : Type*} [MeasurableSpace α]
    {μmix : Measure α} [IsProbabilityMeasure μmix] {η : α → Measure ℝ}
    (hη_meas : Measurable η)
    (hη_prob : ∀ a, IsProbabilityMeasure (η a))
    (hη_ae : ∀ᵐ a ∂μmix, IsNonatomic1SubGaussian (η a)) :
    IsNonatomic1SubGaussian (μmix.bind η) := by
  have hprob : IsProbabilityMeasure (μmix.bind η) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hη_meas.aemeasurable]
    have h1 : ∀ a, η a univ = 1 := fun a => by have := hη_prob a; exact measure_univ
    simp [h1]
  have hnoatom : NullSingletonClass (μmix.bind η) := by
    constructor; intro x
    rw [Measure.bind_apply (measurableSet_singleton x) hη_meas.aemeasurable]
    have h0 : ∀ᵐ a ∂μmix, η a {x} = 0 := hη_ae.mono fun a ha => by
      have := ha.noAtoms; exact measure_singleton x
    rw [lintegral_congr_ae h0]
    simp
  have h_int_exp : ∀ l : ℝ, Integrable (fun x => Real.exp (l * x)) (μmix.bind η) := by
    intro l
    refine ⟨(by fun_prop : Measurable (fun x => Real.exp (l * x))).aestronglyMeasurable, ?_⟩
    have hm_enorm : AEMeasurable (fun x : ℝ => ‖Real.exp (l * x)‖ₑ) (μmix.bind η) :=
      (by fun_prop : Measurable (fun x => Real.exp (l * x))).enorm.aemeasurable
    rw [hasFiniteIntegral_def, Measure.lintegral_bind hη_meas.aemeasurable hm_enorm]
    have hle : ∀ᵐ a ∂μmix, ∫⁻ x, ‖Real.exp (l * x)‖ₑ ∂η a ≤ ENNReal.ofReal (Real.exp (l ^ 2 / 2)) := by
      filter_upwards [hη_ae] with a ha
      have heq : (fun x => ‖Real.exp (l * x)‖ₑ) = fun x => ENNReal.ofReal (Real.exp (l * x)) := by
        ext x; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal (ha.integrable_exp_mul l)
        (by filter_upwards with x; exact (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (ha.mgf_le l)
    calc ∫⁻ a, ∫⁻ x, ‖Real.exp (l * x)‖ₑ ∂η a ∂μmix
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (l ^ 2 / 2)) ∂μmix := lintegral_mono_ae hle
      _ = ENNReal.ofReal (Real.exp (l ^ 2 / 2)) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have h_int_id : Integrable id (μmix.bind η) := by
    refine ((h_int_exp 1).add (h_int_exp (-1))).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards with x
    simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have h1 : x ≤ Real.exp (1 * x) := by rw [one_mul]; linarith [Real.add_one_le_exp x]
      linarith [Real.exp_pos ((-1 : ℝ) * x)]
    · push Not at hx
      rw [abs_of_neg hx]
      have h1 : -x ≤ Real.exp ((-1 : ℝ) * x) := by
        have : (-1 : ℝ) * x = -x := by ring
        rw [this]; linarith [Real.add_one_le_exp (-x)]
      linarith [Real.exp_pos ((1 : ℝ) * x)]
  refine
    { isProb := hprob
      noAtoms := hnoatom
      integrable_id := h_int_id
      integral_id_eq_zero := by
        change ∫ x, id x ∂(μmix.bind η) = 0
        rw [integral_bind_eq hη_meas hη_prob h_int_id]
        exact integral_eq_zero_of_ae (hη_ae.mono fun a ha => ha.integral_id_eq_zero)
      integrable_exp_mul := h_int_exp
      mgf_le := fun l => by
        rw [integral_bind_eq hη_meas hη_prob (h_int_exp l)]
        have hae_le : ∀ᵐ a ∂μmix, ∫ x, Real.exp (l * x) ∂η a ≤ Real.exp (l ^ 2 / 2) :=
          hη_ae.mono fun a ha => ha.mgf_le l
        let κ : Kernel α ℝ := Kernel.mk η hη_meas
        haveI : IsMarkovKernel κ := ⟨hη_prob⟩
        have hInt_inner : Integrable (fun a => ∫ x, Real.exp (l * x) ∂η a) μmix := by
          have hm : Measurable (fun x : ℝ => Real.exp (l * x)) := by fun_prop
          refine (integrable_const (Real.exp (l ^ 2 / 2))).mono'
            ((hm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
              (κ := κ)).aestronglyMeasurable ?_
          filter_upwards [hη_ae] with a ha
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => (Real.exp_pos _).le)]
          exact ha.mgf_le l
        calc ∫ a, ∫ x, Real.exp (l * x) ∂η a ∂μmix
            ≤ ∫ _ : α, Real.exp (l ^ 2 / 2) ∂μmix :=
              integral_mono_ae hInt_inner (integrable_const _) hae_le
          _ = Real.exp (l ^ 2 / 2) := by simp }

/-! #### 7.3 Explicit measurable mixture perturbation kernel -/

/-- The perturbed measure constructed at a single pair `p = (y, xbar)` from a finite
nonatomic kernel `μ` supported on `[-R, R]`. Outside `twoSidedSupportSet μ ∩ (univ ×ˢ [-R, R])`
we fall back to `N(0, 1)`. -/
def pointPerturbFun {Ω : Type*} [MeasurableSpace Ω] (μ : Kernel Ω ℝ)
    {R ε : ℝ} (hε0 : 0 < ε) (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (p : Ω × ℝ) : Measure ℝ :=
  let v : ℝ≥0 := ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 - Real.exp ((R + 1) ^ 2) * ε ^ 3 = 0 at hv_eq
    linarith
  open Classical in
  if p.2 ∈ twoSidedSupport (μ p.1) ∧ p.2 ∈ Icc (-R) R then
    let a := gaussianIntervalLeft hv0 hε0 p.2
    let pL := μ p.1 (Ioo a p.2)
    let pR := μ p.1 (Ioo p.2 (a + ε))
    let mL := pL.toReal⁻¹ * ∫ x in Ioo a p.2, x ∂(μ p.1)
    let mR := pR.toReal⁻¹ * ∫ x in Ioo p.2 (a + ε), x ∂(μ p.1)
    let θ := (mR - p.2) / (mR - mL)
    let ν := ENNReal.ofReal θ • (pL⁻¹ • (μ p.1).restrict (Ioo a p.2)) +
             ENNReal.ofReal (1 - θ) • (pR⁻¹ • (μ p.1).restrict (Ioo p.2 (a + ε)))
    perturbMeasure v a ε ν
  else
    gaussianReal 0 1

/-- Joint measurability of `p ↦ pointPerturbFun μ hε0 hsmall p`. -/
lemma measurable_pointPerturbFun {Ω : Type*} [MeasurableSpace Ω] (μ : Kernel Ω ℝ)
    [IsFiniteKernel μ] {R ε : ℝ} (hε0 : 0 < ε)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2) :
    Measurable (pointPerturbFun μ hε0 hsmall) := by
  let v : ℝ≥0 := ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 - Real.exp ((R + 1) ^ 2) * ε ^ 3 = 0 at hv_eq
    linarith
  let γ := gaussianReal 0 v
  let G : Set (Ω × ℝ) := {p | p.2 ∈ twoSidedSupport (μ p.1)} ∩ (univ ×ˢ Icc (-R) R)
  have hG : MeasurableSet G :=
    (measurableSet_twoSidedSupport μ).inter (MeasurableSet.univ.prod measurableSet_Icc)
  have ha_meas : Measurable fun p : Ω × ℝ => gaussianIntervalLeft hv0 hε0 p.2 :=
    (measurable_gaussianIntervalLeft hv0 hε0).comp measurable_snd
  have hb_meas : Measurable fun p : Ω × ℝ => gaussianIntervalLeft hv0 hε0 p.2 + ε :=
    ha_meas.add measurable_const
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h_pL : Measurable fun p : Ω × ℝ => μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2) := by
    simpa [univ_inter] using
      measurable_kernel_inter_Ioo μ measurable_fst ha_meas measurable_snd MeasurableSet.univ
  have h_pR : Measurable fun p : Ω × ℝ =>
      μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε)) := by
    simpa [univ_inter] using
      measurable_kernel_inter_Ioo μ measurable_fst measurable_snd hb_meas MeasurableSet.univ
  have h_EL : Measurable fun p : Ω × ℝ => μ p.1 (E ∩ Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2) :=
    measurable_kernel_inter_Ioo μ measurable_fst ha_meas measurable_snd hE
  have h_ER : Measurable fun p : Ω × ℝ =>
      μ p.1 (E ∩ Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε)) :=
    measurable_kernel_inter_Ioo μ measurable_fst measurable_snd hb_meas hE
  let μ' : Kernel (Ω × ℝ) ℝ := μ.comap Prod.fst measurable_fst
  haveI : IsFiniteKernel μ' := inferInstance
  have h_eqL : ∀ p : Ω × ℝ,
      ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1) =
      ∫ x, ({q : (Ω × ℝ) × ℝ | gaussianIntervalLeft hv0 hε0 q.1.2 < q.2 ∧ q.2 < q.1.2}).indicator
        (fun q => q.2) (p, x) ∂(μ' p) := by
    intro p
    rw [show μ' p = μ p.1 from Kernel.comap_apply μ measurable_fst p,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : gaussianIntervalLeft hv0 hε0 p.2 < x ∧ x < p.2
    · simp [indicator, mem_Ioo, hx]
    · simp [indicator, mem_Ioo, hx]
  have h_intL : Measurable fun p : Ω × ℝ =>
      ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1) := by
    rw [funext h_eqL]
    have hS : MeasurableSet {q : (Ω × ℝ) × ℝ |
        gaussianIntervalLeft hv0 hε0 q.1.2 < q.2 ∧ q.2 < q.1.2} :=
      (measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
    exact (measurable_snd.indicator hS).stronglyMeasurable.integral_kernel_prod_right' (κ := μ')
      |>.measurable
  have h_eqR : ∀ p : Ω × ℝ,
      ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1) =
      ∫ x, ({q : (Ω × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 < gaussianIntervalLeft hv0 hε0 q.1.2 + ε}).indicator
        (fun q => q.2) (p, x) ∂(μ' p) := by
    intro p
    rw [show μ' p = μ p.1 from Kernel.comap_apply μ measurable_fst p,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : p.2 < x ∧ x < gaussianIntervalLeft hv0 hε0 p.2 + ε
    · simp [indicator, mem_Ioo, hx]
    · simp [indicator, mem_Ioo, hx]
  have h_intR : Measurable fun p : Ω × ℝ =>
      ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1) := by
    rw [funext h_eqR]
    have hS : MeasurableSet {q : (Ω × ℝ) × ℝ |
        q.1.2 < q.2 ∧ q.2 < gaussianIntervalLeft hv0 hε0 q.1.2 + ε} :=
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hb_meas.comp measurable_fst))
    exact (measurable_snd.indicator hS).stronglyMeasurable.integral_kernel_prod_right' (κ := μ')
      |>.measurable
  have h_mL : Measurable fun p : Ω × ℝ =>
      (μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2)).toReal⁻¹ *
        ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1) :=
    (h_pL.ennreal_toReal.inv).mul h_intL
  have h_mR : Measurable fun p : Ω × ℝ =>
      (μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
        ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1) :=
    (h_pR.ennreal_toReal.inv).mul h_intR
  have h_θ : Measurable fun p : Ω × ℝ =>
      (((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
          ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) - p.2) /
      (((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
          ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) -
       ((μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2)).toReal⁻¹ *
          ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1))) :=
    (h_mR.sub measurable_snd).div (h_mR.sub h_mL)
  have h_γA : Measurable fun p : Ω × ℝ =>
      γ (Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε)) := by
    simpa [univ_inter] using
      measurable_kernel_inter_Ioo (Kernel.const Unit γ) (measurable_const (a := ())) ha_meas hb_meas
        MeasurableSet.univ
  have h_γEc : Measurable fun p : Ω × ℝ =>
      γ (E ∩ (Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε))ᶜ) := by
    have hEq : (fun p : Ω × ℝ =>
          γ (E ∩ (Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε))ᶜ)) =
        fun p : Ω × ℝ => γ E -
          γ (E ∩ Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε)) := by
      ext p
      have hsub := measure_inter_add_sdiff (μ := γ) E (measurableSet_Ioo (a := gaussianIntervalLeft hv0 hε0 p.2)
        (b := gaussianIntervalLeft hv0 hε0 p.2 + ε))
      have hfin : γ (E ∩ Ioo (gaussianIntervalLeft hv0 hε0 p.2)
          (gaussianIntervalLeft hv0 hε0 p.2 + ε)) ≠ ∞ := measure_ne_top γ _
      rw [show E ∩ (Ioo (gaussianIntervalLeft hv0 hε0 p.2)
        (gaussianIntervalLeft hv0 hε0 p.2 + ε))ᶜ = E \ Ioo (gaussianIntervalLeft hv0 hε0 p.2)
        (gaussianIntervalLeft hv0 hε0 p.2 + ε) from rfl]
      have hadd : γ (E \ Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε)) +
          γ (E ∩ Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε)) = γ E := by
        rw [add_comm]; exact hsub
      exact (ENNReal.eq_sub_of_add_eq hfin hadd)
    rw [hEq]
    exact measurable_const.sub
      (measurable_kernel_inter_Ioo (Kernel.const Unit γ) (measurable_const (a := ())) ha_meas hb_meas hE)
  open Classical in
  let branchFn : Ω × ℝ → ℝ≥0∞ := fun p =>
      γ (E ∩ (Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε))ᶜ) +
      γ (Ioo (gaussianIntervalLeft hv0 hε0 p.2) (gaussianIntervalLeft hv0 hε0 p.2 + ε)) *
        (ENNReal.ofReal
            ((((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
                ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) - p.2) /
             (((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
                ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) -
              ((μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2)).toReal⁻¹ *
                ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1)))) *
          ((μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2))⁻¹ *
            μ p.1 (E ∩ Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2)) +
         ENNReal.ofReal (1 -
            ((((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
                ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) - p.2) /
             (((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))).toReal⁻¹ *
                ∫ x in Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε), x ∂(μ p.1)) -
              ((μ p.1 (Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2)).toReal⁻¹ *
                ∫ x in Ioo (gaussianIntervalLeft hv0 hε0 p.2) p.2, x ∂(μ p.1))))) *
          ((μ p.1 (Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε)))⁻¹ *
            μ p.1 (E ∩ Ioo p.2 (gaussianIntervalLeft hv0 hε0 p.2 + ε))))
  have h_branch : Measurable branchFn :=
    h_γEc.add (h_γA.mul (((ENNReal.measurable_ofReal.comp h_θ).mul
      (h_pL.inv.mul h_EL)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub h_θ)).mul (h_pR.inv.mul h_ER))))
  have h_eq_branch : (fun p : Ω × ℝ => pointPerturbFun μ hε0 hsmall p E) =
      fun p : Ω × ℝ => open Classical in if p ∈ G then branchFn p else gaussianReal 0 1 E := by
    ext p
    unfold pointPerturbFun
    by_cases hp : p ∈ G
    · have hp' : p.2 ∈ twoSidedSupport (μ p.1) ∧ p.2 ∈ Icc (-R) R := ⟨hp.1, hp.2.2⟩
      simp only [hp, hp', and_self, ite_true, perturbMeasure, Measure.add_apply,
        Measure.restrict_apply hE, Measure.smul_apply, smul_eq_mul, branchFn, γ, v]
    · have hp' : ¬ (p.2 ∈ twoSidedSupport (μ p.1) ∧ p.2 ∈ Icc (-R) R) := by
        intro h; exact hp ⟨h.1, ⟨mem_univ _, h.2⟩⟩
      simp only [hp, hp', ite_false]
  rw [h_eq_branch]
  open Classical in exact Measurable.ite hG h_branch measurable_const

/-- The mixture perturbation Markov kernel: for each `y` with `0 < μ y univ`, average
`pointPerturbFun μ hε0 hsmall (y, xbar)` over `xbar ~ (μ y univ)⁻¹ • μ y`; otherwise
use `N(0, 1)`. -/
def mixturePerturbKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Kernel Ω ℝ)
    [IsFiniteKernel μ] {R ε : ℝ} (hε0 : 0 < ε)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2) : Kernel Ω ℝ where
  toFun y :=
    if 0 < μ y univ then
      ((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))
    else
      gaussianReal 0 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hpos : MeasurableSet {y : Ω | 0 < μ y univ} :=
      measurableSet_lt measurable_const (Kernel.measurable_coe μ MeasurableSet.univ)
    have hbind : Measurable fun y : Ω =>
        (((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))) E := by
      have hEq : (fun y : Ω =>
            (((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))) E) =
          fun y : Ω => (μ y univ)⁻¹ *
            ∫⁻ xbar, pointPerturbFun μ hε0 hsmall (y, xbar) E ∂(μ y) := by
        ext y
        have hpm : Measurable fun xbar : ℝ => pointPerturbFun μ hε0 hsmall (y, xbar) :=
          (measurable_pointPerturbFun μ hε0 hsmall).comp measurable_prodMk_left
        rw [Measure.bind_apply hE hpm.aemeasurable, lintegral_smul_measure, smul_eq_mul]
      rw [hEq]
      exact (Kernel.measurable_coe μ MeasurableSet.univ).inv.mul
        (Measurable.lintegral_kernel_prod_right
          ((Measure.measurable_coe hE).comp (measurable_pointPerturbFun μ hε0 hsmall)))
    have h_eq_ite : (fun y : Ω =>
        (if 0 < μ y univ then
          ((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))
        else gaussianReal 0 1) E) =
        fun y : Ω => if 0 < μ y univ then
          (((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))) E
        else gaussianReal 0 1 E := by
      ext y; by_cases hy : 0 < μ y univ <;> simp [hy]
    rw [h_eq_ite]
    exact Measurable.ite hpos hbind measurable_const

lemma pointPerturbFun_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Kernel Ω ℝ)
    [IsFiniteKernel μ] {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (y : Ω) [NullSingletonClass (μ y)]
    {xbar : ℝ} (hxbar_supp : xbar ∈ twoSidedSupport (μ y)) (hxbar_Icc : xbar ∈ Icc (-R) R) :
    IsNonatomic1SubGaussian (pointPerturbFun μ hε0 hsmall (y, xbar)) ∧
    ∀ {h : ℝ → ℝ} {S : Set ℝ} {c δ : ℝ},
      0 ≤ c → 0 ≤ δ →
      Integrable h (pointPerturbFun μ hε0 hsmall (y, xbar)) →
      (∀ x, c * f x ≤ h x) →
      (∀ x ∈ S, c * f x + δ ≤ h x) →
      μ y Sᶜ = 0 →
      c + Real.exp (-(R + 1) ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε -
          c * ((Real.exp ((R + 1) ^ 2) + Real.exp (R + 1 / 2)) / 2) * ε ^ 3 ≤
        ∫ x, h x ∂pointPerturbFun μ hε0 hsmall (y, xbar) := by
  let v : ℝ≥0 := ⟨1 - Real.exp ((R + 1) ^ 2) * ε ^ 3, by linarith⟩
  have hv0 : v ≠ 0 := by
    intro h
    have hv_eq : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change 1 - Real.exp ((R + 1) ^ 2) * ε ^ 3 = 0 at hv_eq
    linarith
  let a := gaussianIntervalLeft hv0 hε0 xbar
  have ha_mem : a ∈ Ioo (xbar - ε) xbar := gaussianIntervalLeft_mem hv0 hε0 xbar
  have hmean_match : ∫ x in Ioo a (a + ε), x ∂gaussianReal 0 v =
      xbar * (gaussianReal 0 v).real (Ioo a (a + ε)) := gaussianIntervalLeft_mean hv0 hε0 xbar
  have ha_lt : a < xbar := ha_mem.2
  have hb_gt : xbar < a + ε := by linarith [ha_mem.1]
  have hL : 0 < μ y (Ioo a xbar) := by
    simpa [sub_sub_cancel] using (hxbar_supp (xbar - a) (by linarith)).1
  have hR' : 0 < μ y (Ioo xbar (a + ε)) := by
    simpa [add_sub_cancel] using (hxbar_supp (a + ε - xbar) (by linarith)).2
  let pL : ℝ≥0∞ := μ y (Ioo a xbar)
  let pR : ℝ≥0∞ := μ y (Ioo xbar (a + ε))
  have hpL_ne_top : pL ≠ ∞ := measure_ne_top _ _
  have hpR_ne_top : pR ≠ ∞ := measure_ne_top _ _
  have hpL_ne_zero : pL ≠ 0 := hL.ne'
  have hpR_ne_zero : pR ≠ 0 := hR'.ne'
  let νL : Measure ℝ := pL⁻¹ • (μ y).restrict (Ioo a xbar)
  let νR : Measure ℝ := pR⁻¹ • (μ y).restrict (Ioo xbar (a + ε))
  haveI hProbL : IsProbabilityMeasure νL :=
    ⟨by simp [νL, pL, ENNReal.inv_mul_cancel hpL_ne_zero hpL_ne_top]⟩
  haveI hProbR : IsProbabilityMeasure νR :=
    ⟨by simp [νR, pR, ENNReal.inv_mul_cancel hpR_ne_zero hpR_ne_top]⟩
  haveI hNoAtomL : NullSingletonClass νL := ⟨fun x => by
    have h0 : μ y ({x} ∩ Ioo a xbar) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [νL, Measure.restrict_apply (measurableSet_singleton x), h0]⟩
  haveI hNoAtomR : NullSingletonClass νR := ⟨fun x => by
    have h0 : μ y ({x} ∩ Ioo xbar (a + ε)) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [νR, Measure.restrict_apply (measurableSet_singleton x), h0]⟩
  have hSuppL : νL (Ioo a xbar)ᶜ = 0 := by simp [νL, Measure.restrict_apply measurableSet_Ioo.compl]
  have hSuppR : νR (Ioo xbar (a + ε))ᶜ = 0 := by simp [νR, Measure.restrict_apply measurableSet_Ioo.compl]
  have hIntL : Integrable id νL := by
    refine (integrable_const (max |a| |xbar|)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hSuppL] with x hx
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self xbar, le_max_left |a| |xbar|,
      le_max_right |a| |xbar|, hx.1, hx.2]
  have hIntR : Integrable id νR := by
    refine (integrable_const (max |xbar| |a + ε|)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hSuppR] with x hx
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le xbar, le_abs_self (a + ε), le_max_left |xbar| |a + ε|,
      le_max_right |xbar| |a + ε|, hx.1, hx.2]
  let mL : ℝ := ∫ x, x ∂νL
  let mR : ℝ := ∫ x, x ∂νR
  have hmL_lt : mL < xbar := by
    have hae_pos : ∀ᵐ x ∂νL, 0 < xbar - x := (ae_iff.mpr hSuppL).mono fun x hx => by linarith [hx.2]
    have hpos : 0 < ∫ x, (xbar - x) ∂νL := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h => h.le)
        ((integrable_const xbar).sub hIntL)).mpr ?_
      have h1 : νL {x | 0 < xbar - x} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_lt measurable_const
          (measurable_const.sub measurable_id))).mp (ae_iff.mp hae_pos)
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = νL {x | 0 < xbar - x} := h1.symm
        _ ≤ νL (Function.support fun x => xbar - x) := measure_mono fun x hx => ne_of_gt hx
    have heq : ∫ x, (xbar - x) ∂νL = xbar - mL := by
      change ∫ x, (xbar - id x) ∂νL = xbar - mL
      rw [integral_sub (integrable_const xbar) hIntL]; simp [mL]
    linarith
  have hmR_gt : xbar < mR := by
    have hae_pos : ∀ᵐ x ∂νR, 0 < x - xbar := (ae_iff.mpr hSuppR).mono fun x hx => by linarith [hx.1]
    have hpos : 0 < ∫ x, (x - xbar) ∂νR := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h => h.le)
        (hIntR.sub (integrable_const xbar))).mpr ?_
      have h1 : νR {x | 0 < x - xbar} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_lt measurable_const
          (measurable_id.sub_const xbar))).mp (ae_iff.mp hae_pos)
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = νR {x | 0 < x - xbar} := h1.symm
        _ ≤ νR (Function.support fun x => x - xbar) := measure_mono fun x hx => ne_of_gt hx
    have heq : ∫ x, (x - xbar) ∂νR = mR - xbar := by
      change ∫ x, (id x - xbar) ∂νR = mR - xbar
      rw [integral_sub hIntR (integrable_const xbar)]; simp [mR]
    linarith
  have hden : 0 < mR - mL := by linarith
  let θ : ℝ := (mR - xbar) / (mR - mL)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = (xbar - mL) / (mR - mL) := by simp [θ]; field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hden.le
  let ν : Measure ℝ := ENNReal.ofReal θ • νL + ENNReal.ofReal (1 - θ) • νR
  haveI hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ← ENNReal.ofReal_add hθ0 hθ1]⟩
  haveI hν_noatom : NullSingletonClass ν := ⟨fun x => by simp [ν, measure_singleton x]⟩
  have hν_supp : ν (Ioo a (a + ε))ᶜ = 0 := by
    have hLsub : νL (Ioo a (a + ε))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (Ioo_subset_Ioo le_rfl hb_gt.le)) hSuppL
    have hRsub : νR (Ioo a (a + ε))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (Ioo_subset_Ioo ha_lt.le le_rfl)) hSuppR
    simp [ν, hLsub, hRsub]
  have hν_int : Integrable id ν :=
    (hIntL.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hIntR.smul_measure ENNReal.ofReal_ne_top)
  have hν_mean : ∫ x, x ∂ν = xbar := by
    change ∫ x, id x ∂(ENNReal.ofReal θ • νL + ENNReal.ofReal (1 - θ) • νR) = xbar
    rw [integral_add_measure (hIntL.smul_measure ENNReal.ofReal_ne_top)
        (hIntR.smul_measure ENNReal.ofReal_ne_top)]
    have hL_eq : ∫ x, id x ∂(ENNReal.ofReal θ • νL) = θ * mL := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hθ0, smul_eq_mul]; rfl
    have hR_eq : ∫ x, id x ∂(ENNReal.ofReal (1 - θ) • νR) = (1 - θ) * mR := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hθ1, smul_eq_mul]; rfl
    rw [hL_eq, hR_eq]
    simp [θ]; field_simp; ring
  have h_eq : pointPerturbFun μ hε0 hsmall (y, xbar) = perturbMeasure v a ε ν := by
    unfold pointPerturbFun
    have hcond : xbar ∈ twoSidedSupport (μ y) ∧ xbar ∈ Icc (-R) R := ⟨hxbar_supp, hxbar_Icc⟩
    have hmL_eq : pL.toReal⁻¹ * ∫ x in Ioo a xbar, x ∂(μ y) = mL := by
      change pL.toReal⁻¹ * ∫ x in Ioo a xbar, x ∂(μ y) = ∫ x, x ∂(pL⁻¹ • (μ y).restrict (Ioo a xbar))
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hmR_eq : pR.toReal⁻¹ * ∫ x in Ioo xbar (a + ε), x ∂(μ y) = mR := by
      change pR.toReal⁻¹ * ∫ x in Ioo xbar (a + ε), x ∂(μ y) =
        ∫ x, x ∂(pR⁻¹ • (μ y).restrict (Ioo xbar (a + ε)))
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    simp only [hcond, and_self, ite_true]
    simp only [a, pL, pR, hmL_eq, hmR_eq, θ, ν, νL, νR, v]
  rw [h_eq]
  refine ⟨perturb_isNonatomic1SubGaussian hR hxbar_Icc hε0 hε1 hsmall ha_mem hmean_match
      hν_supp hν_int hν_mean, ?_⟩
  intro h S c δ hc hδ h_int h_ge h_boost hμ_S
  have hν_S : ν Sᶜ = 0 := by
    have h1 : νL Sᶜ = 0 := by
      have : (μ y).restrict (Ioo a xbar) Sᶜ = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hμ_S])) (by simp)
      simp [νL, this]
    have h2 : νR Sᶜ = 0 := by
      have : (μ y).restrict (Ioo xbar (a + ε)) Sᶜ = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hμ_S])) (by simp)
      simp [νR, this]
    simp [ν, h1, h2]
  exact perturb_integral_ge hR hxbar_Icc hε0 hε1 hsmall ha_mem hmean_match
    hν_supp hν_int hν_mean hc hδ h_int h_ge h_boost hν_S

lemma pointPerturbFun_isProb {Ω : Type*} [MeasurableSpace Ω] (μ : Kernel Ω ℝ)
    [IsFiniteKernel μ] {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (y : Ω) [NullSingletonClass (μ y)] (xbar : ℝ) :
    IsProbabilityMeasure (pointPerturbFun μ hε0 hsmall (y, xbar)) := by
  by_cases h : xbar ∈ twoSidedSupport (μ y) ∧ xbar ∈ Icc (-R) R
  · exact (pointPerturbFun_spec μ hR hε0 hε1 hsmall y h.1 h.2).1.isProb
  · unfold pointPerturbFun
    simp only [h, ite_false]
    infer_instance

lemma mixturePerturbKernel_isNonatomic1SubGaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Kernel Ω ℝ) [IsFiniteKernel μ] {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (hμ_noatom : ∀ y, NullSingletonClass (μ y))
    (hμ_box : ∀ y, μ y (Icc (-R) R)ᶜ = 0) (y : Ω) :
    IsNonatomic1SubGaussian (mixturePerturbKernel μ hε0 hsmall y) := by
  change IsNonatomic1SubGaussian (if 0 < μ y univ then
      ((μ y univ)⁻¹ • μ y).bind (fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar))
    else gaussianReal 0 1)
  by_cases hy : 0 < μ y univ
  · simp only [hy, ite_true]
    haveI hprob : IsProbabilityMeasure ((μ y univ)⁻¹ • μ y) :=
      ⟨by simp [ENNReal.inv_mul_cancel hy.ne' (measure_ne_top _ _)]⟩
    haveI := hμ_noatom y
    have hgood : ∀ᵐ xbar ∂((μ y univ)⁻¹ • μ y),
        xbar ∈ twoSidedSupport (μ y) ∧ xbar ∈ Icc (-R) R := by
      rw [ae_iff]
      have hsub : {x | ¬ (x ∈ twoSidedSupport (μ y) ∧ x ∈ Icc (-R) R)} ⊆
          (twoSidedSupport (μ y))ᶜ ∪ (Icc (-R) R)ᶜ := by
        intro x hx
        by_contra h
        rw [mem_union, mem_compl_iff, mem_compl_iff, not_or] at h
        exact hx ⟨not_not.mp h.1, not_not.mp h.2⟩
      have h0 : μ y {x | ¬ (x ∈ twoSidedSupport (μ y) ∧ x ∈ Icc (-R) R)} = 0 :=
        measure_mono_null hsub (measure_union_null (two_sided_support_full_measure (μ y)) (hμ_box y))
      rw [Measure.smul_apply, smul_eq_mul, h0, mul_zero]
    exact isNonatomic1SubGaussian_bind
      ((measurable_pointPerturbFun μ hε0 hsmall).comp measurable_prodMk_left)
      (fun xbar => pointPerturbFun_isProb μ hR hε0 hε1 hsmall y xbar)
      (hgood.mono fun xbar ⟨hs, hI⟩ =>
        (pointPerturbFun_spec μ hR hε0 hε1 hsmall y hs hI).1)
  · simp only [hy, ite_false]
    exact gaussianReal_isNonatomic1SubGaussian one_ne_zero le_rfl

lemma mixturePerturbKernel_isMarkovKernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Kernel Ω ℝ) [IsFiniteKernel μ] {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (hμ_noatom : ∀ y, NullSingletonClass (μ y))
    (hμ_box : ∀ y, μ y (Icc (-R) R)ᶜ = 0) :
    IsMarkovKernel (mixturePerturbKernel μ hε0 hsmall) :=
  ⟨fun y => (mixturePerturbKernel_isNonatomic1SubGaussian μ hR hε0 hε1 hsmall hμ_noatom hμ_box y).isProb⟩

lemma mixturePerturbKernel_integral_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Kernel Ω ℝ) [IsFiniteKernel μ] {R ε : ℝ} (hR : 0 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
    (hμ_noatom : ∀ y, NullSingletonClass (μ y))
    (hμ_box : ∀ y, μ y (Icc (-R) R)ᶜ = 0)
    {y : Ω} (hy : 0 < μ y univ) {h : ℝ → ℝ} (hh_meas : Measurable h) {S : Set ℝ} {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h_int : Integrable h (mixturePerturbKernel μ hε0 hsmall y))
    (h_ge : ∀ x, c * f x ≤ h x)
    (h_boost : ∀ x ∈ S, c * f x + δ ≤ h x)
    (hμ_S : μ y Sᶜ = 0) :
    c + Real.exp (-(R + 1) ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε -
        c * ((Real.exp ((R + 1) ^ 2) + Real.exp (R + 1 / 2)) / 2) * ε ^ 3 ≤
      ∫ x, h x ∂mixturePerturbKernel μ hε0 hsmall y := by
  let μmix : Measure ℝ := (μ y univ)⁻¹ • μ y
  haveI hprob : IsProbabilityMeasure μmix :=
    ⟨by simp [μmix, ENNReal.inv_mul_cancel hy.ne' (measure_ne_top _ _)]⟩
  let η : ℝ → Measure ℝ := fun xbar => pointPerturbFun μ hε0 hsmall (y, xbar)
  have hη_meas : Measurable η :=
    (measurable_pointPerturbFun μ hε0 hsmall).comp measurable_prodMk_left
  have hEq : mixturePerturbKernel μ hε0 hsmall y = μmix.bind η := by
    change (if 0 < μ y univ then μmix.bind η else gaussianReal 0 1) = μmix.bind η
    simp [hy]
  rw [hEq] at h_int ⊢
  rw [integral_bind_eq hη_meas
    (fun xbar => pointPerturbFun_isProb μ hR hε0 hε1 hsmall y xbar) h_int]
  haveI := hμ_noatom y
  have hgood : ∀ᵐ xbar ∂μmix, xbar ∈ twoSidedSupport (μ y) ∧ xbar ∈ Icc (-R) R := by
    rw [ae_iff]
    have hsub : {x | ¬ (x ∈ twoSidedSupport (μ y) ∧ x ∈ Icc (-R) R)} ⊆
        (twoSidedSupport (μ y))ᶜ ∪ (Icc (-R) R)ᶜ := by
      intro x hx
      by_contra h
      rw [mem_union, mem_compl_iff, mem_compl_iff, not_or] at h
      exact hx ⟨not_not.mp h.1, not_not.mp h.2⟩
    have h0 : μ y {x | ¬ (x ∈ twoSidedSupport (μ y) ∧ x ∈ Icc (-R) R)} = 0 :=
      measure_mono_null hsub (measure_union_null (two_sided_support_full_measure (μ y)) (hμ_box y))
    rw [Measure.smul_apply, smul_eq_mul, h0, mul_zero]
  have h_int_ae : ∀ᵐ xbar ∂μmix, Integrable h (η xbar) := by
    let κη : Kernel ℝ ℝ := Kernel.mk η hη_meas
    haveI : IsMarkovKernel κη := ⟨fun xbar => pointPerturbFun_isProb μ hR hε0 hε1 hsmall y xbar⟩
    have hfin := h_int.hasFiniteIntegral
    rw [hasFiniteIntegral_def, Measure.lintegral_bind hη_meas.aemeasurable hh_meas.eNorm.aemeasurable] at hfin
    have hmeas_int : Measurable fun xbar : ℝ => ∫⁻ x, ‖h x‖ₑ ∂η xbar :=
      Measurable.lintegral_kernel_prod_right (κ := κη) (hh_meas.eNorm.comp measurable_snd)
    exact (ae_lt_top hmeas_int hfin.ne).mono fun xbar hx =>
      ⟨hh_meas.aestronglyMeasurable, hx⟩
  let lb : ℝ := c + Real.exp (-(R + 1) ^ 2) / Real.sqrt (2 * Real.pi) * δ * ε -
    c * ((Real.exp ((R + 1) ^ 2) + Real.exp (R + 1 / 2)) / 2) * ε ^ 3
  have hpt : ∀ᵐ xbar ∂μmix, lb ≤ ∫ x, h x ∂η xbar := by
    filter_upwards [hgood, h_int_ae] with xbar ⟨hs, hI⟩ hIx
    exact (pointPerturbFun_spec μ hR hε0 hε1 hsmall y hs hI).2 hc hδ hIx h_ge h_boost hμ_S
  have hInt_inner : Integrable (fun xbar => ∫ x, h x ∂η xbar) μmix := by
    let κη : Kernel ℝ ℝ := Kernel.mk η hη_meas
    haveI : IsMarkovKernel κη := ⟨fun xbar => pointPerturbFun_isProb μ hR hε0 hε1 hsmall y xbar⟩
    have hfin := h_int.hasFiniteIntegral
    rw [hasFiniteIntegral_def, Measure.lintegral_bind hη_meas.aemeasurable hh_meas.eNorm.aemeasurable] at hfin
    refine ⟨((hh_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κη)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    calc ∫⁻ xbar, ‖∫ x, h x ∂η xbar‖ₑ ∂μmix
        ≤ ∫⁻ xbar, ∫⁻ x, ‖h x‖ₑ ∂η xbar ∂μmix :=
          lintegral_mono fun xbar => enorm_integral_le_lintegral_enorm h
      _ < ∞ := hfin
  calc lb = ∫ _ : ℝ, lb ∂μmix := by simp
    _ ≤ ∫ xbar, ∫ x, h x ∂η xbar ∂μmix := integral_mono_ae (integrable_const _) hInt_inner hpt

/-! #### 7.4 Finite-horizon paths, conditional nonatomic 1-subGaussian laws, and admissibility -/

/-- The space of sample paths `(X_1, ..., X_t)` of length `t ∈ ℕ₀`. -/
abbrev Path : ℕ → Type
  | 0 => Unit
  | t + 1 => Path t × ℝ

instance instMeasurableSpacePath : ∀ (t : ℕ), MeasurableSpace (Path t)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | t + 1 => @Prod.instMeasurableSpace (Path t) ℝ (instMeasurableSpacePath t) inferInstance

/-- The value of the exponential supermartingale (23) along a path of length `t`. -/
def eVal : ∀ {t : ℕ}, Path t → ℝ
  | 0, _ => 1
  | _ + 1, (y, x) => eVal y * f x

lemma eVal_pos : ∀ {t : ℕ} (y : Path t), 0 < eVal y
  | 0, _ => one_pos
  | _ + 1, (y, x) => mul_pos (eVal_pos y) (f_pos x)

lemma eVal_nonneg {t : ℕ} (y : Path t) : 0 ≤ eVal y := (eVal_pos y).le

lemma measurable_eVal : ∀ {t : ℕ}, Measurable (@eVal t)
  | 0 => measurable_const
  | _ + 1 => (measurable_eVal.comp measurable_fst).mul (measurable_f.comp measurable_snd)

/-- The compact cube `[-R, R]^t ⊆ Path t`. -/
def box (R : ℝ) : ∀ (t : ℕ), Set (Path t)
  | 0 => univ
  | t + 1 => box R t ×ˢ Icc (-R) R

lemma measurableSet_box (R : ℝ) : ∀ (t : ℕ), MeasurableSet (box R t)
  | 0 => MeasurableSet.univ
  | t + 1 => (measurableSet_box R t).prod measurableSet_Icc

lemma eVal_le_of_mem_box {R : ℝ} (hR : 0 ≤ R) :
    ∀ {t : ℕ} {y : Path t}, y ∈ box R t → eVal y ≤ Real.exp ((R + 1 / 2) * (t : ℝ))
  | 0, _, _ => by simp [eVal]
  | t + 1, (y, x), ⟨hy, hx⟩ => by
    have ih := eVal_le_of_mem_box hR hy
    have hfx : f x ≤ Real.exp (R + 1 / 2) := by
      unfold f; apply Real.exp_le_exp.mpr; linarith [hx.2]
    calc eVal y * f x
        ≤ Real.exp ((R + 1 / 2) * (t : ℝ)) * Real.exp (R + 1 / 2) :=
          mul_le_mul ih hfx (f_nonneg x) (Real.exp_pos _).le
      _ = Real.exp ((R + 1 / 2) * ((t + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; push_cast; ring_nf

/-- A probability measure `Q` on `Path t` belongs to the class `Q_na` of conditionally
nonatomic, centered, 1-subGaussian laws up to horizon `t` if each increment `X_k`
given `(X_1, ..., X_{k-1})` is almost surely nonatomic, mean zero, and 1-subGaussian. -/
def IsCondNonatomic1SubGaussian : ∀ {t : ℕ}, Measure (Path t) → Prop
  | 0, Q => IsProbabilityMeasure Q
  | t + 1, Q =>
      ∃ (P : Measure (Path t)) (κ : Kernel (Path t) ℝ),
        IsCondNonatomic1SubGaussian P ∧
        IsMarkovKernel κ ∧
        (∀ᵐ y ∂P, IsNonatomic1SubGaussian (κ y)) ∧
        Q = P ⊗ₘ κ

lemma IsCondNonatomic1SubGaussian.isProb :
    ∀ {t : ℕ} {Q : Measure (Path t)}, IsCondNonatomic1SubGaussian Q → IsProbabilityMeasure Q
  | 0, _, hQ => hQ
  | _ + 1, _, ⟨P, κ, hP, hκ, _, hQ⟩ => by
    haveI : IsProbabilityMeasure P := hP.isProb
    haveI : IsMarkovKernel κ := hκ
    rw [hQ]
    constructor
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp

/-- Standard i.i.d. Gaussian law `N(0, 1)^{\otimes t}` on `Path t`. -/
def gaussianSeq : ∀ (t : ℕ), Measure (Path t)
  | 0 => Measure.dirac ()
  | t + 1 => gaussianSeq t ⊗ₘ Kernel.const (Path t) (gaussianReal 0 1)

lemma gaussianSeq_isCondNonatomic1SubGaussian :
    ∀ (t : ℕ), IsCondNonatomic1SubGaussian (gaussianSeq t)
  | 0 => by
    change IsProbabilityMeasure (Measure.dirac ())
    exact Measure.dirac.isProbabilityMeasure
  | t + 1 =>
    ⟨gaussianSeq t, Kernel.const (Path t) (gaussianReal 0 1),
      gaussianSeq_isCondNonatomic1SubGaussian t,
      ⟨fun _ => inferInstance⟩,
      ae_of_all _ fun _ => gaussianReal_isNonatomic1SubGaussian one_ne_zero le_rfl,
      rfl⟩

lemma integral_eVal_gaussianSeq (t : ℕ) :
    Integrable (@eVal t) (gaussianSeq t) ∧ ∫ y, eVal y ∂gaussianSeq t = 1 := by
  induction t with
  | zero =>
    constructor
    · exact integrable_dirac (show ‖@eVal 0 ()‖ₑ < ∞ by simp [eVal])
    · change ∫ y, (1 : ℝ) ∂Measure.dirac () = 1
      simp
  | succ t ih =>
    obtain ⟨hInt_t, hEq_t⟩ := ih
    haveI : IsProbabilityMeasure (gaussianSeq t) :=
      (gaussianSeq_isCondNonatomic1SubGaussian t).isProb
    have hγ := gaussianReal_isNonatomic1SubGaussian (v := 1) one_ne_zero le_rfl
    have hf_eq : ∫ x, f x ∂gaussianReal 0 1 = 1 := by
      have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
        ext x; unfold f; rw [← Real.exp_add]; ring_nf
      rw [heq, integral_const_mul]
      have hmgf : ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
        have := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1
        change ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = _ at this
        rw [this]; congr 1; norm_num
      rw [hmgf, ← Real.exp_add]; norm_num
    have hInt : Integrable (@eVal (t + 1)) (gaussianSeq (t + 1)) := by
      rw [gaussianSeq, Measure.compProd_const]
      exact hInt_t.mul_prod hγ.integrable_f
    refine ⟨hInt, ?_⟩
    have heq_prod : gaussianSeq (t + 1) = (gaussianSeq t).prod (gaussianReal 0 1) := by
      rw [gaussianSeq, Measure.compProd_const]
    rw [heq_prod]
    change ∫ p : Path t × ℝ, eVal p.1 * f p.2 ∂(gaussianSeq t).prod (gaussianReal 0 1) = 1
    rw [integral_prod_mul, hEq_t, hf_eq, mul_one]

/-- **Quantitative multi-step lower bound (Theorem 2 induction):**
For every horizon `t ∈ ℕ₀` and bound `R ≥ 0`, there exist constants `a > 0` and `b ≥ 0`
such that whenever a valid dominating `g : Path t → ℝ` exceeds `eVal` by at least `δ > 0`
on a `Q₁`-positive measurable set `B ⊆ [-R, R]^t`, there exists a conditionally nonatomic
1-subGaussian law `Q*` with `∫ g dQ* ≥ 1 + a * δ * ε^(2^t - 1) - b * ε^(2^t)`. -/
theorem exists_cond_lower_bound :
    ∀ (t : ℕ) (R : ℝ) (_hR : 0 ≤ R),
    ∃ (a b : ℝ), 0 < a ∧ 0 ≤ b ∧
    ∀ (g : Path t → ℝ) (_hg_meas : Measurable g) (δ : ℝ) (_hδ : 0 < δ)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      (_hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2)
      (Q₁ : Measure (Path t)) (_hQ₁ : IsCondNonatomic1SubGaussian Q₁)
      (B : Set (Path t)) (_hB_meas : MeasurableSet B)
      (_hB_box : B ⊆ box R t) (_hB_pos : 0 < Q₁ B)
      (_hg_int : ∀ Q : Measure (Path t), IsCondNonatomic1SubGaussian Q → Integrable g Q)
      (_hg_ge : ∀ y : Path t, eVal y ≤ g y)
      (_hg_boost : ∀ y ∈ B, eVal y + δ ≤ g y),
    ∃ Qstar : Measure (Path t),
      IsCondNonatomic1SubGaussian Qstar ∧
      1 + a * δ * ε ^ (2 ^ t - 1) - b * ε ^ (2 ^ t) ≤ ∫ y, g y ∂Qstar := by
  intro t
  induction t with
  | zero =>
    intro R _hR
    refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intro g _hg_meas δ _hδ ε _hε0 _hε1 _hsmall Q₁ hQ₁ B _hB_meas _hB_box hB_pos _hg_int _hg_ge hg_boost
    haveI : IsProbabilityMeasure Q₁ := hQ₁.isProb
    have hmem : () ∈ B := by
      by_contra h
      have hBempty : B = ∅ := by ext ⟨⟩; simp [h]
      rw [hBempty, measure_empty] at hB_pos
      exact lt_irrefl _ hB_pos
    refine ⟨Q₁, hQ₁, ?_⟩
    have hg_eq : ∫ y : Path 0, g y ∂Q₁ = g () := by
      have hge : ∀ y : Path 0, g y = g () := fun y => congrArg g (Subsingleton.elim y ())
      rw [integral_congr_ae (ae_of_all Q₁ hge), integral_const, smul_eq_mul, Measure.real,
        measure_univ]
      simp
    rw [hg_eq]
    have hb := hg_boost () hmem
    simp [eVal] at hb ⊢
    linarith
  | succ t ih =>
    intro R hR
    obtain ⟨at_, bt_, hat, hbt, hih⟩ := ih R hR
    let c₁ : ℝ := Real.exp (-(R + 1) ^ 2) / Real.sqrt (2 * Real.pi)
    let c₂ : ℝ := (Real.exp ((R + 1) ^ 2) + Real.exp (R + 1 / 2)) / 2
    let C : ℝ := Real.exp ((R + 1 / 2) * (t : ℝ))
    have hc₁ : 0 < c₁ := by positivity
    have hc₂ : 0 < c₂ := by positivity
    have hC : 0 < C := Real.exp_pos _
    refine ⟨at_ * c₁, at_ * C * c₂ + bt_, mul_pos hat hc₁, by positivity, ?_⟩
    intro g hg_meas δ hδ ε hε0 hε1 hsmall Q₁ hQ₁ B hB_meas hB_box hB_pos hg_int hg_ge hg_boost
    obtain ⟨P₁, κ₁, hP₁, hκ₁, hκ₁_ae, hQ₁_eq⟩ := hQ₁
    haveI := hP₁.isProb
    haveI := hκ₁
    -- Modify κ₁ on a measurable P₁-null superset of the bad set so every fiber is nonatomic and 1-subGaussian
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hκ₁_ae)
    have hκ₁_good_meas : ∀ E, MeasurableSet E →
        Measurable fun y : Path t => open Classical in (if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1) E := fun E hE => by
      have heq : (fun y : Path t => open Classical in (if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1) E) =
          fun y : Path t => open Classical in if y ∈ Nᶜ then κ₁ y E else gaussianReal 0 1 E := by
        ext y; open Classical in by_cases hy : y ∈ Nᶜ <;> simp [hy]
      rw [heq]
      open Classical in exact Measurable.ite hN_meas.compl (Kernel.measurable_coe κ₁ hE) measurable_const
    let κ₁_good : Kernel (Path t) ℝ :=
      { toFun := fun y => open Classical in if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1
        measurable' := Measure.measurable_of_measurable_coe _ hκ₁_good_meas }
    haveI : IsMarkovKernel κ₁_good := ⟨fun y => by
      open Classical in
      change IsProbabilityMeasure (if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1)
      open Classical in by_cases hy : y ∈ Nᶜ <;> simp [hy] <;> infer_instance⟩
    have hκ₁_good_sub : ∀ y, IsNonatomic1SubGaussian (κ₁_good y) := fun y => by
      open Classical in
      change IsNonatomic1SubGaussian (if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1)
      open Classical in
      by_cases hy : y ∈ Nᶜ
      · simp only [hy, ite_true]
        by_contra hbad
        exact hy (hN_sub hbad)
      · simp only [hy, ite_false]
        exact gaussianReal_isNonatomic1SubGaussian one_ne_zero le_rfl
    have hκ₁_good_ae : κ₁_good =ᵐ[P₁] κ₁ := by
      filter_upwards [ae_iff.mpr (show P₁ {y | ¬ y ∈ Nᶜ} = 0 by simpa using hN_null)] with y hy
      open Classical in
      change (if y ∈ Nᶜ then κ₁ y else gaussianReal 0 1) = κ₁ y
      simp [hy]
    let μ : Kernel (Path t) ℝ := sectionKernel κ₁_good B hB_meas
    haveI : IsFiniteKernel μ := sectionKernel_isFinite κ₁_good B hB_meas
    have hμ_noatom : ∀ y, NullSingletonClass (μ y) := fun y => by
      constructor; intro x
      haveI := (hκ₁_good_sub y).noAtoms
      have h0 : κ₁_good y ({x} ∩ Prod.mk y ⁻¹' B) = 0 :=
        measure_mono_null inter_subset_left (measure_singleton x)
      simp [μ, sectionKernel_apply, Measure.restrict_apply (measurableSet_singleton x), h0]
    have hμ_box : ∀ y, μ y (Icc (-R) R)ᶜ = 0 := fun y => by
      have hsub : Prod.mk y ⁻¹' B ⊆ Icc (-R) R := fun x hx => (hB_box hx).2
      rw [sectionKernel_apply, Measure.restrict_apply measurableSet_Icc.compl]
      have : (Icc (-R) R)ᶜ ∩ Prod.mk y ⁻¹' B = ∅ := by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; exact h1 (hsub h2)
      rw [this, measure_empty]
    let κstar : Kernel (Path t) ℝ := mixturePerturbKernel μ hε0 hsmall
    haveI hκstar_markov : IsMarkovKernel κstar :=
      mixturePerturbKernel_isMarkovKernel μ hR hε0 hε1 hsmall hμ_noatom hμ_box
    have hκstar_sub : ∀ y, IsNonatomic1SubGaussian (κstar y) :=
      mixturePerturbKernel_isNonatomic1SubGaussian μ hR hε0 hε1 hsmall hμ_noatom hμ_box
    let g' : Path t → ℝ := fun y => ∫ x, g (y, x) ∂(κstar y)
    have hg'_meas : Measurable g' :=
      hg_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κstar) |>.measurable
    have hg'_int : ∀ P : Measure (Path t), IsCondNonatomic1SubGaussian P → Integrable g' P := by
      intro P hP
      haveI := hP.isProb
      have hQ : @IsCondNonatomic1SubGaussian (t + 1) (P ⊗ₘ κstar) :=
        ⟨P, κstar, hP, hκstar_markov, ae_of_all P hκstar_sub, rfl⟩
      exact (hg_int _ hQ).integral_compProd
    let δ' : ℝ := c₁ * δ * ε - C * c₂ * ε ^ 3
    by_cases hδ' : 0 < δ'
    · let goodInt : Set (Path t) := {y | Integrable (fun x => g (y, x)) (κstar y)}
      have hgoodInt_meas : MeasurableSet goodInt := by
        have hEq : goodInt = {y | ∫⁻ x, ‖g (y, x)‖ₑ ∂(κstar y) < ∞} := by
          ext y
          simp only [goodInt, mem_ofPred_eq, Integrable, hasFiniteIntegral_def]
          exact ⟨fun h => h.2, fun h => ⟨(hg_meas.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
        rw [hEq]
        exact measurableSet_lt
          (Measurable.lintegral_kernel_prod_right (κ := κstar) hg_meas.enorm) measurable_const
      open Classical in
      let g'' : Path t → ℝ := fun y => if y ∈ goodInt then g' y else eVal y
      have hg''_meas : Measurable g'' := by
        open Classical in exact Measurable.ite hgoodInt_meas hg'_meas measurable_eVal
      have hg''_ae : ∀ P : Measure (Path t), IsCondNonatomic1SubGaussian P → g'' =ᵐ[P] g' := by
        intro P hP
        haveI := hP.isProb
        have hQ : @IsCondNonatomic1SubGaussian (t + 1) (P ⊗ₘ κstar) :=
          ⟨P, κstar, hP, hκstar_markov, ae_of_all P hκstar_sub, rfl⟩
        have hInt_ae : ∀ᵐ y ∂P, y ∈ goodInt := by
          have hfin := (hg_int _ hQ).hasFiniteIntegral
          rw [hasFiniteIntegral_def, Measure.lintegral_compProd (hg_meas.eNorm)] at hfin
          have hae := ae_lt_top (Measurable.lintegral_kernel_prod_right' (κ := κstar) hg_meas.eNorm) hfin.ne
          filter_upwards [hae] with y hy
          exact ⟨(hg_meas.comp measurable_prodMk_left).aestronglyMeasurable, hy⟩
        filter_upwards [hInt_ae] with y hy
        open Classical in
        change (if y ∈ goodInt then g' y else eVal y) = g' y
        simp [hy]
      have hg''_int : ∀ P : Measure (Path t), IsCondNonatomic1SubGaussian P → Integrable g'' P :=
        fun P hP => (hg'_int P hP).congr (hg''_ae P hP).symm
      have hg''_ge : ∀ y : Path t, eVal y ≤ g'' y := by
        intro y
        by_cases hyInt : y ∈ goodInt
        · open Classical in
          change eVal y ≤ if y ∈ goodInt then g' y else eVal y
          simp only [hyInt, ite_true]
          by_cases hy : 0 < μ y univ
          · by_cases hybox : y ∈ box R t
            · have hc_le : eVal y ≤ C := eVal_le_of_mem_box hR hybox
              have hlb := mixturePerturbKernel_integral_ge μ hR hε0 hε1 hsmall hμ_noatom hμ_box
                hy (hg_meas.comp measurable_prodMk_left)
                (S := Prod.mk y ⁻¹' B) (c := eVal y) (δ := δ) (eVal_nonneg y) hδ.le hyInt
                (fun x => hg_ge (y, x))
                (fun x hx => hg_boost (y, x) hx)
                (by simp [μ, sectionKernel_apply, Measure.restrict_apply (hB_meas.preimage measurable_prodMk_left).compl])
              have hmul := mul_le_mul_of_nonneg_right hc_le (show 0 ≤ c₂ * ε ^ 3 by positivity)
              change eVal y + c₁ * δ * ε - eVal y * c₂ * ε ^ 3 ≤ ∫ x, g (y, x) ∂κstar y at hlb
              dsimp only [δ'] at hδ'
              change eVal y ≤ ∫ x, g (y, x) ∂κstar y
              linarith
            · have hzero : μ y univ = 0 := by
                have hemp : Prod.mk y ⁻¹' B = ∅ := by
                  ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
                  intro hx; exact hybox (hB_box hx).1
                simp [μ, sectionKernel_apply, hemp]
              exact absurd hzero hy.ne'
          · have hκ_eq : κstar y = gaussianReal 0 1 := by
              change (if 0 < μ y univ then _ else gaussianReal 0 1) = gaussianReal 0 1
              simp [hy]
            have hf_eq : ∫ x, f x ∂gaussianReal 0 1 = 1 := by
              have heq : f = fun x => Real.exp (-1 / 2) * Real.exp (1 * x) := by
                ext x; unfold f; rw [← Real.exp_add]; ring_nf
              rw [heq, integral_const_mul]
              have hmgf : ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
                have := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1
                change ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = _ at this
                rw [this]; congr 1; norm_num
              rw [hmgf, ← Real.exp_add]; norm_num
            have h1 : ∫ x, (eVal y * f x) ∂(κstar y) ≤ ∫ x, g (y, x) ∂(κstar y) :=
              integral_mono ((hκstar_sub y).integrable_f.const_mul (eVal y)) hyInt (fun x => hg_ge (y, x))
            rw [integral_const_mul, hκ_eq, hf_eq, mul_one] at h1
            change eVal y ≤ ∫ x, g (y, x) ∂κstar y
            rwa [hκ_eq]
        · open Classical in
          change eVal y ≤ if y ∈ goodInt then g' y else eVal y
          simp [hyInt]
      let B' : Set (Path t) := box R t ∩ {y | 0 < μ y univ} ∩ goodInt
      have hB'_meas : MeasurableSet B' :=
        ((measurableSet_box R t).inter
          (measurableSet_lt measurable_const (Kernel.measurable_coe μ MeasurableSet.univ))).inter
          hgoodInt_meas
      have hB'_box : B' ⊆ box R t := fun _ h => h.1.1
      have hB'_pos : 0 < P₁ B' := by
        have hcomp_eq : P₁ ⊗ₘ κ₁_good = P₁ ⊗ₘ κ₁ := by
          ext s hs
          rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
          exact lintegral_congr_ae (hκ₁_good_ae.mono fun y hy => by dsimp only; rw [hy])
        have hQB : 0 < (P₁ ⊗ₘ κ₁_good) B := by rwa [hcomp_eq, ← hQ₁_eq]
        rw [Measure.compProd_apply hB_meas] at hQB
        have hμ_eq : ∀ y : Path t, κ₁_good y (Prod.mk y ⁻¹' B) = μ y univ := fun y => by
          simp [μ, sectionKernel_apply]
        simp_rw [hμ_eq] at hQB
        have hB0_pos : 0 < P₁ (box R t ∩ {y | 0 < μ y univ}) := by
          by_contra hzero
          have h0 : P₁ (box R t ∩ {y | 0 < μ y univ}) = 0 := le_antisymm (not_lt.mp hzero) (by simp)
          have hae0 : ∀ᵐ y ∂P₁, μ y univ = 0 := by
            rw [ae_iff]
            have hsub : {y : Path t | ¬ μ y univ = 0} ⊆ box R t ∩ {y | 0 < μ y univ} := by
              intro y hy
              have hy_pos : 0 < μ y univ := pos_iff_ne_zero.mpr hy
              refine ⟨?_, hy_pos⟩
              by_contra hybox
              have hemp : Prod.mk y ⁻¹' B = ∅ := by
                ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
                intro hx; exact hybox (hB_box hx).1
              simp [μ, sectionKernel_apply, hemp] at hy
            exact measure_mono_null hsub h0
          have : ∫⁻ y, μ y univ ∂P₁ = 0 := by rw [lintegral_congr_ae hae0]; simp
          exact hQB.ne' this
        have hQ₁_star : @IsCondNonatomic1SubGaussian (t + 1) (P₁ ⊗ₘ κstar) :=
          ⟨P₁, κstar, hP₁, hκstar_markov, ae_of_all P₁ hκstar_sub, rfl⟩
        have hgood_null : P₁ goodIntᶜ = 0 := by
          have hfin := (hg_int _ hQ₁_star).hasFiniteIntegral
          rw [hasFiniteIntegral_def, Measure.lintegral_compProd hg_meas.eNorm] at hfin
          have hae := ae_lt_top (Measurable.lintegral_kernel_prod_right' (κ := κstar) hg_meas.eNorm) hfin.ne
          refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae)
          simp only [mem_compl_iff, goodInt, mem_ofPred_eq, Integrable, hasFiniteIntegral_def, not_and] at hy
          have hmeas_y : AEStronglyMeasurable (fun x => g (y, x)) (κstar y) :=
            (hg_meas.comp measurable_prodMk_left).aestronglyMeasurable
          exact fun hlt => hy hmeas_y hlt
        have hdiff_null : P₁ ((box R t ∩ {y | 0 < μ y univ}) \ goodInt) = 0 :=
          measure_mono_null (fun y ⟨_, h2⟩ => h2) hgood_null
        have heq_m : P₁ B' = P₁ (box R t ∩ {y | 0 < μ y univ}) := by
          have := measure_inter_add_sdiff (μ := P₁) (box R t ∩ {y | 0 < μ y univ}) hgoodInt_meas
          rwa [hdiff_null, add_zero] at this
        rwa [heq_m]
      have hε2_small : Real.exp ((R + 1) ^ 2) * (ε ^ 2) ^ 3 ≤ 1 / 2 := by
        have hle : (ε ^ 2) ^ 3 ≤ ε ^ 3 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
        exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hsmall
      have hboost' : ∀ y ∈ B', eVal y + δ' ≤ g'' y := by
        intro y ⟨⟨hybox, hypos⟩, hyInt⟩
        open Classical in
        change eVal y + δ' ≤ if y ∈ goodInt then g' y else eVal y
        simp only [hyInt, ite_true]
        have hc_le : eVal y ≤ C := eVal_le_of_mem_box hR hybox
        have hlb := mixturePerturbKernel_integral_ge μ hR hε0 hε1 hsmall hμ_noatom hμ_box
          hypos (hg_meas.comp measurable_prodMk_left)
          (S := Prod.mk y ⁻¹' B) (c := eVal y) (δ := δ) (eVal_nonneg y) hδ.le hyInt
          (fun x => hg_ge (y, x))
          (fun x hx => hg_boost (y, x) hx)
          (by simp [μ, sectionKernel_apply, Measure.restrict_apply (hB_meas.preimage measurable_prodMk_left).compl])
        have hmul := mul_le_mul_of_nonneg_right hc_le (show 0 ≤ c₂ * ε ^ 3 by positivity)
        change eVal y + c₁ * δ * ε - eVal y * c₂ * ε ^ 3 ≤ ∫ x, g (y, x) ∂κstar y at hlb
        dsimp only [δ']
        linarith
      obtain ⟨Pstar, hPstar, hlb⟩ := hih g'' hg''_meas δ' hδ' (ε ^ 2) (by positivity)
        (by nlinarith) hε2_small P₁ hP₁ B' hB'_meas hB'_box hB'_pos hg''_int hg''_ge hboost'
      haveI := hPstar.isProb
      refine ⟨Pstar ⊗ₘ κstar, ⟨Pstar, κstar, hPstar, hκstar_markov, ae_of_all Pstar hκstar_sub, rfl⟩, ?_⟩
      have hIeq : ∫ p, g p ∂(Pstar ⊗ₘ κstar) = ∫ y, g' y ∂Pstar :=
        integral_compProd (hg_int _ ⟨Pstar, κstar, hPstar, hκstar_markov, ae_of_all Pstar hκstar_sub, rfl⟩)
      rw [hIeq]
      have hpow1 : (ε ^ 2) ^ (2 ^ t - 1) * ε = ε ^ (2 ^ (t + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]; congr 1
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
        omega
      have hpow2 : (ε ^ 2) ^ (2 ^ t) = ε ^ (2 ^ (t + 1)) := by
        rw [← pow_mul]; congr 1; rw [pow_succ']
      have hpow3 : ε ^ 3 * (ε ^ 2) ^ (2 ^ t - 1) ≤ ε ^ (2 ^ (t + 1)) := by
        have heq : ε ^ 3 * (ε ^ 2) ^ (2 ^ t - 1) = ε ^ (2 ^ (t + 1) + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
          omega
        rw [heq]
        exact pow_le_pow_of_le_one hε0.le hε1 (Nat.le_succ _)
      calc 1 + (at_ * c₁) * δ * ε ^ (2 ^ (t + 1) - 1) - (at_ * C * c₂ + bt_) * ε ^ (2 ^ (t + 1))
          ≤ 1 + at_ * (c₁ * δ * ε - C * c₂ * ε ^ 3) * (ε ^ 2) ^ (2 ^ t - 1) - bt_ * (ε ^ 2) ^ (2 ^ t) := by
            rw [hpow2]
            have h1 : (at_ * c₁) * δ * ε ^ (2 ^ (t + 1) - 1) =
                at_ * (c₁ * δ * ε) * (ε ^ 2) ^ (2 ^ t - 1) := by rw [← hpow1]; ring
            rw [h1]
            have h2 : at_ * C * c₂ * (ε ^ 3 * (ε ^ 2) ^ (2 ^ t - 1)) ≤
                at_ * C * c₂ * ε ^ (2 ^ (t + 1)) :=
              mul_le_mul_of_nonneg_left hpow3 (by positivity)
            linarith
        _ ≤ ∫ y, g'' y ∂Pstar := hlb
        _ = ∫ y, g' y ∂Pstar := integral_congr_ae (hg''_ae Pstar hPstar)
    · push Not at hδ'
      have hQ0 := gaussianSeq_isCondNonatomic1SubGaussian (t + 1)
      obtain ⟨hInt0, hEq0⟩ := integral_eVal_gaussianSeq (t + 1)
      refine ⟨gaussianSeq (t + 1), hQ0, ?_⟩
      have hge0 : ∀ᵐ y ∂gaussianSeq (t + 1), eVal y ≤ g y :=
        ae_of_all _ hg_ge
      have h1_le : 1 ≤ ∫ y, g y ∂gaussianSeq (t + 1) := by
        calc 1 = ∫ y, eVal y ∂gaussianSeq (t + 1) := hEq0.symm
          _ ≤ ∫ y, g y ∂gaussianSeq (t + 1) := integral_mono_ae hInt0 (hg_int _ hQ0) hge0
      have hnonpos : (at_ * c₁) * δ * ε ^ (2 ^ (t + 1) - 1) -
          (at_ * C * c₂ + bt_) * ε ^ (2 ^ (t + 1)) ≤ 0 := by
        have hc1_le : c₁ * δ ≤ C * c₂ * ε := by
          have h1 : c₁ * δ * ε ≤ C * c₂ * ε ^ 3 := by linarith
          have h2 : c₁ * δ ≤ C * c₂ * ε ^ 2 := by
            have : ε * (c₁ * δ) ≤ ε * (C * c₂ * ε ^ 2) := by linarith
            exact le_of_mul_le_mul_left this hε0
          have hsq : ε ^ 2 ≤ ε := by nlinarith
          have hCc2 : 0 ≤ C * c₂ := by positivity
          exact h2.trans (mul_le_mul_of_nonneg_left hsq hCc2)
        have hpow_eq : ε ^ (2 ^ (t + 1)) = ε ^ (2 ^ (t + 1) - 1) * ε := by
          rw [← pow_succ]; congr 1; have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow; omega
        rw [hpow_eq]
        have hpos_p : 0 < ε ^ (2 ^ (t + 1) - 1) := pow_pos hε0 _
        have hmul : at_ * (c₁ * δ) ≤ (at_ * C * c₂ + bt_) * ε := by nlinarith
        calc (at_ * c₁) * δ * ε ^ (2 ^ (t + 1) - 1) -
              (at_ * C * c₂ + bt_) * (ε ^ (2 ^ (t + 1) - 1) * ε)
            = ε ^ (2 ^ (t + 1) - 1) * (at_ * (c₁ * δ) - (at_ * C * c₂ + bt_) * ε) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos_p.le (by linarith)
      linarith

/-- A valid e-process for the class of conditionally nonatomic, centered, 1-subGaussian laws,
matching Sections 4.1–4.2 and 9 of Ramdas, Ruf, Larsson, and Koolen (arXiv:2009.03167v3). -/
def IsValidSubgaussianEProcess (e' : ∀ t : ℕ, Path t → ℝ) : Prop :=
  (∀ t, Measurable (e' t)) ∧
  (∀ t y, 0 ≤ e' t y) ∧
  (∀ t (Q : Measure (Path t)), IsCondNonatomic1SubGaussian Q →
    Integrable (e' t) Q ∧ ∫ y, e' t y ∂Q ≤ 1)

/-- Inadmissibility of `e` witnessed by a strictly dominating valid e-process `e'`
(Section 4.2 of Ramdas, Ruf, Larsson, and Koolen, arXiv:2009.03167v3). -/
def IsInadmissible (e e' : ∀ t : ℕ, Path t → ℝ) : Prop :=
  IsValidSubgaussianEProcess e' ∧
  (∀ t (Q : Measure (Path t)), IsCondNonatomic1SubGaussian Q →
    Q {y | e' t y < e t y} = 0) ∧
  (∃ (t : ℕ) (Q₁ : Measure (Path t)), IsCondNonatomic1SubGaussian Q₁ ∧
    0 < Q₁ {y | e t y < e' t y})

/-- **Main Theorem (all horizons `t ∈ ℕ₀`, non-randomized):**
The exponential supermartingale `e_t = exp (∑_{i=1}^t X_i - t / 2)` (equation (23))
is admissible for the class of all conditionally nonatomic, centered, 1-subGaussian laws. -/
theorem subgaussian_eprocess_admissible :
    ∀ e' : ∀ t : ℕ, Path t → ℝ, ¬ IsInadmissible (fun _ => eVal) e' := by
  intro e' ⟨⟨hmeas, _hnonneg, hvalid⟩, hge, t, Q₁, hQ₁, hpos⟩
  have hcover : {y : Path t | eVal y < e' t y} ⊆
      ⋃ p : ℕ × ℕ, {y | eVal y + 1 / ((p.1 : ℝ) + 1) ≤ e' t y} ∩ box (p.2 : ℝ) t := by
    intro y hy
    change eVal y < e' t y at hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < e' t y - eVal y by linarith)
    have hbox_cover : ∀ (s : ℕ) (z : Path s), ∃ r : ℕ, z ∈ box (r : ℝ) s := by
      intro s
      induction s with
      | zero => intro _; exact ⟨0, mem_univ _⟩
      | succ s ih =>
        intro (z, x)
        obtain ⟨r1, hr1⟩ := ih z
        obtain ⟨r2, hr2⟩ := exists_nat_ge |x|
        refine ⟨max r1 r2, ?_, ?_⟩
        · have hmono : ∀ (a b : ℝ) (u : ℕ) (w : Path u), a ≤ b → w ∈ box a u → w ∈ box b u := by
            intro a b u
            induction u with
            | zero => intro _ _ _; exact mem_univ _
            | succ u ihu =>
              intro (w, v) hab ⟨hw, hv⟩
              exact ⟨ihu w hab hw, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
          exact hmono (r1 : ℝ) ((max r1 r2 : ℕ) : ℝ) s z (by exact_mod_cast le_max_left r1 r2) hr1
        · have h2 : |x| ≤ ((max r1 r2 : ℕ) : ℝ) := hr2.trans (by exact_mod_cast le_max_right r1 r2)
          exact abs_le.mp h2
    obtain ⟨r, hr⟩ := hbox_cover t y
    refine mem_iUnion.mpr ⟨(n, r), ?_, hr⟩
    change eVal y + 1 / ((n : ℝ) + 1) ≤ e' t y
    linarith
  have hex_pair : ∃ p : ℕ × ℕ,
      0 < Q₁ ({y | eVal y + 1 / ((p.1 : ℝ) + 1) ≤ e' t y} ∩ box (p.2 : ℝ) t) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ p : ℕ × ℕ,
        Q₁ ({y | eVal y + 1 / ((p.1 : ℝ) + 1) ≤ e' t y} ∩ box (p.2 : ℝ) t) = 0 :=
      fun p => le_antisymm (hall p) (by simp)
    exact hpos.ne' (measure_mono_null hcover (measure_iUnion_null hzero))
  obtain ⟨⟨n, r⟩, hB_pos⟩ := hex_pair
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let R : ℝ := r
  have hR : 0 ≤ R := Nat.cast_nonneg r
  let B : Set (Path t) := {y | eVal y + δ ≤ e' t y} ∩ box R t
  have hB_meas : MeasurableSet B :=
    (measurableSet_le (measurable_eVal.add measurable_const) (hmeas t)).inter (measurableSet_box R t)
  obtain ⟨a, b, ha, hb, hlb_fn⟩ := exists_cond_lower_bound t R hR
  let ε₀ : ℝ := min 1 (min (1 / (2 * Real.exp ((R + 1) ^ 2))) (a * δ / (2 * (b + 1))))
  have hε₀ : 0 < ε₀ := by positivity
  let ε : ℝ := ε₀ / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : ε₀ ≤ 1 := min_le_left _ _; dsimp only [ε]; linarith
  have hsmall : Real.exp ((R + 1) ^ 2) * ε ^ 3 ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * Real.exp ((R + 1) ^ 2)) := by
      have : ε₀ ≤ 1 / (2 * Real.exp ((R + 1) ^ 2)) := (min_le_right 1 _).trans (min_le_left _ _)
      dsimp only [ε]; linarith
    have hcube : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
    calc Real.exp ((R + 1) ^ 2) * ε ^ 3
        ≤ Real.exp ((R + 1) ^ 2) * ε := by gcongr
      _ ≤ Real.exp ((R + 1) ^ 2) * (1 / (2 * Real.exp ((R + 1) ^ 2))) := by gcongr
      _ = 1 / 2 := by field_simp [(Real.exp_pos ((R + 1) ^ 2)).ne']
  let gmax : Path t → ℝ := fun y => max (e' t y) (eVal y)
  have hgmax_meas : Measurable gmax := (hmeas t).max measurable_eVal
  have hgmax_ae : ∀ Q : Measure (Path t), IsCondNonatomic1SubGaussian Q → gmax =ᵐ[Q] e' t := by
    intro Q hQ
    have hge_ae : ∀ᵐ y ∂Q, eVal y ≤ e' t y := by
      rw [ae_iff]; simpa [not_le] using hge t Q hQ
    exact hge_ae.mono fun y hy => max_eq_left hy
  obtain ⟨Qstar, hQstar, hlb⟩ := hlb_fn gmax hgmax_meas δ hδ ε hε0 hε1 hsmall Q₁ hQ₁
    B hB_meas inter_subset_right hB_pos
    (fun Q hQ => (hvalid t Q hQ).1.congr (hgmax_ae Q hQ).symm)
    (fun y => le_max_right _ _)
    (fun y hy => hy.1.trans (le_max_left _ _))
  rw [integral_congr_ae (hgmax_ae Qstar hQstar)] at hlb
  have hle_one := (hvalid t Qstar hQstar).2
  have hgt_one : 1 < 1 + a * δ * ε ^ (2 ^ t - 1) - b * ε ^ (2 ^ t) := by
    have h1 : ε < a * δ / (2 * (b + 1)) := by
      have : ε₀ ≤ a * δ / (2 * (b + 1)) := (min_le_right 1 _).trans (min_le_right _ _)
      dsimp only [ε]; linarith
    have hpow_eq : ε ^ (2 ^ t) = ε ^ (2 ^ t - 1) * ε := by
      rw [← pow_succ]; congr 1
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
    have h2 : b * ε < a * δ := by
      calc b * ε ≤ (b + 1) * ε := by nlinarith
        _ < (b + 1) * (a * δ / (2 * (b + 1))) := by gcongr
        _ = a * δ / 2 := by field_simp [show (b + 1 : ℝ) ≠ 0 by linarith]
        _ < a * δ := by linarith [mul_pos ha hδ]
    rw [hpow_eq]
    have hpos_p : 0 < ε ^ (2 ^ t - 1) := pow_pos hε0 _
    nlinarith
  linarith

#print axioms subgaussian_eprocess_admissible

end SubgaussianNonatomic

end
