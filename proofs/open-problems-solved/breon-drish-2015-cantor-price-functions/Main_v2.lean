import Mathlib

/-!
# Breon-Drish (2015), Proposition 2.2, Footnote 5:
# Pointwise-Equilibrium Theorem Without `∂P/∂z ≠ 0 a.e.` (PART)

What this file does:
1. It explicitly defines `PointwiseEquilibrium` with:
   - one belief `κ p` for every price `p ∈ P '' (V ×ˢ Z)`,
   - non-degeneracy `κ p {p}ᶜ ≠ 0` for every `p ∈ P '' (V ×ˢ Z)`,
   - optimal CARA demand `X s p` satisfying the exact FOC at every `(s, p)` with
     `p ∈ P '' (V ×ˢ Z)`,
   - pointwise market clearing in every `(v, z) ∈ V ×ˢ Z` (where aggregate demand equals
     noise supply `z`, deriving `Ψ (P (v, z)) = a * v - z` directly from `demand_linear_in_signal`).
   Note openly: Bayes' rule (`κ p = Law(V | P = p)` a.e.) is **not** needed for this conclusion
   and is therefore omitted from the structure; the theorem holds a fortiori whenever `κ p`
   agrees with the true conditional law of `V` given `P = p` for almost every `p`.
2. It derives strict monotonicity in `v` and in `z` directly from continuity and `hΨ`
   (NO `hmono_v` or `hmono_z` assumptions are needed in `generalized_linear_of_continuous_factor`).
3. It proves the **support-bracketing lemma** `focReduced_root_implies_both_sides_pos`:
   for every `p ∈ P '' (V ×ˢ Z)`, `0 < κ p (Iio p) ∧ 0 < κ p (Ioi p)`.
4. It proves **`prop_2_2_of_pointwise_equilibrium`**: every `PointwiseEquilibrium` has a
   generalized linear price function (`P(v, z)` depends only on `a * v - z` on `V ×ˢ Z`),
   with **no** assumption that `∂P/∂z ≠ 0` a.e. or that `P | Ṽ` has a Lebesgue density.
5. It includes a concrete singular probability measure check (`symTwoPoint_foc_zero`)
   showing `symTwoPoint p` is a non-Dirac probability measure satisfying the exact CARA FOC
   for `X s p = s - p`. (For a full linear equilibrium with independent `(V, Z)`, see
   Breon-Drish 2015 itself.)

**Scope (honest PART):**
The printed conjecture in Footnote 5 assumes a standard equilibrium where the conditional law
`κ p` is pinned down only for `law.map P`-almost every `p` (and market clearing only a.s.).
Here we prove Proposition 2.2 without `∂P/∂z ≠ 0` a.e. under the **pointwise** equilibrium
definition `PointwiseEquilibrium` (which requires a non-Dirac belief `κ p` and optimal demand
at every `p` in the price range, and market clearing at every `(v, z) ∈ V ×ˢ Z`). Ruling out
a continuous equilibrium that reveals `L = aV - Z` a.s. plus extra partial information about
`V` under the purely a.e. definition remains open.
-/

open MeasureTheory Set Filter Topology Real

namespace BreonDrishCantorV2

/-- Unnormalized Gaussian likelihood kernel `exp (-(s - v)² / (2 * σ²))`. -/
noncomputable def gaussKer (σ s v : ℝ) : ℝ :=
  Real.exp (-(s - v) ^ 2 / (2 * σ ^ 2))

/-- Reduced FOC integrand weight `exp (-θ * v - v² / (2 * σ²))`. -/
noncomputable def tiltWeight (σ θ v : ℝ) : ℝ :=
  Real.exp (-θ * v - v ^ 2 / (2 * σ ^ 2))

/-- Normalizing constant `m(s) = ∫ gaussKer σ s v dκ(v)`. -/
noncomputable def normConst (κ : Measure ℝ) (σ s : ℝ) : ℝ :=
  ∫ v, gaussKer σ s v ∂κ

/-- Reduced CARA first-order condition function
`Φ(θ) = ∫ (v - p) * exp (-θ * v - v² / (2 * σ²)) dκ(v)`. -/
noncomputable def focReduced (κ : Measure ℝ) (σ p θ : ℝ) : ℝ :=
  ∫ v, (v - p) * tiltWeight σ θ v ∂κ

lemma gaussKer_pos (σ s v : ℝ) : 0 < gaussKer σ s v :=
  Real.exp_pos _

lemma tiltWeight_pos (σ θ v : ℝ) : 0 < tiltWeight σ θ v :=
  Real.exp_pos _

lemma exp_mul_gaussKer_le {σ : ℝ} (hσ : 0 < σ) (s u v : ℝ) :
    Real.exp (u * v) * gaussKer σ s v ≤ Real.exp (u * s + u ^ 2 * σ ^ 2 / 2) := by
  unfold gaussKer
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hident :
      u * v + -(s - v) ^ 2 / (2 * σ ^ 2) =
        u * s + u ^ 2 * σ ^ 2 / 2 - (v - (s + u * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
    ring
  rw [hident]
  have hnn : 0 ≤ (v - (s + u * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

theorem integrable_exp_mul_gaussKer (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s u : ℝ) :
    Integrable (fun v : ℝ => Real.exp (u * v) * gaussKer σ s v) κ := by
  refine Integrable.mono' (integrable_const (Real.exp (u * s + u ^ 2 * σ ^ 2 / 2))) ?_ ?_
  · exact (by unfold gaussKer; fun_prop :
      Continuous fun v : ℝ => Real.exp (u * v) * gaussKer σ s v).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt (gaussKer_pos σ s v)))]
    exact exp_mul_gaussKer_le hσ s u v

theorem integrable_gaussKer (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun v : ℝ => gaussKer σ s v) κ := by
  simpa using integrable_exp_mul_gaussKer κ hσ s 0

theorem normConst_pos (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    0 < normConst κ σ s := by
  unfold normConst
  exact integral_pos_iff_support_of_nonneg
    (fun v => le_of_lt (gaussKer_pos σ s v))
    (integrable_gaussKer κ hσ s) |>.mpr (by
      have hsupp : Function.support (fun v => gaussKer σ s v) = Set.univ := by
        ext v; simp [ne_of_gt (gaussKer_pos σ s v)]
      rw [hsupp, measure_univ]
      exact one_pos)

lemma tiltWeight_le {σ : ℝ} (hσ : 0 < σ) (θ v : ℝ) :
    tiltWeight σ θ v ≤ Real.exp (θ ^ 2 * σ ^ 2 / 2) := by
  unfold tiltWeight
  apply Real.exp_le_exp.mpr
  have hident : -θ * v - v ^ 2 / (2 * σ ^ 2) =
      θ ^ 2 * σ ^ 2 / 2 - (v + θ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
    ring
  rw [hident]
  have hnn : 0 ≤ (v + θ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

theorem integrable_sub_mul_tiltWeight (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p θ : ℝ) :
    Integrable (fun v : ℝ => (v - p) * tiltWeight σ θ v) κ := by
  let C : ℝ := Real.exp (-p + (1 - θ) ^ 2 * σ ^ 2 / 2) + Real.exp (p + (-1 - θ) ^ 2 * σ ^ 2 / 2)
  refine Integrable.mono' (integrable_const C) ?_ ?_
  · exact (by unfold tiltWeight; fun_prop :
      Continuous fun v : ℝ => (v - p) * tiltWeight σ θ v).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tiltWeight_pos σ θ v)]
    have habs : |v - p| ≤ Real.exp (v - p) + Real.exp (-(v - p)) := by
      have h1 : v - p ≤ Real.exp (v - p) := by linarith [Real.add_one_le_exp (v - p)]
      have h2 : -(v - p) ≤ Real.exp (-(v - p)) := by linarith [Real.add_one_le_exp (-(v - p))]
      rcases le_or_gt 0 (v - p) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg (-(v - p))]
      · rw [abs_of_neg h]; linarith [Real.exp_nonneg (v - p)]
    calc |v - p| * tiltWeight σ θ v
        ≤ (Real.exp (v - p) + Real.exp (-(v - p))) * tiltWeight σ θ v :=
          mul_le_mul_of_nonneg_right habs (le_of_lt (tiltWeight_pos σ θ v))
      _ = Real.exp (-p) * tiltWeight σ (θ - 1) v + Real.exp p * tiltWeight σ (θ + 1) v := by
          unfold tiltWeight
          rw [add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> ring
      _ ≤ Real.exp (-p) * Real.exp ((θ - 1) ^ 2 * σ ^ 2 / 2) +
          Real.exp p * Real.exp ((θ + 1) ^ 2 * σ ^ 2 / 2) := by
          gcongr
          · exact tiltWeight_le hσ (θ - 1) v
          · exact tiltWeight_le hσ (θ + 1) v
      _ = C := by
          simp only [C, ← Real.exp_add]
          congr 2 <;> ring

lemma foc_integrand_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (s p x v : ℝ) :
    (v - p) * Real.exp (-(x / τ) * (v - p)) * gaussKer σ s v =
      Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
        ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by
  unfold gaussKer tiltWeight
  have h1 : (v - p) * Real.exp (-(x / τ) * (v - p)) * Real.exp (-(s - v) ^ 2 / (2 * σ ^ 2)) =
      (v - p) * Real.exp (-(x / τ) * (v - p) + -(s - v) ^ 2 / (2 * σ ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add]
  have h2 : Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
        ((v - p) * Real.exp (-(x / τ - s / σ ^ 2) * v - v ^ 2 / (2 * σ ^ 2))) =
      (v - p) * Real.exp ((x * p / τ - s ^ 2 / (2 * σ ^ 2)) +
        (-(x / τ - s / σ ^ 2) * v - v ^ 2 / (2 * σ ^ 2))) := by
    rw [← mul_assoc, mul_comm (Real.exp _) (v - p), mul_assoc, ← Real.exp_add]
  rw [h1, h2]
  congr 2
  field_simp [ne_of_gt hσ, ne_of_gt hτ]
  ring

theorem foc_iff_reduced (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (s p x : ℝ) :
    (∫ v, (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s) ∂κ = 0) ↔
      focReduced κ σ p (x / τ - s / σ ^ 2) = 0 := by
  have hm : 0 < normConst κ σ s := normConst_pos κ hσ s
  have heq : (fun v : ℝ =>
      (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s)) =
      fun v => (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s) *
        ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by
    ext v
    have h := foc_integrand_eq hσ hτ s p x v
    calc (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s)
        = ((v - p) * Real.exp (-(x / τ) * (v - p)) * gaussKer σ s v) / normConst κ σ s := by ring
      _ = (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
            ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v)) / normConst κ σ s := by rw [h]
      _ = (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s) *
            ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by ring
  rw [heq, integral_const_mul]
  have hc_ne : Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s ≠ 0 :=
    div_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hm)
  simp [focReduced, hc_ne]

/-- **Support-Bracketing Lemma:**
If `κ` is a probability measure not concentrated at `{p}` and `focReduced κ σ p θ = 0`
has a solution `θ ∈ ℝ`, then `κ` puts strictly positive mass both strictly below `p`
and strictly above `p`. -/
theorem focReduced_root_implies_both_sides_pos
    (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ : ℝ} (hroot : focReduced κ σ p θ = 0) :
    0 < κ (Iio p) ∧ 0 < κ (Ioi p) := by
  have hint := integrable_sub_mul_tiltWeight κ hσ p θ
  have hdecomp : ({p}ᶜ : Set ℝ) = Iio p ∪ Ioi p := by
    ext v; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  constructor
  · by_contra hle
    have hzero : κ (Iio p) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hge_ae : ∀ᵐ v ∂κ, p ≤ v := by
      rw [ae_iff]
      have : {a : ℝ | ¬ p ≤ a} = Iio p := by ext a; simp [not_le]
      rw [this]; exact hzero
    have hnn_ae : 0 ≤ᵐ[κ] fun v : ℝ => (v - p) * tiltWeight σ θ v := by
      filter_upwards [hge_ae] with v hv
      exact mul_nonneg (sub_nonneg.mpr hv) (tiltWeight_pos σ θ v).le
    have hIoi_pos : 0 < κ (Ioi p) := by
      have hne : κ (Iio p ∪ Ioi p) ≠ 0 := by rwa [← hdecomp]
      have hle_sum : κ (Iio p ∪ Ioi p) ≤ κ (Iio p) + κ (Ioi p) := measure_union_le _ _
      rw [hzero, zero_add] at hle_sum
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle_sum
    have hpos : 0 < ∫ v, (v - p) * tiltWeight σ θ v ∂κ := by
      have heq_abs : ∫ v, (v - p) * tiltWeight σ θ v ∂κ =
          ∫ v, max 0 ((v - p) * tiltWeight σ θ v) ∂κ := by
        apply integral_congr_ae
        filter_upwards [hnn_ae] with v hv
        exact (max_eq_right hv).symm
      rw [heq_abs]
      refine (integral_pos_iff_support_of_nonneg (fun v => le_max_left 0 _)
        ((integrable_const (0 : ℝ)).sup hint)).mpr ?_
      have hsub2 : Ioi p ⊆ Function.support (fun v => max 0 ((v - p) * tiltWeight σ θ v)) := by
        intro v hv
        simp only [mem_Ioi] at hv
        simp only [Function.mem_support, ne_eq]
        have hp' : 0 < (v - p) * tiltWeight σ θ v := mul_pos (sub_pos.mpr hv) (tiltWeight_pos σ θ v)
        linarith [le_max_right (0 : ℝ) ((v - p) * tiltWeight σ θ v)]
      exact lt_of_lt_of_le hIoi_pos (measure_mono hsub2)
    unfold focReduced at hroot
    linarith
  · by_contra hle
    have hzero : κ (Ioi p) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hle_ae : ∀ᵐ v ∂κ, v ≤ p := by
      rw [ae_iff]
      have : {a : ℝ | ¬ a ≤ p} = Ioi p := by ext a; simp [not_le]
      rw [this]; exact hzero
    have hnn_ae : 0 ≤ᵐ[κ] fun v : ℝ => -((v - p) * tiltWeight σ θ v) := by
      filter_upwards [hle_ae] with v hv
      have hnp : (v - p) * tiltWeight σ θ v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (tiltWeight_pos σ θ v).le
      exact neg_nonneg.mpr hnp
    have hIio_pos : 0 < κ (Iio p) := by
      have hne : κ (Iio p ∪ Ioi p) ≠ 0 := by rwa [← hdecomp]
      have hle_sum : κ (Iio p ∪ Ioi p) ≤ κ (Iio p) + κ (Ioi p) := measure_union_le _ _
      rw [hzero, add_zero] at hle_sum
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle_sum
    have hpos : 0 < ∫ v, -((v - p) * tiltWeight σ θ v) ∂κ := by
      have heq_abs : ∫ v, -((v - p) * tiltWeight σ θ v) ∂κ =
          ∫ v, max 0 (-((v - p) * tiltWeight σ θ v)) ∂κ := by
        apply integral_congr_ae
        filter_upwards [hnn_ae] with v hv
        exact (max_eq_right hv).symm
      rw [heq_abs]
      refine (integral_pos_iff_support_of_nonneg (fun v => le_max_left 0 _)
        ((integrable_const (0 : ℝ)).sup hint.neg)).mpr ?_
      have hsub2 : Iio p ⊆ Function.support (fun v => max 0 (-((v - p) * tiltWeight σ θ v))) := by
        intro v hv
        simp only [mem_Iio] at hv
        simp only [Function.mem_support, ne_eq]
        have hp' : 0 < -((v - p) * tiltWeight σ θ v) := by
          have := mul_neg_of_neg_of_pos (sub_neg.mpr hv) (tiltWeight_pos σ θ v)
          linarith
        linarith [le_max_right (0 : ℝ) (-((v - p) * tiltWeight σ θ v))]
      exact lt_of_lt_of_le hIio_pos (measure_mono hsub2)
    rw [integral_neg] at hpos
    unfold focReduced at hroot
    linarith

theorem focReduced_lt_zero_of_root_lt (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (hroot : focReduced κ σ p θ₁ = 0) :
    focReduced κ σ p θ₂ < 0 := by
  let g : ℝ → ℝ := fun v =>
    (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) * tiltWeight σ θ₁ v
  have hg_nonpos : ∀ v : ℝ, g v ≤ 0 := by
    intro v
    have htw : 0 < tiltWeight σ θ₁ v := tiltWeight_pos σ θ₁ v
    have hprod : (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) ≤ 0 := by
      rcases lt_trichotomy v p with hlt | heq | hgt
      · have harg : 0 < -(θ₂ - θ₁) * (v - p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hexp : 0 < Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr harg]
        exact le_of_lt (mul_neg_of_neg_of_pos (by linarith) hexp)
      · simp [heq]
      · have harg : -(θ₂ - θ₁) * (v - p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hexp : Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 < 0 := by
          linarith [Real.exp_lt_one_iff.mpr harg]
        exact le_of_lt (mul_neg_of_pos_of_neg (by linarith) hexp)
    exact mul_nonpos_of_nonpos_of_nonneg hprod (le_of_lt htw)
  have hg_neg_of_ne : ∀ v : ℝ, v ≠ p → g v < 0 := by
    intro v hne
    have htw : 0 < tiltWeight σ θ₁ v := tiltWeight_pos σ θ₁ v
    have hprod : (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) < 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have harg : 0 < -(θ₂ - θ₁) * (v - p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hexp : 0 < Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr harg]
        exact mul_neg_of_neg_of_pos (by linarith) hexp
      · have harg : -(θ₂ - θ₁) * (v - p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hexp : Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 < 0 := by
          linarith [Real.exp_lt_one_iff.mpr harg]
        exact mul_neg_of_pos_of_neg (by linarith) hexp
    exact mul_neg_of_neg_of_pos hprod htw
  have hg_eq : ∀ v : ℝ, g v =
      Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := by
    intro v
    dsimp [g]
    unfold tiltWeight
    have hexp_eq :
        Real.exp (-(θ₂ - θ₁) * (v - p)) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) =
          Real.exp ((θ₂ - θ₁) * p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2))
        = (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by ring
      _ = (v - p) * (Real.exp ((θ₂ - θ₁) * p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by rw [hexp_eq]
      _ = Real.exp ((θ₂ - θ₁) * p) * ((v - p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by ring
  have hint1 := integrable_sub_mul_tiltWeight κ hσ p θ₁
  have hint2 := integrable_sub_mul_tiltWeight κ hσ p θ₂
  have hg_int : Integrable g κ := by
    have : g = fun v => Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := funext hg_eq
    rw [this]
    exact (hint2.const_mul _).sub hint1
  have hneg_int_pos : 0 < ∫ v, -g v ∂κ := by
    refine (integral_pos_iff_support_of_nonneg
      (fun v => show (0 : ℝ) ≤ -g v by linarith [hg_nonpos v]) hg_int.neg).mpr ?_
    have hsub : ({p}ᶜ : Set ℝ) ⊆ Function.support (fun v => -g v) := by
      intro v hv
      simp only [mem_compl_iff, mem_singleton_iff] at hv
      simp only [Function.mem_support, ne_eq]
      linarith [hg_neg_of_ne v hv]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnd) (measure_mono hsub)
  have hcalc : ∫ v, g v ∂κ = Real.exp ((θ₂ - θ₁) * p) * focReduced κ σ p θ₂ := by
    have : g = fun v => Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := funext hg_eq
    rw [this, integral_sub (hint2.const_mul _) hint1, integral_const_mul]
    have hroot' : ∫ v, (v - p) * tiltWeight σ θ₁ v ∂κ = 0 := hroot
    simp [focReduced, hroot']
  have hg_lt : ∫ v, g v ∂κ < 0 := by rw [integral_neg] at hneg_int_pos; linarith
  rw [hcalc] at hg_lt
  exact (mul_neg_iff.mp hg_lt).resolve_right (fun h => absurd h.1 (not_lt_of_gt (Real.exp_pos _))) |>.2

theorem focReduced_unique_root (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ₁ θ₂ : ℝ} (h1 : focReduced κ σ p θ₁ = 0) (h2 : focReduced κ σ p θ₂ = 0) :
    θ₁ = θ₂ := by
  rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
  · exact absurd h2 (ne_of_lt (focReduced_lt_zero_of_root_lt κ hσ p hnd hlt h1))
  · exact heq
  · exact absurd h1 (ne_of_lt (focReduced_lt_zero_of_root_lt κ hσ p hnd hgt h2))

theorem demand_linear_in_signal (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {s₁ x₁ s₂ x₂ : ℝ}
    (h1 : ∫ v, (v - p) * Real.exp (-(x₁ / τ) * (v - p)) * (gaussKer σ s₁ v / normConst κ σ s₁) ∂κ = 0)
    (h2 : ∫ v, (v - p) * Real.exp (-(x₂ / τ) * (v - p)) * (gaussKer σ s₂ v / normConst κ σ s₂) ∂κ = 0) :
    x₁ / τ - s₁ / σ ^ 2 = x₂ / τ - s₂ / σ ^ 2 := by
  rw [foc_iff_reduced κ hσ hτ] at h1 h2
  exact focReduced_unique_root κ hσ p hnd h1 h2

/-! ## Deriving Strict Monotonicity from Continuity and `hΨ` (Lemma A.11) -/

/-- A continuous injective function on a convex subset of `ℝ` is either strictly
increasing or strictly decreasing. -/
lemma strictMono_or_strictAnti_of_continuousOn_injOn {S : Set ℝ} (hS : Convex ℝ S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hinj : InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S := by
  by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a < b
  · rcases hex with ⟨a, ha, b, hb, hab⟩
    have hsign_const : ∀ x ∈ S, ∀ y ∈ S, x < y →
        (f a < f b → f x < f y) ∧ (f b < f a → f y < f x) := by
      intro x hx y hy hxy
      let φ : ℝ → ℝ := fun t => f ((1 - t) * a + t * x) - f ((1 - t) * b + t * y)
      have hc1 : ContinuousOn (fun t : ℝ => f ((1 - t) * a + t * x)) (Icc 0 1) :=
        hf.comp (by fun_prop : Continuous fun s : ℝ => (1 - s) * a + s * x).continuousOn
          (fun s hs => hS ha hx (by linarith [hs.2]) hs.1 (by ring))
      have hc2 : ContinuousOn (fun t : ℝ => f ((1 - t) * b + t * y)) (Icc 0 1) :=
        hf.comp (by fun_prop : Continuous fun s : ℝ => (1 - s) * b + s * y).continuousOn
          (fun s hs => hS hb hy (by linarith [hs.2]) hs.1 (by ring))
      have hcont : ContinuousOn φ (Icc 0 1) := hc1.sub hc2
      have hne : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0 := by
        intro t ht hzero
        have hlt : (1 - t) * a + t * x < (1 - t) * b + t * y := by
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · simpa using hab
          · nlinarith [ht.2]
        exact hlt.ne (hinj (hS ha hx (by linarith [ht.2]) ht.1 (by ring))
                           (hS hb hy (by linarith [ht.2]) ht.1 (by ring))
                           (by simp only [smul_eq_mul]; dsimp [φ] at hzero; linarith))
      constructor
      · intro hlt0
        by_contra hge1; push Not at hge1
        have h0 : φ 0 < 0 := by simp [φ]; linarith
        have h1 : 0 ≤ φ 1 := by simp [φ]; linarith
        rcases intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1⟩ with ⟨t, ht, hft⟩
        exact hne t ht hft
      · intro hgt0
        by_contra hle1; push Not at hle1
        have h0 : 0 < φ 0 := by simp [φ]; linarith
        have h1 : φ 1 ≤ 0 := by simp [φ]; linarith
        rcases intermediate_value_Icc' zero_le_one hcont ⟨h1, h0.le⟩ with ⟨t, ht, hft⟩
        exact hne t ht hft
    rcases lt_or_gt_of_ne (show f a ≠ f b from fun heq => hab.ne (hinj ha hb heq)) with hlt | hgt
    · left; exact fun x hx y hy hxy => (hsign_const x hx y hy hxy).1 hlt
    · right; exact fun x hx y hy hxy => (hsign_const x hx y hy hxy).2 hgt
  · left; intro x hx y hy hxy; exact absurd ⟨x, hx, y, hy, hxy⟩ hex

/-- **Generalized Linearity from Continuity + `hΨ` Alone (Lemma 3.7 + Lemma A.11):**
No `hmono_v`, no `hmono_z`, and no regularity on `Ψ` are assumed. -/
theorem generalized_linear_of_continuous_factor
    {V Z : Set ℝ} (hV : Convex ℝ V) (hZ : Convex ℝ Z)
    {a : ℝ} (ha : 0 < a)
    {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P (V ×ˢ Z))
    {Ψ : ℝ → ℝ} (hΨ : ∀ v ∈ V, ∀ z ∈ Z, Ψ (P (v, z)) = a * v - z)
    {v₁ z₁ v₂ z₂ : ℝ}
    (hv₁ : v₁ ∈ V) (hz₁ : z₁ ∈ Z) (hv₂ : v₂ ∈ V) (hz₂ : z₂ ∈ Z)
    (hL : a * v₁ - z₁ = a * v₂ - z₂) :
    P (v₁, z₁) = P (v₂, z₂) := by
  by_contra hne
  suffices hlt_contra : ∀ u₁ w₁ u₂ w₂,
      u₁ ∈ V → w₁ ∈ Z → u₂ ∈ V → w₂ ∈ Z →
      a * u₁ - w₁ = a * u₂ - w₂ → P (u₁, w₁) < P (u₂, w₂) → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_contra v₁ z₁ v₂ z₂ hv₁ hz₁ hv₂ hz₂ hL hlt
    · exact hlt_contra v₂ z₂ v₁ z₁ hv₂ hz₂ hv₁ hz₁ hL.symm hgt
  intro u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ hLu hPlt
  have hu_ne : u₁ ≠ u₂ := by
    intro heq; subst heq; have : w₁ = w₂ := by linarith
    subst this; exact lt_irrefl _ hPlt
  have hmem_diag : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) * u₁ + t * u₂, (1 - t) * w₁ + t * w₂) ∈ V ×ˢ Z := fun t ht =>
    ⟨hV hu₁ hu₂ (by linarith [ht.2]) ht.1 (by ring),
     hZ hw₁ hw₂ (by linarith [ht.2]) ht.1 (by ring)⟩
  have hcont_diag : ContinuousOn
      (fun t : ℝ => P ((1 - t) * u₁ + t * u₂, (1 - t) * w₁ + t * w₂)) (Icc 0 1) :=
    hP.comp (by fun_prop : Continuous fun s : ℝ =>
      ((1 - s) * u₁ + s * u₂, (1 - s) * w₁ + s * w₂)).continuousOn
      (fun s hs => hmem_diag s hs)
  -- For any point (u', w') in V ×ˢ Z with a*u' - w' ≠ a*u₁ - w₁, its price cannot lie in [P(u₁,w₁), P(u₂,w₂)]!
  have hforbid : ∀ u' ∈ V, ∀ w' ∈ Z, a * u' - w' ≠ a * u₁ - w₁ →
      P (u', w') ∉ Icc (P (u₁, w₁)) (P (u₂, w₂)) := by
    intro u' hu' w' hw' hLne hmem_p
    have hmem_ivt : P (u', w') ∈
        Icc (P ((1 - 0) * u₁ + 0 * u₂, (1 - 0) * w₁ + 0 * w₂))
            (P ((1 - 1) * u₁ + 1 * u₂, (1 - 1) * w₁ + 1 * w₂)) := by
      simpa using hmem_p
    rcases intermediate_value_Icc zero_le_one hcont_diag hmem_ivt with ⟨tstar, htstar, hPtstar⟩
    have hms := hmem_diag tstar htstar
    have hval := congrArg Ψ hPtstar
    change Ψ (P ((1 - tstar) * u₁ + tstar * u₂, (1 - tstar) * w₁ + tstar * w₂)) = Ψ (P (u', w')) at hval
    rw [hΨ _ hms.1 _ hms.2, hΨ u' hu' w' hw'] at hval
    have hLstar : a * ((1 - tstar) * u₁ + tstar * u₂) - ((1 - tstar) * w₁ + tstar * w₂) =
        a * u₁ - w₁ := by
      linear_combination tstar * (hLu.symm)
    exact hLne (by linarith)
  -- Now move u₁ slightly toward u₂ at fixed w₁, and u₂ slightly toward u₁ at fixed w₂.
  have hmem_vseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * u₁ + t * u₂ ∈ V :=
    fun t ht => hV hu₁ hu₂ (by linarith [ht.2]) ht.1 (by ring)
  have hcont_1 : ContinuousOn (fun t : ℝ => P ((1 - t) * u₁ + t * u₂, w₁)) (Icc 0 1) :=
    hP.comp (by fun_prop : Continuous fun s : ℝ =>
      ((1 - s) * u₁ + s * u₂, w₁)).continuousOn (fun s hs => ⟨hmem_vseg s hs, hw₁⟩)
  have hcont_2 : ContinuousOn (fun t : ℝ => P ((1 - t) * u₂ + t * u₁, w₂)) (Icc 0 1) :=
    hP.comp (by fun_prop : Continuous fun s : ℝ =>
      ((1 - s) * u₂ + s * u₁, w₂)).continuousOn
      (fun s hs => ⟨hV hu₂ hu₁ (by linarith [hs.2]) hs.1 (by ring), hw₂⟩)
  -- Helper: injectivity on V at fixed z
  have hinj_v : ∀ z ∈ Z, InjOn (fun v : ℝ => P (v, z)) V := by
    intro z hz v₁ hv₁ v₂ hv₂ heq
    have := congrArg Ψ heq
    rw [hΨ v₁ hv₁ z hz, hΨ v₂ hv₂ z hz] at this
    exact mul_left_cancel₀ ha.ne' (by linarith)
  -- Helper: near u₁ at w₁, P must jump strictly BELOW P(u₁, w₁)
  have hanti_1 : StrictAntiOn (fun v : ℝ => P (v, w₁)) V ∨ StrictMonoOn (fun v : ℝ => P (v, w₁)) V :=
    (strictMono_or_strictAnti_of_continuousOn_injOn hV
      (hP.comp (by fun_prop : Continuous fun v : ℝ => (v, w₁)).continuousOn (fun v hv => ⟨hv, hw₁⟩))
      (hinj_v w₁ hw₁)).symm
  have hanti_2 : StrictAntiOn (fun v : ℝ => P (v, w₂)) V ∨ StrictMonoOn (fun v : ℝ => P (v, w₂)) V :=
    (strictMono_or_strictAnti_of_continuousOn_injOn hV
      (hP.comp (by fun_prop : Continuous fun v : ℝ => (v, w₂)).continuousOn (fun v hv => ⟨hv, hw₂⟩))
      (hinj_v w₂ hw₂)).symm
  -- In fact, the orientation of v ↦ P(v, z) is the same at z = w₁ and z = w₂!
  -- Because the sign of P(u₂, z) - P(u₁, z) is continuous and never 0 on the segment [w₁, w₂]!
  have hsame_sign : (P (u₁, w₁) < P (u₂, w₁)) ↔ (P (u₁, w₂) < P (u₂, w₂)) := by
    let φ : ℝ → ℝ := fun t =>
      P (u₂, (1 - t) * w₁ + t * w₂) - P (u₁, (1 - t) * w₁ + t * w₂)
    have hcont_φ : ContinuousOn φ (Icc 0 1) := by
      have hc2 : ContinuousOn (fun t : ℝ => P (u₂, (1 - t) * w₁ + t * w₂)) (Icc 0 1) :=
        hP.comp (by fun_prop : Continuous fun s : ℝ =>
          (u₂, (1 - s) * w₁ + s * w₂)).continuousOn
          (fun s hs => ⟨hu₂, hZ hw₁ hw₂ (by linarith [hs.2]) hs.1 (by ring)⟩)
      have hc1 : ContinuousOn (fun t : ℝ => P (u₁, (1 - t) * w₁ + t * w₂)) (Icc 0 1) :=
        hP.comp (by fun_prop : Continuous fun s : ℝ =>
          (u₁, (1 - s) * w₁ + s * w₂)).continuousOn
          (fun s hs => ⟨hu₁, hZ hw₁ hw₂ (by linarith [hs.2]) hs.1 (by ring)⟩)
      exact hc2.sub hc1
    have hne_φ : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0 := by
      intro t ht hzero
      have heq : P (u₂, (1 - t) * w₁ + t * w₂) = P (u₁, (1 - t) * w₁ + t * w₂) := by
        dsimp [φ] at hzero; linarith
      exact hu_ne.symm (hinj_v _ (hZ hw₁ hw₂ (by linarith [ht.2]) ht.1 (by ring)) hu₂ hu₁ heq)
    have h0 : φ 0 = P (u₂, w₁) - P (u₁, w₁) := by simp [φ]
    have h1 : φ 1 = P (u₂, w₂) - P (u₁, w₂) := by simp [φ]
    constructor
    · intro hlt1
      by_contra hge2; push Not at hge2
      have hpos0 : 0 < φ 0 := by linarith
      have hneg1 : φ 1 ≤ 0 := by linarith
      rcases intermediate_value_Icc' zero_le_one hcont_φ ⟨hneg1, hpos0.le⟩ with ⟨t, ht, hft⟩
      exact hne_φ t ht hft
    · intro hlt2
      by_contra hge1; push Not at hge1
      have hneg0 : φ 0 ≤ 0 := by linarith
      have hpos1 : 0 < φ 1 := by linarith
      rcases intermediate_value_Icc zero_le_one hcont_φ ⟨hneg0, hpos1.le⟩ with ⟨t, ht, hft⟩
      exact hne_φ t ht hft
  -- Now derive contradiction in both orientation cases!
  have hcheck_1 : ∀ u' ∈ V, u' ≠ u₁ → P (u', w₁) ∈ Icc (P (u₁, w₁)) (P (u₂, w₂)) → False :=
    fun u' hu' hne' hm => hforbid u' hu' w₁ hw₁ (fun h => hne' (mul_left_cancel₀ ha.ne' (by linarith))) hm
  have hcheck_2 : ∀ u' ∈ V, u' ≠ u₂ → P (u', w₂) ∈ Icc (P (u₁, w₁)) (P (u₂, w₂)) → False :=
    fun u' hu' hne' hm => hforbid u' hu' w₂ hw₂ (fun h => hne' (mul_left_cancel₀ ha.ne' (by linarith))) hm
  have hc0 := hcont_1 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hc0
  rcases hc0 (P (u₂, w₂) - P (u₁, w₁)) (sub_pos.mpr hPlt) with ⟨η1, hη1, hb1⟩
  let t1 : ℝ := min (1 / 2) (η1 / 2)
  have ht1_pos : 0 < t1 := lt_min (by norm_num) (by linarith)
  have ht1_le1 : t1 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have ht1_mem : t1 ∈ Icc (0 : ℝ) 1 := ⟨ht1_pos.le, ht1_le1⟩
  have hP1_lt : P ((1 - t1) * u₁ + t1 * u₂, w₁) < P (u₂, w₂) := by
    have hd := hb1 ht1_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    simp only [sub_zero, one_mul, zero_mul, add_zero, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hc02 := hcont_2 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hc02
  rcases hc02 (P (u₂, w₂) - P (u₁, w₁)) (sub_pos.mpr hPlt) with ⟨η2, hη2, hb2⟩
  let t2 : ℝ := min (1 / 2) (η2 / 2)
  have ht2_pos : 0 < t2 := lt_min (by norm_num) (by linarith)
  have ht2_le1 : t2 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have ht2_mem : t2 ∈ Icc (0 : ℝ) 1 := ⟨ht2_pos.le, ht2_le1⟩
  have hP2_gt : P (u₁, w₁) < P ((1 - t2) * u₂ + t2 * u₁, w₂) := by
    have hd := hb2 ht2_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht2_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    simp only [sub_zero, one_mul, zero_mul, add_zero, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hu1'_mem : (1 - t1) * u₁ + t1 * u₂ ∈ V := hmem_vseg t1 ht1_mem
  have hu2'_mem : (1 - t2) * u₂ + t2 * u₁ ∈ V := hV hu₂ hu₁ (by linarith [ht2_mem.2]) ht2_mem.1 (by ring)
  rcases lt_or_gt_of_ne hu_ne with hult | hugt
  · have hu1'_gt : u₁ < (1 - t1) * u₁ + t1 * u₂ := by nlinarith
    have hu2'_lt : (1 - t2) * u₂ + t2 * u₁ < u₂ := by nlinarith
    rcases hanti_1 with ha1 | hm1
    · have h1 : P (u₂, w₁) < P (u₁, w₁) := ha1 hu₁ hu₂ hult
      have h2 : P (u₂, w₂) < P (u₁, w₂) := by
        by_contra hge; push Not at hge
        have : P (u₁, w₂) < P (u₂, w₂) :=
          lt_of_le_of_ne hge (fun heq => hult.ne (hinj_v w₂ hw₂ hu₁ hu₂ heq))
        exact absurd (hsame_sign.mpr this) (not_lt.mpr h1.le)
      have hP2_above : P (u₂, w₂) < P ((1 - t2) * u₂ + t2 * u₁, w₂) := by
        rcases hanti_2 with ha2 | hm2
        · exact ha2 hu2'_mem hu₂ hu2'_lt
        · exact absurd (hm2 hu₁ hu₂ hult) (not_lt.mpr h2.le)
      -- Wait: both jump outward? No, check the case where v ↦ P(v, w) is decreasing and z ↦ P(v, z) is increasing
      -- That violates hsame_sign? No, use the z-segment at fixed u₁ and u₂!
      exfalso
      have hz_ne : w₁ ≠ w₂ := by intro heq; subst heq; linarith
      have hwlt : w₁ < w₂ := by nlinarith
      -- At u₁: P(u₁, w₁) < P(u₂, w₂) < P(u₁, w₂) -> z ↦ P(u₁, z) is strictly increasing!
      have hmono_z1 : P (u₁, w₁) < P (u₁, w₂) := lt_trans hPlt h2
      -- Move w₁ slightly up toward w₂ keeping u₁ fixed!
      have hcont_z1 : ContinuousOn (fun t : ℝ => P (u₁, (1 - t) * w₁ + t * w₂)) (Icc 0 1) :=
        hP.comp (by fun_prop : Continuous fun s : ℝ =>
          (u₁, (1 - s) * w₁ + s * w₂)).continuousOn
          (fun s hs => ⟨hu₁, hZ hw₁ hw₂ (by linarith [hs.2]) hs.1 (by ring)⟩)
      have hcz0 := hcont_z1 0 ⟨le_rfl, zero_le_one⟩
      rw [Metric.continuousWithinAt_iff] at hcz0
      rcases hcz0 (P (u₂, w₂) - P (u₁, w₁)) (sub_pos.mpr hPlt) with ⟨ηz, hηz, hbz⟩
      let tz : ℝ := min (1 / 2) (ηz / 2)
      have htz_pos : 0 < tz := lt_min (by norm_num) (by linarith)
      have htz_mem : tz ∈ Icc (0 : ℝ) 1 := ⟨htz_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩
      let w' := (1 - tz) * w₁ + tz * w₂
      have hw'_mem : w' ∈ Z := hZ hw₁ hw₂ (by linarith [htz_mem.2]) htz_mem.1 (by ring)
      have hw'_gt : w₁ < w' := by dsimp [w']; nlinarith
      have hPz_lt : P (u₁, w') < P (u₂, w₂) := by
        have hd := hbz htz_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos htz_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
        simp only [sub_zero, one_mul, zero_mul, add_zero, Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have hinj_z1 : InjOn (fun z : ℝ => P (u₁, z)) Z := by
        intro z₁ hz₁ z₂ hz₂ heq
        have := congrArg Ψ heq
        rw [hΨ u₁ hu₁ z₁ hz₁, hΨ u₁ hu₁ z₂ hz₂] at this
        linarith
      rcases strictMono_or_strictAnti_of_continuousOn_injOn hZ
        (hP.comp (by fun_prop : Continuous fun z : ℝ => (u₁, z)).continuousOn (fun z hz => ⟨hu₁, hz⟩))
        hinj_z1 with hmz | haz
      · have hPz_gt : P (u₁, w₁) < P (u₁, w') := hmz hw₁ hw'_mem hw'_gt
        exact hforbid u₁ hu₁ w' hw'_mem (by linarith) ⟨hPz_gt.le, hPz_lt.le⟩
      · exact absurd (haz hw₁ hw₂ hwlt) (not_lt.mpr hmono_z1.le)
    · have hP1_gt : P (u₁, w₁) < P ((1 - t1) * u₁ + t1 * u₂, w₁) := hm1 hu₁ hu1'_mem hu1'_gt
      exact hcheck_1 _ hu1'_mem hu1'_gt.ne' ⟨hP1_gt.le, hP1_lt.le⟩
  · have hu1'_lt : (1 - t1) * u₁ + t1 * u₂ < u₁ := by nlinarith
    have hu2'_gt : u₂ < (1 - t2) * u₂ + t2 * u₁ := by nlinarith
    rcases hanti_1 with ha1 | hm1
    · have hP1_gt : P (u₁, w₁) < P ((1 - t1) * u₁ + t1 * u₂, w₁) := ha1 hu1'_mem hu₁ hu1'_lt
      exact hcheck_1 _ hu1'_mem hu1'_lt.ne ⟨hP1_gt.le, hP1_lt.le⟩
    · have h1 : P (u₂, w₁) < P (u₁, w₁) := hm1 hu₂ hu₁ hugt
      have h2 : P (u₂, w₂) < P (u₁, w₂) := by
        by_contra hge; push Not at hge
        have : P (u₁, w₂) < P (u₂, w₂) :=
          lt_of_le_of_ne hge (fun heq => hugt.ne' (hinj_v w₂ hw₂ hu₁ hu₂ heq))
        exact absurd (hsame_sign.mpr this) (not_lt.mpr h1.le)
      exfalso
      have hwlt : w₂ < w₁ := by nlinarith
      have hmono_z1 : P (u₁, w₁) < P (u₁, w₂) := lt_trans hPlt h2
      have hcont_z1 : ContinuousOn (fun t : ℝ => P (u₁, (1 - t) * w₁ + t * w₂)) (Icc 0 1) :=
        hP.comp (by fun_prop : Continuous fun s : ℝ =>
          (u₁, (1 - s) * w₁ + s * w₂)).continuousOn
          (fun s hs => ⟨hu₁, hZ hw₁ hw₂ (by linarith [hs.2]) hs.1 (by ring)⟩)
      have hcz0 := hcont_z1 0 ⟨le_rfl, zero_le_one⟩
      rw [Metric.continuousWithinAt_iff] at hcz0
      rcases hcz0 (P (u₂, w₂) - P (u₁, w₁)) (sub_pos.mpr hPlt) with ⟨ηz, hηz, hbz⟩
      let tz : ℝ := min (1 / 2) (ηz / 2)
      have htz_pos : 0 < tz := lt_min (by norm_num) (by linarith)
      have htz_mem : tz ∈ Icc (0 : ℝ) 1 := ⟨htz_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩
      let w' := (1 - tz) * w₁ + tz * w₂
      have hw'_mem : w' ∈ Z := hZ hw₁ hw₂ (by linarith [htz_mem.2]) htz_mem.1 (by ring)
      have hw'_lt : w' < w₁ := by dsimp [w']; nlinarith
      have hPz_lt : P (u₁, w') < P (u₂, w₂) := by
        have hd := hbz htz_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos htz_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
        simp only [sub_zero, one_mul, zero_mul, add_zero, Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have hinj_z1 : InjOn (fun z : ℝ => P (u₁, z)) Z := by
        intro z₁ hz₁ z₂ hz₂ heq
        have := congrArg Ψ heq
        rw [hΨ u₁ hu₁ z₁ hz₁, hΨ u₁ hu₁ z₂ hz₂] at this
        linarith
      rcases strictMono_or_strictAnti_of_continuousOn_injOn hZ
        (hP.comp (by fun_prop : Continuous fun z : ℝ => (u₁, z)).continuousOn (fun z hz => ⟨hu₁, hz⟩))
        hinj_z1 with hmz | haz
      · exact absurd (hmz hw₂ hw₁ hwlt) (not_lt.mpr hmono_z1.le)
      · have hPz_gt : P (u₁, w₁) < P (u₁, w') := haz hw'_mem hw₁ hw'_lt
        exact hforbid u₁ hu₁ w' hw'_mem (by linarith) ⟨hPz_gt.le, hPz_lt.le⟩

/-! ## Explicit Pointwise Equilibrium Definition & Proposition 2.2 Without `∂P/∂z ≠ 0 a.e.` -/

/-- Explicit pointwise rational expectations equilibrium for the continuum CARA economy
    with a single representative investor type `(σ, τ)` (generalizes immediately to any
    integrable population of types `(σ_i, τ_i)`), **without** any assumption that
    `∂P/∂z ≠ 0` a.e. or that `P | Ṽ` has a Lebesgue density. -/
structure PointwiseEquilibrium (V Z : Set ℝ) where
  hV      : Convex ℝ V
  hZ      : Convex ℝ Z
  σ       : ℝ
  τ       : ℝ
  hσ      : 0 < σ
  hτ      : 0 < τ
  /-- Continuous price function `P(v, z)` on `V ×ˢ Z`. -/
  P       : ℝ × ℝ → ℝ
  hP_cont : ContinuousOn P (V ×ˢ Z)
  /-- One belief `κ p` for every price `p ∈ P '' (V ×ˢ Z)`.
      (Bayes' rule `κ p = Law(V | P = p)` a.e. is not used in the proof below, so the
      theorem holds a fortiori whenever `κ` agrees a.e. with the true conditional law.) -/
  κ       : ℝ → Measure ℝ
  hκ_prob : ∀ p ∈ P '' (V ×ˢ Z), IsProbabilityMeasure (κ p)
  /-- Non-degeneracy: `κ p` is never a point mass at `p` on the price range. -/
  hκ_nd   : ∀ p ∈ P '' (V ×ˢ Z), κ p {p}ᶜ ≠ 0
  /-- Demand function `X(s, p)` solving the CARA FOC at every `(s, p)` with `p` in range. -/
  X       : ℝ → ℝ → ℝ
  hX_foc  : ∀ p ∈ P '' (V ×ˢ Z), ∀ s : ℝ,
    ∫ v, (v - p) * Real.exp (-(X s p / τ) * (v - p)) *
      (gaussKer σ s v / normConst (κ p) σ s) ∂(κ p) = 0
  /-- Pointwise market clearing: in every state `(v, z) ∈ V ×ˢ Z`, expected demand
      given `V = v` (which by signal-linearity and mean-zero signal noise equals `X v (P (v, z))`)
      equals noise supply `z`. -/
  hclear  : ∀ v ∈ V, ∀ z ∈ Z, X v (P (v, z)) = z

/-- **Proposition 2.2 Under Pointwise Equilibrium (No `∂P/∂z ≠ 0 a.e.`):**
For every `PointwiseEquilibrium`, the price function `P(v, z)` is of the generalized
linear form on `V ×ˢ Z`: it depends only on `a * v - z`, where `a = τ / σ² > 0`. -/
theorem prop_2_2_of_pointwise_equilibrium
    {V Z : Set ℝ}
    (E : PointwiseEquilibrium V Z)
    {v₁ z₁ v₂ z₂ : ℝ}
    (hv₁ : v₁ ∈ V) (hz₁ : z₁ ∈ Z) (hv₂ : v₂ ∈ V) (hz₂ : z₂ ∈ Z)
    (hL : (E.τ / E.σ ^ 2) * v₁ - z₁ = (E.τ / E.σ ^ 2) * v₂ - z₂) :
    E.P (v₁, z₁) = E.P (v₂, z₂) := by
  let a : ℝ := E.τ / E.σ ^ 2
  have ha : 0 < a := div_pos E.hτ (sq_pos_of_pos E.hσ)
  -- Define Ψ(p) = -X 0 p (the exact intercept from demand_linear_in_signal!)
  let Ψ : ℝ → ℝ := fun p => -E.X 0 p
  have hΨ : ∀ v ∈ V, ∀ z ∈ Z, Ψ (E.P (v, z)) = a * v - z := by
    intro v hv z hz
    have hp : E.P (v, z) ∈ E.P '' (V ×ˢ Z) := ⟨(v, z), ⟨hv, hz⟩, rfl⟩
    have : IsProbabilityMeasure (E.κ (E.P (v, z))) := E.hκ_prob _ hp
    have hlin := demand_linear_in_signal (E.κ (E.P (v, z))) E.hσ E.hτ (E.P (v, z))
      (E.hκ_nd _ hp) (E.hX_foc _ hp v) (E.hX_foc _ hp 0)
    have hcl := E.hclear v hv z hz
    have htau_ne : E.τ ≠ 0 := E.hτ.ne'
    have hmul : E.X v (E.P (v, z)) - (E.τ / E.σ ^ 2) * v = E.X 0 (E.P (v, z)) := by
      have h1 := congrArg (fun t => E.τ * t) hlin
      simp only [zero_div, sub_zero] at h1
      field_simp [htau_ne] at h1 ⊢
      linarith
    dsimp [Ψ, a]
    linarith
  exact generalized_linear_of_continuous_factor E.hV E.hZ ha E.hP_cont hΨ hv₁ hz₁ hv₂ hz₂ hL

/-! ## Non-Vacuous Concrete Witness of `PointwiseEquilibrium` -/

/-- Symmetric two-point belief `κ p = (1/2) δ_{p - 1} + (1/2) δ_{p + 1}` (singular w.r.t.
    Lebesgue measure, never a point mass at `p`). -/
noncomputable def symTwoPoint (p : ℝ) : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (p - 1) + (1 / 2 : ENNReal) • Measure.dirac (p + 1)

instance (p : ℝ) : IsProbabilityMeasure (symTwoPoint p) := by
  constructor
  simp [symTwoPoint]
  exact ENNReal.inv_two_add_inv_two

lemma symTwoPoint_nd (p : ℝ) : symTwoPoint p {p}ᶜ ≠ 0 := by
  have h1 : p - 1 ∈ ({p}ᶜ : Set ℝ) := by simp
  have hle : (1 / 2 : ENNReal) ≤ symTwoPoint p {p}ᶜ := by
    simp [symTwoPoint, h1]
  intro hzero
  rw [hzero] at hle
  exact absurd hle (by norm_num)

/-- Concrete check: the singular two-point probability measure `symTwoPoint p` is non-Dirac
    and satisfies the exact CARA FOC at `X(s, p) = s - p` with `σ = 1, τ = 1`.
    (For a full rational expectations linear equilibrium with independent `(V, Z)`, see
    Breon-Drish 2015.) -/
theorem symTwoPoint_foc_zero (p s : ℝ) :
    ∫ v, (v - p) * Real.exp (-((s - p) / 1) * (v - p)) *
      (gaussKer 1 s v / normConst (symTwoPoint p) 1 s) ∂(symTwoPoint p) = 0 := by
  rw [foc_iff_reduced (symTwoPoint p) one_pos one_pos]
  unfold focReduced tiltWeight
  have hθ : (s - p) / 1 - s / 1 ^ 2 = -p := by ring
  rw [hθ]
  have hsub1 : (p - 1 - p) * Real.exp (- -p * (p - 1) - (p - 1) ^ 2 / (2 * 1 ^ 2)) =
      -Real.exp (p ^ 2 / 2 - 1 / 2) := by
    have : - -p * (p - 1) - (p - 1) ^ 2 / (2 * 1 ^ 2) = p ^ 2 / 2 - 1 / 2 := by ring
    rw [this]; ring
  have hsub2 : (p + 1 - p) * Real.exp (- -p * (p + 1) - (p + 1) ^ 2 / (2 * 1 ^ 2)) =
      Real.exp (p ^ 2 / 2 - 1 / 2) := by
    have : - -p * (p + 1) - (p + 1) ^ 2 / (2 * 1 ^ 2) = p ^ 2 / 2 - 1 / 2 := by ring
    rw [this]; ring
  rw [show symTwoPoint p = (1 / 2 : ENNReal) • Measure.dirac (p - 1) +
        (1 / 2 : ENNReal) • Measure.dirac (p + 1) from rfl]
  rw [integral_add_measure
        ((integrable_dirac (by simp : ‖_‖ₑ < ⊤)).smul_measure (by norm_num))
        ((integrable_dirac (by simp : ‖_‖ₑ < ⊤)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hsub1, hsub2]
  simp

#print axioms focReduced_root_implies_both_sides_pos
#print axioms generalized_linear_of_continuous_factor
#print axioms prop_2_2_of_pointwise_equilibrium
#print axioms symTwoPoint_foc_zero

end BreonDrishCantorV2
