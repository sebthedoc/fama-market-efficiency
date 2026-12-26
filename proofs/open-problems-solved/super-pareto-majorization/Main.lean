import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
Chen, Embrechts, Wang, "An unexpected stochastic dominance" (arXiv 2208.08471v4), Remark 4: for iid
super-Pareto X1, ..., Xn and weights θ, η in the simplex with θ below η in majorization order, is
`Σ η_i X_i ≤st Σ θ_i X_i`?  No: n = 2, θ = (1/2,1/2), η = (1/10,9/10), level 3.

`Y = U⁻¹` with `U` uniform on (0,1] is Pareto(1) (`pareto_tail`), and `X = f Y` with `f` increasing,
convex and non-constant, `f 0 = 0` and `f 1 > 0` (their "regular").
-/

open MeasureTheory Set

namespace SuperPareto

/-- The uniform law on (0,1]. -/
noncomputable def ν : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure ν := ⟨by simp [ν]⟩

/-- Two independent copies. -/
noncomputable def μ : Measure (ℝ × ℝ) := ν.prod ν

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

/-- The increasing convex transform. -/
noncomputable def f (y : ℝ) : ℝ := y + 31 * max (y - 5) 0

/-- `U⁻¹` has the Pareto(1) law: `P(Y > y) = 1/y` for `y ≥ 1`. -/
theorem pareto_tail (y : ℝ) (hy : 1 ≤ y) : ν {u | y < u⁻¹} = ENNReal.ofReal y⁻¹ := by
  have hy0 : 0 < y := by linarith
  have h1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have hs : {u : ℝ | y < u⁻¹} ∩ Ioc 0 1 = Ioo 0 y⁻¹ := by
    ext u
    constructor
    · rintro ⟨h, hu0, _⟩
      exact ⟨hu0, (lt_inv_comm₀ hy0 hu0).1 h⟩
    · rintro ⟨hu0, h⟩
      exact ⟨(lt_inv_comm₀ hu0 hy0).1 h, hu0, le_trans h.le h1⟩
  have hm : MeasurableSet {u : ℝ | y < u⁻¹} := measurableSet_lt measurable_const measurable_inv
  rw [ν, Measure.restrict_apply hm, hs, Real.volume_Ioo, sub_zero]

theorem f_strictMono : StrictMono f := by
  intro a b h
  have : max (a - 5) 0 ≤ max (b - 5) 0 := max_le_max (by linarith) le_rfl
  unfold f
  linarith

theorem f_convex : ConvexOn ℝ univ f := by
  have h1 : ConvexOn ℝ univ (fun y : ℝ => y) :=
    convexOn_id convex_univ
  have h2 : ConvexOn ℝ univ (fun y : ℝ => max (y - 5) 0) :=
    ((convexOn_id convex_univ).sub (concaveOn_const 5 convex_univ)).sup
      (convexOn_const 0 convex_univ)
  exact h1.add (h2.smul (by norm_num : (0:ℝ) ≤ 31))

/-- `(1/2,1/2)` is below `(1/10,9/10)` in majorization order. -/
theorem majorized (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Icc 0 1) φ) :
    φ (1/2) + φ (1/2) ≤ φ (1/10) + φ (9/10) := by
  have a : (1/10 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have b : (9/10 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h := hφ.2 a b (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e : (1/2 : ℝ) • (1/10 : ℝ) + (1/2 : ℝ) • (9/10 : ℝ) = 1/2 := by norm_num
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

lemma f_of_le {y : ℝ} (h : y ≤ 5) : f y = y := by
  unfold f; rw [max_eq_right (by linarith)]; ring

theorem f_regular : f 0 = 0 ∧ 0 < f 1 := by
  rw [f_of_le (by norm_num), f_of_le (by norm_num)]; norm_num

lemma measurable_f : Measurable f := by unfold f; fun_prop

/-- The even portfolio stays at or below 3. -/
def A : Set (ℝ × ℝ) := {p | (1/2) * f p.1⁻¹ + (1/2) * f p.2⁻¹ ≤ 3}

/-- The concentrated portfolio stays at or below 3. -/
def B : Set (ℝ × ℝ) := {p | (1/10) * f p.1⁻¹ + (9/10) * f p.2⁻¹ ≤ 3}

lemma measurable_sum (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ => a * f p.1⁻¹ + b * f p.2⁻¹) :=
  ((measurable_f.comp (measurable_inv.comp measurable_fst)).const_mul a).add
    ((measurable_f.comp (measurable_inv.comp measurable_snd)).const_mul b)

lemma mA : MeasurableSet A := measurableSet_le (measurable_sum _ _) measurable_const
lemma mB : MeasurableSet B := measurableSet_le (measurable_sum _ _) measurable_const

lemma ν_real {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Ioc 0 1) : ν.real s = volume.real s := by
  unfold Measure.real ν
  rw [Measure.restrict_apply hs, inter_eq_left.2 h]

/-- One rectangle of the lower sum. -/
lemma step (t s c m : ℝ) (ht : 1/5 < t) (hts : t ≤ s) (hs : s ≤ 1) (hc : c * (6 * t - 1) = t)
    (hm : m ≤ μ.real (A ∩ Ici s ×ˢ univ)) :
    m + (s - t) * (1 - c) ≤ μ.real (A ∩ Ici t ×ˢ univ) := by
  have ht0 : 0 < t := by linarith
  have h6 : 0 < 6 * t - 1 := by linarith
  have hc0 : 0 < c := by
    by_contra h
    have : c * (6 * t - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h6.le
    linarith
  have hc1 : c ≤ 1 := by
    by_contra h
    have : 1 * (6 * t - 1) < c * (6 * t - 1) := mul_lt_mul_of_pos_right (not_le.1 h) h6
    linarith
  set R : Set (ℝ × ℝ) := Ico t s ×ˢ Icc c 1 with hR
  have hsub : R ∪ (A ∩ Ici s ×ˢ univ) ⊆ A ∩ Ici t ×ˢ univ := by
    rintro ⟨u, v⟩ (⟨⟨hu1, hu2⟩, hv1, hv2⟩ | ⟨hA, hu, _⟩)
    · dsimp only at hu1 hu2 hv1 hv2
      refine ⟨?_, hu1, trivial⟩
      have hu0 : 0 < u := by linarith
      have hv0 : 0 < v := by linarith
      have a1 : u⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 hu1
      have a2 : v⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hv1
      have a3 : c⁻¹ = 6 - t⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        field_simp
        linear_combination hc
      have a4 : t⁻¹ ≤ 5 := by
        rw [inv_le_comm₀ ht0 (by norm_num)]; linarith
      have a5 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 (le_trans hts hs)
      have a6 : u⁻¹ ≤ 5 := le_trans a1 a4
      have a7 : v⁻¹ ≤ 5 := by linarith
      show (1/2) * f u⁻¹ + (1/2) * f v⁻¹ ≤ 3
      rw [f_of_le a6, f_of_le a7]
      linarith
    · exact ⟨hA, le_trans hts hu, trivial⟩
  have hdisj : Disjoint R (A ∩ Ici s ×ˢ univ) := by
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨⟨_, hu2⟩, _⟩ ⟨_, hu, _⟩
    exact absurd hu2 (not_lt.2 hu)
  have hRm : μ.real R = (s - t) * (1 - c) := by
    have e1 : ν.real (Ico t s) = s - t := by
      rw [ν_real measurableSet_Ico, Real.volume_real_Ico_of_le hts]
      intro x hx
      exact ⟨lt_of_lt_of_le ht0 hx.1, le_trans hx.2.le hs⟩
    have e2 : ν.real (Icc c 1) = 1 - c := by
      rw [ν_real measurableSet_Icc, Real.volume_real_Icc_of_le hc1]
      intro x hx
      exact ⟨lt_of_lt_of_le hc0 hx.1, hx.2⟩
    rw [hR, μ, measureReal_prod_prod, e1, e2]
  have h := measureReal_mono (μ := μ) hsub
  rw [measureReal_union hdisj (mA.inter (measurableSet_Ici.prod MeasurableSet.univ)), hRm] at h
  linarith

lemma even_lower : (180/319 : ℝ) < μ.real A := by
  have h12 : (0:ℝ) ≤ μ.real (A ∩ Ici 1 ×ˢ univ) := measureReal_nonneg
  have h11 := step (50/60) 1 (5/24) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h12
  have h10 := step (42/60) (50/60) (7/32) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h11
  have h9 := step (35/60) (42/60) (7/30) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h10
  have h8 := step (30/60) (35/60) (1/4) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9
  have h7 := step (26/60) (30/60) (13/48) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h8
  have h6 := step (23/60) (26/60) (23/78) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7
  have h5 := step (20/60) (23/60) (1/3) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6
  have h4 := step (18/60) (20/60) (3/8) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5
  have h3 := step (16/60) (18/60) (4/9) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
  have h2 := step (15/60) (16/60) (1/2) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  have h1 := step (14/60) (15/60) (7/12) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  have h0 := step (13/60) (14/60) (13/18) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  have hmono : μ.real (A ∩ Ici (13/60) ×ˢ univ) ≤ μ.real A := measureReal_mono inter_subset_left
  refine lt_of_lt_of_le ?_ (le_trans h0 hmono)
  norm_num

lemma conc_upper : μ.real B ≤ 180/319 := by
  have hae : ∀ᵐ p ∂μ, p ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 := by
    have : μ = (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) := by
      rw [μ, ν, Measure.prod_restrict]
    rw [this]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hsub : ∀ᵐ p ∂μ, p ∈ B → p ∈ Icc (2/11 : ℝ) 1 ×ˢ Icc (9/29 : ℝ) 1 := by
    filter_upwards [hae] with p hp hB
    obtain ⟨⟨hu0, hu1⟩, hv0, hv1⟩ := hp
    have y1 : 1 ≤ p.1⁻¹ := (one_le_inv₀ hu0).2 hu1
    have y2 : 1 ≤ p.2⁻¹ := (one_le_inv₀ hv0).2 hv1
    have f1 : 1 ≤ f p.1⁻¹ := by
      unfold f; have := le_max_right (p.1⁻¹ - 5) 0; linarith
    have f2 : 1 ≤ f p.2⁻¹ := by
      unfold f; have := le_max_right (p.2⁻¹ - 5) 0; linarith
    have hB' : (1/10) * f p.1⁻¹ + (9/10) * f p.2⁻¹ ≤ 3 := hB
    have b1 : p.1⁻¹ ≤ 11/2 := by
      by_contra h
      have := f_strictMono (not_le.1 h)
      have e : f (11/2) = 21 := by unfold f; rw [max_eq_left (by norm_num)]; norm_num
      linarith
    have b2 : p.2⁻¹ ≤ 29/9 := by
      by_contra h
      have := f_strictMono (not_le.1 h)
      have e : f (29/9) = 29/9 := by rw [f_of_le (by norm_num)]
      linarith
    have c1 := inv_anti₀ (inv_pos.2 hu0) b1
    have c2 := inv_anti₀ (inv_pos.2 hv0) b2
    rw [inv_inv] at c1 c2
    norm_num at c1 c2
    exact ⟨⟨c1, hu1⟩, c2, hv1⟩
  have hle : μ B ≤ μ (Icc (2/11 : ℝ) 1 ×ˢ Icc (9/29 : ℝ) 1) := measure_mono_ae hsub
  have h := ENNReal.toReal_mono (measure_ne_top μ _) hle
  have e1 : ν.real (Icc (2/11 : ℝ) 1) = 9/11 := by
    rw [ν_real measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    · norm_num
    · intro x hx; exact ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  have e2 : ν.real (Icc (9/29 : ℝ) 1) = 20/29 := by
    rw [ν_real measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    · norm_num
    · intro x hx; exact ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  change μ.real B ≤ μ.real (Icc (2/11 : ℝ) 1 ×ˢ Icc (9/29 : ℝ) 1) at h
  have e : μ.real (Icc (2/11 : ℝ) 1 ×ˢ Icc (9/29 : ℝ) 1) = 180/319 := by
    rw [μ, measureReal_prod_prod, e1, e2]; norm_num
  linarith

/-- The more evenly spread portfolio exceeds 3 with strictly smaller probability, so
`(1/10) X1 + (9/10) X2 ≤st (1/2) X1 + (1/2) X2` is false. -/
theorem majorization_fails :
    μ {p | 3 < (1/2) * f p.1⁻¹ + (1/2) * f p.2⁻¹}
      < μ {p | 3 < (1/10) * f p.1⁻¹ + (9/10) * f p.2⁻¹} := by
  have eA : {p : ℝ × ℝ | 3 < (1/2) * f p.1⁻¹ + (1/2) * f p.2⁻¹} = Aᶜ := by
    ext p; simp [A]
  have eB : {p : ℝ × ℝ | 3 < (1/10) * f p.1⁻¹ + (9/10) * f p.2⁻¹} = Bᶜ := by
    ext p; simp [B]
  rw [eA, eB, ← ENNReal.toReal_lt_toReal (measure_ne_top μ _) (measure_ne_top μ _)]
  change μ.real Aᶜ < μ.real Bᶜ
  rw [probReal_compl_eq_one_sub mA, probReal_compl_eq_one_sub mB]
  have := even_lower
  have := conc_upper
  linarith

/-- Remark 4 has a negative answer: the statement for two summands and all regular super-Pareto
transforms (increasing, convex) of Pareto(1) is false. -/
theorem remark4_false :
    ¬ ∀ g : ℝ → ℝ, StrictMono g → ConvexOn ℝ univ g → g 0 = 0 → 0 < g 1 →
      ∀ θ η : ℝ, θ ∈ Icc (0:ℝ) 1 → η ∈ Icc (0:ℝ) 1 →
        (∀ φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) φ → φ θ + φ (1 - θ) ≤ φ η + φ (1 - η)) →
        ∀ x : ℝ, μ {p | x < η * g p.1⁻¹ + (1 - η) * g p.2⁻¹}
          ≤ μ {p | x < θ * g p.1⁻¹ + (1 - θ) * g p.2⁻¹} := by
  intro h
  have hmaj : ∀ φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) φ →
      φ (1/2) + φ (1 - 1/2) ≤ φ (1/10) + φ (1 - 1/10) := by
    intro φ hφ
    have e1 : (1 : ℝ) - 1/2 = 1/2 := by norm_num
    have e2 : (1 : ℝ) - 1/10 = 9/10 := by norm_num
    rw [e1, e2]
    exact majorized φ hφ
  have := h f f_strictMono f_convex f_regular.1 f_regular.2 (1/2) (1/10)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hmaj 3
  have e1 : (1 : ℝ) - 1/2 = 1/2 := by norm_num
  have e2 : (1 : ℝ) - 1/10 = 9/10 := by norm_num
  rw [e1, e2] at this
  exact absurd this (not_le.2 majorization_fails)

end SuperPareto

#print axioms SuperPareto.remark4_false
#print axioms SuperPareto.pareto_tail
#print axioms SuperPareto.majorization_fails
