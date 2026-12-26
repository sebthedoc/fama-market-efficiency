import Statement
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LW
/-! ### Expectation over a Poisson number of rivals -/

/-- what we may integrate -/
def Good (Φ : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ n, Measurable (Φ n)) ∧ ∃ C, ∀ n y, |Φ n y| ≤ C

variable {η : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma pois_summable (η : ℝ) : Summable fun n : ℕ => Real.exp (-η) * η ^ n / n.factorial := by
  simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial η).mul_left (Real.exp (-η))

lemma good_int {Φ} (h : Good Φ) (n : ℕ) : Integrable (Φ n) (Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨C, hC⟩ := h.2
  exact Integrable.of_bound (h.1 n).aestronglyMeasurable C (.of_forall fun y => by simpa using hC n y)

lemma good_summable (hη : 0 ≤ η) {Φ} (h : Good Φ) : Summable fun n : ℕ =>
    Real.exp (-η) * η ^ n / n.factorial * ∫ y, Φ n y ∂(Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨C, hC⟩ := h.2
  refine Summable.of_norm_bounded ((pois_summable η).mul_right C) fun n => ?_
  have p : 0 ≤ Real.exp (-η) * η ^ n / n.factorial := by positivity
  rw [norm_mul, Real.norm_of_nonneg p]
  refine mul_le_mul_of_nonneg_left ?_ p
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ)
    (f := Φ n) (C := C) (.of_forall fun y => by simpa using hC n y)
  simpa using this

lemma pexp_mono (hη : 0 ≤ η) {Φ Ψ} (hΦ : Good Φ) (hΨ : Good Ψ)
    (h : ∀ n, ∀ᵐ y ∂(Measure.pi fun _ : Fin n => μ), Φ n y ≤ Ψ n y) : pexp η μ Φ ≤ pexp η μ Ψ := by
  refine (good_summable hη hΦ).tsum_le_tsum (fun n => ?_) (good_summable hη hΨ)
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (good_int hΦ n) (good_int hΨ n) (h n)) (by positivity)

lemma pexp_sub (hη : 0 ≤ η) {Φ Ψ} (hΦ : Good Φ) (hΨ : Good Ψ) :
    pexp η μ (fun n y => Φ n y - Ψ n y) = pexp η μ Φ - pexp η μ Ψ := by
  unfold pexp
  rw [← (good_summable hη hΦ).tsum_sub (good_summable hη hΨ)]
  refine tsum_congr fun n => ?_
  rw [integral_sub (good_int hΦ n) (good_int hΨ n)]; ring

lemma pexp_add (hη : 0 ≤ η) {Φ Ψ} (hΦ : Good Φ) (hΨ : Good Ψ) :
    pexp η μ (fun n y => Φ n y + Ψ n y) = pexp η μ Φ + pexp η μ Ψ := by
  unfold pexp
  rw [← (good_summable hη hΦ).tsum_add (good_summable hη hΨ)]
  refine tsum_congr fun n => ?_
  rw [integral_add (good_int hΦ n) (good_int hΨ n)]; ring

lemma pexp_mul (c : ℝ) (Φ) : pexp η μ (fun n y => c * Φ n y) = c * pexp η μ Φ := by
  unfold pexp
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [integral_const_mul]; ring

/-- the generating function of a Poisson number of independent rivals -/
lemma pexp_prod (φ : ℝ → ℝ) :
    pexp η μ (fun n y => ∏ i, φ (y i)) = Real.exp (-(η * (1 - ∫ z, φ z ∂μ))) := by
  unfold pexp
  have : ∀ n : ℕ, Real.exp (-η) * η ^ n / n.factorial * ∫ y, ∏ i, φ (y i) ∂(Measure.pi fun _ : Fin n => μ)
      = Real.exp (-η) * ((η * ∫ z, φ z ∂μ) ^ n / n.factorial) := by
    intro n
    rw [integral_fintype_prod_eq_prod (fun _ => φ)]; simp only [Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_pow]; ring
  simp_rw [this]
  have e : ∑' n : ℕ, (η * ∫ z, φ z ∂μ) ^ n / n.factorial = Real.exp (η * ∫ z, φ z ∂μ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, e, ← Real.exp_add]; congr 1; ring


/-! ### Being among the highest bidders, and winning -/
open Classical in
/-- indicator: no rival bids above `b` -/
noncomputable def le1 (b : ℝ) (n : ℕ) (y : Fin n → ℝ) : ℝ := ∏ i, if y i ≤ b then 1 else 0
open Classical in
/-- indicator: all rivals bid below `b` -/
noncomputable def lt1 (b : ℝ) (n : ℕ) (y : Fin n → ℝ) : ℝ := ∏ i, if y i < b then 1 else 0
open Classical in
/-- probability of winning with bid `b` against `y` -/
noncomputable def win (b : ℝ) (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if ∃ i, b < y i then 0 else 1 / (ties b y + 1)

/-- `(1 - e^{-x})/x`: the chance to win a tie against a Poisson(`x`) number of equal bids -/
noncomputable def jj (x : ℝ) : ℝ := if x = 0 then 1 else (1 - Real.exp (-x)) / x

lemma le1_eq (b : ℝ) (n) (y : Fin n → ℝ) [Decidable (∃ i, b < y i)] :
    le1 b n y = if ∃ i, b < y i then 0 else 1 := by
  unfold le1; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.2 hi))
  · push Not at h; exact Finset.prod_eq_one fun i _ => if_pos (h i)

lemma lt1_eq (b : ℝ) (n) (y : Fin n → ℝ) [Decidable (∃ i, b ≤ y i)] :
    lt1 b n y = if ∃ i, b ≤ y i then 0 else 1 := by
  unfold lt1; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_lt.2 hi))
  · push Not at h; exact Finset.prod_eq_one fun i _ => if_pos (h i)

lemma ties_real (b : ℝ) {n} (y : Fin n → ℝ) : (ties b y : ℝ) = ∑ i, if y i = b then (1:ℝ) else 0 := by
  unfold ties; rw [Finset.card_filter]; push_cast; rfl

lemma ties_meas (b : ℝ) (n) : Measurable fun y : Fin n → ℝ => (ties b y : ℝ) := by
  simp_rw [ties_real]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const measurable_const

lemma above_meas (b : ℝ) (n) : MeasurableSet {y : Fin n → ℝ | ∃ i, b < y i} := by
  have : {y : Fin n → ℝ | ∃ i, b < y i} = ⋃ i, {y | b < y i} := by ext; simp
  rw [this]; exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

lemma good_le (b : ℝ) : Good (le1 b) := by
  classical
  refine ⟨fun n => ?_, 1, fun n y => ?_⟩
  · have : le1 b n = fun y => if ∃ i, b < y i then 0 else 1 := by funext y; exact le1_eq b n y
    rw [this]; exact Measurable.ite (above_meas b n) measurable_const measurable_const
  · rw [le1_eq]; split_ifs <;> simp

lemma good_lt (b : ℝ) : Good (lt1 b) := by
  classical
  refine ⟨fun n => ?_, 1, fun n y => ?_⟩
  · unfold lt1
    exact Finset.measurable_prod _ fun i _ => Measurable.ite
      (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const measurable_const
  · rw [lt1_eq]; split_ifs <;> simp

lemma good_win (b : ℝ) : Good (win b) := by
  refine ⟨fun n => ?_, 1, fun n y => ?_⟩
  · exact Measurable.ite (above_meas b n) measurable_const
      (measurable_const.div ((ties_meas b n).add measurable_const))
  · unfold win; split_ifs
    · simp
    · have : (0:ℝ) ≤ ties b y := Nat.cast_nonneg _
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith

variable {η : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma pexp_le (b : ℝ) : pexp η μ (le1 b) = Real.exp (-(η * μ.real (Ioi b))) := by
  classical
  have := pexp_prod (η := η) (μ := μ) fun z => if z ≤ b then 1 else 0
  unfold le1; rw [this]
  have e : ∫ z, (if z ≤ b then (1:ℝ) else 0) ∂μ = μ.real (Iic b) := by
    have : (fun z : ℝ => if z ≤ b then (1:ℝ) else 0) = (Iic b).indicator 1 := by
      funext z; simp [Set.indicator]
    rw [this, integral_indicator_one measurableSet_Iic]
  rw [e, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

lemma pexp_lt (b : ℝ) : pexp η μ (lt1 b) = Real.exp (-(η * μ.real (Ici b))) := by
  classical
  have := pexp_prod (η := η) (μ := μ) fun z => if z < b then 1 else 0
  unfold lt1; rw [this]
  have e : ∫ z, (if z < b then (1:ℝ) else 0) ∂μ = μ.real (Iio b) := by
    have : (fun z : ℝ => if z < b then (1:ℝ) else 0) = (Iio b).indicator 1 := by
      funext z; simp [Set.indicator]
    rw [this, integral_indicator_one measurableSet_Iio]
  rw [e, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]

lemma win_eq_int (b : ℝ) (n) (y : Fin n → ℝ) :
    win b n y = ∫ t in (0:ℝ)..1, ∏ i, (if y i < b then 1 else if y i = b then t else 0) := by
  unfold win; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have : ∀ t : ℝ, ∏ i, (if y i < b then 1 else if y i = b then t else 0) = 0 := fun t =>
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (not_lt.2 hi.le), if_neg hi.ne'])
    simp [this]
  · push Not at h
    have : ∀ t : ℝ, ∏ i, (if y i < b then 1 else if y i = b then t else 0) = t ^ ties b y := by
      intro t
      have : ∀ i, (if y i < b then 1 else if y i = b then t else 0) = if y i = b then t else 1 := by
        intro i; rcases (h i).lt_or_eq with h' | h'
        · simp [h', h'.ne]
        · simp [h']
      simp_rw [this]; rw [Finset.prod_ite]; simp [ties]
    simp_rw [this]; rw [integral_pow]; simp

/-- the chance to win with bid `b`: nobody above, and the tie is won -/
lemma pexp_win (hη : 0 < η) (b : ℝ) :
    pexp η μ (win b) = Real.exp (-(η * μ.real (Ioi b))) * jj (η * μ.real {b}) := by
  set q := μ.real (Iio b) with hq
  set p := μ.real {b} with hp
  have hs : μ.real (Ioi b) = 1 - (q + p) := by
    have h1 : μ.real (Iic b) = q + p := by
      rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton b)]
    rw [← h1, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  have p0 : 0 ≤ p := measureReal_nonneg
  have q0 : 0 ≤ q := measureReal_nonneg
  -- one number of rivals
  have one : ∀ n : ℕ, ∫ y, win b n y ∂(Measure.pi fun _ : Fin n => μ) = ∫ t in (0:ℝ)..1, (q + p * t) ^ n := by
    intro n
    simp_rw [win_eq_int]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap]
    · refine integral_congr_ae (.of_forall fun t => ?_)
      simp only
      rw [integral_fintype_prod_eq_prod (fun _ z => if z < b then (1:ℝ) else if z = b then t else 0)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have : (fun z : ℝ => if z < b then (1:ℝ) else if z = b then t else 0)
          = fun z => (Iio b).indicator 1 z + t * ({b} : Set ℝ).indicator 1 z := by
        funext z; by_cases h1 : z < b
        · simp [h1, h1.ne]
        · by_cases h2 : z = b <;> simp [h1, h2]
      rw [this, integral_add, integral_const_mul, integral_indicator_one measurableSet_Iio,
        integral_indicator_one (measurableSet_singleton b)]
      · ring
      · exact (integrable_const (1:ℝ)).indicator measurableSet_Iio
      · exact ((integrable_const (1:ℝ)).indicator (measurableSet_singleton b)).const_mul _
    · refine Integrable.of_bound (C := 1) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        refine Finset.measurable_prod _ fun i _ => ?_
        have m1 : Measurable fun z : (Fin n → ℝ) × ℝ => z.1 i := (measurable_pi_apply i).comp measurable_fst
        exact Measurable.ite (measurableSet_lt m1 measurable_const) measurable_const
          (Measurable.ite (measurableSet_eq_fun m1 measurable_const) measurable_snd measurable_const)
      · have : ∀ᵐ z ∂((Measure.pi fun _ : Fin n => μ).prod (volume.restrict (Ioc (0:ℝ) 1))), z.2 ∈ Ioc (0:ℝ) 1 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [this] with z hz
        simp only [Function.uncurry]
        rw [norm_prod]
        refine (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
          (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
          fun i _ => ⟨norm_nonneg _, ?_⟩).2
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2
        · simp
  unfold pexp; simp_rw [one]
  rcases p0.eq_or_lt with h0 | h0
  · have : ∀ n : ℕ, Real.exp (-η) * η ^ n / n.factorial * ∫ t in (0:ℝ)..1, (q + p * t) ^ n
        = Real.exp (-η) * ((η * q) ^ n / n.factorial) := by
      intro n; rw [← h0]; simp; ring
    simp_rw [this]
    have e : ∑' n : ℕ, (η * q) ^ n / n.factorial = Real.exp (η * q) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [tsum_mul_left, e, ← Real.exp_add, hs, ← h0]
    simp only [jj, mul_zero, ite_true, mul_one]; congr 1; ring
  · have hx : η * p ≠ 0 := (mul_pos hη h0).ne'
    have : ∀ n : ℕ, Real.exp (-η) * η ^ n / n.factorial * ∫ t in (0:ℝ)..1, (q + p * t) ^ n
        = Real.exp (-η) / (η * p) * ((η * (q + p)) ^ (n+1) / (n+1).factorial
          - (η * q) ^ (n+1) / (n+1).factorial) := by
      intro n
      rw [intervalIntegral.integral_comp_add_mul (fun x => x ^ n) h0.ne', integral_pow]
      simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
      rw [Nat.factorial_succ]; push_cast
      have h1 : (n:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      have e1 : (η * (q + p)) ^ (n+1) = η ^ n * η * (q + p) ^ (n+1) := by rw [mul_pow, pow_succ]
      have e2 : (η * q) ^ (n+1) = η ^ n * η * q ^ (n+1) := by rw [mul_pow, pow_succ]
      rw [e1, e2]
      have h3 := h0.ne'
      have h4 := hη.ne'
      field_simp
    simp_rw [this]
    have e : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n+1) / (n+1).factorial) (Real.exp x - 1) := by
      intro x
      have h : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
      have := (hasSum_nat_add_iff' 1).2 h
      simpa using this
    rw [tsum_mul_left, ((e _).sub (e _)).tsum_eq, hs]
    simp only [jj, hx, ite_false]
    have a1 : Real.exp (-(η * (1 - (q + p)))) = Real.exp (-η) * Real.exp (η * (q + p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have a2 : Real.exp (η * q) = Real.exp (η * (q + p)) * Real.exp (-(η * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [a1, a2]; field_simp; ring

lemma lt_le_win (b : ℝ) (n) (y : Fin n → ℝ) : lt1 b n y ≤ win b n y := by
  classical
  rw [lt1_eq]; unfold win
  by_cases h : ∃ i, b < y i
  · obtain ⟨i, hi⟩ := h
    rw [if_pos ⟨i, hi.le⟩, if_pos ⟨i, hi⟩]
  · rw [if_neg h]
    by_cases h' : ∃ i, b ≤ y i
    · rw [if_pos h']; positivity
    · rw [if_neg h']; push Not at h'
      have : ties b y = 0 := by
        unfold ties; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ => (h' i).ne
      rw [this]; simp

lemma win_le_le (b : ℝ) (n) (y : Fin n → ℝ) : win b n y ≤ le1 b n y := by
  classical
  rw [le1_eq]; unfold win
  split_ifs
  · exact le_rfl
  · have : (0:ℝ) ≤ ties b y := Nat.cast_nonneg _
    rw [div_le_one (by positivity)]; linarith

lemma le_lt (b b' : ℝ) (h : b < b') (n) (y : Fin n → ℝ) : le1 b n y ≤ lt1 b' n y := by
  classical
  rw [le1_eq, lt1_eq]
  by_cases h1 : ∃ i, b < y i
  · rw [if_pos h1]; split_ifs <;> simp
  · rw [if_neg h1, if_neg]; push Not at h1 ⊢; exact fun i => (h1 i).trans_lt h



lemma Good.sub {Φ Ψ} (h : Good Φ) (h' : Good Ψ) : Good fun n y => Φ n y - Ψ n y := by
  obtain ⟨C, hC⟩ := h.2; obtain ⟨D, hD⟩ := h'.2
  exact ⟨fun n => (h.1 n).sub (h'.1 n), C + D, fun n y => (abs_sub _ _).trans (add_le_add (hC n y) (hD n y))⟩
lemma Good.add {Φ Ψ} (h : Good Φ) (h' : Good Ψ) : Good fun n y => Φ n y + Ψ n y := by
  obtain ⟨C, hC⟩ := h.2; obtain ⟨D, hD⟩ := h'.2
  exact ⟨fun n => (h.1 n).add (h'.1 n), C + D, fun n y => (abs_add_le _ _).trans (add_le_add (hC n y) (hD n y))⟩
lemma Good.mul {Φ} (h : Good Φ) (c : ℝ) : Good fun n y => c * Φ n y := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨fun n => (h.1 n).const_mul c, |c| * C, fun n y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC n y) (abs_nonneg _)⟩

lemma jj_le_one {x : ℝ} (hx : 0 ≤ x) : jj x ≤ 1 := by
  unfold jj; split_ifs with h
  · exact le_rfl
  · have p : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [div_le_one p]; have := Real.add_one_le_exp (-x); linarith

lemma exp_le_jj {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ jj x := by
  unfold jj; split_ifs with h
  · simp [h]
  · have p : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [le_div_iff₀ p]
    have := Real.add_one_le_exp x
    have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-x)]

lemma jj_cont : Continuous jj := by
  have e : jj = dslope (fun x : ℝ => -Real.exp (-x)) 0 := by
    funext x
    by_cases h : x = 0
    · subst h
      have : HasDerivAt (fun x : ℝ => -Real.exp (-x)) 1 0 := by
        have h : HasDerivAt (-fun x : ℝ => Real.exp (-x)) 1 0 := by
          simpa using ((hasDerivAt_neg (0:ℝ)).exp).neg
        exact h
      rw [dslope_same, this.deriv]; simp [jj]
    · rw [dslope_of_ne _ h, slope_def_field]; simp [jj, h]; ring
  rw [e, ← continuousOn_univ]
  exact (continuousOn_dslope univ_mem).2 ⟨by fun_prop, by fun_prop⟩

lemma jj_lt_one {x : ℝ} (hx : 0 < x) : jj x < 1 := by
  unfold jj; rw [if_neg hx.ne', div_lt_one hx]
  have := Real.add_one_lt_exp (x := -x) (by linarith); linarith

lemma exp_lt_jj {x : ℝ} (hx : 0 < x) : Real.exp (-x) < jj x := by
  unfold jj; rw [if_neg hx.ne', lt_div_iff₀ hx]
  have := Real.add_one_lt_exp (x := x) hx.ne'
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]
end LW
