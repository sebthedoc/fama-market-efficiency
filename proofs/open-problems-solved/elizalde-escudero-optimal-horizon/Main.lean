import Mathlib

/-!
Elizalde and Escudero (2022), "Chances for the Honest in Honest versus Insider Trading",
SIAM J. Financial Math. 13(2), SC39-SC52; arXiv:2106.10033v2, Section 5, p. 10:
"We leave as an open question whether or not there exists such an optimal time interval for the
victory of the honest over the insider trader." (p. 2: "whether or not this non-monotonic behavior
is characteristic of the probability itself")

Answer: no. With `t = f T` the probability does not depend on `T` at all.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HonestInsider

/-- What is used of a Brownian motion: Gaussian values and independent increments.
`IsBM.of_brownian` derives it from Mathlib's Brownian motion. -/
structure IsBM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ → Ω → ℝ) : Prop where
  meas : ∀ s, AEMeasurable (B s) P
  value : ∀ s, 0 < s → P.map (B s) = gaussianReal 0 s.toNNReal
  incr : ∀ s t, 0 < s → s < t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s).toNNReal
  indep : ∀ s t, 0 < s → s < t → IndepFun (B s) (fun ω => B t ω - B s ω) P

/-- The same for the two times `t < T` only; this is all that a single probability needs. -/
structure IsBMAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ → Ω → ℝ) (t T : ℝ) : Prop where
  meas : AEMeasurable (B t) P
  meas' : AEMeasurable (B T) P
  value : P.map (B t) = gaussianReal 0 t.toNNReal
  incr : P.map (fun ω => B T ω - B t ω) = gaussianReal 0 (T - t).toNNReal
  indep : IndepFun (B t) (fun ω => B T ω - B t ω) P

lemma IsBM.at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} (hB : IsBM P B)
    {t T : ℝ} (ht : 0 < t) (hT : t < T) : IsBMAt P B t T :=
  ⟨hB.meas t, hB.meas T, hB.value t ht, hB.incr t T ht hT, hB.indep t T ht hT⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ}

lemma IsBM.of_brownian {W : NNReal → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    IsBM P (fun s => W s.toNNReal) where
  meas s := hW.aemeasurable _
  value s _ := (hW.hasLaw_eval _).map_eq
  incr s t hs h := by
    have := (hW.hasLaw_sub t.toNNReal s.toNNReal).map_eq
    refine Eq.trans this ?_
    congr 1
    ext
    simp [Real.dist_eq, hs.le, (hs.trans h).le, (sub_pos.2 h).le, abs_of_pos (sub_pos.2 h)]
  indep s t hs h := by
    have m1 : Measurable fun x : NNReal → ℝ => x (t.toNNReal - s.toNNReal) := measurable_pi_apply _
    let i0 : Set.Iic s.toNNReal := ⟨s.toNNReal, mem_Iic.2 le_rfl⟩
    have m2 : Measurable fun x : Set.Iic s.toNNReal → ℝ => x i0 := measurable_pi_apply _
    have := (hW.indepFun_shift s.toNNReal).comp m1 m2
    have e : s.toNNReal + (t.toNNReal - s.toNNReal) = t.toNNReal :=
      add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal h.le)
    have h2 := this.symm
    simp only [Function.comp_def, e] at h2
    exact h2

/-- `H_t`, the log wealth of the insider minus that of the honest trader at time `t` when the insider
knows `B_T`: last display of the computation on p. 5 of the paper. -/
noncomputable def H (B : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) : ℝ :=
  1/2 * (B T ω ^ 2 / T + Real.log (T/(T-t)) - (B T ω - B t ω)^2/(T-t))

/-- Probability that the honest trader ends with more wealth than the insider. -/
noncomputable def win (P : Measure Ω) (B : ℝ → Ω → ℝ) (t T : ℝ) : ℝ := P.real {ω | H B t T ω < 0}

/-- Two independent standard normal variables. -/
noncomputable def std : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure std := by unfold std; infer_instance

noncomputable def Q (c : ℝ) : ℝ := std.real {x | c < x.2^2 - x.1^2}
noncomputable def cut (f : ℝ) : ℝ := -Real.log (1-f) / √f

lemma meas (c : ℝ) : MeasurableSet {x : ℝ × ℝ | c < x.2^2 - x.1^2} :=
  measurableSet_lt measurable_const (by fun_prop)

lemma rot (θ : ℝ) : std.map (ContinuousLinearMap.rotation θ) = std := by
  unfold std
  refine IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (fun L => ?_) θ
  have : (fun x : ℝ => L x) = fun x => x * L 1 := by
    ext x; simpa using L.map_smul x 1
  rw [this, integral_mul_const]
  simp

lemma joint {t T : ℝ} (hB : IsBMAt P B t T) (ht : 0 < t) (hT : t < T) :
    P.map (fun ω => (B t ω / √t, (B T ω - B t ω)/√(T-t))) = std := by
  have hs : 0 < T - t := sub_pos.2 hT
  have hm := hB.meas
  have hm' : AEMeasurable (fun ω => B T ω - B t ω) P := (hB.meas').sub hm
  have hi := (hB.indep).comp (φ := fun x : ℝ => x/√t) (ψ := fun x : ℝ => x/√(T-t))
    (by fun_prop) (by fun_prop)
  have key : ∀ {v : ℝ} (hv : 0 < v) (X : Ω → ℝ), AEMeasurable X P →
      P.map X = gaussianReal 0 v.toNNReal → P.map (fun ω => X ω/√v) = gaussianReal 0 1 := by
    intro v hv X hX h
    have : P.map (fun ω => X ω/√v) = (P.map X).map (fun x => x/√v) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]; rfl
    rw [this, h, gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv.le, hv.le, hv.ne']
  have h := (indepFun_iff_map_prod_eq_prod_map_map (hm.div_const _)
    (hm'.div_const _)).1 hi
  have k1 := key ht _ hm (hB.value)
  have k2 := key hs _ hm' (hB.incr)
  unfold std
  refine h.trans ?_
  change (P.map fun ω => B t ω/√t).prod (P.map fun ω => (B T ω - B t ω)/√(T-t)) = _
  rw [k1, k2]

/-- The exact probability: it depends on `t/T` only. -/
theorem win_eq {t T : ℝ} (hB : IsBMAt P B t T) (ht : 0 < t) (hT : t < T) :
    win P B t T = Q (cut (t/T)) := by
  have hT0 : 0 < T := ht.trans hT
  have hs : 0 < T - t := sub_pos.2 hT
  set f := t/T with hf
  have f0 : 0 < f := div_pos ht hT0
  have f1 : f < 1 := (div_lt_one hT0).2 hT
  set θ := Real.arccos (√f) / 2 with hθ
  have c2 : Real.cos (2*θ) = √f := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos (by linarith [Real.sqrt_nonneg f])
      (Real.sqrt_le_one.2 f1.le)]
  have s2 : Real.sin (2*θ) = √(1-f) := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Real.sin_arccos, Real.sq_sqrt f0.le]
  have e : {ω | H B t T ω < 0} = (fun ω => (B t ω / √t, (B T ω - B t ω)/√(T-t))) ⁻¹'
      ((ContinuousLinearMap.rotation θ) ⁻¹' {x | cut f < x.2^2 - x.1^2}) := by
    ext ω
    obtain ⟨x, hx⟩ : ∃ x, x = B t ω / √t := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (B T ω - B t ω)/√(T-t) := ⟨_, rfl⟩
    have a := Real.sqrt_pos.2 ht
    have b := Real.sqrt_pos.2 hs
    have bx : B t ω = √t * x := by rw [hx]; field_simp
    have by' : B T ω - B t ω = √(T-t) * y := by rw [hy]; field_simp
    have bT : B T ω = √t * x + √(T-t) * y := by linarith
    have q : √t * √(T-t) = T * (√f * √(1-f)) := by
      rw [← Real.sqrt_mul ht.le, ← Real.sqrt_mul f0.le,
        show t*(T-t) = T^2*(f*(1-f)) by rw [hf]; field_simp, Real.sqrt_mul (sq_nonneg T),
        Real.sqrt_sq hT0.le]
    have l : Real.log (T/(T-t)) = -Real.log (1-f) := by
      rw [← Real.log_inv]; congr 1; rw [hf]; field_simp
    have h1 : B T ω ^2 / T = f*x^2 + (1-f)*y^2 + 2*(√f*√(1-f))*x*y := by
      rw [bT, div_eq_iff hT0.ne']
      have : t = f*T := by rw [hf]; field_simp
      linear_combination x^2 * Real.sq_sqrt ht.le + y^2 * Real.sq_sqrt hs.le + 2*x*y*q + (x^2 - y^2)*this
    have h2 : (B T ω - B t ω)^2/(T-t) = y^2 := by
      rw [by', mul_pow, Real.sq_sqrt hs.le]; field_simp
    have sf := Real.sqrt_pos.2 f0
    have r : √f * ((-Real.sin θ * x + Real.cos θ * y)^2 - (Real.cos θ * x + Real.sin θ * y)^2)
        = f*(y^2 - x^2) - 2*(√f*√(1-f))*x*y := by
      rw [Real.cos_two_mul] at c2
      rw [Real.sin_two_mul] at s2
      have h3 := Real.sin_sq_add_cos_sq θ
      have h4 := Real.sq_sqrt f0.le
      rw [← s2]
      linear_combination (√f*(y^2-x^2))*c2 + (y^2-x^2)*h4 + √f*(x^2-y^2)*h3
    simp only [mem_ofPred_eq, mem_preimage, ContinuousLinearMap.rotation_apply, smul_eq_mul, ← hx, ← hy]
    rw [H, h1, h2, l, cut, div_lt_iff₀ sf, mul_comm _ (√f), r]
    constructor <;> intro h <;> nlinarith
  have hm : AEMeasurable (fun ω => (B t ω / √t, (B T ω - B t ω)/√(T-t))) P :=
    ((hB.meas).div_const _).prodMk (((hB.meas').sub (hB.meas)).div_const _)
  have hr : Measurable (ContinuousLinearMap.rotation θ : ℝ × ℝ → ℝ × ℝ) :=
    (ContinuousLinearMap.rotation θ).continuous.measurable
  unfold win Q
  rw [e, measureReal_def, ← Measure.map_apply_of_aemeasurable hm (hr (meas _)), joint hB ht hT,
    ← Measure.map_apply hr (meas _), rot, measureReal_def]

lemma Q_anti : StrictAnti Q := by
  intro c d h
  have hs : {x : ℝ × ℝ | d < x.2^2 - x.1^2} ⊆ {x | c < x.2^2 - x.1^2} := fun x hx => h.trans hx
  have ho : IsOpen {x : ℝ × ℝ | c < x.2^2 - x.1^2 ∧ x.2^2 - x.1^2 < d} :=
    by
    have k : Continuous fun x : ℝ × ℝ => x.2^2 - x.1^2 := by fun_prop
    exact (isOpen_lt continuous_const k).inter (isOpen_lt k continuous_const)
  have hn : {x : ℝ × ℝ | c < x.2^2 - x.1^2 ∧ x.2^2 - x.1^2 < d}.Nonempty := by
    obtain ⟨m, h1, h2⟩ := exists_between h
    refine ⟨(√(max (-m) 0), √(max m 0)), ?_⟩
    simp only [mem_ofPred_eq]
    rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
    have : max m 0 - max (-m) 0 = m := by
      rcases le_total m 0 with k | k
      · rw [max_eq_right k, max_eq_left (by linarith)]; ring
      · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    rw [this]; exact ⟨h1, h2⟩
  have hp : 0 < std {x : ℝ × ℝ | c < x.2^2 - x.1^2 ∧ x.2^2 - x.1^2 < d} := by
    have ac := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).prod
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
    rw [pos_iff_ne_zero]
    intro h0
    exact (ho.measure_pos volume hn).ne' (ac h0)
  have hd : std.real {x : ℝ × ℝ | c < x.2^2 - x.1^2 ∧ x.2^2 - x.1^2 < d}
      + std.real {x | d < x.2^2 - x.1^2} ≤ std.real {x | c < x.2^2 - x.1^2} := by
    rw [← measureReal_union _ (meas d)]
    · exact measureReal_mono (union_subset (fun x hx => hx.1) hs)
    · exact disjoint_left.2 fun x h1 h2 => lt_asymm h1.2 h2
  have : 0 < std.real {x : ℝ × ℝ | c < x.2^2 - x.1^2 ∧ x.2^2 - x.1^2 < d} :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  unfold Q; linarith

lemma cut_mono : StrictMonoOn cut (Ioo 0 1) := by
  intro x hx y hy h
  have l : x/y * Real.log (1-y) ≤ Real.log (1-x) := by
    have hq : 0 ≤ x/y := (div_pos hx.1 hy.1).le
    have hq' : x/y ≤ 1 := (div_le_one hy.1).2 h.le
    have := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1-y) (y := 1) (sub_pos.2 hy.2) (mem_Ioi.2 one_pos) hq
      (sub_nonneg.2 hq') (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at this
    refine this.trans (le_of_eq ?_)
    congr 1; have := hy.1.ne'; field_simp; ring
  have ly : Real.log (1-y) < 0 := Real.log_neg (sub_pos.2 hy.2) (by linarith [hy.1])
  have sx := Real.sqrt_pos.2 hx.1
  have sy := Real.sqrt_pos.2 hy.1
  have sq : √x < √y := Real.sqrt_lt_sqrt hx.1.le h
  have ex := Real.sq_sqrt hx.1.le
  have ey := Real.sq_sqrt hy.1.le
  unfold cut
  calc -Real.log (1-x)/√x ≤ -(x/y*Real.log (1-y))/√x := by gcongr
    _ = √x/y * -Real.log (1-y) := by
        field_simp; rw [ex]; ring
    _ < √y/y * -Real.log (1-y) := by
        have := hy.1; have : 0 < -Real.log (1-y) := by linarith
        gcongr
    _ = -Real.log (1-y)/√y := by
        have := hy.1.ne'; field_simp; rw [ey]

/-- For a fixed horizon the honest trader's chance falls strictly as time passes. -/
theorem win_strictAnti (hB : IsBM P B) {s t T : ℝ} (hs : 0 < s) (h : s < t) (hT : t < T) :
    win P B t T < win P B s T := by
  have T0 : 0 < T := (hs.trans h).trans hT
  rw [win_eq (hB.at hs (h.trans hT)) hs (h.trans hT), win_eq (hB.at (hs.trans h) hT) (hs.trans h) hT]
  exact Q_anti (cut_mono ⟨div_pos hs T0, (div_lt_one T0).2 (h.trans hT)⟩
    ⟨div_pos (hs.trans h) T0, (div_lt_one T0).2 hT⟩ (by gcongr))

/-- **Answer to the open question.** For `t = f T` with `f` fixed the probability is the same for
all horizons `T`; so no horizon is better than another and there is no optimal one. -/
theorem no_optimal_horizon (hB : IsBM P B) {f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    ∀ T > 0, ∀ T' > 0, win P B (f*T) T = win P B (f*T') T' := by
  have : ∀ T > 0, win P B (f*T) T = Q (cut f) := fun T hT => by
    have l : f*T < T := by nlinarith
    rw [win_eq (hB.at (mul_pos h0 hT) l) (mul_pos h0 hT) l, mul_div_cancel_right₀ _ hT.ne']
  intro T hT T' hT'
  rw [this T hT, this T' hT']

/-- For a fixed horizon there is no best moment `t` either: an earlier one is always better. -/
theorem no_optimal_time (hB : IsBM P B) {T : ℝ} :
    ¬ ∃ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T, win P B s T ≤ win P B t T := by
  rintro ⟨t, ht, h⟩
  exact absurd (h (t/2) ⟨half_pos ht.1, by linarith [ht.1, ht.2]⟩)
    (not_le.2 (win_strictAnti hB (half_pos ht.1) (half_lt_self ht.1) ht.2))

/-- For a fixed `t` there is no best horizon either: a longer one is always better. -/
theorem no_optimal_horizon_fixed_time (hB : IsBM P B) {t T T' : ℝ} (ht : 0 < t) (hT : t < T)
    (h : T < T') : win P B t T < win P B t T' := by
  have T0 := ht.trans hT
  have T1 := T0.trans h
  rw [win_eq (hB.at ht hT) ht hT, win_eq (hB.at ht (hT.trans h)) ht (hT.trans h)]
  exact Q_anti (cut_mono ⟨div_pos ht T1, (div_lt_one T1).2 (hT.trans h)⟩
    ⟨div_pos ht T0, (div_lt_one T0).2 hT⟩ (by gcongr))

/-- The level at cut 0, by symmetry. -/
theorem Q_zero : Q 0 = 1/2 := by
  have sw : std.map Prod.swap = std := by unfold std; exact Measure.prod_swap
  have hA := meas 0
  have hA' : MeasurableSet {x : ℝ × ℝ | 0 < x.1^2 - x.2^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e1 : std.real {x : ℝ × ℝ | 0 < x.1^2 - x.2^2} = Q 0 := by
    unfold Q
    rw [measureReal_def, measureReal_def]
    conv_rhs => rw [← sw, Measure.map_apply measurable_swap hA]
    rfl
  have e0 : std {x : ℝ × ℝ | x.2^2 = x.1^2} = 0 := by
    unfold std
    rw [Measure.measure_prod_null (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    refine Eventually.of_forall fun x => ?_
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    refine measure_mono_null (t := {x, -x}) (fun y hy => ?_) ((Set.toFinite _).measure_zero _)
    simpa using sq_eq_sq_iff_eq_or_eq_neg.1 hy
  have u : {x : ℝ × ℝ | 0 < x.2^2 - x.1^2} ∪ {x | 0 < x.1^2 - x.2^2} ∪ {x | x.2^2 = x.1^2} = univ := by
    ext x; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy (x.2^2) (x.1^2) with h | h | h
    · left; right; linarith
    · right; exact h
    · left; left; linarith
  have t : std.real (univ : Set (ℝ × ℝ)) = 1 := by simp
  have e0' : std.real {x : ℝ × ℝ | x.2^2 = x.1^2} = 0 := by simp [measureReal_def, e0]
  have i1 := measureReal_union_le (μ := std) ({x : ℝ × ℝ | 0 < x.2^2 - x.1^2} ∪ {x | 0 < x.1^2 - x.2^2})
    {x | x.2^2 = x.1^2}
  rw [u, t, e0', measureReal_union (disjoint_left.2 fun x h1 h2 => by
    simp only [mem_ofPred_eq] at h1 h2; linarith) hA', e1] at i1
  have i2 : std.real ({x : ℝ × ℝ | 0 < x.2^2 - x.1^2} ∪ {x | 0 < x.1^2 - x.2^2}) ≤ 1 := measureReal_le_one
  rw [measureReal_union (disjoint_left.2 fun x h1 h2 => by
    simp only [mem_ofPred_eq] at h1 h2; linarith) hA', e1] at i2
  change 1 ≤ Q 0 + Q 0 + 0 at i1
  change Q 0 + Q 0 ≤ 1 at i2
  linarith

/-- The honest trader always wins with probability below one half. -/
theorem win_lt_half (hB : IsBM P B) {t T : ℝ} (ht : 0 < t) (hT : t < T) : win P B t T < 1/2 := by
  have T0 := ht.trans hT
  rw [win_eq (hB.at ht hT) ht hT, ← Q_zero]
  refine Q_anti (div_pos ?_ (Real.sqrt_pos.2 (div_pos ht T0)))
  have : Real.log (1 - t/T) < 0 := Real.log_neg (sub_pos.2 ((div_lt_one T0).2 hT))
    (by linarith [div_pos ht T0])
  linarith

/-- The answer stated for Mathlib's Brownian motion `W`. -/
theorem answer {W : NNReal → Ω → ℝ} (hW : IsBrownianReal W P) :
    let B := fun s : ℝ => W s.toNNReal
    (∀ f, 0 < f → f < 1 → ∀ T > 0, ∀ T' > 0, win P B (f*T) T = win P B (f*T') T') ∧
    (∀ t T T', 0 < t → t < T → T < T' → win P B t T < win P B t T') ∧
    (∀ s t T, 0 < s → s < t → t < T → win P B t T < win P B s T) ∧
    (∀ t T, 0 < t → t < T → win P B t T = Q (cut (t/T)) ∧ win P B t T < 1/2) := by
  have hB := IsBM.of_brownian hW.toIsPreBrownianReal
  exact ⟨fun f h0 h1 => no_optimal_horizon hB h0 h1,
    fun t T T' ht hT h => no_optimal_horizon_fixed_time hB ht hT h,
    fun s t T hs h hT => win_strictAnti hB hs h hT,
    fun t T ht hT => ⟨win_eq (hB.at ht hT) ht hT, win_lt_half hB ht hT⟩⟩

/-! ### A concrete example: all hypotheses proved, no Brownian motion assumed -/

/-- Values at `t` and at `T` built from two independent standard normal variables. -/
noncomputable def ex (t T : ℝ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  if s ≤ t then √t * x.1 else √t * x.1 + √(T-t) * x.2

lemma ex_isBMAt {t T : ℝ} (ht : 0 < t) (hT : t < T) : IsBMAt std (ex t T) t T := by
  have e1 : ex t T t = fun x : ℝ × ℝ => √t * x.1 := by ext x; simp [ex]
  have e2 : ex t T T = fun x : ℝ × ℝ => √t * x.1 + √(T-t) * x.2 := by
    ext x; simp [ex, not_le.2 hT]
  have e3 : (fun x => ex t T T x - ex t T t x) = fun x : ℝ × ℝ => √(T-t) * x.2 := by
    rw [e1, e2]; ext x; ring
  have g : ∀ v : ℝ, 0 < v → (gaussianReal 0 1).map (fun y => √v * y) = gaussianReal 0 v.toNNReal := by
    intro v hv
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, hv.le]
  have f1 : std.map Prod.fst = gaussianReal 0 1 := by unfold std; simp [Measure.map_fst_prod]
  have f2 : std.map Prod.snd = gaussianReal 0 1 := by unfold std; simp [Measure.map_snd_prod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact (by fun_prop : Measurable fun x : ℝ × ℝ => √t * x.1).aemeasurable
  · rw [e2]; exact (by fun_prop : Measurable fun x : ℝ × ℝ => √t * x.1 + √(T-t) * x.2).aemeasurable
  · rw [e1, ← g t ht, ← f1, Measure.map_map (by fun_prop) measurable_fst]; rfl
  · rw [e3, ← g (T-t) (sub_pos.2 hT), ← f2, Measure.map_map (by fun_prop) measurable_snd]; rfl
  · rw [e3, e1]
    exact indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (X := fun y => √t * y) (Y := fun y => √(T-t) * y) (by fun_prop) (by fun_prop)

/-- The answer in the example: with `t = f T` every horizon gives the same probability. -/
theorem ex_answer {f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    ∀ T > 0, win std (ex (f*T) T) (f*T) T = Q (cut f) := by
  intro T hT
  have l : f*T < T := by nlinarith
  rw [win_eq (ex_isBMAt (mul_pos h0 hT) l) (mul_pos h0 hT) l, mul_div_cancel_right₀ _ hT.ne']

end HonestInsider

#print axioms HonestInsider.win_eq
#print axioms HonestInsider.no_optimal_horizon
#print axioms HonestInsider.no_optimal_time
#print axioms HonestInsider.no_optimal_horizon_fixed_time
#print axioms HonestInsider.win_lt_half
#print axioms HonestInsider.answer
#print axioms HonestInsider.ex_answer
