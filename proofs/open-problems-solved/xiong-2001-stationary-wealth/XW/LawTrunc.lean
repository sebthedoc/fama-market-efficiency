import XW.Calc

/-! STEPS45.md, Step C: the truncation lemma. -/

open Filter Topology MeasureTheory Set

noncomputable section

namespace XW

/-! ### The concave truncation -/

/-- `g_R' = 1` up to `R`, then falls to 0 at `R + 1`. -/
def cutD (R z : ℝ) : ℝ := Real.smoothTransition (R + 1 - z)

/-- `g_R`. -/
def cut (R z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, cutD R t

lemma cutD_contDiff (R : ℝ) : ContDiff ℝ 2 (cutD R) :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)

lemma cutD_nonneg (R z : ℝ) : 0 ≤ cutD R z := Real.smoothTransition.nonneg _
lemma cutD_le_one (R z : ℝ) : cutD R z ≤ 1 := Real.smoothTransition.le_one _
lemma cutD_one {R z : ℝ} (h : z ≤ R) : cutD R z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cutD_zero {R z : ℝ} (h : R + 1 ≤ z) : cutD R z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutD_anti (R : ℝ) : Antitone (cutD R) := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

lemma cut_deriv (R z : ℝ) : HasDerivAt (cut R) (cutD R z) z :=
  ((cutD_contDiff R).continuous.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma cut_contDiff (R : ℝ) : ContDiff ℝ 2 (cut R) := by
  have h : deriv (cut R) = cutD R := funext fun z => (cut_deriv R z).deriv
  have : ContDiff ℝ (1+1) (cut R) := contDiff_succ_iff_deriv.mpr
    ⟨fun z => (cut_deriv R z).differentiableAt, by simp,
      by rw [h]; exact (cutD_contDiff R).of_le (by norm_num)⟩
  simpa [one_add_one_eq_two] using this

lemma cut_const {R z : ℝ} (h : R + 1 ≤ z) : cut R z = cut R (R+1) := by
  have hc := (cutD_contDiff R).continuous
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (R+1)) (hc.intervalIntegrable (μ := volume) (R+1) z)
  have e0 : ∫ t in (R+1)..z, cutD R t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le h] at ht; exact cutD_zero ht.1
  unfold cut; linarith

/-! ### The generator on `g(Z)` -/

variable {P : Par} {X Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma Dy_comp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (Z p)) (hZ : DifferentiableAt ℝ Z p) :
    Dy (fun q => g (Z q)) p = g'*Dy Z p := by
  have := (hg.comp_hasFDerivAt p hZ.hasFDerivAt).fderiv
  unfold Dy; erw [this]; simp
lemma DW_comp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (Z p)) (hZ : DifferentiableAt ℝ Z p) :
    DW (fun q => g (Z q)) p = g'*DW Z p := by
  have := (hg.comp_hasFDerivAt p hZ.hasFDerivAt).fderiv
  unfold DW; erw [this]; simp

lemma gen_congr {f g : ℝ × ℝ → ℝ} (h : f =ᶠ[𝓝 p] g) : gen P X f p = gen P X g p := by
  have h1 : Dy f =ᶠ[𝓝 p] Dy g := by
    filter_upwards [h.eventuallyEq_nhds] with q hq using Dy_congr hq
  have h2 : DW f =ᶠ[𝓝 p] DW g := by
    filter_upwards [h.eventuallyEq_nhds] with q hq using DW_congr hq
  unfold gen
  rw [h1.eq_of_nhds, h2.eq_of_nhds, Dy_congr h1, DW_congr h1, DW_congr h2]

/-- `L g(Z) = g'(Z) L Z + g''(Z) |v(Z)|²/2`. -/
lemma gen_comp {g g' : ℝ → ℝ} {g'' : ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : HasDerivAt g' g'' (Z p)) (hZ : C2 Z p) :
    gen P X (fun q => g (Z q)) p = g' (Z p)*gen P X Z p
      + g''*((vD P X Z p)^2 + (vy P X Z p)^2)/2 := by
  have e1 : Dy (fun q => g (Z q)) =ᶠ[𝓝 p] fun q => g' (Z q)*Dy Z q := by
    filter_upwards [hZ.ev] with q hq using Dy_comp (hg _) hq
  have e2 : DW (fun q => g (Z q)) =ᶠ[𝓝 p] fun q => g' (Z q)*DW Z q := by
    filter_upwards [hZ.ev] with q hq using DW_comp (hg _) hq
  have d : DifferentiableAt ℝ (fun q => g' (Z q)) p :=
    (hg'.comp_hasFDerivAt p hZ.diff.hasFDerivAt).differentiableAt
  unfold gen
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_mul d hZ.dy, DW_mul d hZ.dy, DW_mul d hZ.dw, Dy_comp hg' hZ.diff, DW_comp hg' hZ.diff]
  unfold vD vy
  ring

/-- Truncation lowers the generator. -/
lemma gen_cut_le (R : ℝ) (hZ : C2 Z p) :
    gen P X (fun q => cut R (Z q)) p ≤ cutD R (Z p)*gen P X Z p := by
  have hd := ((cutD_contDiff R).differentiable (by norm_num) (Z p)).hasDerivAt
  rw [gen_comp (cut_deriv R) hd hZ]
  have := mul_nonneg (neg_nonneg.mpr ((cutD_anti R).deriv_nonpos (x := Z p)))
    (add_nonneg (sq_nonneg (vD P X Z p)) (sq_nonneg (vy P X Z p)))
  linarith

/-! ### Continuity of `L f` -/

lemma contAt_Dy {f : ℝ × ℝ → ℝ} (h : ContDiffAt ℝ 1 f p) : ContinuousAt (Dy f) p :=
  ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
lemma contAt_DW {f : ℝ × ℝ → ℝ} (h : ContDiffAt ℝ 1 f p) : ContinuousAt (DW f) p :=
  ((h.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt

lemma gen_contAt {f : ℝ × ℝ → ℝ} (hp : p ∈ pos) (hX : C2 X p) (hf : C2 f p)
    (ha : 1 - P.k*X p*DW X p ≠ 0) : ContinuousAt (gen P X f) p := by
  have hW : p.2 ≠ 0 := ne_of_gt hp
  have c0 := hX.continuousAt
  have c1 := contAt_Dy (hX.of_le (by norm_num))
  have c2 := contAt_DW (hX.of_le (by norm_num))
  have f1 := contAt_Dy (hf.of_le (by norm_num))
  have f2 := contAt_DW (hf.of_le (by norm_num))
  have dy1 : ContDiffAt ℝ 1 (Dy f) p := hf.fderiv1.clm_apply contDiffAt_const
  have dw1 : ContDiffAt ℝ 1 (DW f) p := hf.fderiv1.clm_apply contDiffAt_const
  have f11 := contAt_Dy dy1
  have f12 := contAt_DW dy1
  have f22 := contAt_DW dw1
  have p1 : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuousAt_fst
  have p2 : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuousAt_snd
  have am : ContinuousAt (amp P X) p :=
    continuousAt_const.div (continuousAt_const.sub ((continuousAt_const.mul c0).mul c2)) ha
  have hD : ContinuousAt (sD P X) p := continuousAt_const.mul am
  have hy : ContinuousAt (sy P X) p :=
    ((continuousAt_const.mul (continuousAt_const.sub c1)).mul am).neg
  have sh : ContinuousAt (sharpe2 P X) p :=
    ((c0.div p2 hW).pow 2).mul ((hD.pow 2).add (hy.pow 2))
  exact ((((((continuousAt_const.mul p1).neg.mul f1).add
    ((p2.mul (continuousAt_const.add sh)).mul f2)).add (continuousAt_const.mul f11)).add
    (((((c0.mul hD).pow 2).add ((c0.mul hy).pow 2)).div_const 2).mul f22)).add
    ((continuousAt_const.mul (c0.mul hy)).mul f12))

/-! ### The lemma -/

/-- What a stationary law is used for. -/
structure Invariant (P : Par) (X : ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  positive : ∀ᵐ p ∂μ, p ∈ pos
  invariant : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ pos →
    ∫ p, gen P X f p ∂μ = 0

variable {μ : Measure (ℝ × ℝ)}

lemma aesm_of_pos (hμ : ∀ᵐ p ∂μ, p ∈ pos) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f pos) :
    AEStronglyMeasurable f μ := by
  have := hf.aestronglyMeasurable (μ := μ) pos_open.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at this

/-- `L f` is integrable for a test function, so the condition in `Invariant` is not void. -/
lemma gen_integrable [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, p ∈ pos) (hX : ∀ p ∈ pos, C2 X p)
    (ha : ∀ p ∈ pos, 1 - P.k*X p*DW X p ≠ 0) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ pos) : Integrable (gen P X f) μ := by
  have cont : ContinuousOn (gen P X f) pos := fun p hp =>
    (gen_contAt hp (hX p hp) hf.contDiffAt (ha p hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn (cont.mono hs)
  refine Integrable.of_bound (aesm_of_pos hμ cont) (max C 0) (Eventually.of_forall fun p => ?_)
  by_cases h : p ∈ tsupport f
  · exact (hC p h).trans (le_max_left _ _)
  · have : f =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
    rw [gen_congr this, gen_const]; simp

/-- **Lemma T.** `Z` tends to infinity at the edge of `W > 0`, and `L Z ≤ F` with `F` bounded: then
`∫ F ≥ 0`. -/
theorem trunc (I : Invariant P X μ) (hX : ∀ p ∈ pos, C2 X p)
    (ha : ∀ p ∈ pos, 1 - P.k*X p*DW X p ≠ 0) (hZ : ∀ p ∈ pos, C2 Z p)
    (hprop : ∀ M : ℝ, ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ pos ∧ ∀ p ∈ pos, Z p ≤ M → p ∈ K)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F pos) {B : ℝ} (hB : ∀ p ∈ pos, |F p| ≤ B)
    (hLZ : ∀ p ∈ pos, gen P X Z p ≤ F p) : 0 ≤ ∫ p, F p ∂μ := by
  have := I.prob
  have hZc : ContinuousOn Z pos := fun p hp => (hZ p hp).continuousAt.continuousWithinAt
  have hB0 : ∀ᵐ p ∂μ, 0 ≤ B := I.positive.mono fun p hp => (abs_nonneg _).trans (hB p hp)
  have mG : ∀ n : ℕ, AEStronglyMeasurable (fun p => cutD n (Z p)*F p) μ := fun n =>
    aesm_of_pos I.positive (((cutD_contDiff n).continuous.comp_continuousOn hZc).mul hF)
  have bG : ∀ n : ℕ, ∀ᵐ p ∂μ, ‖cutD n (Z p)*F p‖ ≤ B := fun n => by
    filter_upwards [I.positive] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cutD_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutD_le_one _ _)).trans (hB p hp)
  have step : ∀ n : ℕ, 0 ≤ ∫ p, cutD n (Z p)*F p ∂μ := by
    intro n
    obtain ⟨K, hK, hKpos, hKZ⟩ := hprop (n+1)
    classical
    let f : ℝ × ℝ → ℝ := fun p => if p ∈ pos then cut n (Z p) - cut n (n+1) else 0
    have off : ∀ p, p ∉ K → f p = 0 := by
      intro p hp
      by_cases h : p ∈ pos
      · have : (n:ℝ)+1 ≤ Z p := by
          by_contra hc; exact hp (hKZ p h (not_le.mp hc).le)
        simp only [f, ite_eq_left h, cut_const this, sub_self]
      · simp only [f, ite_eq_right h]
    have on : ∀ p ∈ pos, f =ᶠ[𝓝 p] fun q => cut n (Z q) + (-cut n (n+1)) := by
      intro p hp
      filter_upwards [pos_nhds hp] with q hq
      simp only [f, ite_eq_left hq]; ring
    have hsupp : tsupport f ⊆ K := closure_minimal
      (fun p hp => by by_contra h; exact hp (off p h)) hK.isClosed
    have cC : ∀ p ∈ pos, C2 (fun q => cut n (Z q)) p := fun p hp =>
      (cut_contDiff n).contDiffAt.comp p (hZ p hp)
    have hf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun p => by
      by_cases h : p ∈ K
      · exact ((cC p (hKpos h)).add contDiffAt_const).congr_of_eventuallyEq (on p (hKpos h))
      · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with q hq using off q hq
    have hcs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hsupp
    have hsp := hsupp.trans hKpos
    rw [← I.invariant f hf hcs hsp]
    refine integral_mono_ae (gen_integrable I.positive hX ha hf hcs hsp)
      (Integrable.of_bound (mG n) B (bG n)) ?_
    filter_upwards [I.positive] with p hp
    rw [gen_congr (on p hp), gen_add P X (cC p hp) contDiffAt_const, gen_const, add_zero]
    exact (gen_cut_le n (hZ p hp)).trans
      (mul_le_mul_of_nonneg_left (hLZ p hp) (cutD_nonneg _ _))
  have lim : Tendsto (fun n : ℕ => ∫ p, cutD n (Z p)*F p ∂μ) atTop (𝓝 (∫ p, F p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) mG (integrable_const B) bG ?_
    refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Z p)] with n hn
    rw [cutD_one hn, one_mul]
  exact ge_of_tendsto' lim step

end XW
#print axioms XW.trunc
