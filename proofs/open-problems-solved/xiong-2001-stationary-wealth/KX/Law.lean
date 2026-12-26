import KX.Gen

/-!
Step 5, for the general generator: if `Φ ≥ 0` and `|η|²/2 + L Φ ≤ C`, then a stationary law of
positive wealth forces `δ = ρ - r ≤ C`.
-/

open Filter Topology MeasureTheory Set XW

noncomputable section

namespace KX

namespace Gen
variable {G : Gen} {Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- `L g(Z) = g'(Z) L Z + g''(Z) |loadings of Z|²/2`. -/
lemma L_comp {g g' : ℝ → ℝ} {g'' : ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : HasDerivAt g' g'' (Z p)) (hZ : C2 Z p) :
    G.L (fun q => g (Z q)) p = g' (Z p)*G.L Z p + g''*G.vsq Z p/2 := by
  have e1 : Dy (fun q => g (Z q)) =ᶠ[𝓝 p] fun q => g' (Z q)*Dy Z q := by
    filter_upwards [hZ.ev] with q hq using Dy_comp (hg _) hq
  have e2 : DW (fun q => g (Z q)) =ᶠ[𝓝 p] fun q => g' (Z q)*DW Z q := by
    filter_upwards [hZ.ev] with q hq using DW_comp (hg _) hq
  have d : DifferentiableAt ℝ (fun q => g' (Z q)) p :=
    (hg'.comp_hasFDerivAt p hZ.diff.hasFDerivAt).differentiableAt
  unfold L
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_mul d hZ.dy, DW_mul d hZ.dy, DW_mul d hZ.dw, Dy_comp hg' hZ.diff, DW_comp hg' hZ.diff]
  unfold vsq v1 v2 v3 sq
  ring

lemma L_cut_le (R : ℝ) (hZ : C2 Z p) :
    G.L (fun q => cut R (Z q)) p ≤ cutD R (Z p)*G.L Z p := by
  have hd := ((cutD_contDiff R).differentiable (by norm_num) (Z p)).hasDerivAt
  rw [L_comp (cut_deriv R) hd hZ]
  have := mul_nonneg (neg_nonneg.mpr ((cutD_anti R).deriv_nonpos (x := Z p)))
    (vsq_nonneg (G := G) (f := Z) (p := p))
  linarith

/-- The Sharpe vector is continuous for `W > 0`. -/
structure Cont (G : Gen) : Prop where
  c1 : ContinuousOn G.η1 pos
  c2 : ContinuousOn G.η2 pos
  c3 : ContinuousOn G.η3 pos

lemma L_contAt {f : ℝ × ℝ → ℝ} (hp : p ∈ pos) (hG : G.Cont) (hf : C2 f p) :
    ContinuousAt (G.L f) p := by
  have e1 := hG.c1.continuousAt (pos_nhds hp)
  have e2 := hG.c2.continuousAt (pos_nhds hp)
  have e3 := hG.c3.continuousAt (pos_nhds hp)
  have f1 := contAt_Dy (hf.of_le (by norm_num))
  have f2 := contAt_DW (hf.of_le (by norm_num))
  have dy1 : ContDiffAt ℝ 1 (Dy f) p := hf.fderiv1.clm_apply contDiffAt_const
  have dw1 : ContDiffAt ℝ 1 (DW f) p := hf.fderiv1.clm_apply contDiffAt_const
  have f11 := contAt_Dy dy1
  have f12 := contAt_DW dy1
  have f22 := contAt_DW dw1
  have p1 : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuousAt_fst
  have p2 : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuousAt_snd
  have s : ContinuousAt G.sq p := ((e1.pow 2).add (e2.pow 2)).add (e3.pow 2)
  exact (((((continuousAt_const.mul (p1.sub continuousAt_const)).neg.mul f1).add
    ((p2.mul (s.sub continuousAt_const)).mul f2)).add (continuousAt_const.mul f11)).add
    ((((p2.pow 2).mul s).div_const 2).mul f22)).add ((continuousAt_const.mul (p2.mul e3)).mul f12)

/-- What a stationary law is used for. -/
structure Invariant (G : Gen) (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  positive : ∀ᵐ p ∂μ, p ∈ pos
  invariant : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ pos →
    ∫ p, G.L f p ∂μ = 0

variable {μ : Measure (ℝ × ℝ)}

lemma L_integrable [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, p ∈ pos) (hG : G.Cont) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ pos) :
    Integrable (G.L f) μ := by
  have cont : ContinuousOn (G.L f) pos := fun p hp =>
    (L_contAt hp hG hf.contDiffAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn (cont.mono hs)
  refine Integrable.of_bound (aesm_of_pos hμ cont) (max C 0) (Eventually.of_forall fun p => ?_)
  by_cases h : p ∈ tsupport f
  · exact (hC p h).trans (le_max_left _ _)
  · have : f =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
    rw [L_congr this, L_const]; simp

/-- **Lemma T**, general form. -/
theorem trunc (I : G.Invariant μ) (hG : G.Cont) (hZ : ∀ p ∈ pos, C2 Z p)
    (hprop : ∀ M : ℝ, ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ pos ∧ ∀ p ∈ pos, Z p ≤ M → p ∈ K)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F pos) {B : ℝ} (hB : ∀ p ∈ pos, |F p| ≤ B)
    (hLZ : ∀ p ∈ pos, G.L Z p ≤ F p) : 0 ≤ ∫ p, F p ∂μ := by
  have := I.prob
  have hZc : ContinuousOn Z pos := fun p hp => (hZ p hp).continuousAt.continuousWithinAt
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
    refine integral_mono_ae (L_integrable I.positive hG hf hcs hsp)
      (Integrable.of_bound (mG n) B (bG n)) ?_
    filter_upwards [I.positive] with p hp
    rw [L_congr (on p hp), L_add (cC p hp) contDiffAt_const, L_const, add_zero]
    exact (L_cut_le n (hZ p hp)).trans
      (mul_le_mul_of_nonneg_left (hLZ p hp) (cutD_nonneg _ _))
  have lim : Tendsto (fun n : ℕ => ∫ p, cutD n (Z p)*F p ∂μ) atTop (𝓝 (∫ p, F p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) mG (integrable_const B) bG ?_
    refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Z p)] with n hn
    rw [cutD_one hn, one_mul]
  exact ge_of_tendsto' lim step

/-! ### Functions of `W`, and polynomials in `θ - m` -/

lemma L_logs (hp : p ∈ pos) (hδ : 0 ≤ G.δ) :
    G.L (fun q => 2*Real.log (1+q.2) - Real.log q.2) p ≤ G.sq p/2 + G.δ := by
  have hW : 0 < p.2 := hp
  have g := L_snd (G := G) (p := p) (h := fun w => 2*Real.log (1+w) - Real.log w)
    (h' := fun w => 2*(1/(1+w)) - 1/w) (h'' := 2*(-1/(1+p.2)^2) - (-1/p.2^2)) (by
      filter_upwards [lt_mem_nhds hW] with w hw
      have h1 : HasDerivAt (fun w : ℝ => 1+w) 1 w := (hasDerivAt_id w).const_add 1
      exact (((h1.log (by positivity)).const_mul 2).sub ((hasDerivAt_id w).log hw.ne')).congr_deriv
        (by simp))
    (by
      have h1 : HasDerivAt (fun w : ℝ => 1+w) 1 p.2 := (hasDerivAt_id p.2).const_add 1
      have a := (h1.fun_inv (by positivity)).const_mul 2
      have b := hasDerivAt_inv hW.ne'
      simp only [one_div]
      refine (a.sub b).congr_deriv ?_
      ring)
  rw [g]
  have h0 : 0 ≤ G.sq p := sq_nonneg'
  generalize G.sq p = θ at h0 ⊢
  generalize p.2 = w at hW ⊢
  have e : w*(θ-G.δ)*(2*(1/(1+w)) - 1/w) + w^2*θ/2*(2*(-1/(1+w)^2) - (-1/w^2))
      = θ/2 + G.δ - θ*(1/(1+w))^2 - 2*G.δ*(w/(1+w)) := by field_simp; ring
  rw [e]
  have a1 : 0 ≤ θ*(1/(1+w))^2 := by positivity
  have a2 : 0 ≤ 2*G.δ*(w/(1+w)) := by positivity
  linarith

lemma L_logd {d : ℝ} (hd : 0 < d) (hp : p ∈ pos) :
    G.L (fun q => Real.log (q.2+d)) p ≤ G.sq p/2 - G.δ*(p.2/(p.2+d)) := by
  have hW : 0 < p.2 := hp
  have g := L_snd (G := G) (p := p) (h := fun w => Real.log (w+d))
    (h' := fun w => 1/(w+d)) (h'' := -1/(p.2+d)^2) (by
      filter_upwards [lt_mem_nhds hW] with w hw
      exact ((hasDerivAt_id w).add_const d).log (by simp; positivity))
    (by
      simp only [one_div]
      exact ((hasDerivAt_id p.2).add_const d).fun_inv (by simp; positivity))
  rw [g]
  have h0 : 0 ≤ G.sq p := sq_nonneg'
  generalize G.sq p = θ at h0 ⊢
  generalize p.2 = w at hW ⊢
  have e : w*(θ-G.δ)*(1/(w+d)) + w^2*θ/2*(-1/(w+d)^2)
      = θ/2 - G.δ*(w/(w+d)) - θ/2*(d/(w+d))^2 := by field_simp; ring
  rw [e]
  have : 0 ≤ θ/2*(d/(w+d))^2 := by positivity
  linarith

lemma L_poly (a b c : ℝ) : G.L (fun q => a*(q.1-G.m)^4 + b*(q.1-G.m)^2 + c) p =
    -(G.lam*(p.1-G.m))*(4*a*(p.1-G.m)^3 + 2*b*(p.1-G.m))
      + G.σ^2/2*(12*a*(p.1-G.m)^2 + 2*b) := by
  refine L_fst (h := fun y => a*(y-G.m)^4 + b*(y-G.m)^2 + c)
    (h' := fun y => 4*a*(y-G.m)^3 + 2*b*(y-G.m)) (h'' := fun y => 12*a*(y-G.m)^2 + 2*b)
    (fun y => ?_) (fun y => ?_)
  · have h := (hasDerivAt_id y).sub_const G.m
    have := (((h.pow 4).const_mul a).add ((h.pow 2).const_mul b)).add_const c
    refine this.congr_deriv ?_; simp; ring
  · have h := (hasDerivAt_id y).sub_const G.m
    have := ((h.pow 3).const_mul (4*a)).add (h.const_mul (2*b))
    refine this.congr_deriv ?_; simp; ring

lemma C2_poly (n a b c : ℝ) : C2 (fun q : ℝ × ℝ => a*(q.1-n)^4 + b*(q.1-n)^2 + c) p := by
  unfold C2; fun_prop

lemma C2_logs (hp : p ∈ pos) : C2 (fun q : ℝ × ℝ => 2*Real.log (1+q.2) - Real.log q.2) p := by
  have hW : 0 < p.2 := hp
  exact (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_snd).log (by positivity))).sub
    (contDiffAt_snd.log hW.ne')

lemma C2_logd {d : ℝ} (hd : 0 < d) (hp : p ∈ pos) :
    C2 (fun q : ℝ × ℝ => Real.log (q.2+d)) p := by
  have hW : 0 < p.2 := hp
  exact (contDiffAt_snd.add contDiffAt_const).log (by positivity)

/-! ### The law -/

/-- What is needed of `Φ`. -/
structure Lyap (G : Gen) (Φ : ℝ × ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ∀ p ∈ pos, C2 Φ p
  nonneg : ∀ p ∈ pos, 0 ≤ Φ p
  ineq : ∀ p ∈ pos, G.sq p/2 + G.L Φ p ≤ C

/-- `Z = ε (2 log(1+W) - log W + Φ + (θ-m)²) + Φ + log(W+d)`. -/
def ZZ (G : Gen) (Φ : ℝ × ℝ → ℝ) (ε d : ℝ) (q : ℝ × ℝ) : ℝ :=
  ε*((2*Real.log (1+q.2) - Real.log q.2) + (Φ q + (0*(q.1-G.m)^4 + 1*(q.1-G.m)^2 + 0)))
    + (Φ q + Real.log (q.2+d))

variable {Φ : ℝ × ℝ → ℝ} {C : ℝ}

lemma C2_ZZ (Y : G.Lyap Φ C) {ε d : ℝ} (hd : 0 < d) (hp : p ∈ pos) : C2 (G.ZZ Φ ε d) p :=
  (contDiffAt_const.mul ((C2_logs hp).add ((Y.smooth p hp).add (C2_poly _ _ _ _)))).add
    ((Y.smooth p hp).add (C2_logd hd hp))

lemma L_ZZ_le (hl : 0 ≤ G.lam) (hδ : 0 ≤ G.δ) (Y : G.Lyap Φ C) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (hp : p ∈ pos) :
    G.L (G.ZZ Φ ε d) p ≤ (ε*(G.δ + C + G.σ^2) + C) - G.δ*(p.2/(p.2+d)) := by
  have h1 := C2_logs hp
  have h2 := Y.smooth p hp
  have h3 : C2 (fun q : ℝ × ℝ => 0*(q.1-G.m)^4 + 1*(q.1-G.m)^2 + 0) p := C2_poly _ _ _ _
  have h4 := C2_logd hd hp
  have e : G.L (G.ZZ Φ ε d) p = _ :=
    L_add (contDiffAt_const.mul (h1.add (h2.add h3))) (h2.add h4)
  rw [e, L_cmul ε (h1.add (h2.add h3)), L_add h1 (h2.add h3), L_add h2 h3, L_add h2 h4, L_poly]
  have a1 := L_logs hp hδ
  have a2 := L_logd (G := G) hd hp
  have a3 := Y.ineq p hp
  have a4 : 0 ≤ G.lam*(p.1-G.m)^2 := by positivity
  have a5 := mul_le_mul_of_nonneg_left (show G.L (fun q => 2*Real.log (1+q.2) - Real.log q.2) p
    + (G.L Φ p + (-(G.lam*(p.1-G.m))*(4*0*(p.1-G.m)^3 + 2*1*(p.1-G.m))
      + G.σ^2/2*(12*0*(p.1-G.m)^2 + 2*1))) ≤ G.δ + C + G.σ^2 by linarith) hε.le
  linarith

lemma ZZ_proper (Y : G.Lyap Φ C) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (M : ℝ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ pos ∧ ∀ p ∈ pos, G.ZZ Φ ε d p ≤ M → p ∈ K := by
  obtain ⟨m, hm⟩ : ∃ m, m = (M - Real.log d)/ε := ⟨_, rfl⟩
  refine ⟨Icc (G.m-(m+1)) (G.m+(m+1)) ×ˢ Icc (Real.exp (-m)) (Real.exp m),
    isCompact_Icc.prod isCompact_Icc, fun p hp => (Real.exp_pos _).trans_le hp.2.1,
    fun p hp hM => ?_⟩
  have hW : 0 < p.2 := hp
  have b1 := Y.nonneg p hp
  have b2 : Real.log d ≤ Real.log (p.2+d) := Real.log_le_log hd (by linarith)
  have b3 : 0 ≤ Real.log (1+p.2) := Real.log_nonneg (by linarith)
  have b4 : Real.log p.2 ≤ Real.log (1+p.2) := Real.log_le_log hW (by linarith)
  have b5 := mul_nonneg hε.le b1
  have b6 : (2*Real.log (1+p.2) - Real.log p.2) + (p.1-G.m)^2 ≤ m := by
    rw [hm, le_div_iff₀ hε]
    unfold ZZ at hM
    linarith
  have y2 := sq_nonneg (p.1-G.m)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [sq_nonneg (p.1-G.m+1)]
  · nlinarith [sq_nonneg (p.1-G.m-1)]
  · exact (Real.le_log_iff_exp_le hW).mp (by linarith)
  · exact (Real.log_le_iff_le_exp hW).mp (by linarith)

/-- **Step 5.** A stationary law of positive wealth gives `ρ - r ≤ C`. -/
theorem bound (hl : 0 ≤ G.lam) (hδ : 0 ≤ G.δ) (hG : G.Cont) (Y : G.Lyap Φ C)
    (I : G.Invariant μ) : G.δ ≤ C := by
  have := I.prob
  have cx : ∀ d : ℝ, 0 < d → ContinuousOn (fun p : ℝ × ℝ => p.2/(p.2+d)) pos := fun d hd =>
    continuousOn_snd.div (continuousOn_snd.add continuousOn_const) fun p hp => by
      have : 0 < p.2 := hp
      exact (by linarith : 0 < p.2+d).ne'
  have bx : ∀ d : ℝ, 0 < d → ∀ p ∈ pos, 0 ≤ p.2/(p.2+d) ∧ p.2/(p.2+d) ≤ 1 := fun d hd p hp => by
    have : 0 < p.2 := hp
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have nx : ∀ d : ℝ, 0 < d → ∀ᵐ p ∂μ, ‖p.2/(p.2+d)‖ ≤ 1 := fun d hd => by
    filter_upwards [I.positive] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (bx d hd p hp).1]; exact (bx d hd p hp).2
  have ix : ∀ d : ℝ, 0 < d → Integrable (fun p : ℝ × ℝ => p.2/(p.2+d)) μ := fun d hd =>
    Integrable.of_bound (aesm_of_pos I.positive (cx d hd)) 1 (nx d hd)
  have main : ∀ d : ℝ, 0 < d → G.δ*∫ p, p.2/(p.2+d) ∂μ ≤ C := by
    intro d hd
    have key : ∀ ε : ℝ, 0 < ε → G.δ*∫ p, p.2/(p.2+d) ∂μ ≤ C + ε*(G.δ + C + G.σ^2) := by
      intro ε hε
      set A := ε*(G.δ + C + G.σ^2) + C with hA
      have t := trunc I hG (fun p hp => C2_ZZ (ε := ε) Y hd hp) (ZZ_proper Y hε hd)
        (F := fun p => A - G.δ*(p.2/(p.2+d)))
        (continuousOn_const.sub (continuousOn_const.mul (cx d hd)))
        (B := |A| + G.δ) (fun p hp => by
          have h1 := mul_nonneg hδ (bx d hd p hp).1
          have h2 := mul_le_mul_of_nonneg_left (bx d hd p hp).2 hδ
          rw [abs_le]
          constructor <;> linarith [neg_abs_le A, le_abs_self A])
        (fun p hp => L_ZZ_le hl hδ Y hε hd hp)
      rw [integral_sub (integrable_const _) ((ix d hd).const_mul _), integral_const_mul,
        integral_const] at t
      simp at t
      linarith
    have lim : Tendsto (fun ε : ℝ => C + ε*(G.δ + C + G.σ^2)) (𝓝[>] 0) (𝓝 C) := by
      have : Continuous fun ε : ℝ => C + ε*(G.δ + C + G.σ^2) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  have hdn : ∀ n : ℕ, (0:ℝ) < 1/((n:ℝ)+1) := fun n => by positivity
  have lim : Tendsto (fun n : ℕ => ∫ p, p.2/(p.2+1/((n:ℝ)+1)) ∂μ) atTop (𝓝 (∫ _, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => aesm_of_pos I.positive (cx _ (hdn n))) (integrable_const _)
      (fun n => nx _ (hdn n)) ?_
    filter_upwards [I.positive] with p hp
    have hW : 0 < p.2 := hp
    have h := (tendsto_const_nhds (x := p.2)).div
      ((tendsto_const_nhds (x := p.2)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (by rw [add_zero]; exact hW.ne')
    rwa [add_zero, div_self hW.ne'] at h
  have l2 := lim.const_mul G.δ
  have e1 : ∫ _, (1:ℝ) ∂μ = 1 := by simp
  rw [e1, mul_one] at l2
  exact le_of_tendsto' l2 fun n => main _ (hdn n)

end Gen
end KX
#print axioms KX.Gen.bound
