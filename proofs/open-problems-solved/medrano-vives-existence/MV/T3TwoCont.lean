import MV.T2

/-!
Three rounds: when `N² < 4(1+e)` the last two rounds have one solution, and it moves
continuously with the first round.
-/

open Set Filter Topology

namespace MVT2

/-- The zero of a function that changes sign only there moves continuously. -/
lemma root_continuousAt {F : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {t₀ : ℝ}
    (hr : ∀ᶠ t in 𝓝 t₀, 0 < r t ∧ r t < 1)
    (hlo : ∀ᶠ t in 𝓝 t₀, ∀ y, 0 < y → y < r t → F t y < 0)
    (hhi : ∀ᶠ t in 𝓝 t₀, ∀ y, r t < y → y < 1 → 0 < F t y)
    (hc : ∀ y, 0 < y → y < 1 → ContinuousAt (fun t => F t y) t₀) : ContinuousAt r t₀ := by
  obtain ⟨h0, h1⟩ := hr.self_of_nhds
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨y, y1, y2⟩ := exists_between (max_lt ha h0)
    have y0 : 0 < y := (le_max_right _ _).trans_lt y1
    have hF := hlo.self_of_nhds y y0 y2
    filter_upwards [hr, hhi, (hc y y0 (y2.trans h1)).eventually_lt continuousAt_const hF]
      with t _ h3 h4
    by_contra hh
    have := h3 y ((not_lt.mp hh).trans_lt ((le_max_left _ _).trans_lt y1)) (y2.trans h1)
    linarith
  · intro b hb
    obtain ⟨y, y1, y2⟩ := exists_between (lt_min hb h1)
    have y0 : y < 1 := y2.trans_le (min_le_right _ _)
    have hF := hhi.self_of_nhds y y1 y0
    filter_upwards [hr, hlo, continuousAt_const.eventually_lt (hc y (h0.trans y1) y0) hF]
      with t _ h3 h4
    by_contra hh
    have := h3 y (h0.trans y1) ((y2.trans_le (min_le_left _ _)).trans_le (not_lt.mp hh))
    linarith

section
variable {N e : ℝ}

/-- The parameters of the problem after a first round `t`. -/
noncomputable def Nn (N t : ℝ) : ℝ := N*√(1-t)
noncomputable def En (e t : ℝ) : ℝ := e*(1-t)

lemma Nn_nonneg (hN : 0 ≤ N) (t : ℝ) : 0 ≤ Nn N t := by unfold Nn; positivity
lemma En_pos (he : 0 < e) {t : ℝ} (ht : t < 1) : 0 < En e t := mul_pos he (by linarith)
lemma Nn_sq {t : ℝ} (ht : t < 1) : (Nn N t)^2 = N^2*(1-t) := by
  unfold Nn; rw [mul_pow, Real.sq_sqrt (by linarith)]
lemma Nn_cont : Continuous (Nn N) := by unfold Nn; fun_prop
lemma En_cont : Continuous (En e) := by unfold En; fun_prop

lemma small_after (hD : N^2 ≤ 4*e) {t : ℝ} (ht : t < 1) :
    (Nn N t)^2 < 4*(1+En e t) := by
  rw [Nn_sq ht]; unfold En
  nlinarith [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ 1-t)]

lemma zz_par_cont (hN : 0 ≤ N) (he : 0 < e) {y t₀ : ℝ} (hy1 : y < 1) (ht : t₀ < 1) :
    ContinuousAt (fun t => zz (Nn N t) (En e t) y) t₀ := by
  have hev : ∀ᶠ t : ℝ in 𝓝 t₀, t < 1 := continuousAt_id.eventually_lt continuousAt_const ht
  refine root_continuousAt (F := fun t z => ff (Nn N t) (En e t) y z) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with t h
    have := zz_spec (Nn_nonneg hN t) (En_pos he h) hy1
    exact ⟨by linarith [this.1], this.2.1⟩
  · filter_upwards [hev] with t h z z0 hz
    obtain ⟨h1, h2, h3⟩ := zz_spec (Nn_nonneg hN t) (En_pos he h) hy1
    rcases lt_or_ge z (1/2) with a | a
    · exact ff_neg (Nn_nonneg hN t) (En_pos he h) hy1 z0 a
    · have := ff_strictMono (Nn_nonneg hN t) (En_pos he h) hy1 a hz h2.le
      linarith
  · filter_upwards [hev] with t h z hz z1
    obtain ⟨h1, h2, h3⟩ := zz_spec (Nn_nonneg hN t) (En_pos he h) hy1
    have := ff_strictMono (Nn_nonneg hN t) (En_pos he h) hy1 h1 hz z1.le
    linarith
  · intro z _ _
    have h1 := Nn_cont (N := N)
    have h2 := En_cont (e := e)
    unfold ff
    exact Continuous.continuousAt (by fun_prop)

lemma HH_par_cont (hN : 0 ≤ N) (he : 0 < e) {y t₀ : ℝ} (hy1 : y < 1) (ht : t₀ < 1) :
    ContinuousAt (fun t => HH (Nn N t) (En e t) y) t₀ := by
  have h := zz_par_cont hN he hy1 ht
  have hz : zz (Nn N t₀) (En e t₀) y ≠ 0 := by
    linarith [(zz_spec (Nn_nonneg hN t₀) (En_pos he ht) hy1).1]
  unfold HH
  exact ((continuousAt_const.mul ((continuousAt_const.sub h).pow 3)).div h hz).sqrt

/-- `c` of the second round is continuous in both variables. -/
lemma cc_par_cont (he : 0 < e) {r : ℝ → ℝ} {t₀ : ℝ} (ht : t₀ < 1) (hr : ContinuousAt r t₀)
    (h0 : 0 ≤ r t₀) : ContinuousAt (fun t => cc (Nn N t) (En e t) (r t)) t₀ := by
  have h1 := (Nn_cont (N := N)).continuousAt (x := t₀)
  have h2 := (En_cont (e := e)).continuousAt (x := t₀)
  have h3 : 1+En e t₀*r t₀ ≠ 0 := by
    have := mul_nonneg (En_pos he ht).le h0
    positivity
  unfold cc
  exact (h1.mul (hr.mul (continuousAt_const.sub hr)).sqrt).div
    (continuousAt_const.add (h2.mul hr)) h3

/-- `Phi` is positive before the point with `G = g` and negative after it. -/
lemma Phi_sign (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 < 4*(1+e)) {g x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (hd : 0 < 1+cc N e x-2*x) (hG : GG N e x = g) :
    (∀ y, 0 < y → y < x → 0 < Phi N e g y) ∧ (∀ y, x < y → y < 1 → Phi N e g y < 0) := by
  have form : ∀ y, 0 < y → y < 1 → 0 < 1+cc N e y-2*y →
      Phi N e g y = (g-GG N e y)*(1+cc N e y-2*y) := by
    intro y _ _ hy; unfold Phi GG; field_simp
  have hle : ∀ t, 0 < t → t < 1 → cc N e t ≤ 1 := fun t => cc_le_one hN he hD.le
  constructor
  · intro y y0 hy
    have hd' := dom_left hN he y0 hy.le hd
    rw [form y y0 (hy.trans hx1) hd']
    have := GG_lt' hN he y0 hy hx1 hd fun t ht => hle t (y0.trans_le ht.1) (ht.2.trans_lt hx1)
    exact mul_pos (by linarith) hd'
  · intro y hy y1
    have y0 := hx0.trans hy
    rcases lt_or_ge 0 (1+cc N e y-2*y) with hd' | hd'
    · rw [form y y0 y1 hd']
      have := GG_lt' hN he hx0 hy y1 hd' fun t ht => hle t (hx0.trans_le ht.1) (ht.2.trans_lt y1)
      exact mul_neg_of_neg_of_pos (by linarith) hd'
    · have hH := HH_pos hN he y0 y1
      have hs : 0 < 1-y := by linarith
      have hg : 0 < g := by
        rw [← hG]; unfold GG
        have := HH_pos hN he hx0 hx1
        have : 0 < 1-x := by linarith
        positivity
      have h1 : 0 < 2*(1-y)*HH N e y := by positivity
      have h2 := mul_nonpos_of_nonneg_of_nonpos hg.le hd'
      unfold Phi; linarith

open Classical in
/-- The point of the last two rounds after a first round `t`. -/
noncomputable def yy (N e γ t : ℝ) : ℝ :=
  if h : ∃ y, Pt (Nn N t) (En e t) γ y then h.choose else 1/2

lemma yy_spec (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {t : ℝ} (ht : t < 1) : Pt (Nn N t) (En e t) γ (yy N e γ t) := by
  have h := pt_below (Nn_nonneg hN t) (En_pos he ht) (small_after hD ht) hγ hγ1
  unfold yy; rw [dite_eq_left h]; exact h.choose_spec

lemma yy_sign (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {t : ℝ} (ht : t < 1) :
    (∀ y, 0 < y → y < yy N e γ t → 0 < Phi (Nn N t) (En e t) (γ/(1-γ)) y) ∧
    (∀ y, yy N e γ t < y → y < 1 → Phi (Nn N t) (En e t) (γ/(1-γ)) y < 0) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := (pt_iff hγ1).mp (yy_spec hN he hD hγ hγ1 ht)
  exact Phi_sign (Nn_nonneg hN t) (En_pos he ht) (small_after hD ht) h1 h2 h3 h5

lemma yy_cont (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {t₀ : ℝ} (ht : t₀ < 1) : ContinuousAt (yy N e γ) t₀ := by
  have hev : ∀ᶠ t : ℝ in 𝓝 t₀, t < 1 := continuousAt_id.eventually_lt continuousAt_const ht
  refine root_continuousAt (F := fun t y => -Phi (Nn N t) (En e t) (γ/(1-γ)) y) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with t h
    have := yy_spec hN he hD hγ hγ1 h
    exact ⟨this.1, this.2.1⟩
  · filter_upwards [hev] with t h y y0 hy
    linarith [(yy_sign hN he hD hγ hγ1 h).1 y y0 hy]
  · filter_upwards [hev] with t h y hy y1
    linarith [(yy_sign hN he hD hγ hγ1 h).2 y hy y1]
  · intro y y0 y1
    have h1 := HH_par_cont hN he y1 ht
    have h2 := cc_par_cont (N := N) he ht (continuousAt_const (y := y)) y0.le
    unfold Phi
    exact ((continuousAt_const.mul ((continuousAt_const.add h2).sub continuousAt_const)).sub
      (continuousAt_const.mul h1)).neg

/-- The residual of the first round. Its zeros in `(0, 1)` are equilibria. -/
noncomputable def Psi (N e γ t : ℝ) : ℝ :=
  (1-γ^2)*(√t*(1-t)*((1-cc (Nn N t) (En e t) (yy N e γ t))*√(1-yy N e γ t)))
    - γ*(√(yy N e γ t)*(1+cc N e t-2*t))

lemma Psi_cont (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {b : ℝ} (hb : b < 1) : ContinuousOn (Psi N e γ) (Icc 0 b) := by
  intro t ht
  have t1 := ht.2.trans_lt hb
  have h1 := yy_cont hN he hD hγ hγ1 t1
  have h0 := (yy_spec hN he hD hγ hγ1 t1).1
  have h2 := cc_par_cont (N := N) he t1 h1 h0.le
  have h3 : ContinuousWithinAt (cc N e) (Icc 0 b) t :=
    ((cc_contOn he).mono (Icc_subset_Icc le_rfl hb.le)) t ht
  have i : ContinuousWithinAt (fun t : ℝ => t) (Icc 0 b) t := continuousWithinAt_id
  unfold Psi
  exact (continuousWithinAt_const.mul ((i.sqrt.mul (continuousWithinAt_const.sub i)).mul
      ((continuousWithinAt_const.sub h2.continuousWithinAt).mul
        (continuousWithinAt_const.sub h1.continuousWithinAt).sqrt))).sub
    (continuousWithinAt_const.mul (h1.continuousWithinAt.sqrt.mul
      ((continuousWithinAt_const.add h3).sub (continuousWithinAt_const.mul i))))

lemma Psi_zero (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    Psi N e γ 0 < 0 := by
  have h := (yy_spec hN he hD hγ hγ1 (zero_lt_one (α := ℝ))).1
  have h' := Real.sqrt_pos.mpr h
  have hc : cc N e 0 = 0 := by unfold cc; simp
  unfold Psi
  rw [hc]; simp
  positivity

/-- At the end of the domain of the first round the residual is positive. -/
lemma Psi_end (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {E : ℝ} (hE0 : 0 < E) (hE1 : E < 1) (hE : 1+cc N e E-2*E = 0) : 0 < Psi N e γ E := by
  obtain ⟨h1, h2, -, h4, -⟩ := yy_spec hN he hD hγ hγ1 hE1
  have a1 : 0 < 1-E := by linarith
  have a2 : 0 < 1-yy N e γ E := by linarith
  have a3 : 0 < 1-cc (Nn N E) (En e E) (yy N e γ E) := by linarith
  have a4 : 0 < 1-γ^2 := by nlinarith
  unfold Psi; rw [hE]; simp only [mul_zero, sub_zero]
  positivity

/-- A zero of the residual lies in the domain. -/
lemma Psi_dom (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*e) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : Psi N e γ t = 0) : 0 < 1+cc N e t-2*t := by
  obtain ⟨h1, h2, -, h4, -⟩ := yy_spec hN he hD hγ hγ1 t1
  have a1 : 0 < 1-t := by linarith
  have a2 : 0 < 1-yy N e γ t := by linarith
  have a3 : 0 < 1-cc (Nn N t) (En e t) (yy N e γ t) := by linarith
  have a4 : 0 < 1-γ^2 := by nlinarith
  have a5 := Real.sqrt_pos.mpr h1
  have : 0 < γ*√(yy N e γ t)*(1+cc N e t-2*t) := by
    have e1 : γ*√(yy N e γ t)*(1+cc N e t-2*t) = (1-γ^2)*(√t*(1-t)*
      ((1-cc (Nn N t) (En e t) (yy N e γ t))*√(1-yy N e γ t))) := by unfold Psi at h; linarith
    rw [e1]; positivity
  exact (pos_iff_pos_of_mul_pos this).mp (by positivity)

end

end MVT2
