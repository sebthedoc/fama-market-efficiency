import KV.Unique2
import KV.FPrime

/-!
# Uniqueness, part 3: the maximum principle, and the theorem

UNIQUE.md, Sections 4.3 and 5.
-/

open Set Filter Topology

noncomputable section

namespace KV

/-- A function with limit 0 at both ends that cannot have a positive maximum is `≤ 0`. -/
lemma le_zero_of_ends {D D1 : ℝ → ℝ} (dD : ∀ y, HasDerivAt D (D1 y) y)
    (hb : Tendsto D atBot (𝓝 0)) (ht : Tendsto D atTop (𝓝 0))
    (hcr : ∀ y, 0 < D y → D1 y = 0 → ∃ c, 0 < c ∧ HasDerivAt D1 c y) (y : ℝ) : D y ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, ha1, ha2⟩ := ((hb.eventually (gt_mem_nhds hc)).and (eventually_lt_atBot y)).exists
  obtain ⟨b, hb1, hb2⟩ := ((ht.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop y)).exists
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, ha2.le, hb2.le⟩
    (fun y _ => (dD y).continuousAt.continuousWithinAt : ContinuousOn D (Icc a b))
  have h1 : D y ≤ D m := hmax ⟨ha2.le, hb2.le⟩
  have ham : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
  have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hl := hmax.isLocalMax (Icc_mem_nhds ham hmb)
  have h0 := hl.hasDerivAt_eq_zero (dD m)
  obtain ⟨c, hc', h2⟩ := hcr m (by linarith) h0
  exact not_isLocalMax (Eventually.of_forall dD) h0 h2 hc' hl

namespace US
variable {p : Params} {w v a X P P1 w' v' a' X' P' P1' : ℝ → ℝ}

lemma X_le (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') (y : ℝ) : X y ≤ X' y := by
  have hr := p.r_pos; have hS := p.S_pos
  have hb : Tendsto (fun y => X y - X' y) atBot (𝓝 0) := by
    have := h.Z_bot.sub h'.Z_bot
    rw [sub_zero] at this
    exact this.congr fun y => by ring
  have ht : Tendsto (fun y => X y - X' y) atTop (𝓝 0) := by
    have := h.Z_top.sub h'.Z_top
    rw [sub_self] at this
    exact this.congr fun y => by ring
  have := le_zero_of_ends (D := fun y => X y - X' y) (fun y => (h.dX y).sub (h'.dX y)) hb ht (fun y hy h0 => by
    refine ⟨_, ?_, (h.dP y).neg.sub (h'.dP y).neg⟩
    have hP : P' y = P y := by linarith
    have e1 := h.eqX y
    have e2 := h'.eqX y
    rw [hP] at e2
    have hB : 0 < p.S / (2 * P y ^ 2) := by have := h.P_pos y; positivity
    have h3 : p.S / (2 * P y ^ 2) * (-P1 y - -P1' y) = p.r * (X y - X' y) := by
      linear_combination e1 - e2
    exact (mul_pos_iff_of_pos_left hB).mp (by rw [h3]; exact mul_pos hr hy)) y
  linarith

/-- 4.3: `X` is unique, and so is `P`. -/
theorem X_eq (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') : X = X' ∧ P = P' := by
  have e : X = X' := funext fun y => le_antisymm (X_le h h' y) (X_le h' h y)
  refine ⟨e, funext fun y => ?_⟩
  have h1 := h.dX y
  rw [e] at h1
  linarith [h1.unique (h'.dX y)]

/-- The first half of Section 5: the limit of `w - w'` at `-∞` is not positive. -/
lemma lim_le (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') {c : ℝ}
    (hc : Tendsto (fun y => w y - w' y) atBot (𝓝 c)) : c ≤ 0 := by
  have hr := p.r_pos; have hS := p.S_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  obtain ⟨-, eP⟩ := X_eq h h'
  by_contra hc0
  push Not at hc0
  set d := p.ρ - p.r with hdd
  set m := min d 1 with hm
  have hm0 : 0 < m := lt_min hd one_pos
  -- `b ≤ m` far left
  have hbs : ∀ᶠ y in atBot, p.S / (2 * P y ^ 2) ≤ m := by
    have hδ : 0 < min 1 (p.S / 2 * m) := lt_min one_pos (by positivity)
    filter_upwards [h.sigma_bot hδ] with y hy
    have hP := h.P_pos y
    have h1 := hy.trans_le (min_le_left _ _)
    have h2 := hy.trans_le (min_le_right _ _)
    have h3 := h.s_pos y
    have e : p.S / (2 * P y ^ 2) = 2 / p.S * (p.S / (2 * P y) * (p.S / (2 * P y))) := by
      field_simp
    rw [e]
    have h4 : p.S / (2 * P y) * (p.S / (2 * P y)) ≤ p.S / 2 * m * 1 :=
      mul_le_mul h2.le h1.le h3.le (by positivity)
    calc _ ≤ 2 / p.S * (p.S / 2 * m * 1) := by gcongr
      _ = m := by field_simp
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (hbs.and
    ((hc.eventually (lt_mem_nhds (half_lt_self hc0))).and
      (hc.eventually (gt_mem_nhds (lt_add_one c)))))
  have dφ : ∀ y, HasDerivAt (fun y => w y - w' y) (v y - v' y) y := fun y => (h.dw y).sub (h'.dw y)
  have ddφ : ∀ y, HasDerivAt (fun y => v y - v' y) (a y - a' y) y := fun y => (h.dv y).sub (h'.dv y)
  set ε := p.r * c / (8 * d) with hε
  have hε0 : 0 < ε := by positivity
  have hεd : 8 * d * ε = p.r * c := by rw [hε]; field_simp
  -- `φ'' ≥ r c / 4` where `φ' ≤ ε`
  have conv : ∀ y ≤ Y, v y - v' y ≤ ε → p.r * c / 4 ≤ a y - a' y := by
    intro y hy hv
    obtain ⟨h1, h2, -⟩ := hY y hy
    have e1 := h.eqW y
    have e2 := h'.eqW y
    rw [← eP] at e2
    have hP := h.P_pos y
    have hB : 0 < p.S / (2 * P y ^ 2) := by positivity
    set B := p.S / (2 * P y ^ 2) with hBdef
    have h3 : B * (a y - a' y) = p.r * (w y - w' y) - (B + d) * (v y - v' y) := by
      linear_combination e1 - e2
    have h4 : (B + d) * (v y - v' y) ≤ 2 * d * ε := by
      have h5 : (B + d) * (v y - v' y) ≤ (B + d) * ε := by gcongr
      have h6 : (B + d) * ε ≤ (d + d) * ε := by
        have := h1.trans (min_le_left _ _); gcongr
      linarith
    have h7 : p.r * (c / 2) ≤ p.r * (w y - w' y) := by gcongr
    have h8 : p.r * c / 4 ≤ B * (a y - a' y) := by rw [h3]; linarith
    have hB1 : B ≤ 1 := h1.trans (min_le_right _ _)
    have h9 : 0 < a y - a' y := (mul_pos_iff_of_pos_left hB).mp (lt_of_lt_of_le (by positivity) h8)
    have : B * (a y - a' y) ≤ 1 * (a y - a' y) := by gcongr
    linarith
  by_cases hex : ∃ y₁ ≤ Y, v y₁ - v' y₁ < ε
  · obtain ⟨y₁, hy1, h1⟩ := hex
    have hall := stay_pos_left (G := fun y => ε - (v y - v' y)) (a := y₁)
      (fun y _ => ((ddφ y).const_sub ε).continuousAt.continuousWithinAt) (by linarith)
      (fun y hy h0 _ => by
        refine ⟨_, ?_, (ddφ y).const_sub ε⟩
        have := conv y (hy.le.trans hy1) (by linarith)
        have : 0 < p.r * c / 4 := by positivity
        linarith)
    have hq : 0 < p.r * c / 4 := by positivity
    have hge : ∀ y ≤ y₁, p.r * c / 4 ≤ a y - a' y := fun y hy =>
      conv y (hy.trans hy1) (by linarith [hall y hy])
    obtain ⟨t, ht, h2⟩ := exists_lt_left hq (fun y _ => ddφ y) hge (-1)
    obtain ⟨s, hs, h3⟩ := exists_lt_left (f := fun y => -(w y - w' y)) (a := t) one_pos
      (fun y _ => (dφ y).neg) (fun y hy => by
        have := mvt_ge (C := 0) hy (fun s _ => ddφ s)
          (fun s hs => hq.le.trans (hge s (hs.2.le.trans ht)))
        linarith) (-(c + 1))
    linarith [(hY s ((hs.trans ht).trans hy1)).2.2]
  · push Not at hex
    obtain ⟨t, ht, h2⟩ := exists_lt_left hε0 (fun y _ => dφ y) hex 0
    linarith [(hY t ht).2.1]

lemma lim_zero (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') :
    Tendsto (fun y => w y - w' y) atBot (𝓝 0) := by
  have hα := p.α_pos.ne'
  obtain ⟨eX, -⟩ := X_eq h h'
  obtain ⟨c, hc⟩ := h.F_bot
  obtain ⟨c', hc'⟩ := h'.F_bot
  have hl : Tendsto (fun y => w y - w' y) atBot (𝓝 ((c - c') / p.α)) := by
    refine ((hc.sub hc').div_const p.α).congr fun y => ?_
    rw [← eX]; field_simp; ring
  have h1 := lim_le h h' hl
  have h2 := lim_le h' h (hl.neg.congr fun y => by ring)
  rwa [le_antisymm h1 (by linarith)] at hl

lemma w_le (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') (y : ℝ) : w y ≤ w' y := by
  have hr := p.r_pos; have hS := p.S_pos
  obtain ⟨-, eP⟩ := X_eq h h'
  have ht : Tendsto (fun y => w y - w' y) atTop (𝓝 0) := by
    have := h.w_top.sub h'.w_top
    rwa [sub_zero] at this
  have := le_zero_of_ends (D := fun y => w y - w' y) (fun y => (h.dw y).sub (h'.dw y)) (lim_zero h h') ht (fun y hy h0 => by
    refine ⟨_, ?_, (h.dv y).sub (h'.dv y)⟩
    have e1 := h.eqW y
    have e2 := h'.eqW y
    rw [← eP] at e2
    have hB : 0 < p.S / (2 * P y ^ 2) := by have := h.P_pos y; positivity
    have h3 : p.S / (2 * P y ^ 2) * (a y - a' y) = p.r * (w y - w' y) := by
      linear_combination e1 - e2 - (p.S / (2 * P y ^ 2) + (p.ρ - p.r)) * h0
    exact (mul_pos_iff_of_pos_left hB).mp (by rw [h3]; exact mul_pos hr hy)) y
  linarith

theorem w_eq (h : US p w v a X P P1) (h' : US p w' v' a' X' P' P1') : w = w' :=
  funext fun y => le_antisymm (w_le h h' y) (w_le h' h y)

end US

/-- Theorem U: two solutions agree on `(0, ∞)`, for all parameters. -/
theorem uniqueStatement : UniqueStatement := by
  intro p q₁ F₁ q₂ F₂ h1 h2
  obtain ⟨w, v, a, X, P, P1, h, k⟩ := exists_US h1
  obtain ⟨w', v', a', X', P', P1', h', k'⟩ := exists_US h2
  have ew := US.w_eq h h'
  obtain ⟨eX, -⟩ := US.X_eq h h'
  subst ew
  subst eX
  have hinj : StrictAnti w := strictAnti_of_deriv_neg fun y => by
    rw [(h.dw y).deriv]; exact h.v_neg y
  have ey : ∀ t, 0 < t → yOf p q₁ t = yOf p q₂ t := fun t ht =>
    hinj.injective ((k t ht).1.trans (k' t ht).1.symm)
  constructor
  · intro t ht
    have e := ey t ht
    unfold yOf at e
    exact Real.log_injOn_pos (h1.q_pos t ht) (h2.q_pos t ht) (by linarith)
  · intro t ht
    rw [(k t ht).2, (k' t ht).2, ey t ht]

section transfer
variable {p : Params} {q q' F F' : ℝ → ℝ}

lemma deriv_congr_Ioi {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) : EqOn (deriv f) (deriv g) (Ioi 0) :=
  fun _ hv => (h.eventuallyEq_of_mem (Ioi_mem_nhds hv)).deriv_eq

lemma A_congr (h : EqOn q q' (Ioi 0)) : EqOn (p.A q) (p.A q') (Ioi 0) := fun v hv => by
  unfold Params.A; rw [deriv_congr_Ioi h hv, h hv]

lemma ev_zero {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) : f =ᶠ[𝓝[>] 0] g :=
  h.eventuallyEq_of_mem self_mem_nhdsWithin

lemma ev_top {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) : f =ᶠ[atTop] g :=
  h.eventuallyEq_of_mem (Ioi_mem_atTop 0)

lemma mul_congr {f g : ℝ → ℝ} (k : ℝ → ℝ) (h : EqOn f g (Ioi 0)) :
    EqOn (fun v => f v * k v) (fun v => g v * k v) (Ioi 0) := fun v hv => by
  simp only [h hv]

lemma monotone_congr (h : EqOn q q' (Ioi 0)) (H : p.Monotone' q) : p.Monotone' q' where
  A_anti := fun hγ => (H.A_anti hγ).congr (A_congr h)
  lt_one := fun hγ => ⟨fun v hv => by rw [← A_congr h hv]; exact (H.lt_one hγ).1 v hv,
    (H.lt_one hγ).2.congr h⟩
  gt_one := fun hγ => ⟨fun v hv => by rw [← A_congr h hv]; exact (H.gt_one hγ).1 v hv,
    (H.gt_one hγ).2.congr h⟩
  eq_one := fun hγ v hv => by rw [← A_congr h hv, ← h hv]; exact H.eq_one hγ v hv

lemma limits_congr (h : EqOn q q' (Ioi 0)) (h' : EqOn F F' (Ioi 0)) (H : p.Limits q F) :
    p.Limits q' F' where
  A_top := H.A_top.congr' (ev_top (mul_congr _ (A_congr h)))
  q_top := H.q_top.congr' (ev_top h)
  small := fun K a b c => ⟨(H.small K a b c).1.congr' (ev_zero (mul_congr _ (A_congr h))),
    (H.small K a b c).2.congr' (ev_zero h)⟩
  large := fun K a b c => ⟨(H.large K a b c).1.congr' (ev_zero (mul_congr _ (A_congr h))),
    by obtain ⟨b', hb, h1⟩ := (H.large K a b c).2; exact ⟨b', hb, h1.congr' (ev_zero h)⟩⟩
  F_zero := H.F_zero.congr' (ev_zero h')
  F_top := H.F_top.congr' (ev_top h')

lemma derivLimits_congr (h : EqOn F F' (Ioi 0)) (H : Params.DerivLimits F) :
    Params.DerivLimits F' where
  F'_zero := H.F'_zero.congr' (ev_zero (mul_congr _ (deriv_congr_Ioi h)))
  F'_top := H.F'_top.congr' (ev_top (mul_congr _ (deriv_congr_Ioi h)))
  F''_zero := H.F''_zero.congr' (ev_zero (mul_congr _ (deriv_congr_Ioi (deriv_congr_Ioi h))))
  F''_top := H.F''_top.congr' (ev_top (mul_congr _ (deriv_congr_Ioi (deriv_congr_Ioi h))))

end transfer

/-- Exactly one solution on `(0, ∞)`, and every solution has all the properties. -/
theorem exactlyOneStatement : ExactlyOneStatement := by
  intro p
  obtain ⟨q, F, h1, h2, h3, h4, h5⟩ := exists_with_F'_pos p
  refine ⟨⟨q, F, h1, fun q' F' h => uniqueStatement p q' F' q F h h1⟩, fun q' F' h => ?_⟩
  obtain ⟨e1, e2⟩ := uniqueStatement p q F q' F' h1 h
  exact ⟨monotone_congr e1 h2, limits_congr e1 e2 h3, derivLimits_congr e2 h4,
    fun v hv => by rw [← deriv_congr_Ioi e2 hv]; exact h5 v hv⟩

end KV
#print axioms KV.uniqueStatement
#print axioms KV.exactlyOneStatement
