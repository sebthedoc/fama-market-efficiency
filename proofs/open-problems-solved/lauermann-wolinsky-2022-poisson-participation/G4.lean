import G3
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} (G : Game E)
namespace Game

lemma part_int {φ : ℝ → ℝ} (hφ : Measurable φ) (h0 : ∀ b, |φ b| ≤ 1) (θ : State) :
    IntegrableOn (fun x => E.g θ x * (G.W θ (G.β x) * (E.v θ - G.β x) * φ (G.β x))) (Icc E.lo E.hi) := by
  have mf : Measurable fun b => G.W θ b * (E.v θ - b) * φ b :=
    ((G.W_meas θ).mul (measurable_const.sub measurable_id)).mul hφ
  have vh0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
  refine Integrable.mul_bdd (c := E.vh) (g_integrable E θ) (mf.comp G.eq.meas).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := G.W_abs θ (G.β x)
  have h2 : |E.v θ - G.β x| ≤ E.vh := by
    have := G.β_mem hx; have := E.vl_nonneg; have := E.v_lt
    cases θ <;> simp only [Prim.v] <;> rw [abs_le] <;> constructor <;> linarith
  calc _ ≤ 1 * E.vh * 1 := by gcongr; exact h0 _
    _ = _ := by ring

lemma gV_int : IntegrableOn (fun x => E.g .l x * G.V x (G.β x)) (Icc E.lo E.hi) := by
  have i1 := G.part_int (φ := fun _ => 1) measurable_const (by simp) .l
  have i2 := (G.part_int (φ := fun _ => 1) measurable_const (by simp) .h).const_mul (E.odds * G.R)
  refine (i1.add i2).congr ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => ?_))
  simp only [Pi.add_apply, mul_one, Prim.v]; rw [L_g hx]; unfold V; ring

/-- the highest signal earns little: bound at finite means -/
lemma zp_fin {t s : ℝ} (ht : t ∈ Ico E.lo E.hi) (s0 : 0 ≤ s) (hs : ∀ x ∈ Ioc t E.hi, E.gbar - E.L x ≤ s * E.gbar)
    {b : ℝ} (hb : b ∈ E.bids G.Δ) :
    E.ρ .l * G.m .l * ((∫ x in Ioc t E.hi, E.g .l x) * (G.V E.hi b - G.c * s * E.vh)) ≤ E.Ev := by
  have sub : Ioc t E.hi ⊆ Icc E.lo E.hi := fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩
  have bb := bids_sub G.Δ_nonneg hb
  refine le_trans ?_ (G.tot_eq ▸ G.tot_le)
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (E.ρ_pos _) (G.m_pos _)).le
  rw [← integral_mul_const]
  refine le_trans ?_ (setIntegral_mono_set G.gV_int ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx =>
    mul_nonneg (E.g_pos .l x hx).le (G.V_nonneg hx))) (.of_forall sub))
  refine setIntegral_mono_on (((g_integrable E .l).mono_set sub).mul_const _) (G.gV_int.mono_set sub) measurableSet_Ioc fun x hx => ?_
  refine mul_le_mul_of_nonneg_left ?_ (E.g_pos .l x (sub hx)).le
  refine le_trans ?_ (G.best (sub hx) hb)
  have a1 : G.W .h b * (E.vh - b) ≤ E.vh := by
    have := mul_le_mul_of_nonneg_right (G.W_le_one .h b) (sub_nonneg.2 bb.2); linarith [bb.1]
  have a0 : 0 ≤ G.W .h b * (E.vh - b) := mul_nonneg (G.W_pos .h b).le (sub_nonneg.2 bb.2)
  have a2 : 0 < E.odds * G.R := mul_pos odds_pos G.R_pos
  have a3 : (E.gbar - E.L x) * (G.W .h b * (E.vh - b)) ≤ s * E.gbar * E.vh :=
    mul_le_mul (hs x hx) a1 a0 (mul_nonneg s0 gbar_pos.le)
  have a4 := mul_le_mul_of_nonneg_left a3 a2.le
  have e : G.V E.hi b - G.V x b = E.odds * G.R * ((E.gbar - E.L x) * (G.W .h b * (E.vh - b))) := by
    unfold V; rw [show E.L E.hi = E.gbar from rfl]; ring
  have e2 : G.c * s * E.vh = E.odds * G.R * (s * E.gbar * E.vh) := by unfold c lam; ring
  linarith

lemma V_hi (b) : G.V E.hi b = G.W .l b * (E.vl - b) + G.c * (G.W .h b * (E.vh - b)) := by
  unfold V c lam; rw [show E.L E.hi = E.gbar from rfl]; ring

lemma near_top {κ : ℝ} (hκ : κ < E.gbar) : ∃ t ∈ Ico E.lo E.hi, ∀ x ∈ Ioc t E.hi, κ < E.L x := by
  have h : ∀ᶠ x in 𝓝[Icc E.lo E.hi] E.hi, κ < E.L x := E.top_cont.eventually (lt_mem_nhds hκ)
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨max E.lo (E.hi - ε), ⟨le_max_left _ _, max_lt E.lo_lt_hi (by linarith)⟩, fun x hx => he ⟨?_, ?_, hx.2⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := (le_max_right E.lo (E.hi - ε)).trans_lt hx.1
    constructor <;> linarith [hx.2]
  · exact ((le_max_left _ _).trans_lt hx.1).le

lemma top_mass {t : ℝ} (ht : t ∈ Ico E.lo E.hi) (θ : State) : 0 < ∫ x in Ioc t E.hi, E.g θ x := by
  have sub : Ioc t E.hi ⊆ Icc E.lo E.hi := fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (E.g θ) ∩ Ioc t E.hi = Ioc t E.hi :=
      inter_eq_right.2 fun x hx => (E.g_pos θ x (sub hx)).ne'
    rw [this, Real.volume_Ioc, ENNReal.ofReal_pos]; linarith [ht.2]
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => (E.g_pos θ x (sub hx)).le)
  · exact (g_integrable E θ).mono_set sub

/-- **zero profit at the top**, for every ratio of the means -/
theorem zp {ε : ℝ} (e0 : 0 < ε) : ∃ M, ∀ G : Game E, M ≤ G.m .h → ∀ b ∈ E.bids G.Δ,
    G.W .h b * (E.vh - b) ≤ ε + G.W .l b * (b - E.vl) / G.c := by
  have vh0 : 0 < E.vh := E.vl_nonneg.trans_lt E.v_lt
  have gp := gbar_pos (E := E)
  set s := ε / (2 * E.vh) with hs
  have s0 : 0 < s := by positivity
  obtain ⟨t, ht, h⟩ := near_top (E := E) (κ := E.gbar - s * E.gbar) (by nlinarith)
  set I := ∫ x in Ioc t E.hi, E.g .l x with hI
  have I0 : 0 < I := top_mass ht .l
  have r0 := E.ρ_pos .h
  refine ⟨2 * |E.Ev| / (E.ρ .h * E.gbar * I * ε), fun G hM b hb => ?_⟩
  have z := G.zp_fin ht s0.le (fun x hx => by linarith [h x hx]) hb
  rw [← hI, V_hi] at z
  have c0 := G.c_pos
  have e1 : E.ρ .l * G.m .l * G.c = E.ρ .h * E.gbar * G.m .h := by
    have := (E.ρ_pos .l).ne'; have := (G.m_pos .l).ne'
    unfold c lam R Prim.odds; field_simp
  rw [div_le_iff₀ (by positivity)] at hM
  have e2 : s * E.vh = ε / 2 := by rw [hs]; field_simp
  have e3 : E.ρ .l * G.m .l * (I * (G.W .l b * (E.vl - b) + G.c * (G.W .h b * (E.vh - b)) - G.c * s * E.vh))
      = E.ρ .l * G.m .l * G.c * I * (G.W .h b * (E.vh - b) - G.W .l b * (b - E.vl) / G.c - ε / 2) := by
    rw [mul_assoc G.c s, e2]; field_simp; ring
  rw [e3, e1] at z
  by_contra hcon
  push Not at hcon
  have q : 0 < E.ρ .h * E.gbar * G.m .h * I := by have := G.m_pos .h; positivity
  have : E.ρ .h * E.gbar * G.m .h * I * (ε/2) < E.ρ .h * E.gbar * G.m .h * I * (G.W .h b * (E.vh - b) - G.W .l b * (b - E.vl) / G.c - ε / 2) :=
    mul_lt_mul_of_pos_left (by linarith) q
  have := le_abs_self E.Ev
  nlinarith

/-- the mass of the bids at or above a bid -/
lemma Q_step (θ) {b b' : ℝ} (h : b < b') : G.Q θ b' + G.P θ b' ≤ G.Q θ b := by
  rw [← Qm_eq]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => h.trans_le hx) (G.m_pos θ).le
lemma W_mono (θ) : Monotone (G.W θ) := by
  intro b b' h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (G.W_le θ b).trans ((Real.exp_le_exp.2 (neg_le_neg (G.Q_step θ h))).trans (G.W_ge θ b'))

/-- higher signals bid more, above `v_l` -/
theorem crossing {x x' : ℝ} (hx : x ∈ Icc E.lo E.hi) (hx' : x' ∈ Icc E.lo E.hi) (h : E.L x < E.L x')
    (hv : E.vl ≤ G.β x) : G.β x ≤ G.β x' := by
  by_contra hcon
  push Not at hcon
  have h1 := G.best hx (G.eq.feasible x' hx')
  have h2 := G.best hx' (G.eq.feasible x hx)
  unfold V at h1 h2
  set b := G.β x
  set b' := G.β x'
  have k : 0 < E.odds * G.R := mul_pos odds_pos G.R_pos
  have a : (E.L x' - E.L x) * (G.W .h b * (E.vh - b) - G.W .h b' * (E.vh - b')) ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos k hc; nlinarith
  have a' : G.W .h b * (E.vh - b) ≤ G.W .h b' * (E.vh - b') := by
    by_contra hc; push Not at hc; have := mul_pos (sub_pos.2 h) (sub_pos.2 hc); linarith
  have a3 := mul_le_mul_of_nonneg_left a' (mul_pos k (L_pos hx)).le
  have a4 : G.W .l b * (b - E.vl) ≤ G.W .l b' * (b' - E.vl) := by nlinarith
  have p := G.W_pos .l b
  have p' := G.W_pos .l b'
  have m := G.W_mono .l hcon.le
  have hv' : E.vl ≤ b' := by
    by_contra hc; push Not at hc
    have := mul_pos p' (sub_pos.2 hc)
    have := mul_nonneg p.le (sub_nonneg.2 hv); nlinarith
  have := mul_le_mul_of_nonneg_right m (sub_nonneg.2 hv')
  have := mul_lt_mul_of_pos_left (show b' - E.vl < b - E.vl by linarith) p
  linarith

lemma ν_eq (θ) {B : Set ℝ} (hB : MeasurableSet B) :
    (G.ν θ).real B = ∫ x in Icc E.lo E.hi, E.g θ x * B.indicator (fun _ => (1:ℝ)) (G.β x) := by
  rw [← G.int_bids θ (measurable_const.indicator hB), integral_indicator hB]; simp

lemma ind_int (θ) {B : Set ℝ} (hB : MeasurableSet B) :
    IntegrableOn (fun x => E.g θ x * B.indicator (fun _ => (1:ℝ)) (G.β x)) (Icc E.lo E.hi) :=
  Integrable.mul_bdd (c := 1) (g_integrable E θ) ((measurable_const.indicator hB).comp G.eq.meas).aestronglyMeasurable
    (.of_forall fun x => by by_cases h : G.β x ∈ B <;> simp [h])

lemma ratio_le {B : Set ℝ} (hB : MeasurableSet B) : G.m .h * (G.ν .h).real B ≤ G.lam * (G.m .l * (G.ν .l).real B) := by
  have : (G.ν .h).real B ≤ E.gbar * (G.ν .l).real B := by
    rw [ν_eq _ _ hB, ν_eq _ _ hB, ← integral_const_mul]
    refine setIntegral_mono_on (G.ind_int .h hB) ((G.ind_int .l hB).const_mul _) measurableSet_Icc fun x hx => ?_
    rw [L_g hx, mul_assoc]
    exact mul_le_mul_of_nonneg_right (L_le hx) (mul_nonneg (E.g_pos .l x hx).le (indicator_nonneg (fun _ _ => zero_le_one) _))
  have h := mul_le_mul_of_nonneg_left this (G.m_pos .h).le
  have e : G.lam * (G.m .l * (G.ν .l).real B) = G.m .h * (E.gbar * (G.ν .l).real B) := by
    have := (G.m_pos .l).ne'; unfold lam R; field_simp
  rwa [e]

/-- the ratio is at least `κ` on a set of bids that only signals with ratio at least `κ` use -/
lemma ratio_ge {κ : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (h : ∀ x ∈ Icc E.lo E.hi, G.β x ∈ B → κ ≤ E.L x) :
    κ * G.R * (G.m .l * (G.ν .l).real B) ≤ G.m .h * (G.ν .h).real B := by
  have : κ * (G.ν .l).real B ≤ (G.ν .h).real B := by
    rw [ν_eq _ _ hB, ν_eq _ _ hB, ← integral_const_mul]
    refine setIntegral_mono_on ((G.ind_int .l hB).const_mul _) (G.ind_int .h hB) measurableSet_Icc fun x hx => ?_
    by_cases hb : G.β x ∈ B
    · rw [indicator_of_mem hb, L_g hx]; have := mul_le_mul_of_nonneg_right (h x hx hb) (E.g_pos .l x hx).le; linarith
    · simp [hb]
  have h := mul_le_mul_of_nonneg_left this (G.m_pos .h).le
  have e : κ * G.R * (G.m .l * (G.ν .l).real B) = G.m .h * (κ * (G.ν .l).real B) := by
    have := (G.m_pos .l).ne'; unfold R; field_simp
  rwa [e]

/-- **bids that are won with positive chance come from the highest signals** -/
theorem upper {κ : ℝ} (hκ : κ < E.gbar) (a : ℝ) : ∃ M, ∀ G : Game E, M ≤ G.m .l → ∀ B : Set ℝ, MeasurableSet B →
    (∀ b ∈ B, E.vl ≤ b ∧ ∀ b' ≥ b, b' ∈ B) → G.m .l * (G.ν .l).real B ≤ a →
    κ * G.R * (G.m .l * (G.ν .l).real B) ≤ G.m .h * (G.ν .h).real B := by
  obtain ⟨t, ht, h⟩ := near_top hκ
  have sub : Ioc t E.hi ⊆ Icc E.lo E.hi := fun x hx => ⟨ht.1.trans hx.1.le, hx.2⟩
  have I0 := top_mass ht .l
  refine ⟨(|a| + 1) / ∫ x in Ioc t E.hi, E.g .l x, fun G hM B hB up ha => G.ratio_ge hB fun x hx hb => ?_⟩
  by_contra hc
  push Not at hc
  have : ∫ x in Ioc t E.hi, E.g .l x ≤ (G.ν .l).real B := by
    rw [G.ν_eq .l hB]
    refine le_trans ?_ (setIntegral_mono_set (G.ind_int .l hB) ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx =>
      mul_nonneg (E.g_pos .l x hx).le (indicator_nonneg (fun _ _ => zero_le_one) _))) (.of_forall sub))
    refine setIntegral_mono_on ((g_integrable E .l).mono_set sub) ((G.ind_int .l hB).mono_set sub) measurableSet_Ioc fun y hy => ?_
    have := G.crossing hx (sub hy) (hc.trans (h y hy)) (up _ hb).1
    rw [indicator_of_mem ((up _ hb).2 _ this), mul_one]
  rw [div_le_iff₀ I0] at hM
  have := mul_le_mul_of_nonneg_left this (G.m_pos .l).le
  linarith [le_abs_self a]
end Game
end LW
