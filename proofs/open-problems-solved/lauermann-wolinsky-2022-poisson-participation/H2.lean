import G4
open MeasureTheory Filter Set Topology
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} (G : Game E)
namespace Game
lemma ind_meas (p : ℝ) : Measurable ((Ioi p).indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ioi
lemma ind_abs (p b : ℝ) : |(Ioi p).indicator (fun _ => (1:ℝ)) b| ≤ 1 := by by_cases h : p < b <;> simp [h]
lemma ind_nn (p b : ℝ) : 0 ≤ (Ioi p).indicator (fun _ => (1:ℝ)) b := by by_cases h : p < b <;> simp [h]
lemma Wi_int (θ p) : Integrable (fun b => G.W θ b * (Ioi p).indicator (fun _ => (1:ℝ)) b) (G.ν θ) :=
  (G.W_int θ).mul_bdd (c := 1) (ind_meas p).aestronglyMeasurable (.of_forall fun b => ind_abs p b)

/-- revenue from two heights -/
lemma rev_two (θ) {q p : ℝ} (hq : 0 ≤ q) (h : q ≤ p) :
    q * (1 - Real.exp (-G.Q θ q)) + (p - q) * (1 - Real.exp (-G.Q θ p)) ≤ G.rev θ := by
  rw [← G.mass, ← G.mass, G.rev_eq, mul_left_comm, mul_left_comm (p - q), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((G.Wi_int θ q).const_mul _) ((G.Wi_int θ p).const_mul _)]
  refine integral_mono_ae (((G.Wi_int θ q).const_mul _).add ((G.Wi_int θ p).const_mul _)) (G.Wb_int θ) ((G.bid_ae θ).mono fun b hb => ?_)
  have w := (G.W_pos θ b).le
  dsimp only
  by_cases h1 : p < b
  · rw [indicator_of_mem (show b ∈ Ioi q from h.trans_lt h1), indicator_of_mem (show b ∈ Ioi p from h1)]; nlinarith
  · rw [indicator_of_notMem (show b ∉ Ioi p from h1)]
    by_cases h2 : q < b
    · rw [indicator_of_mem (show b ∈ Ioi q from h2)]; nlinarith
    · rw [indicator_of_notMem (show b ∉ Ioi q from h2)]; have := mul_nonneg w hb.1; simpa using this

lemma mass_le (θ) : G.m θ * ∫ b, G.W θ b ∂(G.ν θ) ≤ 1 := by
  rw [G.mass_all]; linarith [Real.exp_pos (-G.m θ)]

lemma rev_upper (θ) {p : ℝ} (hp : 0 ≤ p) : G.rev θ ≤ p + E.vh * (1 - Real.exp (-G.Q θ p)) := by
  have : G.rev θ ≤ p * (G.m θ * ∫ b, G.W θ b ∂(G.ν θ)) + E.vh * (1 - Real.exp (-G.Q θ p)) := by
    rw [← G.mass, G.rev_eq, mul_left_comm, mul_left_comm E.vh, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((G.W_int θ).const_mul _) ((G.Wi_int θ p).const_mul _)]
    refine integral_mono_ae (G.Wb_int θ) (((G.W_int θ).const_mul _).add ((G.Wi_int θ p).const_mul _)) ((G.bid_ae θ).mono fun b hb => ?_)
    have w := (G.W_pos θ b).le
    dsimp only
    by_cases h1 : p < b
    · rw [indicator_of_mem (show b ∈ Ioi p from h1)]; nlinarith [mul_nonneg w hp, mul_nonneg w (sub_nonneg.2 hb.2)]
    · rw [indicator_of_notMem (show b ∉ Ioi p from h1)]; push Not at h1; nlinarith
  have := mul_le_mul_of_nonneg_left (G.mass_le θ) hp
  linarith
lemma rev_vh (θ) : G.rev θ ≤ E.vh := by
  have v0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
  have h := G.rev_upper θ v0
  have : G.Q θ E.vh = 0 := by
    unfold Q
    have : (G.ν θ).real (Ioi E.vh) = 0 := by
      rw [measureReal_def, show G.ν θ (Ioi E.vh) = 0 from measure_mono_null (t := {b | ¬ (0 ≤ b ∧ b ≤ E.vh)})
        (fun y hy h => absurd (show E.vh < y from hy) (not_lt.2 h.2)) (G.bid_ae θ)]; rfl
    rw [this, mul_zero]
  rw [this] at h; simpa using h

/-- the parts of the surplus above and below `p`; `D` bounds what a signal earns -/
lemma tot_split {p D : ℝ} (hD : ∀ x ∈ Icc E.lo E.hi, G.V x (G.β x) ≤ D) :
    G.tot ≤ E.ρ .l * (D * G.Q .l p) + E.ρ .l * (E.vl * Real.exp (-G.Q .l p)) + E.ρ .h * (E.vh * Real.exp (-G.Q .h p)) := by
  have D0 : 0 ≤ D := (G.V_nonneg lo_mem).trans (hD _ lo_mem)
  have e : ∫ x in Icc E.lo E.hi, E.g .l x * G.V x (G.β x)
      = (∫ x in Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * (Ioi p).indicator (fun _ => (1:ℝ)) (G.β x)))
        + ∫ x in Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * (1 - (Ioi p).indicator (fun _ => (1:ℝ)) (G.β x))) := by
    have m := (ind_meas p).comp G.eq.meas
    rw [← integral_add]
    · exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
    · simp_rw [← mul_assoc]
      exact G.gV_int.mul_bdd (c := 1) m.aestronglyMeasurable (.of_forall fun x => ind_abs p _)
    · simp_rw [← mul_assoc]
      refine G.gV_int.mul_bdd (c := 1) (measurable_const.sub m).aestronglyMeasurable (.of_forall fun x => ?_)
      show |_| ≤ _
      by_cases h : p < G.β x <;> simp [h]
  rw [G.tot_eq, e, mul_add, add_assoc]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (E.ρ_pos .l).le
    unfold Q; rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (G.m_pos .l).le
    rw [G.ν_eq .l measurableSet_Ioi, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ((G.ind_int .l measurableSet_Ioi).const_mul _) measurableSet_Icc fun x hx => ?_
    · simp_rw [← mul_assoc]
      exact G.gV_int.mul_bdd (c := 1) ((ind_meas p).comp G.eq.meas).aestronglyMeasurable (.of_forall fun x => ind_abs p _)
    · have := mul_le_mul_of_nonneg_right (hD x hx) (mul_nonneg (E.g_pos .l x hx).le (ind_nn p (G.β x)))
      linarith
  · rw [G.surplus (φ := fun b => 1 - (Ioi p).indicator (fun _ => (1:ℝ)) b) (measurable_const.sub (ind_meas p))
      (fun b => by by_cases h : p < b <;> simp [h])]
    have key : ∀ θ {v : ℝ}, 0 ≤ v → G.m θ * ∫ b, G.W θ b * (v - b) * (1 - (Ioi p).indicator (fun _ => (1:ℝ)) b) ∂(G.ν θ)
        ≤ v * Real.exp (-G.Q θ p) := by
      intro θ v hv
      have k : G.m θ * ∫ b, G.W θ b * (v - b) * (1 - (Ioi p).indicator (fun _ => (1:ℝ)) b) ∂(G.ν θ)
          ≤ v * (G.m θ * ∫ b, G.W θ b ∂(G.ν θ) - G.m θ * ∫ b, G.W θ b * (Ioi p).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ)) := by
        rw [← mul_sub, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
        rw [← integral_sub (G.W_int θ) (G.Wi_int θ p), ← integral_const_mul]
        refine integral_mono_ae ?_ (((G.W_int θ).sub (G.Wi_int θ p)).const_mul _) ((G.bid_ae θ).mono fun b hb => ?_)
        · have : Integrable (fun b => G.W θ b * (v - b)) (G.ν θ) := by
            simp_rw [mul_sub]; exact ((G.W_int θ).mul_const v).sub (G.Wb_int θ)
          refine this.mul_bdd (c := 1) (measurable_const.sub (ind_meas p)).aestronglyMeasurable (.of_forall fun b => ?_)
          by_cases h : p < b <;> simp [h]
        · have w := mul_nonneg (G.W_pos θ b).le hb.1
          dsimp only
          by_cases h : p < b
          · simp [h]
          · simp only [mem_Ioi, h, not_false_eq_true, indicator_of_notMem]; nlinarith
      rw [G.mass, G.mass_all] at k
      refine k.trans (mul_le_mul_of_nonneg_left ?_ hv); linarith [Real.exp_pos (-G.m θ)]
    exact add_le_add (mul_le_mul_of_nonneg_left (key .l E.vl_nonneg) (E.ρ_pos .l).le)
      (mul_le_mul_of_nonneg_left (key .h (E.vl_nonneg.trans E.v_lt.le)) (E.ρ_pos .h).le)

/-- what state `l` loses above `T` is paid by state `h` -/
lemma ir_high (T : ℝ) : E.ρ .l * ((T - E.vl) * (1 - Real.exp (-G.Q .l T))) ≤ E.ρ .h * (E.vh - G.rev .h) := by
  have h' := G.surplus_nonneg (φ := (Ioi T).indicator fun _ => (1:ℝ)) (ind_nn T)
  rw [G.surplus (ind_meas T) (ind_abs T)] at h'
  have i : ∀ θ (v : ℝ), Integrable (fun b => G.W θ b * (v - b)) (G.ν θ) := fun θ v => by
    simp_rw [mul_sub]; exact ((G.W_int θ).mul_const v).sub (G.Wb_int θ)
  have k1 : G.m .l * ∫ b, G.W .l b * (E.vl - b) * (Ioi T).indicator (fun _ => (1:ℝ)) b ∂(G.ν .l)
      ≤ (E.vl - T) * (1 - Real.exp (-G.Q .l T)) := by
    rw [← G.mass, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (G.m_pos .l).le
    rw [← integral_const_mul]
    refine integral_mono_ae ((i .l E.vl).mul_bdd (c := 1) (ind_meas T).aestronglyMeasurable (.of_forall fun b => ind_abs T b))
      ((G.Wi_int .l T).const_mul _) (.of_forall fun b => ?_)
    have := (G.W_pos .l b).le
    dsimp only
    by_cases h : T < b
    · rw [indicator_of_mem (show b ∈ Ioi T from h)]; nlinarith
    · rw [indicator_of_notMem (show b ∉ Ioi T from h)]; simp
  have k2 : G.m .h * ∫ b, G.W .h b * (E.vh - b) * (Ioi T).indicator (fun _ => (1:ℝ)) b ∂(G.ν .h) ≤ E.vh - G.rev .h := by
    have : G.m .h * ∫ b, G.W .h b * (E.vh - b) ∂(G.ν .h) ≤ E.vh - G.rev .h := by
      have e : ∫ b, G.W .h b * (E.vh - b) ∂(G.ν .h) = (∫ b, G.W .h b ∂(G.ν .h)) * E.vh - ∫ b, G.W .h b * b ∂(G.ν .h) := by
        simp_rw [mul_sub]; rw [integral_sub ((G.W_int .h).mul_const _) (G.Wb_int .h), integral_mul_const]
      rw [e, G.rev_eq]
      have := mul_le_mul_of_nonneg_right (G.mass_le .h) (E.vl_nonneg.trans E.v_lt.le); linarith
    refine (mul_le_mul_of_nonneg_left ?_ (G.m_pos .h).le).trans this
    refine integral_mono_ae ((i .h E.vh).mul_bdd (c := 1) (ind_meas T).aestronglyMeasurable (.of_forall fun b => ind_abs T b))
      (i .h E.vh) ((G.bid_ae .h).mono fun b hb => ?_)
    have := mul_nonneg (G.W_pos .h b).le (sub_nonneg.2 hb.2)
    dsimp only
    by_cases h : T < b <;> simp [h, this]
  have k1 := mul_le_mul_of_nonneg_left k1 (E.ρ_pos .l).le
  have k2 := mul_le_mul_of_nonneg_left k2 (E.ρ_pos .h).le
  linarith

/-- bids below `v_l` do not win in state `l` -/
lemma low_fin {p p' : ℝ} (h0 : 0 ≤ p') (h : p < p') (h' : p' ≤ E.vl) :
    E.ρ .l * G.m .l * (Real.exp (-G.Q .l p) * (E.vl - p')) ≤ E.Ev := by
  have hb : p' ∈ E.bids G.Δ := by
    unfold Prim.bids; split_ifs
    · exact ⟨h0, h'.trans E.v_lt.le⟩
    · exact .inl ⟨h0, h'⟩
  refine le_trans ?_ (G.tot_eq ▸ G.tot_le)
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (E.ρ_pos _) (G.m_pos _)).le
  have : Real.exp (-G.Q .l p) * (E.vl - p') = ∫ x in Icc E.lo E.hi, E.g .l x * (Real.exp (-G.Q .l p) * (E.vl - p')) := by
    rw [integral_mul_const, E.g_int, one_mul]
  rw [this]
  refine setIntegral_mono_on ((g_integrable E .l).mul_const _) G.gV_int measurableSet_Icc fun x hx => ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (G.best hx hb)) (E.g_pos .l x hx).le
  have a : Real.exp (-G.Q .l p) ≤ G.W .l p' := (Real.exp_le_exp.2 (neg_le_neg (G.Q_step .l h))).trans (G.W_ge .l p')
  have a := mul_le_mul_of_nonneg_right a (sub_nonneg.2 h')
  have : 0 ≤ E.odds * E.L x * G.R * (G.W .h p' * (E.vh - p')) := by
    have := (odds_pos (E := E)).le; have := (L_pos hx).le; have := G.R_pos.le; have := (G.W_pos .h p').le
    have : 0 ≤ E.vh - p' := by linarith [E.v_lt]
    positivity
  unfold V; linarith
end Game
end LW
