import G2
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim}
lemma lo_mem : E.lo ∈ Icc E.lo E.hi := ⟨le_rfl, E.lo_lt_hi.le⟩
lemma hi_mem : E.hi ∈ Icc E.lo E.hi := ⟨E.lo_lt_hi.le, le_rfl⟩
lemma L_pos {x} (hx : x ∈ Icc E.lo E.hi) : 0 < E.L x := div_pos (E.g_pos .h x hx) (E.g_pos .l x hx)
lemma L_le {x} (hx : x ∈ Icc E.lo E.hi) : E.L x ≤ E.gbar := E.mlrp hx hi_mem hx.2
lemma L_ge {x} (hx : x ∈ Icc E.lo E.hi) : E.L E.lo ≤ E.L x := E.mlrp lo_mem hx hx.1
lemma L_g {x} (hx : x ∈ Icc E.lo E.hi) : E.g .h x = E.L x * E.g .l x := by
  unfold Prim.L; rw [div_mul_cancel₀]; exact (E.g_pos .l x hx).ne'
lemma gbar_pos : 0 < E.gbar := one_pos.trans E.lt_high
lemma odds_pos : 0 < E.odds := div_pos (E.ρ_pos _) (E.ρ_pos _)
variable (G : Game E)
namespace Game
lemma R_pos : 0 < G.R := div_pos (G.m_pos _) (G.m_pos _)
/-- largest ratio of the mean numbers of bids -/
noncomputable def lam : ℝ := E.gbar * G.R
noncomputable def c : ℝ := E.odds * G.lam
lemma lam_pos : 0 < G.lam := mul_pos gbar_pos G.R_pos
lemma c_pos : 0 < G.c := mul_pos odds_pos G.lam_pos

lemma vl_bid : E.vl ∈ E.bids G.Δ := by
  unfold Prim.bids; split_ifs
  · exact ⟨E.vl_nonneg, E.v_lt.le⟩
  · exact .inl ⟨E.vl_nonneg, le_rfl⟩
lemma β_mem {x} (hx : x ∈ Icc E.lo E.hi) : 0 ≤ G.β x ∧ G.β x ≤ E.vh := bids_sub G.Δ_nonneg (G.eq.feasible x hx)

lemma V_nonneg {x} (hx : x ∈ Icc E.lo E.hi) : 0 ≤ G.V x (G.β x) := by
  refine le_trans ?_ (G.best hx G.vl_bid)
  unfold V; rw [sub_self, mul_zero, zero_add]
  have := L_pos hx; have := G.R_pos; have := G.W_pos .h E.vl; have := sub_pos.2 E.v_lt; have := odds_pos (E := E)
  positivity

/-- rationality at a used bid -/
lemma ir {x} (hx : x ∈ Icc E.lo E.hi) :
    G.W .l (G.β x) * (G.β x - E.vl) ≤ G.c * (G.W .h (G.β x) * (E.vh - G.β x)) := by
  have h := G.V_nonneg hx
  have a := mul_nonneg (G.W_pos .h (G.β x)).le (sub_nonneg.2 (G.β_mem hx).2)
  have b : E.odds * E.L x * G.R ≤ G.c := by
    unfold c lam
    have := mul_le_mul_of_nonneg_right (L_le hx) (mul_pos (odds_pos (E := E)) G.R_pos).le
    nlinarith
  have := mul_le_mul_of_nonneg_right b a
  unfold V at h; nlinarith

/-- surplus on a set of bids -/
lemma surplus {φ : ℝ → ℝ} (hφ : Measurable φ) (h0 : ∀ b, |φ b| ≤ 1) :
    E.ρ .l * G.m .l * ∫ x in Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * φ (G.β x))
      = E.ρ .l * (G.m .l * ∫ b, G.W .l b * (E.vl - b) * φ b ∂(G.ν .l))
        + E.ρ .h * (G.m .h * ∫ b, G.W .h b * (E.vh - b) * φ b ∂(G.ν .h)) := by
  have mf : ∀ θ, Measurable fun b => G.W θ b * (E.v θ - b) * φ b := fun θ =>
    ((G.W_meas θ).mul (measurable_const.sub measurable_id)).mul hφ
  have i : ∀ θ, IntegrableOn (fun x => E.g θ x * (G.W θ (G.β x) * (E.v θ - G.β x) * φ (G.β x))) (Icc E.lo E.hi) := by
    intro θ
    have vh0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
    refine Integrable.mul_bdd (c := E.vh) (g_integrable E θ) ((mf θ).comp G.eq.meas).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := G.W_abs θ (G.β x)
    have h2 : |E.v θ - G.β x| ≤ E.vh := by
      have := G.β_mem hx; have := E.vl_nonneg; have := E.v_lt
      cases θ <;> simp only [Prim.v] <;> rw [abs_le] <;> constructor <;> linarith
    calc _ ≤ 1 * E.vh * 1 := by gcongr; exact h0 _
      _ = _ := by ring
  have e1 := G.int_bids .l (mf .l)
  have e2 := G.int_bids .h (mf .h)
  simp only [Prim.v] at e1 e2 i
  rw [e1, e2]
  have key : ∀ x ∈ Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * φ (G.β x))
      = E.g .l x * (G.W .l (G.β x) * (E.vl - G.β x) * φ (G.β x))
        + E.odds * G.R * (E.g .h x * (G.W .h (G.β x) * (E.vh - G.β x) * φ (G.β x))) := by
    intro x hx; rw [L_g hx]; unfold V; ring
  rw [setIntegral_congr_fun measurableSet_Icc key, integral_add (i .l) ((i .h).const_mul _), integral_const_mul]
  have p1 := E.ρ_pos .l; have p2 := G.m_pos .l
  unfold R Prim.odds; field_simp

lemma surplus_nonneg {φ : ℝ → ℝ} (h0 : ∀ b, 0 ≤ φ b) :
    0 ≤ E.ρ .l * G.m .l * ∫ x in Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * φ (G.β x)) :=
  mul_nonneg (mul_pos (E.ρ_pos _) (G.m_pos _)).le (setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (E.g_pos .l x hx).le (mul_nonneg (G.V_nonneg hx) (h0 _)))

/-- total surplus -/
noncomputable def tot : ℝ := E.ρ .l * (E.vl * (1 - Real.exp (-G.m .l)) - G.rev .l)
  + E.ρ .h * (E.vh * (1 - Real.exp (-G.m .h)) - G.rev .h)

lemma W_int (θ) : Integrable (G.W θ) (G.ν θ) :=
  Integrable.of_bound (G.W_meas θ).aestronglyMeasurable 1 (.of_forall fun b => G.W_abs θ b)
lemma Wb_int (θ) : Integrable (fun b => G.W θ b * b) (G.ν θ) :=
  Integrable.of_bound ((G.W_meas θ).mul measurable_id).aestronglyMeasurable E.vh ((G.bid_ae θ).mono fun b hb => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_right (G.W_abs θ b) hb.1).trans (by rw [one_mul]; exact hb.2))

lemma tot_eq : G.tot = E.ρ .l * G.m .l * ∫ x in Icc E.lo E.hi, E.g .l x * G.V x (G.β x) := by
  have h := G.surplus (φ := fun _ => 1) measurable_const (by simp)
  simp only [mul_one] at h
  rw [h]
  have : ∀ θ (v : ℝ), G.m θ * ∫ b, G.W θ b * (v - b) ∂(G.ν θ) = v * (1 - Real.exp (-G.m θ)) - G.rev θ := by
    intro θ v
    rw [← G.mass_all, G.rev_eq]
    simp_rw [mul_sub]
    rw [integral_sub ((G.W_int θ).mul_const v) (G.Wb_int θ), integral_mul_const]; ring
  rw [this, this]; rfl
lemma tot_nonneg : 0 ≤ G.tot := by
  rw [tot_eq]
  exact mul_nonneg (mul_pos (E.ρ_pos _) (G.m_pos _)).le (setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (E.g_pos .l x hx).le (G.V_nonneg hx))

lemma F_le_one (θ p) : Real.exp (-G.Q θ p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [G.Q_nonneg θ p])

/-- revenue is at least `p` times the mass above `p` -/
lemma rev_ge (θ) {p : ℝ} (hp : 0 ≤ p) : p * (1 - Real.exp (-G.Q θ p)) ≤ G.rev θ := by
  rw [← G.mass, G.rev_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ (G.Wb_int θ) ((G.bid_ae θ).mono fun b hb => ?_)
  · refine Integrable.const_mul ?_ _
    exact Integrable.of_bound ((G.W_meas θ).mul (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable 1
      (.of_forall fun b => by
        rw [norm_mul, Real.norm_eq_abs]
        by_cases h : p < b <;> simp [h, G.W_abs])
  · have := (G.W_pos θ b).le
    dsimp only
    by_cases h : p < b
    · rw [indicator_of_mem (by exact h)]; nlinarith
    · rw [indicator_of_notMem (by exact h)]; simp; exact mul_nonneg this hb.1
lemma rev_nonneg (θ) : 0 ≤ G.rev θ := by simpa using G.rev_ge θ le_rfl

/-- the seller does not get more than the value -/
lemma rev_le : E.ρ .l * G.rev .l + E.ρ .h * G.rev .h ≤ E.Ev := by
  have h := G.tot_nonneg
  have h1 := mul_nonneg (mul_nonneg (E.ρ_pos .l).le E.vl_nonneg) (Real.exp_pos (-G.m .l)).le
  have h2 := mul_nonneg (mul_nonneg (E.ρ_pos .h).le (E.vl_nonneg.trans E.v_lt.le)) (Real.exp_pos (-G.m .h)).le
  unfold tot at h; unfold Prim.Ev; nlinarith
lemma tot_le : G.tot ≤ E.Ev := by
  have h1 := mul_nonneg (mul_nonneg (E.ρ_pos .l).le E.vl_nonneg) (Real.exp_pos (-G.m .l)).le
  have h2 := mul_nonneg (mul_nonneg (E.ρ_pos .h).le (E.vl_nonneg.trans E.v_lt.le)) (Real.exp_pos (-G.m .h)).le
  have h3 := mul_nonneg (E.ρ_pos .l).le (G.rev_nonneg .l)
  have h4 := mul_nonneg (E.ρ_pos .h).le (G.rev_nonneg .h)
  unfold tot Prim.Ev; nlinarith

/-- rationality over all bids above `T` -/
lemma ir_above (T : ℝ) : E.ρ .l * ((T - E.vl) * (1 - Real.exp (-G.Q .l T)))
    ≤ E.ρ .h * ((E.vh - T) * (1 - Real.exp (-G.Q .h T))) := by
  classical
  have mi : Measurable ((Ioi T).indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ioi
  have h := G.surplus (φ := (Ioi T).indicator fun _ => (1:ℝ)) mi
    (fun b => by by_cases h : T < b <;> simp [h])
  have h' := G.surplus_nonneg (φ := (Ioi T).indicator fun _ => (1:ℝ))
    (fun b => by by_cases h : T < b <;> simp [h])
  rw [h] at h'
  have key : ∀ θ (v : ℝ), G.m θ * ∫ b, G.W θ b * (v - b) * (Ioi T).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ)
      ≤ (v - T) * (1 - Real.exp (-G.Q θ T)) := by
    intro θ v
    rw [← G.mass, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ ?_ (.of_forall fun b => ?_)
    · have : Integrable (fun b => G.W θ b * (v - b)) (G.ν θ) := by
        simp_rw [mul_sub]; exact ((G.W_int θ).mul_const v).sub (G.Wb_int θ)
      exact this.mul_bdd (c := 1) mi.aestronglyMeasurable (.of_forall fun b => by by_cases h : T < b <;> simp [h])
    · exact ((G.W_int θ).mul_bdd (c := 1) mi.aestronglyMeasurable
        (.of_forall fun b => by by_cases h : T < b <;> simp [h])).const_mul _
    · have := (G.W_pos θ b).le
      dsimp only
      by_cases h : T < b
      · rw [indicator_of_mem (by exact h)]; nlinarith
      · rw [indicator_of_notMem (by exact h)]; simp
  have k1 := mul_le_mul_of_nonneg_left (key .l E.vl) (E.ρ_pos .l).le
  have k2 := mul_le_mul_of_nonneg_left (key .h E.vh) (E.ρ_pos .h).le
  nlinarith

/-- the winning mass of an atom -/
lemma P_W (θ b) : G.P θ b * G.W θ b = Real.exp (-G.Q θ b) * (1 - Real.exp (-G.P θ b)) := by
  unfold W jj; split_ifs with h
  · rw [h]; simp
  · field_simp

lemma ir_atom (T : ℝ) : E.ρ .l * ((T - E.vl) * (G.P .l T * G.W .l T))
    ≤ E.ρ .h * ((E.vh - T) * (G.P .h T * G.W .h T)) := by
  classical
  have h := G.surplus (φ := ({T} : Set ℝ).indicator fun _ => (1:ℝ)) (measurable_const.indicator (measurableSet_singleton T))
    (fun b => by by_cases h : b = T <;> simp [h])
  have h' := G.surplus_nonneg (φ := ({T} : Set ℝ).indicator fun _ => (1:ℝ))
    (fun b => by by_cases h : b = T <;> simp [h])
  rw [h] at h'
  have key : ∀ θ (v : ℝ), G.m θ * ∫ b, G.W θ b * (v - b) * ({T} : Set ℝ).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ)
      = (v - T) * (G.P θ T * G.W θ T) := by
    intro θ v
    have : (fun b => G.W θ b * (v - b) * ({T} : Set ℝ).indicator (fun _ => (1:ℝ)) b)
        = ({T} : Set ℝ).indicator fun _ => G.W θ T * (v - T) := by
      funext b; by_cases h : b = T
      · subst h; simp
      · simp [h]
    rw [this, integral_indicator (measurableSet_singleton T), setIntegral_const]
    unfold P; rw [smul_eq_mul]; ring
  rw [key, key] at h'; nlinarith
end Game
end LW
