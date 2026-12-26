import M1
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable (E : Prim)

lemma g_integrable (θ : State) : IntegrableOn (E.g θ) (Icc E.lo E.hi) := by
  by_contra h
  have := E.g_int θ
  rw [integral_undef h] at this; exact zero_ne_one this

instance sig_prob (θ : State) : IsProbabilityMeasure (E.sig θ) := by
  constructor
  unfold Prim.sig
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (g_integrable E θ)
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => (E.g_pos θ x hx).le)), E.g_int]
  simp

lemma sig_int (θ : State) (f : ℝ → ℝ) : ∫ x, f x ∂(E.sig θ) = ∫ x in Icc E.lo E.hi, E.g θ x * f x := by
  unfold Prim.sig
  rw [integral_withDensity_eq_integral_toReal_smul (by exact (E.g_meas θ).ennreal_ofReal) (.of_forall fun x => by simp)]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp [ENNReal.toReal_ofReal (E.g_pos θ x hx).le]

lemma sig_mem (θ : State) : ∀ᵐ x ∂(E.sig θ), x ∈ Icc E.lo E.hi := by
  unfold Prim.sig
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

/-- a game with an equilibrium -/
structure Game where
  m : State → ℝ
  Δ : ℝ
  β : ℝ → ℝ
  m_pos : ∀ θ, 0 < m θ
  Δ_nonneg : 0 ≤ Δ
  Δ_grid : 0 < Δ → ∃ j : ℕ, E.vh = E.vl + j * Δ
  eq : Equilibrium E m Δ β

variable {E} (G : Game E)
namespace Game
/-- law of a bid -/
noncomputable def ν (θ : State) : Measure ℝ := law E G.β θ
instance (θ : State) : IsProbabilityMeasure (G.ν θ) :=
  (Measure.isProbabilityMeasure_map_iff G.eq.meas.aemeasurable).2 inferInstance
/-- mean number of bids above `b` -/
noncomputable def Q (θ : State) (b : ℝ) : ℝ := G.m θ * (G.ν θ).real (Ioi b)
/-- mean number of bids equal to `b` -/
noncomputable def P (θ : State) (b : ℝ) : ℝ := G.m θ * (G.ν θ).real {b}
/-- chance to win with bid `b` -/
noncomputable def W (θ : State) (b : ℝ) : ℝ := Real.exp (-G.Q θ b) * jj (G.P θ b)
/-- likelihood ratio of a signal -/
noncomputable def _root_.LW.Prim.L (E : Prim) (x : ℝ) : ℝ := E.g .h x / E.g .l x
noncomputable def R : ℝ := G.m .h / G.m .l
/-- payoff up to a positive factor that does not depend on the bid -/
noncomputable def V (x b : ℝ) : ℝ :=
  G.W .l b * (E.vl - b) + E.odds * E.L x * G.R * (G.W .h b * (E.vh - b))

lemma Q_nonneg (θ b) : 0 ≤ G.Q θ b := mul_nonneg (G.m_pos θ).le measureReal_nonneg
lemma P_nonneg (θ b) : 0 ≤ G.P θ b := mul_nonneg (G.m_pos θ).le measureReal_nonneg
lemma Qm_eq (θ b) : G.m θ * (G.ν θ).real (Ici b) = G.Q θ b + G.P θ b := by
  unfold Q P; rw [← mul_add]; congr 1
  rw [← measureReal_union (by simp) (measurableSet_singleton b), Ioi_union_left]
lemma jj_pos {x : ℝ} (hx : 0 ≤ x) : 0 < jj x := (Real.exp_pos _).trans_le (exp_le_jj hx)
lemma W_pos (θ b) : 0 < G.W θ b := mul_pos (Real.exp_pos _) (jj_pos (G.P_nonneg θ b))
lemma W_le (θ b) : G.W θ b ≤ Real.exp (-G.Q θ b) := by
  have := mul_le_mul_of_nonneg_left (jj_le_one (G.P_nonneg θ b)) (Real.exp_pos (-G.Q θ b)).le
  simpa [W] using this
lemma W_ge (θ b) : Real.exp (-(G.Q θ b + G.P θ b)) ≤ G.W θ b := by
  have := mul_le_mul_of_nonneg_left (exp_le_jj (G.P_nonneg θ b)) (Real.exp_pos (-G.Q θ b)).le
  rwa [← Real.exp_add, show -G.Q θ b + -G.P θ b = -(G.Q θ b + G.P θ b) by ring] at this
lemma W_le_one (θ b) : G.W θ b ≤ 1 :=
  (G.W_le θ b).trans (Real.exp_le_one_iff.2 (by linarith [G.Q_nonneg θ b]))
lemma win_W (θ b) : pexp (G.m θ) (G.ν θ) (win b) = G.W θ b := pexp_win (G.m_pos θ) b
lemma payoff_W (θ) (v b : ℝ) : pexp (G.m θ) (G.ν θ) (payoff v b) = G.W θ b * (v - b) := by
  have : payoff v b = fun n y => (v - b) * win b n y := by
    funext n y; unfold payoff win; split_ifs <;> ring
  rw [this, pexp_mul, win_W, mul_comm]
lemma F_eq (θ p) : F E G.m G.β θ p = Real.exp (-G.Q θ p) := by
  classical
  unfold F; rw [← show pexp (G.m θ) (G.ν θ) (le1 p) = Real.exp (-G.Q θ p) from pexp_le p]
  congr 1; funext n y; rw [le1_eq]
  by_cases h : ∀ i, y i ≤ p
  · rw [if_pos h, if_neg (by push Not; exact h)]
  · rw [if_neg h, if_pos (by push Not at h; exact h)]
lemma Fleft_eq (θ p) : Fleft E G.m G.β θ p = Real.exp (-(G.Q θ p + G.P θ p)) := by
  classical
  unfold Fleft; rw [← Qm_eq, ← show pexp (G.m θ) (G.ν θ) (lt1 p) = _ from pexp_lt p]
  congr 1; funext n y; rw [lt1_eq]
  by_cases h : ∀ i, y i < p
  · rw [if_pos h, if_neg (by push Not; exact h)]
  · rw [if_neg h, if_pos (by push Not at h; exact h)]

/-- best reply in closed form -/
theorem best {x b : ℝ} (hx : x ∈ Icc E.lo E.hi) (hb : b ∈ E.bids G.Δ) : G.V x b ≤ G.V x (G.β x) := by
  have h := G.eq.best x hx b hb
  have a1 := E.g_pos .h x hx
  have a2 := E.g_pos .l x hx
  have a3 := E.ρ_pos .h
  have a4 := E.ρ_pos .l
  have a5 := G.m_pos .h
  have a6 := G.m_pos .l
  have key : ∀ c, U E G.m G.β x c
      = (E.ρ .l * E.g .l x * G.m .l / (E.ρ .l * E.g .l x * G.m .l + E.ρ .h * E.g .h x * G.m .h)) * G.V x c := by
    intro c
    unfold U
    rw [show pexp (G.m .l) (law E G.β .l) (payoff E.vl c) = _ from G.payoff_W .l E.vl c,
      show pexp (G.m .h) (law E G.β .h) (payoff E.vh c) = _ from G.payoff_W .h E.vh c]
    unfold post V Prim.odds Prim.L R
    field_simp
  rw [key, key] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- all bids are between 0 and `v_h` -/
lemma bids_sub {Δ b : ℝ} (hΔ : 0 ≤ Δ) (hb : b ∈ E.bids Δ) : 0 ≤ b ∧ b ≤ E.vh := by
  have := E.vl_nonneg; have := E.v_lt
  unfold Prim.bids at hb
  split_ifs at hb with h
  · exact hb
  · rcases hb with hb | ⟨h1, j, hj, rfl⟩
    · exact ⟨hb.1, by linarith [hb.2]⟩
    · have : (0:ℝ) ≤ j * Δ := by positivity
      exact ⟨by linarith, h1⟩
end Game
end LW
