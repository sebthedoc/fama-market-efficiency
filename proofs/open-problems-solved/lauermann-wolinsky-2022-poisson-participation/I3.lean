import G4
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LW

/-- the `k`-th game of a sequence -/
noncomputable def Seq.game {E : Prim} {r : ℝ≥0∞} (S : Seq E r) (k : ℕ) : Game E :=
  ⟨S.m k, S.Δ k, S.β k, S.m_pos k, S.Δ_nonneg k, S.Δ_grid k, S.eq k⟩
lemma Seq.F_game {E : Prim} {r : ℝ≥0∞} (S : Seq E r) (k : ℕ) (θ : State) (p : ℝ) :
    F E (S.m k) (S.β k) θ p = Real.exp (-(S.game k).Q θ p) := (S.game k).F_eq θ p

lemma jj_as_int (p : ℝ) : jj p = ∫ t in (0:ℝ)..1, Real.exp (-(p * t)) := by
  unfold jj; split_ifs with h
  · simp [h]
  · have key : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => -Real.exp (-(p * t)) / p) (Real.exp (-(p * t))) t := by
      intro t _
      have h0 : HasDerivAt (fun t : ℝ => p * t) p t := by simpa using (hasDerivAt_id t).const_mul p
      have h1 : HasDerivAt (fun t : ℝ => -(p * t)) (-p) t := h0.neg
      have h2 := (h1.exp.neg).div_const p
      have e : Real.exp (-(p * t)) = -(Real.exp (-(p * t)) * -p) / p := by rw [eq_div_iff h]; ring
      rw [e]; exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_one, mul_zero, neg_zero, Real.exp_zero]; ring

lemma exp_shift {s u v : ℝ} (s0 : 0 ≤ s) (u0 : 0 ≤ u) (h : v ≤ (1 + s) * u) :
    Real.exp (-u) - s ≤ Real.exp (-v) := by
  have a : Real.exp (-((1 + s) * u)) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
  have b : Real.exp (-((1 + s) * u)) = Real.exp (-u) * Real.exp (-(s * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have c : 1 - s * u ≤ Real.exp (-(s * u)) := by linarith [Real.add_one_le_exp (-(s * u))]
  have e : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have d : u * Real.exp (-u) ≤ 1 := by nlinarith [Real.add_one_le_exp u, Real.exp_pos (-u)]
  have f := mul_le_mul_of_nonneg_left c (Real.exp_pos (-u)).le
  have g := mul_le_mul_of_nonneg_left d s0
  rw [b] at a; nlinarith

/-- a feasible bid just above `p` -/
lemma bid_near (E : Prim) {Δ p D : ℝ} (Δ0 : 0 ≤ Δ) (hD : Δ < D) (p0 : 0 ≤ p) (hp : p + D ≤ E.vh) :
    ∃ b ∈ E.bids Δ, p < b ∧ b ≤ p + D := by
  have D0 : 0 < D := Δ0.trans_lt hD
  unfold Prim.bids
  split_ifs with h
  · exact ⟨p + D, ⟨by linarith, hp⟩, by linarith, le_rfl⟩
  · have Δp : 0 < Δ := lt_of_le_of_ne Δ0 (Ne.symm h)
    by_cases h1 : p + D ≤ E.vl
    · exact ⟨p + D, .inl ⟨by linarith, h1⟩, by linarith, le_rfl⟩
    push Not at h1
    by_cases h2 : p < E.vl
    · exact ⟨E.vl, .inl ⟨E.vl_nonneg, le_rfl⟩, h2, h1.le⟩
    push Not at h2
    have q0 : 0 ≤ (p + D - E.vl) / Δ := div_nonneg (by linarith) Δ0
    have f1 := (le_div_iff₀ Δp).1 (Nat.floor_le q0)
    have f2 := (div_lt_iff₀ Δp).1 (Nat.lt_floor_add_one ((p + D - E.vl) / Δ))
    refine ⟨E.vl + (⌊(p + D - E.vl) / Δ⌋₊ : ℝ) * Δ, .inr ⟨by linarith, _, ?_, rfl⟩, by nlinarith, by linarith⟩
    exact (Nat.one_le_floor_iff _).2 ((one_le_div Δp).2 (by linarith))

variable {E : Prim} (G : Game E)
namespace Game

lemma W_eq (θ b) : G.W θ b = ∫ t in (0:ℝ)..1, Real.exp (-(G.Q θ b + G.P θ b * t)) := by
  unfold W; rw [jj_as_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show Real.exp _ * Real.exp _ = Real.exp _
  rw [← Real.exp_add]; congr 1; ring

/-- when the ratio at the top is at most `1 + s`, a bid wins in state `h` nearly as often as in state `l` -/
lemma W_cmp {s : ℝ} (s0 : 0 ≤ s) (hs : G.lam ≤ 1 + s) (b : ℝ) : G.W .l b - s ≤ G.W .h b := by
  have q : G.Q .h b ≤ G.lam * G.Q .l b := G.ratio_le measurableSet_Ioi
  have p : G.P .h b ≤ G.lam * G.P .l b := G.ratio_le (measurableSet_singleton b)
  have q0 := G.Q_nonneg .l b
  have p0 := G.P_nonneg .l b
  have ii : ∀ θ, IntervalIntegrable (fun t : ℝ => Real.exp (-(G.Q θ b + G.P θ b * t))) volume 0 1 :=
    fun θ => Continuous.intervalIntegrable (by fun_prop) _ _
  have e : G.W .l b - s = ∫ t in (0:ℝ)..1, (Real.exp (-(G.Q .l b + G.P .l b * t)) - s) := by
    rw [intervalIntegral.integral_sub (ii .l) intervalIntegrable_const, ← W_eq]; simp
  rw [e, G.W_eq .h]
  refine intervalIntegral.integral_mono_on zero_le_one ((ii .l).sub intervalIntegrable_const) (ii .h) fun t ht => ?_
  have pt := mul_nonneg p0 ht.1
  refine exp_shift s0 (by linarith) ?_
  have h1 := mul_le_mul_of_nonneg_right p ht.1
  have h2 := mul_le_mul_of_nonneg_right hs (add_nonneg q0 pt)
  nlinarith

lemma F_le_W (θ) {p b : ℝ} (h : p < b) : Real.exp (-G.Q θ p) ≤ G.W θ b :=
  (Real.exp_le_exp.2 (neg_le_neg (G.Q_step θ h))).trans (G.W_ge θ b)

/-- a bid below `E[v]` cannot win often when the ratio at the top is near 1 -/
lemma low {ε s τ b : ℝ} (s0 : 0 ≤ s) (hs : G.lam ≤ 1 + s) (hτ : |1 / G.c - 1 / E.odds| ≤ τ)
    (hb : b ∈ E.bids G.Δ) (hbE : b ≤ E.Ev)
    (z : G.W .h b * (E.vh - b) ≤ ε + G.W .l b * (b - E.vl) / G.c) :
    G.W .l b * (E.Ev - b) ≤ ε + s * E.vh + τ * E.vh := by
  obtain ⟨b0, b1⟩ := bids_sub G.Δ_nonneg hb
  have v0 := E.vl_nonneg; have v1 := E.v_lt
  have w0 := (G.W_pos .l b).le
  have w1 := G.W_le_one .l b
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have ρh := E.ρ_pos .h; have ρl := E.ρ_pos .l; have ρs := E.ρ_sum
  have A := mul_le_mul_of_nonneg_right (G.W_cmp s0 hs b) (sub_nonneg.2 b1)
  have B : (b - E.vl) * (1 / G.c - 1 / E.odds) ≤ E.vh * τ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ?_ hτ (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have C : (E.vh - b) - (b - E.vl) * (1 / E.odds) = (E.Ev - b) / E.ρ .h := by
    unfold Prim.odds Prim.Ev
    have : E.ρ .l = 1 - E.ρ .h := by linarith
    have n : (1 - E.ρ .h) ≠ 0 := by rw [← this]; exact ρl.ne'
    rw [this]; field_simp; ring
  have D : E.Ev - b ≤ (E.Ev - b) / E.ρ .h := by
    rw [le_div_iff₀ ρh]; nlinarith
  have B' := mul_le_mul_of_nonneg_left B w0
  have D' := mul_le_mul_of_nonneg_left D w0
  have e1 : G.W .l b * (b - E.vl) / G.c = G.W .l b * ((b - E.vl) * (1 / G.c)) := by ring
  have t1 : s * (E.vh - b) ≤ s * E.vh := mul_le_mul_of_nonneg_left (by linarith) s0
  have t2 : G.W .l b * (E.vh * τ) ≤ E.vh * τ := by
    have := mul_nonneg (show 0 ≤ E.vh by linarith) τ0
    nlinarith
  rw [← C] at D'; rw [e1] at z
  nlinarith

/-- below `v_l` the surplus is large unless the bid never wins -/
lemma low_vl {b : ℝ} (hb : b ∈ E.bids G.Δ) (hbv : b ≤ E.vl) :
    E.ρ .l * G.m .l * (G.W .l b * (E.vl - b)) ≤ E.Ev := by
  refine le_trans ?_ G.tot_le
  rw [tot_eq]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (E.ρ_pos _) (G.m_pos _)).le
  have e : G.W .l b * (E.vl - b) = ∫ x in Icc E.lo E.hi, E.g .l x * (G.W .l b * (E.vl - b)) := by
    rw [integral_mul_const, E.g_int, one_mul]
  rw [e]
  refine setIntegral_mono_on ((g_integrable E .l).mul_const _) G.gV_int measurableSet_Icc fun x hx => ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (G.best hx hb)) (E.g_pos .l x hx).le
  have := mul_nonneg (mul_nonneg (mul_nonneg (odds_pos (E := E)).le (L_pos hx).le) G.R_pos.le)
    (mul_nonneg (G.W_pos .h b).le (sub_nonneg.2 (bids_sub G.Δ_nonneg hb).2))
  unfold V; linarith

/-- revenue against two levels -/
lemma rev_levels (θ) {q p : ℝ} (q0 : 0 ≤ q) (qp : q ≤ p) :
    q * (1 - Real.exp (-G.Q θ q)) + (p - q) * (1 - Real.exp (-G.Q θ p)) ≤ G.rev θ := by
  have ind : ∀ c : ℝ, Integrable (fun b => G.W θ b * (Ioi c).indicator (fun _ => (1:ℝ)) b) (G.ν θ) := fun c =>
    Integrable.of_bound ((G.W_meas θ).mul (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable 1
      (.of_forall fun b => by
        rw [norm_mul, Real.norm_eq_abs]
        by_cases h : c < b <;> simp [h, G.W_abs])
  rw [← G.mass, ← G.mass, G.rev_eq, mul_left_comm, mul_left_comm (p - q), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((ind q).const_mul _) ((ind p).const_mul _)]
  refine integral_mono_ae (((ind q).const_mul _).add ((ind p).const_mul _)) (G.Wb_int θ)
    ((G.bid_ae θ).mono fun b hb => ?_)
  have w := (G.W_pos θ b).le
  dsimp only
  by_cases h1 : p < b
  · rw [indicator_of_mem (show b ∈ Ioi q from qp.trans_lt h1), indicator_of_mem (show b ∈ Ioi p from h1)]
    nlinarith
  · rw [indicator_of_notMem (show b ∉ Ioi p from h1)]
    by_cases h2 : q < b
    · rw [indicator_of_mem (show b ∈ Ioi q from h2)]; nlinarith
    · rw [indicator_of_notMem (show b ∉ Ioi q from h2)]; simp; exact mul_nonneg w hb.1

/-- rationality over the bids in `(p, T]` -/
lemma ir_between {p T : ℝ} (hpT : p ≤ T) :
    E.ρ .l * ((p - E.vl) * (Real.exp (-G.Q .l T) - Real.exp (-G.Q .l p)))
      ≤ E.ρ .h * ((E.vh - p) * (Real.exp (-G.Q .h T) - Real.exp (-G.Q .h p))) := by
  classical
  have mi : ∀ c : ℝ, Measurable ((Ioi c).indicator fun _ => (1:ℝ)) := fun c =>
    measurable_const.indicator measurableSet_Ioi
  have b1 : ∀ b, |(Ioc p T).indicator (fun _ => (1:ℝ)) b| ≤ 1 := fun b => by
    by_cases h : b ∈ Ioc p T
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  have b0 : ∀ b, 0 ≤ (Ioc p T).indicator (fun _ => (1:ℝ)) b := fun b => indicator_nonneg (fun _ _ => zero_le_one) b
  have mI : Measurable ((Ioc p T).indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ioc
  have h := G.surplus mI b1
  have h' := G.surplus_nonneg b0
  rw [h] at h'
  have ii : ∀ θ (c : ℝ), Integrable (fun b => G.W θ b * (Ioi c).indicator (fun _ => (1:ℝ)) b) (G.ν θ) := fun θ c =>
    (G.W_int θ).mul_bdd (c := 1) (mi c).aestronglyMeasurable
      (.of_forall fun b => by by_cases h : c < b <;> simp [h])
  have spl : ∀ b, (Ioc p T).indicator (fun _ => (1:ℝ)) b
      = (Ioi p).indicator (fun _ => (1:ℝ)) b - (Ioi T).indicator (fun _ => (1:ℝ)) b := by
    intro b
    by_cases h1 : p < b <;> by_cases h2 : b ≤ T
    · simp [indicator, h1, h2, not_lt.2 h2]
    · simp [indicator, h1, h2, not_le.1 h2]
    · simp [indicator, h1, not_lt.2 h2]
    · exact absurd (hpT.trans_lt (not_le.1 h2)) h1
  have key : ∀ θ (v : ℝ), G.m θ * ∫ b, G.W θ b * (v - b) * (Ioc p T).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ)
      ≤ (v - p) * (Real.exp (-G.Q θ T) - Real.exp (-G.Q θ p)) := by
    intro θ v
    have e : Real.exp (-G.Q θ T) - Real.exp (-G.Q θ p)
        = G.m θ * ∫ b, G.W θ b * (Ioc p T).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ) := by
      simp_rw [spl, mul_sub]
      rw [integral_sub (ii θ p) (ii θ T), mul_sub, G.mass, G.mass]; ring
    rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (G.m_pos θ).le
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ ?_ (.of_forall fun b => ?_)
    · have : Integrable (fun b => G.W θ b * (v - b)) (G.ν θ) := by
        simp_rw [mul_sub]; exact ((G.W_int θ).mul_const v).sub (G.Wb_int θ)
      exact this.mul_bdd (c := 1) mI.aestronglyMeasurable (.of_forall fun b => by rw [Real.norm_eq_abs]; exact b1 b)
    · exact ((G.W_int θ).mul_bdd (c := 1) mI.aestronglyMeasurable
        (.of_forall fun b => by rw [Real.norm_eq_abs]; exact b1 b)).const_mul _
    · have := (G.W_pos θ b).le
      dsimp only
      by_cases h : b ∈ Ioc p T
      · rw [indicator_of_mem h]; nlinarith [h.1]
      · rw [indicator_of_notMem h]; simp
  have k1 := mul_le_mul_of_nonneg_left (key .l E.vl) (E.ρ_pos .l).le
  have k2 := mul_le_mul_of_nonneg_left (key .h E.vh) (E.ρ_pos .h).le
  linarith
end Game

lemma Ev_pos : 0 < E.Ev := by
  have := E.ρ_pos .l; have := E.ρ_pos .h; have := E.vl_nonneg; have := E.v_lt
  unfold Prim.Ev
  have := mul_pos (E.ρ_pos .h) (E.vl_nonneg.trans_lt E.v_lt)
  have := mul_nonneg (E.ρ_pos .l).le E.vl_nonneg
  linarith
lemma Ev_lt : E.Ev < E.vh := by
  have := mul_pos (E.ρ_pos .l) (sub_pos.2 E.v_lt); have := E.ρ_sum
  have e : E.ρ .h = 1 - E.ρ .l := by linarith
  unfold Prim.Ev; rw [e]; nlinarith

lemma squeeze0 {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (h : ∀ η > 0, ∀ᶠ k in atTop, f k ≤ η) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε ε0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  linarith [hN n hn.le]

/-- if nothing is left below `E[v]`, nothing is left above -/
lemma above_Ev {r : ℝ≥0∞} (S : Seq E r)
    (h : ∀ θ, ∀ p < E.Ev, Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0)) (θ : State) {p : ℝ}
    (hp : E.Ev < p) : Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 1) := by
  have E0 := Ev_pos (E := E)
  have s : Tendsto (fun k => 1 - F E (S.m k) (S.β k) θ p) atTop (𝓝 0) := by
    refine squeeze0 (fun k => ?_) fun η η0 => ?_
    · rw [S.F_game]; linarith [(S.game k).F_le_one θ p]
    have ρ0 := E.ρ_pos θ
    set K := (p - E.Ev) * E.ρ θ * η with hK
    have K0 : 0 < K := by have := sub_pos.2 hp; positivity
    set q := max 0 (E.Ev - K / 2) with hq
    have q0 : 0 ≤ q := le_max_left _ _
    have qE : q < E.Ev := max_lt E0 (by linarith)
    have qK : E.Ev - q ≤ K / 2 := by linarith [le_max_right 0 (E.Ev - K / 2)]
    have t : Tendsto (fun k => q * (E.ρ .l * F E (S.m k) (S.β k) .l q + E.ρ .h * F E (S.m k) (S.β k) .h q))
        atTop (𝓝 0) := by
      simpa using (((h .l q qE).const_mul (E.ρ .l)).add ((h .h q qE).const_mul (E.ρ .h))).const_mul q
    filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < K / 2 by linarith))] with k hk
    simp only [S.F_game] at hk ⊢
    have a1 := mul_le_mul_of_nonneg_left ((S.game k).rev_levels .l q0 (qE.trans hp).le) (E.ρ_pos .l).le
    have a2 := mul_le_mul_of_nonneg_left ((S.game k).rev_levels .h q0 (qE.trans hp).le) (E.ρ_pos .h).le
    have a3 := (S.game k).rev_le
    have ρs := E.ρ_sum
    have pq : 0 < p - q := by linarith
    have c1 := mul_nonneg (mul_nonneg pq.le (E.ρ_pos .l).le) (sub_nonneg.2 ((S.game k).F_le_one .l p))
    have c2 := mul_nonneg (mul_nonneg pq.le (E.ρ_pos .h).le) (sub_nonneg.2 ((S.game k).F_le_one .h p))
    have sumq : E.ρ .l * q + E.ρ .h * q = q := by rw [← add_mul, ρs, one_mul]
    have tot : (p - q) * E.ρ .l * (1 - Real.exp (-(S.game k).Q .l p))
        + (p - q) * E.ρ .h * (1 - Real.exp (-(S.game k).Q .h p)) ≤ K := by nlinarith
    have one : (p - q) * E.ρ θ * (1 - Real.exp (-(S.game k).Q θ p)) ≤ K := by
      cases θ
      · linarith
      · linarith
    have mono : (p - E.Ev) * E.ρ θ * (1 - Real.exp (-(S.game k).Q θ p))
        ≤ (p - q) * E.ρ θ * (1 - Real.exp (-(S.game k).Q θ p)) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 ((S.game k).F_le_one θ p))
      exact mul_le_mul_of_nonneg_right (by linarith) ρ0.le
    have pos : 0 < (p - E.Ev) * E.ρ θ := mul_pos (sub_pos.2 hp) ρ0
    exact le_of_mul_le_mul_left (by rw [← hK]; linarith) pos
  simpa using s.const_sub 1

lemma F_neg {r : ℝ≥0∞} (S : Seq E r) (θ : State) {p : ℝ} (hp : p < 0) :
    Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0) := by
  have e : ∀ k, F E (S.m k) (S.β k) θ p = Real.exp (-S.m k θ) := by
    intro k
    rw [S.F_game]; congr 2
    show S.m k θ * ((S.game k).ν θ).real (Ioi p) = S.m k θ
    have h1 : (Ioi p : Set ℝ) =ᵐ[(S.game k).ν θ] univ :=
      eventuallyEq_univ.2 (((S.game k).bid_ae θ).mono fun b hb => hp.trans_le hb.1)
    rw [measureReal_congr h1, probReal_univ, mul_one]
  simp_rw [e]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (S.m_top θ)

lemma F_mono (G : Game E) (θ : State) {p q : ℝ} (h : p ≤ q) : Real.exp (-G.Q θ p) ≤ Real.exp (-G.Q θ q) :=
  Real.exp_le_exp.2 (neg_le_neg (G.Q_anti θ h))

/-- in every regime nothing is left below `v_l`, state `l` -/
theorem below_vl {r : ℝ≥0∞} (S : Seq E r) {p : ℝ} (hp : p < E.vl) :
    Tendsto (fun k => F E (S.m k) (S.β k) .l p) atTop (𝓝 0) := by
  by_cases p0 : p < 0
  · exact F_neg S .l p0
  push Not at p0
  set b := (p + E.vl) / 2 with hb
  have b1 : p < b := by linarith
  have b2 : b < E.vl := by linarith
  have v1 := E.v_lt
  have mem : ∀ k, b ∈ E.bids (S.Δ k) := by
    intro k; unfold Prim.bids; split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, b2.le⟩
  refine squeeze0 (fun k => by rw [S.F_game]; positivity) fun η η0 => ?_
  have ρ0 := E.ρ_pos .l
  have d0 : 0 < E.vl - b := by linarith
  filter_upwards [(S.m_top .l).eventually_ge_atTop (E.Ev / (E.ρ .l * (E.vl - b) * η))] with k hk
  rw [S.F_game]
  refine ((S.game k).F_le_W .l b1).trans ?_
  have h := (S.game k).low_vl (mem k) b2.le
  rw [div_le_iff₀ (by positivity)] at hk
  have m0 : 0 < S.m k .l := S.m_pos k .l
  have h' : E.ρ .l * S.m k .l * ((S.game k).W .l b * (E.vl - b)) ≤ E.Ev := h
  have pos : 0 < S.m k .l * (E.ρ .l * (E.vl - b)) := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  nlinarith

theorem item3 : ItemThree := by
  intro E r S hr
  have gp := gbar_pos (E := E)
  have op := odds_pos (E := E)
  have vh0 : 0 < E.vh := E.vl_nonneg.trans_lt E.v_lt
  have rt : r ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.mul_top (by simpa using gp)] at hr
    exact ENNReal.top_ne_one hr
  have lim : Tendsto (fun k => (S.game k).lam) atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal rt).comp S.ratio
    have h2 : E.gbar * r.toReal = 1 := by
      have := congrArg ENNReal.toReal hr
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal gp.le, ENNReal.toReal_one] at this
    rw [← h2]
    refine (h1.const_mul E.gbar).congr fun k => ?_
    show E.gbar * (ENNReal.ofReal (S.m k .h / S.m k .l)).toReal = E.gbar * (S.m k .h / S.m k .l)
    rw [ENNReal.toReal_ofReal (div_pos (S.m_pos k .h) (S.m_pos k .l)).le]
  have limc : Tendsto (fun k => |1 / (S.game k).c - 1 / E.odds|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (S.game k).c) atTop (𝓝 E.odds) := by
      simpa [Game.c] using lim.const_mul E.odds
    have h2 := ((tendsto_const_nhds (x := (1:ℝ))).div h1 op.ne').sub_const (1 / E.odds)
    simpa using h2.abs
  have below : ∀ θ, ∀ p < E.Ev, Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0) := by
    intro θ p hp
    by_cases p0 : p < 0
    · exact F_neg S θ p0
    push Not at p0
    have Ev1 := Ev_lt (E := E)
    set D := (E.Ev - p) / 2 with hD
    have D0 : 0 < D := by linarith
    refine squeeze0 (fun k => by rw [S.F_game]; positivity) fun η η0 => ?_
    set K := E.vh * (1 / E.odds + 1) with hK
    have K0 : 0 < K := by positivity
    set η1 := D * η / (D + K) with hη
    have η10 : 0 < η1 := by positivity
    have e1 : η1 * (D + K) = D * η := by rw [hη]; field_simp
    set s := D * η1 / (3 * E.vh) with hs
    have s0 : 0 < s := by positivity
    have e2 : s * E.vh = D * η1 / 3 := by rw [hs]; field_simp
    obtain ⟨M, hM⟩ := Game.zp (E := E) (ε := D * η1 / 3) (by positivity)
    filter_upwards [(S.m_top .h).eventually_ge_atTop M, lim.eventually (gt_mem_nhds (show (1:ℝ) < 1 + s by linarith)),
      limc.eventually (gt_mem_nhds (show (0:ℝ) < min s 1 from lt_min s0 one_pos)),
      S.Δ_zero.eventually (gt_mem_nhds D0)] with k h1 h2 h3 h4
    obtain ⟨b, hb, pb, bD⟩ := bid_near E (S.Δ_nonneg k) h4 p0 (by linarith)
    have hbE : b ≤ E.Ev := by linarith
    have z := hM (S.game k) h1 b hb
    have L := (S.game k).low s0.le h2.le (h3.le.trans (min_le_left _ _)) hb hbE z
    have w0 := ((S.game k).W_pos .l b).le
    have wh0 := ((S.game k).W_pos .h b).le
    have DE : D ≤ E.Ev - b := by linarith
    have L1 : (S.game k).W .l b ≤ η1 := by
      have := mul_le_mul_of_nonneg_left DE w0
      refine le_of_mul_le_mul_right ?_ D0
      nlinarith
    have η1η : η1 ≤ η := by
      refine le_of_mul_le_mul_right ?_ (show 0 < D + K by positivity)
      rw [e1]; nlinarith
    rw [S.F_game]
    refine ((S.game k).F_le_W θ pb).trans ?_
    cases θ
    · have c1 : (b - E.vl) * (1 / (S.game k).c) ≤ K := by
        have cp : 0 < 1 / (S.game k).c := one_div_pos.2 (S.game k).c_pos
        have : 1 / (S.game k).c ≤ 1 / E.odds + 1 := by
          have := (le_abs_self _).trans (h3.le.trans (min_le_right _ _)); linarith
        have v0 := E.vl_nonneg
        calc (b - E.vl) * (1 / (S.game k).c) ≤ E.vh * (1 / (S.game k).c) :=
              mul_le_mul_of_nonneg_right (by linarith) cp.le
          _ ≤ K := mul_le_mul_of_nonneg_left this vh0.le
      have c2 : (S.game k).W .l b * (b - E.vl) / (S.game k).c ≤ η1 * K := by
        rw [mul_div_assoc, div_eq_mul_one_div (b - E.vl)]
        exact (mul_le_mul_of_nonneg_left c1 w0).trans (mul_le_mul_of_nonneg_right L1 K0.le)
      have c3 := mul_le_mul_of_nonneg_left (show D ≤ E.vh - b by linarith) wh0
      refine le_of_mul_le_mul_right ?_ D0
      nlinarith [mul_pos D0 η10]
    · exact L1.trans η1η
  exact fun θ p => ⟨fun hp => below θ p hp, fun hp => above_Ev S below θ hp⟩

/-- item 1 for `r = ∞` -/
theorem item1_top (S : Seq E ⊤) (θ : State) (p : ℝ) :
    (p < E.v θ → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 0)) ∧
    (E.v θ < p → Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 1)) := by
  have gp := gbar_pos (E := E)
  have op := odds_pos (E := E)
  have v0 := E.vl_nonneg; have v1 := E.v_lt
  have vh0 : 0 < E.vh := v0.trans_lt v1
  have ρl := E.ρ_pos .l; have ρh := E.ρ_pos .h
  have limR : Tendsto (fun k => S.m k .h / S.m k .l) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [S.ratio.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := B)))] with k hk
    exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos (S.m_pos k .h) (S.m_pos k .l))).1 hk).le
  have limc : Tendsto (fun k => (S.game k).c) atTop atTop :=
    ((limR.const_mul_atTop gp).const_mul_atTop op).congr fun k => rfl
  have hbelow : ∀ q < E.vh, Tendsto (fun k => F E (S.m k) (S.β k) .h q) atTop (𝓝 0) := by
    intro q hq
    by_cases p0 : q < 0
    · exact F_neg S .h p0
    push Not at p0
    set D := (E.vh - q) / 2 with hD
    have D0 : 0 < D := by linarith
    refine squeeze0 (fun k => by rw [S.F_game]; positivity) fun η η0 => ?_
    obtain ⟨M, hM⟩ := Game.zp (E := E) (ε := D * η / 2) (by positivity)
    filter_upwards [(S.m_top .h).eventually_ge_atTop M, limc.eventually_ge_atTop (2 * E.vh / (D * η)),
      S.Δ_zero.eventually (gt_mem_nhds D0)] with k h1 h2 h4
    obtain ⟨b, hb, pb, bD⟩ := bid_near E (S.Δ_nonneg k) h4 p0 (by linarith)
    have z := hM (S.game k) h1 b hb
    rw [S.F_game]
    refine ((S.game k).F_le_W .h pb).trans ?_
    have cp := (S.game k).c_pos
    have w0 := ((S.game k).W_pos .l b).le
    have w1 := (S.game k).W_le_one .l b
    have wh0 := ((S.game k).W_pos .h b).le
    have t : (S.game k).W .l b * (b - E.vl) / (S.game k).c ≤ D * η / 2 := by
      rw [div_le_iff₀ (by positivity)] at h2
      rw [div_le_iff₀ cp]
      have : (S.game k).W .l b * (b - E.vl) ≤ E.vh := by
        by_cases hh : b ≤ E.vl
        · have := mul_nonneg w0 (sub_nonneg.2 hh); nlinarith
        · push Not at hh; nlinarith
      nlinarith
    have c3 := mul_le_mul_of_nonneg_left (show D ≤ E.vh - b by linarith) wh0
    refine le_of_mul_le_mul_right ?_ D0
    nlinarith
  cases θ
  · refine ⟨hbelow p, fun hp => ?_⟩
    have hp' : E.vh < p := hp
    refine tendsto_const_nhds.congr fun k => ?_
    rw [S.F_game]
    have : (S.game k).Q .h p = 0 := by
      unfold Game.Q
      have h1 : (Ioi p : Set ℝ) =ᵐ[(S.game k).ν .h] (∅ : Set ℝ) :=
        eventuallyEq_empty.2 (((S.game k).bid_ae .h).mono fun b hb h => by
          have : p < b := h
          linarith [hb.2])
      rw [measureReal_congr h1, measureReal_empty, mul_zero]
    rw [this]; simp
  · refine ⟨fun hp => below_vl S hp, fun hp => ?_⟩
    have hp' : E.vl < p := hp
    have s : Tendsto (fun k => 1 - F E (S.m k) (S.β k) .l p) atTop (𝓝 0) := by
      refine squeeze0 (fun k => ?_) fun η η0 => ?_
      · rw [S.F_game]; linarith [(S.game k).F_le_one .l p]
      -- a level `T` near `v_h`
      set a := min (p - E.vl) ((E.vh - E.vl) / 2) with ha
      have a0 : 0 < a := lt_min (by linarith) (by linarith)
      have a1 : a ≤ p - E.vl := min_le_left _ _
      have a2 : a ≤ (E.vh - E.vl) / 2 := min_le_right _ _
      set d := min ((E.vh - E.vl) / 2) (E.ρ .l * a * η / 2 / E.ρ .h) with hd
      have d0 : 0 < d := lt_min (by linarith) (by positivity)
      have d1 : d ≤ (E.vh - E.vl) / 2 := min_le_left _ _
      have d2 : E.ρ .h * d ≤ E.ρ .l * a * η / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_right ((E.vh - E.vl) / 2) (E.ρ .l * a * η / 2 / E.ρ .h)) ρh.le
        rwa [mul_div_cancel₀ _ ρh.ne'] at this
      have t := (hbelow (E.vh - d) (by linarith)).const_mul (E.ρ .h * E.vh)
      rw [mul_zero] at t
      filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < E.ρ .l * a * η / 2 by positivity))] with k hk
      rw [S.F_game] at hk ⊢
      set T := E.vh - d with hT
      set q := E.vl + a with hq
      have qT : q ≤ T := by linarith
      have i1 := (S.game k).ir_above T
      have i2 := (S.game k).ir_between qT
      have l1 := (S.game k).F_le_one .l T
      have l2 := (S.game k).F_le_one .h T
      have l3 := Real.exp_pos (-(S.game k).Q .h q)
      have l4 := Real.exp_pos (-(S.game k).Q .h T)
      have l5 := F_mono (S.game k) .l qT
      have l6 := F_mono (S.game k) .l (show q ≤ p by linarith)
      have l7 := F_mono (S.game k) .h qT
      have j1 : E.ρ .l * (a * (1 - Real.exp (-(S.game k).Q .l T))) ≤ E.ρ .h * d := by
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show a ≤ T - E.vl by linarith)
          (sub_nonneg.2 l1)) ρl.le) (i1.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ ρh.le
        have : E.vh - T = d := by rw [hT]; ring
        rw [this]; nlinarith
      have j2 : E.ρ .l * (a * (Real.exp (-(S.game k).Q .l T) - Real.exp (-(S.game k).Q .l q)))
          ≤ E.ρ .h * E.vh * Real.exp (-(S.game k).Q .h T) := by
        have e : q - E.vl = a := by rw [hq]; ring
        rw [e] at i2
        refine i2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ρh.le
        exact mul_le_mul (by linarith) (by linarith) (by linarith) vh0.le
      have pos : 0 < E.ρ .l * a := by positivity
      refine le_of_mul_le_mul_left ?_ pos
      have m1 := mul_le_mul_of_nonneg_left l6 pos.le
      nlinarith
    simpa using s.const_sub 1
end LW
#print axioms LW.item3
#print axioms LW.item1_top
#print axioms LW.below_vl
