import K1
import K2
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim}

/-- Total surplus in a game, written in terms of revenues. -/
lemma Game.tot_rev (G : Game E) :
    G.tot = E.ρ .l * (E.vl * (1 - Real.exp (-G.m .l)) - G.rev .l)
      + E.ρ .h * (E.vh * (1 - Real.exp (-G.m .h)) - G.rev .h) := by
  have h := G.surplus (φ := fun _ => 1) measurable_const (by simp)
  have e : ∀ θ, G.m θ * ∫ b, G.W θ b * (E.v θ - b) * 1 ∂(G.ν θ)
      = E.v θ * (1 - Real.exp (-G.m θ)) - G.rev θ := by
    intro θ
    have h1 : (fun b => G.W θ b * (E.v θ - b) * 1) = fun b => E.v θ * G.W θ b - G.W θ b * b := by
      funext b; ring
    rw [h1, integral_sub ((G.W_int θ).const_mul _) (G.Wb_int θ), integral_const_mul,
      mul_sub, ← mul_assoc, mul_comm (G.m θ) (E.v θ), mul_assoc, G.mass_all, G.rev_eq]
  have htot1 : G.tot = E.ρ .l * G.m .l * ∫ x in Icc E.lo E.hi, E.g .l x * (G.V x (G.β x) * 1) := by
    rw [G.tot_eq]; congr 1; exact integral_congr_ae (.of_forall fun x => by ring)
  rw [htot1, h]
  have el : G.m .l * ∫ b, G.W .l b * (E.vl - b) * 1 ∂(G.ν .l) = E.vl * (1 - Real.exp (-G.m .l)) - G.rev .l := e .l
  have eh : G.m .h * ∫ b, G.W .h b * (E.vh - b) * 1 ∂(G.ν .h) = E.vh * (1 - Real.exp (-G.m .h)) - G.rev .h := e .h
  rw [el, eh]

/-- `OmegaL` is strictly between 0 and 1 on `(v_l, Evtop r)`. -/
lemma OmegaL_pos_lt_one {r p : ℝ} (hr : 1 < E.gbar * r) (h1 : E.vl < p)
    (h2 : p < (E.vl + E.odds * E.gbar * r * E.vh) / (1 + E.odds * E.gbar * r)) :
    0 < OmegaL E r p ∧ OmegaL E r p < 1 := by
  have op := odds_pos (E := E)
  have c0 : 0 < E.odds * (E.gbar * r) := mul_pos op (by linarith)
  have hv : p < E.vh := by
    rw [lt_div_iff₀ (by linarith)] at h2
    have := E.v_lt
    nlinarith
  unfold OmegaL
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  have base_pos : 0 < 1 / (E.odds * E.gbar * r) * ((p - E.vl) / (E.vh - p)) := by
    have : 0 < E.odds * E.gbar * r := by linarith [show E.odds * E.gbar * r = E.odds * (E.gbar * r) by ring]
    exact mul_pos (one_div_pos.2 this) (div_pos (sub_pos.2 h1) (sub_pos.2 hv))
  have base_lt : 1 / (E.odds * E.gbar * r) * ((p - E.vl) / (E.vh - p)) < 1 := by
    rw [lt_div_iff₀ (by linarith)] at h2
    have : 0 < E.odds * E.gbar * r := by linarith [show E.odds * E.gbar * r = E.odds * (E.gbar * r) by ring]
    rw [one_div, inv_mul_eq_div, div_lt_one this, div_lt_iff₀ (sub_pos.2 hv)]
    linarith
  have exp_pos : 0 < 1 / (E.gbar * r - 1) := one_div_pos.2 (by linarith)
  exact ⟨Real.rpow_pos_of_pos base_pos _, Real.rpow_lt_one base_pos.le base_lt exp_pos⟩

lemma OmegaL_mem_Icc {r p : ℝ} (hr : 1 < E.gbar * r) : 0 ≤ OmegaL E r p ∧ OmegaL E r p ≤ 1 := by
  unfold OmegaL
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    have hpos_lt := OmegaL_pos_lt_one hr h1 h2
    unfold OmegaL at hpos_lt
    rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)] at hpos_lt
    exact ⟨hpos_lt.1.le, hpos_lt.2.le⟩

lemma OmegaL_tendsto_zero {r : ℝ} (hr : 1 < E.gbar * r) :
    Tendsto (fun p => OmegaL E r p) (𝓝[>] E.vl) (𝓝 0) := by
  have op := odds_pos (E := E)
  have c0 : 0 < E.odds * E.gbar * r := by
    have : 0 < E.odds * (E.gbar * r) := mul_pos op (by linarith)
    linarith
  have ev_gt : E.vl < (E.vl + E.odds * E.gbar * r * E.vh) / (1 + E.odds * E.gbar * r) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith [E.v_lt]
  have t_base : Tendsto (fun p => 1 / (E.odds * E.gbar * r) * ((p - E.vl) / (E.vh - p)))
      (𝓝[>] E.vl) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ => p - E.vl) (𝓝[>] E.vl) (𝓝 0) := by
      have ht : Tendsto (fun p : ℝ => p - E.vl) (𝓝 E.vl) (𝓝 (E.vl - E.vl)) :=
        tendsto_id.sub_const E.vl
      simpa using ht.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : ℝ => E.vh - p) (𝓝[>] E.vl) (𝓝 (E.vh - E.vl)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    have h3 := (h1.div h2 (sub_pos.2 E.v_lt).ne').const_mul (1 / (E.odds * E.gbar * r))
    simpa using h3
  have e0 : 0 < 1 / (E.gbar * r - 1) := one_div_pos.2 (by linarith)
  have t_pow : Tendsto (fun p => (1 / (E.odds * E.gbar * r) * ((p - E.vl) / (E.vh - p))) ^ (1 / (E.gbar * r - 1)))
      (𝓝[>] E.vl) (𝓝 0) := by
    have ht := ((Real.continuous_rpow_const e0.le).tendsto 0).comp t_base
    rw [Real.zero_rpow e0.ne'] at ht
    exact ht
  refine t_pow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ev_gt] with p hp
  unfold OmegaL
  rw [if_neg (not_le.2 hp.1), if_neg (not_le.2 hp.2)]

lemma Omega_meas (r : ℝ) (θ : State) : Measurable (fun p => Omega E r p θ) := by
  have hmL : Measurable (fun p => OmegaL E r p) := by
    unfold OmegaL
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Ici measurable_const ?_
    exact ((measurable_const.mul ((measurable_id.sub measurable_const).div
      (measurable_const.sub measurable_id))).pow_const _)
  cases θ
  · exact hmL.pow_const _
  · exact hmL

/-- **Corollary 1** from Items 1 and 2a. -/
theorem corollary1 (h1 : ItemOne) (h2 : ItemTwoA) : CorollaryOne := by
  intro E r S
  constructor
  · intro hr
    have h1S := h1 E r S hr
    have vh0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
    by_cases hrt : r = ⊤
    · subst hrt
      have htop := h1S.2 rfl
      refine ⟨fun θ => E.v θ, ?_, ?_, ?_, ?_⟩
      · intro θ
        have hF : ∀ p, p ≠ E.v θ →
            Tendsto (fun k => 1 - F E (S.m k) (S.β k) θ p) atTop
              (𝓝 (if p < E.v θ then 1 else 0)) := by
          intro p hp
          rcases hp.lt_or_gt with hlt | hgt
          · rw [if_pos hlt]; simpa using (htop θ p).1 hlt |>.const_sub 1
          · rw [if_neg (not_lt.2 hgt.le)]; simpa using (htop θ p).2 hgt |>.const_sub 1
        have hrev : Tendsto (fun k => (S.G k).rev θ) atTop (𝓝 (E.v θ)) := by
          have eq_lim : ∫ p in (0:ℝ)..E.vh, (if p < E.v θ then (1:ℝ) else 0) = E.v θ := by
            have hv0 : 0 ≤ E.v θ := by cases θ <;> simp [Prim.v, E.vl_nonneg, vh0]
            have hv1 : E.v θ ≤ E.vh := by cases θ <;> simp [Prim.v, E.v_lt.le]
            rw [intervalIntegral.integral_of_le vh0]
            have hset : Ioc 0 E.vh ∩ Iio (E.v θ) = Ioo 0 (E.v θ) := by
              ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
              constructor
              · intro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
              · intro ⟨a, c⟩; exact ⟨⟨a, c.le.trans hv1⟩, c⟩
            have hae : (fun p => if p < E.v θ then (1:ℝ) else 0) =ᵐ[volume.restrict (Ioc 0 E.vh)]
                (Iio (E.v θ)).indicator (fun _ => (1:ℝ)) := by
              refine .of_forall fun p => ?_
              by_cases h : p < E.v θ <;> simp [h]
            rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Iio, hset]
            simp [hv0]
          rw [← eq_lim]
          have hrev_eq : ∀ k, (S.G k).rev θ = ∫ p in Ioc (0:ℝ) E.vh, (1 - Real.exp (-(S.G k).Q θ p)) := by
            intro k
            rw [(S.G k).rev_layer θ, intervalIntegral.integral_of_le vh0]
          have hF_eq_rev : ∀ k, (S.G k).rev θ = ∫ p in Ioc (0:ℝ) E.vh, (1 - F E (S.m k) (S.β k) θ p) := by
            intro k; rw [hrev_eq k]; congr 1; funext p; rw [S.F_G]
          simp_rw [hrev_eq]
          rw [intervalIntegral.integral_of_le vh0]
          refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
          · intro k
            refine (measurable_const.sub ?_).aestronglyMeasurable
            exact Real.continuous_exp.measurable.comp ((S.G k).Q_anti θ).measurable.neg
          · exact integrableOn_const (by simp)
          · intro k
            refine .of_forall fun p => ?_
            rw [Real.norm_eq_abs]
            have h0 : 0 ≤ Real.exp (-(S.G k).Q θ p) := (Real.exp_pos _).le
            have h1' : Real.exp (-(S.G k).Q θ p) ≤ 1 := (S.G k).F_le_one θ p
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hne : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) E.vh)), p ≠ E.v θ := by
              rw [ae_iff]; simp
            exact hne.mono fun p hp => by
              have h := hF p hp
              simp_rw [S.F_G] at h
              exact h
        have := hrev.add (S.price_sub θ)
        simpa using this
      · unfold Prim.Ev; have := E.ρ_sum; have := E.ρ_pos .h; have := E.v_lt; dsimp [Prim.v]; nlinarith
      · unfold Prim.Ev; have := E.ρ_sum; have := E.ρ_pos .l; have := E.v_lt; dsimp [Prim.v]; nlinarith
      · unfold Prim.Ev; dsimp [Prim.v]
    · have h1r := one_lt_real hrt hr
      have hfin := h1S.1 hrt
      let P : State → ℝ := fun θ => ∫ p in Ioc (0:ℝ) E.vh, (1 - Omega E r.toReal p θ)
      have hrev : ∀ θ, Tendsto (fun k => (S.G k).rev θ) atTop (𝓝 (P θ)) := by
        intro θ
        have hrev_eq : ∀ k, (S.G k).rev θ = ∫ p in Ioc (0:ℝ) E.vh, (1 - Real.exp (-(S.G k).Q θ p)) := by
          intro k
          rw [(S.G k).rev_layer θ, intervalIntegral.integral_of_le vh0]
        simp_rw [hrev_eq]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
        · intro k
          refine (measurable_const.sub ?_).aestronglyMeasurable
          have hanti : Antitone (fun p => (S.G k).Q θ p) := (S.G k).Q_anti θ
          exact Real.continuous_exp.measurable.comp hanti.measurable.neg
        · exact integrableOn_const (by simp)
        · intro k
          refine .of_forall fun p => ?_
          rw [Real.norm_eq_abs]
          have h0 : 0 ≤ Real.exp (-(S.G k).Q θ p) := (Real.exp_pos _).le
          have h1' : Real.exp (-(S.G k).Q θ p) ≤ 1 := (S.G k).F_le_one θ p
          rw [abs_of_nonneg (by linarith)]; linarith
        · exact .of_forall fun p => by
            have h := (hfin θ p).const_sub 1
            simp_rw [S.F_G] at h
            exact h
      have hP : ∀ θ, Tendsto (fun k => price E (S.m k) (S.β k) θ) atTop (𝓝 (P θ)) := fun θ => by
        simpa using (hrev θ).add (S.price_sub θ)
      -- Total surplus tends to 0, giving ρ_l P_l + ρ_h P_h = E[v].
      have htot_lim : Tendsto (fun k => (S.G k).tot) atTop
          (𝓝 (E.Ev - (E.ρ .l * P .l + E.ρ .h * P .h))) := by
        have tl := (((tendsto_const_nhds (x := (1:ℝ))).sub (S.exp_m .l)).const_mul E.vl).sub (hrev .l) |>.const_mul (E.ρ .l)
        have th := (((tendsto_const_nhds (x := (1:ℝ))).sub (S.exp_m .h)).const_mul E.vh).sub (hrev .h) |>.const_mul (E.ρ .h)
        have h1' := (tl.add th).congr fun k => (S.G k).tot_rev.symm
        have heq : E.ρ .l * (E.vl * (1 - 0) - P .l) + E.ρ .h * (E.vh * (1 - 0) - P .h)
            = E.Ev - (E.ρ .l * P .l + E.ρ .h * P .h) := by unfold Prim.Ev; ring
        rwa [heq] at h1'
      have htot_le_zero : E.Ev - (E.ρ .l * P .l + E.ρ .h * P .h) ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε e0 => ?_
        have hOm := OmegaL_tendsto_zero (E := E) h1r
        have hOmh : Tendsto (fun p => OmegaL E r.toReal p ^ (E.gbar * r.toReal)) (𝓝[>] E.vl) (𝓝 0) := by
          have ht := ((Real.continuous_rpow_const (by linarith : (0:ℝ) ≤ E.gbar * r.toReal)).tendsto 0).comp hOm
          rw [Real.zero_rpow (by linarith : E.gbar * r.toReal ≠ 0)] at ht
          exact ht
        have hsum_t : Tendsto (fun p => E.ρ .l * (E.vl * OmegaL E r.toReal p)
            + E.ρ .h * (E.vh * OmegaL E r.toReal p ^ (E.gbar * r.toReal))) (𝓝[>] E.vl) (𝓝 0) := by
          simpa using ((hOm.const_mul E.vl).const_mul (E.ρ .l)).add
            ((hOmh.const_mul E.vh).const_mul (E.ρ .h))
        have hboth : ∀ᶠ p in 𝓝[>] E.vl, E.vl < p ∧
            E.ρ .l * (E.vl * OmegaL E r.toReal p)
              + E.ρ .h * (E.vh * OmegaL E r.toReal p ^ (E.gbar * r.toReal)) < ε / 2 :=
          Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi E.vl))
            (hsum_t.eventually (gt_mem_nhds (half_pos e0)))
        obtain ⟨p, hp_gt, hp_small⟩ := hboth.exists
        obtain ⟨q, _, hq_lim, hq_eq⟩ := q_lim S hrt h1r hp_gt
        have hD_lim : ∀ δ > 0, ∀ᶠ k in atTop, ∀ x ∈ Icc E.lo E.hi, (S.G k).V x ((S.G k).β x) ≤ δ := by
          intro δ d0
          have hc_lim : Tendsto (fun k => (S.G k).c) atTop (𝓝 (E.odds * (E.gbar * r.toReal))) :=
            (S.lam_lim hrt).const_mul E.odds
          set C := E.odds * (E.gbar * r.toReal) + 1
          have C0 : 0 < C := by
            have := odds_pos (E := E); positivity
          filter_upwards [Game.zp_ev S.hh (ω := δ / C) (div_pos d0 C0),
            hc_lim.eventually (ge_mem_nhds (show E.odds * (E.gbar * r.toReal) < C by linarith))] with k hz hc x hx
          have hhi := hz ((S.G k).β x) ((S.G k).eq.feasible x hx)
          have hmon : (S.G k).V x ((S.G k).β x) ≤ (S.G k).V E.hi ((S.G k).β x) := by
            have h0 : 0 ≤ E.odds * (S.G k).R * ((S.G k).W .h ((S.G k).β x) * (E.vh - (S.G k).β x)) := by
              have := odds_pos (E := E); have := (S.G k).R_pos; have := (S.G k).W_pos .h ((S.G k).β x)
              have := ((S.G k).β_mem hx).2; positivity
            have hL := L_le hx
            unfold Game.V
            have : E.L E.hi = E.gbar := rfl
            nlinarith
          have hVhi : (S.G k).V E.hi ((S.G k).β x) ≤ (S.G k).c * (δ / C) := by
            rw [Game.V_hi]
            have cp := (S.G k).c_pos
            have : (S.G k).W .h ((S.G k).β x) * (E.vh - (S.G k).β x) - (S.G k).W .l ((S.G k).β x) * ((S.G k).β x - E.vl) / (S.G k).c ≤ δ / C := by linarith [hhi]
            have := mul_le_mul_of_nonneg_left this cp.le
            have e : (S.G k).c * ((S.G k).W .h ((S.G k).β x) * (E.vh - (S.G k).β x) - (S.G k).W .l ((S.G k).β x) * ((S.G k).β x - E.vl) / (S.G k).c)
                = (S.G k).W .l ((S.G k).β x) * (E.vl - (S.G k).β x) + (S.G k).c * ((S.G k).W .h ((S.G k).β x) * (E.vh - (S.G k).β x)) := by
              field_simp; ring
            linarith
          have : (S.G k).c * (δ / C) ≤ δ := by
            calc (S.G k).c * (δ / C) ≤ C * (δ / C) := mul_le_mul_of_nonneg_right hc (div_pos d0 C0).le
              _ = δ := mul_div_cancel₀ δ C0.ne'
          linarith
        have δ0 : 0 < ε / (2 * E.ρ .l * (q + 1)) := by
          have := E.ρ_pos .l
          have : 0 ≤ q := ge_of_tendsto' hq_lim fun k => (S.G k).Q_nonneg .l p
          positivity
        have htot_bd : ∀ᶠ k in atTop, (S.G k).tot ≤ ε / 2 +
            (E.ρ .l * (E.vl * F E (S.m k) (S.β k) .l p) + E.ρ .h * (E.vh * F E (S.m k) (S.β k) .h p)) := by
          filter_upwards [hD_lim (ε / (2 * E.ρ .l * (q + 1))) δ0,
            hq_lim.eventually (ge_mem_nhds (show q < q + 1 by linarith))] with k hD hqle
          have hs := (S.G k).tot_split (p := p) hD
          rw [S.F_G, S.F_G]
          have h1' : E.ρ .l * (ε / (2 * E.ρ .l * (q + 1)) * (S.G k).Q .l p) ≤ ε / 2 := by
            have rl := E.ρ_pos .l
            calc E.ρ .l * (ε / (2 * E.ρ .l * (q + 1)) * (S.G k).Q .l p)
                ≤ E.ρ .l * (ε / (2 * E.ρ .l * (q + 1)) * (q + 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle δ0.le) rl.le
              _ = ε / 2 := by field_simp
          linarith
        have hRHS_lim : Tendsto (fun k => ε / 2 +
            (E.ρ .l * (E.vl * F E (S.m k) (S.β k) .l p) + E.ρ .h * (E.vh * F E (S.m k) (S.β k) .h p)))
            atTop (𝓝 (ε / 2 + (E.ρ .l * (E.vl * OmegaL E r.toReal p)
              + E.ρ .h * (E.vh * OmegaL E r.toReal p ^ (E.gbar * r.toReal))))) :=
          tendsto_const_nhds.add ((((hfin .l p).const_mul E.vl).const_mul (E.ρ .l)).add
            (((hfin .h p).const_mul E.vh).const_mul (E.ρ .h)))
        have := le_of_tendsto_of_tendsto htot_lim hRHS_lim htot_bd
        linarith
      have htot_nonneg : 0 ≤ E.Ev - (E.ρ .l * P .l + E.ρ .h * P .h) :=
        ge_of_tendsto' htot_lim fun k => (S.G k).tot_nonneg
      have hsum_eq : E.ρ .l * P .l + E.ρ .h * P .h = E.Ev := by linarith
      -- Show P .l < P .h strictly since Omega_l < Omega_h on (v_l, Evtop r).
      have hPl_lt_Ph : P .l < P .h := by
        have h_int : ∀ θ, IntegrableOn (fun p => 1 - Omega E r.toReal p θ) (Ioc (0:ℝ) E.vh) := fun θ => by
          refine Integrable.mono' (integrableOn_const (by simp [Real.volume_Ioc]) (C := (1:ℝ)))
            (measurable_const.sub (Omega_meas r.toReal θ)).aestronglyMeasurable ?_
          refine .of_forall fun p => ?_
          have hm := OmegaL_mem_Icc (E := E) h1r (p := p)
          rw [Real.norm_eq_abs]
          cases θ
          · change |1 - OmegaL E r.toReal p ^ (E.gbar * r.toReal)| ≤ 1
            have h0 : 0 ≤ OmegaL E r.toReal p ^ (E.gbar * r.toReal) := Real.rpow_nonneg hm.1 _
            have h1' : OmegaL E r.toReal p ^ (E.gbar * r.toReal) ≤ 1 := Real.rpow_le_one hm.1 hm.2 (by linarith)
            rw [abs_of_nonneg (by linarith)]; linarith
          · change |1 - OmegaL E r.toReal p| ≤ 1
            rw [abs_of_nonneg (by linarith)]; linarith
        change ∫ p in Ioc (0:ℝ) E.vh, (1 - Omega E r.toReal p .l) < ∫ p in Ioc (0:ℝ) E.vh, (1 - Omega E r.toReal p .h)
        rw [← sub_pos, ← integral_sub (h_int .h) (h_int .l)]
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have op := odds_pos (E := E)
          have ev_gt : E.vl < (E.vl + E.odds * E.gbar * r.toReal * E.vh) / (1 + E.odds * E.gbar * r.toReal) := by
            have : 0 < E.odds * (E.gbar * r.toReal) := mul_pos op (by linarith)
            rw [lt_div_iff₀ (by linarith)]; nlinarith [E.v_lt]
          have ev_lt : (E.vl + E.odds * E.gbar * r.toReal * E.vh) / (1 + E.odds * E.gbar * r.toReal) < E.vh := by
            have : 0 < E.odds * (E.gbar * r.toReal) := mul_pos op (by linarith)
            rw [div_lt_iff₀ (by linarith)]; nlinarith [E.v_lt]
          have hsub : Ioo E.vl ((E.vl + E.odds * E.gbar * r.toReal * E.vh) / (1 + E.odds * E.gbar * r.toReal)) ⊆
              Function.support (fun p => (1 - Omega E r.toReal p .h) - (1 - Omega E r.toReal p .l)) ∩ Ioc (0:ℝ) E.vh := by
            intro p hp
            have ⟨hp0, hp1⟩ := OmegaL_pos_lt_one (E := E) h1r hp.1 hp.2
            refine ⟨?_, ⟨E.vl_nonneg.trans_lt hp.1, hp.2.le.trans ev_lt.le⟩⟩
            change (1 - OmegaL E r.toReal p ^ (E.gbar * r.toReal)) - (1 - OmegaL E r.toReal p) ≠ 0
            have : OmegaL E r.toReal p ^ (E.gbar * r.toReal) < OmegaL E r.toReal p := by
              have := Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 h1r
              simpa using this
            linarith
          have hvol : 0 < volume (Ioo E.vl ((E.vl + E.odds * E.gbar * r.toReal * E.vh) / (1 + E.odds * E.gbar * r.toReal))) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
          exact hvol.trans_le (measure_mono hsub)
        · refine .of_forall fun p => ?_
          change 0 ≤ (1 - OmegaL E r.toReal p ^ (E.gbar * r.toReal)) - (1 - OmegaL E r.toReal p)
          have hm := OmegaL_mem_Icc (E := E) h1r (p := p)
          have : OmegaL E r.toReal p ^ (E.gbar * r.toReal) ≤ OmegaL E r.toReal p := by
            have := Real.rpow_le_rpow_of_exponent_ge' hm.1 hm.2 (by norm_num : (0:ℝ) ≤ 1) h1r.le
            simpa using this
          linarith
        · exact (h_int .h).sub (h_int .l)
      have hρs := E.ρ_sum
      have hρl := E.ρ_pos .l
      have hρh := E.ρ_pos .h
      refine ⟨P, hP, ?_, ?_, hsum_eq⟩
      · have h1' : (E.ρ .l + E.ρ .h) * P .l = P .l := by rw [hρs, one_mul]
        nlinarith
      · have h1' : (E.ρ .l + E.ρ .h) * P .h = P .h := by rw [hρs, one_mul]
        nlinarith
  · intro hr
    obtain ⟨b, hb, hprob, _, hsup⟩ := h2 E r S hr
    have hΔ := S.Δ_zero
    have vh0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
    have hUpDn : ∀ θ, Tendsto (fun k => (1 - (S.G k).Up θ (b k)) + (S.G k).Dn θ (b k)) atTop (𝓝 0) := by
      intro θ
      have h1' : Tendsto (fun k => 1 - ((S.G k).Up θ (b k) - (S.G k).Dn θ (b k))) atTop (𝓝 0) := by
        have := (hprob θ).const_sub 1
        rw [sub_self] at this
        refine this.congr fun k => ?_
        unfold Game.Up Game.Dn
        rw [S.F_G, S.Fleft_G, S.F_G]; rfl
      refine h1'.congr fun k => by ring
    constructor
    · have hrev_diff : Tendsto (fun k => (S.G k).rev .h - (S.G k).rev .l) atTop (𝓝 0) := by
        have hbd : Tendsto (fun k => 2 * S.Δ k + E.vh * (((1 - (S.G k).Up .h (b k)) + (S.G k).Dn .h (b k))
            + ((1 - (S.G k).Up .l (b k)) + (S.G k).Dn .l (b k)))) atTop (𝓝 0) := by
          simpa using (hΔ.const_mul 2).add (((hUpDn .h).add (hUpDn .l)).const_mul E.vh)
        refine squeeze_zero_norm (fun k => ?_) hbd
        rw [Real.norm_eq_abs, abs_le]
        have hu_h := (S.G k).rev_up .h (hb k)
        have hd_h := (S.G k).rev_dn .h (hb k)
        have hu_l := (S.G k).rev_up .l (hb k)
        have hd_l := (S.G k).rev_dn .l (hb k)
        have hu_h' : (S.G k).rev .h ≤ b k + S.Δ k + E.vh * (1 - (S.G k).Up .h (b k)) := hu_h
        have hd_h' : b k - S.Δ k - E.vh * (S.G k).Dn .h (b k) ≤ (S.G k).rev .h := hd_h
        have hu_l' : (S.G k).rev .l ≤ b k + S.Δ k + E.vh * (1 - (S.G k).Up .l (b k)) := hu_l
        have hd_l' : b k - S.Δ k - E.vh * (S.G k).Dn .l (b k) ≤ (S.G k).rev .l := hd_l
        have hp_uh : 0 ≤ E.vh * (1 - (S.G k).Up .h (b k)) := mul_nonneg vh0 (sub_nonneg.2 ((S.G k).Up_le .h (b k)))
        have hp_ul : 0 ≤ E.vh * (1 - (S.G k).Up .l (b k)) := mul_nonneg vh0 (sub_nonneg.2 ((S.G k).Up_le .l (b k)))
        have hp_dh : 0 ≤ E.vh * (S.G k).Dn .h (b k) := mul_nonneg vh0 ((S.G k).Dn_nonneg .h (b k))
        have hp_dl : 0 ≤ E.vh * (S.G k).Dn .l (b k) := mul_nonneg vh0 ((S.G k).Dn_nonneg .l (b k))
        constructor <;> linarith
      have := (hrev_diff.add (S.price_sub .h)).sub (S.price_sub .l)
      simpa using this
    · intro θ
      have hle_ev : ∀ ε > 0, ∀ᶠ k in atTop,
          price E (S.m k) (S.β k) θ ≤ b k + ε := by
        intro ε e0
        have herr : Tendsto (fun k => (price E (S.m k) (S.β k) θ - (S.G k).rev θ) + S.Δ k
            + E.vh * (1 - (S.G k).Up θ (b k))) atTop (𝓝 0) := by
          have hup0 : Tendsto (fun k => 1 - (S.G k).Up θ (b k)) atTop (𝓝 0) :=
            squeeze_zero (fun k => sub_nonneg.2 ((S.G k).Up_le θ _))
              (fun k => by linarith [(S.G k).Dn_nonneg θ (b k)]) (hUpDn θ)
          simpa using ((S.price_sub θ).add hΔ).add (hup0.const_mul E.vh)
        filter_upwards [herr.eventually (gt_mem_nhds e0)] with k hk
        have hu := (S.G k).rev_up θ (hb k)
        change (S.G k).rev θ ≤ b k + S.Δ k + E.vh * (1 - (S.G k).Up θ (b k)) at hu
        linarith
      have hbd_b : IsBoundedUnder (· ≤ ·) atTop b :=
        isBoundedUnder_of ⟨E.vh, fun k => (Game.bids_sub (S.Δ_nonneg k) (hb k)).2⟩
      have hcobd_b : IsCoboundedUnder (· ≤ ·) atTop b :=
        isCoboundedUnder_le_of_le atTop fun k => (Game.bids_sub (S.Δ_nonneg k) (hb k)).1
      refine le_of_forall_pos_le_add fun ε e0 => ?_
      refine (limsup_le_limsup (hle_ev ε e0) ?_ ?_).trans ?_
      · exact isCoboundedUnder_le_of_le atTop fun k => by
          rw [S.price_G]
          exact div_nonneg ((S.G k).rev_nonneg θ) (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos ((S.G k).m_pos θ)))).le
      · exact isBoundedUnder_of ⟨E.vh + ε, fun k => by linarith [(Game.bids_sub (S.Δ_nonneg k) (hb k)).2]⟩
      · refine le_of_forall_pos_le_add fun δ d0 => ?_
        have hlt_b : ∀ᶠ k in atTop, b k < limsup b atTop + δ :=
          eventually_lt_of_limsup_lt (by linarith) hbd_b
        have hle_bε : ∀ᶠ k in atTop, b k + ε ≤ limsup b atTop + ε + δ :=
          hlt_b.mono fun k hk => by linarith
        have h1' : limsup (fun k => b k + ε) atTop ≤ limsup b atTop + ε + δ :=
          limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := ε) fun k => by linarith [(Game.bids_sub (S.Δ_nonneg k) (hb k)).1]) hle_bε
        linarith [hsup]
end LW
