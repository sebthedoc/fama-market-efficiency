import K0
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim}
namespace Game
variable (G : Game E)
/-- the height at which the mass above falls to `a` -/
lemma crit (θ : State) {a p : ℝ} (a0 : 0 ≤ a) (hp : a < G.Q θ p) : ∃ q, p < q ∧ G.Q θ q ≤ a ∧ a ≤ G.Q θ q + G.P θ q := by
  have m0 := G.m_pos θ
  set S := {b | a < G.Q θ b}
  have bd : BddAbove S := ⟨E.vh, fun b hb => by
    by_contra hc; push Not at hc
    have hb' : a < G.Q θ b := hb
    rw [G.Q_vh θ hc.le] at hb'; linarith⟩
  set q := sSup S
  have q1 : G.Q θ q ≤ a := by
    refine le_of_tendsto ((lim_Ioi (G.ν θ) q).const_mul (G.m θ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra hc; push Not at hc
    exact absurd (le_csSup bd (show y ∈ S from hc)) (not_le.2 hy)
  refine ⟨q, ?_, q1, ?_⟩
  · by_contra hc; push Not at hc
    linarith [G.Q_anti θ hc]
  · rw [← G.Qm_eq]
    refine ge_of_tendsto ((lim_Ici (G.ν θ) q).const_mul (G.m θ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨b, hb, h⟩ := exists_lt_of_lt_csSup ⟨p, hp⟩ (show y < q from hy)
    have hb' : a < G.Q θ b := hb
    refine hb'.le.trans ((G.Q_anti θ h.le).trans ?_)
    exact mul_le_mul_of_nonneg_left (measureReal_mono Ioi_subset_Ici_self) m0.le

/-- distribution function one step above `b` -/
noncomputable def Up (θ : State) (b : ℝ) : ℝ := Real.exp (-G.Q θ (b + G.Δ))
/-- distribution function one step below `b` (left limit if there is no grid) -/
noncomputable def Dn (θ : State) (b : ℝ) : ℝ :=
  if G.Δ = 0 then Real.exp (-(G.Q θ b + G.P θ b)) else Real.exp (-G.Q θ (b - G.Δ))
lemma Up_le (θ b) : G.Up θ b ≤ 1 := G.F_le_one θ _
lemma Dn_nonneg (θ b) : 0 ≤ G.Dn θ b := by unfold Dn; split_ifs <;> positivity
lemma Dn_le (θ b) : G.Dn θ b ≤ 1 := by
  unfold Dn; split_ifs
  · rw [Real.exp_le_one_iff]; linarith [G.Q_nonneg θ b, G.P_nonneg θ b]
  · exact G.F_le_one θ _

/-- a bid at which almost all mass lies, at finite means -/
theorem pool_pt {ε ω : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (hz : ∀ b ∈ E.bids G.Δ, ε ≤ Real.exp (-(G.Q .h b + G.P .h b)) → 1 - ε < Real.exp (-G.Q .l b))
    (hl : G.lam ≤ 1) (hm : -Real.log ε < G.m .h) : ∃ b ∈ E.bids G.Δ, ∀ θ, 1 - ε ≤ G.Up θ b ∧ G.Dn θ b ≤ ε := by
  have a0 : 0 < -Real.log ε := by rw [neg_pos]; exact Real.log_neg e0 e1
  set a := -Real.log ε with ha
  have ea : Real.exp (-a) = ε := by rw [ha, neg_neg, Real.exp_log e0]
  obtain ⟨q, _, q1, q2⟩ := G.crit .h (a := a) (p := -1) a0.le (by rw [G.Q_neg .h (by norm_num)]; exact hm)
  have q0 : 0 ≤ q := by
    by_contra hc; push Not at hc
    rw [G.Q_neg .h hc] at q1; linarith
  have qv : q ≤ E.vh := by
    by_contra hc; push Not at hc
    have := G.Q_step .h hc
    rw [G.Q_vh .h le_rfl] at this; linarith
  have lo : ∀ θ, Real.exp (-(G.Q θ q + G.P θ q)) ≤ ε := by
    have s : G.Q .h q + G.P .h q ≤ G.Q .l q + G.P .l q := by
      rw [← G.Qm_eq, ← G.Qm_eq]
      refine (G.ratio_le measurableSet_Ici).trans ?_
      have := mul_le_mul_of_nonneg_right hl (mul_nonneg (G.m_pos .l).le (measureReal_nonneg (μ := G.ν .l) (s := Ici q)))
      linarith
    intro θ; rw [← ea]; refine Real.exp_le_exp.2 ?_
    cases θ <;> linarith
  have up : ∀ b ∈ E.bids G.Δ, q < b → ∀ θ, 1 - ε ≤ Real.exp (-G.Q θ b) := by
    intro b hb h
    have := hz b hb (by rw [← ea]; refine Real.exp_le_exp.2 ?_; linarith [G.Q_step .h h])
    have s : G.Q .h b ≤ G.Q .l b := (G.Q_ratio b).trans (by have := mul_le_mul_of_nonneg_right hl (G.Q_nonneg .l b); linarith)
    intro θ; cases θ
    · exact this.le.trans (Real.exp_le_exp.2 (by linarith))
    · exact this.le
  have up' : ∀ e > 0, G.Δ ≤ e → ∀ θ, 1 - ε ≤ Real.exp (-G.Q θ (q + e)) := by
    intro e he hD θ
    rcases qv.lt_or_eq with h | h
    · obtain ⟨b, hb, b1, b2⟩ := G.next q0 h he hD
      exact (up b hb b1 θ).trans (Real.exp_le_exp.2 (neg_le_neg (G.Q_anti θ b2)))
    · rw [G.Q_vh θ (by linarith)]; simp; linarith
  by_cases hD : G.Δ = 0
  · refine ⟨q, by unfold Prim.bids; rw [if_pos hD]; exact ⟨q0, qv⟩, fun θ => ⟨?_, by unfold Dn; rw [if_pos hD]; exact lo θ⟩⟩
    unfold Up; rw [hD, add_zero]
    have t : Tendsto (fun y => Real.exp (-G.Q θ y)) (𝓝[>] q) (𝓝 (Real.exp (-G.Q θ q))) :=
      (Real.continuous_exp.tendsto _).comp ((lim_Ioi (G.ν θ) q).const_mul (G.m θ)).neg
    refine ge_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have := up' (y - q) (sub_pos.2 hy) (by rw [hD]; exact (sub_pos.2 hy).le) θ
    rwa [add_sub_cancel] at this
  · have D0 : 0 < G.Δ := lt_of_le_of_ne G.Δ_nonneg (Ne.symm hD)
    have dn : ∀ b ≤ q, ∀ θ, G.Dn θ b ≤ ε := fun b hb θ => by
      unfold Dn; rw [if_neg hD]
      exact (Real.exp_le_exp.2 (neg_le_neg (G.Q_step θ (by linarith)))).trans (lo θ)
    rcases lt_or_ge q E.vl with h | h
    · exact ⟨q, by unfold Prim.bids; rw [if_neg hD]; exact .inl ⟨q0, h.le⟩, fun θ => ⟨up' _ D0 le_rfl θ, dn q le_rfl θ⟩⟩
    · set j := ⌊(q - E.vl) / G.Δ⌋₊ with hj
      have q0 : 0 ≤ (q - E.vl) / G.Δ := div_nonneg (by linarith) D0.le
      have j1 : j * G.Δ ≤ q - E.vl := by rw [← le_div_iff₀ D0]; exact Nat.floor_le q0
      have j2 : q - E.vl < (j + 1) * G.Δ := by rw [← div_lt_iff₀ D0]; exact Nat.lt_floor_add_one _
      obtain ⟨n, hn⟩ := G.Δ_grid D0
      have hb : E.vl + j * G.Δ ∈ E.bids G.Δ := by
        unfold Prim.bids; rw [if_neg hD]
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0]; exact .inl ⟨by simpa using E.vl_nonneg, by simp⟩
        · exact .inr ⟨by linarith, j, h0, rfl⟩
      refine ⟨_, hb, fun θ => ⟨?_, dn _ (by linarith) θ⟩⟩
      unfold Up
      rcases qv.lt_or_eq with h' | h'
      · refine up _ ?_ (by linarith) θ
        have jn : j + 1 ≤ n := by
          have : (j:ℝ) * G.Δ < n * G.Δ := by linarith
          have := lt_of_mul_lt_mul_right this D0.le
          exact_mod_cast this
        have jn' : ((j:ℝ) + 1) * G.Δ ≤ n * G.Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast jn) D0.le
        unfold Prim.bids; rw [if_neg hD]
        exact .inr ⟨by linarith, j + 1, by omega, by push_cast; ring⟩
      · rw [G.Q_vh θ (by linarith)]; simp; linarith

lemma rev_dn (θ) {b : ℝ} (hb : b ∈ E.bids G.Δ) : b - G.Δ - E.vh * G.Dn θ b ≤ G.rev θ := by
  have bb := bids_sub G.Δ_nonneg hb
  have d0 := G.Dn_nonneg θ b
  have d1 := G.Dn_le θ b
  have D0 := G.Δ_nonneg
  have key : (b - G.Δ) * (1 - G.Dn θ b) ≤ G.rev θ := by
    rcases lt_or_ge (b - G.Δ) 0 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.2 d1); linarith [G.rev_nonneg θ]
    by_cases hD : G.Δ = 0
    · unfold Dn; rw [if_pos hD, hD, sub_zero]
      rcases bb.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; exact G.rev_nonneg θ
      have t : Tendsto (fun p : ℝ => p * (1 - Real.exp (-(G.Q θ b + G.P θ b)))) (𝓝[<] b) (𝓝 (b * (1 - Real.exp (-(G.Q θ b + G.P θ b))))) :=
        (Continuous.tendsto (by fun_prop) b).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto t ?_
      filter_upwards [Ioo_mem_nhdsLT h0] with p hp
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.1.le) (G.rev_ge θ hp.1.le)
      have := Real.exp_le_exp.2 (neg_le_neg (G.Q_step θ hp.2)); linarith
    · unfold Dn; rw [if_neg hD]; exact G.rev_ge θ h
  nlinarith
lemma rev_up (θ) {b : ℝ} (hb : b ∈ E.bids G.Δ) : G.rev θ ≤ b + G.Δ + E.vh * (1 - G.Up θ b) :=
  G.rev_upper θ (add_nonneg (bids_sub G.Δ_nonneg hb).1 G.Δ_nonneg)
end Game

/-- one sequence for all errors -/
lemma diag {s : ℕ → Set ℝ} {f : ℕ → ℝ → ℝ} (hne : ∀ k, (s k).Nonempty) (h0 : ∀ k b, 0 ≤ f k b)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∃ b ∈ s k, f k b ≤ ε) : ∃ b : ℕ → ℝ, (∀ k, b k ∈ s k) ∧ Tendsto (fun k => f k (b k)) atTop (𝓝 0) := by
  have : ∀ k : ℕ, ∃ b ∈ s k, f k b < sInf (f k '' s k) + 1 / ((k:ℝ) + 1) := fun k => by
    obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := exists_lt_of_csInf_lt ((hne k).image (f k))
      (show sInf (f k '' s k) < sInf (f k '' s k) + 1 / ((k:ℝ) + 1) by have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                                                                       linarith)
    exact ⟨b, hb, h⟩
  choose b hb hf using this
  refine ⟨b, hb, tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le (h0 k _), fun a ha => ?_⟩⟩
  filter_upwards [h (a/2) (by linarith), (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (show 0 < a/2 by linarith))] with k k1 k2
  obtain ⟨b', hb', h'⟩ := k1
  have := csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact h0 k x⟩ (mem_image_of_mem (f k) hb')
  linarith [hf k]

variable {r : ℝ≥0∞} (S : Seq E r)
lemma pool_seq (h : ENNReal.ofReal E.gbar * r < 1) : ∃ b : ℕ → ℝ, (∀ k, b k ∈ E.bids (S.Δ k)) ∧
    ∀ θ, Tendsto (fun k => (S.G k).Up θ (b k)) atTop (𝓝 1) ∧ Tendsto (fun k => (S.G k).Dn θ (b k)) atTop (𝓝 0) := by
  obtain ⟨hr, h1⟩ := lt_one_real h
  obtain ⟨b, hb, t⟩ := diag (s := fun k => E.bids (S.Δ k))
    (f := fun k b => (1 - (S.G k).Up .h b) + (1 - (S.G k).Up .l b) + (S.G k).Dn .h b + (S.G k).Dn .l b)
    (fun k => ⟨E.vl, (S.G k).vl_bid⟩)
    (fun k b => by linarith [(S.G k).Up_le .h b, (S.G k).Up_le .l b, (S.G k).Dn_nonneg .h b, (S.G k).Dn_nonneg .l b]) (by
      intro ε e0
      have d0 : 0 < min (ε/4) (1/2) := lt_min (by linarith) (by norm_num)
      have d1 : min (ε/4) (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
      obtain ⟨ω, w0, hω⟩ := Game.pool (E := E) d0 d1 (l := (1 + E.gbar * r.toReal) / 2) (by linarith)
      filter_upwards [Game.zp_ev S.hh w0, (S.lam_lim hr).eventually (ge_mem_nhds (show _ < (1 + E.gbar * r.toReal) / 2 by linarith)),
        S.hh.eventually_gt_atTop (-Real.log (min (ε/4) (1/2)))] with k k1 k2 k3
      obtain ⟨b, hb, h⟩ := (S.G k).pool_pt (ω := ω) d0 d1 (hω _ k1 k2) (by linarith) k3
      have := min_le_left (ε/4) (1/2)
      exact ⟨b, hb, by linarith [(h .h).1, (h .l).1, (h .h).2, (h .l).2]⟩)
  refine ⟨b, hb, fun θ => ⟨?_, ?_⟩⟩
  · have : Tendsto (fun k => 1 - (S.G k).Up θ (b k)) atTop (𝓝 0) := squeeze_zero (fun k => sub_nonneg.2 ((S.G k).Up_le θ _)) (fun k => by
      have := (S.G k).Up_le .h (b k); have := (S.G k).Up_le .l (b k); have := (S.G k).Dn_nonneg .h (b k); have := (S.G k).Dn_nonneg .l (b k)
      cases θ <;> linarith) t
    simpa using this.const_sub 1
  · exact squeeze_zero (fun k => (S.G k).Dn_nonneg θ _) (fun k => by
      have := (S.G k).Up_le .h (b k); have := (S.G k).Up_le .l (b k); have := (S.G k).Dn_nonneg .h (b k); have := (S.G k).Dn_nonneg .l (b k)
      cases θ <;> linarith) t

/-- **Item 2a** -/
theorem item2a : ItemTwoA := by
  intro E r S h
  obtain ⟨hr, h1⟩ := lt_one_real h
  obtain ⟨b, hb, t⟩ := pool_seq S h
  have bb := fun k => Game.bids_sub (S.Δ_nonneg k) (hb k)
  have bdA : IsBoundedUnder (· ≤ ·) atTop b := isBoundedUnder_of ⟨E.vh, fun k => (bb k).2⟩
  have bdB : IsBoundedUnder (· ≥ ·) atTop b := isBoundedUnder_of ⟨0, fun k => (bb k).1⟩
  refine ⟨b, hb, fun θ => ?_, ?_, ?_⟩
  · have := (t θ).1.sub (t θ).2
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    unfold Game.Up Game.Dn
    rw [S.F_G, S.Fleft_G, S.F_G]; rfl
  · refine le_of_forall_lt fun p hp => ?_
    obtain ⟨p₂, h2, h2'⟩ := exists_between hp
    obtain ⟨p', hp1, hp2⟩ := exists_between h2'
    refine h2.trans_le (le_liminf_of_le bdA.isCoboundedUnder_ge ?_)
    have big : ∀ᶠ k in atTop, Real.log 2 < (S.G k).Q .l p' := by
      rcases lt_or_ge p' E.vl with hv | hv
      · exact Game.below S.hl hv _
      · unfold Prim.Evtop at hp2; rw [if_neg hr] at hp2
        have o := odds_pos (E := E)
        have gb := gbar_pos (E := E)
        have as : E.odds * E.gbar * r.toReal = E.odds * (E.gbar * r.toReal) := by ring
        rw [as] at hp2
        have c0' : 0 ≤ E.odds * (E.gbar * r.toReal) := by positivity
        rw [lt_div_iff₀ (by linarith)] at hp2
        have c0 : 0 < E.odds * (E.gbar * r.toReal) := by
          rcases c0'.eq_or_lt with h | h
          · rw [← h] at hp2; linarith
          · exact h
        set c := E.odds * (E.gbar * r.toReal)
        have hv' : p' < E.vh := by
          by_contra hc; push Not at hc
          have := mul_le_mul_of_nonneg_left hc c0.le; linarith [E.v_lt]
        have h' : 0 + (p' + 0 - E.vl) / c < E.vh - p' - 0 := by
          rw [zero_add, add_zero, sub_zero, div_lt_iff₀ c0]; linarith
        obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e + (p' + e - E.vl) / c < E.vh - p' - e ∧ p' + e < E.vh := by
          have t1 : Tendsto (fun e : ℝ => e + (p' + e - E.vl) / c) (𝓝[>] 0) (𝓝 (0 + (p' + 0 - E.vl) / c)) :=
            (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
          have t2 : Tendsto (fun e : ℝ => E.vh - p' - e) (𝓝[>] 0) (𝓝 (E.vh - p' - 0)) :=
            (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
          obtain ⟨e, h1, h2⟩ := ((t1.eventually_lt t2 h').and (Ioo_mem_nhdsGT (show (0:ℝ) < E.vh - p' by linarith))).exists
          exact ⟨e, h2.1, h1, by linarith [h2.2]⟩
        refine Game.U_ev S.hh S.hD (Λ := fun _ => 1) (fun _ => le_rfl) ((S.lam_lim hr).eventually (ge_mem_nhds h1)) (E.vl_nonneg.trans hv) e0 e2 ?_
        have t1 : Tendsto (fun k => e + (p' + e - E.vl) / (S.G k).c) atTop (𝓝 (e + (p' + e - E.vl) / c)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div ((S.lam_lim hr).const_mul _) c0.ne')
        filter_upwards [t1.eventually (gt_mem_nhds e1)] with k hk; simpa using hk
    filter_upwards [big, (t .l).1.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)), S.Δ_zero.eventually (gt_mem_nhds (sub_pos.2 hp1))] with k k1 k2 k3
    by_contra hc; push Not at hc
    have : (S.G k).Q .l p' ≤ (S.G k).Q .l (b k + S.Δ k) := (S.G k).Q_anti .l (by linarith)
    have : Real.exp (-(S.G k).Q .l (b k + S.Δ k)) < 1/2 := by
      rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      exact Real.exp_lt_exp.2 (by linarith)
    exact absurd k2 (not_lt.2 this.le)
  · refine le_of_forall_pos_le_add fun ε e0 => limsup_le_of_le bdB.isCoboundedUnder_le ?_
    have z : Tendsto (fun k => S.Δ k + E.vh * (E.ρ .l * (S.G k).Dn .l (b k) + E.ρ .h * (S.G k).Dn .h (b k))) atTop (𝓝 0) := by
      have := S.Δ_zero.add ((((t .l).2.const_mul (E.ρ .l)).add ((t .h).2.const_mul (E.ρ .h))).const_mul E.vh)
      simpa using this
    filter_upwards [z.eventually (gt_mem_nhds e0)] with k hk
    have a1 := mul_le_mul_of_nonneg_left ((S.G k).rev_dn .l (hb k)) (E.ρ_pos .l).le
    have a2 := mul_le_mul_of_nonneg_left ((S.G k).rev_dn .h (hb k)) (E.ρ_pos .h).le
    have a3 := (S.G k).rev_le
    have a4 := E.ρ_sum
    change E.ρ .l * (b k - S.Δ k - _) ≤ _ at a1
    change E.ρ .h * (b k - S.Δ k - _) ≤ _ at a2
    have : (E.ρ .l + E.ρ .h) * (b k - S.Δ k) = b k - S.Δ k := by rw [a4, one_mul]
    linarith
end LW
