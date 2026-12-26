import G1
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
lemma top_ge0 {n} (y : Fin n → ℝ) (i) : y i ≤ top y := (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
lemma top_nonneg {n} (y : Fin n → ℝ) : 0 ≤ top y := (Finset.le_fold_max 0).2 (.inl le_rfl)
lemma top_le0 {c : ℝ} {n} {y : Fin n → ℝ} (hr : 0 ≤ c) (h : ∀ i, y i ≤ c) : top y ≤ c :=
  (Finset.fold_max_le c).2 ⟨hr, fun i _ => h i⟩
variable {E : Prim} (G : Game E)
namespace Game

lemma bid_ae (θ) : ∀ᵐ b ∂(G.ν θ), 0 ≤ b ∧ b ≤ E.vh := by
  show ∀ᵐ b ∂((E.sig θ).map G.β), 0 ≤ b ∧ b ≤ E.vh
  rw [ae_map_iff G.eq.meas.aemeasurable (by exact measurableSet_Icc)]
  exact (sig_mem E θ).mono fun x hx => bids_sub G.Δ_nonneg (G.eq.feasible x hx)

/-- from bids to signals -/
lemma int_bids (θ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ b, f b ∂(G.ν θ) = ∫ x in Icc E.lo E.hi, E.g θ x * f (G.β x) := by
  show ∫ b, f b ∂((E.sig θ).map G.β) = _
  rw [integral_map G.eq.meas.aemeasurable hf.aestronglyMeasurable, sig_int]

lemma Q_anti (θ) : Antitone (G.Q θ) := fun a b h =>
  mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi h)) (G.m_pos θ).le
lemma W_meas (θ) : Measurable (G.W θ) := by
  have h1 : Measurable (G.Q θ) := (G.Q_anti θ).measurable
  have h2 : Measurable (fun b => G.m θ * (G.ν θ).real (Ici b)) := Antitone.measurable fun a b h =>
    mul_le_mul_of_nonneg_left (measureReal_mono (Ici_subset_Ici.2 h)) (G.m_pos θ).le
  have h3 : G.P θ = fun b => G.m θ * (G.ν θ).real (Ici b) - G.Q θ b := by funext b; rw [G.Qm_eq]; ring
  unfold W; rw [h3]
  exact (Real.measurable_exp.comp h1.neg).mul (jj_cont.measurable.comp (h2.sub h1))
lemma W_abs (θ b) : |G.W θ b| ≤ 1 := by rw [abs_of_pos (G.W_pos θ b)]; exact G.W_le_one θ b

/-- the mass above `p` -/
theorem mass (θ p) : G.m θ * ∫ b, G.W θ b * (Ioi p).indicator (fun _ => (1:ℝ)) b ∂(G.ν θ) = 1 - Real.exp (-G.Q θ p) := by
  classical
  have h := mecke (η := G.m θ) (μ := G.ν θ) (G.m_pos θ).le ((G.bid_ae θ).mono fun b h => h.1)
    (φ := (Ioi p).indicator fun _ => (1:ℝ)) (measurable_const.indicator measurableSet_Ioi) (C := 1)
    (fun x => by by_cases h : x ∈ Ioi p <;> simp [h]) (Φ := fun n y => (fun _ _ => (1:ℝ)) n y - le1 p n y)
    (fun y => by simp [le1]) (fun n z _ i hi => by
      dsimp only; rw [le1_eq]
      by_cases h : p < z i
      · rw [if_pos ⟨i, h⟩, indicator_of_mem (by exact h)]; ring
      · rw [if_neg, indicator_of_notMem (by exact h)]
        · ring
        · push Not at h ⊢; exact fun j => (hi j).trans h)
  simp_rw [G.win_W] at h
  rw [h, pexp_sub (G.m_pos θ).le ⟨fun n => measurable_const, 1, fun n y => by simp⟩ (good_le p), pexp_le]
  congr 1
  unfold pexp; simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (G.m θ)).tsum_eq
  simp_rw [mul_div_assoc, tsum_mul_left]; rw [this, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]; simp

theorem mass_all (θ) : G.m θ * ∫ b, G.W θ b ∂(G.ν θ) = 1 - Real.exp (-G.m θ) := by
  have h := G.mass θ (-1)
  have e : G.Q θ (-1) = G.m θ := by
    unfold Q
    have : (G.ν θ).real (Ioi (-1)) = 1 := by
      have h1 : (Ioi (-1:ℝ) : Set ℝ) =ᵐ[G.ν θ] univ :=
        eventuallyEq_univ.2 ((G.bid_ae θ).mono fun b hb => show (-1:ℝ) < b by linarith [hb.1])
      rw [measureReal_congr h1, probReal_univ]
    rw [this, mul_one]
  rw [e] at h; rw [← h]; congr 1
  refine integral_congr_ae ((G.bid_ae θ).mono fun b hb => ?_)
  dsimp only; rw [indicator_of_mem (show (-1:ℝ) < b by linarith [hb.1]), mul_one]

/-- expected revenue -/
noncomputable def rev (θ : State) : ℝ := pexp (G.m θ) (G.ν θ) fun _ y => top y

theorem rev_eq (θ) : G.rev θ = G.m θ * ∫ b, G.W θ b * b ∂(G.ν θ) := by
  have v0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
  have h := mecke (η := G.m θ) (μ := G.ν θ) (G.m_pos θ).le ((G.bid_ae θ).mono fun b h => h.1)
    (φ := fun b => min (max b 0) E.vh) (by fun_prop) (C := E.vh)
    (fun x => by rw [abs_of_nonneg (le_min (le_max_right _ _) v0)]; exact min_le_right _ _)
    (Φ := fun n y => min (top y) E.vh)
    (fun y => by simp [top, v0]) (fun n z h0 i hi => by
      congr 1
      exact le_antisymm (top_le0 (le_max_right _ _) fun j => (hi j).trans (le_max_left _ _))
        (max_le (top_ge0 z i) (top_nonneg z)))
  simp_rw [G.win_W] at h
  have a : G.rev θ = pexp (G.m θ) (G.ν θ) fun n y => min (top y) E.vh := by
    unfold rev pexp
    refine tsum_congr fun n => ?_
    congr 1
    have ae : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => G.ν θ), ∀ i, z i ≤ E.vh := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin n => G.ν θ) i).quasiMeasurePreserving.ae
        ((G.bid_ae θ).mono fun b h => h.2)
    exact integral_congr_ae (ae.mono fun z hz => (min_eq_left (top_le0 v0 hz)).symm)
  rw [a, ← h]; congr 1
  refine integral_congr_ae ((G.bid_ae θ).mono fun b hb => ?_)
  dsimp only; rw [max_eq_left hb.1, min_eq_left hb.2]

/-- revenue is the area above the distribution function -/
theorem rev_layer (θ) : G.rev θ = ∫ p in (0:ℝ)..E.vh, (1 - Real.exp (-G.Q θ p)) := by
  have v0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
  rw [rev_eq]
  simp_rw [← G.mass θ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le v0]
  congr 1
  have m2 : Measurable fun q : ℝ × ℝ => G.W θ q.2 * (Ioi q.1).indicator (fun _ => (1:ℝ)) q.2 := by
    refine ((G.W_meas θ).comp measurable_snd).mul ?_
    have : (fun q : ℝ × ℝ => (Ioi q.1).indicator (fun _ => (1:ℝ)) q.2)
        = {q : ℝ × ℝ | q.1 < q.2}.indicator fun _ => 1 := by
      funext q; by_cases h : q.1 < q.2 <;> simp [h]
    rw [this]; exact measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [integral_integral_swap (Integrable.of_bound m2.aestronglyMeasurable 1 (.of_forall fun q => by
    dsimp only [Function.uncurry]; rw [norm_mul, Real.norm_eq_abs]
    by_cases h : q.1 < q.2 <;> simp [h, G.W_abs]))]
  refine integral_congr_ae ((G.bid_ae θ).mono fun b hb => ?_)
  dsimp only
  rw [integral_const_mul]; congr 1
  have : (fun p => (Ioi p).indicator (fun _ => (1:ℝ)) b) = (Iio b).indicator fun _ => 1 := by
    funext p; by_cases h : p < b <;> simp [h]
  rw [this, integral_indicator measurableSet_Iio, integral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply (by measurability)]
  have : (univ ∩ Iio b) ∩ Ioc 0 E.vh = Ioo 0 b := by
    ext p; simp only [mem_inter_iff, mem_univ, true_and, mem_Iio, mem_Ioc, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [hb.2]⟩⟩
  rw [this, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb.1]
end Game
end LW
