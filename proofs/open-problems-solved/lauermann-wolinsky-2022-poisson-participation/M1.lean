import P0
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LW
variable {η : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma win_meas2 (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => win p.1 n p.2 := by
  classical
  have hy : ∀ i, Measurable fun p : ℝ × (Fin n → ℝ) => p.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∃ i, p.1 < p.2 i} := by
    have : {p : ℝ × (Fin n → ℝ) | ∃ i, p.1 < p.2 i} = ⋃ i, {p | p.1 < p.2 i} := by ext; simp
    rw [this]; exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_fst (hy i)
  have h2 : Measurable fun p : ℝ × (Fin n → ℝ) => (ties p.1 p.2 : ℝ) := by
    simp_rw [ties_real]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_eq_fun (hy i) measurable_fst) measurable_const measurable_const
  unfold win
  exact Measurable.ite h1 measurable_const (measurable_const.div (h2.add measurable_const))

/-- the shares of all bidders add up to one, and only a highest bid has a share -/
lemma share_sum (φ : ℝ → ℝ) {n : ℕ} (z : Fin (n+1) → ℝ) (i₀ : Fin (n+1)) (h : ∀ j, z j ≤ z i₀) :
    ∑ i, win (z i) n (fun j => z (i.succAbove j)) * φ (z i) = φ (z i₀) := by
  classical
  have key : ∀ i, win (z i) n (fun j => z (i.succAbove j)) * φ (z i)
      = (if z i = z i₀ then (1:ℝ) else 0) * (1 / (ties (z i₀) z) * φ (z i₀)) := by
    intro i
    by_cases hi : z i = z i₀
    · rw [if_pos hi, one_mul, hi]; congr 1
      unfold win; rw [if_neg (by push Not; exact fun j => h _)]
      congr 1; rw [ties_real, ties_real, Fin.sum_univ_succAbove _ i, if_pos hi]; ring
    · rw [if_neg hi, zero_mul]
      have : i₀ ≠ i := fun e => hi (by rw [e])
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq this
      unfold win; rw [if_pos ⟨j, by show z i < z (i.succAbove j); rw [hj]; exact lt_of_le_of_ne (h i) hi⟩, zero_mul]
  simp_rw [key]
  rw [← Finset.sum_mul, ← ties_real]
  have : (0:ℝ) < ties (z i₀) z := by
    rw [Nat.cast_pos]; unfold ties; exact Finset.card_pos.2 ⟨i₀, by simp⟩
  field_simp

lemma win_abs (b : ℝ) (n) (y : Fin n → ℝ) : |win b n y| ≤ 1 := by
  unfold win; split_ifs
  · simp
  · have : (0:ℝ) ≤ ties b y := Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith

/-- one bidder's part -/
lemma one_share {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (i : Fin (n+1)) :
    Integrable (fun z : Fin (n+1) → ℝ => win (z i) n (fun j => z (i.succAbove j)) * φ (z i))
      (Measure.pi fun _ : Fin (n+1) => μ) ∧
    ∫ z, win (z i) n (fun j => z (i.succAbove j)) * φ (z i) ∂(Measure.pi fun _ : Fin (n+1) => μ)
      = ∫ b, (∫ y, win b n y ∂(Measure.pi fun _ : Fin n => μ)) * φ b ∂μ := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have mG : Measurable fun p : ℝ × (Fin n → ℝ) => win p.1 n p.2 * φ p.1 :=
    (win_meas2 n).mul (hφ.comp measurable_fst)
  have iG : Integrable (fun p : ℝ × (Fin n → ℝ) => win p.1 n p.2 * φ p.1)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    Integrable.of_bound mG.aestronglyMeasurable C (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * |φ p.1| := mul_le_mul_of_nonneg_right (win_abs _ _ _) (abs_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC _)
  have h1 := mp.integrable_comp_of_integrable iG
  have h2 := mp.integral_comp (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × (Fin n → ℝ) => win p.1 n p.2 * φ p.1)
  rw [integral_prod _ iG] at h2
  simp_rw [integral_mul_const] at h2
  have e : ∀ z : Fin (n+1) → ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) z = (z i, fun j => z (i.succAbove j)) :=
    fun z => rfl
  simp only [Function.comp_def, e] at h1 h2
  exact ⟨h1, h2⟩

/-- **Mecke's identity** for the winner: `Φ` is `φ` at the highest bid, and 0 when nobody bids. -/
theorem mecke (hη : 0 ≤ η) (h0 : ∀ᵐ x ∂μ, 0 ≤ x) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C)
    {Φ : (n : ℕ) → (Fin n → ℝ) → ℝ} (e0 : ∀ y, Φ 0 y = 0)
    (e : ∀ n (z : Fin (n+1) → ℝ), (∀ i, 0 ≤ z i) → ∀ i, (∀ j, z j ≤ z i) → Φ (n+1) z = φ (z i)) :
    η * ∫ b, pexp η μ (win b) * φ b ∂μ = pexp η μ Φ := by
  set A : ℕ → ℝ → ℝ := fun n b => ∫ y, win b n y ∂(Measure.pi fun _ : Fin n => μ) with hA
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have mA : ∀ n, Measurable (A n) := fun n =>
    ((win_meas2 n).stronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin n => μ)).measurable
  have bA : ∀ n b, |A n b| ≤ 1 := fun n b => by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ) (f := win b n) (C := 1)
      (.of_forall fun y => by simpa using win_abs b n y)
    simpa using this
  have iA : ∀ n, Integrable (fun b => A n b * φ b) μ := fun n =>
    Integrable.of_bound ((mA n).mul hφ).aestronglyMeasurable C (.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * |φ b| := mul_le_mul_of_nonneg_right (bA n b) (abs_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC _)
  have step : ∀ n, ∫ z, Φ (n+1) z ∂(Measure.pi fun _ : Fin (n+1) => μ) = (n+1) * ∫ b, A n b * φ b ∂μ := by
    intro n
    have ae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n+1) => μ), ∀ i, 0 ≤ z i := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin (n+1) => μ) i).quasiMeasurePreserving.ae h0
    have : ∫ z, Φ (n+1) z ∂(Measure.pi fun _ : Fin (n+1) => μ)
        = ∫ z, ∑ i, win (z i) n (fun j => z (i.succAbove j)) * φ (z i) ∂(Measure.pi fun _ : Fin (n+1) => μ) := by
      refine integral_congr_ae (ae.mono fun z hz => ?_)
      obtain ⟨i₀, hi⟩ := Finite.exists_max z
      dsimp only; rw [share_sum φ z i₀ hi, e n z hz i₀ hi]
    rw [this, integral_finsetSum _ fun i _ => (one_share hφ hC n i).1]
    simp_rw [(one_share hφ hC n _).2]; simp [hA]
  have p0 : ∀ n : ℕ, 0 ≤ Real.exp (-η) * η ^ n / n.factorial := fun n => by positivity
  have swap : ∫ b, pexp η μ (win b) * φ b ∂μ
      = ∑' n : ℕ, Real.exp (-η) * η ^ n / n.factorial * ∫ b, A n b * φ b ∂μ := by
    have := integral_tsum_of_summable_integral_norm (μ := μ)
      (F := fun (n : ℕ) b => Real.exp (-η) * η ^ n / n.factorial * (A n b * φ b))
      (fun n => (iA n).const_mul _) (by
        refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
          ((pois_summable η).mul_right C)
        have := norm_integral_le_of_norm_le_const (μ := μ)
          (f := fun b => ‖Real.exp (-η) * η ^ n / n.factorial * (A n b * φ b)‖)
          (C := Real.exp (-η) * η ^ n / n.factorial * C) (.of_forall fun b => by
            rw [norm_norm, norm_mul, Real.norm_of_nonneg (p0 n)]
            refine mul_le_mul_of_nonneg_left ?_ (p0 n)
            rw [Real.norm_eq_abs, abs_mul]
            calc _ ≤ 1 * |φ b| := mul_le_mul_of_nonneg_right (bA n b) (abs_nonneg _)
              _ ≤ C := by rw [one_mul]; exact hC _)
        exact (le_abs_self _).trans (by simpa using this))
    simp_rw [integral_const_mul] at this
    rw [this]
    refine integral_congr_ae (.of_forall fun b => ?_)
    dsimp only [pexp]; rw [← tsum_mul_right]
    exact tsum_congr fun n => by rw [mul_assoc]
  rw [swap, ← size_biased η fun n => ∫ b, A n b * φ b ∂μ]
  unfold pexp
  have S : Summable fun n : ℕ => Real.exp (-η) * η ^ n / n.factorial * ∫ y, Φ n y ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [step]
    have := (summable_nat_add_iff 1).2 (pois_summable η)
    refine Summable.of_norm_bounded ((pois_summable η).mul_right (η * C)) fun n => ?_
    have q : Real.exp (-η) * η ^ (n+1) / (n+1).factorial * ((n+1) * ∫ b, A n b * φ b ∂μ)
        = Real.exp (-η) * η ^ n / n.factorial * (η * ∫ b, A n b * φ b ∂μ) := by
      have h : (n.factorial : ℝ) ≠ 0 := by positivity
      have h' : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [q, norm_mul, Real.norm_of_nonneg (p0 n), norm_mul, Real.norm_of_nonneg hη]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hη) (p0 n)
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun b => A n b * φ b) (C := C) (.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ 1 * |φ b| := mul_le_mul_of_nonneg_right (bA n b) (abs_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC _)
    simpa using this
  rw [S.tsum_eq_zero_add]
  simp only [e0, integral_zero, mul_zero, zero_add]
  exact tsum_congr fun n => by rw [step]; ring
end LW
