import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-!
# Elementary lemmas of one variable used in the existence proof for (X)
-/

open Set Filter Topology

namespace KV

/-- A function with positive derivative at a zero changes sign there. -/
lemma sign_of_deriv_pos {g : ℝ → ℝ} {c m : ℝ} (hg : HasDerivAt g c m) (hc : 0 < c) (h0 : g m = 0) :
    ∀ᶠ t in 𝓝 m, (m < t → 0 < g t) ∧ (t < m → g t < 0) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with t ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ht (ne_of_gt h)
    rw [slope_def_field, h0, sub_zero] at this
    exact (div_pos_iff_of_pos_right (sub_pos.mpr h)).mp this
  · have := ht (ne_of_lt h)
    rw [slope_def_field, h0, sub_zero] at this
    by_contra hn
    have : g t / (t - m) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (not_lt.mp hn) (by linarith)
    linarith

/-- `f' = g`, `g m = 0`, `g' m < 0`: just right of `m` the function is strictly smaller. -/
lemma lt_right_of_second_neg {f g : ℝ → ℝ} {c m : ℝ}
    (hf : ∀ᶠ t in 𝓝 m, HasDerivAt f (g t) t) (h0 : g m = 0) (hg : HasDerivAt g c m) (hc : c < 0) :
    ∀ᶠ t in 𝓝[>] m, f t < f m := by
  have h1 := sign_of_deriv_pos (g := fun t => -g t) hg.neg (neg_pos.mpr hc) (by simp [h0])
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hf.and h1)
  have hmem : Ioo m (m + ε) ∈ 𝓝[>] m := Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with t ht
  have hball : ∀ s ∈ Icc m t, s ∈ Metric.ball m ε := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.2]
  obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun s hs => (hb s (hball s hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hb s (hball s (Ioo_subset_Icc_self hs))).1)
  have h3 := (hb s (hball s (Ioo_subset_Icc_self hs))).2.1 hs.1
  rw [hse] at h3
  have h4 : (f t - f m) / (t - m) < 0 := by linarith
  rw [div_lt_iff₀ (sub_pos.mpr ht.1), zero_mul] at h4
  linarith

lemma not_isLocalMin {f g : ℝ → ℝ} {c m : ℝ}
    (hf : ∀ᶠ t in 𝓝 m, HasDerivAt f (g t) t) (h0 : g m = 0) (hg : HasDerivAt g c m) (hc : c < 0) :
    ¬ IsLocalMin f m := by
  intro h
  have h1 := lt_right_of_second_neg hf h0 hg hc
  have h2 : ∀ᶠ t in 𝓝[>] m, f m ≤ f t := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  linarith

lemma not_isLocalMax {f g : ℝ → ℝ} {c m : ℝ}
    (hf : ∀ᶠ t in 𝓝 m, HasDerivAt f (g t) t) (h0 : g m = 0) (hg : HasDerivAt g c m) (hc : 0 < c) :
    ¬ IsLocalMax f m := by
  intro h
  exact not_isLocalMin (f := fun t => -f t) (g := fun t => -g t) (hf.mono fun t ht => ht.neg)
    (by simp [h0]) hg.neg (by linarith) h.neg

/-- A continuous function that starts positive and could reach zero only with a positive derivative
stays positive (finite interval). -/
lemma stay_pos_Icc {G : ℝ → ℝ} {a b : ℝ} (hG : ContinuousOn G (Icc a b)) (h1 : 0 < G a)
    (h : ∀ y, a < y → y ≤ b → G y = 0 → (∀ t ∈ Ico a y, 0 < G t) → ∃ c, 0 < c ∧ HasDerivAt G c y) :
    ∀ y, a ≤ y → y ≤ b → 0 < G y := by
  intro y hy hyb
  by_contra hn
  push Not at hn
  -- the first zero
  set S : Set ℝ := {t | t ∈ Icc a y ∧ G t ≤ 0} with hS
  have hcl : IsClosed S := by
    have := (hG.mono (Icc_subset_Icc_right hyb : Icc a y ⊆ Icc a b)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic (t := Iic (0:ℝ))
    exact this
  have hne : S.Nonempty := ⟨y, ⟨hy, le_rfl⟩, hn⟩
  have hbd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hm := hcl.csInf_mem hne hbd
  set m := sInf S with hmdef
  have hlt : ∀ t ∈ Ico a m, 0 < G t := by
    intro t ht
    by_contra hc
    push Not at hc
    have : m ≤ t := csInf_le hbd ⟨⟨ht.1, by linarith [ht.2, hm.1.2]⟩, hc⟩
    linarith [ht.2]
  have ham : a < m := by
    rcases eq_or_lt_of_le hm.1.1 with h2 | h2
    · rw [← h2] at hm; linarith [hm.2]
    · exact h2
  have hle : ∀ᶠ t in 𝓝[<] m, 0 < G t := by
    filter_upwards [Ioo_mem_nhdsLT ham] with t ht using hlt t ⟨ht.1.le, ht.2⟩
  have hm0 : G m = 0 := by
    refine le_antisymm hm.2 ?_
    have hc : ContinuousWithinAt G (Ico a m) m :=
      (hG m ⟨hm.1.1, hm.1.2.trans hyb⟩).mono
        (fun t ht => ⟨ht.1, ht.2.le.trans (hm.1.2.trans hyb)⟩)
    have hle' : ∀ᶠ t in 𝓝[Ico a m] m, 0 ≤ G t := by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hlt t ht).le
    have : (𝓝[Ico a m] m).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ham.ne]; exact ⟨ham.le, le_rfl⟩
    exact ge_of_tendsto hc.tendsto hle'
  obtain ⟨c, hc, hd⟩ := h m ham (hm.1.2.trans hyb) hm0 hlt
  have h3 := (sign_of_deriv_pos hd hc hm0).filter_mono (nhdsWithin_le_nhds (s := Iio m))
  have h4 : ∀ᶠ t in 𝓝[<] m, t < m := eventually_mem_nhdsWithin
  obtain ⟨t, h5, h6, h7⟩ := (hle.and (h3.and h4)).exists
  linarith [h6.2 h7]

/-- The same on a half line. -/
lemma stay_pos {G : ℝ → ℝ} {a : ℝ} (hG : ContinuousOn G (Ici a)) (h1 : 0 < G a)
    (h : ∀ y, a < y → G y = 0 → (∀ t ∈ Ico a y, 0 < G t) → ∃ c, 0 < c ∧ HasDerivAt G c y) :
    ∀ y, a ≤ y → 0 < G y := fun y hy =>
  stay_pos_Icc (hG.mono Icc_subset_Ici_self) h1 (fun t h1 _ h2 h3 => h t h1 h2 h3) y hy le_rfl

/-- If `P u ≤ M < P v` with `u < v`, then `P` rises at some point above the level `M`. -/
lemma cross_up {P P' : ℝ → ℝ} {u v M : ℝ} (huv : u < v)
    (hP : ∀ t ∈ Icc u v, HasDerivAt P (P' t) t) (hu : P u ≤ M) (hv : M < P v) :
    ∃ t ∈ Ioo u v, M < P t ∧ 0 < P' t := by
  have hcont : ContinuousOn P (Icc u v) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  set S : Set ℝ := {t | t ∈ Icc u v ∧ P t ≤ M} with hS
  have hcl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic (t := Iic M)
  have hne : S.Nonempty := ⟨u, ⟨le_rfl, huv.le⟩, hu⟩
  have hbd : BddAbove S := ⟨v, fun t ht => ht.1.2⟩
  have hm := hcl.csSup_mem hne hbd
  set m := sSup S with hmdef
  have hgt : ∀ t ∈ Ioc m v, M < P t := by
    intro t ht
    by_contra hc
    push Not at hc
    have : t ≤ m := le_csSup hbd ⟨⟨by linarith [ht.1, hm.1.1], ht.2⟩, hc⟩
    linarith [ht.1]
  have hmv : m < v := by
    rcases eq_or_lt_of_le hm.1.2 with h2 | h2
    · rw [h2] at hm; linarith [hm.2]
    · exact h2
  obtain ⟨t, ht, hte⟩ := exists_hasDerivAt_eq_slope P P' hmv
    (hcont.mono (Icc_subset_Icc_left hm.1.1))
    (fun s hs => hP s ⟨by linarith [hs.1, hm.1.1], hs.2.le⟩)
  refine ⟨t, ⟨by linarith [ht.1, hm.1.1], ht.2⟩, hgt t ⟨ht.1, ht.2.le⟩, ?_⟩
  rw [hte]
  exact div_pos (by linarith [hm.2]) (by linarith)

/-- A derivative at most `-δ` on a half line forces values below every level. -/
lemma exists_lt_of_deriv_le {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, a ≤ t → f' t ≤ -δ) (M : ℝ) :
    ∃ t, a ≤ t ∧ f t < M := by
  have hd : 0 < (|f a - M| + 1) / δ := by positivity
  set b := a + (|f a - M| + 1) / δ with hb
  have hab : a < b := by linarith
  obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt) (fun t ht => hf t ht.1.le)
  refine ⟨b, hab.le, ?_⟩
  have h1 := h s hs.1.le
  rw [hse, div_le_iff₀ (by linarith)] at h1
  have h2 : -δ * (b - a) = -(|f a - M| + 1) := by rw [hb]; field_simp; ring
  rw [h2] at h1
  linarith [le_abs_self (f a - M)]

/-- Reflection of a derivative. -/
lemma hasDerivAt_reflect {f : ℝ → ℝ} {c s : ℝ} (h : HasDerivAt f c (-s)) :
    HasDerivAt (fun s => f (-s)) (-c) s := by
  have h2 := HasDerivAt.comp s h (hasDerivAt_neg s)
  rw [mul_neg_one] at h2
  exact h2

/-- A derivative at least `δ` on a left half line forces values below every level. -/
lemma exists_lt_left {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, t ≤ a → HasDerivAt f (f' t) t) (h : ∀ t, t ≤ a → δ ≤ f' t) (M : ℝ) :
    ∃ t, t ≤ a ∧ f t < M := by
  obtain ⟨t, h1, h2⟩ := exists_lt_of_deriv_le (f := fun s => f (-s)) (f' := fun s => -f' (-s))
    (a := -a) hδ (fun s hs => hasDerivAt_reflect (hf (-s) (by linarith)))
    (fun s hs => by have := h (-s) (by linarith); linarith) M
  exact ⟨-t, by linarith, h2⟩

/-- `stay_pos` towards `-∞`. -/
lemma stay_pos_left {G : ℝ → ℝ} {a : ℝ} (hG : ContinuousOn G (Iic a)) (h1 : 0 < G a)
    (h : ∀ y, y < a → G y = 0 → (∀ t ∈ Ioc y a, 0 < G t) → ∃ c, c < 0 ∧ HasDerivAt G c y) :
    ∀ y, y ≤ a → 0 < G y := by
  have key := stay_pos (G := fun s => G (-s)) (a := -a)
    (hG.comp continuous_neg.continuousOn (fun s hs => by
      have : -a ≤ s := hs
      show -s ≤ a
      linarith)) (by simpa using h1)
    (fun s hs h0 hlt => by
      obtain ⟨c, hc, hd⟩ := h (-s) (by linarith) h0 (fun t ht => by
        have := hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa using this)
      exact ⟨-c, by linarith, hasDerivAt_reflect hd⟩)
  intro y hy
  simpa using key (-y) (by linarith)

/-- Composition with a 1-Lipschitz map keeps a zero derivative. -/
lemma hasDerivAt_zero_comp {χ P : ℝ → ℝ} {m : ℝ} (hχ : ∀ x y, |χ x - χ y| ≤ |x - y|)
    (hP : HasDerivAt P 0 m) : HasDerivAt (fun t => χ (P t)) 0 m := by
  rw [hasDerivAt_iff_isLittleO] at hP ⊢
  simp only [smul_zero, sub_zero] at hP ⊢
  exact (Asymptotics.isBigO_of_le _ fun t => by
    simpa [Real.norm_eq_abs] using hχ (P t) (P m)).trans_isLittleO hP

end KV
