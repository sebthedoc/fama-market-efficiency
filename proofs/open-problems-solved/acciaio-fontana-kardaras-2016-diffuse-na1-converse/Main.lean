import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-!
Counterexample to Acciaio, Fontana & Kardaras,
"Arbitrage of the First Kind and Filtration Enlargements in Semimartingale Financial Models",
*Stochastic Processes and their Applications* 126(6), June 2016, pp. 1761–1784
(arXiv:1401.7198v3, Section 1.4, Remark 1.13, p. 9).

Printed question:
  "To wit, for B ∈ ℬ_E with γ[B] > 0, define η^B in the obvious way, as the time that the
   martingale (γ_t[B])_{t ∈ ℝ_+} jumps to zero. Note the equality γ_t[B] = ∫_B p_t^x γ[dx],
   for all t ∈ ℝ_+; in particular, P[η^B < ∞] > 0 implies that ∫_E P[η^x < ∞] γ[dx] > 0.
   (It is an open question whether the converse implication is also true for some set B ∈ ℬ_E.)"

Answer: NO.
We construct an explicit model on the compact metric (Polish/Lusin) space
  E := AddCircle (1 : ℝ)
with normalized translation-invariant diffuse Haar/Lebesgue probability measure μ = volume,
an open dense set Uopen = ⋃ n, ball (q n) (2 ^ (-(n + 3))) with 0 < μ Uopen ≤ 1/2,
and normalizing constant c := (μ Uopen).toReal⁻¹.

On Ω := E × E with probability measure
  P(du, dj) := c · 1_{Uopen}(j + u) · (μ ⊗ μ)(du, dj),
signal ξ(u, j) = u, insider variable J(u, j) = j, and step filtration
  ℱ_t = trivial (mod P-null) for t < 1,  ℱ_t = σ(ξ) (mod P-null) for t ≥ 1,
the density process
  p_t^x(ω) = if t < 1 then 1 else c · 1_{Uopen}(x + ω.1)
is nonnegative, càdlàg in t, jointly measurable, bounded by c, satisfies
  γ_t(dx) = p_t^x γ(dx)  and  E[p_1^x] = 1 = p_0^x  for every x ∈ E,
and both marginals of P equal μ (diffuse).

Yet:
  1. ∫_E P[η^x < ∞] dμ = (μ Uopenᶜ).toReal ≥ 1/2 > 0, and
  2. For every measurable set B ⊆ E with μ B > 0, P[η^B < ∞] = 0.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace AcciaioFontanaKardaras2016

/-- The Lusin (compact metric / Polish) state space `E = ℝ / ℤ`. -/
abbrev E := AddCircle (1 : ℝ)

/-- Normalized translation-invariant diffuse Haar/Lebesgue probability measure on `E`. -/
noncomputable abbrev μ : Measure E := volume

instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

instance instIsProbMu : IsProbabilityMeasure μ where
  measure_univ := by simp [μ, AddCircle.measure_univ]

/-- `μ` is diffuse (every singleton has measure zero). -/
theorem measure_singleton_mu (x : E) : μ {x} = 0 := by
  refine le_antisymm ?_ zero_le
  have hle : ∀ ε : ℝ, 0 < ε → μ {x} ≤ ENNReal.ofReal (2 * ε) := by
    intro ε hε
    calc μ {x}
        ≤ μ (Metric.closedBall x ε) :=
          measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hε.le))
      _ = ENNReal.ofReal (min 1 (2 * ε)) := AddCircle.volume_closedBall 1 ε
      _ ≤ ENNReal.ofReal (2 * ε) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  by_contra hne
  have hpos : 0 < (μ {x}).toReal :=
    ENNReal.toReal_pos (fun h0 => hne (by simp [h0])) (measure_ne_top μ {x})
  have h := hle ((μ {x}).toReal / 4) (by linarith)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by linarith)] at h'
  linarith

instance instIsNegInvariantMu : μ.IsNegInvariant where
  neg_eq_self := by
    ext s hs
    change μ.map Neg.neg s = μ s
    rw [Measure.map_apply measurable_neg hs,
      AddCircle.add_projection_respects_measure 1 (-(1 / 2 : ℝ)) (measurable_neg hs),
      AddCircle.add_projection_respects_measure 1 (-(1 / 2 : ℝ)) hs]
    have hIoc_eq : ∀ (T : Set ℝ),
        volume (T ∩ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) = volume (T ∩ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      intro T
      have hhalf : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
      rw [hhalf]
      refine measure_congr ?_
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun x ⟨⟨hxT, hIoc⟩, hnot⟩ => ?_) (measure_singleton (1 / 2 : ℝ))
        by_contra hx
        exact hnot ⟨hxT, ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hx⟩⟩
      · exact measure_mono_null (fun x ⟨⟨hx1, hx2⟩, hnot⟩ =>
          absurd ⟨hx1, Ioo_subset_Ioc_self hx2⟩ hnot) measure_empty
    rw [hIoc_eq, hIoc_eq]
    have hpre : (QuotientAddGroup.mk ⁻¹' (Neg.neg ⁻¹' s)) ∩ Ioo (-(1 / 2 : ℝ)) (1 / 2) =
        (-1 : ℝ) • ((QuotientAddGroup.mk ⁻¹' s) ∩ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioo, Set.mem_smul_set]
      constructor
      · rintro ⟨hx, h1, h2⟩
        exact ⟨-x, ⟨hx, by linarith, by linarith⟩, by simp⟩
      · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
        refine ⟨?_, by simp; linarith, by simp; linarith⟩
        simpa [neg_one_smul] using hy
    rw [hpre, Measure.addHaar_smul]
    simp

/-- A countable dense sequence in `E`. -/
noncomputable def denseSeq : ℕ → E :=
  (TopologicalSpace.exists_dense_seq E).choose

lemma denseRange_denseSeq : DenseRange denseSeq :=
  (TopologicalSpace.exists_dense_seq E).choose_spec

/-- Open dense subset `Uopen ⊆ E` of measure in `(0, 1/2]`. -/
noncomputable def Uopen : Set E :=
  ⋃ n : ℕ, Metric.ball (denseSeq n) ((2 : ℝ) ^ (-(n + 3 : ℤ)))

/-- Closed nowhere-dense complement `S := Uopenᶜ` with measure `≥ 1/2`. -/
noncomputable def Sclosed : Set E := Uopenᶜ

lemma isOpen_Uopen : IsOpen Uopen :=
  isOpen_iUnion fun _ => Metric.isOpen_ball

lemma measurableSet_Uopen : MeasurableSet Uopen :=
  isOpen_Uopen.measurableSet

lemma measurableSet_Sclosed : MeasurableSet Sclosed :=
  measurableSet_Uopen.compl

lemma dense_Uopen : Dense Uopen := by
  intro x
  rw [mem_closure_iff]
  intro V hV hxV
  obtain ⟨n, hn⟩ := denseRange_denseSeq.exists_mem_open hV ⟨x, hxV⟩
  refine ⟨denseSeq n, hn, mem_iUnion.mpr ⟨n, Metric.mem_ball_self ?_⟩⟩
  positivity

lemma mu_Uopen_pos : 0 < μ Uopen := by
  have hne : Uopen.Nonempty := by
    refine ⟨denseSeq 0, mem_iUnion.mpr ⟨0, Metric.mem_ball_self ?_⟩⟩
    positivity
  exact isOpen_Uopen.measure_pos μ hne

lemma mu_Uopen_le_half : μ Uopen ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  calc μ Uopen
      ≤ ∑' n : ℕ, μ (Metric.ball (denseSeq n) ((2 : ℝ) ^ (-(n + 3 : ℤ)))) :=
        measure_iUnion_le _
    _ ≤ ∑' n : ℕ, μ (Metric.closedBall (denseSeq n) ((2 : ℝ) ^ (-(n + 3 : ℤ)))) :=
        tsum_le_tsum fun n => measure_mono Metric.ball_subset_closedBall
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        refine tsum_le_tsum fun n => ?_
        rw [AddCircle.volume_closedBall]
        apply ENNReal.ofReal_le_ofReal
        calc min 1 (2 * (2 : ℝ) ^ (-(n + 3 : ℤ)))
            ≤ 2 * (2 : ℝ) ^ (-(n + 3 : ℤ)) := min_le_right _ _
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
              rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
              simp only [one_div, inv_pow]
              norm_num
              ring
    _ = ENNReal.ofReal (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg]
        · intro n; positivity
        · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

lemma mu_Uopen_ne_top : μ Uopen ≠ ⊤ :=
  measure_ne_top μ Uopen

lemma mu_Uopen_toReal_pos : 0 < (μ Uopen).toReal :=
  ENNReal.toReal_pos mu_Uopen_pos.ne' mu_Uopen_ne_top

lemma mu_Uopen_toReal_le_half : (μ Uopen).toReal ≤ 1 / 2 := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top mu_Uopen_le_half
  rwa [ENNReal.toReal_ofReal (by norm_num)] at this

lemma mu_Sclosed_toReal_ge_half : (1 / 2 : ℝ) ≤ (μ Sclosed).toReal := by
  have hcompl : (μ Sclosed).toReal = 1 - (μ Uopen).toReal := by
    rw [Sclosed, measure_compl measurableSet_Uopen mu_Uopen_ne_top,
      measure_univ, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  linarith [mu_Uopen_toReal_le_half]

/-- Normalizing constant `c := (μ Uopen)⁻¹ ∈ [2, ∞)`. -/
noncomputable def c : ℝ := (μ Uopen).toReal⁻¹

lemma c_pos : 0 < c := inv_pos.mpr mu_Uopen_toReal_pos

lemma c_mul_mu_Uopen : c * (μ Uopen).toReal = 1 :=
  inv_mul_cancel₀ mu_Uopen_toReal_pos.ne'

lemma c_mul_mu_Uopen_ennreal : ENNReal.ofReal c * μ Uopen = 1 := by
  rw [← ENNReal.ofReal_toReal mu_Uopen_ne_top, ← ENNReal.ofReal_mul c_pos.le,
    c_mul_mu_Uopen, ENNReal.ofReal_one]

/-- Sample space `Ω = E × E`, with signal `ξ(u, j) = u` and insider variable `J(u, j) = j`. -/
abbrev Ω := E × E

/-- Joint density `c · 1_{Uopen}(j + u)` with respect to `μ ⊗ μ`. -/
noncomputable def jointDensity (ω : Ω) : ENNReal :=
  ENNReal.ofReal (c * Uopen.indicator (1 : E → ℝ) (ω.2 + ω.1))

lemma measurable_jointDensity : Measurable jointDensity := by
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (measurable_const.indicator measurableSet_Uopen).comp (measurable_snd.add measurable_fst)

/-- The probability measure `P(du, dj) = c · 1_{Uopen}(j + u) · (μ ⊗ μ)(du, dj)`. -/
noncomputable def P : Measure Ω := (μ.prod μ).withDensity jointDensity

private lemma lintegral_density_right (u : E) :
    ∫⁻ j, jointDensity (u, j) ∂μ = 1 := by
  have h : ∫⁻ j, jointDensity (u, j) ∂μ =
      ∫⁻ j, ENNReal.ofReal c * Uopen.indicator (1 : E → ENNReal) (j + u) ∂μ := by
    refine lintegral_congr fun j => ?_
    simp only [jointDensity]
    by_cases hj : j + u ∈ Uopen
    · simp [hj]
    · simp [hj]
  have hmeas : Measurable (fun j : E => Uopen.indicator (1 : E → ENNReal) (j + u)) :=
    (measurable_const.indicator measurableSet_Uopen).comp (measurable_add_const u)
  rw [h, lintegral_const_mul _ hmeas]
  rw [lintegral_add_right_eq_self (fun z => Uopen.indicator (1 : E → ENNReal) z) u]
  rw [lintegral_indicator_one measurableSet_Uopen, c_mul_mu_Uopen_ennreal]

private lemma lintegral_density_left (j : E) :
    ∫⁻ u, jointDensity (u, j) ∂μ = 1 := by
  have h : ∫⁻ u, jointDensity (u, j) ∂μ =
      ∫⁻ u, ENNReal.ofReal c * Uopen.indicator (1 : E → ENNReal) (u + j) ∂μ := by
    refine lintegral_congr fun u => ?_
    simp only [jointDensity, add_comm j u]
    by_cases hu : u + j ∈ Uopen
    · simp [hu]
    · simp [hu]
  have hmeas : Measurable (fun u : E => Uopen.indicator (1 : E → ENNReal) (u + j)) :=
    (measurable_const.indicator measurableSet_Uopen).comp (measurable_add_const j)
  rw [h, lintegral_const_mul _ hmeas]
  rw [lintegral_add_right_eq_self (fun z => Uopen.indicator (1 : E → ENNReal) z) j]
  rw [lintegral_indicator_one measurableSet_Uopen, c_mul_mu_Uopen_ennreal]

instance instIsProbP : IsProbabilityMeasure P where
  measure_univ := by
    rw [P, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_prod _ measurable_jointDensity.aemeasurable]
    simp [lintegral_density_right]

/-- Marginal law of the signal `ξ(u, j) = u` is `μ`. -/
theorem map_fst_P : P.map Prod.fst = μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, P, withDensity_apply _ (measurable_fst hA)]
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set E) := by ext ⟨u, j⟩; simp
  rw [hpre, setLIntegral_prod _ measurable_jointDensity.aemeasurable]
  simp [lintegral_density_right]

/-- Marginal law `γ` of the insider variable `J(u, j) = j` is `μ` (diffuse). -/
theorem map_snd_P : P.map Prod.snd = μ := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, P, withDensity_apply _ (measurable_snd hB)]
  have hpre : Prod.snd ⁻¹' B = (univ : Set E) ×ˢ B := by ext ⟨u, j⟩; simp
  rw [hpre, setLIntegral_prod_symm _ measurable_jointDensity.aemeasurable]
  simp [lintegral_density_left]

/-- The density process `p_t^x(ω)` from Lemma 1.10 (single jump at `t = 1`). -/
noncomputable def pDens (t : ℝ) (x : E) (ω : Ω) : ℝ :=
  if t < 1 then 1 else c * Uopen.indicator (1 : E → ℝ) (x + ω.1)

/-- The conditional law `γ_t(ω, B) = ∫_B p_t^x(ω) dμ(x)`. -/
noncomputable def condLaw (t : ℝ) (ω : Ω) (B : Set E) : ℝ :=
  ∫ x in B, pDens t x ω ∂μ

lemma pDens_nonneg (t : ℝ) (x : E) (ω : Ω) : 0 ≤ pDens t x ω := by
  unfold pDens
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg c_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma pDens_le_c (t : ℝ) (x : E) (ω : Ω) : pDens t x ω ≤ c := by
  have hc1 : 1 ≤ c := by
    rw [c]
    have hle : (μ Uopen).toReal ≤ 1 := le_trans mu_Uopen_toReal_le_half (by norm_num)
    exact (one_le_inv₀ mu_Uopen_toReal_pos).mpr hle
  unfold pDens
  split_ifs
  · exact hc1
  · by_cases hx : x + ω.1 ∈ Uopen
    · simp [hx]
    · simp [hx, c_pos.le]

lemma pDens_eq_one_of_lt {t : ℝ} (ht : t < 1) (x : E) (ω : Ω) : pDens t x ω = 1 :=
  ite_eq_left ht

lemma pDens_eq_of_ge {t : ℝ} (ht : 1 ≤ t) (x : E) (ω : Ω) :
    pDens t x ω = c * Uopen.indicator (1 : E → ℝ) (x + ω.1) :=
  ite_eq_right (not_lt.mpr ht)

lemma measurable_pDens_joint :
    Measurable (fun q : ℝ × E × Ω => pDens q.1 q.2.1 q.2.2) := by
  unfold pDens
  refine Measurable.ite (measurable_fst measurableSet_Iio) measurable_const ?_
  refine measurable_const.mul ?_
  exact (measurable_const.indicator measurableSet_Uopen).comp
    ((measurable_fst.comp measurable_snd).add (measurable_fst.comp (measurable_snd.comp measurable_snd)))

/-- Absolute continuity (Assumption 1.9): `γ_t(ω, ·) ≪ μ` for every `t` and every `ω`. -/
theorem condLaw_eq_zero_of_measure_zero (t : ℝ) (ω : Ω) {B : Set E} (hB : μ B = 0) :
    condLaw t ω B = 0 := by
  simp [condLaw, Measure.restrict_eq_zero.mpr hB]

/-- Conditional-law identity at `t < 1` (trivial `σ`-field): `γ_t(ω, B) = P[J ∈ B]`. -/
theorem condLaw_lt_one {t : ℝ} (ht : t < 1) (ω : Ω) {B : Set E} (hB : MeasurableSet B) :
    condLaw t ω B = (P (Prod.snd ⁻¹' B)).toReal := by
  simp only [condLaw, pDens_eq_one_of_lt ht, integral_const, Measure.real,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one,
    ← Measure.map_apply measurable_snd hB, map_snd_P]

/-- Conditional-law identity at `t ≥ 1` (`σ(ξ)`): for all measurable `A, B ⊆ E`,
    `P[ξ ∈ A, J ∈ B] = ∫_{ξ ∈ A} γ_t(ω, B) dP(ω)`. -/
theorem condLaw_ge_one {t : ℝ} (ht : 1 ≤ t) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P ((Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B)) =
      ∫⁻ ω in Prod.fst ⁻¹' A, ENNReal.ofReal (condLaw t ω B) ∂P := by
  have hcond : ∀ ω : Ω, ENNReal.ofReal (condLaw t ω B) =
      ∫⁻ x in B, jointDensity (ω.1, x) ∂μ := by
    intro ω
    unfold condLaw
    have hcongr : ∀ x : E, pDens t x ω = c * Uopen.indicator (1 : E → ℝ) (x + ω.1) :=
      fun x => pDens_eq_of_ge ht x ω
    simp_rw [hcongr]
    have hmeas_x : Measurable (fun x : E => c * Uopen.indicator (1 : E → ℝ) (x + ω.1)) :=
      measurable_const.mul ((measurable_const.indicator measurableSet_Uopen).comp (measurable_id.add_const ω.1))
    have hnn : ∀ x : E, 0 ≤ c * Uopen.indicator (1 : E → ℝ) (x + ω.1) :=
      fun x => mul_nonneg c_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hint : IntegrableOn (fun x : E => c * Uopen.indicator (1 : E → ℝ) (x + ω.1)) B μ := by
      refine Integrable.integrableOn ?_
      refine Integrable.of_bound hmeas_x.aestronglyMeasurable c (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hnn x)]
      by_cases hx : x + ω.1 ∈ Uopen
      · simp [hx]
      · simp [hx, c_pos.le]
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    rfl
  simp_rw [hcond]
  have hmeas_g : Measurable (fun u : E => ∫⁻ x in B, jointDensity (u, x) ∂μ) :=
    measurable_jointDensity.lintegral_prod_right'
  have hrhs : ∫⁻ ω in Prod.fst ⁻¹' A, (∫⁻ x in B, jointDensity (ω.1, x) ∂μ) ∂P =
      ∫⁻ u in A, (∫⁻ x in B, jointDensity (u, x) ∂μ) ∂μ := by
    rw [← setLIntegral_map hA hmeas_g measurable_fst, map_fst_P]
  rw [hrhs, P, withDensity_apply _ ((measurable_fst hA).inter (measurable_snd hB))]
  have hpre : (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) = A ×ˢ B := by ext ⟨u, j⟩; simp
  rw [hpre, setLIntegral_prod _ measurable_jointDensity.aemeasurable]

/-- Martingale property (Lemma 1.10(ii)): `E[p_1^x] = 1 = p_0^x` for every `x ∈ E`. -/
theorem integral_pDens_one (x : E) : ∫ ω, pDens 1 x ω ∂P = 1 := by
  have hmeas : Measurable (fun u : E => c * Uopen.indicator (1 : E → ℝ) (x + u)) :=
    measurable_const.mul ((measurable_const.indicator measurableSet_Uopen).comp (measurable_const.add measurable_id))
  have hnn : ∀ u : E, 0 ≤ c * Uopen.indicator (1 : E → ℝ) (x + u) :=
    fun u => mul_nonneg c_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hint : Integrable (fun u : E => c * Uopen.indicator (1 : E → ℝ) (x + u)) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable c (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hnn u)]
    by_cases hu : x + u ∈ Uopen
    · simp [hu]
    · simp [hu, c_pos.le]
  calc ∫ ω, pDens 1 x ω ∂P
      = ∫ ω, c * Uopen.indicator (1 : E → ℝ) (x + ω.1) ∂P := by
          congr 1; funext ω; exact pDens_eq_of_ge le_rfl x ω
    _ = ∫ u, c * Uopen.indicator (1 : E → ℝ) (x + u) ∂(P.map Prod.fst) := by
          rw [integral_map measurable_fst.aemeasurable hmeas.aestronglyMeasurable]
    _ = ∫ u, c * Uopen.indicator (1 : E → ℝ) (x + u) ∂μ := by rw [map_fst_P]
    _ = ∫ u, c * Uopen.indicator (1 : E → ℝ) (u + x) ∂μ := by
          congr 1; funext u; rw [add_comm]
    _ = ∫ u, c * Uopen.indicator (1 : E → ℝ) u ∂μ :=
          integral_add_right_eq_self (fun z => c * Uopen.indicator (1 : E → ℝ) z) x
    _ = c * ∫ u, Uopen.indicator (1 : E → ℝ) u ∂μ := integral_const_mul _ _
    _ = c * (μ Uopen).toReal := by
          congr 1
          simp [integral_indicator_one measurableSet_Uopen, Measure.real]
    _ = 1 := c_mul_mu_Uopen

/-- The step filtration `ℱ_t = ⊥` for `t < 1` and `ℱ_t = σ(ξ)` for `t ≥ 1`. -/
noncomputable def filt : Filtration ℝ (inferInstance : MeasurableSpace Ω) where
  seq t := if t < 1 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance
  mono' s t hst := by
    by_cases hs : s < 1
    · simp [hs]
    · have ht : ¬ t < 1 := not_lt.mpr (le_trans (not_lt.mp hs) hst)
      simp [hs, ht]
  le' t := by
    split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le

/-- Jump-to-zero time (eq. 1.5): first zero `ζ = sInf {t ≥ 0 | f t = 0}` on the event
    that `f` has a strictly positive left limit at `ζ`, and `⊤` otherwise. -/
noncomputable def jumpTime (f : ℝ → ℝ) : ENNReal := by
  classical
  let ζ : ℝ := sInf {t : ℝ | 0 ≤ t ∧ f t = 0}
  exact if (∃ t : ℝ, 0 ≤ t ∧ f t = 0) ∧ (∃ L : ℝ, 0 < L ∧ Tendsto f (𝓝[<] ζ) (𝓝 L))
    then ENNReal.ofReal ζ else ⊤

/-- Exact characterization of `jumpTime` on a step function with positive initial value. -/
lemma jumpTime_step_lt_top_iff {a b : ℝ} (ha : 0 < a) :
    jumpTime (fun t => if t < 1 then a else b) < ⊤ ↔ b = 0 := by
  classical
  unfold jumpTime
  let f : ℝ → ℝ := fun t => if t < 1 then a else b
  change (if (∃ t : ℝ, 0 ≤ t ∧ f t = 0) ∧
      (∃ L : ℝ, 0 < L ∧ Tendsto f (𝓝[<] sInf {t : ℝ | 0 ≤ t ∧ f t = 0}) (𝓝 L))
    then ENNReal.ofReal (sInf {t : ℝ | 0 ≤ t ∧ f t = 0}) else ⊤) < ⊤ ↔ b = 0
  by_cases hb : b = 0
  · have hex : ∃ t : ℝ, 0 ≤ t ∧ f t = 0 := ⟨1, zero_le_one, by simp [f, hb]⟩
    have hset : {t : ℝ | 0 ≤ t ∧ f t = 0} = Set.Ici (1 : ℝ) := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici, f]
      by_cases ht : t < 1
      · simp [ht, ha.ne', not_le.mpr ht]
      · simp [ht, hb, not_lt.mp ht, le_trans zero_le_one (not_lt.mp ht)]
    have hinf : sInf {t : ℝ | 0 ≤ t ∧ f t = 0} = 1 := by
      rw [hset, csInf_Ici]
    have htend : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 a) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [f, show t < 1 from ht]
    have hcond : (∃ t : ℝ, 0 ≤ t ∧ f t = 0) ∧
        (∃ L : ℝ, 0 < L ∧ Tendsto f (𝓝[<] sInf {t : ℝ | 0 ≤ t ∧ f t = 0}) (𝓝 L)) :=
      ⟨hex, a, ha, by rwa [hinf]⟩
    simp [hb, hcond]
  · have hno : ¬ ∃ t : ℝ, 0 ≤ t ∧ f t = 0 := by
      rintro ⟨t, _, ht0⟩
      simp only [f] at ht0
      split_ifs at ht0
      · exact ha.ne' ht0
      · exact hb ht0
    simp [hb, hno]

/-- `η^x(ω)`: time at which `t ↦ p_t^x(ω)` jumps to zero (eq. 1.5). -/
noncomputable def ηX (x : E) (ω : Ω) : ENNReal :=
  jumpTime (fun t => pDens t x ω)

/-- `η^B(ω)`: time at which `t ↦ γ_t(ω, B)` jumps to zero (eq. 1.5). -/
noncomputable def ηB (B : Set E) (ω : Ω) : ENNReal :=
  jumpTime (fun t => condLaw t ω B)

lemma ηX_lt_top_iff (x : E) (ω : Ω) : ηX x ω < ⊤ ↔ x + ω.1 ∈ Sclosed := by
  unfold ηX pDens
  rw [jumpTime_step_lt_top_iff one_pos, Sclosed]
  by_cases hx : x + ω.1 ∈ Uopen
  · simp [hx, c_pos.ne']
  · simp [hx]

/-- Claim 1: For every `x ∈ E`, `P[η^x < ∞] = μ(Sclosed) ≥ 1/2`, and hence
    `∫_E P[η^x < ∞] dμ(x) ≥ 1/2 > 0`. -/
theorem prob_etaX_lt_top (x : E) : (P {ω | ηX x ω < ⊤}).toReal = (μ Sclosed).toReal := by
  have hset : {ω : Ω | ηX x ω < ⊤} = Prod.fst ⁻¹' ((fun u : E => x + u) ⁻¹' Sclosed) := by
    ext ω; simp [ηX_lt_top_iff]
  rw [hset, ← Measure.map_apply measurable_fst ((measurable_const_add x) measurableSet_Sclosed),
    map_fst_P]
  have hpre : (fun u : E => x + u) ⁻¹' Sclosed = (fun u : E => u + x) ⁻¹' Sclosed := by
    ext u; simp [add_comm]
  rw [hpre, measure_preimage_add_right μ x Sclosed]

theorem integral_prob_etaX_ge_half :
    (1 / 2 : ℝ) ≤ ∫ x, (P {ω | ηX x ω < ⊤}).toReal ∂μ := by
  simp_rw [prob_etaX_lt_top]
  rw [integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  exact mu_Sclosed_toReal_ge_half

theorem integral_prob_etaX_pos :
    0 < ∫ x, (P {ω | ηX x ω < ⊤}).toReal ∂μ :=
  lt_of_lt_of_le (by norm_num) integral_prob_etaX_ge_half

/-- Helper: `condLaw 1 ω B = c · (μ ((B + ω.1) ∩ Uopen)).toReal`. -/
lemma condLaw_one_eq (ω : Ω) (B : Set E) :
    condLaw 1 ω B = c * (μ ((fun x : E => x + ω.1) ⁻¹' Uopen ∩ B)).toReal := by
  unfold condLaw
  have hcongr : ∀ x : E, pDens 1 x ω = c * Uopen.indicator (1 : E → ℝ) (x + ω.1) :=
    fun x => pDens_eq_of_ge le_rfl x ω
  simp_rw [hcongr, integral_const_mul]
  congr 1
  have hpre : ∀ x : E, Uopen.indicator (1 : E → ℝ) (x + ω.1) =
      ((fun y : E => y + ω.1) ⁻¹' Uopen).indicator (1 : E → ℝ) x := by
    intro x
    by_cases hx : x + ω.1 ∈ Uopen <;> simp [hx]
  simp_rw [hpre]
  have hmeas_pre : MeasurableSet ((fun y : E => y + ω.1) ⁻¹' Uopen) :=
    (measurable_add_const ω.1) measurableSet_Uopen
  rw [setIntegral_indicator hmeas_pre]
  simp [Measure.real, Set.inter_comm B]

lemma ηB_lt_top_iff {B : Set E} (hB : MeasurableSet B) (hBpos : 0 < μ B) (ω : Ω) :
    ηB B ω < ⊤ ↔ μ ((fun x : E => x + ω.1) ⁻¹' Uopen ∩ B) = 0 := by
  have hstep : (fun t : ℝ => condLaw t ω B) =
      (fun t : ℝ => if t < 1 then (μ B).toReal else condLaw 1 ω B) := by
    funext t
    by_cases ht : t < 1
    · rw [ite_eq_left ht, condLaw_lt_one ht ω hB, ← Measure.map_apply measurable_snd hB, map_snd_P]
    · rw [ite_eq_right ht]
      unfold condLaw
      congr 1; funext x
      rw [pDens_eq_of_ge (not_lt.mp ht), pDens_eq_of_ge le_rfl]
  unfold ηB
  rw [hstep, jumpTime_step_lt_top_iff (ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B)),
    condLaw_one_eq ω B, mul_eq_zero, or_iff_right c_pos.ne', ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (measure_ne_top μ _)

/-- Measurability of the set `C = {u ∈ E : μ ((· + u)⁻¹ Uopen ∩ B) = 0}`. -/
lemma measurableSet_zeroSet {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet {u : E | μ ((fun x : E => x + u) ⁻¹' Uopen ∩ B) = 0} := by
  have heq : ∀ u : E, μ ((fun x : E => x + u) ⁻¹' Uopen ∩ B) =
      ∫⁻ x, (Uopen.indicator (1 : E → ENNReal) (x + u) * B.indicator (1 : E → ENNReal) x) ∂μ := by
    intro u
    rw [← lintegral_indicator_one (((measurable_add_const u) measurableSet_Uopen).inter hB)]
    refine lintegral_congr fun x => ?_
    by_cases hx1 : x + u ∈ Uopen <;> by_cases hx2 : x ∈ B <;> simp [hx1, hx2]
  simp_rw [heq]
  have hm : Measurable (fun p : E × E =>
      Uopen.indicator (1 : E → ENNReal) (p.2 + p.1) * B.indicator (1 : E → ENNReal) p.2) :=
    ((measurable_const.indicator measurableSet_Uopen).comp (measurable_snd.add measurable_fst)).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  exact hm.lintegral_prod_right' (measurableSet_singleton 0)

/-- L¹ approximation of an indicator `B.indicator 1` by a continuous function `g : E → [0, 1]`
    on the compact metric space `E = AddCircle 1` via regularity + Urysohn's lemma. -/
private lemma exists_continuous_L1_approx_indicator {B : Set E} (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∫ x, |B.indicator (1 : E → ℝ) x - g x| ∂μ < ε := by
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  have hBfin : μ B ≠ ⊤ := measure_ne_top μ B
  by_cases hB0 : μ B = 0
  · refine ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hae : (fun x : E => |B.indicator (1 : E → ℝ) x - 0|) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      have h0 : ∀ᵐ x ∂μ, x ∉ B := by
        rw [ae_iff]; simpa using hB0
      filter_upwards [h0] with x hx
      simp [hx]
    rw [integral_congr_ae hae, integral_zero]
    exact hε
  -- Inner compact approximation K ⊆ B
  obtain ⟨K, hKB, hKcpt, hKlt⟩ :=
    hB.exists_lt_isCompact_of_ne_top hBfin (ENNReal.sub_lt_self hBfin hB0 hε2.ne')
  -- Outer open approximation O ⊇ B
  obtain ⟨O, hBO, hOopen, _, hOlt⟩ := hB.exists_isOpen_sdiff_lt hBfin hε2.ne'
  -- Disjoint closed sets K and Oᶜ
  have hdisj : Disjoint K Oᶜ := by
    rw [disjoint_compl_right_iff_subset]
    exact hKB.trans hBO
  -- Urysohn's lemma gives g₀ : C(E, ℝ) with g₀ = 0 on K, g₀ = 1 on Oᶜ, g₀ ∈ [0, 1]; take g = 1 - g₀
  obtain ⟨g₀, hgK, hgO, hg01⟩ :=
    exists_continuous_zero_one_of_isClosed hKcpt.isClosed hOopen.isClosed_compl hdisj
  let g : E → ℝ := fun x => 1 - g₀ x
  have hg_cont : Continuous g := continuous_const.sub g₀.continuous
  have hg_bounds : ∀ x : E, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨by linarith [(hg01 x).2], by linarith [(hg01 x).1]⟩
  refine ⟨g, hg_cont, hg_bounds, ?_⟩
  have hdiff_le : ∀ x : E, |B.indicator (1 : E → ℝ) x - g x| ≤ (O \ K).indicator (1 : E → ℝ) x := by
    intro x
    by_cases hxK : x ∈ K
    · have hxB : x ∈ B := hKB hxK
      have hgx : g x = 1 := by simp [g, hgK hxK]
      simp [hxB, hxK, hgx]
    · by_cases hxO : x ∈ O
      · simp only [indicator_of_mem (show x ∈ O \ K from ⟨hxO, hxK⟩), Pi.one_apply]
        by_cases hxB : x ∈ B
        · simp only [indicator_of_mem hxB, Pi.one_apply]
          rw [abs_of_nonneg (by linarith [(hg_bounds x).2])]
          linarith [(hg_bounds x).1]
        · simp only [indicator_of_notMem hxB, zero_sub, abs_neg,
            abs_of_nonneg (hg_bounds x).1]
          exact (hg_bounds x).2
      · have hxB : x ∉ B := fun hb => hxO (hBO hb)
        have hgx : g x = 0 := by simp [g, hgO hxO]
        simp [hxB, hxO, hgx]
  have hdiff_int : Integrable (fun x : E => |B.indicator (1 : E → ℝ) x - g x|) μ := by
    refine Integrable.abs (Integrable.of_bound
      ((measurable_const.indicator hB).sub hg_cont.measurable).aestronglyMeasurable 2
      (Eventually.of_forall fun x => ?_))
    calc |B.indicator (1 : E → ℝ) x - g x|
        ≤ |B.indicator (1 : E → ℝ) x| + |g x| := abs_sub _ _
      _ ≤ 1 + 1 := by
          gcongr
          · by_cases hx : x ∈ B <;> simp [hx]
          · rw [abs_of_nonneg (hg_bounds x).1]; exact (hg_bounds x).2
      _ = 2 := by norm_num
  have hOK_meas : MeasurableSet (O \ K) := hOopen.measurableSet.diff hKcpt.isClosed.measurableSet
  have hOK_int : Integrable ((O \ K).indicator (1 : E → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hOK_meas
  have hμOK : μ (O \ K) < ENNReal.ofReal ε := by
    have hsub : O \ K ⊆ (O \ B) ∪ (B \ K) := by
      intro x ⟨hxO, hxK⟩
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hxK⟩
      · exact Or.inl ⟨hxO, hxB⟩
    have hBK_lt : μ (B \ K) < ENNReal.ofReal (ε / 2) := by
      have hKfin : μ K ≠ ⊤ := measure_ne_top μ K
      rw [measure_sdiff hKB hKcpt.isClosed.measurableSet.nullMeasurableSet hKfin]
      have hsum : μ B < ENNReal.ofReal (ε / 2) + μ K := by
        calc μ B
            ≤ (μ B - ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) := le_tsub_add
          _ < μ K + ENNReal.ofReal (ε / 2) :=
              ENNReal.add_lt_add_right (ENNReal.ofReal_ne_top (r := ε / 2)) hKlt
          _ = ENNReal.ofReal (ε / 2) + μ K := add_comm _ _
      exact (ENNReal.sub_lt_iff_lt_right hKfin (measure_mono hKB)).mpr hsum
    calc μ (O \ K)
        ≤ μ ((O \ B) ∪ (B \ K)) := measure_mono hsub
      _ ≤ μ (O \ B) + μ (B \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hOlt hBK_lt
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  calc ∫ x, |B.indicator (1 : E → ℝ) x - g x| ∂μ
      ≤ ∫ x, (O \ K).indicator (1 : E → ℝ) x ∂μ :=
        integral_mono hdiff_int hOK_int hdiff_le
    _ = (μ (O \ K)).toReal := by simp [integral_indicator_one hOK_meas, Measure.real]
    _ < (ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμOK
    _ = ε := ENNReal.toReal_ofReal hε.le

/-- Continuity of the circular convolution `f(z) = ∫ u, B.indicator 1 (z - u) * C.indicator 1 u dμ`. -/
private lemma continuous_indicator_conv {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Continuous (fun z : E => ∫ u, B.indicator (1 : E → ℝ) (z - u) * C.indicator (1 : E → ℝ) u ∂μ) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  obtain ⟨g, hg_cont, hg01, hg_err⟩ := exists_continuous_L1_approx_indicator hB (show 0 < ε / 3 by linarith)
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hgδ⟩ := huc (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun z' hz' => ?_⟩
  rw [Real.dist_eq]
  let f : E → ℝ := fun w => ∫ u, B.indicator (1 : E → ℝ) (w - u) * C.indicator (1 : E → ℝ) u ∂μ
  let fg : E → ℝ := fun w => ∫ u, g (w - u) * C.indicator (1 : E → ℝ) u ∂μ
  have happrox : ∀ w : E, |f w - fg w| < ε / 3 := by
    intro w
    have h1 : Integrable (fun u => B.indicator (1 : E → ℝ) (w - u) * C.indicator (1 : E → ℝ) u) μ := by
      refine Integrable.of_bound
        (((measurable_const.indicator hB).comp (measurable_const.sub measurable_id)).mul
          (measurable_const.indicator hC)).aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      by_cases h1 : w - u ∈ B <;> by_cases h2 : u ∈ C <;> simp [h1, h2]
    have h2 : Integrable (fun u => g (w - u) * C.indicator (1 : E → ℝ) u) μ := by
      refine Integrable.of_bound
        ((hg_cont.comp (continuous_const.sub continuous_id)).measurable.mul
          (measurable_const.indicator hC)).aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      by_cases hC' : u ∈ C <;> simp [hC', abs_of_nonneg (hg01 _).1, (hg01 _).2]
    have hsub : f w - fg w = ∫ u, (B.indicator (1 : E → ℝ) (w - u) - g (w - u)) * C.indicator (1 : E → ℝ) u ∂μ := by
      rw [← integral_sub h1 h2]
      congr 1; funext u; ring
    have hle1 : |f w - fg w| ≤ ∫ u, |B.indicator (1 : E → ℝ) (w - u) - g (w - u)| ∂μ := by
      rw [hsub]
      calc |∫ u, (B.indicator (1 : E → ℝ) (w - u) - g (w - u)) * C.indicator (1 : E → ℝ) u ∂μ|
          ≤ ∫ u, |(B.indicator (1 : E → ℝ) (w - u) - g (w - u)) * C.indicator (1 : E → ℝ) u| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u, |B.indicator (1 : E → ℝ) (w - u) - g (w - u)| ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_
              (Eventually.of_forall fun u => ?_)
            · refine Integrable.abs (Integrable.of_bound
                (((measurable_const.indicator hB).sub hg_cont.measurable).comp
                  (measurable_const.sub measurable_id)).aestronglyMeasurable 2
                (Eventually.of_forall fun u => ?_))
              calc ‖B.indicator (1 : E → ℝ) (w - u) - g (w - u)‖
                  ≤ ‖B.indicator (1 : E → ℝ) (w - u)‖ + ‖g (w - u)‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := by
                    gcongr
                    · by_cases h' : w - u ∈ B <;> simp [h']
                    · rw [Real.norm_of_nonneg (hg01 _).1]; exact (hg01 _).2
                _ = 2 := by norm_num
            · dsimp only
              rw [abs_mul]
              by_cases hu : u ∈ C <;> simp [hu, abs_nonneg]
    have htrans : ∫ u, |B.indicator (1 : E → ℝ) (w - u) - g (w - u)| ∂μ =
        ∫ x, |B.indicator (1 : E → ℝ) x - g x| ∂μ :=
      integral_sub_left_eq_self (fun x => |B.indicator (1 : E → ℝ) x - g x|) μ w
    linarith [hle1, htrans, hg_err]
  have hmid : |fg z' - fg z| ≤ ε / 3 := by
    have h2' : ∀ w : E, Integrable (fun u => g (w - u) * C.indicator (1 : E → ℝ) u) μ := by
      intro w
      refine Integrable.of_bound
        ((hg_cont.comp (continuous_const.sub continuous_id)).measurable.mul
          (measurable_const.indicator hC)).aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      by_cases hC' : u ∈ C <;> simp [hC', abs_of_nonneg (hg01 _).1, (hg01 _).2]
    have hsub : fg z' - fg z = ∫ u, (g (z' - u) - g (z - u)) * C.indicator (1 : E → ℝ) u ∂μ := by
      rw [← integral_sub (h2' z') (h2' z)]
      congr 1; funext u; ring
    rw [hsub]
    calc |∫ u, (g (z' - u) - g (z - u)) * C.indicator (1 : E → ℝ) u ∂μ|
        ≤ ∫ u, |(g (z' - u) - g (z - u)) * C.indicator (1 : E → ℝ) u| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u, (ε / 3) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [abs_mul]
          have hdu : dist (z' - u) (z - u) < δ := by
            simpa [dist_sub_right] using hz'
          have hgd : |g (z' - u) - g (z - u)| < ε / 3 := by
            simpa [Real.dist_eq] using hgδ hdu
          by_cases hu : u ∈ C
          · simp [hu, hgd.le]
          · simp [hu]; linarith
      _ = ε / 3 := by simp
  have htri : |f z' - f z| ≤ |f z' - fg z'| + |fg z' - fg z| + |f z - fg z| := by
    calc |f z' - f z|
        = |(f z' - fg z') + (fg z' - fg z) + (fg z - f z)| := by ring_nf
      _ ≤ |(f z' - fg z') + (fg z' - fg z)| + |fg z - f z| := abs_add_le _ _
      _ ≤ |f z' - fg z'| + |fg z' - fg z| + |fg z - f z| := by linarith [abs_add_le (f z' - fg z') (fg z' - fg z)]
      _ = |f z' - fg z'| + |fg z' - fg z| + |f z - fg z| := by rw [abs_sub_comm (fg z) (f z)]
  linarith [happrox z', happrox z, hmid, htri]

/-- Claim 2: For every measurable set `B ⊆ E` with `μ B > 0`, `P[η^B < ∞] = 0`. -/
theorem prob_etaB_lt_top_eq_zero {B : Set E} (hB : MeasurableSet B) (hBpos : 0 < μ B) :
    P {ω | ηB B ω < ⊤} = 0 := by
  let C : Set E := {u : E | μ ((fun x : E => x + u) ⁻¹' Uopen ∩ B) = 0}
  have hC : MeasurableSet C := measurableSet_zeroSet hB
  have hset : {ω : Ω | ηB B ω < ⊤} = Prod.fst ⁻¹' C := by
    ext ω; exact ηB_lt_top_iff hB hBpos ω
  rw [hset, ← Measure.map_apply measurable_fst hC, map_fst_P]
  by_contra hCne
  have hCpos : 0 < μ C := pos_iff_ne_zero.mpr hCne
  -- Circular convolution f(z) = ∫ u, 1_B(z - u) * 1_C(u) dμ
  let f : E → ℝ := fun z => ∫ u, B.indicator (1 : E → ℝ) (z - u) * C.indicator (1 : E → ℝ) u ∂μ
  have hf_cont : Continuous f := continuous_indicator_conv hB hC
  have hf_nn : ∀ z : E, 0 ≤ f z := fun z =>
    integral_nonneg fun u => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  -- Total integral of f equals μ(B) * μ(C) > 0 by Tonelli
  have hf_int_eq : ∫ z, f z ∂μ = (μ B).toReal * (μ C).toReal := by
    have hprod_int : Integrable (fun p : E × E => B.indicator (1 : E → ℝ) (p.1 - p.2) * C.indicator (1 : E → ℝ) p.2)
        (μ.prod μ) := by
      refine Integrable.of_bound
        (((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd)).mul
          ((measurable_const.indicator hC).comp measurable_snd)).aestronglyMeasurable 1
        (Eventually.of_forall fun p => ?_)
      by_cases h1 : p.1 - p.2 ∈ B <;> by_cases h2 : p.2 ∈ C <;> simp [h1, h2]
    rw [show (∫ z, f z ∂μ) = ∫ z, ∫ u, B.indicator (1 : E → ℝ) (z - u) * C.indicator (1 : E → ℝ) u ∂μ ∂μ from rfl]
    rw [integral_integral_swap hprod_int]
    have hinner : ∀ u : E, ∫ z, B.indicator (1 : E → ℝ) (z - u) * C.indicator (1 : E → ℝ) u ∂μ =
        (μ B).toReal * C.indicator (1 : E → ℝ) u := by
      intro u
      rw [integral_mul_const, integral_sub_right_eq_self (fun z => B.indicator (1 : E → ℝ) z) u]
      simp [integral_indicator_one hB, Measure.real]
    simp_rw [hinner, integral_const_mul]
    simp [integral_indicator_one hC, Measure.real]
  have hf_int_pos : 0 < ∫ z, f z ∂μ := by
    rw [hf_int_eq]
    exact mul_pos (ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B))
      (ENNReal.toReal_pos hCpos.ne' (measure_ne_top μ C))
  -- Therefore V = {z | 0 < f z} is a nonempty open set
  have hV_nonempty : ({z : E | 0 < f z}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ z : E, f z = 0 := fun z =>
      le_antisymm (not_lt.mp fun h => by
        have : z ∈ ({z : E | 0 < f z}) := h
        rw [hempty] at this; exact this) (hf_nn z)
    simp [hzero] at hf_int_pos
  have hV_open : IsOpen {z : E | 0 < f z} := isOpen_lt continuous_const hf_cont
  -- Since Uopen is open and dense, V ∩ Uopen is nonempty open, so μ(V ∩ Uopen) > 0
  have hVU_open : IsOpen ({z : E | 0 < f z} ∩ Uopen) := hV_open.inter isOpen_Uopen
  have hVU_nonempty : ({z : E | 0 < f z} ∩ Uopen).Nonempty :=
    dense_Uopen.inter_open_nonempty _ hV_open hV_nonempty
  have hVU_pos : 0 < μ ({z : E | 0 < f z} ∩ Uopen) := hVU_open.measure_pos μ hVU_nonempty
  -- On Uopen, ∫_Uopen f dμ > 0
  have hU_int_pos : 0 < ∫ z in Uopen, f z ∂μ := by
    have hpos_vu : 0 < ∫ z in ({z : E | 0 < f z} ∩ Uopen), f z ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf_nn)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).integrableOn]
      have hsup : Function.support f ∩ ({z : E | 0 < f z} ∩ Uopen) = {z : E | 0 < f z} ∩ Uopen := by
        ext z; simp only [mem_inter_iff, Function.mem_support]
        exact ⟨fun h => h.2, fun h => ⟨h.1.ne', h⟩⟩
      rw [hsup]
      exact hVU_pos
    exact lt_of_lt_of_le hpos_vu (setIntegral_mono_set
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).integrableOn
      (Eventually.of_forall hf_nn)
      (Eventually.of_forall inter_subset_right))
  -- On the other hand, ∫_Uopen f dμ = 0 by Tonelli and the definition of C
  have hU_int_zero : ∫ z in Uopen, f z ∂μ = 0 := by
    have hprod_int : Integrable (fun p : E × E => B.indicator (1 : E → ℝ) (p.1 - p.2) * C.indicator (1 : E → ℝ) p.2)
        ((μ.restrict Uopen).prod μ) := by
      refine Integrable.of_bound
        (((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd)).mul
          ((measurable_const.indicator hC).comp measurable_snd)).aestronglyMeasurable 1
        (Eventually.of_forall fun p => ?_)
      by_cases h1 : p.1 - p.2 ∈ B <;> by_cases h2 : p.2 ∈ C <;> simp [h1, h2]
    rw [show (∫ z in Uopen, f z ∂μ) = ∫ z, ∫ u, B.indicator (1 : E → ℝ) (z - u) * C.indicator (1 : E → ℝ) u ∂μ ∂(μ.restrict Uopen) from rfl]
    rw [integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ C
    · simp only [indicator_of_mem hu, Pi.one_apply, mul_one]
      have hsub : ∫ z in Uopen, B.indicator (1 : E → ℝ) (z - u) ∂μ =
          (μ ((fun x : E => x + u) ⁻¹' Uopen ∩ B)).toReal := by
        have h1 : ∫ z in Uopen, B.indicator (1 : E → ℝ) (z - u) ∂μ =
            ∫ z, Uopen.indicator (1 : E → ℝ) z * B.indicator (1 : E → ℝ) (z - u) ∂μ := by
          rw [← integral_indicator measurableSet_Uopen]
          congr 1; funext z
          by_cases hz : z ∈ Uopen <;> simp [hz]
        rw [h1, ← integral_add_right_eq_self (fun z => Uopen.indicator (1 : E → ℝ) z * B.indicator (1 : E → ℝ) (z - u)) u]
        have h2 : ∀ x : E, Uopen.indicator (1 : E → ℝ) (x + u) * B.indicator (1 : E → ℝ) (x + u - u) =
            ((fun y : E => y + u) ⁻¹' Uopen ∩ B).indicator (1 : E → ℝ) x := by
          intro x
          simp only [add_sub_cancel_right]
          by_cases hx1 : x + u ∈ Uopen <;> by_cases hx2 : x ∈ B <;> simp [hx1, hx2]
        simp_rw [h2]
        rw [integral_indicator_one (((measurable_add_const u) measurableSet_Uopen).inter hB)]
        simp [Measure.real]
      rw [hsub, hu, ENNReal.toReal_zero]; rfl
    · simp [hu]
  linarith [hU_int_pos, hU_int_zero]

/-- `p_t^x` is a genuine Mathlib `Martingale` with respect to the step filtration `filt`. -/
theorem martingale_pDens (x : E) : Martingale (fun t ω => pDens t x ω) filt P := by
  have hsm : ∀ t : ℝ, StronglyMeasurable[filt t] (fun ω => pDens t x ω) := by
    intro t
    change StronglyMeasurable[if t < 1 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance] _
    by_cases ht : t < 1
    · rw [ite_eq_left ht]
      have : (fun ω => pDens t x ω) = fun _ => (1 : ℝ) := funext fun ω => pDens_eq_one_of_lt ht x ω
      rw [this]
      exact stronglyMeasurable_const
    · rw [ite_eq_right ht]
      have : (fun ω => pDens t x ω) = fun ω => c * Uopen.indicator (1 : E → ℝ) (x + ω.1) :=
        funext fun ω => pDens_eq_of_ge (not_lt.mp ht) x ω
      rw [this]
      have hg : Measurable (fun u : E => c * Uopen.indicator (1 : E → ℝ) (x + u)) :=
        measurable_const.mul ((measurable_const.indicator measurableSet_Uopen).comp (measurable_const_add x))
      exact (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hint : ∀ t : ℝ, Integrable (fun ω => pDens t x ω) P := by
    intro t
    refine Integrable.of_bound ((hsm t).mono (filt.le t)).aestronglyMeasurable c
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pDens_nonneg t x ω)]
    exact pDens_le_c t x ω
  refine ⟨hsm, fun i j hij => ?_⟩
  dsimp only
  by_cases hi : i < 1
  · have hfi : filt i = ⊥ := by change (if i < 1 then _ else _) = _; exact ite_eq_left hi
    have hpi : (fun ω => pDens i x ω) = fun _ => (1 : ℝ) := funext fun ω => pDens_eq_one_of_lt hi x ω
    rw [hfi, hpi, condExp_bot (μ := P)]
    by_cases hj : j < 1
    · have hpj : (fun ω => pDens j x ω) = fun _ => (1 : ℝ) := funext fun ω => pDens_eq_one_of_lt hj x ω
      simp [hpj]
    · have hpj : (fun ω => pDens j x ω) = fun ω => pDens 1 x ω := funext fun ω => by
        rw [pDens_eq_of_ge (not_lt.mp hj), pDens_eq_of_ge le_rfl]
      rw [hpj, integral_pDens_one x]
  · have hj : ¬ j < 1 := not_lt.mpr (le_trans (not_lt.mp hi) hij)
    have hpeq : (fun ω => pDens j x ω) = fun ω => pDens i x ω := funext fun ω => by
      rw [pDens_eq_of_ge (not_lt.mp hj), pDens_eq_of_ge (not_lt.mp hi)]
    rw [hpeq, condExp_of_stronglyMeasurable (filt.le i) (hsm i) (hint i)]

/-- Conditional-law identity as a genuine Mathlib conditional expectation:
    `P[1_{J ∈ B} | filt t] =ᵐ[P] condLaw t · B` for every `t : ℝ` and measurable `B ⊆ E`. -/
theorem condExp_indicator_J_eq_condLaw (t : ℝ) {B : Set E} (hB : MeasurableSet B) :
    P[(Prod.snd ⁻¹' B).indicator (1 : Ω → ℝ) | filt t] =ᵐ[P] fun ω => condLaw t ω B := by
  by_cases ht : t < 1
  · have hft : filt t = ⊥ := by change (if t < 1 then _ else _) = _; exact ite_eq_left ht
    rw [hft, condExp_bot (μ := P)]
    refine Eventually.of_forall fun ω => ?_
    dsimp only
    rw [condLaw_lt_one ht ω hB, integral_indicator_one (measurable_snd hB)]
    rfl
  · have ht1 : 1 ≤ t := not_lt.mp ht
    have hft : filt t = MeasurableSpace.comap Prod.fst inferInstance := by
      change (if t < 1 then _ else _) = _; exact ite_eq_right ht
    rw [hft]
    have hsm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (fun ω => condLaw t ω B) := by
      have hg : Measurable (fun u : E => ∫ x in B, c * Uopen.indicator (1 : E → ℝ) (x + u) ∂μ) := by
        have hm : Measurable (fun p : E × E => c * Uopen.indicator (1 : E → ℝ) (p.2 + p.1)) :=
          measurable_const.mul ((measurable_const.indicator measurableSet_Uopen).comp
            (measurable_snd.add measurable_fst))
        exact hm.stronglyMeasurable.integral_prod_right'.measurable
      have heq : (fun ω : Ω => condLaw t ω B) =
          fun ω => ∫ x in B, c * Uopen.indicator (1 : E → ℝ) (x + ω.1) ∂μ := by
        funext ω; unfold condLaw; congr 1; funext x; exact pDens_eq_of_ge ht1 x ω
      rw [heq]
      exact (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable
    have hcond_nn : ∀ ω : Ω, 0 ≤ condLaw t ω B := fun ω =>
      integral_nonneg fun x => pDens_nonneg t x ω
    have hcond_le : ∀ ω : Ω, condLaw t ω B ≤ c := fun ω => by
      calc condLaw t ω B
          ≤ ∫ _x in B, c ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => pDens_nonneg t x ω)
              (integrable_const c) (Eventually.of_forall fun x => pDens_le_c t x ω)
        _ = c * (μ B).toReal := by simp [Measure.real, mul_comm]
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by
              have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := B))
              rwa [ENNReal.toReal_one] at this) c_pos.le
        _ = c := mul_one c
    have hcond_int : Integrable (fun ω => condLaw t ω B) P := by
      refine Integrable.of_bound (hsm.mono measurable_fst.comap_le).aestronglyMeasurable c
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hcond_nn ω)]
      exact hcond_le ω
    have hJ_int : Integrable ((Prod.snd ⁻¹' B).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (measurable_snd hB)
    refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hJ_int
      (fun s _ _ => hcond_int.integrableOn) ?_ hsm.aestronglyMeasurable).symm
    intro s hs _
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hlhs : ∫ ω in Prod.fst ⁻¹' A, condLaw t ω B ∂P =
        (∫⁻ ω in Prod.fst ⁻¹' A, ENNReal.ofReal (condLaw t ω B) ∂P).toReal := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcond_int.integrableOn (Eventually.of_forall hcond_nn),
        ENNReal.toReal_ofReal (integral_nonneg hcond_nn)]
    have hrhs : ∫ ω in Prod.fst ⁻¹' A, (Prod.snd ⁻¹' B).indicator (1 : Ω → ℝ) ω ∂P =
        (P ((Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B))).toReal := by
      rw [setIntegral_indicator (measurable_snd hB)]
      simp [Measure.real]
    rw [hlhs, hrhs, ← condLaw_ge_one ht1 hA hB]

/-- Combined main theorem refuting the converse in Remark 1.13 of
    Acciaio, Fontana & Kardaras (*SPA* 126(6), 2016, pp. 1761–1784; arXiv:1401.7198v3, p. 9),
    stated directly in terms of the Mathlib `Filtration` `filt`, `Martingale`,
    conditional expectation `P[1_{J ∈ B} | filt t]`, and the eq. (1.5) jump times `ηX` and `ηB`. -/
theorem remark_1_13_converse_is_false :
    IsProbabilityMeasure μ ∧
    (∀ x : E, μ {x} = 0) ∧
    IsProbabilityMeasure P ∧
    P.map Prod.fst = μ ∧
    P.map Prod.snd = μ ∧
    (∀ t x ω, 0 ≤ pDens t x ω) ∧
    (∀ t x ω, pDens t x ω ≤ c) ∧
    Measurable (fun q : ℝ × E × Ω => pDens q.1 q.2.1 q.2.2) ∧
    (∀ x : E, Martingale (fun t ω => pDens t x ω) filt P) ∧
    (∀ t ω B, μ B = 0 → condLaw t ω B = 0) ∧
    (∀ t : ℝ, ∀ B : Set E, MeasurableSet B →
      P[(Prod.snd ⁻¹' B).indicator (1 : Ω → ℝ) | filt t] =ᵐ[P] fun ω => condLaw t ω B) ∧
    0 < ∫ x, (P {ω | ηX x ω < ⊤}).toReal ∂μ ∧
    (∀ B : Set E, MeasurableSet B → 0 < μ B → P {ω | ηB B ω < ⊤} = 0) :=
  ⟨inferInstance, measure_singleton_mu, inferInstance, map_fst_P, map_snd_P,
   pDens_nonneg, pDens_le_c, measurable_pDens_joint, martingale_pDens,
   condLaw_eq_zero_of_measure_zero,
   fun t _ hB => condExp_indicator_J_eq_condLaw t hB,
   integral_prob_etaX_pos,
   fun _ hB hBpos => prob_etaB_lt_top_eq_zero hB hBpos⟩

#print axioms AcciaioFontanaKardaras2016.remark_1_13_converse_is_false
#print axioms AcciaioFontanaKardaras2016.martingale_pDens
#print axioms AcciaioFontanaKardaras2016.condExp_indicator_J_eq_condLaw
#print axioms AcciaioFontanaKardaras2016.integral_prob_etaX_pos
#print axioms AcciaioFontanaKardaras2016.prob_etaB_lt_top_eq_zero

end AcciaioFontanaKardaras2016
