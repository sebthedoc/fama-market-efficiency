import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Persuasion by parts: the constant in front of `q²` is not one

Jia, Wang, Xu, *Persuasion by Parts*, arXiv 2611.02845v1, section 5, ask: "is ρ(q) = (1 − o(1)) q²
as q → 0?", where ρ(q) is the infimum of `V_prod(t)` over all instances with `V_joint(t) ≥ q`.

Answer: no.  For every `p ∈ (0, 1]`, with `q = 8p²/9`, the three-source instance below has
`V_joint(1) ≥ q` and `V_prod(1) ≤ 0.99 q²`.
-/

open MeasureTheory

noncomputable section

namespace Parts

/-! ## The instance -/

/-- The small number `ε`. -/
def eps (p : ℝ) : ℝ := p ^ 2 / 100000

/-- Mean of the third source. -/
def lam (p : ℝ) : ℝ := 20 / 3 * eps p * p ^ 2 * (200 / 199)

/-- Prior of sources 1 and 2 (both the same). -/
def prA (p : ℝ) : Fin 3 → ℝ := ![2 * p / 3, p / 3, 1 - p]
/-- Values of sources 1 and 2. -/
def vaA (p : ℝ) : Fin 3 → ℝ := ![1 / 2 - 2 * eps p, 1 / 2 - 9 * eps p, 0]
/-- Prior of source 3. -/
def prB (p : ℝ) : Fin 2 → ℝ := ![lam p / 200, 1 - lam p / 200]
/-- Values of source 3. -/
def vaB : Fin 2 → ℝ := ![200, 0]

/-- The cutoff is `1`; the joint value to be reached. -/
def q (p : ℝ) : ℝ := 8 * p ^ 2 / 9

/-! ## Experiments on one source -/

/-- Law of the signal of a source with finitely many values: `π k` is the law of the signal when
the source sees its `k`-th value. -/
def sigLaw {n : ℕ} {S : Type*} [MeasurableSpace S] (pr : Fin n → ℝ) (π : Fin n → Measure S) :
    Measure S := ∑ k, ENNReal.ofReal (pr k) • π k

/-- `W` is a version of the Bayes posterior: `W k s` is the probability of the `k`-th value given
the signal `s`. -/
structure IsPosterior {n : ℕ} {S : Type*} [MeasurableSpace S] (pr : Fin n → ℝ)
    (π : Fin n → Measure S) (W : Fin n → S → ℝ) : Prop where
  meas : ∀ k, Measurable (W k)
  int : ∀ k, Integrable (W k) (sigLaw pr π)
  bayes : ∀ k E, MeasurableSet E → ∫ s in E, W k s ∂(sigLaw pr π) = pr k * (π k).real E

/-- The same data with the properties holding at every signal. -/
structure Post {n : ℕ} (pr : Fin n → ℝ) (S : Type*) [MeasurableSpace S] where
  ν : Measure S
  prob : IsProbabilityMeasure ν
  w : Fin n → S → ℝ
  meas : ∀ k, Measurable (w k)
  nonneg : ∀ k s, 0 ≤ w k s
  sum_one : ∀ s, ∑ k, w k s = 1
  mean : ∀ k, ∫ s, w k s ∂ν = pr k

attribute [instance] Post.prob

lemma Post.le_one {n : ℕ} {pr : Fin n → ℝ} {S : Type*} [MeasurableSpace S] (P : Post pr S)
    (k : Fin n) (s : S) : P.w k s ≤ 1 := by
  rw [← P.sum_one s]
  exact Finset.single_le_sum (fun i _ => P.nonneg i s) (Finset.mem_univ k)

lemma Post.integrable {n : ℕ} {pr : Fin n → ℝ} {S : Type*} [MeasurableSpace S] (P : Post pr S)
    (k : Fin n) : Integrable (P.w k) P.ν :=
  Integrable.of_bound (P.meas k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (P.nonneg k s)]; exact P.le_one k s)

/-- Every posterior of an experiment can be taken to be a `Post` that agrees with it almost
everywhere. -/
lemma exists_post {n : ℕ} {S : Type*} [MeasurableSpace S] (pr : Fin n → ℝ)
    (hpr : ∀ k, 0 ≤ pr k) (hsum : ∑ k, pr k = 1) (π : Fin n → Measure S)
    [∀ k, IsProbabilityMeasure (π k)] (W : Fin n → S → ℝ) (h : IsPosterior pr π W) :
    ∃ P : Post pr S, P.ν = sigLaw pr π ∧ ∀ᵐ s ∂(sigLaw pr π), ∀ k, P.w k s = W k s := by
  classical
  have hν : IsProbabilityMeasure (sigLaw pr π) := by
    constructor
    simp only [sigLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hpr k), hsum, ENNReal.ofReal_one]
  have hreal : ∀ E, (sigLaw pr π).real E = ∑ k, pr k * (π k).real E := by
    intro E
    simp only [sigLaw, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun k _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpr k)]
  have hnn : ∀ᵐ s ∂(sigLaw pr π), ∀ k, 0 ≤ W k s := by
    rw [ae_all_iff]
    intro k
    refine ae_nonneg_of_forall_setIntegral_nonneg (h.int k) fun E hE _ => ?_
    rw [h.bayes k E hE]
    exact mul_nonneg (hpr k) measureReal_nonneg
  have hs1 : ∀ᵐ s ∂(sigLaw pr π), ∑ k, W k s = 1 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq (fun s => ∑ k, W k s) (fun _ => (1 : ℝ))
      (integrable_finsetSum _ fun k _ => h.int k) (integrable_const _) fun E hE _ => ?_
    rw [integral_finsetSum _ fun k _ => (h.int k).integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, hreal]
    exact Finset.sum_congr rfl fun k _ => h.bayes k E hE
  let good : Set S := {s | (∀ k, 0 ≤ W k s) ∧ ∑ k, W k s = 1}
  have hgood : MeasurableSet good := by
    change MeasurableSet ({s | ∀ k, 0 ≤ W k s} ∩ {s | ∑ k, W k s = 1})
    refine MeasurableSet.inter ?_ ?_
    · have : {s | ∀ k, 0 ≤ W k s} = ⋂ k, {s | 0 ≤ W k s} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (h.meas k)
    · exact measurableSet_eq_fun (Finset.measurable_fun_sum _ fun k _ => h.meas k)
        measurable_const
  let w : Fin n → S → ℝ := fun k s => if s ∈ good then W k s else pr k
  have hae : ∀ᵐ s ∂(sigLaw pr π), ∀ k, w k s = W k s := by
    filter_upwards [hnn, hs1] with s h1 h2 k
    exact if_pos ⟨h1, h2⟩
  refine ⟨⟨sigLaw pr π, hν, w, ?_, ?_, ?_, ?_⟩, rfl, hae⟩
  · exact fun k => Measurable.ite hgood (h.meas k) measurable_const
  · intro k s
    by_cases hs : s ∈ good
    · simp only [w, if_pos hs]; exact hs.1 k
    · simp only [w, if_neg hs]; exact hpr k
  · intro s
    by_cases hs : s ∈ good
    · simp only [w, if_pos hs]; exact hs.2
    · simp only [w, if_neg hs]; exact hsum
  · intro k
    have e : ∫ s, w k s ∂(sigLaw pr π) = ∫ s, W k s ∂(sigLaw pr π) :=
      integral_congr_ae (hae.mono fun s hs => hs k)
    rw [e, ← setIntegral_univ, h.bayes k _ MeasurableSet.univ, probReal_univ, mul_one]

/-! ## Two variables in `[0,1]` with mean `1/3` -/

lemma cdf_bound {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (V : S → ℝ) (hV : Measurable V) (h0 : ∀ s, 0 ≤ V s) (h1 : ∀ s, V s ≤ 1)
    (hm : ∫ s, V s ∂μ = 1 / 3) (x : ℝ) (hx : x < 1) :
    μ.real {s | V s ≤ x} ≤ (2 / 3) / (1 - x) := by
  have hi : Integrable V μ := Integrable.of_bound hV.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (h0 s)]; exact h1 s)
  have hE : MeasurableSet {s | V s ≤ x} := measurableSet_le hV measurable_const
  have key : ∫ s, ({s | V s ≤ x}.indicator (fun _ => 1 - x)) s ∂μ ≤ ∫ s, (1 - V s) ∂μ := by
    refine integral_mono ((integrable_const _).indicator hE) ((integrable_const _).sub hi)
      fun s => ?_
    by_cases hs : V s ≤ x
    · rw [Set.indicator_of_mem (show s ∈ {s | V s ≤ x} from hs)]; linarith
    · rw [Set.indicator_of_notMem (show s ∉ {s | V s ≤ x} from hs)]; linarith [h1 s]
  rw [integral_indicator_const _ hE, smul_eq_mul,
    integral_sub (integrable_const _) hi, hm] at key
  simp at key
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma two_var {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ₁ : Measure S) [IsProbabilityMeasure μ₁] (μ₂ : Measure T) [IsProbabilityMeasure μ₂]
    (V₁ : S → ℝ) (V₂ : T → ℝ) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    (a0 : ∀ s, 0 ≤ V₁ s) (a1 : ∀ s, V₁ s ≤ 1) (am : ∫ s, V₁ s ∂μ₁ = 1 / 3)
    (b0 : ∀ s, 0 ≤ V₂ s) (b1 : ∀ s, V₂ s ≤ 1) (bm : ∫ s, V₂ s ∂μ₂ = 1 / 3)
    (z : ℝ) (hz : 0 ≤ z) :
    (μ₁.prod μ₂).real {x | V₁ x.1 + V₂ x.2 ≤ z} ≤ (12 + 21 * z) / 26 := by
  by_cases hz2 : 2 / 3 ≤ z
  · refine le_trans measureReal_le_one ?_
    rw [le_div_iff₀ (by norm_num)]; linarith
  rw [not_le] at hz2
  have hE : MeasurableSet {x : S × T | V₁ x.1 + V₂ x.2 ≤ z} :=
    measurableSet_le ((hV₁.comp measurable_fst).add (hV₂.comp measurable_snd)) measurable_const
  have hi : Integrable V₁ μ₁ := Integrable.of_bound hV₁.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (a0 s)]; exact a1 s)
  have hfub : (μ₁.prod μ₂).real {x | V₁ x.1 + V₂ x.2 ≤ z}
      = ∫ s, μ₂.real {t | V₂ t ≤ z - V₁ s} ∂μ₁ := by
    rw [measureReal_def, Measure.prod_apply hE,
      ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (Filter.Eventually.of_forall fun s => measure_lt_top _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have : (Prod.mk s ⁻¹' {x : S × T | V₁ x.1 + V₂ x.2 ≤ z}) = {t | V₂ t ≤ z - V₁ s} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      constructor <;> intro h <;> linarith
    simp only [this, measureReal_def]
  have hint : Integrable (fun s => μ₂.real {t | V₂ t ≤ z - V₁ s}) μ₁ := by
    have hmono : Monotone fun x => μ₂.real {t | V₂ t ≤ x} := fun x y hxy =>
      measureReal_mono fun t ht => le_trans (show V₂ t ≤ x from ht) hxy
    refine Integrable.of_bound
      (hmono.measurable.comp (measurable_const.sub hV₁)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have affine : ∀ c d : ℝ, (∀ s, μ₂.real {t | V₂ t ≤ z - V₁ s} ≤ c - d * V₁ s) →
      (μ₁.prod μ₂).real {x | V₁ x.1 + V₂ x.2 ≤ z} ≤ c - d * (1 / 3) := by
    intro c d h
    rw [hfub]
    refine le_trans (integral_mono hint ((integrable_const c).sub (hi.const_mul d)) h) ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const c) (hi.const_mul d), integral_const_mul, am]
    simp
  have hempty : ∀ s, z < V₁ s → μ₂.real {t | V₂ t ≤ z - V₁ s} = 0 := by
    intro s hs
    have : {t | V₂ t ≤ z - V₁ s} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [b0 t]
    rw [this, measureReal_empty]
  by_cases hz1 : z ≤ 1 / 3
  · have h1z : (0 : ℝ) < 1 - z := by linarith
    have := affine ((2 / 3) / (1 - z)) ((2 / 3) / (1 - z)) (fun s => by
      have e : (2 / 3) / (1 - z) - (2 / 3) / (1 - z) * V₁ s
          = (2 / 3) * (1 - V₁ s) / (1 - z) := by ring
      rw [e]
      by_cases hs : V₁ s ≤ z
      · have hx : z - V₁ s < 1 := by linarith [a0 s]
        refine le_trans (cdf_bound μ₂ V₂ hV₂ b0 b1 bm _ hx) ?_
        rw [div_le_div_iff₀ (by linarith) h1z]
        nlinarith [mul_nonneg (a0 s) (sub_nonneg.2 hs)]
      · rw [hempty s (not_le.1 hs)]
        exact div_nonneg (mul_nonneg (by norm_num) (by linarith [a1 s])) h1z.le)
    refine le_trans this ?_
    have e : (2 / 3) / (1 - z) - (2 / 3) / (1 - z) * (1 / 3) = (4 / 9) / (1 - z) := by ring
    rw [e, div_le_div_iff₀ h1z (by norm_num)]
    nlinarith [mul_nonneg hz (sub_nonneg.2 hz1)]
  · rw [not_le] at hz1
    have := affine (z + 2 / 3) 1 (fun s => by
      rw [one_mul]
      by_cases hs : V₁ s ≤ z
      · by_cases hs' : z - 1 / 3 ≤ V₁ s
        · have hx : z - V₁ s < 1 := by linarith [a0 s]
          refine le_trans (cdf_bound μ₂ V₂ hV₂ b0 b1 bm _ hx) ?_
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.2 hs)
            (show (0 : ℝ) ≤ 1 / 3 - (z - V₁ s) by linarith)]
        · rw [not_le] at hs'
          exact le_trans measureReal_le_one (by linarith)
      · rw [hempty s (not_le.1 hs)]
        linarith [a1 s])
    refine le_trans this ?_
    rw [le_div_iff₀ (by norm_num)]
    linarith

/-! ## Sources 1 and 2 -/

section A

variable {p : ℝ} {S : Type*} [MeasurableSpace S] (P : Post (prA p) S)

/-- Probability, given the signal, that the value is one of the two high ones. -/
def hi (s : S) : ℝ := P.w 0 s + P.w 1 s
/-- `(1/2 − posterior mean)/ε`. -/
def Dv (p : ℝ) (P : Post (prA p) S) (s : S) : ℝ :=
  (1 / 2 - ∑ k, P.w k s * vaA p k) / eps p
/-- Share of the lower high value among the high ones. -/
def Vv (s : S) : ℝ := P.w 1 s / hi P s

lemma eps_pos (hp : 0 < p) : 0 < eps p := by unfold eps; positivity
lemma eps_le (hp : 0 < p) (hp1 : p ≤ 1) : eps p ≤ 1 / 100000 := by
  have : p ^ 2 ≤ 1 := by nlinarith
  unfold eps; linarith

lemma hi_meas : Measurable (hi P) := (P.meas 0).add (P.meas 1)
lemma hi_nonneg (s : S) : 0 ≤ hi P s := add_nonneg (P.nonneg 0 s) (P.nonneg 1 s)
lemma hi_le (s : S) : hi P s ≤ 1 := by
  have h := P.sum_one s
  rw [Fin.sum_univ_three] at h
  have := P.nonneg 2 s
  unfold hi; linarith

lemma Dv_meas : Measurable (Dv p P) :=
  (measurable_const.sub (Finset.measurable_fun_sum _ fun k _ =>
    (P.meas k).mul measurable_const)).div_const _

lemma Dv_eq (hp : 0 < p) (s : S) :
    Dv p P s = (1 - hi P s) / (2 * eps p) + 2 * P.w 0 s + 9 * P.w 1 s := by
  have he := (eps_pos hp).ne'
  unfold Dv hi
  rw [Fin.sum_univ_three]
  simp only [vaA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

lemma Vv_meas : Measurable (Vv P) := (P.meas 1).div (hi_meas P)
lemma Vv_nonneg (s : S) : 0 ≤ Vv P s := div_nonneg (P.nonneg 1 s) (hi_nonneg P s)
lemma Vv_le (s : S) : Vv P s ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_left (P.nonneg 0 s)) (hi_nonneg P s)

lemma hi_int : Integrable (hi P) P.ν := (P.integrable 0).add (P.integrable 1)
lemma hi_integral : ∫ s, hi P s ∂P.ν = p := by
  unfold hi
  rw [integral_add (P.integrable 0) (P.integrable 1), P.mean, P.mean]
  simp only [prA, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Law of the signal given that the value is high. -/
def hiLaw : Measure S := P.ν.withDensity fun s => ENNReal.ofReal (hi P s / p)

lemma hiLaw_real (hp : 0 < p) (E : Set S) (hE : MeasurableSet E) :
    (hiLaw P).real E = (∫ s in E, hi P s ∂P.ν) / p := by
  rw [measureReal_def, hiLaw, withDensity_apply _ hE, ← integral_div,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun s => div_nonneg (hi_nonneg P s) hp.le)
      ((hi_meas P).div_const p).aestronglyMeasurable]

lemma hiLaw_prob (hp : 0 < p) : IsProbabilityMeasure (hiLaw P) := by
  constructor
  rw [hiLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((hi_int P).div_const p)
      (Filter.Eventually.of_forall fun s => div_nonneg (hi_nonneg P s) hp.le),
    integral_div, hi_integral, div_self hp.ne', ENNReal.ofReal_one]

lemma hiLaw_mean (hp : 0 < p) : ∫ s, Vv P s ∂(hiLaw P) = 1 / 3 := by
  rw [hiLaw, integral_withDensity_eq_integral_toReal_smul
    ((hi_meas P).div_const p).ennreal_ofReal
    (Filter.Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  have e : ∀ s, (ENNReal.ofReal (hi P s / p)).toReal • Vv P s = P.w 1 s / p := by
    intro s
    rw [ENNReal.toReal_ofReal (div_nonneg (hi_nonneg P s) hp.le), smul_eq_mul]
    unfold Vv
    by_cases h : hi P s = 0
    · have h1 : P.w 1 s = 0 := by
        have h0 := P.nonneg 0 s
        have h1 := P.nonneg 1 s
        unfold hi at h; linarith
      simp [h1]
    · field_simp
  simp only [e]
  rw [integral_div, P.mean]
  simp only [prA, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

/-- A set of signals on which the value is high with probability at least `c`. -/
lemma nu_le (hp : 0 < p) (c : ℝ) (hc : 0 < c) (E : Set S) (hE : MeasurableSet E)
    (h : ∀ s ∈ E, c ≤ hi P s) : P.ν.real E ≤ p / c * (hiLaw P).real E := by
  have key : c * P.ν.real E ≤ ∫ s in E, hi P s ∂P.ν := by
    have := setIntegral_ge_of_const_le_real hE (measure_ne_top P.ν E) h (hi_int P).integrableOn
    simpa using this
  rw [hiLaw_real P hp E hE]
  have e : p / c * ((∫ s in E, hi P s ∂P.ν) / p) = (∫ s in E, hi P s ∂P.ν) / c := by
    field_simp
  rw [e, le_div_iff₀ hc, mul_comm]
  exact key

lemma Dv_ge_two (hp : 0 < p) (hp1 : p ≤ 1) (s : S) : 2 ≤ Dv p P s := by
  have he := eps_pos hp
  have hel := eps_le hp hp1
  have h2 : 9 ≤ 1 / (2 * eps p) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h3 := hi_le P s
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h3)
  have e : (1 - hi P s) / (2 * eps p) = (1 - hi P s) * (1 / (2 * eps p)) := by ring
  rw [Dv_eq P hp, e]
  have h0 := P.nonneg 0 s
  have h1 := P.nonneg 1 s
  unfold hi at *
  linarith

/-- If `Dv ≤ y` then the value is high with probability at least `1 − 2εy`. -/
lemma hi_ge (hp : 0 < p) (s : S) (y : ℝ) (h : Dv p P s ≤ y) : 1 - 2 * eps p * y ≤ hi P s := by
  have he := eps_pos hp
  rw [Dv_eq P hp] at h
  have h0 := P.nonneg 0 s
  have h1 := P.nonneg 1 s
  have : (1 - hi P s) / (2 * eps p) ≤ y := by linarith
  rw [div_le_iff₀ (by linarith)] at this
  linarith

/-- If `Dv ≤ y` then the mean deficit among the high values is at most `y`. -/
lemma Vv_le_of (hp : 0 < p) (hp1 : p ≤ 1) (s : S) (y : ℝ) (h : Dv p P s ≤ y)
    (hpos : 0 < hi P s) : 2 + 7 * Vv P s ≤ y := by
  have he := eps_pos hp
  have hel := eps_le hp hp1
  have h2 : 9 ≤ 1 / (2 * eps p) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hv := Vv_le P s
  have hv0 := Vv_nonneg P s
  have hw : P.w 1 s = Vv P s * hi P s := by unfold Vv; field_simp
  have hw0 : P.w 0 s = (1 - Vv P s) * hi P s := by
    have : hi P s = P.w 0 s + P.w 1 s := rfl
    linear_combination -this - hw
  refine le_trans ?_ h
  rw [Dv_eq P hp, hw, hw0]
  have h3 := hi_le P s
  have h4 := mul_le_mul_of_nonneg_left (show 2 + 7 * Vv P s ≤ 1 / (2 * eps p) by linarith)
    (sub_nonneg.2 h3)
  have e : (1 - hi P s) / (2 * eps p) = (1 - hi P s) * (1 / (2 * eps p)) := by ring
  rw [e]
  linarith

/-- The probability that the value is high with conditional probability at least `c ≥ 1/2`. -/
lemma nu_high_le (hp : 0 < p) (c : ℝ) (half : 1 / 2 ≤ c) :
    P.ν.real {s | c ≤ hi P s} ≤ 2 * p := by
  have := hiLaw_prob P hp
  have hc0 : 0 < c := by linarith
  refine le_trans (nu_le P hp c hc0 _ (measurableSet_le measurable_const (hi_meas P))
    fun s hs => hs) ?_
  refine le_trans (mul_le_of_le_one_right (div_nonneg hp.le hc0.le) measureReal_le_one) ?_
  rw [div_le_iff₀ hc0]; nlinarith

lemma restrict_le (hp : 0 < p) (c : ℝ) (hc0 : 0 < c) :
    P.ν.restrict {s | c ≤ hi P s} ≤ ENNReal.ofReal (p / c) • hiLaw P := by
  have := hiLaw_prob P hp
  have hpc : 0 ≤ p / c := div_nonneg hp.le hc0.le
  have mE : MeasurableSet {s | c ≤ hi P s} := measurableSet_le measurable_const (hi_meas P)
  refine Measure.le_iff.2 fun A mA => ?_
  rw [Measure.restrict_apply mA, Measure.smul_apply, smul_eq_mul]
  have h := nu_le P hp c hc0 (A ∩ {s | c ≤ hi P s}) (mA.inter mE) fun s hs => hs.2
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := hiLaw P) (Set.inter_subset_left : A ∩ {s | c ≤ hi P s} ⊆ A)) hpc)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P.ν _),
    ← ENNReal.ofReal_toReal (measure_ne_top (hiLaw P) A), ← ENNReal.ofReal_mul hpc]
  exact ENNReal.ofReal_le_ofReal h'

end A

/-- The distribution function of `D₁ + D₂` lies under a line through the origin. -/
lemma F_bound {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (P : Post (prA p) S) (Q : Post (prA p) T) (y : ℝ) (hy : 0 ≤ y) :
    (P.ν.prod Q.ν).real {x | Dv p P x.1 + Dv p Q x.2 ≤ y} ≤ 116 / 1000 * p ^ 2 * y := by
  have he := eps_pos hp
  have hel := eps_le hp hp1
  have hp2 : (0 : ℝ) < p ^ 2 := by positivity
  have hsmall : (P.ν.prod Q.ν).real {x | Dv p P x.1 + Dv p Q x.2 ≤ y} ≤ 1 := measureReal_le_one
  by_cases hA : y < 4
  · have : {x : S × T | Dv p P x.1 + Dv p Q x.2 ≤ y} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [Dv_ge_two P hp hp1 x.1, Dv_ge_two Q hp hp1 x.2]
    rw [this, measureReal_empty]
    positivity
  rw [not_lt] at hA
  by_cases hB : 1 / (4 * eps p) < y
  · refine le_trans hsmall ?_
    rw [div_lt_iff₀ (by linarith)] at hB
    have e : p ^ 2 = 100000 * eps p := by unfold eps; ring
    rw [e]
    nlinarith
  rw [not_lt] at hB
  have hey : 2 * eps p * y ≤ 1 / 2 := by
    rw [le_div_iff₀ (by linarith)] at hB; linarith
  set c : ℝ := 1 - 2 * eps p * y with hc
  have hc0 : 0 < c := by linarith
  set E₁ : Set S := {s | c ≤ hi P s}
  set E₂ : Set T := {s | c ≤ hi Q s}
  have hE₁ : MeasurableSet E₁ := measurableSet_le measurable_const (hi_meas P)
  have hE₂ : MeasurableSet E₂ := measurableSet_le measurable_const (hi_meas Q)
  have hsub : ∀ x : S × T, Dv p P x.1 + Dv p Q x.2 ≤ y →
      (Dv p P x.1 ≤ y ∧ Dv p Q x.2 ≤ y) ∧ (x.1 ∈ E₁ ∧ x.2 ∈ E₂) := by
    intro x hx
    have a := Dv_ge_two P hp hp1 x.1
    have b := Dv_ge_two Q hp hp1 x.2
    have h1 : Dv p P x.1 ≤ y := by linarith
    have h2 : Dv p Q x.2 ≤ y := by linarith
    exact ⟨⟨h1, h2⟩, hi_ge P hp _ _ h1, hi_ge Q hp _ _ h2⟩
  by_cases hC : 40 < y
  · have half : (1 : ℝ) / 2 ≤ c := by linarith
    refine le_trans (measureReal_mono (s₂ := E₁ ×ˢ E₂) fun x hx => (hsub x hx).2) ?_
    rw [measureReal_prod_prod]
    refine le_trans (mul_le_mul (nu_high_le P hp c half) (nu_high_le Q hp c half)
      measureReal_nonneg (by linarith)) ?_
    nlinarith
  rw [not_lt] at hC
  have := hiLaw_prob P hp
  have := hiLaw_prob Q hp
  set z : ℝ := (y - 4) / 7 with hz
  set G : Set (S × T) := {x | Vv P x.1 + Vv Q x.2 ≤ z}
  have hG : MeasurableSet G :=
    measurableSet_le (((Vv_meas P).comp measurable_fst).add ((Vv_meas Q).comp measurable_snd))
      measurable_const
  have h1 : (P.ν.prod Q.ν).real {x | Dv p P x.1 + Dv p Q x.2 ≤ y}
      ≤ (P.ν.prod Q.ν).real (G ∩ E₁ ×ˢ E₂) := by
    refine measureReal_mono fun x hx => ?_
    obtain ⟨⟨d1, d2⟩, m1, m2⟩ := hsub x hx
    refine ⟨?_, m1, m2⟩
    have v1 := Vv_le_of P hp hp1 _ _ (le_refl (Dv p P x.1)) (lt_of_lt_of_le hc0 m1)
    have v2 := Vv_le_of Q hp hp1 _ _ (le_refl (Dv p Q x.2)) (lt_of_lt_of_le hc0 m2)
    show Vv P x.1 + Vv Q x.2 ≤ z
    have hx' : Dv p P x.1 + Dv p Q x.2 ≤ y := hx
    rw [hz]; linarith
  -- change of measure on both coordinates
  have h2 : (P.ν.prod Q.ν).real (G ∩ E₁ ×ˢ E₂)
      ≤ (p / c) ^ 2 * ((hiLaw P).prod (hiLaw Q)).real G := by
    have hpc : 0 ≤ p / c := div_nonneg hp.le hc0.le
    have hm : (P.ν.prod Q.ν).restrict (E₁ ×ˢ E₂)
        ≤ (ENNReal.ofReal (p / c) • hiLaw P).prod (ENNReal.ofReal (p / c) • hiLaw Q) := by
      rw [← Measure.prod_restrict]
      exact Measure.prod_mono (restrict_le P hp c hc0) (restrict_le Q hp c hc0)
    have h := hm G
    rw [Measure.restrict_apply hG, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul hpc, ← pow_two] at h
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  have h3 : ((hiLaw P).prod (hiLaw Q)).real G ≤ (12 + 21 * z) / 26 :=
    two_var (hiLaw P) (hiLaw Q) (Vv P) (Vv Q) (Vv_meas P) (Vv_meas Q) (Vv_nonneg P) (Vv_le P)
      (hiLaw_mean P hp) (Vv_nonneg Q) (Vv_le Q) (hiLaw_mean Q hp) z (by rw [hz]; linarith)
  have h4 : (12 + 21 * z) / 26 = 3 / 26 * y := by rw [hz]; ring
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (h3.trans_eq h4) (sq_nonneg _)) ?_
  have hc1 : 9992 / 10000 ≤ c := by
    have : eps p * y ≤ 1 / 100000 * 40 := mul_le_mul hel hC hy (by norm_num)
    linarith
  have hc2 : (9984 : ℝ) / 10000 ≤ c ^ 2 := by nlinarith
  have e : (p / c) ^ 2 * (3 / 26 * y) = (3 / 26 * p ^ 2 * y) / c ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have hpy : 0 ≤ p ^ 2 * y := mul_nonneg hp2.le hy
  have := mul_le_mul_of_nonneg_left hc2 hpy
  nlinarith

/-! ## The bound on product experiments -/

lemma lam_le (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : lam p / 200 ≤ 1 := by
  have h1 := eps_le hp hp1
  have h0 := (eps_pos hp).le
  have h2 : p ^ 2 ≤ 1 := by nlinarith
  have : eps p * p ^ 2 ≤ 1 / 100000 * 1 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  unfold lam; nlinarith

lemma main_post {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁]
    [MeasurableSpace S₂] [MeasurableSpace S₃] (P : Post (prA p) S₁) (Q : Post (prA p) S₂)
    (R : Post (prB p) S₃) :
    (R.ν.prod (P.ν.prod Q.ν)).real
      {x | 1 ≤ (∑ k, P.w k x.2.1 * vaA p k) + (∑ k, Q.w k x.2.2 * vaA p k)
        + ∑ k, R.w k x.1 * vaB k} ≤ 99 / 100 * q p ^ 2 := by
  have he := eps_pos hp
  have hY3 : ∀ s, ∑ k, R.w k s * vaB k = 200 * R.w 0 s := by
    intro s
    rw [Fin.sum_univ_two]
    simp [vaB, mul_comm]
  have hset : {x : S₃ × S₁ × S₂ | 1 ≤ (∑ k, P.w k x.2.1 * vaA p k)
        + (∑ k, Q.w k x.2.2 * vaA p k) + ∑ k, R.w k x.1 * vaB k}
      = {x | Dv p P x.2.1 + Dv p Q x.2.2 ≤ 200 * R.w 0 x.1 / eps p} := by
    ext x
    simp only [Set.mem_setOf_eq, hY3, Dv]
    rw [← add_div, div_le_div_iff_of_pos_right he]
    constructor <;> intro h <;> linarith
  have hE : MeasurableSet
      {x : S₃ × S₁ × S₂ | Dv p P x.2.1 + Dv p Q x.2.2 ≤ 200 * R.w 0 x.1 / eps p} :=
    measurableSet_le (((Dv_meas P).comp (measurable_fst.comp measurable_snd)).add
      ((Dv_meas Q).comp (measurable_snd.comp measurable_snd)))
      ((((R.meas 0).comp measurable_fst).const_mul 200).div_const _)
  rw [hset, measureReal_def, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun s => measure_lt_top _ _)]
  set K : ℝ := 116 / 1000 * p ^ 2 with hK
  have hb : ∀ s, ((P.ν.prod Q.ν) (Prod.mk s ⁻¹'
        {x : S₃ × S₁ × S₂ | Dv p P x.2.1 + Dv p Q x.2.2 ≤ 200 * R.w 0 x.1 / eps p})).toReal
      ≤ K * (200 / eps p) * R.w 0 s := by
    intro s
    have h := F_bound hp hp1 P Q (200 * R.w 0 s / eps p)
      (div_nonneg (mul_nonneg (by norm_num) (R.nonneg 0 s)) he.le)
    refine le_trans h (le_of_eq ?_)
    rw [hK]; ring
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun s =>
    ENNReal.toReal_nonneg) ((R.integrable 0).const_mul _) (Filter.Eventually.of_forall hb)) ?_
  rw [integral_const_mul, R.mean]
  have e : K * (200 / eps p) * prB p 0 = 116 / 1000 * (20 / 3 * (200 / 199)) * p ^ 4 := by
    simp only [prB, Matrix.cons_val_zero, lam, hK]
    have := he.ne'
    field_simp
  rw [e]
  have e2 : 99 / 100 * q p ^ 2 = 99 / 100 * (64 / 81) * p ^ 4 := by unfold q; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma prA_nonneg (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (k : Fin 3) : 0 ≤ prA p k := by
  fin_cases k <;> simp [prA] <;> linarith
lemma prA_sum (p : ℝ) : ∑ k, prA p k = 1 := by
  rw [Fin.sum_univ_three]; simp [prA]; ring
lemma prB_nonneg (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (k : Fin 2) : 0 ≤ prB p k := by
  have h1 := lam_le p hp hp1
  have h0 : 0 ≤ lam p := by
    have := (eps_pos hp).le
    unfold lam; positivity
  fin_cases k <;> simp [prB] <;> linarith
lemma prB_sum (p : ℝ) : ∑ k, prB p k = 1 := by
  rw [Fin.sum_univ_two]; simp [prB]

/-- **Product experiments.**  Every source `i` has its own signal space `Sᵢ` and its own
signalling rule `πᵢ` (law of the signal for each value of that source alone); `Wᵢ` is any version
of the Bayes posterior.  The signals are independent with laws `sigLaw`, the receiver's posterior
mean of the sum is the sum of the three posterior means, and the probability that it reaches the
cutoff `1` is at most `0.99 q²`. -/
theorem product_value_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace S₃]
    (π₁ : Fin 3 → Measure S₁) (π₂ : Fin 3 → Measure S₂) (π₃ : Fin 2 → Measure S₃)
    [∀ k, IsProbabilityMeasure (π₁ k)] [∀ k, IsProbabilityMeasure (π₂ k)]
    [∀ k, IsProbabilityMeasure (π₃ k)]
    (W₁ : Fin 3 → S₁ → ℝ) (W₂ : Fin 3 → S₂ → ℝ) (W₃ : Fin 2 → S₃ → ℝ)
    (h₁ : IsPosterior (prA p) π₁ W₁) (h₂ : IsPosterior (prA p) π₂ W₂)
    (h₃ : IsPosterior (prB p) π₃ W₃) :
    ((sigLaw (prB p) π₃).prod ((sigLaw (prA p) π₁).prod (sigLaw (prA p) π₂))).real
      {x | 1 ≤ (∑ k, W₁ k x.2.1 * vaA p k) + (∑ k, W₂ k x.2.2 * vaA p k)
        + ∑ k, W₃ k x.1 * vaB k} ≤ 99 / 100 * q p ^ 2 := by
  obtain ⟨P, eP, aP⟩ := exists_post _ (prA_nonneg p hp hp1) (prA_sum p) π₁ W₁ h₁
  obtain ⟨Q, eQ, aQ⟩ := exists_post _ (prA_nonneg p hp hp1) (prA_sum p) π₂ W₂ h₂
  obtain ⟨R, eR, aR⟩ := exists_post _ (prB_nonneg p hp hp1) (prB_sum p) π₃ W₃ h₃
  rw [← eP] at aP ⊢
  rw [← eQ] at aQ ⊢
  rw [← eR] at aR ⊢
  refine le_of_eq_of_le ?_ (main_post hp hp1 P Q R)
  refine measureReal_congr ?_
  have m1 : ∀ᵐ x ∂(R.ν.prod (P.ν.prod Q.ν)), ∀ k, R.w k x.1 = W₃ k x.1 :=
    Measure.quasiMeasurePreserving_fst.ae aR
  have m2 : ∀ᵐ x ∂(R.ν.prod (P.ν.prod Q.ν)), ∀ k, P.w k x.2.1 = W₁ k x.2.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae aP
  have m3 : ∀ᵐ x ∂(R.ν.prod (P.ν.prod Q.ν)), ∀ k, Q.w k x.2.2 = W₂ k x.2.2 :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae aQ
  filter_upwards [m1, m2, m3] with x a b c
  show (1 ≤ (∑ k, W₁ k x.2.1 * vaA p k) + (∑ k, W₂ k x.2.2 * vaA p k)
      + ∑ k, W₃ k x.1 * vaB k) ↔ (1 ≤ (∑ k, P.w k x.2.1 * vaA p k)
      + (∑ k, Q.w k x.2.2 * vaA p k) + ∑ k, R.w k x.1 * vaB k)
  simp only [a, b, c]

/-! ## The joint experiment -/

/-- State of the three sources. -/
abbrev State := Fin 3 × Fin 3 × Fin 2
/-- Prior probability of a state (independent sources). -/
def mass (p : ℝ) (x : State) : ℝ := prA p x.1 * prA p x.2.1 * prB p x.2.2
/-- The sum of the three values. -/
def total (p : ℝ) (x : State) : ℝ := vaA p x.1 + vaA p x.2.1 + vaB x.2.2

/-- The pool: the third source is high, or both others are high and not both at the lower value. -/
def pool : Finset State :=
  Finset.univ.filter fun x => x.2.2 = 0 ∨ (x.1 ≠ 2 ∧ x.2.1 ≠ 2 ∧ ¬ (x.1 = 1 ∧ x.2.1 = 1))

/-- **Joint experiments.**  The signal "the state is in `pool`" has probability at least `q`, and the
posterior mean of the sum after it is at least the cutoff `1`. -/
theorem joint_value_ge {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    q p ≤ ∑ x ∈ pool, mass p x ∧ ∑ x ∈ pool, mass p x ≤ ∑ x ∈ pool, mass p x * total p x := by
  have hl : lam p / 200 ≤ 1 := lam_le p hp hp1
  have hl0 : 0 ≤ lam p / 200 := by
    have := (eps_pos hp).le
    unfold lam; positivity
  have hel := eps_le hp hp1
  have he := (eps_pos hp).le
  have key : ∀ f : State → ℝ, ∑ x ∈ pool, f x
      = (∑ a : Fin 3, ∑ b : Fin 3, f (a, b, 0))
        + (f (0, 0, 1) + f (0, 1, 1) + f (1, 0, 1)) := by
    intro f
    unfold pool
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp (config := { decide := true }) only [if_true, if_false]
    ring
  have hmass : ∑ x ∈ pool, mass p x = lam p / 200 + 8 / 9 * p ^ 2 * (1 - lam p / 200) := by
    rw [key]
    simp only [Fin.sum_univ_three, mass, prA, prB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hex : ∑ x ∈ pool, mass p x * (total p x - 1)
      = lam p / 200 * (199 + 2 * (p * (1 / 2 - 13 / 3 * eps p)))
        + (1 - lam p / 200) * (-(20 / 3) * eps p * p ^ 2) + 0 := by
    rw [key]
    simp only [Fin.sum_univ_three, mass, total, prA, prB, vaA, vaB, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  constructor
  · rw [hmass]
    have h2 : p ^ 2 ≤ 1 := by nlinarith
    unfold q
    nlinarith [mul_nonneg hl0 (show (0 : ℝ) ≤ 1 - 8 / 9 * p ^ 2 by linarith)]
  · have hsub : ∑ x ∈ pool, mass p x * (total p x - 1)
        = (∑ x ∈ pool, mass p x * total p x) - ∑ x ∈ pool, mass p x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have : 0 ≤ ∑ x ∈ pool, mass p x * (total p x - 1) := by
      rw [hex]
      have h1 : 0 ≤ p * (1 / 2 - 13 / 3 * eps p) := mul_nonneg hp.le (by linarith)
      have h3 : 199 ≤ 199 + 2 * (p * (1 / 2 - 13 / 3 * eps p)) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hl0
      have h5 : lam p / 200 * 199 = 20 / 3 * eps p * p ^ 2 := by unfold lam; ring
      have h6 : 0 ≤ lam p / 200 * (20 / 3 * eps p * p ^ 2) := mul_nonneg hl0 (by positivity)
      linarith
    linarith

/-! ## The answer -/

/-- A Bayes posterior exists for every experiment on a source, so the bound for product experiments
is not about an empty class. -/
theorem posterior_exists {n : ℕ} {S : Type*} [MeasurableSpace S] (pr : Fin n → ℝ)
    (hpr : ∀ k, 0 ≤ pr k) (π : Fin n → Measure S) [∀ k, IsProbabilityMeasure (π k)] :
    ∃ W : Fin n → S → ℝ, IsPosterior pr π W := by
  have hfin : ∀ k, IsFiniteMeasure (ENNReal.ofReal (pr k) • π k) := fun k =>
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hν : IsFiniteMeasure (sigLaw pr π) := by unfold sigLaw; infer_instance
  have hle : ∀ k, ENNReal.ofReal (pr k) • π k ≤ sigLaw pr π := fun k => by
    refine Measure.le_iff.2 fun A _ => ?_
    simp only [sigLaw, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun i => (ENNReal.ofReal (pr i) • π i) A)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have hac : ∀ k, ENNReal.ofReal (pr k) • π k ≪ sigLaw pr π := fun k =>
    Measure.absolutelyContinuous_of_le (hle k)
  refine ⟨fun k s => ((ENNReal.ofReal (pr k) • π k).rnDeriv (sigLaw pr π) s).toReal,
    ⟨fun k => (Measure.measurable_rnDeriv _ _).ennreal_toReal,
      fun k => by have := hfin k; exact Measure.integrable_toReal_rnDeriv, fun k E _ => ?_⟩⟩
  rw [Measure.setIntegral_toReal_rnDeriv (hac k)]
  simp [measureReal_def, ENNReal.toReal_ofReal (hpr k)]

/-- **The answer to the question of Jia, Wang and Xu: `ρ(q)` is not `(1 − o(1)) q²`.**
For every `q ∈ (0, 8/9]` there is an instance with three independent sources and cutoff `1`
(priors `prA p`, `prA p`, `prB p`; values `vaA p`, `vaA p`, `vaB`) in which some joint experiment
reaches the cutoff with probability at least `q`, while no product experiment reaches it with
probability above `0.99 q²`.  So `ρ(q) ≤ 0.99 q²` for all these `q`. -/
theorem rho_le {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ ≤ 8 / 9) :
    ∃ p : ℝ,
      -- the three priors are probability distributions
      (∀ k, 0 ≤ prA p k) ∧ ∑ k, prA p k = 1 ∧ (∀ k, 0 ≤ prB p k) ∧ ∑ k, prB p k = 1 ∧
      -- a joint experiment: tell whether the state is in `pool`
      (q₀ ≤ ∑ x ∈ pool, mass p x ∧
        1 * ∑ x ∈ pool, mass p x ≤ ∑ x ∈ pool, mass p x * total p x) ∧
      -- every product experiment
      ∀ (S₁ S₂ S₃ : Type) [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace S₃]
        (π₁ : Fin 3 → Measure S₁) (π₂ : Fin 3 → Measure S₂) (π₃ : Fin 2 → Measure S₃)
        [∀ k, IsProbabilityMeasure (π₁ k)] [∀ k, IsProbabilityMeasure (π₂ k)]
        [∀ k, IsProbabilityMeasure (π₃ k)]
        (W₁ : Fin 3 → S₁ → ℝ) (W₂ : Fin 3 → S₂ → ℝ) (W₃ : Fin 2 → S₃ → ℝ),
        IsPosterior (prA p) π₁ W₁ → IsPosterior (prA p) π₂ W₂ → IsPosterior (prB p) π₃ W₃ →
        ((sigLaw (prB p) π₃).prod ((sigLaw (prA p) π₁).prod (sigLaw (prA p) π₂))).real
          {x | 1 ≤ (∑ k, W₁ k x.2.1 * vaA p k) + (∑ k, W₂ k x.2.2 * vaA p k)
            + ∑ k, W₃ k x.1 * vaB k} ≤ 99 / 100 * q₀ ^ 2 := by
  set p : ℝ := Real.sqrt (9 * q₀ / 8) with hpdef
  have hp : 0 < p := Real.sqrt_pos.2 (by positivity)
  have hp1 : p ≤ 1 := by rw [hpdef, Real.sqrt_le_one]; linarith
  have hq : q p = q₀ := by
    unfold q
    rw [hpdef, Real.sq_sqrt (by positivity)]; ring
  refine ⟨p, prA_nonneg p hp hp1, prA_sum p, prB_nonneg p hp hp1, prB_sum p, ?_, ?_⟩
  · rw [one_mul, ← hq]; exact joint_value_ge hp hp1
  · intro S₁ S₂ S₃ _ _ _ π₁ π₂ π₃ _ _ _ W₁ W₂ W₃ a b c
    rw [← hq]
    exact product_value_le hp hp1 π₁ π₂ π₃ W₁ W₂ W₃ a b c

end Parts

#print axioms Parts.rho_le
#print axioms Parts.posterior_exists
#print axioms Parts.product_value_le
#print axioms Parts.joint_value_ge
