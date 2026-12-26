import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The Minimal Likelihood Ratio cost is the only cost that is sequentially learning-proof and prior invariant

A. W. Bloedel and W. Zhong, "The Cost of Optimally Acquired Information" (arXiv 2511.05466v1, Section 5.3),
conjecture that the Minimal Likelihood Ratio (MLR) cost does not uniquely characterize the intersection of
sequential learning-proofness (SLP) and prior invariance. Here it is proved that it does:

* `MLR_unique_rich`: a cost with rich domain that is SLP, prior invariant and not zero on its whole domain is
  a positive multiple of the MLR cost on its domain;
* `MLR_unique_full`: the same for finite costs on all random posteriors, at priors with full support.

`MLR_SLP` and `MLR_priorInvariant` are the authors' own result that the MLR cost has both properties; they
are here to show that the conditions can be met.

The set of states `Θ` is finite, as in the paper. The definitions come first, then the proof; the theorems
stand at the end of the file.
-/

open MeasureTheory Measure Set
open scoped ENNReal NNReal BigOperators

set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section
namespace MLRUnique

variable {Θ : Type} [Fintype Θ]

/-- A belief: a probability vector on the finite set of states `Θ`. -/
abbrev Belief (Θ : Type) [Fintype Θ] := stdSimplex ℝ Θ

/-- The probability that the belief `q` gives to the state `θ`, as an extended non-negative number. -/
def wt (q : Belief Θ) (θ : Θ) : ℝ≥0∞ := ENNReal.ofReal (q.1 θ)

/-- Full support. -/
def Full (p : Belief Θ) : Prop := ∀ θ, 0 < p.1 θ

lemma wt_meas (θ : Θ) : Measurable (fun q : Belief Θ => wt q θ) := by
  unfold wt
  exact ((measurable_pi_apply θ).comp measurable_subtype_coe).ennreal_ofReal

lemma wt_sum (q : Belief Θ) : ∑ θ, wt q θ = 1 := by
  unfold wt
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ => q.2.1 θ), q.2.2, ENNReal.ofReal_one]

lemma wt_le_one (q : Belief Θ) (θ : Θ) : wt q θ ≤ 1 := by
  rw [← wt_sum q]; exact Finset.single_le_sum (f := fun θ => wt q θ) (fun _ _ => bot_le) (Finset.mem_univ θ)

lemma wt_ne_top (q : Belief Θ) (θ : Θ) : wt q θ ≠ ∞ := ENNReal.ofReal_ne_top

lemma wt_toReal (q : Belief Θ) (θ : Θ) : (wt q θ).toReal = q.1 θ := ENNReal.toReal_ofReal (q.2.1 θ)

lemma wt_pos {q : Belief Θ} {θ : Θ} : wt q θ ≠ 0 ↔ 0 < q.1 θ := by
  unfold wt; rw [Ne, ENNReal.ofReal_eq_zero, not_le]

lemma belief_ext {p q : Belief Θ} (h : ∀ θ, wt p θ = wt q θ) : p = q := by
  apply Subtype.ext; funext θ; rw [← wt_toReal p, ← wt_toReal q, h]

/-- A belief from a vector of extended numbers that add up to one. -/
def mk (v : Θ → ℝ≥0∞) (h : ∑ θ, v θ = 1) : Belief Θ :=
  ⟨fun θ => (v θ).toReal, fun θ => ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_sum, h]; rfl
    intro θ _ h'; have := Finset.single_le_sum (f := v) (fun _ _ => bot_le) (Finset.mem_univ θ)
    rw [h, h'] at this; exact absurd this (by simp)⟩

lemma wt_mk (v : Θ → ℝ≥0∞) (h : ∑ θ, v θ = 1) (θ : Θ) : wt (mk v h) θ = v θ := by
  have h1 : v θ ≠ ∞ := by
    intro h'; have := Finset.single_le_sum (f := v) (fun _ _ => bot_le) (Finset.mem_univ θ)
    rw [h, h'] at this; exact absurd this (by simp)
  exact ENNReal.ofReal_toReal h1

/-- The prior behind a random posterior `π`: the mean of the posteriors. -/
def mean (π : Measure (Belief Θ)) [IsProbabilityMeasure π] : Belief Θ :=
  mk (fun θ => ∫⁻ q, wt q θ ∂π) (by
    rw [← lintegral_finsetSum _ (fun θ _ => wt_meas θ)]; simp [wt_sum])

lemma wt_mean (π : Measure (Belief Θ)) [IsProbabilityMeasure π] (θ : Θ) :
    wt (mean π) θ = ∫⁻ q, wt q θ ∂π := wt_mk _ _ θ

/-- The distribution of the signal when the state is drawn from `p` and the experiment is `σ`. -/
def mix {S : Type} [MeasurableSpace S] (σ : Θ → Measure S) (p : Belief Θ) : Measure S :=
  ∑ θ, wt p θ • σ θ

/-- Bayes' rule. `Induces σ p π`: from the prior `p`, the experiment `σ` gives the random posterior `π`.
`q s` is the posterior after the signal `s`: `p(θ) σ_θ(ds) = q(s)(θ) ⟨σ,p⟩(ds)`. -/
def Induces {S : Type} [MeasurableSpace S] (σ : Θ → Measure S) (p : Belief Θ)
    (π : Measure (Belief Θ)) : Prop :=
  ∃ q : S → Belief Θ, Measurable q ∧
    (∀ θ, wt p θ • σ θ = (mix σ p).withDensity (fun s => wt (q s) θ)) ∧ π = (mix σ p).map q

/-- `MPS π π'`: `π'` is a mean-preserving spread of `π`. There are random beliefs `(q, q')` with the laws
`π` and `π'` such that the mean of `q'` given `q` is `q`. -/
def MPS (π π' : Measure (Belief Θ)) : Prop :=
  ∃ γ : Measure (Belief Θ × Belief Θ), γ.map Prod.fst = π ∧ γ.map Prod.snd = π' ∧
    ∀ A : Set (Belief Θ), MeasurableSet A → ∀ θ,
      ∫⁻ z in Prod.fst ⁻¹' A, wt z.2 θ ∂γ = ∫⁻ q in A, wt q θ ∂π

/-- The random posteriors. -/
abbrev RP (Θ : Type) [Fintype Θ] := ProbabilityMeasure (Belief Θ)

/-- A cost function: a number in `[0,∞]` for each random posterior, and zero for learning nothing. -/
structure Cost (Θ : Type) [Fintype Θ] where
  toFun : RP Θ → ℝ≥0∞
  triv : ∀ p : Belief Θ, toFun ⟨dirac p, inferInstance⟩ = 0

/-- A two-step strategy with finitely many non-trivial second steps. With the probability `w i` the second
step is the random posterior `second i` (started at the interim belief `mean (second i)`); `rest` is the
law of the interim belief when nothing more is learned. -/
structure TwoStep (Θ : Type) [Fintype Θ] where
  n : ℕ
  w : Fin n → ℝ≥0∞
  second : Fin n → RP Θ
  rest : Measure (Belief Θ)
  total : rest univ + ∑ i, w i = 1

/-- The random posterior of the first round. -/
def TwoStep.first (P : TwoStep Θ) : RP Θ :=
  ⟨P.rest + ∑ i, P.w i • dirac (mean (P.second i : Measure (Belief Θ))), ⟨by
    simpa [Measure.finsetSum_apply] using P.total⟩⟩

/-- The random posterior after both rounds. -/
def TwoStep.final (P : TwoStep Θ) : RP Θ :=
  ⟨P.rest + ∑ i, P.w i • (P.second i : Measure (Belief Θ)), ⟨by
    simpa [Measure.finsetSum_apply] using P.total⟩⟩

/-- Expected cost of a two-step strategy (learning nothing in the second round is free). -/
def TwoStep.cost (P : TwoStep Θ) (C : Cost Θ) : ℝ≥0∞ :=
  C.toFun P.first + ∑ i, P.w i * C.toFun (P.second i)

/-- The two-step learning map `Ψ` (Definition 1): the least cost of a two-step strategy that gives at least
as much information as `π`. -/
def Psi (C : Cost Θ) (π : RP Θ) : ℝ≥0∞ :=
  ⨅ (P : TwoStep Θ) (_ : MPS (π : Measure (Belief Θ)) (P.final : Measure (Belief Θ))), P.cost C

/-- Sequential learning-proof (Definition 4): `Ψ(C) = C`. -/
def SLP (C : Cost Θ) : Prop := ∀ π, Psi C π = C.toFun π

/-- Prior invariant (Axiom 5): the cost of an experiment is the same for all priors with common support. -/
def PriorInvariant (C : Cost Θ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (σ : Θ → Measure S),
    (∀ θ, IsProbabilityMeasure (σ θ)) → ∀ p p' : Belief Θ, (∀ θ, 0 < p.1 θ ↔ 0 < p'.1 θ) →
    ∀ π π' : RP Θ, Induces σ p π → Induces σ p' π' → C.toFun π = C.toFun π'

/-- Learning nothing. -/
def Trivial (π : RP Θ) : Prop := ∃ p : Belief Θ, (π : Measure (Belief Θ)) = dirac p

/-- `supp π` lies in the set of beliefs with full support: `π` lives on a compact set of such beliefs. -/
def Interior (π : RP Θ) : Prop :=
  ∃ K : Set (Belief Θ), IsCompact K ∧ (∀ q ∈ K, Full q) ∧ (π : Measure (Belief Θ)) Kᶜ = 0

/-- Rich domain: finite cost exactly for the trivial random posteriors and those of `Interior`. -/
def RichDomain (C : Cost Θ) : Prop := ∀ π, C.toFun π < ∞ ↔ (Interior π ∨ Trivial π)

/-- Full domain: every random posterior has a finite cost. -/
def FullDomain (C : Cost Θ) : Prop := ∀ π, C.toFun π < ∞

/-- The Minimal Likelihood Ratio cost (Definition 11): the mean of `1 - min q(θ)/p(θ)`, where `p` is the
prior and the minimum is over the support of `p`. -/
def MLR (π : RP Θ) : ℝ≥0∞ :=
  ∫⁻ q, (1 - ⨅ (θ : Θ) (_ : wt (mean (π : Measure (Belief Θ))) θ ≠ 0),
    wt q θ / wt (mean (π : Measure (Belief Θ))) θ) ∂(π : Measure (Belief Θ))

/-! ### Tools -/

lemma measurable_belief {S : Type} [MeasurableSpace S] {f : S → Belief Θ}
    (h : ∀ θ, Measurable fun s => wt (f s) θ) : Measurable f := by
  refine Measurable.subtype_mk (f := fun s => (f s).1) ?_
  refine measurable_pi_iff.2 fun θ => ?_
  have := (h θ).ennreal_toReal
  simpa only [wt_toReal] using this

section experiments
variable {S : Type} [MeasurableSpace S]

lemma wt_snd_meas (θ : Θ) : Measurable fun z : Belief Θ × Belief Θ => wt z.2 θ :=
  (wt_meas θ).comp measurable_snd

lemma mix_apply (σ : Θ → Measure S) (p : Belief Θ) (B : Set S) :
    mix σ p B = ∑ θ, wt p θ * σ θ B := by
  simp [mix]

lemma mix_prob (σ : Θ → Measure S) (h : ∀ θ, IsProbabilityMeasure (σ θ)) (p : Belief Θ) :
    IsProbabilityMeasure (mix σ p) := ⟨by rw [mix_apply]; simp [wt_sum]⟩

/-- Bayes' rule in integrated form. -/
lemma bayes_iff (σ : Θ → Measure S) (p : Belief Θ) (q : S → Belief Θ) :
    (∀ θ, wt p θ • σ θ = (mix σ p).withDensity (fun s => wt (q s) θ)) ↔
      ∀ θ B, MeasurableSet B → ∫⁻ s in B, wt (q s) θ ∂(mix σ p) = wt p θ * σ θ B := by
  constructor
  · intro h θ B hB
    rw [← withDensity_apply _ hB, ← h θ]; simp
  · intro h θ
    ext B hB
    rw [withDensity_apply _ hB, h θ B hB]; simp

lemma induces_prob {σ : Θ → Measure S} (h : ∀ θ, IsProbabilityMeasure (σ θ)) {p : Belief Θ}
    {π : Measure (Belief Θ)} (hI : Induces σ p π) : IsProbabilityMeasure π := by
  obtain ⟨q, hq, -, rfl⟩ := hI
  have := mix_prob σ h p
  exact ⟨by rw [Measure.map_apply hq MeasurableSet.univ]; simp⟩

lemma induces_mean {σ : Θ → Measure S} (h : ∀ θ, IsProbabilityMeasure (σ θ)) {p : Belief Θ}
    {π : Measure (Belief Θ)} [IsProbabilityMeasure π] (hI : Induces σ p π) : mean π = p := by
  obtain ⟨q, hq, hb, rfl⟩ := hI
  apply belief_ext; intro θ
  rw [wt_mean, lintegral_map (wt_meas θ) hq]
  have := (bayes_iff σ p q).1 hb θ univ MeasurableSet.univ
  simpa using this

/-- Forgetting a part of the signal gives a mean-preserving contraction. -/
lemma mps_of_map {S' : Type} [MeasurableSpace S'] {σ : Θ → Measure S} {σ' : Θ → Measure S'}
    {g : S → S'} (hg : Measurable g) (hσ : ∀ θ, (σ θ).map g = σ' θ) {p : Belief Θ}
    {π π' : Measure (Belief Θ)} (h : Induces σ p π) (h' : Induces σ' p π') : MPS π' π := by
  obtain ⟨q, hq, hb, rfl⟩ := h
  obtain ⟨q', hq', hb', rfl⟩ := h'
  have hmix : (mix σ p).map g = mix σ' p := by
    ext B hB
    rw [Measure.map_apply hg hB, mix_apply, mix_apply]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← hσ θ, Measure.map_apply hg hB]
  have hm : Measurable fun s => (q' (g s), q s) := (hq'.comp hg).prodMk hq
  refine ⟨(mix σ p).map (fun s => (q' (g s), q s)), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← hmix, Measure.map_map hq' hg]; rfl
  · rw [Measure.map_map measurable_snd hm]; rfl
  · intro A hA θ
    have e0 := setLIntegral_map (μ := mix σ p) (measurable_fst hA)
      (wt_snd_meas θ) hm
    rw [e0, setLIntegral_map hA (wt_meas θ) hq']
    have e1 := (bayes_iff σ p q).1 hb θ (g ⁻¹' (q' ⁻¹' A)) (hg (hq' hA))
    have e2 := (bayes_iff σ' p q').1 hb' θ (q' ⁻¹' A) (hq' hA)
    rw [e2, ← hσ θ, Measure.map_apply hg (hq' hA)]
    exact e1

/-- The posterior after a signal with the likelihoods `v`. -/
def post (p : Belief Θ) (v : Θ → ℝ≥0∞) : Belief Θ := by
  classical
  exact if h : (∑ θ, wt p θ * v θ) ≠ 0 ∧ (∑ θ, wt p θ * v θ) ≠ ∞ then
    mk (fun θ => wt p θ * v θ / ∑ θ, wt p θ * v θ) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ENNReal.mul_inv_cancel h.1 h.2]) else p

lemma wt_post (p : Belief Θ) (v : Θ → ℝ≥0∞) (h : (∑ θ, wt p θ * v θ) ≠ 0)
    (h' : (∑ θ, wt p θ * v θ) ≠ ∞) (θ : Θ) :
    wt (post p v) θ = wt p θ * v θ / ∑ θ, wt p θ * v θ := by
  unfold post; rw [dif_pos ⟨h, h'⟩, wt_mk]

lemma tot_mul_post (p : Belief Θ) (v : Θ → ℝ≥0∞) (hv : ∀ θ, v θ ≠ ∞) (θ : Θ) :
    (∑ θ, wt p θ * v θ) * wt (post p v) θ = wt p θ * v θ := by
  have h' : (∑ θ, wt p θ * v θ) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun θ _ => ENNReal.mul_ne_top (wt_ne_top p θ) (hv θ)
  by_cases h : (∑ θ, wt p θ * v θ) = 0
  · rw [h, zero_mul]; exact ((Finset.sum_eq_zero_iff.1 h) θ (Finset.mem_univ θ)).symm
  · rw [wt_post p v h h', ENNReal.mul_div_cancel h h']

lemma measurable_post (p : Belief Θ) {x : S → Θ → ℝ≥0∞} (hx : ∀ θ, Measurable fun s => x s θ) :
    Measurable fun s => post p (x s) := by
  classical
  have ht : Measurable fun s => ∑ θ, wt p θ * x s θ :=
    Finset.measurable_sum _ fun θ _ => (hx θ).const_mul _
  apply measurable_belief; intro θ
  have : (fun s => wt (post p (x s)) θ) = fun s =>
      if (∑ θ, wt p θ * x s θ) ≠ 0 ∧ (∑ θ, wt p θ * x s θ) ≠ ∞ then
        wt p θ * x s θ / ∑ θ, wt p θ * x s θ else wt p θ := by
    funext s
    split_ifs with h
    · exact wt_post p _ h.1 h.2 θ
    · unfold post; rw [dif_neg h]
  rw [this]
  refine Measurable.ite ?_ (((hx θ).const_mul _).div ht) measurable_const
  exact (ht (measurableSet_singleton 0).compl).inter (ht (measurableSet_singleton ∞).compl)

/-- An experiment given by densities induces a random posterior. -/
lemma induces_density (μ : Measure S) {x : S → Θ → ℝ≥0∞} (hx : ∀ θ, Measurable fun s => x s θ)
    (hf : ∀ s θ, x s θ ≠ ∞) (p : Belief Θ) :
    Induces (fun θ => μ.withDensity fun s => x s θ) p
      ((mix (fun θ => μ.withDensity fun s => x s θ) p).map fun s => post p (x s)) := by
  refine ⟨_, measurable_post p hx, ?_, rfl⟩
  have ht : Measurable fun s => ∑ θ, wt p θ * x s θ :=
    Finset.measurable_sum _ fun θ _ => (hx θ).const_mul _
  have hm : mix (fun θ => μ.withDensity fun s => x s θ) p
      = μ.withDensity fun s => ∑ θ, wt p θ * x s θ := by
    ext B hB
    rw [mix_apply, withDensity_apply _ hB, lintegral_finsetSum _ (fun θ _ => (hx θ).const_mul _)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [withDensity_apply _ hB, lintegral_const_mul _ (hx θ)]
  intro θ
  have hp : Measurable fun s => wt (post p (x s)) θ := (wt_meas θ).comp (measurable_post p hx)
  rw [hm, ← withDensity_mul _ ht hp,
    ← withDensity_smul _ (hx θ)]
  congr 1; funext s
  exact (tot_mul_post p (x s) (hf s) θ).symm

end experiments

/-- First a signal `j` from a finite set, then the experiment `κ j`. -/
lemma induces_two {J T : Type} [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace T] (κ : J → Θ → Measure T) (b : J → Belief Θ) (r : J → Measure (Belief Θ))
    (P : J → ℝ≥0∞) (a : Θ → J → ℝ≥0∞) (p : Belief Θ)
    (ha : ∀ θ j, wt p θ * a θ j = P j * wt (b j) θ) (hI : ∀ j, Induces (κ j) (b j) (r j)) :
    Induces (fun θ => ∑ j, a θ j • (κ j θ).map (Prod.mk j)) p (∑ j, P j • r j) := by
  choose q hq hb hr using hI
  have hmk : ∀ j : J, Measurable (Prod.mk j : T → J × T) := fun j => measurable_prodMk_left
  have hQ : Measurable fun z : J × T => q z.1 z.2 :=
    measurable_from_prod_countable_right fun j => hq j
  have hmix : mix (fun θ => ∑ j, a θ j • (κ j θ).map (Prod.mk j)) p
      = ∑ j, P j • (mix (κ j) (b j)).map (Prod.mk j) := by
    ext B hB
    rw [mix_apply]
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmk _) hB,
      mix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun θ _ => ?_
    rw [← mul_assoc, ← mul_assoc, ha]
  refine ⟨fun z => q z.1 z.2, hQ, ?_, ?_⟩
  · rw [bayes_iff]
    intro θ B hB
    have hQθ : Measurable fun z : J × T => wt (q z.1 z.2) θ := (wt_meas θ).comp hQ
    rw [hmix, ← lintegral_indicator hB, lintegral_finsetSum_measure]
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmk _) hB,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, lintegral_indicator hB,
      setLIntegral_map hB hQθ (hmk j), smul_eq_mul]
    have := (bayes_iff (κ j) (b j) (q j)).1 (hb j) θ (Prod.mk j ⁻¹' B) (hmk j hB)
    rw [this, ← mul_assoc, ← mul_assoc, ha]
  · rw [hmix, Measure.map_finset_sum hQ.aemeasurable]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_smul, Measure.map_map hQ (hmk j), hr j]; rfl
    exact hQ.aemeasurable

/-! ### What sequential learning-proofness gives -/

lemma MPS.refl (π : Measure (Belief Θ)) : MPS π π := by
  have hd : Measurable fun q : Belief Θ => (q, q) := measurable_id.prodMk measurable_id
  refine ⟨π.map fun q => (q, q), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
  · intro A hA θ
    have e0 := setLIntegral_map (μ := π) (measurable_fst hA)
      (wt_snd_meas θ) hd
    rw [e0]; rfl

/-- One non-trivial second step. -/
lemma SLP.step {C : Cost Θ} (h : SLP C) (ν : Measure (Belief Θ)) (w : ℝ≥0∞) (π A B ρ : RP Θ)
    (hA : (A : Measure (Belief Θ)) = ν + w • dirac (mean (ρ : Measure (Belief Θ))))
    (hB : (B : Measure (Belief Θ)) = ν + w • (ρ : Measure (Belief Θ)))
    (hm : MPS (π : Measure (Belief Θ)) B) : C.toFun π ≤ C.toFun A + w * C.toFun ρ := by
  have ht : ν univ + w = 1 := by
    have : (B : Measure (Belief Θ)) univ = 1 := measure_univ
    rw [hB] at this; simpa using this
  let P : TwoStep Θ := ⟨1, fun _ => w, fun _ => ρ, ν, by simpa using ht⟩
  have e1 : P.first = A := Subtype.ext (by simp [P, TwoStep.first, hA])
  have e2 : (P.final : Measure (Belief Θ)) = B := by simp [P, TwoStep.final, hB]
  have e3 : P.cost C = C.toFun A + w * C.toFun ρ := by simp [TwoStep.cost, e1]; simp [P]
  rw [← h π, ← e3]
  exact iInf₂_le P (by rw [e2]; exact hm)

lemma SLP.mono {C : Cost Θ} (h : SLP C) (π π' : RP Θ)
    (hm : MPS (π : Measure (Belief Θ)) (π' : Measure (Belief Θ))) : C.toFun π ≤ C.toFun π' := by
  have := h.step 0 1 π ⟨dirac (mean (π' : Measure (Belief Θ))), inferInstance⟩ π' π'
    (by simp) (by simp) hm
  simpa [C.triv] using this

/-! ### The canonical experiment behind a random posterior -/

/-- The experiment whose signal is the posterior itself: `σ_θ(dq) = q(θ)/p(θ) π(dq)`. -/
def can (π : RP Θ) (θ : Θ) : Measure (Belief Θ) :=
  (π : Measure (Belief Θ)).withDensity fun q => wt q θ / wt (mean (π : Measure (Belief Θ))) θ

/-- The prior of `π`. -/
def pr (π : RP Θ) : Belief Θ := mean (π : Measure (Belief Θ))

lemma ratio_meas (p : Belief Θ) (θ : Θ) : Measurable fun q : Belief Θ => wt q θ / wt p θ :=
  (wt_meas θ).div_const _

lemma Full.ne {p : Belief Θ} (h : Full p) (θ : Θ) : wt p θ ≠ 0 := wt_pos.2 (h θ)

lemma can_prob {π : RP Θ} (h : Full (pr π)) (θ : Θ) : IsProbabilityMeasure (can π θ) := by
  constructor
  unfold can
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (wt_meas θ), ← wt_mean]
  exact ENNReal.mul_inv_cancel (h.ne θ) (wt_ne_top _ θ)

lemma can_mix {π : RP Θ} (h : Full (pr π)) : mix (can π) (pr π) = (π : Measure (Belief Θ)) := by
  ext B hB
  rw [mix_apply]
  have : ∀ θ, wt (pr π) θ * can π θ B = ∫⁻ q in B, wt q θ ∂(π : Measure (Belief Θ)) := by
    intro θ
    unfold can
    rw [withDensity_apply _ hB, ← lintegral_const_mul _ (ratio_meas _ θ)]
    refine lintegral_congr fun q => ?_
    exact ENNReal.mul_div_cancel (h.ne θ) (wt_ne_top _ θ)
  simp_rw [this]
  rw [← lintegral_finsetSum _ (fun θ _ => wt_meas θ)]
  simp [wt_sum]

lemma can_induces {π : RP Θ} (h : Full (pr π)) : Induces (can π) (pr π) π := by
  refine ⟨id, measurable_id, fun θ => ?_, ?_⟩
  · rw [can_mix h]; unfold can
    rw [← withDensity_smul _ (ratio_meas _ θ)]
    congr 1; funext q
    exact ENNReal.mul_div_cancel (h.ne θ) (wt_ne_top _ θ)
  · rw [can_mix h, Measure.map_id]

lemma triv_induces {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (b : Belief Θ) : Induces (fun _ : Θ => μ) b (dirac b) := by
  have hm : mix (fun _ : Θ => μ) b = μ := by
    ext B _; rw [mix_apply, ← Finset.sum_mul, wt_sum, one_mul]
  refine ⟨fun _ => b, measurable_const, fun θ => ?_, ?_⟩
  · rw [hm, withDensity_const]
  · rw [hm, Measure.map_const]; simp

/-- The experiment behind `ρ`, run from the prior `b`. -/
lemma exists_law {ρ : RP Θ} (h : Full (pr ρ)) (b : Belief Θ) :
    ∃ r : RP Θ, Induces (can ρ) b r := by
  have hI := induces_density (ρ : Measure (Belief Θ))
    (x := fun q θ => wt q θ / wt (pr ρ) θ) (fun θ => ratio_meas _ θ)
    (fun q θ => ENNReal.div_ne_top (wt_ne_top q θ) (h.ne θ)) b
  exact ⟨⟨_, induces_prob (can_prob h) hI⟩, hI⟩

lemma exists_argmin [Nonempty Θ] [MeasurableSpace Θ] (p : Belief Θ) :
    ∃ c : Belief Θ → Θ, Measurable c ∧ ∀ q θ, wt q (c q) / wt p (c q) ≤ wt q θ / wt p θ := by
  classical
  let pat : Belief Θ → Θ × Θ → Bool := fun q z => decide (wt q z.1 / wt p z.1 ≤ wt q z.2 / wt p z.2)
  have hpat : Measurable pat := by
    refine measurable_pi_iff.2 fun z => ?_
    refine measurable_to_bool ?_
    have : (fun q : Belief Θ => pat q z) ⁻¹' {true}
        = {q | wt q z.1 / wt p z.1 ≤ wt q z.2 / wt p z.2} := by ext q; simp [pat]
    rw [this]
    exact measurableSet_le (ratio_meas p z.1) (ratio_meas p z.2)
  let sel : (Θ × Θ → Bool) → Θ := fun f =>
    if h : ∃ θ, ∀ θ', f (θ, θ') = true then h.choose else Classical.arbitrary Θ
  refine ⟨sel ∘ pat, (measurable_of_countable sel).comp hpat, fun q θ => ?_⟩
  have h : ∃ θ, ∀ θ', pat q (θ, θ') = true := by
    obtain ⟨θ₀, -, h₀⟩ := Finset.exists_min_image Finset.univ (fun θ => wt q θ / wt p θ)
      Finset.univ_nonempty
    exact ⟨θ₀, fun θ' => by simpa [pat] using h₀ θ' (Finset.mem_univ θ')⟩
  have h2 : sel (pat q) = h.choose := dif_pos h
  have := h.choose_spec θ
  simp only [Function.comp, h2]
  simpa [pat] using this

lemma belief_nonempty (p : Belief Θ) : Nonempty Θ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := p.2.2
  simp at this

/-! ### The lower bound -/

section lower
variable [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]

/-- For each cell `j` of a finite partition the chance of `j` in the state `θ`. -/
def cell (π : RP Θ) (c : Belief Θ → Θ) (θ j : Θ) : ℝ≥0∞ := can π θ (c ⁻¹' {j})

lemma cell_sum {π : RP Θ} (h : Full (pr π)) {c : Belief Θ → Θ} (hc : Measurable c) (θ : Θ) :
    ∑ j, cell π c θ j = 1 := by
  have := can_prob h θ
  have h2 := measure_univ (μ := can π θ)
  have h3 := sum_measure_preimage_singleton (μ := can π θ) (f := c) Finset.univ
    (fun j _ => hc (measurableSet_singleton j))
  rw [Finset.coe_univ, preimage_univ, h2] at h3
  exact h3

lemma cell_min {π : RP Θ} {c : Belief Θ → Θ} (hc : Measurable c)
    (hmin : ∀ q θ, wt q (c q) / wt (pr π) (c q) ≤ wt q θ / wt (pr π) θ) (θ j : Θ) :
    cell π c j j ≤ cell π c θ j := by
  unfold cell can
  have hB : MeasurableSet (c ⁻¹' {j}) := hc (measurableSet_singleton j)
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  refine setLIntegral_mono' hB fun q hq => ?_
  have : c q = j := hq
  have h := hmin q θ
  rw [this] at h; exact h

/-- `MLR π` plus the mass of the smallest likelihoods is one. -/
lemma MLR_add' {π : RP Θ} (h : Full (pr π)) {c : Belief Θ → Θ} (hc : Measurable c)
    (hmin : ∀ q θ, wt q (c q) / wt (pr π) (c q) ≤ wt q θ / wt (pr π) θ) :
    MLR π + ∑ j, cell π c j j = 1 ∧
      ∑ j, cell π c j j = ∫⁻ q, wt q (c q) / wt (pr π) (c q) ∂(π : Measure (Belief Θ)) := by
  let m : Belief Θ → ℝ≥0∞ := fun q => wt q (c q) / wt (pr π) (c q)
  have hinf : ∀ q, (⨅ (θ : Θ) (_ : wt (mean (π : Measure (Belief Θ))) θ ≠ 0),
      wt q θ / wt (mean (π : Measure (Belief Θ))) θ) = m q := by
    intro q
    refine le_antisymm (iInf₂_le (c q) (h.ne _)) (le_iInf₂ fun θ _ => hmin q θ)
  have hmm : ∀ q, m q = ∑ j, (c ⁻¹' {j}).indicator (fun q => wt q j / wt (pr π) j) q := by
    intro q
    rw [Finset.sum_eq_single (c q)]
    · simp [m]
    · intro j _ hj; exact indicator_of_notMem (fun hq => hj (by simpa using hq.symm)) _
    · simp
  have hmeas : Measurable m := by
    have : m = fun q => ∑ j, (c ⁻¹' {j}).indicator (fun q => wt q j / wt (pr π) j) q := funext hmm
    rw [this]
    exact Finset.measurable_sum _ fun j _ =>
      (ratio_meas _ j).indicator (hc (measurableSet_singleton j))
  have hle : ∀ q, m q ≤ 1 := by
    intro q
    calc m q = ∑ θ, wt (pr π) θ * m q := by rw [← Finset.sum_mul, wt_sum, one_mul]
      _ ≤ ∑ θ, wt (pr π) θ * (wt q θ / wt (pr π) θ) :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_right (hmin q θ) _
      _ = ∑ θ, wt q θ := Finset.sum_congr rfl fun θ _ =>
          ENNReal.mul_div_cancel (h.ne θ) (wt_ne_top _ θ)
      _ = 1 := wt_sum q
  have hsum : ∑ j, cell π c j j = ∫⁻ q, m q ∂(π : Measure (Belief Θ)) := by
    simp_rw [hmm]
    rw [lintegral_finsetSum _ (fun j _ =>
      (ratio_meas _ j).indicator (hc (measurableSet_singleton j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator (hc (measurableSet_singleton j))]
    unfold cell can
    rw [withDensity_apply _ (hc (measurableSet_singleton j))]; rfl
  refine ⟨?_, hsum⟩
  unfold MLR
  simp_rw [hinf]
  rw [hsum, ← lintegral_add_right _ hmeas]
  simp_rw [tsub_add_cancel_of_le (hle _)]
  simp

lemma MLR_add {π : RP Θ} (h : Full (pr π)) {c : Belief Θ → Θ} (hc : Measurable c)
    (hmin : ∀ q θ, wt q (c q) / wt (pr π) (c q) ≤ wt q θ / wt (pr π) θ) :
    MLR π + ∑ j, cell π c j j = 1 := (MLR_add' h hc hmin).1

/-- A belief close to certainty of `j`, with full support. -/
def near (p : Belief Θ) (j : Θ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Belief Θ := by
  classical
  exact ⟨fun θ => (1 - ε) * (if θ = j then 1 else 0) + ε * p.1 θ, fun θ => by
      have := mul_nonneg h0 (p.2.1 θ)
      change 0 ≤ (1 - ε) * (if θ = j then 1 else 0) + ε * p.1 θ
      split_ifs <;> linarith, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.2.2]; simp⟩

lemma near_full {p : Belief Θ} (hp : Full p) (j : Θ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Full (near p j ε h0.le h1) := by
  classical
  intro θ
  have := mul_pos h0 (hp θ)
  change 0 < (1 - ε) * (if θ = j then 1 else 0) + ε * p.1 θ
  split_ifs <;> linarith

lemma near_wt (p : Belief Θ) (j : Θ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (v : Θ → ℝ≥0∞)
    (hv : ∀ θ, v θ ≤ 1) :
    ∑ θ, wt (near p j ε h0 h1) θ * v θ ≤ v j + ENNReal.ofReal ε := by
  classical
  have hw : ∀ θ, wt (near p j ε h0 h1) θ ≤ (if θ = j then 1 else 0) + ENNReal.ofReal ε * wt p θ := by
    intro θ
    unfold wt near
    rw [← ENNReal.ofReal_mul h0]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
    split_ifs
    · simpa using h0
    · simp
  calc ∑ θ, wt (near p j ε h0 h1) θ * v θ
      ≤ ∑ θ, ((if θ = j then 1 else 0) * v θ + ENNReal.ofReal ε * wt p θ) := by
        refine Finset.sum_le_sum fun θ _ => ?_
        refine (mul_le_mul_left (hw θ) (v θ)).trans ?_
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right' (hv θ))
    _ = v j + ENNReal.ofReal ε := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, wt_sum]; simp

lemma const_add_mul_limit {x y a g : ℝ≥0∞} (hg : g ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ y + (a + ENNReal.ofReal ε) * g) : x ≤ y + a * g := by
  have ht : Filter.Tendsto (fun ε : ℝ => y + (a + ENNReal.ofReal ε) * g)
      (nhdsWithin 0 (Ioi 0)) (nhds (y + (a + ENNReal.ofReal 0) * g)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hg))
    exact tendsto_const_nhds.add (ENNReal.continuous_ofReal.tendsto 0)
  rw [ENNReal.ofReal_zero, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact h ε hε.1 hε.2

end lower

section lower2

lemma sum_measure_preimage_singleton_inter [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    {S : Type} [MeasurableSpace S] {μ : Measure S} {c : S → Θ} (hc : Measurable c) {A : Set S}
    (_hA : MeasurableSet A) : ∑ j, μ (c ⁻¹' {j} ∩ A) = μ A := by
  have h := sum_measure_preimage_singleton (μ := μ.restrict A) (f := c) Finset.univ
    (fun j _ => hc (measurableSet_singleton j))
  rw [Finset.coe_univ, preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ =>
    (Measure.restrict_apply (hc (measurableSet_singleton j))).symm

variable [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]

instance : StandardBorelSpace (Belief Θ) := by
  have : PolishSpace (Belief Θ) := inferInstance
  infer_instance

/-- Two full-support priors have, after the same signal, posteriors with the same support. -/
lemma post_supp {p p' : Belief Θ} (hp : Full p) (hp' : Full p') (v : Θ → ℝ≥0∞) (hv : ∀ θ, v θ ≠ ∞)
    (θ : Θ) : 0 < (post p v).1 θ ↔ 0 < (post p' v).1 θ := by
  have key : ∀ {p : Belief Θ}, Full p → (0 < (post p v).1 θ ↔ (v θ ≠ 0 ∨ ∀ θ, v θ = 0)) := by
    intro p hp
    have ht := tot_mul_post p v hv θ
    have htop : (∑ θ, wt p θ * v θ) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun θ _ => ENNReal.mul_ne_top (wt_ne_top p θ) (hv θ)
    by_cases h : (∑ θ, wt p θ * v θ) = 0
    · have h0 : ∀ θ, v θ = 0 := fun θ =>
        (mul_eq_zero.1 ((Finset.sum_eq_zero_iff.1 h) θ (Finset.mem_univ θ))).resolve_left (hp.ne θ)
      have : post p v = p := by unfold post; rw [dif_neg (fun h' => h'.1 h)]
      rw [this]; exact ⟨fun _ => Or.inr h0, fun _ => hp θ⟩
    · rw [← wt_pos]
      constructor
      · intro h1; left; intro h2
        rw [h2, mul_zero] at ht
        exact (mul_ne_zero h h1) ht
      · rintro (h1 | h1)
        · intro h2; rw [h2, mul_zero] at ht
          exact (mul_ne_zero (hp.ne θ) h1) ht.symm
        · exact absurd (by simp [h1]) h
  rw [key hp, key hp']

lemma post_full {p : Belief Θ} (hp : Full p) (v : Θ → ℝ≥0∞) (hv : ∀ θ, v θ ≠ ∞)
    (h : ∀ θ, v θ ≠ 0) : Full (post p v) := by
  intro θ
  rw [← wt_pos]; intro h2
  have ht := tot_mul_post p v hv θ
  rw [h2, mul_zero] at ht
  exact (mul_ne_zero (hp.ne θ) (h θ)) ht.symm

/-- **Lower bound.** If `C` is sequentially learning-proof and prior invariant, the experiment behind `ρ`
can be replaced by the experiment behind `σ`, followed by that of `ρ` only where `σ` did not already pay. -/
theorem lower {C : Cost Θ} (hS : SLP C) (hP : PriorInvariant C) {σ ρ : RP Θ} (hσ : Full (pr σ))
    (hρ : Full (pr ρ)) (hfρ : C.toFun ρ ≠ ∞) {c : Belief Θ → Θ} (hc : Measurable c)
    (hmin : ∀ q θ, wt q (c q) / wt (pr σ) (c q) ≤ wt q θ / wt (pr σ) θ)
    (hfin : ∀ p j (r : RP Θ), Full p → Induces (can ρ) (post p (fun θ => cell σ c θ j)) r →
      C.toFun r ≠ ∞) :
    C.toFun ρ * MLR σ ≤ C.toFun σ := by
  classical
  let a : Θ → Θ → ℝ≥0∞ := cell σ c
  have ha1 : ∀ θ, ∑ j, a θ j = 1 := cell_sum hσ hc
  have hale : ∀ θ j, a θ j ≤ 1 := fun θ j => by
    rw [← ha1 θ]; exact Finset.single_le_sum (f := a θ) (fun _ _ => bot_le) (Finset.mem_univ j)
  have hatop : ∀ θ j, a θ j ≠ ∞ := fun θ j => ne_top_of_le_ne_top ENNReal.one_ne_top (hale θ j)
  let s0 : Belief Θ := pr σ
  let b : Belief Θ → Θ → Belief Θ := fun p j => post p (fun θ => a θ j)
  let P : Belief Θ → Θ → ℝ≥0∞ := fun p j => ∑ θ, wt p θ * a θ j
  have hab : ∀ p θ j, wt p θ * a θ j = P p j * wt (b p j) θ := fun p θ j =>
    (tot_mul_post p (fun θ => a θ j) (fun θ => hatop θ j) θ).symm
  choose R hR using fun (p : Belief Θ) (j : Θ) => exists_law hρ (b p j)
  let κ : Finset Θ → Θ → Θ → Measure (Belief Θ) := fun K j =>
    if j ∈ K then can ρ else fun _ => dirac s0
  let rr : Finset Θ → Belief Θ → Θ → RP Θ := fun K p j =>
    if j ∈ K then R p j else ⟨dirac (b p j), inferInstance⟩
  have hκ : ∀ K j θ, IsProbabilityMeasure (κ K j θ) := by
    intro K j θ; by_cases h : j ∈ K
    · simp only [κ, h, if_true]; exact can_prob hρ θ
    · simp only [κ, h, if_false]; infer_instance
  have hrr : ∀ K p j, Induces (κ K j) (b p j) (rr K p j : Measure (Belief Θ)) := by
    intro K p j; by_cases h : j ∈ K
    · simp only [κ, rr, h, if_true]; exact hR p j
    · simp only [κ, rr, h, if_false]; exact triv_induces _ _
  let E : Finset Θ → Θ → Measure (Θ × Belief Θ) := fun K θ =>
    ∑ j, a θ j • (κ K j θ).map (Prod.mk j)
  have hmk : ∀ j : Θ, Measurable (Prod.mk j : Belief Θ → Θ × Belief Θ) :=
    fun j => measurable_prodMk_left
  have hE : ∀ K θ, IsProbabilityMeasure (E K θ) := by
    intro K θ; constructor
    simp only [E, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (hmk _) MeasurableSet.univ, preimage_univ, measure_univ, mul_one, ha1]
  have hLI : ∀ K p, Induces (E K) p (∑ j, P p j • (rr K p j : Measure (Belief Θ))) :=
    fun K p => induces_two (κ K) (b p) (fun j => (rr K p j : Measure (Belief Θ))) (P p) a p
      (hab p) (hrr K p)
  let L : Finset Θ → Belief Θ → RP Θ := fun K p => ⟨_, induces_prob (hE K) (hLI K p)⟩
  have hLc : ∀ K p p', Full p → Full p' → C.toFun (L K p) = C.toFun (L K p') :=
    fun K p p' hp hp' => hP _ (E K) (hE K) p p' (fun θ => iff_of_true (hp θ) (hp' θ)) _ _
      (hLI K p) (hLI K p')
  have hRc : ∀ p p' j, Full p → Full p' → C.toFun (R p j) = C.toFun (R p' j) :=
    fun p p' j hp hp' => hP _ (can ρ) (can_prob hρ) _ _
      (post_supp hp hp' _ (fun θ => hatop θ j)) _ _ (hR p j) (hR p' j)
  let p0 := pr ρ
  have step : ∀ (K : Finset Θ) j, j ∉ K →
      C.toFun (L (insert j K) p0) ≤ C.toFun (L K p0) + a j j * C.toFun (R p0 j) := by
    intro K j hj
    refine const_add_mul_limit (hfin p0 j _ hρ (hR p0 j)) fun ε h0 h1 => ?_
    have hn := near_full hρ j h0 h1
    rw [hLc _ p0 _ hρ hn, hLc K p0 _ hρ hn, hRc p0 _ j hρ hn]
    set p := near p0 j ε h0.le h1
    have hPle : P p j ≤ a j j + ENNReal.ofReal ε :=
      near_wt p0 j h0.le h1 (fun θ => a θ j) (fun θ => hale θ j)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left hPle _))
    refine hS.step (∑ i ∈ Finset.univ.erase j, P p i • (rr K p i : Measure (Belief Θ))) (P p j)
      _ _ (L (insert j K) p) (R p j) ?_ ?_ (MPS.refl _)
    · rw [induces_mean (can_prob hρ) (hR p j)]
      change ∑ i, P p i • (rr K p i : Measure (Belief Θ)) = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp [rr, hj]
    · change ∑ i, P p i • (rr (insert j K) p i : Measure (Belief Θ)) = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have : i ≠ j := Finset.ne_of_mem_erase hi
        simp [rr, this]
      · simp [rr]
  have all : ∀ K : Finset Θ,
      C.toFun (L K p0) ≤ C.toFun (L ∅ p0) + ∑ j ∈ K, a j j * C.toFun (R p0 j) := by
    intro K
    induction K using Finset.induction_on with
    | empty => simp
    | insert j K hj ih =>
      rw [Finset.sum_insert hj]
      calc _ ≤ _ := step K j hj
        _ ≤ (C.toFun (L ∅ p0) + ∑ j ∈ K, a j j * C.toFun (R p0 j)) + a j j * C.toFun (R p0 j) :=
            add_le_add ih le_rfl
        _ = _ := by rw [add_assoc, add_comm (∑ j ∈ K, _)]
  have hterm : ∀ j, a j j * C.toFun (R p0 j) ≤ a j j * C.toFun ρ := by
    intro j
    by_cases h : a j j = 0
    · simp [h]
    · have hb : Full (b p0 j) := post_full hρ _ (fun θ => hatop θ j) fun θ h0 =>
        h (le_antisymm (h0 ▸ cell_min hc hmin θ j) bot_le)
      rw [hP _ (can ρ) (can_prob hρ) (b p0 j) (pr ρ) (fun θ => iff_of_true (hb θ) (hρ θ)) _ ρ
        (hR p0 j) (can_induces hρ)]
  have h1 : C.toFun ρ ≤ C.toFun (L Finset.univ p0) := by
    refine hS.mono _ _ (mps_of_map (σ := E Finset.univ) (σ' := can ρ) measurable_snd ?_
      (hLI Finset.univ p0) (can_induces hρ))
    intro θ
    ext B hB
    rw [Measure.map_apply measurable_snd hB]
    simp only [E, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (hmk _) (measurable_snd hB), κ, Finset.mem_univ, if_true]
    have : ∀ j : Θ, Prod.mk j ⁻¹' (Prod.snd ⁻¹' B : Set (Θ × Belief Θ)) = B := fun j => rfl
    simp_rw [this]
    rw [← Finset.sum_mul, ha1, one_mul]
  have h2 : C.toFun (L ∅ p0) ≤ C.toFun σ := by
    rw [hLc ∅ p0 (pr σ) hρ hσ]
    have hg : Measurable fun q : Belief Θ => (c q, s0) := hc.prodMk measurable_const
    refine hS.mono _ _ (mps_of_map (σ := can σ) (σ' := E ∅) hg ?_ (can_induces hσ) (hLI ∅ (pr σ)))
    intro θ
    ext B hB
    rw [Measure.map_apply hg hB]
    simp only [E, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (hmk _) hB, κ, Finset.notMem_empty, if_false]
    rw [← sum_measure_preimage_singleton_inter hc (hg hB)]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    rw [dirac_apply' _ (hmk j hB)]
    by_cases h : (j, s0) ∈ B
    · rw [indicator_of_mem (by exact h)]
      simp only [Pi.one_apply, mul_one, a, cell]
      congr 1; ext q
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun hq => ⟨hq, by rw [hq]; exact h⟩, fun hq => hq.1⟩
    · rw [indicator_of_notMem (by exact h), mul_zero]
      symm
      convert measure_empty (μ := can σ θ)
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hq⟩; exact h hq
  have h3 : C.toFun ρ ≤ C.toFun σ + C.toFun ρ * ∑ j, a j j := by
    calc C.toFun ρ ≤ _ := h1.trans (all Finset.univ)
      _ ≤ C.toFun σ + ∑ j, a j j * C.toFun ρ :=
          add_le_add h2 (Finset.sum_le_sum fun j _ => hterm j)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hM := MLR_add hσ hc hmin
  have hs : (∑ j, a j j) ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => hatop j j
  have h4 : C.toFun ρ * MLR σ + C.toFun ρ * ∑ j, a j j ≤ C.toFun σ + C.toFun ρ * ∑ j, a j j := by
    rw [← mul_add, hM, mul_one]; exact h3
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hfρ hs)).1 h4

end lower2

section upper
variable [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]

/-- **Upper bound.** Split off, with probability `t · (mass of the smallest likelihoods)`, a signal that says
nothing. What is left is an experiment `ρ'` with full-support prior, run with probability `1 - t(1 - MLR)`. -/
theorem upper_step {C : Cost Θ} (hS : SLP C) {σ : RP Θ} (hσ : Full (pr σ))
    {c : Belief Θ → Θ} (hc : Measurable c)
    (hmin : ∀ q θ, wt q (c q) / wt (pr σ) (c q) ≤ wt q θ / wt (pr σ) θ)
    {g : ℝ≥0∞} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hg : ∀ (ρ : RP Θ) (y : Belief Θ → Θ → ℝ≥0∞), pr ρ = pr σ →
      (∀ θ, Measurable fun q => y q θ) → (∀ q θ, y q θ ≠ ∞) →
      (∀ θ, IsProbabilityMeasure ((σ : Measure (Belief Θ)).withDensity fun q => y q θ)) →
      (∃ Y : ℝ≥0∞, Y ≠ ∞ ∧ ∀ q θ, y q θ ≤ Y) →
      (∀ q θ, ENNReal.ofReal ε * (wt q (c q) / wt (pr σ) (c q)) ≤ y q θ) →
      (ρ : Measure (Belief Θ)) = (mix (fun θ => (σ : Measure (Belief Θ)).withDensity fun q => y q θ)
        (pr σ)).map (fun q => post (pr σ) (y q)) → C.toFun ρ ≤ g) :
    C.toFun σ ≤ 0 + (MLR σ + ENNReal.ofReal ε) * g := by
  classical
  set p := pr σ with hp
  set μ : Measure (Belief Θ) := (σ : Measure (Belief Θ)) with hμ
  let m : Belief Θ → ℝ≥0∞ := fun q => wt q (c q) / wt p (c q)
  let x : Belief Θ → Θ → ℝ≥0∞ := fun q θ => wt q θ / wt p θ
  have hx : ∀ θ, Measurable fun q => x q θ := fun θ => ratio_meas p θ
  have hxf : ∀ q θ, x q θ ≠ ∞ := fun q θ => ENNReal.div_ne_top (wt_ne_top q θ) (hσ.ne θ)
  have hmx : ∀ q θ, m q ≤ x q θ := hmin
  have hm : Measurable m := by
    refine (measurable_from_prod_countable_right (f := fun z : Θ × Belief Θ => x z.2 z.1)
      (fun θ => hx θ)).comp (hc.prodMk measurable_id)
  let δ : ℝ≥0∞ := ENNReal.ofReal ε
  let t : ℝ≥0∞ := 1 - δ
  have hδ1 : δ ≤ 1 := by simpa [δ] using h1
  have hδ0 : δ ≠ 0 := by simpa [δ] using h0
  have htδ : t + δ = 1 := tsub_add_cancel_of_le hδ1
  have ht1 : t ≤ 1 := tsub_le_self
  let M : ℝ≥0∞ := ∫⁻ q, m q ∂μ
  have hMs : MLR σ + M = 1 := by
    have h := MLR_add hσ hc hmin
    have : ∑ j, cell σ c j j = M := (MLR_add' hσ hc hmin).2
    rwa [this] at h
  have hM1 : M ≤ 1 := by rw [← hMs]; exact le_add_self
  let u : ℝ≥0∞ := t * M
  let v : ℝ≥0∞ := MLR σ + δ * M
  have huv : v + u = 1 := by
    simp only [u, v]
    rw [add_assoc, ← add_mul, add_comm δ t, htδ, one_mul, hMs]
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := (add_eq_zero.1 h)
    have h2 : M = 0 := (mul_eq_zero.1 h1.2).resolve_left hδ0
    rw [h1.1, h2] at hMs; simp at hMs
  have hv1 : v ≤ 1 := by rw [← huv]; exact le_self_add
  have hvt : v ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hv1
  have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← huv]; exact le_add_self)
  have hvu : 1 - u = v := by rw [← huv]; exact ENNReal.add_sub_cancel_right hut
  have hvle : v ≤ MLR σ + δ := add_le_add le_rfl (mul_le_of_le_one_right' hM1)
  let y : Belief Θ → Θ → ℝ≥0∞ := fun q θ => v⁻¹ * (x q θ - t * m q)
  have hy : ∀ θ, Measurable fun q => y q θ := fun θ => ((hx θ).sub (hm.const_mul t)).const_mul _
  have hyf : ∀ q θ, y q θ ≠ ∞ := fun q θ =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hv0) (ne_top_of_le_ne_top (hxf q θ) tsub_le_self)
  have hxi : ∀ θ, ∫⁻ q, x q θ ∂μ = 1 := by
    intro θ
    have := (can_prob hσ θ).measure_univ
    unfold can at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have htm : ∀ q θ, t * m q ≤ x q θ := fun q θ => (mul_le_of_le_one_left' ht1).trans (hmx q θ)
  have hyp : ∀ θ, IsProbabilityMeasure (μ.withDensity fun q => y q θ) := by
    intro θ; constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ q, v⁻¹ * (x q θ - t * m q) ∂μ = 1
    rw [lintegral_const_mul v⁻¹ (f := fun q => x q θ - t * m q) ((hx θ).sub (hm.const_mul t)),
      lintegral_sub (hm.const_mul t) (by rw [lintegral_const_mul _ hm]; exact hut)
        (Filter.Eventually.of_forall fun q => htm q θ), lintegral_const_mul _ hm, hxi]
    change v⁻¹ * (1 - u) = 1
    rw [hvu, ENNReal.inv_mul_cancel hv0 hvt]
  have hylow : ∀ q θ, δ * m q ≤ y q θ := by
    intro q θ
    have e : m q - t * m q = δ * m q := by
      have hmf : t * m q ≠ ∞ := ne_top_of_le_ne_top (hxf q θ) (htm q θ)
      have h3 : m q = δ * m q + t * m q := by rw [← add_mul, add_comm, htδ, one_mul]
      calc m q - t * m q = (δ * m q + t * m q) - t * m q := by rw [← h3]
        _ = δ * m q := ENNReal.add_sub_cancel_right hmf
    calc δ * m q = 1 * (m q - t * m q) := by rw [one_mul, e]
      _ ≤ v⁻¹ * (x q θ - t * m q) :=
        mul_le_mul' (ENNReal.one_le_inv.2 hv1) (tsub_le_tsub_right (hmx q θ) _)
  have hyb : ∃ Y : ℝ≥0∞, Y ≠ ∞ ∧ ∀ q θ, y q θ ≤ Y := by
    refine ⟨v⁻¹ * ∑ θ, (wt p θ)⁻¹, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hv0)
      (ENNReal.sum_ne_top.2 fun θ _ => ENNReal.inv_ne_top.2 (hσ.ne θ)), fun q θ => ?_⟩
    refine mul_le_mul' le_rfl (tsub_le_self.trans ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun θ => (wt p θ)⁻¹) (fun _ _ => bot_le)
      (Finset.mem_univ θ))
    change wt q θ / wt p θ ≤ _
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left' (wt_le_one q θ)
  have hI := induces_density μ hy hyf p
  let ρ : RP Θ := ⟨_, induces_prob hyp hI⟩
  have hρp : pr ρ = p := induces_mean hyp hI
  have hCρ : C.toFun ρ ≤ g := hg ρ y hρp hy hyf hyp hyb hylow rfl
  -- the part that says nothing
  let N : Measure (Belief Θ) := if u = 0 then dirac p else u⁻¹ • μ.withDensity fun q => t * m q
  have hN : IsProbabilityMeasure N := by
    by_cases h : u = 0
    · simp only [N, h, if_true]; infer_instance
    · simp only [N, h, if_false]; constructor
      rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const_mul _ hm, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h hut
  have huN : u • N = μ.withDensity fun q => t * m q := by
    by_cases h : u = 0
    · rw [h, zero_smul]; symm
      rw [withDensity_eq_zero_iff (hm.const_mul t).aemeasurable, ← lintegral_eq_zero_iff (hm.const_mul t),
        lintegral_const_mul _ hm]; exact h
    · simp only [N, h, if_false]; rw [smul_smul, ENNReal.mul_inv_cancel h hut, one_smul]
  let κ : Bool → Θ → Measure (Belief Θ) := fun j =>
    if j then fun θ => μ.withDensity fun q => y q θ else fun _ => N
  let r : Bool → Measure (Belief Θ) := fun j => if j then (ρ : Measure (Belief Θ)) else dirac p
  have hκI : ∀ j, Induces (κ j) p (r j) := by
    intro j; cases j
    · exact triv_induces N p
    · exact hI
  let a : Θ → Bool → ℝ≥0∞ := fun _ j => if j then v else u
  have h2 := induces_two κ (fun _ => p) r (fun j => if j then v else u) a p
    (fun θ j => mul_comm _ _) hκI
  have hvρ : v + u = 1 := huv
  let B : RP Θ := ⟨u • dirac p + v • (ρ : Measure (Belief Θ)), ⟨by
    simp [add_comm, huv]⟩⟩
  have hBe : (∑ j, (fun j => if j then v else u : Bool → ℝ≥0∞) j • r j) = (B : Measure (Belief Θ)) := by
    rw [Fintype.sum_bool]; simp only [r, if_true]; rw [add_comm]; rfl
  rw [hBe] at h2
  have hmps : MPS (σ : Measure (Belief Θ)) (B : Measure (Belief Θ)) := by
    refine mps_of_map (g := Prod.snd) (σ' := can σ) measurable_snd ?_ h2 (can_induces hσ)
    intro θ
    ext S hS
    rw [Measure.map_apply measurable_snd hS, Fintype.sum_bool, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.map_apply measurable_prodMk_left (measurable_snd hS),
      Measure.map_apply measurable_prodMk_left (measurable_snd hS)]
    change v • (μ.withDensity fun q => y q θ) S + u • N S = can σ θ S
    have e1 : u • N S = ∫⁻ q in S, t * m q ∂μ := by
      rw [← withDensity_apply _ hS, ← huN]; rfl
    rw [e1, withDensity_apply _ hS]
    unfold can
    rw [withDensity_apply _ hS, smul_eq_mul, ← lintegral_const_mul _ (hy θ),
      ← lintegral_add_right _ (hm.const_mul t)]
    refine lintegral_congr fun q => ?_
    change v * (v⁻¹ * (x q θ - t * m q)) + t * m q = x q θ
    rw [← mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, one_mul, tsub_add_cancel_of_le (htm q θ)]
  have hfin := hS.step (u • dirac p) v σ ⟨dirac p, inferInstance⟩ B ρ
    (by
      change dirac p = u • dirac p + v • dirac (pr ρ)
      rw [hρp, ← add_smul, add_comm, huv, one_smul]) rfl hmps
  rw [C.triv] at hfin
  exact hfin.trans (add_le_add le_rfl (mul_le_mul' hvle hCρ))

end upper

/-! ### Random posteriors with zero MLR cost are trivial -/

lemma trivial_of_MLR_zero [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] {σ : RP Θ} (hσ : Full (pr σ))
    (h : MLR σ = 0) : (σ : Measure (Belief Θ)) = dirac (pr σ) := by
  classical
  have := belief_nonempty (pr σ)
  obtain ⟨c, hc, hmin⟩ := exists_argmin (pr σ)
  have hms : Measurable fun q : Belief Θ => ⨅ (θ : Θ) (_ : wt (mean (σ : Measure (Belief Θ))) θ ≠ 0),
      wt q θ / wt (mean (σ : Measure (Belief Θ))) θ :=
    Measurable.iInf fun θ => Measurable.iInf fun _ => ratio_meas _ θ
  unfold MLR at h
  replace h := (lintegral_eq_zero_iff (Measurable.sub (f := fun _ => (1 : ℝ≥0∞)) measurable_const hms)).1 h
  have hae : (fun q : Belief Θ => q) =ᵐ[(σ : Measure (Belief Θ))] fun _ => pr σ := by
    filter_upwards [h] with q hq
    have hq' : 1 ≤ ⨅ (θ : Θ) (_ : wt (mean (σ : Measure (Belief Θ))) θ ≠ 0),
      wt q θ / wt (mean (σ : Measure (Belief Θ))) θ := tsub_eq_zero_iff_le.1 hq
    have hge : ∀ θ, wt (pr σ) θ ≤ wt q θ := by
      intro θ
      have h1 : 1 ≤ wt q θ / wt (pr σ) θ := hq'.trans (iInf₂_le θ (hσ.ne θ))
      calc wt (pr σ) θ = wt (pr σ) θ * 1 := (mul_one _).symm
        _ ≤ wt (pr σ) θ * (wt q θ / wt (pr σ) θ) := mul_le_mul_right h1 _
        _ = wt q θ := ENNReal.mul_div_cancel (hσ.ne θ) (wt_ne_top _ θ)
    apply belief_ext; intro θ
    by_contra hne
    have hlt : wt (pr σ) θ < wt q θ := lt_of_le_of_ne (hge θ) (Ne.symm hne)
    have hr : ∑ θ, (pr σ).1 θ < ∑ θ, q.1 θ := by
      refine Finset.sum_lt_sum (fun θ _ => ?_) ⟨θ, Finset.mem_univ θ, ?_⟩
      · rw [← wt_toReal, ← wt_toReal]; exact ENNReal.toReal_mono (wt_ne_top _ _) (hge θ)
      · rw [← wt_toReal, ← wt_toReal]; exact (ENNReal.toReal_lt_toReal (wt_ne_top _ _) (wt_ne_top _ _)).2 hlt
    rw [(pr σ).2.2, q.2.2] at hr
    exact lt_irrefl _ hr
  calc (σ : Measure (Belief Θ)) = (σ : Measure (Belief Θ)).map (fun q => q) := Measure.map_id'.symm
    _ = (σ : Measure (Belief Θ)).map (fun _ => pr σ) := Measure.map_congr hae
    _ = dirac (pr σ) := by rw [Measure.map_const]; simp

lemma MLR_dirac {π : RP Θ} (h : Trivial π) : MLR π = 0 := by
  obtain ⟨p, hp⟩ := h
  have hm : mean (π : Measure (Belief Θ)) = p := by
    apply belief_ext; intro θ
    rw [wt_mean, hp, lintegral_dirac' _ (wt_meas θ)]
  have hms : Measurable fun q : Belief Θ => 1 - ⨅ (θ : Θ) (_ : wt p θ ≠ 0), wt q θ / wt p θ :=
    measurable_const.sub (Measurable.iInf fun θ => Measurable.iInf fun _ => ratio_meas _ θ)
  unfold MLR
  rw [hm, hp, lintegral_dirac' _ hms, tsub_eq_zero_iff_le]
  refine le_iInf₂ fun θ hθ => ?_
  rw [ENNReal.div_self hθ (wt_ne_top _ _)]

/-! ### The two bounds together -/

/-- The common part of the theorems. `D` is a class of random posteriors with full-support priors. -/
theorem core [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] {C : Cost Θ} (hS : SLP C)
    (hP : PriorInvariant C) (D : RP Θ → Prop) (hfull : ∀ π, D π → Full (pr π))
    (hfinD : ∀ π, D π → C.toFun π ≠ ∞)
    (hfin : ∀ (σ ρ : RP Θ) (c : Belief Θ → Θ), D σ → D ρ → Measurable c → ∀ p j (r : RP Θ), Full p →
      Induces (can ρ) (post p (fun θ => cell σ c θ j)) r → C.toFun r ≠ ∞)
    (hres : ∀ (σ : RP Θ) (c : Belief Θ → Θ), D σ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (ρ : RP Θ) (y : Belief Θ → Θ → ℝ≥0∞), pr ρ = pr σ →
      (∀ θ, Measurable fun q => y q θ) → (∀ q θ, y q θ ≠ ∞) →
      (∀ θ, IsProbabilityMeasure ((σ : Measure (Belief Θ)).withDensity fun q => y q θ)) →
      (∃ Y : ℝ≥0∞, Y ≠ ∞ ∧ ∀ q θ, y q θ ≤ Y) →
      (∀ q θ, ENNReal.ofReal ε * (wt q (c q) / wt (pr σ) (c q)) ≤ y q θ) →
      (ρ : Measure (Belief Θ)) = (mix (fun θ => (σ : Measure (Belief Θ)).withDensity fun q => y q θ)
        (pr σ)).map (fun q => post (pr σ) (y q)) → D ρ)
    (hne : ∃ π, D π ∧ C.toFun π ≠ 0) :
    ∃ g : ℝ≥0∞, 0 < g ∧ g < ∞ ∧ ∀ π, D π → C.toFun π = g * MLR π := by
  have low : ∀ σ ρ, D σ → D ρ → C.toFun ρ * MLR σ ≤ C.toFun σ := by
    intro σ ρ h1 h2
    have := belief_nonempty (pr σ)
    obtain ⟨c, hc, hmin⟩ := exists_argmin (pr σ)
    exact lower hS hP (hfull σ h1) (hfull ρ h2) (hfinD ρ h2) hc hmin (hfin σ ρ c h1 h2 hc)
  obtain ⟨π0, hD0, hC0⟩ := hne
  have hM0 : MLR π0 ≠ 0 := by
    intro h
    have := trivial_of_MLR_zero (hfull π0 hD0) h
    apply hC0
    have e : π0 = ⟨dirac (pr π0), inferInstance⟩ := Subtype.ext this
    rw [e]; exact C.triv _
  let g : ℝ≥0∞ := ⨆ (ρ : RP Θ) (_ : D ρ), C.toFun ρ
  have hg0 : C.toFun π0 ≤ g := le_iSup₂ (f := fun (ρ : RP Θ) (_ : D ρ) => C.toFun ρ) π0 hD0
  have hgt : g < ∞ := by
    refine lt_of_le_of_lt (iSup₂_le fun ρ h => ?_ : g ≤ C.toFun π0 / MLR π0)
      (ENNReal.div_lt_top (hfinD π0 hD0) hM0)
    have hM1 : MLR π0 ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      unfold MLR
      calc _ ≤ ∫⁻ _, 1 ∂(π0 : Measure (Belief Θ)) := lintegral_mono fun q => tsub_le_self
        _ = 1 := by simp
    rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hM1)]
    exact low π0 ρ hD0 h
  refine ⟨g, lt_of_lt_of_le (bot_lt_iff_ne_bot.2 hC0) hg0, hgt, fun σ h => le_antisymm ?_ ?_⟩
  · have := belief_nonempty (pr σ)
    obtain ⟨c, hc, hmin⟩ := exists_argmin (pr σ)
    have := const_add_mul_limit (x := C.toFun σ) (y := 0) (a := MLR σ) (g := g) hgt.ne
      fun ε h0 h1 => upper_step hS (hfull σ h) hc hmin h0 h1
        fun ρ y a1 a2 a3 a4 a5 a6 a7 =>
          le_iSup₂ (f := fun (ρ : RP Θ) (_ : D ρ) => C.toFun ρ) ρ (hres σ c h ε h0 h1 ρ y a1 a2 a3 a4 a5 a6 a7)
    rwa [zero_add, mul_comm] at this
  · simp only [g]
    rw [ENNReal.iSup_mul]
    refine iSup_le fun ρ => ?_
    rw [ENNReal.iSup_mul]
    exact iSup_le fun hρ => low σ ρ h hρ

/-! ### Interior random posteriors -/

lemma interior_iff (π : RP Θ) : Interior π ↔
    ∃ η : ℝ≥0∞, η ≠ 0 ∧ ∀ᵐ q ∂(π : Measure (Belief Θ)), ∀ θ, η ≤ wt q θ := by
  have := belief_nonempty (pr π)
  constructor
  · rintro ⟨K, hK, hf, h0⟩
    have hKne : K.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, compl_empty, measure_univ] at h0; exact one_ne_zero h0
    have hcont : ∀ θ : Θ, Continuous fun q : Belief Θ => wt q θ := fun θ =>
      ENNReal.continuous_ofReal.comp ((continuous_apply θ).comp continuous_subtype_val)
    choose z hz hzm using fun θ : Θ => hK.exists_isMinOn hKne (hcont θ).continuousOn
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun θ => wt (z θ) θ, ?_, ?_⟩
    · obtain ⟨θ, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun θ => wt (z θ) θ
      rw [h]; exact wt_pos.2 (hf _ (hz θ) θ)
    · have : ∀ᵐ q ∂(π : Measure (Belief Θ)), q ∈ K := h0
      filter_upwards [this] with q hq θ
      exact (Finset.inf'_le _ (Finset.mem_univ θ)).trans (hzm θ hq)
  · rintro ⟨η, hη, h⟩
    refine ⟨{q | ∀ θ, η ≤ wt q θ}, ?_, ?_, h⟩
    · have hcont : ∀ θ : Θ, Continuous fun q : Belief Θ => wt q θ := fun θ =>
        ENNReal.continuous_ofReal.comp ((continuous_apply θ).comp continuous_subtype_val)
      have : IsClosed {q : Belief Θ | ∀ θ, η ≤ wt q θ} := by
        rw [setOf_forall]
        exact isClosed_iInter fun θ => isClosed_le continuous_const (hcont θ)
      exact this.isCompact
    · intro q hq θ
      exact wt_pos.1 fun h0 => hη (le_antisymm (h0 ▸ hq θ) bot_le)

lemma interior_full {π : RP Θ} (h : Interior π) : Full (pr π) := by
  obtain ⟨η, hη, h⟩ := (interior_iff π).1 h
  intro θ
  rw [← wt_pos]
  have : η ≤ wt (pr π) θ := by
    unfold pr; rw [wt_mean]
    calc η = ∫⁻ _, η ∂(π : Measure (Belief Θ)) := by simp
      _ ≤ _ := lintegral_mono_ae (h.mono fun q hq => hq θ)
  exact fun h0 => hη (le_antisymm (h0 ▸ this) bot_le)

/-! ### The conditions can be met: the MLR cost itself (a result of Bloedel and Zhong) -/

/-- The smallest likelihood ratio over the support of the prior `p`. -/
def low (p q : Belief Θ) : ℝ≥0∞ := ⨅ (θ : Θ) (_ : wt p θ ≠ 0), wt q θ / wt p θ

lemma low_meas (p : Belief Θ) : Measurable (low p) :=
  Measurable.iInf fun θ => Measurable.iInf fun _ => ratio_meas p θ

lemma MLR_eq (π : RP Θ) : MLR π = ∫⁻ q, (1 - low (pr π) q) ∂(π : Measure (Belief Θ)) := rfl

lemma low_le {p q : Belief Θ} {θ : Θ} (h : wt p θ ≠ 0) : low p q ≤ wt q θ / wt p θ := iInf₂_le θ h

lemma low_le_one (p q : Belief Θ) : low p q ≤ 1 := by
  have h : ∀ θ, wt p θ * low p q ≤ wt q θ := by
    intro θ
    by_cases h : wt p θ = 0
    · simp [h]
    · calc _ ≤ wt p θ * (wt q θ / wt p θ) := mul_le_mul_right (low_le h) _
        _ = wt q θ := ENNReal.mul_div_cancel h (wt_ne_top _ θ)
  calc low p q = ∑ θ, wt p θ * low p q := by rw [← Finset.sum_mul, wt_sum, one_mul]
    _ ≤ ∑ θ, wt q θ := Finset.sum_le_sum fun θ _ => h θ
    _ = 1 := wt_sum q

lemma low_mul (p b q : Belief Θ) : low p b * low b q ≤ low p q := by
  refine le_iInf₂ fun θ hθ => ?_
  by_cases h : wt b θ = 0
  · have : low p b ≤ 0 := (low_le hθ).trans (by rw [h, ENNReal.zero_div])
    rw [le_antisymm this bot_le, zero_mul]; exact bot_le
  · calc _ ≤ (wt b θ / wt p θ) * (wt q θ / wt b θ) := mul_le_mul' (low_le hθ) (low_le h)
      _ = wt q θ / wt p θ := by
        rw [mul_comm, ← mul_div_assoc, ENNReal.div_mul_cancel h (wt_ne_top _ θ)]

lemma one_sub_low (p b q : Belief Θ) : 1 - low p q ≤ (1 - low p b) + (1 - low b q) := by
  have ha := low_le_one p b
  have hb := low_le_one b q
  rw [tsub_le_iff_right]
  refine le_trans ?_ (add_le_add le_rfl (low_mul p b q))
  generalize low p b = s at *
  generalize low b q = t at *
  have e1 : (1 - s) + s = 1 := tsub_add_cancel_of_le ha
  have e2 : (1 - t) + t = 1 := tsub_add_cancel_of_le hb
  calc (1 : ℝ≥0∞) = (1 - s) + s * ((1 - t) + t) := by rw [e2, mul_one, e1]
    _ = (1 - s) + (s * (1 - t) + s * t) := by rw [mul_add]
    _ ≤ (1 - s) + ((1 - t) + s * t) :=
        add_le_add le_rfl (add_le_add (mul_le_of_le_one_left' ha) le_rfl)
    _ = _ := by rw [add_assoc]

/-- The MLR cost as a cost function. -/
def MLRcost (Θ : Type) [Fintype Θ] : Cost Θ := ⟨MLR, fun p => MLR_dirac ⟨p, rfl⟩⟩

lemma mean_eq_of_MPS {π π' : RP Θ} (h : MPS (π : Measure (Belief Θ)) (π' : Measure (Belief Θ))) :
    pr π' = pr π := by
  obtain ⟨γ, -, h2, h3⟩ := h
  apply belief_ext; intro θ
  unfold pr
  rw [wt_mean, wt_mean, ← h2, lintegral_map (wt_meas θ) measurable_snd]
  simpa using h3 univ MeasurableSet.univ θ

lemma exists_low (p : Belief Θ) [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] :
    ∃ c : Belief Θ → Θ, Measurable c ∧ ∀ q, wt p (c q) ≠ 0 ∧ low p q = wt q (c q) / wt p (c q) := by
  classical
  have := belief_nonempty p
  let x : Belief Θ → Θ → ℝ≥0∞ := fun q θ => if wt p θ = 0 then ∞ else wt q θ / wt p θ
  have hx : ∀ θ, Measurable fun q => x q θ := by
    intro θ; by_cases h : wt p θ = 0
    · simp only [x, h, if_true]; exact measurable_const
    · simp only [x, h, if_false]; exact ratio_meas p θ
  let pat : Belief Θ → Θ × Θ → Bool := fun q z => decide (x q z.1 ≤ x q z.2)
  have hpat : Measurable pat := by
    refine measurable_pi_iff.2 fun z => measurable_to_bool ?_
    have : (fun q : Belief Θ => pat q z) ⁻¹' {true} = {q | x q z.1 ≤ x q z.2} := by ext q; simp [pat]
    rw [this]; exact measurableSet_le (hx z.1) (hx z.2)
  let sel : (Θ × Θ → Bool) → Θ := fun f =>
    if h : ∃ θ, ∀ θ', f (θ, θ') = true then h.choose else Classical.arbitrary Θ
  refine ⟨sel ∘ pat, (measurable_of_countable sel).comp hpat, fun q => ?_⟩
  have h : ∃ θ, ∀ θ', pat q (θ, θ') = true := by
    obtain ⟨θ₀, -, h₀⟩ := Finset.exists_min_image Finset.univ (x q) Finset.univ_nonempty
    exact ⟨θ₀, fun θ' => by simpa [pat] using h₀ θ' (Finset.mem_univ θ')⟩
  have h2 : (sel ∘ pat) q = h.choose := dif_pos h
  have h3 : ∀ θ, x q ((sel ∘ pat) q) ≤ x q θ := fun θ => by
    have := h.choose_spec θ
    rw [h2]; simpa [pat] using this
  obtain ⟨θ1, h1⟩ : ∃ θ, wt p θ ≠ 0 := by
    by_contra hn; push Not at hn
    have := wt_sum p; simp [hn] at this
  have hs : wt p ((sel ∘ pat) q) ≠ 0 := by
    intro h0
    have := h3 θ1
    simp only [x, h0, h1, if_true, if_false, top_le_iff] at this
    exact ENNReal.div_ne_top (wt_ne_top q θ1) h1 this
  refine ⟨hs, le_antisymm (low_le hs) (le_iInf₂ fun θ hθ => ?_)⟩
  have := h3 θ
  simpa only [x, hs, hθ, if_false] using this

lemma one_sub_le_of {S : Type} [MeasurableSpace S] {μ μ' : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ s, f s ≤ 1) (hg1 : ∀ s, g s ≤ 1) (h : ∫⁻ s, g s ∂μ' ≤ ∫⁻ s, f s ∂μ) :
    ∫⁻ s, (1 - f s) ∂μ ≤ ∫⁻ s, (1 - g s) ∂μ' := by
  have hft : ∫⁻ s, f s ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono hf1).trans (by simp))
  have hgt : ∫⁻ s, g s ∂μ' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono hg1).trans (by simp))
  rw [lintegral_sub hf hft (Filter.Eventually.of_forall hf1),
    lintegral_sub hg hgt (Filter.Eventually.of_forall hg1)]
  simp only [lintegral_const, measure_univ, mul_one]
  exact tsub_le_tsub_left h 1

lemma MLR_mono {π π' : RP Θ} (h : MPS (π : Measure (Belief Θ)) (π' : Measure (Belief Θ))) :
    MLR π ≤ MLR π' := by
  classical
  let _ : MeasurableSpace Θ := ⊤
  have : DiscreteMeasurableSpace Θ := ⟨fun _ => trivial⟩
  rw [MLR_eq, MLR_eq, mean_eq_of_MPS h]
  obtain ⟨γ, h1, h2, h3⟩ := h
  set p := pr π
  obtain ⟨c, hc, hcl⟩ := exists_low p
  refine one_sub_le_of (low_meas p) (low_meas p) (low_le_one p) (low_le_one p) ?_
  have hB : ∀ j, MeasurableSet (c ⁻¹' {j}) := fun j => hc (measurableSet_singleton j)
  have split : ∀ {S : Type} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ≥0∞) (d : S → Θ),
      Measurable f → Measurable d → ∫⁻ s, f s ∂μ = ∑ j, ∫⁻ s in d ⁻¹' {j}, f s ∂μ := by
    intro S _ μ f d hf hd
    simp_rw [← lintegral_indicator (hd (measurableSet_singleton _))]
    rw [← lintegral_finsetSum _ fun j _ => hf.indicator (hd (measurableSet_singleton j))]
    refine lintegral_congr fun s => ?_
    rw [Finset.sum_eq_single (d s)]
    · simp
    · intro j _ hj; exact indicator_of_notMem (fun hq => hj (by simpa using hq.symm)) _
    · simp
  rw [← h2, lintegral_map (low_meas p) measurable_snd,
    split γ (fun z => low p z.2) (fun z => c z.1) ((low_meas p).comp measurable_snd)
      (hc.comp measurable_fst),
    split (π : Measure (Belief Θ)) (low p) c (low_meas p) hc]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : wt p j = 0
  · have : (fun z : Belief Θ × Belief Θ => c z.1) ⁻¹' {j} = ∅ := by
      ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hz; exact (hcl z.1).1 (hz ▸ hj)
    rw [this]; simp
  · calc ∫⁻ z in (fun z : Belief Θ × Belief Θ => c z.1) ⁻¹' {j}, low p z.2 ∂γ
        ≤ ∫⁻ z in Prod.fst ⁻¹' (c ⁻¹' {j}), wt z.2 j * (wt p j)⁻¹ ∂γ :=
          lintegral_mono fun z => (low_le hj).trans (by rw [div_eq_mul_inv])
      _ = (∫⁻ q in c ⁻¹' {j}, wt q j ∂(π : Measure (Belief Θ))) * (wt p j)⁻¹ := by
          rw [lintegral_mul_const _ (wt_snd_meas j), h3 _ (hB j)]
      _ = ∫⁻ q in c ⁻¹' {j}, wt q j * (wt p j)⁻¹ ∂(π : Measure (Belief Θ)) :=
          (lintegral_mul_const _ (wt_meas j)).symm
      _ = _ := by
          refine setLIntegral_congr_fun (hB j) fun q hq => ?_
          have : c q = j := hq
          change wt q j * (wt p j)⁻¹ = low p q
          rw [(hcl q).2, this, div_eq_mul_inv]

lemma MLR_two (P : TwoStep Θ) : MLR P.final ≤ P.cost (MLRcost Θ) := by
  have hm : pr P.first = pr P.final := by
    apply belief_ext; intro θ
    unfold pr
    rw [wt_mean, wt_mean]
    simp only [TwoStep.first, TwoStep.final, ProbabilityMeasure.coe_mk]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_finsetSum_measure,
      lintegral_finsetSum_measure]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ (wt_meas θ), wt_mean]
  have hmeas : ∀ p : Belief Θ, Measurable fun q => 1 - low p q := fun p =>
    measurable_const.sub (low_meas p)
  unfold TwoStep.cost MLRcost
  simp only
  rw [MLR_eq, MLR_eq, hm]
  set p := pr P.final
  simp only [TwoStep.first, TwoStep.final, ProbabilityMeasure.coe_mk]
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_finsetSum_measure,
    lintegral_finsetSum_measure, add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ (hmeas p), smul_eq_mul,
    smul_eq_mul, ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [MLR_eq]
  calc ∫⁻ q, (1 - low p q) ∂(P.second i : Measure (Belief Θ))
      ≤ ∫⁻ q, ((1 - low p (pr (P.second i))) + (1 - low (pr (P.second i)) q))
          ∂(P.second i : Measure (Belief Θ)) := lintegral_mono fun q => one_sub_low _ _ _
    _ = _ := by rw [lintegral_add_right _ (hmeas _)]; simp; rfl

/-- The MLR cost is sequentially learning-proof. -/
theorem MLR_SLP : SLP (MLRcost Θ) := by
  intro π
  refine le_antisymm ?_ (le_iInf₂ fun P h => (MLR_mono h).trans (MLR_two P))
  let P : TwoStep Θ := ⟨1, fun _ => 1, fun _ => π, 0, by simp⟩
  have e2 : (P.final : Measure (Belief Θ)) = π := by simp [P, TwoStep.final]
  have e1 : P.first = ⟨dirac (pr π), inferInstance⟩ :=
    Subtype.ext (by simp [P, TwoStep.first, pr])
  refine (iInf₂_le P (by rw [e2]; exact MPS.refl _)).trans (le_of_eq ?_)
  unfold TwoStep.cost
  rw [e1, (MLRcost Θ).triv, zero_add]
  simp [P]

/-- The MLR cost is prior invariant. -/
theorem MLR_priorInvariant : PriorInvariant (MLRcost Θ) := by
  have key : ∀ (S : Type) [MeasurableSpace S] (σ : Θ → Measure S),
      (∀ θ, IsProbabilityMeasure (σ θ)) → ∀ p p' : Belief Θ, (∀ θ, 0 < p.1 θ ↔ 0 < p'.1 θ) →
      ∀ π π' : RP Θ, Induces σ p π → Induces σ p' π' → MLR π ≤ MLR π' := by
    intro S _ σ hσ p p' hs π π' h h'
    have e : pr π = p := induces_mean hσ h
    have e' : pr π' = p' := induces_mean hσ h'
    rw [MLR_eq, MLR_eq, e, e']
    obtain ⟨q, hq, hb, hπ⟩ := h
    obtain ⟨q', hq', hb', hπ'⟩ := h'
    have hs' : ∀ θ, wt p θ ≠ 0 ↔ wt p' θ ≠ 0 := fun θ => by rw [wt_pos, wt_pos]; exact hs θ
    have := mix_prob σ hσ p
    have := mix_prob σ hσ p'
    have hm : ∀ r : Belief Θ, Measurable fun q => 1 - low r q := fun r =>
      measurable_const.sub (low_meas r)
    rw [hπ, hπ', lintegral_map (hm p) hq, lintegral_map (hm p') hq']
    refine one_sub_le_of ((low_meas p).comp hq) ((low_meas p').comp hq') (fun _ => low_le_one _ _)
      (fun _ => low_le_one _ _) ?_
    -- densities with respect to the mixture at `p'`
    set μ := mix σ p
    set μ' := mix σ p'
    let f : S → ℝ≥0∞ := fun s => ∑ θ, wt p θ * (wt (q' s) θ / wt p' θ)
    have hfm : Measurable f := Finset.measurable_sum _ fun θ _ =>
      (((wt_meas θ).comp hq').div_const _).const_mul _
    have hwq : ∀ θ, Measurable fun s => wt (q s) θ := fun θ => (wt_meas θ).comp hq
    have hwq' : ∀ θ, Measurable fun s => wt (q' s) θ := fun θ => (wt_meas θ).comp hq'
    have hlq : Measurable fun s => low p (q s) := (low_meas p).comp hq
    have hwd : ∀ θ, Measurable fun s => wt p θ * (wt (q' s) θ / wt p' θ) := fun θ =>
      ((hwq' θ).div_const _).const_mul _
    have hσ' : ∀ θ, wt p θ • σ θ = μ'.withDensity fun s => wt p θ * (wt (q' s) θ / wt p' θ) := by
      intro θ
      by_cases h0 : wt p θ = 0
      · simp [h0]
      · have h1 := (hs' θ).1 h0
        rw [show (fun s => wt p θ * (wt (q' s) θ / wt p' θ)) =
          (wt p θ * (wt p' θ)⁻¹) • fun s => wt (q' s) θ by
            funext s; simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring,
          withDensity_smul _ (hwq' θ), ← hb' θ, smul_smul, mul_assoc,
          ENNReal.inv_mul_cancel h1 (wt_ne_top _ θ), mul_one]
    have hμ : μ = μ'.withDensity f := by
      ext B hB
      rw [withDensity_apply _ hB]
      simp only [f]
      rw [lintegral_finsetSum _ fun θ _ => hwd θ]
      simp only [μ]
      rw [mix_apply]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← withDensity_apply _ hB, ← hσ' θ]; rfl
    have hae : ∀ θ, ∀ᵐ s ∂μ', f s * wt (q s) θ = wt p θ * (wt (q' s) θ / wt p' θ) := by
      intro θ
      have h1 : μ'.withDensity (f * fun s => wt (q s) θ)
          = μ'.withDensity fun s => wt p θ * (wt (q' s) θ / wt p' θ) := by
        rw [withDensity_mul _ hfm (hwq θ), ← hμ, ← hb θ, hσ' θ]
      refine ((withDensity_eq_iff (hfm.mul (hwq θ)).aemeasurable (hwd θ).aemeasurable ?_).1 h1).mono fun s hs3 => hs3
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h1, ← hσ' θ]
      simpa using wt_ne_top p θ
    have hae' := ae_all_iff.2 hae
    change ∫⁻ s, low p' (q' s) ∂μ' ≤ ∫⁻ s, low p (q s) ∂μ
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hfm hlq]
    refine lintegral_mono_ae (hae'.mono fun s hs2 => ?_)
    -- pointwise: the smallest ratio at `p'` is at most `f` times the smallest ratio at `p`
    change low p' (q' s) ≤ f s * low p (q s)
    let _ : MeasurableSpace Θ := ⊤
    have : DiscreteMeasurableSpace Θ := ⟨fun _ => trivial⟩
    obtain ⟨c, -, hc⟩ := exists_low p
    obtain ⟨h1, h2⟩ := hc (q s)
    rw [h2, ← mul_div_assoc, hs2, mul_comm, mul_div_assoc, ENNReal.div_self h1 (wt_ne_top _ _), mul_one]
    exact low_le ((hs' _).1 h1)
  intro S _ _ σ hσ p p' hs π π' h h'
  exact le_antisymm (key S σ hσ p p' hs π π' h h') (key S σ hσ p' p (fun θ => (hs θ).symm) π' π h' h)

lemma cell_pos [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] {σ : RP Θ} (hσ : Interior σ)
    {c : Belief Θ → Θ} (hc : Measurable c) (j : Θ) :
    (∀ θ, cell σ c θ j = 0) ∨ ∀ θ, cell σ c θ j ≠ 0 := by
  obtain ⟨η, hη, h⟩ := (interior_iff σ).1 hσ
  have hB : MeasurableSet (c ⁻¹' {j}) := hc (measurableSet_singleton j)
  by_cases h0 : (σ : Measure (Belief Θ)) (c ⁻¹' {j}) = 0
  · left; intro θ
    exact withDensity_absolutelyContinuous _ _ h0
  · right; intro θ h1
    unfold cell can at h1
    rw [withDensity_apply _ hB] at h1
    have h2 : η * (σ : Measure (Belief Θ)) (c ⁻¹' {j}) ≤ 0 := by
      rw [← h1, ← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_of_ae h).mono fun q hq => (hq θ).trans ?_)
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right' (ENNReal.one_le_inv.2 (wt_le_one _ θ))
    exact (mul_ne_zero hη h0) (le_antisymm h2 bot_le)

lemma residual_interior [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] {σ ρ : RP Θ} (hσ : Interior σ)
    {c : Belief Θ → Θ} {ε : ℝ} (h0 : 0 < ε) {y : Belief Θ → Θ → ℝ≥0∞}
    (hy : ∀ θ, Measurable fun q => y q θ) (hyf : ∀ q θ, y q θ ≠ ∞)
    (hyb : ∃ Y : ℝ≥0∞, Y ≠ ∞ ∧ ∀ q θ, y q θ ≤ Y)
    (hlow : ∀ q θ, ENNReal.ofReal ε * (wt q (c q) / wt (pr σ) (c q)) ≤ y q θ)
    (hρ : (ρ : Measure (Belief Θ)) = (mix (fun θ => (σ : Measure (Belief Θ)).withDensity fun q => y q θ)
        (pr σ)).map (fun q => post (pr σ) (y q))) : Interior ρ := by
  have hf := interior_full hσ
  obtain ⟨η, hη, h⟩ := (interior_iff σ).1 hσ
  obtain ⟨Y, hY, hyY⟩ := hyb
  have := belief_nonempty (pr σ)
  set p := pr σ
  obtain ⟨θ0, -, hθ0⟩ := Finset.exists_min_image Finset.univ (fun θ => wt p θ) Finset.univ_nonempty
  have hδ : ENNReal.ofReal ε ≠ 0 := by simpa using h0
  refine (interior_iff ρ).2 ⟨wt p θ0 * (ENNReal.ofReal ε * η) / Y, ?_, ?_⟩
  · exact ENNReal.div_ne_zero.2 ⟨mul_ne_zero (hf.ne θ0) (mul_ne_zero hδ hη), hY⟩
  · rw [hρ]
    have hms : MeasurableSet {q : Belief Θ | ∀ θ, wt p θ0 * (ENNReal.ofReal ε * η) / Y ≤ wt q θ} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun θ => measurableSet_le measurable_const (wt_meas θ)
    refine (ae_map_iff (measurable_post p hy).aemeasurable hms).2 ?_
    have hac : mix (fun θ => (σ : Measure (Belief Θ)).withDensity fun q => y q θ) p
        ≪ (σ : Measure (Belief Θ)) := by
      intro B hB
      rw [mix_apply]
      exact Finset.sum_eq_zero fun θ _ => by
        rw [withDensity_absolutelyContinuous _ _ hB, mul_zero]
    refine hac.ae_le ?_
    filter_upwards [h] with q hq θ
    have hyl : ∀ θ, ENNReal.ofReal ε * η ≤ y q θ := fun θ => by
      refine le_trans (mul_le_mul_right ((hq (c q)).trans ?_) _) (hlow q θ)
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right' (ENNReal.one_le_inv.2 (wt_le_one _ _))
    have ht := tot_mul_post p (y q) (hyf q) θ
    have htY : ∑ θ, wt p θ * y q θ ≤ Y := by
      calc _ ≤ ∑ θ, wt p θ * Y := Finset.sum_le_sum fun θ _ => mul_le_mul_right (hyY q θ) _
        _ = Y := by rw [← Finset.sum_mul, wt_sum, one_mul]
    refine ENNReal.div_le_of_le_mul ?_
    calc wt p θ0 * (ENNReal.ofReal ε * η) ≤ wt p θ * y q θ :=
          mul_le_mul' (hθ0 θ (Finset.mem_univ θ)) (hyl θ)
      _ = (∑ θ, wt p θ * y q θ) * wt (post p (y q)) θ := ht.symm
      _ ≤ Y * wt (post p (y q)) θ := mul_le_mul_left htY _
      _ = _ := mul_comm _ _

/-! ### The theorems -/

/-- **Rich domain.** The states are finite in number. If a cost function on random posteriors has rich
domain (finite cost exactly for learning nothing and for random posteriors supported on beliefs with full
support), is sequentially learning-proof (`Ψ(C) = C`), is prior invariant and is not zero everywhere on its
domain, then on its domain it is a positive multiple of the Minimal Likelihood Ratio cost. -/
theorem MLR_unique_rich {C : Cost Θ} (hdom : RichDomain C) (hS : SLP C) (hP : PriorInvariant C)
    (hne : ∃ π, C.toFun π < ∞ ∧ C.toFun π ≠ 0) :
    ∃ g : ℝ≥0∞, 0 < g ∧ g < ∞ ∧ ∀ π, C.toFun π < ∞ → C.toFun π = g * MLR π := by
  classical
  let _ : MeasurableSpace Θ := ⊤
  have : DiscreteMeasurableSpace Θ := ⟨fun _ => trivial⟩
  have htriv : ∀ π, Trivial π → C.toFun π = 0 := by
    rintro π ⟨p, hp⟩
    have e : π = ⟨dirac p, inferInstance⟩ := Subtype.ext hp
    rw [e]; exact C.triv p
  obtain ⟨g, hg0, hg1, hg⟩ := core hS hP Interior (fun _ h => interior_full h)
    (fun π h => ((hdom π).2 (Or.inl h)).ne)
    (by
      intro σ ρ c hσ hρ hc p j r hp hr
      have hρf := interior_full hρ
      have ht : ∀ θ, cell σ c θ j ≠ ∞ := fun θ => by
        have := can_prob (interior_full hσ) θ
        exact measure_ne_top _ _
      have hb : Full (post p fun θ => cell σ c θ j) := by
        rcases cell_pos hσ hc j with h | h
        · have : post p (fun θ => cell σ c θ j) = p := by
            unfold post; rw [dif_neg (fun h' => h'.1 (by simp [h]))]
          rw [this]; exact hp
        · exact post_full hp _ ht h
      rw [hP _ (can ρ) (can_prob hρf) _ (pr ρ) (fun θ => iff_of_true (hb θ) (hρf θ)) r ρ hr
        (can_induces hρf)]
      exact ((hdom ρ).2 (Or.inl hρ)).ne)
    (fun σ c hσ ε h0 _ ρ y _ a2 a3 _ a5 a6 a7 => residual_interior hσ h0 a2 a3 a5 a6 a7)
    (by
      obtain ⟨π, h1, h2⟩ := hne
      exact ⟨π, ((hdom π).1 h1).resolve_right fun h => h2 (htriv π h), h2⟩)
  refine ⟨g, hg0, hg1, fun π h => ?_⟩
  rcases (hdom π).1 h with h | h
  · exact hg π h
  · rw [htriv π h, MLR_dirac h, mul_zero]

/-- **Full domain.** If the cost is finite for every random posterior, is sequentially learning-proof, is
prior invariant and is not zero for all random posteriors with full-support prior, then for all random
posteriors with full-support prior it is a positive multiple of the Minimal Likelihood Ratio cost. -/
theorem MLR_unique_full {C : Cost Θ} (hdom : FullDomain C) (hS : SLP C) (hP : PriorInvariant C)
    (hne : ∃ π : RP Θ, Full (mean (π : Measure (Belief Θ))) ∧ C.toFun π ≠ 0) :
    ∃ g : ℝ≥0∞, 0 < g ∧ g < ∞ ∧
      ∀ π : RP Θ, Full (mean (π : Measure (Belief Θ))) → C.toFun π = g * MLR π := by
  let _ : MeasurableSpace Θ := ⊤
  have : DiscreteMeasurableSpace Θ := ⟨fun _ => trivial⟩
  exact core hS hP (fun π => Full (pr π)) (fun _ h => h) (fun π _ => (hdom π).ne)
    (fun _ _ _ _ _ _ _ _ r _ _ => (hdom r).ne)
    (fun σ _ hσ _ _ _ ρ _ a1 _ _ _ _ _ _ => by rw [a1]; exact hσ) hne

end MLRUnique

#print axioms MLRUnique.MLR_SLP
#print axioms MLRUnique.MLR_priorInvariant
#print axioms MLRUnique.MLR_unique_rich
#print axioms MLRUnique.MLR_unique_full
