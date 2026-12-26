/-
Gentzkow and Kamenica, Competition in persuasion (2017), footnote 9: any signal sets, also infinite.
Companion of `Main.lean`, whose definitions are repeated here without the field "finitely many
signals".  New conditions: `GainConnected` (exact finite mixtures), `LimitGainConnected` (limits).
Results, for every environment:
`GainConnected.compares`: the first suffices for all preferences that come from a receiver.
`limit_iff`: the second is necessary and sufficient for senders with continuous expected payoffs.
`limit_necessary`: so it is necessary for the comparison to hold for all receivers.
`BlackwellConnected.limit`: it is implied by Blackwell-connectedness.
`strictly_weaker`: both conditions are strictly weaker than Blackwell-connectedness.
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace Persuasion

/-- An information environment (section 2.1). States `ω : Ω` are a function of the outcome `s` of
an underlying probability space; a signal is what it lets one see, a σ-algebra on that space, so
signals of different senders may be correlated in any way. Every sender has the null signal. -/
structure Env (ι Ω S : Type) (mS : MeasurableSpace S) [MeasurableSpace Ω] where
  P : Measure S
  prob : IsProbabilityMeasure P
  ω : S → Ω
  ω_meas : Measurable ω
  Sig : ι → Type
  sig : ∀ i, Sig i → MeasurableSpace S
  sig_le : ∀ i x, sig i x ≤ mS
  null : ∀ i, Sig i
  null_eq : ∀ i, sig i (null i) = ⊥

variable {ι Ω S : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {mS : MeasurableSpace S}

namespace Env
variable (E : Env ι Ω S mS)

abbrev Prof := ∀ i, E.Sig i
/-- the belief that is sure of the state -/
def ind (s : S) : Ω → ℝ := Pi.single (E.ω s) 1

/-- the posterior belief of an observer of `m` -/
noncomputable def post (m : MeasurableSpace S) : S → Ω → ℝ := condExp m E.P E.ind

/-- all that the profile shows -/
@[instance_reducible] def info (π : E.Prof) : MeasurableSpace S := ⨆ i, E.sig i (π i)

/-- the outcome ⟨π⟩ of a profile: the distribution of the posterior belief -/
noncomputable def out (π : E.Prof) : Measure (Ω → ℝ) := E.P.map (E.post (E.info π))
end Env

/-- `MoreInf τ τ'`: τ is a mean preserving spread of τ' (the Blackwell order) -/
def MoreInf (τ τ' : Measure (Ω → ℝ)) : Prop :=
  ∀ φ : (Ω → ℝ) → ℝ, ConvexOn ℝ univ φ → Continuous φ → ∫ μ, φ μ ∂τ' ≤ ∫ μ, φ μ ∂τ

/-- section 3 -/
def BlackwellConnected (E : Env ι Ω S mS) : Prop :=
  ∀ (ρ : E.Prof) (i : ι) (π : E.Prof), MoreInf (E.out ρ) (E.out (Function.update π i (E.null i))) →
    ∃ x : E.Sig i, E.out (Function.update π i x) = E.out ρ

/-- Preferences that come from a receiver (section 2.2, equation (1)): actions, the receiver's
utility `u`, the senders' utilities `vt`, and a best response `act` to every belief. -/
structure Micro (E : Env ι Ω S mS) where
  A : Type
  u : A → Ω → ℝ
  vt : ι → A → Ω → ℝ
  act : (Ω → ℝ) → A
  opt : ∀ μ ∈ stdSimplex ℝ Ω, ∀ a, ∑ w, μ w * u a w ≤ ∑ w, μ w * u (act μ) w
  int : ∀ i π, Integrable (fun μ => ∑ w, μ w * vt i (act μ) w) (E.out π)

namespace Micro
variable {E : Env ι Ω S mS} (V : Micro E)
/-- a sender's expected utility at a belief -/
def val (i : ι) (μ : Ω → ℝ) : ℝ := ∑ w, μ w * V.vt i (V.act μ) w
/-- v_i(τ), equation (1) -/
noncomputable def v (i : ι) (τ : Measure (Ω → ℝ)) : ℝ := ∫ μ, V.val i μ ∂τ
/-- the best response is unique and senders' expected utilities are continuous in the belief -/
def Regular : Prop :=
  (∀ μ ∈ stdSimplex ℝ Ω, ∀ a, (∀ a', ∑ w, μ w * V.u a' w ≤ ∑ w, μ w * V.u a w) → a = V.act μ) ∧
  ∀ i, ContinuousOn (V.val i) (stdSimplex ℝ Ω)
def Nash (π : E.Prof) : Prop :=
  ∀ i x, V.v i (E.out (Function.update π i x)) ≤ V.v i (E.out π)
/-- the outcome of ρ is the unique collusive outcome -/
def Collusive (ρ : E.Prof) : Prop :=
  ∀ ρ', E.out ρ' ≠ E.out ρ → ∑ i, V.v i (E.out ρ') < ∑ i, V.v i (E.out ρ)
/-- the comparison of Proposition 1: the collusive outcome is not strictly more informative than
an equilibrium outcome -/
def Compares : Prop :=
  ∀ π ρ, V.Nash π → V.Collusive ρ → ¬ (MoreInf (E.out ρ) (E.out π) ∧ E.out ρ ≠ E.out π)
end Micro

/-- Exact finite mixtures, any signal sets: `s`, `t` are finite sets of profiles and signals. -/
def GainConnected (E : Env ι Ω S mS) : Prop :=
  ∀ π ρ : E.Prof, MoreInf (E.out ρ) (E.out π) → E.out ρ ≠ E.out π →
    ∃ (s : Finset E.Prof) (l : E.Prof → NNReal), ∑ ρ' ∈ s, l ρ' = 1 ∧
      (∀ ρ' ∈ s, E.out ρ' ≠ E.out ρ) ∧
      ∀ i, ∃ (t : Finset (E.Sig i)) (b : E.Sig i → NNReal),
        E.out ρ + (∑ x ∈ t, b x) • E.out π =
          ∑ ρ' ∈ s, l ρ' • E.out ρ' + ∑ x ∈ t, b x • E.out (Function.update π i x)

/-- Limits of mixtures. Whenever τ = ⟨ρ⟩ is feasible and strictly more informative than ⟨π⟩, there is
another feasible outcome σ = ⟨ρ0⟩ such that, up to any error ε and for any finitely many continuous
test functions h, the step τ - σ plus a combination of steps τ - ⟨ρ'⟩ to τ from feasible outcomes
(weights c, the same for all senders) is for every sender i a combination (weights b) of steps that i
can take alone at π. All weights are nonnegative and finitely many are not zero. -/
def LimitGainConnected (E : Env ι Ω S mS) : Prop :=
  ∀ π ρ : E.Prof, MoreInf (E.out ρ) (E.out π) → E.out ρ ≠ E.out π →
    ∃ ρ0 : E.Prof, E.out ρ0 ≠ E.out ρ ∧
      ∀ (T : Finset ((Ω → ℝ) →ᵇ ℝ)) (ε : ℝ), 0 < ε →
        ∃ (c : E.Prof →₀ NNReal) (b : ∀ i, E.Sig i →₀ NNReal), ∀ i, ∀ h ∈ T,
          |(∫ μ, h μ ∂(E.out ρ) - ∫ μ, h μ ∂(E.out ρ0)) +
            (c.sum fun ρ' r => (r : ℝ) * (∫ μ, h μ ∂(E.out ρ) - ∫ μ, h μ ∂(E.out ρ'))) -
            (b i).sum fun x r =>
              (r : ℝ) * (∫ μ, h μ ∂(E.out (Function.update π i x)) - ∫ μ, h μ ∂(E.out π))| ≤ ε

/-! ## Outcomes -/
section basics
variable (E : Env ι Ω S mS)

lemma info_le (π : E.Prof) : E.info π ≤ mS := iSup_le fun i => E.sig_le i _
lemma ind_meas : Measurable E.ind := (measurable_of_finite (fun w : Ω => (Pi.single w 1 : Ω → ℝ))).comp E.ω_meas

lemma ind_mem (s : S) : E.ind s ∈ stdSimplex ℝ Ω := by
  constructor
  · intro w; by_cases h : w = E.ω s
    · subst h; simp [Env.ind]
    · simp only [Env.ind]; rw [Pi.single_eq_of_ne h]
  · simp [Env.ind]

lemma ind_int : Integrable E.ind E.P := by
  have := E.prob
  refine Integrable.of_bound (ind_meas E).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => ?_
  have h := ind_mem E s
  rw [Real.norm_of_nonneg (h.1 w), ← h.2]
  exact Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ w)

lemma post_mem (π : E.Prof) : ∀ᵐ s ∂E.P, E.post (E.info π) s ∈ stdSimplex ℝ Ω := by
  have := E.prob
  exact (convex_stdSimplex ℝ Ω).condExp_mem (info_le E π) (ind_int E) (isClosed_stdSimplex ℝ Ω)
    (ae_of_all _ (ind_mem E))

lemma post_meas (π : E.Prof) : Measurable (E.post (E.info π)) :=
  (stronglyMeasurable_condExp.mono (info_le E π)).measurable

lemma out_prob (π : E.Prof) : IsProbabilityMeasure (E.out π) := by
  have := E.prob
  exact (Measure.isProbabilityMeasure_map_iff (post_meas E π).aemeasurable).2 this

lemma out_mem (π : E.Prof) : ∀ᵐ μ ∂(E.out π), μ ∈ stdSimplex ℝ Ω := by
  have h := (ae_map_iff (p := fun μ => μ ∈ stdSimplex ℝ Ω) (post_meas E π).aemeasurable
    (isClosed_stdSimplex ℝ Ω).measurableSet).2 (post_mem E π)
  exact h

lemma cont_int {φ : (Ω → ℝ) → ℝ} (hφ : Continuous φ) (π : E.Prof) :
    Integrable (φ ∘ E.post (E.info π)) E.P := by
  have := E.prob
  obtain ⟨C, hC⟩ := (isCompact_stdSimplex ℝ Ω).exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound (hφ.measurable.comp (post_meas E π)).aestronglyMeasurable C
    ((post_mem E π).mono fun s hs => hC _ hs)

/-- seeing more gives a more informative outcome -/
lemma out_mono {π π' : E.Prof} (h : E.info π ≤ E.info π') : MoreInf (E.out π') (E.out π) := by
  intro φ hφ hc
  have := E.prob
  have hm := info_le E π
  have hm' := info_le E π'
  unfold Env.out
  rw [integral_map (post_meas E π).aemeasurable hc.measurable.aestronglyMeasurable,
    integral_map (post_meas E π').aemeasurable hc.measurable.aestronglyMeasurable]
  have tower : condExp (E.info π) E.P (E.post (E.info π')) =ᵐ[E.P] E.post (E.info π) :=
    condExp_condExp_of_le h hm'
  have jen := hφ.map_condExp_le_univ (μ := E.P) (f := E.post (E.info π')) hm
    hc.lowerSemicontinuous integrable_condExp (cont_int E hc π')
  calc ∫ s, φ (E.post (E.info π) s) ∂E.P
      = ∫ s, φ (condExp (E.info π) E.P (E.post (E.info π')) s) ∂E.P :=
        integral_congr_ae (tower.mono fun s hs => by simp only [hs])
    _ ≤ ∫ s, condExp (E.info π) E.P (φ ∘ E.post (E.info π')) s ∂E.P := by
        refine integral_mono_ae ?_ integrable_condExp jen
        exact (cont_int E hc π).congr (tower.mono fun s hs => by simp only [Function.comp, hs])
    _ = ∫ s, φ (E.post (E.info π') s) ∂E.P := integral_condExp hm

lemma out_null (π : E.Prof) (i : ι) :
    MoreInf (E.out π) (E.out (Function.update π i (E.null i))) := by
  refine out_mono E (iSup_le fun j => ?_)
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, E.null_eq]; exact bot_le
  · rw [Function.update_of_ne hj]; exact le_iSup (fun j => E.sig j (π j)) j
end basics

/-! ## Exact mixtures suffice -/

section main
variable {E : Env ι Ω S mS}

/-- the condition suffices, for every receiver and all senders -/
theorem GainConnected.compares (h : GainConnected E) (V : Micro E) : V.Compares := by
  rintro π ρ hN hC ⟨h1, h2⟩
  obtain ⟨s, l, l1, l0, hb⟩ := h π ρ h1 h2
  have hi : ∀ i, V.v i (E.out ρ) ≤ ∑ ρ' ∈ s, (l ρ' : ℝ) * V.v i (E.out ρ') := by
    intro i
    obtain ⟨t, b, hb⟩ := hb i
    have I : ∀ π, Integrable (V.val i) (E.out π) := V.int i
    have e := congrArg (fun τ => ∫ μ, V.val i μ ∂τ) hb
    rw [integral_add_measure (I _) ((I _).smul_measure_nnreal),
      integral_add_measure (integrable_finsetSum_measure.2 fun _ _ => (I _).smul_measure_nnreal)
        (integrable_finsetSum_measure.2 fun _ _ => (I _).smul_measure_nnreal),
      integral_finsetSum_measure fun _ _ => (I _).smul_measure_nnreal,
      integral_finsetSum_measure fun _ _ => (I _).smul_measure_nnreal] at e
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_sum] at e
    have : ∑ x ∈ t, (b x : ℝ) * ∫ μ, V.val i μ ∂(E.out (Function.update π i x)) ≤
        ∑ x ∈ t, (b x : ℝ) * ∫ μ, V.val i μ ∂(E.out π) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hN i x) (b x).2
    rw [← Finset.sum_mul] at this
    unfold Micro.v; linarith
  have hs : ∑ i, V.v i (E.out ρ) ≤ ∑ ρ' ∈ s, (l ρ' : ℝ) * ∑ i, V.v i (E.out ρ') := by
    refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  have l1' : ∑ ρ' ∈ s, (l ρ' : ℝ) = 1 := by exact_mod_cast l1
  have hlt : ∑ ρ' ∈ s, (l ρ' : ℝ) * ∑ i, V.v i (E.out ρ') < ∑ ρ' ∈ s, (l ρ' : ℝ) * ∑ i, V.v i (E.out ρ) := by
    obtain ⟨ρ0, hs0, hρ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (l1.trans_ne one_ne_zero)
    refine Finset.sum_lt_sum (fun ρ' hs' => ?_) ⟨ρ0, hs0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hC ρ' (l0 _ hs')).le (l ρ').2
    · exact mul_lt_mul_of_pos_left (hC ρ0 (l0 _ hs0)) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hρ0))
  rw [← Finset.sum_mul, l1', one_mul] at hlt
  linarith

/-- the quadratic score, whose only best response to a belief is that belief -/
def score (a : Ω → ℝ) (w : Ω) : ℝ := 2 * a w - ∑ z, a z ^ 2

lemma score_val {μ : Ω → ℝ} (h : μ ∈ stdSimplex ℝ Ω) (a : Ω → ℝ) :
    ∑ w, μ w * score a w = ∑ z, μ z ^ 2 - ∑ z, (a z - μ z) ^ 2 := by
  have : ∑ w, μ w * score a w = 2 * ∑ w, μ w * a w - (∑ w, μ w) * ∑ z, a z ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by unfold score; ring
  rw [this, h.2, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- a receiver who reports the belief, and senders with any continuous bounded utilities of it -/
noncomputable def reporter (E : Env ι Ω S mS) (g : ι → (Ω → ℝ) →ᵇ ℝ) : Micro E where
  A := Ω → ℝ
  u := score
  vt i a _ := g i a
  act := id
  opt μ hμ a := by
    rw [score_val hμ, score_val hμ]
    have : 0 ≤ ∑ z, (a z - μ z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    simpa using this
  int i π := by
    have := out_prob E π
    refine ((g i).integrable (E.out π)).congr ((out_mem E π).mono fun μ hμ => ?_)
    simp only [id]; rw [← Finset.sum_mul, hμ.2, one_mul]

lemma reporter_val (g : ι → (Ω → ℝ) →ᵇ ℝ) (i : ι) {μ : Ω → ℝ} (hμ : μ ∈ stdSimplex ℝ Ω) :
    (reporter E g).val i μ = g i μ := by
  simp only [Micro.val, reporter, id]; rw [← Finset.sum_mul, hμ.2, one_mul]
lemma reporter_v (g : ι → (Ω → ℝ) →ᵇ ℝ) (i : ι) (π : E.Prof) :
    (reporter E g).v i (E.out π) = ∫ μ, g i μ ∂(E.out π) :=
  integral_congr_ae ((out_mem E π).mono fun μ hμ => reporter_val g i hμ)
lemma reporter_regular (g : ι → (Ω → ℝ) →ᵇ ℝ) : (reporter E g).Regular := by
  refine ⟨fun μ hμ (a : Ω → ℝ) ha => ?_, fun i => ?_⟩
  · have h := ha μ
    change ∑ w, μ w * score μ w ≤ ∑ w, μ w * score a w at h
    rw [score_val hμ, score_val hμ] at h
    have h0 : ∑ z, (a z - μ z) ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun z _ => sq_nonneg _)
      simp at h; linarith
    funext z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).1 h0 z (Finset.mem_univ z)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    change a z = μ z; linarith
  · exact (g i).continuous.continuousOn.congr fun μ hμ => reporter_val g i hμ

/-! ## Limits suffice for continuous payoffs -/

/-- a function continuous on the simplex is there a bounded continuous function on the space -/
lemma extend (f : C(stdSimplex ℝ Ω, ℝ)) : ∃ g : (Ω → ℝ) →ᵇ ℝ, ∀ μ : stdSimplex ℝ Ω, g μ.1 = f μ := by
  have : CompactSpace (stdSimplex ℝ Ω) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ Ω)
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    (BoundedContinuousFunction.mkOfCompact f) (e := (Subtype.val : stdSimplex ℝ Ω → Ω → ℝ))
    (isClosed_stdSimplex ℝ Ω).isClosedEmbedding_subtypeVal
  exact ⟨g, fun μ => by have := congrFun hg μ; simpa using this⟩

theorem LimitGainConnected.compares (h : LimitGainConnected E) (V : Micro E) (hV : V.Regular) :
    V.Compares := by
  classical
  rintro π ρ hN hC ⟨h1, h2⟩
  obtain ⟨ρ0, h0, hT⟩ := h π ρ h1 h2
  have ex : ∀ i, ∃ g : (Ω → ℝ) →ᵇ ℝ, ∀ μ ∈ stdSimplex ℝ Ω, g μ = V.val i μ := fun i => by
    obtain ⟨g, hg⟩ := extend ⟨_, (hV.2 i).restrict⟩
    exact ⟨g, fun μ hμ => hg ⟨μ, hμ⟩⟩
  choose g hg using ex
  have gv : ∀ i π, ∫ μ, g i μ ∂(E.out π) = V.v i (E.out π) := fun i π =>
    integral_congr_ae ((out_mem E π).mono fun μ hμ => hg i μ hμ)
  set D := ∑ i, V.v i (E.out ρ) - ∑ i, V.v i (E.out ρ0) with hD
  have hDp : 0 < D := sub_pos.2 (hC ρ0 h0)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hε : 0 < D / (n + 1) := div_pos hDp (by linarith)
  obtain ⟨c, b, hcb⟩ := hT (Finset.univ.image g) _ hε
  have each : ∀ i, (V.v i (E.out ρ) - V.v i (E.out ρ0)) +
      (c.sum fun ρ' r => (r : ℝ) * (V.v i (E.out ρ) - V.v i (E.out ρ'))) ≤ D / (n + 1) := by
    intro i
    have := (abs_le.1 (hcb i (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i)))).2
    simp only [gv] at this
    have hb : ((b i).sum fun x r => (r : ℝ) *
        (V.v i (E.out (Function.update π i x)) - V.v i (E.out π))) ≤ 0 :=
      Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _)
        (sub_nonpos.2 (hN i x))
    linarith
  have tot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hD, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← hn] at tot
  have hc : 0 ≤ ∑ i, (c.sum fun ρ' r => (r : ℝ) * (V.v i (E.out ρ) - V.v i (E.out ρ'))) := by
    unfold Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun ρ' _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    refine mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 ?_)
    by_cases he : E.out ρ' = E.out ρ
    · rw [he]
    · exact (hC ρ' he).le
  have : n * (D / (n + 1)) < D := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## Limits are necessary -/

/-- separation: if τ - ⟨ρ0⟩ is no limit, some senders are content at π, lose nothing at τ against any
feasible outcome, and together gain strictly against ⟨ρ0⟩ -/
lemma separate (π ρ ρ0 : E.Prof) (T : Finset ((Ω → ℝ) →ᵇ ℝ)) (ε : ℝ) (hε : 0 < ε)
    (hno : ¬ ∃ (c : E.Prof →₀ NNReal) (b : ∀ i, E.Sig i →₀ NNReal), ∀ i, ∀ h ∈ T,
          |(∫ μ, h μ ∂(E.out ρ) - ∫ μ, h μ ∂(E.out ρ0)) +
            (c.sum fun ρ' r => (r : ℝ) * (∫ μ, h μ ∂(E.out ρ) - ∫ μ, h μ ∂(E.out ρ'))) -
            (b i).sum fun x r =>
              (r : ℝ) * (∫ μ, h μ ∂(E.out (Function.update π i x)) - ∫ μ, h μ ∂(E.out π))| ≤ ε) :
    ∃ g : ι → (Ω → ℝ) →ᵇ ℝ,
      (∀ i x, ∫ μ, g i μ ∂(E.out (Function.update π i x)) ≤ ∫ μ, g i μ ∂(E.out π)) ∧
      (∀ ρ', ∑ i, ∫ μ, g i μ ∂(E.out ρ') ≤ ∑ i, ∫ μ, g i μ ∂(E.out ρ)) ∧
      ∑ i, ∫ μ, g i μ ∂(E.out ρ0) < ∑ i, ∫ μ, g i μ ∂(E.out ρ) := by
  classical
  let J : E.Prof → ι → T → ℝ := fun π _ h => ∫ μ, h.1 μ ∂(E.out π)
  let A : ∀ i, E.Sig i → ι → T → ℝ := fun i x => Pi.single i
    (fun h => ∫ μ, h.1 μ ∂(E.out (Function.update π i x)) - ∫ μ, h.1 μ ∂(E.out π))
  let K : Set (ι → T → ℝ) := {v | ∃ (c : E.Prof →₀ NNReal) (b : ∀ i, E.Sig i →₀ NNReal),
    v = ∑ i, ((b i).sum fun x r => (r : ℝ) • A i x) - c.sum fun ρ' r => (r : ℝ) • (J ρ - J ρ')}
  have K0 : (0 : ι → T → ℝ) ∈ K := ⟨0, fun _ => 0, by simp⟩
  have Ks : ∀ (r : NNReal), ∀ v ∈ K, (r : ℝ) • v ∈ K := by
    rintro r _ ⟨c, b, rfl⟩
    refine ⟨r • c, fun i => r • b i, ?_⟩
    rw [smul_sub, Finset.smul_sum, Finsupp.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_sum, Finsupp.sum_smul_index (by simp)]
      simp [mul_smul]
    · rw [Finsupp.sum_smul_index (by simp)]; simp [mul_smul]
  have Ka : ∀ v ∈ K, ∀ w ∈ K, v + w ∈ K := by
    rintro _ ⟨c, b, rfl⟩ _ ⟨c', b', rfl⟩
    refine ⟨c + c', fun i => b i + b' i, ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
    have : ∀ i, ((b i + b' i).sum fun x r => (r : ℝ) • A i x) =
        ((b i).sum fun x r => (r : ℝ) • A i x) + (b' i).sum fun x r => (r : ℝ) • A i x := fun i =>
      Finsupp.sum_add_index' (by simp) (by simp [add_smul])
    simp only [this, Finset.sum_add_distrib]
    abel
  have Kc : Convex ℝ K := by
    intro v hv w hw a b ha hb _
    exact Ka _ (Ks ⟨a, ha⟩ v hv) _ (Ks ⟨b, hb⟩ w hw)
  have hv0 : J ρ - J ρ0 ∉ closure K := by
    intro hcl
    obtain ⟨v, ⟨c, b, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
    refine hno ⟨c, b, fun i h hh => ?_⟩
    have h1 := (norm_le_pi_norm _ i).trans (dist_eq_norm (J ρ - J ρ0) _ ▸ hd.le)
    have h2 := (norm_le_pi_norm _ (⟨h, hh⟩ : T)).trans h1
    rw [Real.norm_eq_abs] at h2
    convert h2 using 2
    have e1 : (∑ i', ((b i').sum fun x r => (r : ℝ) • A i' x)) i ⟨h, hh⟩ =
        (b i).sum fun x r => (r : ℝ) *
          (∫ μ, h μ ∂(E.out (Function.update π i x)) - ∫ μ, h μ ∂(E.out π)) := by
      simp only [Finsupp.sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun x _ => by
        simp [A, Pi.single_eq_of_ne hj.symm]) (by simp)]
      exact Finset.sum_congr rfl fun x _ => by simp [A]
    simp only [Pi.sub_apply, e1]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, J]
    ring
  obtain ⟨y, u, hy, hu⟩ := geometric_hahn_banach_closed_point Kc.closure isClosed_closure hv0
  have hu0 : 0 < u := by simpa using hy 0 (subset_closure K0)
  have yK : ∀ v ∈ K, y v ≤ 0 := by
    intro v hv
    by_contra hp; push Not at hp
    have := hy _ (subset_closure (Ks ⟨u / y v, (div_pos hu0 hp).le⟩ v hv))
    rw [map_smul, smul_eq_mul] at this
    have h3 : u / y v * y v < u := this
    rw [div_mul_cancel₀ _ hp.ne'] at h3
    exact lt_irrefl _ h3
  let g : ι → (Ω → ℝ) →ᵇ ℝ := fun i => ∑ h : T, (y (Pi.single i (Pi.single h 1))) • h.1
  have yv : ∀ v : ι → T → ℝ, y v = ∑ i, ∑ h, y (Pi.single i (Pi.single h 1)) * v i h := by
    intro v
    have e : v = ∑ i, ∑ h, v i h • (Pi.single i (Pi.single h 1) : ι → T → ℝ) := by
      funext i h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by
        simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
      simp [Pi.single_apply]
    conv_lhs => rw [e]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => mul_comm _ _
  have gi : ∀ i π, ∫ μ, g i μ ∂(E.out π) =
      ∑ h : T, y (Pi.single i (Pi.single h 1)) * ∫ μ, h.1 μ ∂(E.out π) := by
    intro i π
    have := out_prob E π
    simp only [g, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
      BoundedContinuousFunction.coe_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun h _ => ((h.1).integrable _).const_mul _]
    exact Finset.sum_congr rfl fun h _ => integral_const_mul _ _
  have yJ : ∀ ρ', y (J ρ - J ρ') =
      ∑ i, ∫ μ, g i μ ∂(E.out ρ) - ∑ i, ∫ μ, g i μ ∂(E.out ρ') := by
    intro ρ'
    rw [yv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gi, gi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by simp only [Pi.sub_apply, J]; ring
  refine ⟨g, fun i x => ?_, fun ρ' => ?_, ?_⟩
  · have h1 := yK (A i x) ⟨0, Pi.single i (Finsupp.single x 1), by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp⟩
    rw [yv, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by
      simp [A, Pi.single_eq_of_ne hj]) (by simp)] at h1
    simp only [A, Pi.single_eq_same, mul_sub, Finset.sum_sub_distrib] at h1
    rw [gi, gi]; linarith
  · have h1 := yK (-(J ρ - J ρ')) ⟨Finsupp.single ρ' 1, fun _ => 0, by simp⟩
    rw [map_neg, yJ] at h1; linarith
  · have h1 := yJ ρ0
    linarith

/-- the outcome as a measure on the simplex -/
noncomputable def ν (E : Env ι Ω S mS) (π : E.Prof) : Measure (stdSimplex ℝ Ω) :=
  (E.out π).comap Subtype.val

lemma ν_int (π : E.Prof) (g : (Ω → ℝ) → ℝ) :
    ∫ μ, g μ.1 ∂(ν E π) = ∫ μ, g μ ∂(E.out π) := by
  unfold ν
  rw [integral_subtype_comap (isClosed_stdSimplex ℝ Ω).measurableSet g,
    Measure.restrict_eq_self_of_ae_mem (out_mem E π)]

lemma ν_prob (π : E.Prof) : IsProbabilityMeasure (ν E π) := by
  have := out_prob E π
  constructor
  unfold ν
  rw [comap_subtype_coe_apply (isClosed_stdSimplex ℝ Ω).measurableSet, image_univ,
    Subtype.range_coe]
  exact (prob_compl_eq_zero_iff (isClosed_stdSimplex ℝ Ω).measurableSet).1 (out_mem E π)

instance : CompactSpace (stdSimplex ℝ Ω) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ Ω)

/-- integral as a continuous linear functional -/
noncomputable def I (E : Env ι Ω S mS) (i : ι) (π : E.Prof) :
    (ι → C(stdSimplex ℝ Ω, ℝ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ μ, f i μ ∂(ν E π)
      map_add' := fun f g => by
        have := ν_prob (E := E) π
        exact integral_add ((f i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((g i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_const_mul c _ } 1 fun f => by
    have := ν_prob (E := E) π
    have h := norm_integral_le_of_norm_le_const (μ := ν E π) (C := ‖f‖) (f := fun μ => f i μ)
      (ae_of_all _ fun μ => ((f i).norm_coe_le_norm μ).trans (norm_le_pi_norm f i))
    simpa using h

lemma I_apply (i : ι) (π : E.Prof) (f : ι → C(stdSimplex ℝ Ω, ℝ)) :
    I E i π f = ∫ μ, f i μ ∂(ν E π) := rfl

/-- the condition with limits is necessary in every environment -/
theorem limit_of_regular (h : ∀ V : Micro E, V.Regular → V.Compares) : LimitGainConnected E := by
  classical
  intro π ρ h1 h2
  by_contra hno
  push Not at hno
  -- preferences under which π is an equilibrium and τ is a best outcome
  let Q : Set (ι → C(stdSimplex ℝ Ω, ℝ)) :=
    {f | (∀ i x, I E i (Function.update π i x) f ≤ I E i π f) ∧
      ∀ ρ', ∑ i, I E i ρ' f ≤ ∑ i, I E i ρ f}
  have hQ : ∀ ρ0, E.out ρ0 ≠ E.out ρ → ∃ f ∈ Q, ∑ i, I E i ρ0 f < ∑ i, I E i ρ f := by
    intro ρ0 h0
    obtain ⟨T, ε, hε, hT⟩ := hno ρ0 h0
    obtain ⟨g, g1, g2, g3⟩ := separate π ρ ρ0 T ε hε (by
      rintro ⟨c, b, hcb⟩
      obtain ⟨i, h, hh, hlt⟩ := hT c b
      exact absurd (hcb i h hh) (not_le.2 hlt))
    refine ⟨fun i => ⟨fun μ => g i μ.1, (g i).continuous.comp continuous_subtype_val⟩, ?_⟩
    have e : ∀ i π, I E i π (fun i => ⟨fun μ => g i μ.1,
        (g i).continuous.comp continuous_subtype_val⟩) = ∫ μ, g i μ ∂(E.out π) :=
      fun i π => ν_int π (g i)
    simp only [Q, Set.mem_setOf_eq, e]
    exact ⟨⟨g1, g2⟩, g3⟩
  have : Nonempty Q := ⟨⟨0, by simp [Q]⟩⟩
  let d : ℕ → ι → C(stdSimplex ℝ Ω, ℝ) := fun n => (TopologicalSpace.denseSeq Q n).1
  have dQ : ∀ n, d n ∈ Q := fun n => (TopologicalSpace.denseSeq Q n).2
  let w : ℕ → ℝ := fun n => (1/2) ^ n * (1 + ‖d n‖)⁻¹
  have wp : ∀ n, 0 < w n := fun n => by positivity
  have sm : Summable fun n => w n • d n := by
    refine Summable.of_norm_bounded (g := fun n => (1/2 : ℝ) ^ n) summable_geometric_two fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (wp n).le]
    have h3 : (1 + ‖d n‖)⁻¹ * ‖d n‖ ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]; linarith
    calc w n * ‖d n‖ = (1/2) ^ n * ((1 + ‖d n‖)⁻¹ * ‖d n‖) := by ring
      _ ≤ (1/2) ^ n * 1 := by gcongr
      _ = _ := mul_one _
  let F := ∑' n, w n • d n
  have mp : ∀ y : (ι → C(stdSimplex ℝ Ω, ℝ)) →L[ℝ] ℝ, HasSum (fun n => w n * y (d n)) (y F) :=
    fun y => by simpa using y.hasSum sm.hasSum
  have F1 : ∀ i x, I E i (Function.update π i x) F ≤ I E i π F := fun i x =>
    hasSum_le (fun n => mul_le_mul_of_nonneg_left ((dQ n).1 i x) (wp n).le) (mp _) (mp _)
  have F2 : ∀ ρ', E.out ρ' ≠ E.out ρ → ∑ i, I E i ρ' F < ∑ i, I E i ρ F := by
    intro ρ' hne
    obtain ⟨f, fQ, hf⟩ := hQ ρ' hne
    have hs : ∀ (π' : E.Prof) (f : ι → C(stdSimplex ℝ Ω, ℝ)),
        (∑ i, I E i π') f = ∑ i, I E i π' f := fun π' f => by
      rw [ContinuousLinearMap.sum_apply]
    have op : IsOpen {q : Q | (∑ i, I E i ρ') q.1 < (∑ i, I E i ρ) q.1} :=
      isOpen_lt ((∑ i, I E i ρ').continuous.comp continuous_subtype_val)
        ((∑ i, I E i ρ).continuous.comp continuous_subtype_val)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Q).exists_mem_open op
      ⟨⟨f, fQ⟩, by simp only [Set.mem_setOf_eq, hs]; exact hf⟩
    have a1 := mp (∑ i, I E i ρ')
    have a2 := mp (∑ i, I E i ρ)
    have hn' : (∑ i, I E i ρ') (d n) < (∑ i, I E i ρ) (d n) := hn
    have hle : ∀ m, w m * (∑ i, I E i ρ') (d m) ≤ w m * (∑ i, I E i ρ) (d m) := fun m =>
      mul_le_mul_of_nonneg_left (by rw [hs, hs]; exact (dQ m).2 ρ') (wp m).le
    have hlt := hasSum_lt hle (mul_lt_mul_of_pos_left hn' (wp n)) a1 a2
    rwa [hs, hs] at hlt
  choose g hg using fun i => extend (F i)
  have e : ∀ i π, ∫ μ, g i μ ∂(E.out π) = I E i π F := fun i π => by
    rw [← ν_int, I_apply]; exact integral_congr_ae (ae_of_all _ fun μ => hg i μ)
  refine h (reporter E g) (reporter_regular g) π ρ (fun i x => ?_) (fun ρ' hne => ?_) ⟨h1, h2⟩
  · rw [reporter_v, reporter_v, e, e]; exact F1 i x
  · simp only [reporter_v, e]; exact F2 ρ' hne

/-- **Any signal sets.** The condition with limits holds if and only if the comparison holds for all
regular preferences that come from a receiver. -/
theorem limit_iff : LimitGainConnected E ↔ ∀ V : Micro E, V.Regular → V.Compares :=
  ⟨fun h V hV => h.compares V hV, limit_of_regular⟩

/-- It is necessary for the comparison to hold for all preferences that come from a receiver. -/
theorem limit_necessary (h : ∀ V : Micro E, V.Compares) : LimitGainConnected E :=
  limit_of_regular fun V _ => h V

theorem BlackwellConnected.gainConnected (h : BlackwellConnected E) : GainConnected E := by
  intro π ρ h1 h2
  refine ⟨{π}, fun _ => 1, by simp, fun ρ' he => ?_, fun i => ?_⟩
  · rw [Finset.mem_singleton.1 he]; exact h2.symm
  · obtain ⟨x, hx⟩ := h ρ i π fun φ a b => (out_null E π i φ a b).trans (h1 φ a b)
    exact ⟨{x}, fun _ => 1, by simp [hx, add_comm]⟩

/-- exact mixtures imply limits, and so does Blackwell-connectedness -/
theorem GainConnected.limit (h : GainConnected E) : LimitGainConnected E :=
  limit_of_regular fun V _ => h.compares V
theorem BlackwellConnected.limit (h : BlackwellConnected E) : LimitGainConnected E :=
  h.gainConnected.limit

end main
/-! ## The condition is strictly weaker

State: two fair bits x, y. A number u in {0,1,2,3}, uniform and independent, says which bits a
signal shows. Signals: 0 shows nothing; every other one shows u, and 1 shows x if u < 3; 2 shows y if u > 0; 3 shows x if u < 2
and y otherwise; 4, 5, 6 are the unions 1∪2, 1∪3, 2∪3. The first sender has all seven signals, the
second has all but 3. -/
namespace Ex

abbrev O := Bool × Bool
abbrev T := Bool × Bool × Fin 4

def lx : Fin 7 → ℕ := ![0, 2, 0, 1, 2, 2, 1]
def ly : Fin 7 → ℕ := ![0, 0, 2, 1, 2, 1, 2]
/-- the bit x, y is shown -/
def kx (k : Fin 7) (u : Fin 4) : Bool := (lx k == 1 && u.val < 2) || (lx k == 2 && u.val < 3)
def ky (k : Fin 7) (u : Fin 4) : Bool := (ly k == 1 && 2 ≤ u.val) || (ly k == 2 && 1 ≤ u.val)
abbrev C := Option (Fin 4) × Option Bool × Option Bool
def obs (k : Fin 7) (s : T) : C :=
  (if k = 0 then none else some s.2.2, if kx k s.2.2 then some s.1 else none, if ky k s.2.2 then some s.2.1 else none)
/-- the union of two signals is again one of the seven -/
def J (a b : Fin 7) : Fin 7 :=
  match max (lx a) (lx b), max (ly a) (ly b) with
  | 0, 0 => 0
  | 2, 0 => 1
  | 0, 2 => 2
  | 1, 1 => 3
  | 2, 2 => 4
  | 2, 1 => 5
  | _, _ => 6

lemma J_of_pair : ∀ a b s, obs (J a b) s =
    ((obs a s).1.or (obs b s).1, (obs a s).2.1.or (obs b s).2.1, (obs a s).2.2.or (obs b s).2.2) := by decide +kernel
lemma J_left : ∀ a b s s', obs (J a b) s = obs (J a b) s' → obs a s = obs a s' := by
  decide +kernel
lemma J_right : ∀ a b s s', obs (J a b) s = obs (J a b) s' → obs b s = obs b s' := by
  decide +kernel

def hQ : Option Bool → Bool → ℚ
  | none, _ => 1/2
  | some a, x => if a = x then 1 else 0
def qQ (c : C) (w : O) : ℚ := hQ c.2.1 w.1 * hQ c.2.2 w.2
/-- the posterior after observing `c` -/
noncomputable def q (c : C) (w : O) : ℝ := (qQ c w : ℝ)

lemma fiber0 : ∀ k s0 w, ∑ s with obs k s = obs k s0,
    (qQ (obs k s0) w - if w = (s.1, s.2.1) then 1 else 0) = 0 := by
  decide +kernel
lemma fiber (k : Fin 7) (c : C) (w : O) :
    ∑ s with obs k s = c, (qQ c w - if w = (s.1, s.2.1) then 1 else 0) = 0 := by
  by_cases h : ∃ s0, obs k s0 = c
  · obtain ⟨s0, rfl⟩ := h; exact fiber0 k s0 w
  · push Not at h
    rw [Finset.filter_false_of_mem fun s _ => h s, Finset.sum_empty]

noncomputable def P : Measure T := (16 : ENNReal)⁻¹ • Measure.count

instance P_prob : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.smul_apply, Measure.count_apply MeasurableSet.univ]
  simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma P_int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : T → F) :
    ∫ s, f s ∂P = (1/16 : ℝ) • ∑ s, f s := by
  rw [P, integral_smul_measure, integral_count]
  norm_num

abbrev Sg (i : Bool) := {k : Fin 7 // ¬ (i = true ∧ k = 3)}

/-- the environment -/
noncomputable abbrev E : Env Bool O T inferInstance where
  P := P
  prob := P_prob
  ω s := (s.1, s.2.1)
  ω_meas := measurable_of_finite _
  Sig := Sg
  sig _ k := MeasurableSpace.comap (obs k.1) ⊤
  sig_le _ k := by
    rintro _ ⟨t, -, rfl⟩; exact (Set.toFinite _).measurableSet
  null _ := ⟨0, by simp⟩
  null_eq _ := by
    have : obs 0 = fun _ => (none, none, none) := by funext s; revert s; decide
    simp only [this]; exact MeasurableSpace.comap_const _

lemma comap_le {a b : Fin 7} (h : ∀ s s', obs a s = obs a s' → obs b s = obs b s') :
    MeasurableSpace.comap (obs b) ⊤ ≤ MeasurableSpace.comap (obs a) ⊤ := by
  rintro _ ⟨t, -, rfl⟩
  refine ⟨obs a '' (obs b ⁻¹' t), trivial, ?_⟩
  ext s; constructor
  · rintro ⟨s', h1, h2⟩
    rw [Set.mem_preimage, ← h s' s h2]; exact h1
  · exact fun hs => ⟨s, hs, rfl⟩

lemma pair_meas {X A : Type} [Countable A] {m : MeasurableSpace X} {f g : X → A}
    (hf : Measurable[m, ⊤] f) (hg : Measurable[m, ⊤] g) (F : A → A → A) :
    Measurable[m, ⊤] fun s => F (f s) (g s) := by
  intro t _
  have : (fun s => F (f s) (g s)) ⁻¹' t = ⋃ c : A, ⋃ d : A, ⋃ _ : F c d ∈ t,
      f ⁻¹' {c} ∩ g ⁻¹' {d} := by
    ext s; simp
  rw [this]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
    (hf trivial).inter (hg trivial)

def kind (π : E.Prof) : Fin 7 := J (π false).1 (π true).1

lemma info_eq (π : E.Prof) : E.info π = MeasurableSpace.comap (obs (kind π)) ⊤ := by
  have e : E.info π = MeasurableSpace.comap (obs (π false).1) ⊤ ⊔
      MeasurableSpace.comap (obs (π true).1) ⊤ := by
    unfold Env.info; rw [iSup_bool_eq, sup_comm]
  rw [e]
  refine le_antisymm (sup_le (comap_le (J_left _ _)) (comap_le (J_right _ _))) ?_
  rintro _ ⟨t, -, rfl⟩
  have m1 : @Measurable T _ (MeasurableSpace.comap (obs (π false).1) ⊤ ⊔
      MeasurableSpace.comap (obs (π true).1) ⊤) ⊤ (obs (π false).1) :=
    fun t ht => le_sup_left (α := MeasurableSpace T) _ ⟨t, ht, rfl⟩
  have m2 : @Measurable T _ (MeasurableSpace.comap (obs (π false).1) ⊤ ⊔
      MeasurableSpace.comap (obs (π true).1) ⊤) ⊤ (obs (π true).1) :=
    fun t ht => le_sup_right (α := MeasurableSpace T) _ ⟨t, ht, rfl⟩
  have h := pair_meas m1 m2 fun c d : C => (c.1.or d.1, c.2.1.or d.2.1, c.2.2.or d.2.2)
  have e2 : obs (kind π) = fun s => ((obs (π false).1 s).1.or (obs (π true).1 s).1,
      (obs (π false).1 s).2.1.or (obs (π true).1 s).2.1,
      (obs (π false).1 s).2.2.or (obs (π true).1 s).2.2) := funext fun s => J_of_pair _ _ s
  rw [e2]; exact h trivial

lemma post_eq (k : Fin 7) : (fun s => q (obs k s)) =ᵐ[P]
    condExp (MeasurableSpace.comap (obs k) ⊤) P
      (fun s : T => (Pi.single (s.1, s.2.1) 1 : O → ℝ)) := by
  have hle : MeasurableSpace.comap (obs k) ⊤ ≤ (inferInstance : MeasurableSpace T) := by
    rintro _ ⟨t, -, rfl⟩; exact (Set.toFinite _).measurableSet
  refine ae_eq_condExp_of_forall_setIntegral_eq hle Integrable.of_finite ?_ ?_ ?_
  · intro s _ _; exact Integrable.of_finite.integrableOn
  · rintro _ ⟨t, -, rfl⟩ -
    have ht : MeasurableSet (obs k ⁻¹' t) := (Set.toFinite _).measurableSet
    rw [← integral_indicator ht, ← integral_indicator ht, P_int, P_int]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_fiberwise _ (obs k)]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ t
    · funext w
      have h : ((∑ s with obs k s = c, (qQ c w - if w = (s.1, s.2.1) then 1 else 0) : ℚ) : ℝ)
          = 0 := by rw [fiber]; simp
      rw [Rat.cast_sum] at h
      rw [Finset.sum_apply, Pi.zero_apply, ← h]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs := (Finset.mem_filter.1 hs).2
      have hm : s ∈ obs k ⁻¹' t := by rw [Set.mem_preimage, hs]; exact hc
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      simp only [Pi.sub_apply, hs, q, Pi.single_apply]
      split_ifs <;> simp
    · refine Finset.sum_eq_zero fun s hs => ?_
      have hs := (Finset.mem_filter.1 hs).2
      have hm : s ∉ obs k ⁻¹' t := by rw [Set.mem_preimage, hs]; exact hc
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, sub_zero]
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    have h1 : Measurable[MeasurableSpace.comap (obs k) ⊤, ⊤] (obs k) := comap_measurable _
    have h2 : Measurable[⊤] q := measurable_from_top
    exact (h2.comp h1).stronglyMeasurable

lemma qo_meas (k : Fin 7) : Measurable fun s => q (obs k s) := measurable_of_finite _
noncomputable def law (k : Fin 7) : Measure (O → ℝ) := P.map fun s => q (obs k s)

lemma out_eq (π : E.Prof) : E.out π = law (kind π) := by
  unfold Env.out Env.post law; rw [info_eq]; exact (Measure.map_congr (post_eq _)).symm

lemma law_int (k : Fin 7) {f : (O → ℝ) → ℝ} (hf : Continuous f) :
    ∫ μ, f μ ∂(law k) = (1/16 : ℝ) * ∑ s, f (q (obs k s)) := by
  unfold law
  rw [integral_map (qo_meas k).aemeasurable hf.measurable.aestronglyMeasurable, P_int, smul_eq_mul]

lemma law_prob (k : Fin 7) : IsProbabilityMeasure (law k) :=
  (Measure.isProbabilityMeasure_map_iff (qo_meas k).aemeasurable).2 P_prob

/-! ### two test functions -/
noncomputable def gx (μ : O → ℝ) : ℝ := (μ (true, true) + μ (true, false) - 1/2) ^ 2
noncomputable def gy (μ : O → ℝ) : ℝ := (μ (true, true) + μ (false, true) - 1/2) ^ 2
def gxQ (μ : O → ℚ) : ℚ := (μ (true, true) + μ (true, false) - 1/2) ^ 2
def gyQ (μ : O → ℚ) : ℚ := (μ (true, true) + μ (false, true) - 1/2) ^ 2
lemma gx_cont : Continuous gx := by unfold gx; fun_prop
lemma gy_cont : Continuous gy := by unfold gy; fun_prop
lemma sq_conv (l : (O → ℝ) →ₗ[ℝ] ℝ) : ConvexOn ℝ univ fun μ => (l μ - 1/2) ^ 2 := by
  have h := ((even_two.convexOn_pow (𝕜 := ℝ)).translate_left (-(1/2))).comp_linearMap l
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using h
def pr (w : O) : (O → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj w
lemma gx_conv : ConvexOn ℝ univ gx := by
  have h := sq_conv (pr (true, true) + pr (true, false))
  have e : gx = fun μ => ((pr (true, true) + pr (true, false) :
    (O → ℝ) →ₗ[ℝ] ℝ) μ - 1/2) ^ 2 := by funext μ; simp [gx, pr]
  rw [e]; exact h
lemma gy_conv : ConvexOn ℝ univ gy := by
  have h := sq_conv (pr (true, true) + pr (false, true))
  have e : gy = fun μ => ((pr (true, true) + pr (false, true) :
    (O → ℝ) →ₗ[ℝ] ℝ) μ - 1/2) ^ 2 := by funext μ; simp [gy, pr]
  rw [e]; exact h

lemma tx : ∀ a b, lx a < lx b → ∑ s, gxQ (qQ (obs a s)) < ∑ s, gxQ (qQ (obs b s)) := by
  decide +kernel
lemma ty : ∀ a b, ly a < ly b → ∑ s, gyQ (qQ (obs a s)) < ∑ s, gyQ (qQ (obs b s)) := by
  decide +kernel

lemma le_of_moreInf {a b : Fin 7} (h : MoreInf (law a) (law b)) : lx b ≤ lx a ∧ ly b ≤ ly a := by
  constructor
  · by_contra hc; push Not at hc
    have h1 := h gx gx_conv gx_cont
    rw [law_int _ gx_cont, law_int _ gx_cont] at h1
    have h2 : ((∑ s, gxQ (qQ (obs a s)) : ℚ) : ℝ) < ((∑ s, gxQ (qQ (obs b s)) : ℚ) : ℝ) := by
      exact_mod_cast tx a b hc
    have e : ∀ k, ((∑ s, gxQ (qQ (obs k s)) : ℚ) : ℝ) = ∑ s, gx (q (obs k s)) := fun k => by
      rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun s _ => by simp [gxQ, gx, q]
    rw [e, e] at h2; linarith
  · by_contra hc; push Not at hc
    have h1 := h gy gy_conv gy_cont
    rw [law_int _ gy_cont, law_int _ gy_cont] at h1
    have h2 : ((∑ s, gyQ (qQ (obs a s)) : ℚ) : ℝ) < ((∑ s, gyQ (qQ (obs b s)) : ℚ) : ℝ) := by
      exact_mod_cast ty a b hc
    have e : ∀ k, ((∑ s, gyQ (qQ (obs k s)) : ℚ) : ℝ) = ∑ s, gy (q (obs k s)) := fun k => by
      rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun s _ => by simp [gyQ, gy, q]
    rw [e, e] at h2; linarith

lemma lev_inj : ∀ a b, lx a ≤ lx b → ly a ≤ ly b → lx b ≤ lx a → ly b ≤ ly a → a = b := by decide
lemma law_inj {a b : Fin 7} (h : law a = law b) : a = b := by
  have h1 := le_of_moreInf (a := a) (b := b) (by rw [h]; exact fun _ _ _ => le_rfl)
  have h2 := le_of_moreInf (a := b) (b := a) (by rw [h]; exact fun _ _ _ => le_rfl)
  exact lev_inj a b h2.1 h2.2 h1.1 h1.2

/-! ### the condition holds -/
lemma J_t1 : ∀ a b t, lx (J a b) ≤ lx t → ly (J a b) ≤ ly t → J t b = t ∧ J a t = t := by
  decide +kernel
lemma J_3 : ∀ a b, lx (J a b) ≤ lx 3 → ly (J a b) ≤ ly 3 → J a b ≠ 3 → a = 0 ∧ b = 0 := by
  decide +kernel

/-- signal 3 less the null signal is 2/3 of the gain from signal 1 and 2/3 of that from signal 2 -/
lemma mix : law 3 + (2/3 + 2/3 : NNReal) • law 0 =
    law 0 + ((2/3 : NNReal) • law 1 + (2/3 : NNReal) • law 2) := by
  have := law_prob
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have I : ∀ k, Integrable f (law k) := fun k => f.integrable _
  rw [integral_add_measure (I _) ((I _).smul_measure_nnreal),
    integral_add_measure (I _) (((I _).smul_measure_nnreal).add_measure
      ((I _).smul_measure_nnreal)),
    integral_add_measure ((I _).smul_measure_nnreal) ((I _).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, law_int _ f.continuous]
  have hq : ∀ u a b, q (some u, a, b) = q (none, a, b) := fun _ _ _ => rfl
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, obs, kx, ky, lx, ly, hq]
  ring

lemma sum_single {i : Bool} (x : Sg i) (r : NNReal) (τ : Sg i → Measure (O → ℝ)) :
    ∑ y, (Pi.single x r : Sg i → NNReal) y • τ y = r • τ x := by
  rw [Finset.sum_eq_single x (fun j _ hj => by simp [hj]) (by simp)]; simp

lemma kind_f (π : E.Prof) (x : E.Sig false) : kind (Function.update π false x) = J x.1 (π true).1 := by
  unfold kind; rw [Function.update_self, Function.update_of_ne (by decide)]
lemma kind_t (π : E.Prof) (x : E.Sig true) : kind (Function.update π true x) = J (π false).1 x.1 := by
  unfold kind; rw [Function.update_self, Function.update_of_ne (by decide)]

theorem gain : GainConnected E := by
  classical
  intro π ρ h1 h2
  have h0 := h1; rw [out_eq, out_eq] at h0
  obtain ⟨g1, g2⟩ := le_of_moreInf h0
  obtain ⟨j1, j2⟩ := J_t1 _ _ _ g1 g2
  refine ⟨{π}, fun _ => 1, by simp, fun ρ' he => ?_, fun i => ?_⟩
  · rw [Finset.mem_singleton.1 he]; exact h2.symm
  rw [Finset.sum_singleton, one_smul]
  have two : ∀ b : Sg i → NNReal, E.out ρ + (∑ x, b x) • E.out π =
      E.out π + ∑ x, b x • E.out (Function.update π i x) →
      ∃ (t : Finset (E.Sig i)) (b : E.Sig i → NNReal), E.out ρ + (∑ x ∈ t, b x) • E.out π =
        E.out π + ∑ x ∈ t, b x • E.out (Function.update π i x) := fun b hb =>
    ⟨(Finset.univ : Finset (Sg i)), b, hb⟩
  suffices ∃ b : Sg i → NNReal, E.out ρ + (∑ x, b x) • E.out π =
      E.out π + ∑ x, b x • E.out (Function.update π i x) by
    obtain ⟨b, hb⟩ := this; exact two b hb
  have one : ∀ x : Sg i, E.out (Function.update π i x) = E.out ρ → ∃ b : Sg i → NNReal,
      E.out ρ + (∑ x, b x) • E.out π = E.out π + ∑ x, b x • E.out (Function.update π i x) := by
    intro x hx
    refine ⟨Pi.single x 1, ?_⟩
    rw [sum_single x 1 fun y => E.out (Function.update π i y), hx, Finset.sum_pi_single']
    simp [add_comm]
  cases i with
  | false => exact one ⟨kind ρ, by simp⟩ (by rw [out_eq, out_eq, kind_f, j1])
  | true =>
    by_cases h3 : kind ρ = 3
    · rw [h3] at g1 g2
      have hne : kind π ≠ 3 := fun h => h2 (by rw [out_eq, out_eq, h, h3])
      obtain ⟨a0, b0⟩ := J_3 _ _ g1 g2 hne
      refine ⟨Pi.single (⟨1, by decide⟩ : Sg true) (2/3) +
        Pi.single (⟨2, by decide⟩ : Sg true) (2/3), ?_⟩
      have k0 : kind π = 0 := by unfold kind; rw [a0, b0]; decide
      have k1 : kind (Function.update π true (⟨1, by decide⟩ : Sg true)) = 1 := by
        rw [kind_t, a0]; decide
      have k2 : kind (Function.update π true (⟨2, by decide⟩ : Sg true)) = 2 := by
        rw [kind_t, a0]; decide
      have s1 := sum_single (⟨1, by decide⟩ : Sg true) (2/3)
        fun y => E.out (Function.update π true y)
      have s2 := sum_single (⟨2, by decide⟩ : Sg true) (2/3)
        fun y => E.out (Function.update π true y)
      have m := mix
      simp only [Pi.add_apply, add_smul _ _ (E.out _), Finset.sum_add_distrib]
      refine Eq.trans ?_ (m.trans ?_)
      · rw [out_eq ρ, out_eq π, h3, k0]
        congr 1
        rw [add_smul, Finset.sum_pi_single', Finset.sum_pi_single']; simp
      · rw [out_eq π, k0]
        congr 1
        rw [out_eq, k1] at s1
        rw [out_eq, k2] at s2
        exact (congrArg₂ (· + ·) s1 s2).symm
    · exact one ⟨kind ρ, by simp [h3]⟩ (by rw [out_eq, out_eq, kind_t, j2])

/-! ### the environment is not Blackwell-connected, and signal 3 can be collusive -/
def r3 : E.Prof := fun i => match i with
  | false => (⟨3, by decide⟩ : Sg false)
  | true => (⟨0, by decide⟩ : Sg true)
def r0 : E.Prof := fun _ => (⟨0, by simp⟩ : Sg _)

lemma J_no : ∀ x, J 0 x = 3 → x = 3 := by decide

lemma no_signal (x : E.Sig true) : E.out (Function.update r0 true x) ≠ E.out r3 := by
  intro h
  rw [out_eq, out_eq] at h
  have h := law_inj h
  have k3 : kind r3 = 3 := by decide
  rw [kind_t r0 x, k3] at h
  exact x.2 ⟨rfl, J_no _ h⟩

lemma more_3 : MoreInf (E.out r3) (E.out (Function.update r0 true (E.null true))) := by
  have h := out_null E r3 false
  have e : kind (Function.update r3 false (E.null false)) =
      kind (Function.update r0 true (E.null true)) := by
    rw [kind_f r3, kind_t r0]; decide
  rwa [out_eq (Function.update r3 false _), e, ← out_eq] at h

theorem not_blackwell : ¬ BlackwellConnected E := by
  intro h
  obtain ⟨x, hx⟩ := h r3 true r0 more_3
  exact no_signal x hx

/-- a utility that is largest when exactly one bit is known -/
noncomputable def peak (μ : O → ℝ) : ℝ := (1 + ((∑ w, μ w ^ 2) - 1/2) ^ 2)⁻¹
lemma peak_cont : Continuous peak := by
  have h1 : Continuous fun μ : O → ℝ => 1 + ((∑ w, μ w ^ 2) - 1/2) ^ 2 := by fun_prop
  have h2 : ∀ μ : O → ℝ, 1 + ((∑ w, μ w ^ 2) - 1/2) ^ 2 ≠ 0 := fun μ => by positivity
  exact h1.inv₀ h2
noncomputable def oneB : (O → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup peak peak_cont 1 fun μ => by
    unfold peak
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((∑ w, μ w ^ 2) - 1/2)])

lemma peak_val : ∀ k : Fin 7, k ≠ 3 → ∑ s, peak (q (obs k s)) < ∑ s, peak (q (obs 3 s)) := by
  intro k hk
  fin_cases k <;> first
    | exact absurd rfl hk
    | (simp [Fintype.sum_prod_type, Fin.sum_univ_four, obs, kx, ky, lx, ly, peak, q, qQ, hQ]
       norm_num)

theorem collusive_3 : ∃ V : Micro E, V.Regular ∧ V.Collusive r3 := by
  refine ⟨reporter E fun _ => oneB, reporter_regular _, fun ρ' hne => ?_⟩
  simp only [reporter_v]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have k3 : kind r3 = 3 := by decide
  have hk : kind ρ' ≠ 3 := fun h => hne (by rw [out_eq, out_eq, h, k3])
  rw [out_eq, out_eq, k3, law_int _ oneB.continuous, law_int _ oneB.continuous]
  have := peak_val _ hk
  change 1/16 * ∑ s, peak _ < 1/16 * ∑ s, peak _
  linarith
end Ex

/-- The new condition is strictly weaker than Blackwell-connectedness, and not only because some
outcome can never be a unique optimum: at the place where Blackwell-connectedness fails, the
outcome out of reach is the unique collusive outcome for some regular preferences. -/
theorem strictly_weaker : ∃ E : Env Bool (Bool × Bool) (Bool × Bool × Fin 4) inferInstance,
    GainConnected E ∧ LimitGainConnected E ∧ ¬ BlackwellConnected E ∧ ∃ (ρ π : E.Prof) (i : Bool),
      MoreInf (E.out ρ) (E.out (Function.update π i (E.null i))) ∧
      (∀ x, E.out (Function.update π i x) ≠ E.out ρ) ∧
      ∃ V : Micro E, V.Regular ∧ V.Collusive ρ :=
  ⟨Ex.E, Ex.gain, Ex.gain.limit, Ex.not_blackwell, Ex.r3, Ex.r0, true, Ex.more_3, Ex.no_signal, Ex.collusive_3⟩

end Persuasion

#print axioms Persuasion.GainConnected.compares
#print axioms Persuasion.limit_iff
#print axioms Persuasion.limit_necessary
#print axioms Persuasion.BlackwellConnected.limit
#print axioms Persuasion.strictly_weaker
