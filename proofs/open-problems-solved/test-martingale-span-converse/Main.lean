import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.ConditionalExpectation

import Mathlib.Algebra.Polynomial.Roots

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

noncomputable section
namespace TestMartingale
variable {X : Type*} [MeasurableSpace X]

/-- The law of an infinite sequence of independent observations, each with law `P`. -/
def iid (P : Measure X) [IsProbabilityMeasure P] : Measure (ℕ → X) :=
  Measure.infinitePi fun _ => P

instance (P : Measure X) [IsProbabilityMeasure P] : IsProbabilityMeasure (iid P) := by
  unfold iid; infer_instance

/-- The first `t` observations. -/
def firstObs (t : ℕ) (ω : ℕ → X) : Fin t → X := fun i => ω i

lemma measurable_firstObs (t : ℕ) : Measurable (firstObs (X := X) t) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The data filtration: at time `t` the first `t` observations are known. -/
def dataFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) where
  seq t := MeasurableSpace.comap (firstObs t) MeasurableSpace.pi
  mono' s t h := by
    have : firstObs (X := X) s = (fun z : Fin t → X => fun i : Fin s => z (Fin.castLE h i)) ∘
        firstObs t := rfl
    simp only
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun _ => measurable_pi_apply _).comap_le
  le' t := (measurable_firstObs t).comap_le

/-- A test martingale for the null family `Pmar` in the data filtration: non-negative, starting
at 1, and a martingale under every law of the null family. -/
structure IsTestMartingale (M : ℕ → (ℕ → X) → ℝ) (Pmar : Set (ProbabilityMeasure X)) : Prop where
  nonneg : ∀ t ω, 0 ≤ M t ω
  init : ∀ ω, M 0 ω = 1
  mart : ∀ P ∈ Pmar, Martingale M dataFiltration (iid (P : Measure X))

/-- Power one against `Qmar`: the mean of `log M` goes to infinity under every alternative. -/
def HasPowerOne (M : ℕ → (ℕ → X) → ℝ) (Qmar : Set (ProbabilityMeasure X)) : Prop :=
  ∀ Q ∈ Qmar, Tendsto (fun t => ∫ ω, Real.log (M t ω) ∂(iid (Q : Measure X))) atTop atTop

/-- A probability measure as a member of the vector space of signed measures. -/
def signed (P : ProbabilityMeasure X) : SignedMeasure X := (P : Measure X).toSignedMeasure

/-- The linear span of the null family. -/
def spanNull (Pmar : Set (ProbabilityMeasure X)) : Submodule ℝ (SignedMeasure X) :=
  Submodule.span ℝ (signed '' Pmar)

/-! ## The converse holds when the alternative is dominated by the null laws -/

lemma map_firstObs (P : Measure X) [IsProbabilityMeasure P] (t : ℕ) :
    (iid P).map (firstObs t) = Measure.pi fun _ : Fin t => P := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_firstObs t) (MeasurableSet.univ_pi hs)]
  let s' : ℕ → Set X := fun i => if h : i < t then s ⟨i, h⟩ else Set.univ
  have hs' : ∀ i, MeasurableSet (s' i) := fun i => by
    by_cases h : i < t
    · simp [s', h, hs]
    · simp [s', h]
  have h1 : firstObs t ⁻¹' Set.univ.pi s = Set.pi (range t : Set ℕ) s' := by
    ext ω
    simp only [firstObs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, coe_range,
      Set.mem_Iio]
    constructor
    · intro h i hi; simpa [s', hi] using h ⟨i, hi⟩
    · intro h i; simpa [s', i.2] using h i i.2
  rw [h1, iid, Measure.infinitePi_pi _ (fun i _ => hs' i), prod_range]
  exact prod_congr rfl fun i _ => by simp [s', i.2]

/-- The next observation together with the first `t`. -/
def nextAndPast (t : ℕ) (ω : ℕ → X) : X × (Fin t → X) := (ω t, firstObs t ω)

lemma map_nextAndPast (P : Measure X) [IsProbabilityMeasure P] (t : ℕ) :
    (iid P).map (nextAndPast t) = P.prod (Measure.pi fun _ : Fin t => P) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => P) (Fin.last t)).map_eq
  have h2 : nextAndPast (X := X) t =
      (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last t)) ∘ firstObs (t + 1) := by
    funext ω
    simp [nextAndPast, firstObs, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
    rfl
  rw [h2, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_firstObs _), map_firstObs, h]

lemma measurable_nextAndPast (t : ℕ) : Measurable (nextAndPast (X := X) t) :=
  (measurable_pi_apply t).prodMk (measurable_firstObs t)

/-- Products of dominated laws are dominated. -/
lemma pi_ac {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Q ≪ P)
    (t : ℕ) : (Measure.pi fun _ : Fin t => Q) ≪ Measure.pi fun _ : Fin t => P := by
  induction t with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ t ih =>
    have hP := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => P) (Fin.last t)).symm.map_eq
    have hQ := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => Q) (Fin.last t)).symm.map_eq
    rw [← hP, ← hQ]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

/-- What a martingale means one step ahead: for almost every past the next value has the mean of
the present one. -/
lemma one_step {P : Measure X} [IsProbabilityMeasure P] {M : ℕ → (ℕ → X) → ℝ}
    (hM : Martingale M dataFiltration (iid P)) (h0 : ∀ t ω, 0 ≤ M t ω) (t : ℕ)
    {g : X × (Fin t → X) → ℝ} (hg : Measurable g) (hgM : ∀ ω, M (t + 1) ω = g (nextAndPast t ω))
    {h : (Fin t → X) → ℝ} (hh : Measurable h) (hhM : ∀ ω, M t ω = h (firstObs t ω)) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin t => P),
      ∫⁻ x, ENNReal.ofReal (g (x, z)) ∂P = ENNReal.ofReal (h z) := by
  have hG : Measurable fun p : X × (Fin t → X) => ENNReal.ofReal (g p) := hg.ennreal_ofReal
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hG.lintegral_prod_left')
    hh.ennreal_ofReal fun B hB _ => ?_
  have hB' : MeasurableSet[dataFiltration t] (firstObs (X := X) t ⁻¹' B) := ⟨B, hB, rfl⟩
  have hB'' := (dataFiltration.le t) _ hB'
  have key := hM.setIntegral_eq (Nat.le_succ t) hB'
  have h1 : ∫⁻ ω in firstObs t ⁻¹' B, ENNReal.ofReal (M (t + 1) ω) ∂(iid P) =
      ∫⁻ z in B, ∫⁻ x, ENNReal.ofReal (g (x, z)) ∂P ∂(Measure.pi fun _ : Fin t => P) := by
    have e1 : firstObs (X := X) t ⁻¹' B = nextAndPast t ⁻¹' (Set.univ ×ˢ B) := by
      ext ω; simp [nextAndPast]
    simp_rw [hgM]
    rw [e1, ← setLIntegral_map (MeasurableSet.univ.prod hB) hG (measurable_nextAndPast t),
      map_nextAndPast, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm' _ hG]
  have h2 : ∫⁻ ω in firstObs t ⁻¹' B, ENNReal.ofReal (M t ω) ∂(iid P) =
      ∫⁻ z in B, ENNReal.ofReal (h z) ∂(Measure.pi fun _ : Fin t => P) := by
    simp_rw [hhM]
    rw [← setLIntegral_map hB hh.ennreal_ofReal (measurable_firstObs t), map_firstObs]
  rw [← h1, ← h2, ← ofReal_integral_eq_lintegral_ofReal (hM.integrable _).integrableOn
    (Eventually.of_forall (h0 _)), ← ofReal_integral_eq_lintegral_ofReal
    (hM.integrable _).integrableOn (Eventually.of_forall (h0 _)), key]

/-- If `Q` is a linear combination of the `P i` and all of them give `G` the same finite mean,
then so does `Q`. -/
lemma mean_of_combination {n : ℕ} (c : Fin n → ℝ) (P : Fin n → ProbabilityMeasure X)
    (Q : ProbabilityMeasure X) (hQ : signed Q = ∑ i, c i • signed (P i))
    (G : X → ℝ≥0∞) (H : ℝ≥0∞) (hH : H ≠ ∞) (hP : ∀ i, ∫⁻ x, G x ∂(P i : Measure X) = H) :
    ∫⁻ x, G x ∂(Q : Measure X) = H := by
  have hreal : ∀ A, MeasurableSet A → (Q : Measure X).real A = ∑ i, c i * (P i : Measure X).real A := by
    intro A hA
    have h1 : ∀ s : Finset (Fin n), (∑ i ∈ s, c i • signed (P i)) A =
        ∑ i ∈ s, c i * (P i : Measure X).real A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [sum_insert hj, sum_insert hj, ← ih]
        simp [signed, Measure.toSignedMeasure_apply_measurable hA]
    have := congrArg (fun μ : SignedMeasure X => μ A) hQ
    simp only [h1] at this
    simpa [signed, Measure.toSignedMeasure_apply_measurable hA] using this
  have hsum : ∑ i, c i = 1 := by
    have := hreal Set.univ MeasurableSet.univ
    simpa using this.symm
  have hmeas : (Q : Measure X) + ∑ i, ENNReal.ofReal (-c i) • (P i : Measure X) =
      ∑ i, ENNReal.ofReal (c i) • (P i : Measure X) := by
    ext A hA
    simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    have hf : ∀ (a : Fin n → ℝ), ∑ i, ENNReal.ofReal (a i) * (P i : Measure X) A =
        ENNReal.ofReal (∑ i, max (a i) 0 * (P i : Measure X).real A) := by
      intro a
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (le_max_right _ _), ofReal_measureReal]
      congr 1
      rcases le_total (a i) 0 with h | h
      · simp [h]
      · simp [h]
    rw [hf, hf, ← ofReal_measureReal (μ := (Q : Measure X)) (s := A),
      ← ENNReal.ofReal_add measureReal_nonneg (sum_nonneg fun i _ => by positivity),
      hreal A hA, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1
    rcases le_total (c i) 0 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
  have h1 := congrArg (fun μ : Measure X => ∫⁻ x, G x ∂μ) hmeas
  simp only [lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure, hP,
    smul_eq_mul] at h1
  rw [← sum_mul, ← sum_mul] at h1
  have h2 : ∑ i, ENNReal.ofReal (c i) = 1 + ∑ i, ENNReal.ofReal (-c i) := by
    have hf : ∀ a : Fin n → ℝ, ∑ i, ENNReal.ofReal (a i) = ENNReal.ofReal (∑ i, max (a i) 0) := by
      intro a
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (a i) 0 with h | h
      · simp [h]
      · simp [h]
    rw [hf, hf, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sum_nonneg fun i _ => le_max_right _ _), ← hsum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (c i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [h2, add_mul, one_mul] at h1
  refine (ENNReal.add_left_inj ?_).1 h1
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top) hH

/-- **The converse, with a condition.** If the alternative `Q` is a linear combination of null
laws each of which dominates it, then every test martingale for these null laws has mean 1 under
`Q` at every time, and the mean of its logarithm never exceeds 1 (with `log 0 = 0`, as in Lean;
with `log 0 = -∞` it is smaller still). So it cannot have power one. -/
theorem no_growth {n : ℕ} (c : Fin n → ℝ) (P : Fin n → ProbabilityMeasure X)
    (Q : ProbabilityMeasure X) (hQ : signed Q = ∑ i, c i • signed (P i))
    (hac : ∀ i, (Q : Measure X) ≪ (P i : Measure X)) {M : ℕ → (ℕ → X) → ℝ}
    (h0 : ∀ t ω, 0 ≤ M t ω) (h1 : ∀ ω, M 0 ω = 1)
    (hM : ∀ i, Martingale M dataFiltration (iid (P i : Measure X))) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (M t ω) ∂(iid (Q : Measure X)) = 1 ∧
      ∫ ω, Real.log (M t ω) ∂(iid (Q : Measure X)) ≤ 1 := by
  have hn : Nonempty (Fin n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := congrArg (fun μ : SignedMeasure X => μ Set.univ) hQ
    simp [signed, Measure.toSignedMeasure_apply_measurable] at this
  obtain ⟨i0⟩ := hn
  have hfac : ∀ s, ∃ h : (Fin s → X) → ℝ, Measurable h ∧ ∀ ω, M s ω = h (firstObs s ω) := by
    intro s
    obtain ⟨h, hh, he⟩ := ((hM i0).stronglyAdapted s).measurable.exists_eq_measurable_comp
    exact ⟨h, hh, fun ω => congrFun he ω⟩
  have hmeasM : ∀ s, Measurable (M s) := fun s => by
    obtain ⟨h, hh, he⟩ := hfac s
    rw [show M s = h ∘ firstObs s from funext he]; exact hh.comp (measurable_firstObs s)
  have hmean : ∀ s, ∫⁻ ω, ENNReal.ofReal (M s ω) ∂(iid (Q : Measure X)) = 1 := by
    intro s
    induction s with
    | zero => simp [h1]
    | succ s ih =>
      obtain ⟨h, hh, he⟩ := hfac s
      obtain ⟨g', hg', he'⟩ := hfac (s + 1)
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => X) (Fin.last s)
      have hpair : ∀ ω : ℕ → X, firstObs (s + 1) ω = e.symm (nextAndPast s ω) := fun ω => by
        rw [MeasurableEquiv.eq_symm_apply]
        simp [e, nextAndPast, firstObs, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
          Fin.removeNth]
        rfl
      have hg : Measurable (g' ∘ e.symm) := hg'.comp e.symm.measurable
      have hgM : ∀ ω, M (s + 1) ω = (g' ∘ e.symm) (nextAndPast s ω) := fun ω => by
        rw [he', hpair]; rfl
      have hall : ∀ᵐ z ∂(Measure.pi fun _ : Fin s => (Q : Measure X)), ∀ i,
          ∫⁻ x, ENNReal.ofReal ((g' ∘ e.symm) (x, z)) ∂(P i : Measure X) = ENNReal.ofReal (h z) :=
        ae_all_iff.2 fun i => (pi_ac (hac i) s).ae_le (one_step (hM i) h0 s hg hgM hh he)
      have hG : Measurable fun p : X × (Fin s → X) => ENNReal.ofReal ((g' ∘ e.symm) p) :=
        hg.ennreal_ofReal
      calc ∫⁻ ω, ENNReal.ofReal (M (s + 1) ω) ∂(iid (Q : Measure X))
          = ∫⁻ z, ∫⁻ x, ENNReal.ofReal ((g' ∘ e.symm) (x, z)) ∂(Q : Measure X)
              ∂(Measure.pi fun _ : Fin s => (Q : Measure X)) := by
            simp_rw [hgM]
            rw [← lintegral_map hG (measurable_nextAndPast s), map_nextAndPast,
              lintegral_prod_symm' _ hG]
        _ = ∫⁻ z, ENNReal.ofReal (h z) ∂(Measure.pi fun _ : Fin s => (Q : Measure X)) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hall] with z hz
            exact mean_of_combination c P Q hQ _ _ ENNReal.ofReal_ne_top hz
        _ = ∫⁻ ω, ENNReal.ofReal (M s ω) ∂(iid (Q : Measure X)) := by
            simp_rw [he]
            rw [← lintegral_map hh.ennreal_ofReal (measurable_firstObs s), map_firstObs]
        _ = 1 := ih
  refine ⟨hmean t, ?_⟩
  by_cases hlog : Integrable (fun ω => Real.log (M t ω)) (iid (Q : Measure X))
  · have hint : Integrable (M t) (iid (Q : Measure X)) := by
      refine ⟨(hmeasM t).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (h0 t)), hmean t]
      exact ENNReal.one_lt_top
    have hval : ∫ ω, M t ω ∂(iid (Q : Measure X)) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (h0 t))
        (hmeasM t).aestronglyMeasurable, hmean t]; simp
    have hle : ∀ ω, Real.log (M t ω) ≤ M t ω := fun ω => by
      rcases (h0 t ω).eq_or_lt with h | h
      · rw [← h]; simp
      · linarith [Real.log_le_sub_one_of_pos h]
    exact (integral_mono hlog hint hle).trans hval.le
  · rw [integral_undef hlog]; exact zero_le_one

/-- The converse for families: if every null law dominates every alternative, a test martingale
with power one against `Qmar` exists only if the span of the null family misses `Qmar`. -/
theorem converse_of_dominated (Pmar Qmar : Set (ProbabilityMeasure X))
    (hac : ∀ P ∈ Pmar, ∀ Q ∈ Qmar, (Q : Measure X) ≪ (P : Measure X))
    (M : ℕ → (ℕ → X) → ℝ) (hM : IsTestMartingale M Pmar) (hpow : HasPowerOne M Qmar) :
    ∀ Q ∈ Qmar, signed Q ∉ spanNull Pmar := by
  intro Q hQ hspan
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  choose P hP hPg using fun i => (g i).2
  have hQ' : signed Q = ∑ i, c i • signed (P i) := by
    rw [← hg]; exact sum_congr rfl fun i _ => by rw [hPg]
  obtain ⟨t, ht⟩ := ((hpow Q hQ).eventually (eventually_gt_atTop 1)).exists
  exact absurd (no_growth c P Q hQ' (fun i => hac _ (hP i) Q hQ) hM.nonneg hM.init
    (fun i => hM.mart _ (hP i)) t).2 (not_le.2 ht)

/-- **The conjecture holds for convex null families**, without any condition of domination: if the
null family is convex, a test martingale with power one against `Qmar` exists only if the span of
the null family misses `Qmar`. -/
theorem converse_of_convex (Pmar Qmar : Set (ProbabilityMeasure X))
    (hconv : Convex ℝ (signed '' Pmar))
    (M : ℕ → (ℕ → X) → ℝ) (hM : IsTestMartingale M Pmar) (hpow : HasPowerOne M Qmar) :
    ∀ Q ∈ Qmar, signed Q ∉ spanNull Pmar := by
  intro Q hQ hspan
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  choose P hP hPg using fun i => (g i).2
  have hQ' : signed Q = ∑ i, c i • signed (P i) := by
    rw [← hg]; exact sum_congr rfl fun i _ => by rw [hPg]
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hQ'
    have := congrArg (fun μ : SignedMeasure X => μ Set.univ) hQ'
    simp [signed] at this
  have hn : (0 : ℝ) < n := by
    have := hne.card_pos; simp only [card_univ, Fintype.card_fin] at this; exact_mod_cast this
  -- the average of the null laws used
  obtain ⟨A, hA, hAs⟩ : ∑ i : Fin n, (n : ℝ)⁻¹ • signed (P i) ∈ signed '' Pmar :=
    hconv.sum_mem (fun _ _ => by positivity) (by simp [hn.ne']) fun i _ => ⟨P i, hP i, rfl⟩
  -- each law moved half-way to the average
  have hhalf : ∀ i, ∃ R ∈ Pmar, signed R = (1 / 2 : ℝ) • signed (P i) + (1 / 2 : ℝ) • signed A :=
    fun i => by
      obtain ⟨R, hR, hRs⟩ := hconv ⟨P i, hP i, rfl⟩ ⟨A, hA, rfl⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact ⟨R, hR, hRs⟩
  choose R hR hRs using hhalf
  have hval : ∀ (S : ProbabilityMeasure X) B, MeasurableSet B →
      signed S B = (S : Measure X).real B := fun S B hB => by
    simp [signed, Measure.toSignedMeasure_apply_measurable hB]
  have hsum : ∀ (a : Fin n → ℝ) B, (∑ i, a i • signed (P i)) B = ∑ i, a i * signed (P i) B := by
    intro a B
    have : ∀ s : Finset (Fin n), (∑ i ∈ s, a i • signed (P i)) B =
        ∑ i ∈ s, a i * signed (P i) B := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [sum_insert hj, sum_insert hj, ← ih]; simp
    exact this univ
  have hzero : ∀ (S : ProbabilityMeasure X) B, (S : Measure X) B = 0 ↔ (S : Measure X).real B = 0 :=
    fun S B => by rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; simp
  have hQA : (Q : Measure X) ≪ (A : Measure X) := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    have h1 := congrArg (fun μ : SignedMeasure X => μ B) hAs
    simp only [hsum, hval _ B hB, (hzero A B).1 h0] at h1
    have h2 : ∀ i, (P i : Measure X).real B = 0 := fun i => by
      have h3 := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1.symm i (mem_univ i)
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (by positivity)
      · exact h
    have h4 := congrArg (fun μ : SignedMeasure X => μ B) hQ'
    simp only [hsum, hval _ B hB, h2, mul_zero, sum_const_zero] at h4
    exact (hzero Q B).2 h4
  have hAR : ∀ i, (A : Measure X) ≪ (R i : Measure X) := fun i => by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    have h1 : signed (R i) B = 1 / 2 * signed (P i) B + 1 / 2 * signed A B := by rw [hRs]; simp
    rw [hval _ B hB, hval _ B hB, hval _ B hB, (hzero _ B).1 h0] at h1
    have h2 : 0 ≤ (P i : Measure X).real B := measureReal_nonneg
    have h3 : 0 ≤ (A : Measure X).real B := measureReal_nonneg
    exact (hzero A B).2 (by linarith)
  have hcomb : signed Q = ∑ j : Fin (n + 1),
      (Fin.cons (-∑ i, c i) (fun i => 2 * c i) : Fin (n + 1) → ℝ) j •
        signed ((Fin.cons A R : Fin (n + 1) → ProbabilityMeasure X) j) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hRs, smul_add, smul_smul, sum_add_distrib]
    rw [← sum_smul, hQ']
    have e1 : ∀ i, 2 * c i * (1 / 2) = c i := fun i => by ring
    simp only [e1]
    have e2 : (-∑ i, c i) • signed A + (∑ i, c i) • signed A = 0 := by
      rw [← add_smul, neg_add_cancel, zero_smul]
    rw [add_left_comm, e2, add_zero]
  obtain ⟨t, ht⟩ := ((hpow Q hQ).eventually (eventually_gt_atTop 1)).exists
  refine absurd (no_growth _ _ Q hcomb (fun j => ?_) hM.nonneg hM.init (fun j => ?_) t).2
    (not_le.2 ht)
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hQA
    · simpa using hQA.trans (hAR i)
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hM.mart A hA
    · simpa using hM.mart _ (hR i)

/-! ## Convex null families: every filtration made from the data -/

/-- `S` lies on the line through `R'` and `R`, at the place `l` (`0` is `R'`, `1` is `R`). -/
def OnLine (R' R S : Measure X) (l : ℝ) : Prop :=
  ∀ A, MeasurableSet A → S.real A = (1 - l) * R'.real A + l * R.real A

lemma OnLine.measure_eq {R' R S : Measure X} [IsProbabilityMeasure R'] [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] {l : ℝ} (h : OnLine R' R S l) (hl : 0 ≤ l) :
    S + ENNReal.ofReal (l - 1) • R' = ENNReal.ofReal (1 - l) • R' + ENNReal.ofReal l • R := by
  ext A hA
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [← ofReal_measureReal (μ := S), ← ofReal_measureReal (μ := R'), ← ofReal_measureReal (μ := R),
    h A hA]
  have h1 : 0 ≤ R'.real A := measureReal_nonneg
  have h2 : 0 ≤ R.real A := measureReal_nonneg
  have h3 : 0 ≤ S.real A := measureReal_nonneg
  rw [h A hA] at h3
  rcases le_total l 1 with hl1 | hl1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : l - 1 ≤ 0), zero_mul, add_zero,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hl,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) h1) (mul_nonneg hl h2)]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - l ≤ 0), zero_mul, zero_add,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hl,
      ← ENNReal.ofReal_add h3 (mul_nonneg (by linarith) h1)]
    congr 1; ring

lemma OnLine.integral_eq {R' R S : Measure X} [IsProbabilityMeasure R'] [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] {l : ℝ} (h : OnLine R' R S l) (hl : 0 ≤ l) {g : X → ℝ}
    (h1 : Integrable g R') (h2 : Integrable g R) (h3 : Integrable g S) :
    ∫ x, g x ∂S = (1 - l) * ∫ x, g x ∂R' + l * ∫ x, g x ∂R := by
  have e := congrArg (fun μ : Measure X => ∫ x, g x ∂μ) (h.measure_eq hl)
  rw [integral_add_measure h3 (h1.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hl] at e
  simp only [smul_eq_mul] at e
  rcases le_total l 1 with hl1 | hl1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : l - 1 ≤ 0), ENNReal.toReal_ofReal (by linarith)] at e
    simp at e; linarith
  · rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - l ≤ 0), ENNReal.toReal_ofReal (by linarith)] at e
    simp at e; linarith

/-- The law of `n` observations. -/
abbrev many (P : Measure X) (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ : Fin n => P

lemma many_succ (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    (P.prod (many P n)).map (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)).symm =
      many P (n + 1) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) (Fin.last n)).symm.map_eq

/-- A bound of one law by another carries over to `n` observations, as far as integrability. -/
lemma integrable_many {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h : Q ≤ C • P) (n : ℕ) : many Q n ≤ C ^ n • many P n := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    exact le_of_eq (by rw [many, many, Measure.pi_of_empty, Measure.pi_of_empty])
  | succ n ih =>
    rw [← many_succ, ← many_succ, ← Measure.map_smul]
    on_goal 2 => exact (MeasurableEquiv.measurable _).aemeasurable
    refine Measure.map_mono ?_ (MeasurableEquiv.measurable _)
    have : IsFiniteMeasure (C • P) := ⟨by simpa using hC.lt_top⟩
    have : IsFiniteMeasure (C ^ n • many P n) := ⟨by simpa using (ENNReal.pow_ne_top hC).lt_top⟩
    calc Q.prod (many Q n) ≤ (C • P).prod (C ^ n • many P n) := Measure.prod_mono h ih
      _ = C ^ (n + 1) • P.prod (many P n) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_succ']

/-- Along a line of laws the mean of a function of `n` observations is a polynomial. -/
lemma mean_polynomial {R' R B : Measure X} [IsProbabilityMeasure R'] [IsProbabilityMeasure R]
    [IsProbabilityMeasure B] (h1 : R' ≤ (2 : ℝ≥0∞) • B) (h2 : R ≤ (2 : ℝ≥0∞) • B) (n : ℕ) :
    ∀ f : (Fin n → X) → ℝ, Integrable f (many B n) → ∃ p : Polynomial ℝ,
      ∀ (S : Measure X) [IsProbabilityMeasure S] (l : ℝ) (C : ℝ≥0∞), 0 ≤ l → C ≠ ∞ → S ≤ C • B →
        OnLine R' R S l → ∫ z, f z ∂(many S n) = p.eval l := by
  induction n with
  | zero =>
    intro f _
    refine ⟨Polynomial.C (f default), fun S _ l C _ _ _ _ => ?_⟩
    rw [many, Measure.pi_of_empty, integral_dirac, Polynomial.eval_C]
    congr 1
  | succ n ih =>
    intro f hf
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)
    have hF : Integrable (fun q : X × (Fin n → X) => f (e.symm q)) (B.prod (many B n)) := by
      rw [← many_succ] at hf
      exact (integrable_map_equiv e.symm f).1 hf
    have hdom : ∀ (S : Measure X) [IsProbabilityMeasure S] (C : ℝ≥0∞), C ≠ ∞ → S ≤ C • B →
        Integrable (fun q : X × (Fin n → X) => f (e.symm q)) (S.prod (many B n)) := by
      intro S _ C hC hS
      have : IsFiniteMeasure (C • B) := ⟨by simpa using hC.lt_top⟩
      refine (hF.smul_measure hC).mono_measure ?_
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono hS le_rfl
    obtain ⟨p', hp'⟩ := ih (fun z => ∫ x, f (e.symm (x, z)) ∂R')
      (hdom R' 2 (by norm_num) h1).integral_prod_right
    obtain ⟨p, hp⟩ := ih (fun z => ∫ x, f (e.symm (x, z)) ∂R)
      (hdom R 2 (by norm_num) h2).integral_prod_right
    refine ⟨(1 - Polynomial.X) * p' + Polynomial.X * p, fun S _ l C hl hC hS hline => ?_⟩
    have hle := integrable_many hC hS n
    have hac : many S n ≪ many B n :=
      (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
    have hdown : ∀ g : (Fin n → X) → ℝ, Integrable g (many B n) → Integrable g (many S n) :=
      fun g hg => (hg.smul_measure (ENNReal.pow_ne_top hC)).mono_measure hle
    have hS' : Integrable (fun q : X × (Fin n → X) => f (e.symm q)) (S.prod (many S n)) := by
      have : IsFiniteMeasure (C ^ n • many B n) := ⟨by simpa using (ENNReal.pow_ne_top hC).lt_top⟩
      refine ((hdom S C hC hS).smul_measure (ENNReal.pow_ne_top hC (n := n))).mono_measure ?_
      rw [← Measure.prod_smul_right]
      exact Measure.prod_mono le_rfl hle
    have hslice : ∀ (T : Measure X) [IsProbabilityMeasure T] (D : ℝ≥0∞), D ≠ ∞ → T ≤ D • B →
        ∀ᵐ z ∂(many S n), Integrable (fun x => f (e.symm (x, z))) T := fun T _ D hD hT =>
      hac.ae_le (hdom T D hD hT).prod_left_ae
    calc ∫ z, f z ∂(many S (n + 1)) = ∫ q, f (e.symm q) ∂(S.prod (many S n)) := by
          rw [← many_succ]; exact integral_map_equiv e.symm f
      _ = ∫ z, ∫ x, f (e.symm (x, z)) ∂S ∂(many S n) := integral_prod_symm _ hS'
      _ = ∫ z, ((1 - l) * ∫ x, f (e.symm (x, z)) ∂R' + l * ∫ x, f (e.symm (x, z)) ∂R)
            ∂(many S n) := by
          refine integral_congr_ae ?_
          filter_upwards [hslice R' 2 (by norm_num) h1, hslice R 2 (by norm_num) h2,
            hslice S C hC hS] with z z1 z2 z3
          exact hline.integral_eq hl z1 z2 z3
      _ = _ := by
          rw [integral_add ((hdown _ (hdom R' 2 (by norm_num) h1).integral_prod_right).const_mul _)
            ((hdown _ (hdom R 2 (by norm_num) h2).integral_prod_right).const_mul _),
            integral_const_mul, integral_const_mul, hp' S l C hl hC hS hline, hp S l C hl hC hS hline]
          simp

/-- **Convex null families, `n` observations at once.** If a function of `n` observations has
mean 1 under every law of a convex null family, it has mean 1 under every law in the span. -/
theorem mean_one_of_convex (Pmar : Set (ProbabilityMeasure X)) (hconv : Convex ℝ (signed '' Pmar))
    (Q : ProbabilityMeasure X) (hspan : signed Q ∈ spanNull Pmar) (n : ℕ)
    (f : (Fin n → X) → ℝ) (hf : ∀ P ∈ Pmar, Integrable f (many (P : Measure X) n))
    (h1 : ∀ P ∈ Pmar, ∫ z, f z ∂(many (P : Measure X) n) = 1) :
    Integrable f (many (Q : Measure X) n) ∧ ∫ z, f z ∂(many (Q : Measure X) n) = 1 := by
  have hval : ∀ (S : ProbabilityMeasure X) B, MeasurableSet B →
      signed S B = (S : Measure X).real B := fun S B hB => by
    simp [signed, Measure.toSignedMeasure_apply_measurable hB]
  obtain ⟨m, c, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  choose P hP hPg using fun i => (g i).2
  have hsum : ∀ (a : Fin m → ℝ) B, (∑ i, a i • signed (P i)) B = ∑ i, a i * signed (P i) B := by
    intro a B
    have : ∀ s : Finset (Fin m), (∑ i ∈ s, a i • signed (P i)) B =
        ∑ i ∈ s, a i * signed (P i) B := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [sum_insert hj, sum_insert hj, ← ih]; simp
    exact this univ
  have hQB : ∀ B, MeasurableSet B → (Q : Measure X).real B = ∑ i, c i * (P i : Measure X).real B := by
    intro B hB
    have := congrArg (fun μ : SignedMeasure X => μ B) hg
    simp only [← hPg, hsum] at this
    rw [← hval Q B hB, ← this]
    exact sum_congr rfl fun i _ => by rw [hval _ B hB]
  have hc : ∑ i, c i = 1 := by simpa using (hQB Set.univ MeasurableSet.univ).symm
  have hm : (univ : Finset (Fin m)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne; rw [hne, sum_empty] at hc; exact zero_ne_one hc
  -- `Q = a R - b R'` with `a = b + 1`, both laws in the family
  have hmix : ∀ w : Fin m → ℝ, (∀ i, 0 < w i) → ∃ R ∈ Pmar, ∀ B, MeasurableSet B →
      (∑ i, w i) * (R : Measure X).real B = ∑ i, w i * (P i : Measure X).real B := by
    intro w hw
    have hW : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) hm
    obtain ⟨R, hR, hRs⟩ : ∑ i, (w i / ∑ j, w j) • signed (P i) ∈ signed '' Pmar :=
      hconv.sum_mem (fun i _ => (div_pos (hw i) hW).le) (by rw [← sum_div, div_self hW.ne'])
        fun i _ => ⟨P i, hP i, rfl⟩
    refine ⟨R, hR, fun B hB => ?_⟩
    have := congrArg (fun μ : SignedMeasure X => μ B) hRs
    simp only [hsum, hval _ B hB] at this
    rw [this, mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  obtain ⟨R, hR, hRB⟩ := hmix (fun i => max (c i) 0 + 1) fun i => by positivity
  obtain ⟨R', hR', hRB'⟩ := hmix (fun i => max (-c i) 0 + 1) fun i => by positivity
  obtain ⟨A, hA, hAs⟩ := hconv ⟨R', hR', rfl⟩ ⟨R, hR, rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hAB : OnLine (R' : Measure X) R A (1 / 2) := fun B hB => by
    have := congrArg (fun μ : SignedMeasure X => μ B) hAs
    have e : ((1 / 2 : ℝ) • signed R' + (1 / 2 : ℝ) • signed R) B =
      1 / 2 * signed R' B + 1 / 2 * signed R B := by simp
    simp only [e, hval _ B hB] at this
    rw [this]; ring
  set a := ∑ i, (max (c i) 0 + 1) with ha
  have hb : ∑ i, (max (-c i) 0 + 1) = a - 1 := by
    have e : ∑ i, (max (-c i) 0 + 1) = ∑ i, ((max (c i) 0 + 1) - c i) := by
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (c i) 0 with h | h
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -c i), max_eq_right h]; ring
      · rw [max_eq_right (by linarith : -c i ≤ (0 : ℝ)), max_eq_left h]; ring
    rw [e, sum_sub_distrib, hc]
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => by positivity
  have hQl : OnLine (R' : Measure X) R Q a := fun B hB => by
    have e1 := hRB B hB
    have e2 := hRB' B hB
    rw [hb] at e2
    have e3 : ∑ i, c i * (P i : Measure X).real B =
        ∑ i, (max (c i) 0 + 1) * (P i : Measure X).real B -
        ∑ i, (max (-c i) 0 + 1) * (P i : Measure X).real B := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sub_mul]; congr 1
      rcases le_total (c i) 0 with h | h
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -c i), max_eq_right h]; ring
      · rw [max_eq_right (by linarith : -c i ≤ (0 : ℝ)), max_eq_left h]; ring
    rw [hQB B hB, e3, ← e1, ← e2]; ring
  have hhalf : (ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal (1 / 2)) := by norm_num
  have hA2 : (R' : Measure X) ≤ (2 : ℝ≥0∞) • (A : Measure X) ∧ (R : Measure X) ≤ (2 : ℝ≥0∞) • (A : Measure X) := by
    have key : ∀ B, MeasurableSet B → (R' : Measure X) B + (R : Measure X) B = 2 * (A : Measure X) B := by
      intro B hB
      have := hAB B hB
      rw [← ofReal_measureReal (μ := (A : Measure X)), ← ofReal_measureReal (μ := (R' : Measure X)),
        ← ofReal_measureReal (μ := (R : Measure X)), ← ENNReal.ofReal_add measureReal_nonneg
        measureReal_nonneg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), this]
      congr 1; ring
    constructor <;> refine Measure.le_iff.2 fun B hB => ?_ <;>
      rw [Measure.smul_apply, smul_eq_mul, ← key B hB]
    · exact le_self_add
    · exact le_add_self
  have hQA : (Q : Measure X) ≤ (ENNReal.ofReal a * 2) • (A : Measure X) := by
    have e := hQl.measure_eq ha0
    have hb0 : ENNReal.ofReal (1 - a) = 0 := ENNReal.ofReal_of_nonpos (by
      have : 0 ≤ a - 1 := by rw [← hb]; exact sum_nonneg fun i _ => by positivity
      linarith)
    rw [hb0, zero_smul, zero_add] at e
    calc (Q : Measure X) ≤ Q + ENNReal.ofReal (a - 1) • (R' : Measure X) := Measure.le_add_right le_rfl
      _ = ENNReal.ofReal a • (R : Measure X) := e
      _ ≤ ENNReal.ofReal a • ((2 : ℝ≥0∞) • (A : Measure X)) := by gcongr; exact hA2.2
      _ = _ := by rw [smul_smul]
  have hCtop : ENNReal.ofReal a * 2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  obtain ⟨p, hp⟩ := mean_polynomial (B := (A : Measure X)) hA2.1 hA2.2 n f (hf A hA)
  -- on the segment between the two null laws the polynomial is 1
  have hseg : ∀ l ∈ Set.Icc (0 : ℝ) 1, p.eval l = 1 := by
    intro l hl
    obtain ⟨S, hS, hSs⟩ := hconv ⟨R', hR', rfl⟩ ⟨R, hR, rfl⟩ (sub_nonneg.2 hl.2) hl.1 (by ring)
    have hSl : OnLine (R' : Measure X) R S l := fun B hB => by
      have := congrArg (fun μ : SignedMeasure X => μ B) hSs
      have e : ((1 - l) • signed R' + l • signed R) B =
        (1 - l) * signed R' B + l * signed R B := by simp
      simpa only [e, hval _ B hB] using this
    have hSA : (S : Measure X) ≤ (4 : ℝ≥0∞) • (A : Measure X) := by
      have e := hSl.measure_eq hl.1
      rw [ENNReal.ofReal_of_nonpos (by linarith [hl.2] : l - 1 ≤ 0), zero_smul, add_zero] at e
      rw [e]
      calc _ ≤ (1 : ℝ≥0∞) • ((2 : ℝ≥0∞) • (A : Measure X)) + (1 : ℝ≥0∞) • ((2 : ℝ≥0∞) • (A : Measure X)) := by
            gcongr
            · exact ENNReal.ofReal_le_one.2 (by linarith [hl.1])
            · exact hA2.1
            · exact ENNReal.ofReal_le_one.2 hl.2
            · exact hA2.2
        _ = _ := by rw [one_smul, ← add_smul]; norm_num
    rw [← hp S l 4 hl.1 (by norm_num) hSA hSl, h1 S hS]
  have hpone : p = 1 := by
    refine Polynomial.eq_of_infinite_eval_eq p 1 ((Set.Icc_infinite zero_lt_one).mono fun l hl => ?_)
    simpa using hseg l hl
  refine ⟨((hf A hA).smul_measure (ENNReal.pow_ne_top hCtop)).mono_measure
    (integrable_many hCtop hQA n), ?_⟩
  rw [hp Q a _ ha0 hCtop hQA hQl, hpone]; simp

/-- **For a convex null family the conjecture holds in every filtration made from the data.**
`G t` may be any part of what the first `t` observations tell. -/
theorem converse_of_convex_any_filtration (Pmar Qmar : Set (ProbabilityMeasure X))
    (hconv : Convex ℝ (signed '' Pmar))
    (G : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → X)))
    (hG : ∀ t, G t ≤ dataFiltration t)
    (M : ℕ → (ℕ → X) → ℝ) (h0 : ∀ t ω, 0 ≤ M t ω) (hone : ∀ ω, M 0 ω = 1)
    (hM : ∀ P ∈ Pmar, Martingale M G (iid (P : Measure X))) (hpow : HasPowerOne M Qmar) :
    ∀ Q ∈ Qmar, signed Q ∉ spanNull Pmar := by
  intro Q hQ hspan
  obtain ⟨P0, hP0⟩ : Pmar.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [spanNull, hne, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hspan
    have := congrArg (fun μ : SignedMeasure X => μ Set.univ) hspan
    simp [signed] at this
  obtain ⟨t, ht⟩ := ((hpow Q hQ).eventually (eventually_gt_atTop 1)).exists
  obtain ⟨h, hh, he⟩ :=
    (((hM P0 hP0).stronglyAdapted t).mono (hG t)).measurable.exists_eq_measurable_comp
  have he' : ∀ ω, M t ω = h (firstObs t ω) := fun ω => congrFun he ω
  have hint : ∀ S : ProbabilityMeasure X, Integrable (M t) (iid (S : Measure X)) ↔
      Integrable h (many (S : Measure X) t) := fun S => by
    rw [show many (S : Measure X) t = (iid (S : Measure X)).map (firstObs t) from
      (map_firstObs _ t).symm, integrable_map_measure hh.aestronglyMeasurable
      (measurable_firstObs t).aemeasurable, ← he]
  have hmean : ∀ S : ProbabilityMeasure X, ∫ ω, M t ω ∂(iid (S : Measure X)) =
      ∫ z, h z ∂(many (S : Measure X) t) := fun S => by
    rw [show many (S : Measure X) t = (iid (S : Measure X)).map (firstObs t) from
      (map_firstObs _ t).symm, integral_map (measurable_firstObs t).aemeasurable hh.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall he')
  obtain ⟨hi, hv⟩ := mean_one_of_convex Pmar hconv Q hspan t h
    (fun P hP => (hint P).1 ((hM P hP).integrable t)) (fun P hP => by
      rw [← hmean]
      have := (hM P hP).setIntegral_eq (Nat.zero_le t) (MeasurableSet.univ (m := G 0))
      simp only [Measure.restrict_univ, hone] at this
      simpa using this.symm)
  rw [← hint] at hi
  rw [← hmean] at hv
  refine absurd ?_ (not_le.2 ht)
  by_cases hlog : Integrable (fun ω => Real.log (M t ω)) (iid (Q : Measure X))
  · refine (integral_mono hlog hi fun ω => ?_).trans hv.le
    rcases (h0 t ω).eq_or_lt with h | h
    · simp only; rw [← h]; simp
    · simp only; linarith [Real.log_le_sub_one_of_pos h]
  · rw [integral_undef hlog]; exact zero_le_one

/-! ## As it stands the conjecture fails: null laws that never overlap -/

open Classical in
/-- The bet: keep the stake as long as all observations lie on one side of `S`; once both sides
have been seen no null law can be true, and the holding is `2 ^ t`. -/
def sideBet (S : Set X) (t : ℕ) (ω : ℕ → X) : ℝ :=
  if ∀ i ∈ range t, (ω i ∈ S ↔ ω 0 ∈ S) then 1 else 2 ^ t

lemma measurable_eval_data {t i : ℕ} (h : i < t) :
    Measurable[dataFiltration (X := X) t] fun ω : ℕ → X => ω i := by
  have : (fun ω : ℕ → X => ω i) = (fun z : Fin t → X => z ⟨i, h⟩) ∘ firstObs t := rfl
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma sideBet_adapted {S : Set X} (hS : MeasurableSet S) (t : ℕ) :
    StronglyMeasurable[dataFiltration (X := X) t] (sideBet S t) := by
  have hset : MeasurableSet[dataFiltration (X := X) t]
      {ω : ℕ → X | ∀ i ∈ range t, (ω i ∈ S ↔ ω 0 ∈ S)} := by
    have : {ω : ℕ → X | ∀ i ∈ range t, (ω i ∈ S ↔ ω 0 ∈ S)} =
        ⋂ i ∈ range t, {ω | (ω i ∈ S ↔ ω 0 ∈ S)} := by ext; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hi' := mem_range.1 hi
    have m1 : MeasurableSet[dataFiltration (X := X) t] {ω : ℕ → X | ω i ∈ S} :=
      measurable_eval_data hi' hS
    have m2 : MeasurableSet[dataFiltration (X := X) t] {ω : ℕ → X | ω 0 ∈ S} :=
      measurable_eval_data (by omega) hS
    have : {ω : ℕ → X | (ω i ∈ S ↔ ω 0 ∈ S)} =
        ({ω | ω i ∈ S} ∩ {ω | ω 0 ∈ S}) ∪ ({ω | ω i ∈ S}ᶜ ∩ {ω | ω 0 ∈ S}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [this]
    exact (m1.inter m2).union (m1.compl.inter m2.compl)
  exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const

lemma one_le_sideBet (S : Set X) (t : ℕ) (ω : ℕ → X) : 1 ≤ sideBet S t ω := by
  unfold sideBet; split_ifs
  · exact le_rfl
  · exact one_le_pow₀ one_le_two

lemma sideBet_le (S : Set X) (t : ℕ) (ω : ℕ → X) : sideBet S t ω ≤ 2 ^ t := by
  unfold sideBet; split_ifs
  · exact one_le_pow₀ one_le_two
  · exact le_rfl

lemma ae_all_mem {P : Measure X} [IsProbabilityMeasure P] {A : Set X} (hA : MeasurableSet A)
    (h : P A = 1) : ∀ᵐ ω ∂(iid P), ∀ i, ω i ∈ A := by
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ x ∂P, x ∈ A := (prob_compl_eq_zero_iff hA).2 h
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae h1

lemma sideBet_martingale {S A : Set X} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hside : A = S ∨ A = Sᶜ) {P : Measure X} [IsProbabilityMeasure P] (h : P A = 1) :
    Martingale (sideBet S) dataFiltration (iid P) := by
  have hone : ∀ t, sideBet S t =ᵐ[iid P] fun _ => (1 : ℝ) := fun t => by
    filter_upwards [ae_all_mem hA h] with ω hω
    unfold sideBet
    rw [if_pos]
    intro i _
    rcases hside with rfl | rfl
    · simp [hω i, hω 0]
    · have h1 := hω i; have h2 := hω 0
      simp only [Set.mem_compl_iff] at h1 h2; simp [h1, h2]
  refine ⟨fun t => sideBet_adapted hS t, fun s t _ => ?_⟩
  refine (condExp_congr_ae (hone t)).trans ?_
  rw [condExp_const (dataFiltration.le s)]
  exact (hone s).symm

/-- **The conjecture fails as it stands.** Let one null law live on `S` and the other off `S`, and
let the alternative be their even mixture. Then `sideBet` is a test martingale for both null laws
in the data filtration and has power one, though the alternative lies in the span (even in the
convex hull) of the null laws. -/
theorem power_one_in_span {S : Set X} (hS : MeasurableSet S) (P₁ P₂ Q : ProbabilityMeasure X)
    (h1 : (P₁ : Measure X) S = 1) (h2 : (P₂ : Measure X) Sᶜ = 1)
    (hQ : signed Q = (1 / 2 : ℝ) • signed P₁ + (1 / 2 : ℝ) • signed P₂) :
    IsTestMartingale (sideBet S) {P₁, P₂} ∧ HasPowerOne (sideBet S) {Q} ∧
      signed Q ∈ spanNull {P₁, P₂} := by
  refine ⟨⟨fun t ω => zero_le_one.trans (one_le_sideBet S t ω), fun ω => by simp [sideBet], ?_⟩, ?_, ?_⟩
  · intro P hP
    rcases hP with rfl | hP
    · exact sideBet_martingale hS hS (Or.inl rfl) h1
    · rw [Set.mem_singleton_iff] at hP; subst hP
      exact sideBet_martingale hS hS.compl (Or.inr rfl) h2
  · intro Q' hQ'
    rw [Set.mem_singleton_iff] at hQ'; subst hQ'
    have hval : ∀ A, MeasurableSet A → (Q' : Measure X).real A =
        1 / 2 * (P₁ : Measure X).real A + 1 / 2 * (P₂ : Measure X).real A := fun A hA => by
      have := congrArg (fun μ : SignedMeasure X => μ A) hQ
      simpa [signed, Measure.toSignedMeasure_apply_measurable hA] using this
    have r1 : (P₁ : Measure X).real S = 1 := by simp [measureReal_def, h1]
    have r2 : (P₂ : Measure X).real Sᶜ = 1 := by simp [measureReal_def, h2]
    have r1' : (P₁ : Measure X).real Sᶜ = 0 := by rw [probReal_compl_eq_one_sub hS, r1]; simp
    have r2' : (P₂ : Measure X).real S = 0 := by
      have := probReal_compl_eq_one_sub (μ := (P₂ : Measure X)) hS; linarith
    have hQS : (Q' : Measure X).real S = 1 / 2 := by rw [hval S hS, r1, r2']; norm_num
    have hQS' : (Q' : Measure X).real Sᶜ = 1 / 2 := by rw [hval _ hS.compl, r1', r2]; norm_num
    -- the event that the first two observations lie on different sides
    let s' : ℕ → Set X := fun i => if i = 0 then S else Sᶜ
    set E : Set (ℕ → X) := Set.pi (range 2 : Set ℕ) s' with hE
    have hEm : MeasurableSet E := MeasurableSet.pi (Set.to_countable _) fun i _ => by
      by_cases h : i = 0 <;> simp [s', h, hS, hS.compl]
    have hEp : (iid (Q' : Measure X)).real E = 1 / 4 := by
      rw [measureReal_def, hE, iid, Measure.infinitePi_pi _ fun i _ => by
        by_cases h : i = 0 <;> simp [s', h, hS, hS.compl]]
      simp only [prod_range_succ, prod_range_zero, one_mul, s', ENNReal.toReal_mul]
      simp only [if_true, one_ne_zero, if_false, ← measureReal_def, hQS, hQS']; norm_num
    have hlow : ∀ t : ℕ, 2 ≤ t → (t : ℝ) * (Real.log 2 / 4) ≤
        ∫ ω, Real.log (sideBet S t ω) ∂(iid (Q' : Measure X)) := by
      intro t ht
      have hm : Measurable fun ω => Real.log (sideBet S t ω) :=
        Real.measurable_log.comp ((sideBet_adapted hS t).mono (dataFiltration.le t)).measurable
      have hint : Integrable (fun ω => Real.log (sideBet S t ω)) (iid (Q' : Measure X)) := by
        refine Integrable.of_bound hm.aestronglyMeasurable (Real.log (2 ^ t))
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (one_le_sideBet S t ω))]
        exact Real.log_le_log (by linarith [one_le_sideBet S t ω]) (sideBet_le S t ω)
      calc (t : ℝ) * (Real.log 2 / 4)
          = ∫ ω, E.indicator (fun _ => (t : ℝ) * Real.log 2) ω ∂(iid (Q' : Measure X)) := by
            rw [integral_indicator_const _ hEm, hEp, smul_eq_mul]; ring
        _ ≤ _ := by
            refine integral_mono ((integrable_const _).indicator hEm) hint fun ω => ?_
            by_cases hω : ω ∈ E
            · rw [Set.indicator_of_mem hω]
              have h0 : ω 0 ∈ S := by simpa [s'] using hω 0 (by simp)
              have h1' : ω 1 ∉ S := by simpa [s'] using hω 1 (by simp)
              have : sideBet S t ω = 2 ^ t := by
                unfold sideBet
                rw [if_neg]
                intro hall
                exact h1' ((hall 1 (mem_range.2 (by omega))).2 h0)
              simp only [this, Real.log_pow]; exact le_rfl
            · rw [Set.indicator_of_notMem hω]
              exact Real.log_nonneg (one_le_sideBet S t ω)
    have hlog : 0 < Real.log 2 / 4 := by have := Real.log_pos one_lt_two; positivity
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hlog)
    filter_upwards [eventually_ge_atTop 2] with t ht using hlow t ht
  · rw [hQ]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨P₁, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨P₂, by simp, rfl⟩))

/-! ## The two readings of the conjecture differ -/

/-- Multiply the stake by `f` of each observation. -/
def prodBet (f : X → ℝ) (t : ℕ) (ω : ℕ → X) : ℝ := ∏ i ∈ range t, f (ω i)

lemma prodBet_adapted {f : X → ℝ} (hf : Measurable f) (t : ℕ) :
    StronglyMeasurable[dataFiltration (X := X) t] (prodBet f t) :=
  Finset.stronglyMeasurable_fun_prod _ fun i hi =>
    (hf.comp (measurable_eval_data (mem_range.1 hi))).stronglyMeasurable

lemma prodBet_martingale {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {P : Measure X} [IsProbabilityMeasure P] (hP : ∫ x, f x ∂P = 1) :
    Martingale (prodBet f) dataFiltration (iid P) := by
  have hbound : ∀ t ω, ‖prodBet f t ω‖ ≤ C ^ t := fun t ω => by
    unfold prodBet
    rw [Real.norm_eq_abs, abs_prod]
    calc _ ≤ ∏ _i ∈ range t, C := by gcongr with i _; exact hC _
      _ = _ := by simp
  have hint : ∀ t, Integrable (prodBet f t) (iid P) := fun t =>
    Integrable.of_bound ((prodBet_adapted hf t).mono (dataFiltration.le t)).aestronglyMeasurable _
      (Eventually.of_forall (hbound t))
  have hfe : ∀ t, Measurable fun ω : ℕ → X => f (ω t) := fun t => hf.comp (measurable_pi_apply t)
  refine martingale_nat (fun t => prodBet_adapted hf t) hint fun t => ?_
  have hind : IndepFun (fun ω : ℕ → X => ω t) (firstObs t) (iid P) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply t).aemeasurable
      (measurable_firstObs t).aemeasurable, map_firstObs]
    have h1 : (iid P).map (fun ω : ℕ → X => ω t) = P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) t).map_eq
    rw [h1]; exact map_nextAndPast P t
  have hstep : prodBet f (t + 1) = prodBet f t * fun ω => f (ω t) := by
    funext ω; simp [prodBet, prod_range_succ]
  have hfint : Integrable (fun ω : ℕ → X => f (ω t)) (iid P) :=
    Integrable.of_bound (hfe t).aestronglyMeasurable C (Eventually.of_forall fun ω => hC _)
  have h2 : (iid P)[fun ω => f (ω t) | dataFiltration t] =ᵐ[iid P] fun _ => (1 : ℝ) := by
    have h3 := condExp_indep_eq (μ := iid P) (f := fun ω : ℕ → X => f (ω t))
      (m₁ := MeasurableSpace.comap (fun ω : ℕ → X => ω t) inferInstance)
      (m₂ := dataFiltration t) (measurable_pi_apply t).comap_le (dataFiltration.le t)
      (hf.comp (comap_measurable _)).stronglyMeasurable hind
    refine h3.trans (Eventually.of_forall fun _ => ?_)
    have h4 := integral_map (μ := iid P) (measurable_pi_apply t).aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [show (iid P).map (fun ω : ℕ → X => ω t) = P from
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) t).map_eq] at h4
    exact h4.symm.trans hP
  have h5 := condExp_mul_of_stronglyMeasurable_left (μ := iid P) (prodBet_adapted hf t)
    (g := fun ω => f (ω t)) (by rw [← hstep]; exact hint (t + 1)) hfint
  rw [hstep]
  refine (h5.trans ?_).symm
  filter_upwards [h2] with ω hω
  simp [Pi.mul_apply, hω]

lemma integral_log_prodBet {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |Real.log (f x)| ≤ C) (hpos : ∀ x, 0 < f x) (Q : Measure X)
    [IsProbabilityMeasure Q] (t : ℕ) :
    Integrable (fun ω => Real.log (prodBet f t ω)) (iid Q) ∧
      ∫ ω, Real.log (prodBet f t ω) ∂(iid Q) = t * ∫ x, Real.log (f x) ∂Q := by
  have hm : Measurable fun x => Real.log (f x) := Real.measurable_log.comp hf
  have h1 : (fun ω => Real.log (prodBet f t ω)) = fun ω => ∑ i ∈ range t, Real.log (f (ω i)) := by
    funext ω; exact Real.log_prod fun i _ => (hpos _).ne'
  have h2 : ∀ i, Integrable (fun ω : ℕ → X => Real.log (f (ω i))) (iid Q) := fun i =>
    Integrable.of_bound (hm.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC _)
  rw [h1]
  refine ⟨integrable_finsetSum _ fun i _ => h2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h2 i]
  have h3 : ∀ i, ∫ ω : ℕ → X, Real.log (f (ω i)) ∂(iid Q) = ∫ x, Real.log (f x) ∂Q := fun i => by
    have h4 := integral_map (μ := iid Q) (measurable_pi_apply i).aemeasurable
      (f := fun x => Real.log (f x)) hm.aestronglyMeasurable
    rw [show (iid Q).map (fun ω : ℕ → X => ω i) = Q from
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i).map_eq] at h4
    exact h4.symm
  simp [h3]

/-- The law on two outcomes that gives `true` the chance `p`. -/
def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ProbabilityMeasure Bool :=
  ⟨ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false,
    ⟨by simp [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩⟩

lemma integral_coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂(coin p h0 h1 : Measure Bool) = p * f true + (1 - p) * f false := by
  have hi : ∀ μ : Measure Bool, IsFiniteMeasure μ → Integrable f μ := fun μ _ => Integrable.of_finite
  change ∫ x, f x ∂(ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false) = _
  rw [integral_add_measure ((hi _ inferInstance).smul_measure ENNReal.ofReal_ne_top)
    ((hi _ inferInstance).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1)]
  simp

lemma signed_coin_mix (p q r w : ℝ) (hp hp' hq hq' hr hr') (h : r = w * p + (1 - w) * q) :
    signed (coin r hr hr') = w • signed (coin p hp hp') + (1 - w) • signed (coin q hq hq') := by
  refine VectorMeasure.ext fun A hA => ?_
  have hv : ∀ s (h0 : 0 ≤ s) (h1 : s ≤ 1), signed (coin s h0 h1) A =
      s * A.indicator 1 true + (1 - s) * A.indicator 1 false := fun s h0 h1 => by
    have := integral_coin s h0 h1 (A.indicator 1)
    rw [integral_indicator_one hA] at this
    simpa [signed, Measure.toSignedMeasure_apply_measurable hA] using this
  have : (w • signed (coin p hp hp') + (1 - w) • signed (coin q hq hq')) A =
      w * signed (coin p hp hp') A + (1 - w) * signed (coin q hq hq') A := by simp
  rw [this, hv, hv, hv, h]; ring

/-- The conjecture as printed, on two outcomes: a common reference law, a test martingale with
power one, and yet an alternative in the span of the null family. -/
theorem conjecture_fails : ∃ (Pmar Qmar : Set (ProbabilityMeasure Bool)) (R : ProbabilityMeasure Bool)
    (M : ℕ → (ℕ → Bool) → ℝ),
    (∀ P ∈ Pmar ∪ Qmar, (P : Measure Bool) ≪ (R : Measure Bool)) ∧ IsTestMartingale M Pmar ∧
      HasPowerOne M Qmar ∧ ∃ Q ∈ Qmar, signed Q ∈ spanNull Pmar := by
  have hmix := signed_coin_mix 1 0 (1 / 2) (1 / 2) zero_le_one le_rfl le_rfl zero_le_one
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : (coin 1 zero_le_one le_rfl : Measure Bool) {true} = 1 := by
    change (ENNReal.ofReal 1 • Measure.dirac true + ENNReal.ofReal (1 - 1) • Measure.dirac false :
      Measure Bool) {true} = 1
    simp
  have h2 : (coin 0 le_rfl zero_le_one : Measure Bool) {true}ᶜ = 1 := by
    change (ENNReal.ofReal 0 • Measure.dirac true + ENNReal.ofReal (1 - 0) • Measure.dirac false :
      Measure Bool) {true}ᶜ = 1
    simp
  obtain ⟨a, b, c⟩ := power_one_in_span (S := {true}) (measurableSet_singleton _)
    (coin 1 zero_le_one le_rfl) (coin 0 le_rfl zero_le_one) (coin (1 / 2) (by norm_num) (by norm_num))
    h1 h2 (by rw [hmix]; norm_num)
  refine ⟨_, _, coin (1 / 2) (by norm_num) (by norm_num), _, fun P _ => ?_, a, b, _, rfl, c⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hA0 : A = ∅ := by
    have h3 : (ENNReal.ofReal (1 / 2) • Measure.dirac true +
      ENNReal.ofReal (1 - 1 / 2) • Measure.dirac false : Measure Bool) A = 0 := h0
    have h5 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h5] at h3
    ext x
    cases x <;> simp [hA] at h3 ⊢ <;> tauto
  simp [hA0]

/-- **The first wording of the conjecture is stronger, and fails even when all laws have full
support.** The null is a fair coin, the alternatives give `true` the chance 1/4 or 3/4. A test
martingale has power one against both, though the even mixture of the two alternatives is the
null law, so that `0` lies in the span of the null minus the convex hull of the alternatives. -/
theorem converse_with_hull_fails : ∃ (P Q₁ Q₂ : ProbabilityMeasure Bool) (M : ℕ → (ℕ → Bool) → ℝ),
    (∀ x, (P : Measure Bool) {x} ≠ 0 ∧ (Q₁ : Measure Bool) {x} ≠ 0 ∧ (Q₂ : Measure Bool) {x} ≠ 0) ∧
    IsTestMartingale M {P} ∧ HasPowerOne M {Q₁, Q₂} ∧
    ∃ s ∈ spanNull {P}, ∃ q ∈ convexHull ℝ (signed '' {Q₁, Q₂}), s + q = 0 := by
  let f : Bool → ℝ := fun x => if x then 1 / 2 else 3 / 2
  let g : Bool → ℝ := fun x => if x then 3 / 2 else 1 / 2
  let P := coin (1 / 2) (by norm_num) (by norm_num)
  let Q₁ := coin (1 / 4) (by norm_num) (by norm_num)
  let Q₂ := coin (3 / 4) (by norm_num) (by norm_num)
  have hfp : ∀ x, 0 < f x := fun x => by cases x <;> norm_num [f]
  have hgp : ∀ x, 0 < g x := fun x => by cases x <;> norm_num [g]
  have hfm : Measurable f := measurable_of_finite f
  have hgm : Measurable g := measurable_of_finite g
  have mf : Martingale (prodBet f) dataFiltration (iid (P : Measure Bool)) :=
    prodBet_martingale hfm (C := 3 / 2) (fun x => by cases x <;> norm_num [f, abs_of_pos])
      (by rw [integral_coin]; norm_num [f])
  have mg : Martingale (prodBet g) dataFiltration (iid (P : Measure Bool)) :=
    prodBet_martingale hgm (C := 3 / 2) (fun x => by cases x <;> norm_num [g, abs_of_pos])
      (by rw [integral_coin]; norm_num [g])
  let M : ℕ → (ℕ → Bool) → ℝ := fun t ω => 1 / 2 * prodBet f t ω + 1 / 2 * prodBet g t ω
  have hpf : ∀ t ω, 0 < prodBet f t ω := fun t ω => prod_pos fun _ _ => hfp _
  have hpg : ∀ t ω, 0 < prodBet g t ω := fun t ω => prod_pos fun _ _ => hgp _
  have hMm : ∀ t, Measurable (M t) := fun t =>
    ((((prodBet_adapted hfm t).mono (dataFiltration.le t)).measurable.const_mul _).add
      (((prodBet_adapted hgm t).mono (dataFiltration.le t)).measurable.const_mul _))
  have hrate : 0 < 1 / 4 * Real.log (1 / 2) + 3 / 4 * Real.log (3 / 2) := by
    have h : 0 < Real.log (27 / 16) := Real.log_pos (by norm_num)
    have h' : Real.log (27 / 16) = Real.log (1 / 2) + 3 * Real.log (3 / 2) := by
      rw [show (27 : ℝ) / 16 = 1 / 2 * (3 / 2) ^ 3 by norm_num, Real.log_mul (by norm_num)
        (by norm_num), Real.log_pow]; norm_num
    linarith
  have hbd : ∀ x, 1 / 2 ≤ f x ∧ f x ≤ 3 / 2 ∧ 1 / 2 ≤ g x ∧ g x ≤ 3 / 2 := fun x => by
    cases x <;> norm_num [f, g]
  -- power one from one of the two halves
  have hhalf : ∀ (k : Bool → ℝ), Measurable k → (∀ x, 0 < k x) →
      (∀ t ω, 1 / 2 * prodBet k t ω ≤ M t ω) → ∀ (Q : ProbabilityMeasure Bool),
      0 < ∫ x, Real.log (k x) ∂(Q : Measure Bool) →
      Tendsto (fun t => ∫ ω, Real.log (M t ω) ∂(iid (Q : Measure Bool))) atTop atTop := by
    intro k hk hkp hle Q hr
    obtain ⟨C, hC⟩ : ∃ C, ∀ x, |Real.log (k x)| ≤ C :=
      ⟨max |Real.log (k true)| |Real.log (k false)|, fun x => by cases x <;> simp⟩
    refine tendsto_atTop_mono (f := fun t : ℕ => Real.log (1 / 2) +
      t * ∫ x, Real.log (k x) ∂(Q : Measure Bool)) (fun t => ?_)
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hr))
    obtain ⟨hi, hv⟩ := integral_log_prodBet hk hC hkp (Q : Measure Bool) t
    have hMpos : ∀ ω, 0 < M t ω := fun ω => by
      have := hpf t ω; have := hpg t ω; simp only [M]; positivity
    have hMi : Integrable (fun ω => Real.log (M t ω)) (iid (Q : Measure Bool)) := by
      refine Integrable.of_bound (Real.measurable_log.comp (hMm t)).aestronglyMeasurable
        (t * Real.log 2) (Eventually.of_forall fun ω => ?_)
      have hlo : ∀ (k : Bool → ℝ), (∀ x, 1 / 2 ≤ k x) → (1 / 2 : ℝ) ^ t ≤ prodBet k t ω := by
        intro k hk
        calc (1 / 2 : ℝ) ^ t = ∏ _i ∈ range t, (1 / 2 : ℝ) := by simp
          _ ≤ _ := by unfold prodBet; gcongr with i _; exact hk _
      have hup : ∀ (k : Bool → ℝ), (∀ x, 0 < k x) → (∀ x, k x ≤ 3 / 2) → prodBet k t ω ≤ 2 ^ t := by
        intro k h0 hk
        calc prodBet k t ω ≤ ∏ _i ∈ range t, (2 : ℝ) := by
              unfold prodBet; gcongr with i _
              · exact fun i _ => (h0 _).le
              · exact (hk _).trans (by norm_num)
          _ = _ := by simp
      have l1 := hlo f fun x => (hbd x).1
      have l2 := hlo g fun x => (hbd x).2.2.1
      have u1 := hup f hfp fun x => (hbd x).2.1
      have u2 := hup g hgp fun x => (hbd x).2.2.2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have : Real.log ((1 / 2) ^ t) ≤ Real.log (M t ω) :=
          Real.log_le_log (by positivity) (by simp only [M]; linarith)
        rw [Real.log_pow, one_div, Real.log_inv] at this; linarith
      · have : Real.log (M t ω) ≤ Real.log (2 ^ t) :=
          Real.log_le_log (hMpos ω) (by simp only [M]; linarith)
        rwa [Real.log_pow] at this
    calc Real.log (1 / 2) + t * ∫ x, Real.log (k x) ∂(Q : Measure Bool)
        = ∫ ω, (Real.log (1 / 2) + Real.log (prodBet k t ω)) ∂(iid (Q : Measure Bool)) := by
          rw [integral_add (integrable_const _) hi, hv]; simp
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).add hi) hMi fun ω => ?_
          have hp : 0 < prodBet k t ω := prod_pos fun _ _ => hkp _
          simp only
          rw [← Real.log_mul (by norm_num) hp.ne']
          exact Real.log_le_log (by positivity) (hle t ω)
  refine ⟨P, Q₁, Q₂, M, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hc : ∀ (p : ℝ) (h0 : 0 < p) (h1 : p < 1) x, (coin p h0.le h1.le : Measure Bool) {x} ≠ 0 := by
      intro p h0 h1 x
      change (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false :
        Measure Bool) {x} ≠ 0
      cases x <;> simp [h0, h1]
    exact fun x => ⟨hc _ (by norm_num) (by norm_num) x, hc _ (by norm_num) (by norm_num) x,
      hc _ (by norm_num) (by norm_num) x⟩
  · intro t ω; have := hpf t ω; have := hpg t ω; simp only [M]; positivity
  · intro ω; simp only [M, prodBet]; norm_num
  · intro P' hP'
    rw [Set.mem_singleton_iff] at hP'; subst hP'
    exact (mf.smul (1 / 2 : ℝ)).add (mg.smul (1 / 2 : ℝ))
  · intro Q hQ
    rcases hQ with rfl | hQ
    · refine hhalf f hfm hfp (fun t ω => ?_) _ ?_
      · have := hpg t ω; simp only [M]; linarith
      · rw [integral_coin]; simp only [f]; norm_num at hrate ⊢; linarith
    · rw [Set.mem_singleton_iff] at hQ; subst hQ
      refine hhalf g hgm hgp (fun t ω => ?_) _ ?_
      · have := hpf t ω; simp only [M]; linarith
      · rw [integral_coin]; simp only [g]; norm_num at hrate ⊢; linarith
  · refine ⟨-signed P, neg_mem (Submodule.subset_span ⟨P, rfl, rfl⟩),
      signed P, ?_, neg_add_cancel _⟩
    have hmix := signed_coin_mix (1 / 4) (3 / 4) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change signed (coin (1 / 2) _ _) ∈ _
    rw [hmix]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_image_of_mem signed (Set.mem_insert _ _)))
      (subset_convexHull ℝ _ (Set.mem_image_of_mem signed (Set.mem_insert_of_mem _ rfl))) (by norm_num) (by norm_num) (by norm_num)

end TestMartingale

#print axioms TestMartingale.converse_of_convex
#print axioms TestMartingale.converse_of_convex_any_filtration
#print axioms TestMartingale.converse_of_dominated
#print axioms TestMartingale.power_one_in_span
#print axioms TestMartingale.conjecture_fails
#print axioms TestMartingale.converse_with_hull_fails
