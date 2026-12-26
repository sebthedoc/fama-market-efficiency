import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! Exponential Weights in strong coordination games: the lock-in time is integrable.
D'Andrea, Gensbittel, Renault, arXiv 2407.06676v2, Section 7, item 3. -/
open MeasureTheory Finset ProbabilityTheory
open scoped BigOperators ENNReal

section generic
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- the first `t` profiles of the path -/
def past (a : ℕ → Ω → A) (t : ℕ) (ω : Ω) : Fin t → A := fun s => a s ω

omit [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma past_succ (a : ℕ → Ω → A) (t : ℕ) (ω : Ω) :
    past a (t+1) ω = Fin.snoc (α := fun _ => A) (past a t ω) (a t ω) := by
  funext s
  refine Fin.lastCases ?_ (fun j => ?_) s
  · simp [past]
  · simp [past]

omit [IsProbabilityMeasure μ] [Fintype A] [MeasurableSingletonClass A] in
lemma meas_past {a : ℕ → Ω → A} (ha : ∀ t, Measurable (a t)) (t : ℕ) : Measurable (past a t) :=
  measurable_pi_iff.2 fun s => ha s

lemma int_fin {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → B} (hX : Measurable X) (f : B → ℝ) :
    ∫ ω, f (X ω) ∂μ = ∑ b, μ.real {ω | X ω = b} * f b := by
  have hf : Measurable f := measurable_of_finite f
  have : IsProbabilityMeasure (μ.map X) := inferInstance
  rw [← integral_map (f := f) hX.aemeasurable hf.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hX (measurableSet_singleton b)]
  rfl

lemma intble_fin {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {X : Ω → B} (hX : Measurable X) (f : B → ℝ) : Integrable (fun ω => f (X ω)) μ := by
  have : IsProbabilityMeasure (μ.map X) := inferInstance
  exact (Integrable.of_finite (μ := μ.map X) (f := f)).comp_measurable hX

variable {a : ℕ → Ω → A} (ha : ∀ t, Measurable (a t))
  {P : (t : ℕ) → (Fin t → A) → A → ℝ}
  (hP : ∀ t (h : Fin t → A) (b : A),
    μ.real {ω | past a t ω = h ∧ a t ω = b} = μ.real {ω | past a t ω = h} * P t h b)

include ha hP in
/-- averaging over the next profile -/
lemma one_step (t : ℕ) (F : (Fin t → A) → A → ℝ) :
    ∫ ω, F (past a t ω) (a t ω) ∂μ = ∫ ω, ∑ b, P t (past a t ω) b * F (past a t ω) b ∂μ := by
  have h1 := int_fin (μ := μ) (X := fun ω => (past a t ω, a t ω))
    ((meas_past ha t).prodMk (ha t)) (fun x => F x.1 x.2)
  have h2 := int_fin (μ := μ) (X := past a t) (meas_past ha t)
    (fun h => ∑ b, P t h b * F h b)
  simp only at h1 h2
  rw [h1, h2, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have : {ω | (past a t ω, a t ω) = (h, b)} = {ω | past a t ω = h ∧ a t ω = b} := by
    ext ω; simp
  rw [this, hP]; ring

variable {U d : (t : ℕ) → (Fin t → A) → ℝ} {miss : (t : ℕ) → (Fin t → A) → A → Prop}
  (hU : ∀ t h, 0 ≤ U t h)
  (hP0 : ∀ t h b, 0 ≤ P t h b)
  (hdrift : ∀ t h, ∑ b, P t h b * U (t+1) (Fin.snoc (α := fun _ => A) h b) ≤ U t h - d t h)

include ha hP hdrift in
lemma step_ineq (t : ℕ) (χ : (Fin t → A) → ℝ) (hχ : ∀ h, 0 ≤ χ h) :
    ∫ ω, χ (past a t ω) * U (t+1) (past a (t+1) ω) ∂μ ≤
      ∫ ω, χ (past a t ω) * U t (past a t ω) ∂μ - ∫ ω, χ (past a t ω) * d t (past a t ω) ∂μ := by
  have h1 := one_step (μ := μ) ha hP t (fun h b => χ h * U (t+1) (Fin.snoc (α := fun _ => A) h b))
  simp only [← past_succ] at h1
  rw [h1, ← integral_sub (intble_fin (meas_past ha t) fun h => χ h * U t h)
    (intble_fin (meas_past ha t) fun h => χ h * d t h)]
  refine integral_mono (intble_fin (meas_past ha t)
      fun h => ∑ b, P t h b * (χ h * U (t+1) (Fin.snoc (α := fun _ => A) h b)))
    (intble_fin (meas_past ha t) fun h => χ h * U t h - χ h * d t h) fun ω => ?_
  have := mul_le_mul_of_nonneg_left (hdrift t (past a t ω)) (hχ (past a t ω))
  calc _ = χ (past a t ω) * ∑ b, P t (past a t ω) b *
        U (t+1) (Fin.snoc (α := fun _ => A) (past a t ω) b) := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ ≤ _ := by simpa [mul_sub] using this

include ha hP hdrift hU in
lemma sum_d (N : ℕ) : ∑ t ∈ range N, ∫ ω, d t (past a t ω) ∂μ ≤ U 0 Fin.elim0 := by
  have key : ∀ N, ∑ t ∈ range N, ∫ ω, d t (past a t ω) ∂μ + ∫ ω, U N (past a N ω) ∂μ
      ≤ U 0 Fin.elim0 := by
    intro N
    induction N with
    | zero =>
      have : ∀ ω, past a 0 ω = Fin.elim0 := fun ω => funext fun s => s.elim0
      simp [this]
    | succ n ih =>
      rw [sum_range_succ]
      have := step_ineq (μ := μ) ha hP hdrift n (fun _ => 1) (fun _ => zero_le_one)
      simp only [one_mul] at this
      linarith
  have h0 : 0 ≤ ∫ ω, U N (past a N ω) ∂μ := integral_nonneg fun ω => hU _ _
  linarith [key N]

variable {C : ℝ} (hd : ∀ t h, 0 ≤ d t h)
  (hmin : ∀ t h, min 1 (U t h) ≤ C * d t h)
  (hmiss : ∀ t h [DecidablePred (miss t h)], ∑ b, (if miss t h b then P t h b else 0) ≤ d t h)

include ha hP hdrift hU hmin hmiss in
lemma tail_fin (t N : ℕ) :
    μ.real {ω | ∃ s, t ≤ s ∧ s < t + N ∧ miss s (past a s ω) (a s ω)} ≤
      C * ∫ ω, d t (past a t ω) ∂μ := by
  classical
  let χ : (s : ℕ) → t ≤ s → (Fin s → A) → ℝ :=
    fun s hs h => if U t (fun i : Fin t => h (Fin.castLE hs i)) ≤ 1 then 1 else 0
  have χ0 : ∀ s hs h, 0 ≤ χ s hs h := by intro s hs h; simp only [χ]; split_ifs <;> norm_num
  let I : Ω → ℝ := fun ω => if U t (past a t ω) ≤ 1 then 1 else 0
  have hI : ∀ s hs ω, χ s hs (past a s ω) = I ω := fun s hs ω => rfl
  -- summed drift on the event that `U_t ≤ 1`
  have tele : ∀ N, ∑ j ∈ range N, ∫ ω, I ω * d (t+j) (past a (t+j) ω) ∂μ
      + ∫ ω, I ω * U (t+N) (past a (t+N) ω) ∂μ ≤ ∫ ω, I ω * U t (past a t ω) ∂μ := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have := step_ineq (μ := μ) ha hP hdrift (t+n) (χ (t+n) (by omega)) (χ0 _ _)
      simp only [hI] at this
      have e : t + (n+1) = t + n + 1 := rfl
      rw [e]; linarith
  have missbd : ∀ j, μ.real {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)}
      ≤ ∫ ω, I ω * d (t+j) (past a (t+j) ω) ∂μ := by
    intro j
    have h1 := one_step (μ := μ) ha hP (t+j)
      (fun h b => χ (t+j) (by omega) h * if miss (t+j) h b then 1 else 0)
    simp only [hI] at h1
    have hset : MeasurableSet {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)} := by
      have m1 : MeasurableSet {ω | U t (past a t ω) ≤ 1} :=
        (meas_past ha t) (Set.toFinite {h | U t h ≤ 1}).measurableSet
      have m2 : MeasurableSet {ω | miss (t+j) (past a (t+j) ω) (a (t+j) ω)} :=
        ((meas_past ha (t+j)).prodMk (ha (t+j)))
          (Set.toFinite {x : (Fin (t+j) → A) × A | miss (t+j) x.1 x.2}).measurableSet
      exact m1.inter m2
    have h2 : μ.real {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)}
        = ∫ ω, I ω * (if miss (t+j) (past a (t+j) ω) (a (t+j) ω) then 1 else 0) ∂μ := by
      rw [← integral_indicator_one hset]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator, Set.mem_setOf_eq, I, Pi.one_apply]
      by_cases p : U t (past a t ω) ≤ 1 <;>
        by_cases q : miss (t+j) (past a (t+j) ω) (a (t+j) ω) <;> simp [p, q]
    rw [h2, h1]
    refine integral_mono (intble_fin (meas_past ha (t+j)) fun h => ∑ b, P (t+j) h b *
        (χ (t+j) (by omega) h * if miss (t+j) h b then 1 else 0))
      (intble_fin (meas_past ha (t+j)) fun h => χ (t+j) (by omega) h * d (t+j) h) fun ω => ?_
    have := mul_le_mul_of_nonneg_left (hmiss (t+j) (past a (t+j) ω)) (χ0 (t+j) (by omega) (past a (t+j) ω))
    rw [hI] at this
    refine le_trans (le_of_eq ?_) this
    simp only
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hB : MeasurableSet {ω | ¬ U t (past a t ω) ≤ 1} :=
    (meas_past ha t) (Set.toFinite {h | ¬ U t h ≤ 1}).measurableSet
  have hsub : {ω | ∃ s, t ≤ s ∧ s < t + N ∧ miss s (past a s ω) (a s ω)} ⊆
      {ω | ¬ U t (past a t ω) ≤ 1} ∪ ⋃ j ∈ range N,
        {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)} := by
    rintro ω ⟨s, h1, h2, h3⟩
    by_cases p : U t (past a t ω) ≤ 1
    · right
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      simp only [Set.mem_iUnion]
      exact ⟨j, by simpa using h2, p, h3⟩
    · left; exact p
  have hBr : μ.real {ω | ¬ U t (past a t ω) ≤ 1} = ∫ ω, (1 - I ω) ∂μ := by
    rw [← integral_indicator_one hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq, I, Pi.one_apply]
    by_cases p : U t (past a t ω) ≤ 1 <;> simp [p]
  have hlast : 0 ≤ ∫ ω, I ω * U (t+N) (past a (t+N) ω) ∂μ :=
    integral_nonneg fun ω => mul_nonneg (χ0 t le_rfl (past a t ω)) (hU _ _)
  calc _ ≤ μ.real ({ω | ¬ U t (past a t ω) ≤ 1} ∪ ⋃ j ∈ range N,
        {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)}) :=
          measureReal_mono hsub
    _ ≤ μ.real {ω | ¬ U t (past a t ω) ≤ 1} + ∑ j ∈ range N,
        μ.real {ω | U t (past a t ω) ≤ 1 ∧ miss (t+j) (past a (t+j) ω) (a (t+j) ω)} :=
          (measureReal_union_le _ _).trans (by gcongr; exact measureReal_biUnion_finset_le _ _)
    _ ≤ ∫ ω, (1 - I ω) ∂μ + ∫ ω, I ω * U t (past a t ω) ∂μ := by
          rw [hBr]; gcongr
          exact (sum_le_sum fun j _ => missbd j).trans (by linarith [tele N])
    _ = ∫ ω, min 1 (U t (past a t ω)) ∂μ := by
          rw [← integral_add (intble_fin (meas_past ha t) fun h => 1 - if U t h ≤ 1 then (1:ℝ) else 0)
            (intble_fin (meas_past ha t) fun h => (if U t h ≤ 1 then (1:ℝ) else 0) * U t h)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [I]
          split_ifs with p
          · rw [min_eq_right p]; ring
          · rw [min_eq_left (le_of_not_ge p)]; ring
    _ ≤ ∫ ω, C * d t (past a t ω) ∂μ :=
          integral_mono (intble_fin (meas_past ha t) fun h => min 1 (U t h))
            (intble_fin (meas_past ha t) fun h => C * d t h) fun ω => hmin _ _
    _ = _ := integral_const_mul _ _

include ha hP hdrift hU hmin hmiss in
lemma tail_all (t : ℕ) :
    μ {ω | ∃ s, t ≤ s ∧ miss s (past a s ω) (a s ω)} ≤
      ENNReal.ofReal (C * ∫ ω, d t (past a t ω) ∂μ) := by
  have e : {ω | ∃ s, t ≤ s ∧ miss s (past a s ω) (a s ω)} =
      ⋃ N, {ω | ∃ s, t ≤ s ∧ s < t + N ∧ miss s (past a s ω) (a s ω)} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨s+1, s, h1, by omega, h2⟩
    · rintro ⟨N, s, h1, _, h2⟩; exact ⟨s, h1, h2⟩
  have mono : Monotone fun N => {ω | ∃ s, t ≤ s ∧ s < t + N ∧ miss s (past a s ω) (a s ω)} := by
    rintro N M h ω ⟨s, h1, h2, h3⟩; exact ⟨s, h1, by omega, h3⟩
  rw [e, mono.measure_iUnion]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (tail_fin ha hP hU hdrift hmin hmiss t N)

include ha hP hdrift hU hmin hmiss hd in
/-- If the number `T ω` exceeds `t` only when a miss happens at or after `t`,
its mean is at most `C * U_0`. -/
lemma mean_bound (hC : 0 ≤ C) (T : Ω → ℕ)
    (hT : ∀ ω t, t < T ω → ∃ s, t ≤ s ∧ miss s (past a s ω) (a s ω)) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (C * U 0 Fin.elim0) := by
  classical
  let B : ℕ → Set Ω := fun t => {ω | ∃ s, t ≤ s ∧ miss s (past a s ω) (a s ω)}
  have hB : ∀ t, MeasurableSet (B t) := by
    intro t
    have : B t = ⋃ s, ⋃ (_ : t ≤ s), {ω | miss s (past a s ω) (a s ω)} := by
      ext ω; simp [B]
    rw [this]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
    exact ((meas_past ha s).prodMk (ha s))
          (Set.toFinite {x : (Fin s → A) × A | miss s x.1 x.2}).measurableSet
  have h1 : ∀ ω, (T ω : ℝ≥0∞) ≤ ∑' t, (B t).indicator 1 ω := by
    intro ω
    calc (T ω : ℝ≥0∞) = ∑ t ∈ range (T ω), 1 := by simp
      _ = ∑ t ∈ range (T ω), (B t).indicator 1 ω := by
          refine sum_congr rfl fun t ht => ?_
          rw [Set.indicator_of_mem (show ω ∈ B t from hT ω t (by simpa using ht))]; rfl
      _ ≤ _ := ENNReal.sum_le_tsum _
  calc _ ≤ ∫⁻ ω, ∑' t, (B t).indicator 1 ω ∂μ := lintegral_mono h1
    _ = ∑' t, μ (B t) := by
        rw [lintegral_tsum fun t => (measurable_one.indicator (hB t)).aemeasurable]
        simp [lintegral_indicator_one (hB _)]
    _ ≤ ∑' t, ENNReal.ofReal (C * ∫ ω, d t (past a t ω) ∂μ) :=
        ENNReal.tsum_le_tsum fun t => tail_all ha hP hU hdrift hmin hmiss t
    _ ≤ _ := by
        refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun t _ =>
          mul_nonneg hC (integral_nonneg fun ω => hd _ _), ← mul_sum]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (sum_d ha hP hU hdrift N) hC)
end generic


section step
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype S] [DecidableEq S]

/-- all players other than `i` play `k` in the profile `a` -/
def others (a : ι → S) (i : ι) (k : S) : Prop := ∀ j, j ≠ i → a j = k

instance (a : ι → S) (i : ι) (k : S) : Decidable (others a i k) :=
  inferInstanceAs (Decidable (∀ j, j ≠ i → a j = k))

omit [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] in
lemma others_unique {a : ι → S} {i : ι} {k l : S} (h : others a i k) (h' : others a i l) : k = l := by
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← h j hj, h' j hj]

/-- the factor by which player `i`'s weight on `k` grows after the profile `a` -/
noncomputable def fac (g : ι → S → ℝ) (a : ι → S) (i : ι) (k : S) : ℝ :=
  if others a i k then Real.exp (g i k) else 1

/-- the next mixed action -/
noncomputable def nxt (g p : ι → S → ℝ) (a : ι → S) (i : ι) (k : S) : ℝ :=
  p i k * fac g a i k / ∑ l, p i l * fac g a i l

/-- probability of the profile `a` -/
def pr (p : ι → S → ℝ) (a : ι → S) : ℝ := ∏ i, p i (a i)

/-- probability that all play `k` -/
def qq (p : ι → S → ℝ) (k : S) : ℝ := ∏ i, p i k

variable {g p : ι → S → ℝ} (hg : ∀ i k, 0 < g i k) (hp : ∀ i k, 0 < p i k) (hs : ∀ i, ∑ k, p i k = 1)

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype S] [DecidableEq S] in
lemma prod_bound (s : Finset ι) (x : ι → ℝ) {A : ℝ} (hx : ∀ i, 0 ≤ x i) (hA : ∀ i, x i ≤ A) (hA0 : 0 ≤ A) :
    ∏ i ∈ s, (1 + x i) ≤ 1 + (1 + A) ^ s.card * ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
    have h1 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
    have h2 : (1:ℝ) ≤ (1 + A) ^ s.card := one_le_pow₀ (by linarith)
    have h3 := hx i
    have h4 := hA i
    have h5 : (1 + A) ^ (s.card + 1) = (1 + A) ^ s.card * (1 + A) := pow_succ _ _
    set c := (1 + A) ^ s.card
    set T := ∑ i ∈ s, x i
    calc (1 + x i) * ∏ i ∈ s, (1 + x i) ≤ (1 + x i) * (1 + c * T) := by gcongr
      _ = 1 + x i + c * T * (1 + x i) := by ring
      _ ≤ 1 + x i + c * T * (1 + A) := by gcongr
      _ ≤ _ := by
        rw [h5]
        have : x i ≤ c * (1 + A) * x i := by
          have : 1 ≤ c * (1 + A) := by nlinarith
          nlinarith
        nlinarith

include hp hs in
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] [DecidableEq S] in
lemma p_le_one (i : ι) (k : S) : p i k ≤ 1 := by
  rw [← hs i]; exact single_le_sum (f := p i) (fun l _ => (hp i l).le) (mem_univ k)

include hs in
omit [Fintype ι] [DecidableEq ι] in
/-- the normaliser, when the others all play `k` -/
lemma norm_of_others [DecidableEq ι] [Fintype ι] {a : ι → S} {i : ι} {k : S} (h : others a i k) :
    ∑ l, p i l * fac g a i l = 1 + (Real.exp (g i k) - 1) * p i k := by
  have : ∀ l, p i l * fac g a i l = p i l + if l = k then (Real.exp (g i k) - 1) * p i k else 0 := by
    intro l
    by_cases e : l = k
    · subst e; simp [fac, h]; ring
    · have : ¬ others a i l := fun h' => e (others_unique h' h)
      simp [fac, this, e]
  simp_rw [this, sum_add_distrib, hs, sum_ite_eq' univ k]
  simp

include hs in
lemma norm_of_not {a : ι → S} {i : ι} (h : ∀ k, ¬ others a i k) :
    ∑ l, p i l * fac g a i l = 1 := by
  simp [fac, h, hs]

/-- `1/q'` over `1/q` for the action `k0`, player by player -/
noncomputable def ff (g p : ι → S → ℝ) (k0 : S) (a : ι → S) (i : ι) : ℝ :=
  (∑ l, p i l * fac g a i l) / fac g a i k0

omit [Nontrivial ι] in
lemma fac_pos (a : ι → S) (i : ι) (k : S) : 0 < fac g a i k := by
  unfold fac; split_ifs <;> positivity

include hp in
lemma norm_pos [Nonempty S] (a : ι → S) (i : ι) : 0 < ∑ l, p i l * fac g a i l :=
  sum_pos (fun l _ => mul_pos (hp i l) (fac_pos a i l)) univ_nonempty

include hp in
lemma qq_nxt [Nonempty S] (k0 : S) (a : ι → S) :
    1 / qq (nxt g p a) k0 = 1 / qq p k0 * ∏ i, ff g p k0 a i := by
  unfold qq nxt ff
  rw [one_div, one_div, ← prod_inv_distrib, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h1 := (hp i k0).ne'
  have h2 := (fac_pos (g := g) a i k0).ne'
  have h3 := (norm_pos (g := g) hp a i).ne'
  field_simp

variable {A β : ℝ} (hA : ∀ i k, Real.exp (g i k) - 1 ≤ A) (hA0 : 0 ≤ A) (hβ0 : 0 < β)
  (hβ : ∀ i k, β ≤ 1 - Real.exp (- g i k))

/-- the gain term -/
noncomputable def xx (A : ℝ) (p : ι → S → ℝ) (k0 : S) (a : ι → S) (i : ι) : ℝ :=
  A * ∑ k ∈ univ.erase k0, if others a i k then p i k else 0

include hp hs hA0 in
lemma xx_bd (k0 : S) (a : ι → S) (i : ι) : 0 ≤ xx A p k0 a i ∧ xx A p k0 a i ≤ A := by
  have h0 : 0 ≤ ∑ k ∈ univ.erase k0, if others a i k then p i k else 0 :=
    sum_nonneg fun k _ => by split_ifs; exacts [(hp i k).le, le_rfl]
  have h1 : ∑ k ∈ univ.erase k0, (if others a i k then p i k else 0) ≤ 1 := by
    rw [← hs i]
    refine (sum_le_sum fun k _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun k _ _ => (hp i k).le)
    split_ifs; exacts [le_rfl, (hp i k).le]
  exact ⟨mul_nonneg hA0 h0, mul_le_of_le_one_right hA0 h1⟩

include hp hs hβ in
lemma ff_k0 {k0 : S} {a : ι → S} {i : ι} (h : others a i k0) :
    ff g p k0 a i ≤ 1 - β * (1 - p i k0) := by
  unfold ff
  rw [norm_of_others hs h]
  simp only [fac, h, if_true]
  have h1 := hβ i k0
  have h2 := p_le_one hp hs i k0
  rw [Real.exp_neg] at h1
  have h3 := Real.exp_pos (g i k0)
  have : (1 + (Real.exp (g i k0) - 1) * p i k0) / Real.exp (g i k0)
      = 1 - (1 - (Real.exp (g i k0))⁻¹) * (1 - p i k0) := by field_simp; ring
  rw [this]
  nlinarith

include hp hs hA hA0 hβ0 hβ in
lemma ff_le (k0 : S) (a : ι → S) (i : ι) : ff g p k0 a i ≤ 1 + xx A p k0 a i := by
  have hx := (xx_bd hp hs hA0 k0 a i).1
  by_cases h : ∃ k, others a i k
  · obtain ⟨k, hk⟩ := h
    by_cases e : k = k0
    · subst e
      have := ff_k0 hp hs hβ hk
      have := p_le_one hp hs i k
      nlinarith
    · have hn : ¬ others a i k0 := fun h' => e (others_unique hk h')
      have hxx : xx A p k0 a i = A * p i k := by
        unfold xx
        congr 1
        rw [sum_eq_single_of_mem k (by simp [e])]
        · simp [hk]
        · intro l _ hl
          rw [if_neg fun h' => hl (others_unique h' hk)]
      unfold ff
      rw [norm_of_others hs hk, hxx]
      simp only [fac, hn, if_false, div_one]
      nlinarith [hA i k, hp i k]
  · push Not at h
    unfold ff
    rw [norm_of_not hs h]
    simp [fac, h k0, hx]

include hp hs hA hA0 hβ0 hβ in
lemma prod_ff [Nonempty S] (k0 : S) (a : ι → S) (j : ι) :
    ∏ i, ff g p k0 a i ≤ 1 + (1 + A) ^ Fintype.card ι * ∑ i, xx A p k0 a i
      - (if others a j k0 then β * (1 - p j k0) else 0) := by
  have hx := fun i => xx_bd (k0 := k0) (a := a) hp hs hA0 i
  have f0 : ∀ i, 0 ≤ ff g p k0 a i := fun i =>
    (div_pos (norm_pos hp a i) (fac_pos a i k0)).le
  have hP := prod_bound univ (fun i => xx A p k0 a i) (fun i => (hx i).1) (fun i => (hx i).2) hA0
  rw [card_univ] at hP
  have hle := fun i => ff_le (g := g) hp hs hA hA0 hβ0 hβ k0 a i
  split_ifs with h
  · have hj := ff_k0 hp hs hβ h
    rw [← mul_prod_erase univ _ (mem_univ j)] at hP ⊢
    have h1 : ∏ i ∈ univ.erase j, ff g p k0 a i ≤ ∏ i ∈ univ.erase j, (1 + xx A p k0 a i) :=
      prod_le_prod₀ (fun i _ => f0 i) fun i _ => hle i
    have h2 : 1 ≤ ∏ i ∈ univ.erase j, (1 + xx A p k0 a i) :=
      one_le_prod₀ fun i _ => by linarith [(hx i).1]
    have h3 : 0 ≤ ∏ i ∈ univ.erase j, ff g p k0 a i := prod_nonneg fun i _ => f0 i
    set R := ∏ i ∈ univ.erase j, (1 + xx A p k0 a i)
    have h4 : 0 ≤ β * (1 - p j k0) := mul_nonneg hβ0.le (by linarith [p_le_one hp hs j k0])
    calc _ ≤ ff g p k0 a j * R := mul_le_mul_of_nonneg_left h1 (f0 j)
      _ ≤ (1 - β * (1 - p j k0)) * R := mul_le_mul_of_nonneg_right hj (by linarith)
      _ ≤ (1 + xx A p k0 a j) * R - β * (1 - p j k0) := by nlinarith [(hx j).1]
      _ ≤ _ := by linarith
  · rw [sub_zero]
    exact (prod_le_prod₀ (fun i _ => f0 i) fun i _ => hle i).trans hP

include hs in
omit [Nontrivial ι] in
lemma sum_pr : ∑ a, pr p a = 1 := by
  have := (Finset.prod_univ_sum (fun _ : ι => (univ : Finset S)) (fun i k => p i k))
  rw [Fintype.piFinset_univ] at this
  unfold pr; rw [← this]; simp [hs]

include hs in
omit [Nontrivial ι] in
lemma sum_others (i : ι) (k : S) :
    ∑ a, pr p a * (if others a i k then p i k else 0) = qq p k := by
  have := (Finset.prod_univ_sum (fun _ : ι => (univ : Finset S))
    (fun j b => if j = i then p j b else if b = k then p j b else 0))
  rw [Fintype.piFinset_univ] at this
  have e : ∀ a : ι → S, pr p a * (if others a i k then p i k else 0) =
      p i k * ∏ j, (if j = i then p j (a j) else if a j = k then p j (a j) else 0) := by
    intro a
    split_ifs with h
    · rw [mul_comm]; congr 1
      exact prod_congr rfl fun j _ => by
        by_cases c : j = i <;> simp [c, h j]
    · unfold others at h; push Not at h
      obtain ⟨j, h1, h2⟩ := h
      rw [prod_eq_zero (mem_univ j) (by simp [h1, h2])]; simp
  simp_rw [e]
  rw [← mul_sum, ← this, qq, ← mul_prod_erase univ (fun j => p j k) (mem_univ i),
    ← mul_prod_erase univ _ (mem_univ i)]
  simp only [if_true, hs, one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [mem_erase] at hj
  simp [hj.1]

omit [DecidableEq ι] [Nontrivial ι] [Fintype S] [DecidableEq S] in
lemma one_sub_prod (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have := prod_le_one₀ (s := s) (fun i _ => h0 i) (fun i _ => h1 i)
    have := prod_nonneg (s := s) (fun i _ => h0 i)
    nlinarith [h0 i, h1 i]

/-- mean of `1/q'` for a most likely action `k0` -/
lemma mean_inv [Nonempty S] (hp : ∀ i k, 0 < p i k) (hs : ∀ i, ∑ k, p i k = 1)
    (hA : ∀ i k, Real.exp (g i k) - 1 ≤ A) (hA0 : 0 ≤ A) (hβ0 : 0 < β)
    (hβ : ∀ i k, β ≤ 1 - Real.exp (- g i k)) (k0 : S) (j : ι) :
    ∑ a, pr p a * (1 / qq (nxt g p a) k0) ≤ 1 / qq p k0 +
      (1 + A) ^ Fintype.card ι * (Fintype.card ι * A) * (∑ k ∈ univ.erase k0, qq p k) / qq p k0
      - β * (1 / p j k0 - 1) := by
  have q0 : 0 < qq p k0 := prod_pos fun i _ => hp i k0
  have pr0 : ∀ a, 0 ≤ pr p a := fun a => prod_nonneg fun i _ => (hp i _).le
  set c := (1 + A) ^ Fintype.card ι
  have h1 : ∀ a, pr p a * (1 / qq (nxt g p a) k0) ≤ 1 / qq p k0 * (pr p a
      + c * ∑ i, A * ∑ k ∈ univ.erase k0, pr p a * (if others a i k then p i k else 0)
      - β * (1 / p j k0 - 1) * (pr p a * (if others a j k0 then p j k0 else 0))) := by
    intro a
    rw [qq_nxt hp]
    have := prod_ff (g := g) hp hs hA hA0 hβ0 hβ k0 a j
    have hj := hp j k0
    have e1 : (if others a j k0 then β * (1 - p j k0) else 0) =
        β * (1 / p j k0 - 1) * (if others a j k0 then p j k0 else 0) := by
      split_ifs
      · field_simp
      · simp
    have e2 : ∑ i, A * ∑ k ∈ univ.erase k0, pr p a * (if others a i k then p i k else 0) =
        pr p a * ∑ i, xx A p k0 a i := by
      unfold xx; rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]; ring
    rw [e2]
    rw [e1] at this
    have h := mul_le_mul_of_nonneg_left this (mul_nonneg (pr0 a) (one_div_pos.2 q0).le)
    calc _ = pr p a * (1 / qq p k0) * ∏ i, ff g p k0 a i := by ring
      _ ≤ _ := h
      _ = _ := by ring
  refine (sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_pr hs, ← mul_sum, ← mul_sum, sum_others hs,
    sum_comm]
  have : ∀ i : ι, ∑ a, A * ∑ k ∈ univ.erase k0, pr p a * (if others a i k then p i k else 0)
      = A * ∑ k ∈ univ.erase k0, qq p k := by
    intro i
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun k _ => sum_others hs i k
  simp_rw [this]
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- the largest probability of a unanimous profile -/
noncomputable def qmax [Nonempty S] (p : ι → S → ℝ) : ℝ := univ.sup' univ_nonempty (qq p)

/-- constants -/
noncomputable def cC (ι : Type*) [Fintype ι] (A : ℝ) : ℝ := (1 + A) ^ Fintype.card ι * (Fintype.card ι * A)
noncomputable def cκ (ι : Type*) [Fintype ι] (β : ℝ) : ℝ := 2 * Fintype.card ι / β
noncomputable def cM (ι S : Type*) [Fintype ι] [Fintype S] (A β : ℝ) : ℝ :=
  (1 + (Fintype.card S * cC ι A + 1) / β) ^ Fintype.card ι
noncomputable def cK (ι S : Type*) [Fintype ι] [Fintype S] (A β : ℝ) : ℝ :=
  (2 * Fintype.card S * cC ι A + 1) * Real.exp (cκ ι β * cM ι S A β)
/-- the function that falls on average -/
noncomputable def V (ι S : Type*) [Fintype ι] [Fintype S] (A β z : ℝ) : ℝ :=
  z - cK ι S A β * Real.exp (- cκ ι β * z)

set_option maxHeartbeats 800000 in
/-- One step: `V (1/qmax)` falls on average by at least `1 - qmax`. -/
theorem drift [Nonempty S] (hp : ∀ i k, 0 < p i k) (hs : ∀ i, ∑ k, p i k = 1)
    (hA : ∀ i k, Real.exp (g i k) - 1 ≤ A) (hA0 : 0 ≤ A) (hβ0 : 0 < β)
    (hβ : ∀ i k, β ≤ 1 - Real.exp (- g i k)) :
    ∑ a, pr p a * V ι S A β (1 / qmax (nxt g p a)) ≤ V ι S A β (1 / qmax p) - (1 - qmax p) := by
  obtain ⟨k0, -, hk0⟩ := exists_mem_eq_sup' (univ_nonempty (α := S)) (qq p)
  have hq : qmax p = qq p k0 := hk0
  have hmax : ∀ k, qq p k ≤ qq p k0 := fun k => hk0 ▸ le_sup' (qq p) (mem_univ k)
  rw [hq]
  have pr0 : ∀ a, 0 ≤ pr p a := fun a => prod_nonneg fun i _ => (hp i _).le
  have q0 : 0 < qq p k0 := prod_pos fun i _ => hp i k0
  have q1 : qq p k0 ≤ 1 := prod_le_one₀ (fun i _ => (hp i k0).le) fun i _ => p_le_one hp hs i k0
  have nx : ∀ a i k, 0 < nxt g p a i k := fun a i k =>
    div_pos (mul_pos (hp i k) (fac_pos a i k)) (norm_pos hp a i)
  have qn : ∀ a, 0 < qq (nxt g p a) k0 := fun a => prod_pos fun i _ => nx a i k0
  have hz : ∀ a, 1 / qmax (nxt g p a) ≤ 1 / qq (nxt g p a) k0 := fun a =>
    one_div_le_one_div_of_le (qn a) (le_sup' (qq (nxt g p a)) (mem_univ k0))
  set q := qq p k0 with hqdef
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set m : ℝ := ((Fintype.card S : ℕ) : ℝ) with hm
  have m1 : 1 ≤ m := by rw [hm]; exact_mod_cast Fintype.card_pos
  set c := cC ι A with hc
  have c0 : 0 ≤ c := by rw [hc]; unfold cC; positivity
  set κ := cκ ι β with hκ
  have κ0 : 0 < κ := by rw [hκ]; unfold cκ; positivity
  set M := cM ι S A β with hM
  set K := cK ι S A β with hK
  have K0 : 0 < K := by rw [hK]; unfold cK; positivity
  -- the sum of the other unanimous profiles
  set R := ∑ k ∈ univ.erase k0, qq p k with hR
  have R1 : R ≤ 1 - q := by
    have h1 : ∑ k, qq p k ≤ 1 := by
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      rw [← hs i]
      refine sum_le_sum fun k _ => ?_
      rw [qq, ← mul_prod_erase univ _ (mem_univ i)]
      exact mul_le_of_le_one_right (hp i k).le
        (prod_le_one₀ (fun j _ => (hp j k).le) fun j _ => p_le_one hp hs j k)
    rw [← add_sum_erase univ _ (mem_univ k0)] at h1
    linarith
  have R2 : R ≤ m * q := by
    calc R ≤ ∑ k ∈ univ.erase k0, q := sum_le_sum fun k _ => hmax k
      _ ≤ ∑ _k : S, q := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => q0.le
      _ = m * q := by simp [hm]
  have mean : ∀ j, ∑ a, pr p a * (1 / qmax (nxt g p a)) ≤ 1 / q + c * R / q - β * (1 / p j k0 - 1) := by
    intro j
    exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hz a) (pr0 a)).trans
      (mean_inv hp hs hA hA0 hβ0 hβ k0 j)
  -- part (2)
  have expo : Real.exp (-κ * (1 / q)) * (1 + (1 - q)) ≤
      ∑ a, pr p a * Real.exp (-κ * (1 / qmax (nxt g p a))) := by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset ι), (1 - q) / n ≤ 1 - p j k0 := by
      refine exists_le_of_sum_le univ_nonempty ?_
      have := one_sub_prod univ (fun i => p i k0) (fun i => (hp i k0).le) fun i => p_le_one hp hs i k0
      rw [sum_const, card_univ, nsmul_eq_mul, ← hn, mul_div_cancel₀ _ n0.ne']
      exact this
    set b : ι → S := fun _ => k0
    have hoth : ∀ i, others b i k0 := fun i j _ => rfl
    have f0 : ∀ i, 0 ≤ ff g p k0 b i := fun i => (div_pos (norm_pos hp b i) (fac_pos b i k0)).le
    have f1 : ∀ i, ff g p k0 b i ≤ 1 := fun i => by
      have := ff_k0 hp hs hβ (hoth i)
      have := p_le_one hp hs i k0
      nlinarith
    have hprod : ∏ i, ff g p k0 b i ≤ 1 - β * ((1 - q) / n) := by
      rw [← mul_prod_erase univ _ (mem_univ j)]
      refine (mul_le_of_le_one_right (f0 j) (prod_le_one₀ (fun i _ => f0 i) fun i _ => f1 i)).trans ?_
      have := ff_k0 hp hs hβ (hoth j)
      nlinarith
    have hzb : 1 / qmax (nxt g p b) ≤ 1 / q * (1 - β * ((1 - q) / n)) := by
      refine (hz b).trans ?_
      rw [qq_nxt hp]
      exact mul_le_mul_of_nonneg_left hprod (one_div_pos.2 q0).le
    have hprb : pr p b = q := rfl
    refine le_trans ?_ (single_le_sum (f := fun a => pr p a * Real.exp (-κ * (1 / qmax (nxt g p a))))
      (fun a _ => mul_nonneg (pr0 a) (Real.exp_pos _).le) (mem_univ b))
    simp only [hprb]
    have e1 : -κ * (1 / q) + 2 * (1 - q) / q ≤ -κ * (1 / qmax (nxt g p b)) := by
      have := mul_le_mul_of_nonneg_left hzb κ0.le
      have e : κ * (1 / q * (1 - β * ((1 - q) / n))) = κ * (1 / q) - 2 * (1 - q) / q := by
        rw [hκ]; unfold cκ; rw [← hn]; field_simp
      rw [e] at this; linarith
    have e2 := Real.exp_le_exp.2 e1
    rw [Real.exp_add] at e2
    have e3 := Real.add_one_le_exp (2 * (1 - q) / q)
    have e4 := Real.exp_pos (-κ * (1 / q))
    calc Real.exp (-κ * (1 / q)) * (1 + (1 - q)) = q * (Real.exp (-κ * (1 / q)) * (2 * (1 - q) / q + 1)) := by
          field_simp; ring
      _ ≤ q * (Real.exp (-κ * (1 / q)) * Real.exp (2 * (1 - q) / q)) := by gcongr
      _ ≤ _ := by gcongr
  have split : ∑ a, pr p a * V ι S A β (1 / qmax (nxt g p a)) =
      ∑ a, pr p a * (1 / qmax (nxt g p a)) - K * ∑ a, pr p a * Real.exp (-κ * (1 / qmax (nxt g p a))) := by
    unfold V; rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [split]
  have hKe := mul_le_mul_of_nonneg_left expo K0.le
  suffices h : ∑ a, pr p a * (1 / qmax (nxt g p a)) - 1 / q ≤
      K * Real.exp (-κ * (1 / q)) * (1 - q) - (1 - q) by
    unfold V; rw [← hK, ← hκ]; linarith [hKe, h]
  have hKpos : 0 ≤ K * Real.exp (-κ * (1 / q)) * (1 - q) :=
    mul_nonneg (mul_nonneg K0.le (Real.exp_pos _).le) (by linarith)
  set ρ := 1 + (m * c + 1) / β with hρ
  have ρ1 : 1 ≤ ρ := by rw [hρ]; have : 0 ≤ (m * c + 1) / β := by positivity
                        linarith
  by_cases hbig : ∃ j, p j k0 ≤ 1 / ρ
  · obtain ⟨j, hj⟩ := hbig
    have h1 := mean j
    have h2 : ρ ≤ 1 / p j k0 := by
      rw [le_div_iff₀ (hp j k0)]; rw [le_div_iff₀ (by linarith)] at hj; linarith
    have h3 : m * c + 1 ≤ β * (1 / p j k0 - 1) := by
      have : β * (ρ - 1) = m * c + 1 := by rw [hρ]; field_simp; ring
      nlinarith
    have h4 : c * R / q ≤ m * c := by
      rw [div_le_iff₀ q0]; nlinarith
    linarith
  · push Not at hbig
    have h1 : 1 / q ≤ M := by
      have : (1 / ρ) ^ Fintype.card ι ≤ q := by
        have := prod_le_prod₀ (s := univ) (f := fun _ : ι => 1 / ρ) (g := fun i => p i k0)
          (fun i _ => by positivity) fun i _ => (hbig i).le
        have e : ∏ _i : ι, (1 / ρ) = (1 / ρ) ^ Fintype.card ι := by rw [prod_const, card_univ]
        rw [e] at this; exact this
      rw [hM]; unfold cM; rw [← hc, ← hm, ← hρ]
      rw [div_le_iff₀ q0]
      calc (1:ℝ) = ρ ^ Fintype.card ι * (1 / ρ) ^ Fintype.card ι := by
            rw [← mul_pow, mul_one_div_cancel (by linarith), one_pow]
        _ ≤ _ := by gcongr
    have h2 : 2 * m * c + 1 ≤ K * Real.exp (-κ * (1 / q)) := by
      have : Real.exp (-(κ * M)) ≤ Real.exp (-κ * (1 / q)) := Real.exp_le_exp.2 (by nlinarith)
      have e : K * Real.exp (-(κ * M)) = 2 * m * c + 1 := by
        rw [hK]; unfold cK; rw [← hκ, ← hM, ← hm, ← hc, mul_assoc, ← Real.exp_add]; simp
      rw [← e]; gcongr
    obtain ⟨j⟩ : Nonempty ι := inferInstance
    have h3 := mean j
    have h4 : 0 ≤ β * (1 / p j k0 - 1) := by
      refine mul_nonneg hβ0.le ?_
      have := (one_le_div (hp j k0)).2 (p_le_one hp hs j k0)
      linarith
    have h5 : c * R / q ≤ 2 * m * c * (1 - q) := by
      rw [div_le_iff₀ q0]
      have : R ≤ 2 * m * (1 - q) * q := by
        by_cases hh : q ≤ 1 / 2
        · have : m * q ≤ m * q * (2 * (1 - q)) := le_mul_of_one_le_right (by positivity) (by linarith)
          linarith
        · push Not at hh
          have h6 : (1 - q) * 1 ≤ (1 - q) * (2 * q * m) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          linarith
      calc c * R ≤ c * (2 * m * (1 - q) * q) := mul_le_mul_of_nonneg_left this c0
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 - q by linarith)
    linarith
end step


section exist
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- the history coded in the coordinates `1, ..., n` of a path whose coordinate `0` is idle -/
def hist (n : ℕ) (y : (i : Iic n) → A) : Fin n → A :=
  fun s => y ⟨s + 1, mem_Iic.2 (by omega)⟩

/-- the law of the next profile as a kernel -/
noncomputable def stepK (P : (t : ℕ) → (Fin t → A) → PMF A) (n : ℕ) :
    Kernel ((i : Iic n) → A) A :=
  ⟨fun y => (P n (hist n y)).toMeasure, measurable_of_finite _⟩

instance (P : (t : ℕ) → (Fin t → A) → PMF A) (n : ℕ) : IsMarkovKernel (stepK P n) :=
  ⟨fun y => by change IsProbabilityMeasure (P n (hist n y)).toMeasure; infer_instance⟩

/-- A process with any given law of the next profile exists. -/
theorem exists_path [Nonempty A] (P : (t : ℕ) → (Fin t → A) → PMF A) :
    ∃ μ : Measure (ℕ → A), IsProbabilityMeasure μ ∧ ∀ (t : ℕ) (h : Fin t → A) (b : A),
      μ {x | (fun s : Fin t => x (s + 1)) = h ∧ x (t + 1) = b} =
        μ {x | (fun s : Fin t => x (s + 1)) = h} * P t h b := by
  classical
  let x0 : (i : Iic 0) → A := fun _ => Classical.arbitrary A
  let μ : Measure (ℕ → A) := Kernel.traj (X := fun _ => A) (stepK P) 0 x0
  refine ⟨μ, inferInstance, fun t h b => ?_⟩
  have mh : MeasurableSet {y : (i : Iic t) → A | hist t y = h} := (Set.toFinite _).measurableSet
  have m1 : MeasurableSet {x : ℕ → A | (fun s : Fin t => x (s + 1)) = h} := by
    have : {x : ℕ → A | (fun s : Fin t => x (s + 1)) = h} =
      Preorder.frestrictLe (π := fun _ => A) t ⁻¹' {y | hist t y = h} := rfl
    rw [this]; exact (Preorder.measurable_frestrictLe t) mh
  have m2 : MeasurableSet {x : ℕ → A | x (t + 1) = b} :=
    measurableSet_preimage (measurable_pi_apply (X := fun _ : ℕ => A) (t + 1)) (measurableSet_singleton b)
  have cond : ∀ y : (i : Iic t) → A,
      Kernel.traj (X := fun _ => A) (stepK P) t y
        {x | (fun s : Fin t => x (s + 1)) = h ∧ x (t + 1) = b} =
      ({y | hist t y = h} : Set ((i : Iic t) → A)).indicator (fun _ => P t h b) y := by
    intro y
    have e1 : (Kernel.traj (X := fun _ => A) (stepK P) t y).map (Preorder.frestrictLe t) =
        Measure.dirac y := by
      rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
    have e2 : (Kernel.traj (X := fun _ => A) (stepK P) t y) {x | x (t + 1) = b} =
        P t (hist t y) b := by
      have := Kernel.map_traj_succ_self (X := fun _ => A) (κ := stepK P) (a := t)
      have h3 := congrArg (fun κ => κ y {b}) this
      rw [Kernel.map_apply _ (measurable_pi_apply (t+1)),
        Measure.map_apply (measurable_pi_apply (t+1)) (measurableSet_singleton b)] at h3
      refine h3.trans ?_
      exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)
    have e3 : (Kernel.traj (X := fun _ => A) (stepK P) t y)
        {x | (fun s : Fin t => x (s + 1)) = h} = if hist t y = h then 1 else 0 := by
      have : {x : ℕ → A | (fun s : Fin t => x (s + 1)) = h} =
        Preorder.frestrictLe (π := fun _ => A) t ⁻¹' {y | hist t y = h} := rfl
      rw [this, ← Measure.map_apply (Preorder.measurable_frestrictLe t) mh, e1,
        Measure.dirac_apply' _ mh]
      simp [Set.indicator]
    by_cases hy : hist t y = h
    · rw [Set.indicator_of_mem (show y ∈ {y | hist t y = h} from hy)]
      rw [if_pos hy] at e3
      have := measure_inter_add_diff (μ := Kernel.traj (X := fun _ => A) (stepK P) t y)
        {x | x (t + 1) = b} m1
      have z : (Kernel.traj (X := fun _ => A) (stepK P) t y)
          ({x | x (t + 1) = b} \ {x | (fun s : Fin t => x (s + 1)) = h}) = 0 := by
        refine measure_mono_null (fun x hx => hx.2) ((prob_compl_eq_zero_iff m1).2 e3)
      rw [z, add_zero, e2, hy, Set.inter_comm] at this
      exact this
    · rw [Set.indicator_of_notMem (show y ∉ {y | hist t y = h} from hy)]
      rw [if_neg hy] at e3
      exact measure_mono_null (fun x hx => hx.1) e3
  have hcomp := Kernel.traj_comp_partialTraj (X := fun _ => A) (κ := stepK P) (Nat.zero_le t)
  have l : μ {x | (fun s : Fin t => x (s + 1)) = h ∧ x (t + 1) = b} =
      ∫⁻ y, Kernel.traj (X := fun _ => A) (stepK P) t y
        {x | (fun s : Fin t => x (s + 1)) = h ∧ x (t + 1) = b}
        ∂(Kernel.partialTraj (X := fun _ => A) (stepK P) 0 t x0) := by
    change Kernel.traj (X := fun _ => A) (stepK P) 0 x0 _ = _
    rw [← hcomp]
    exact Kernel.comp_apply' _ _ _ (m1.inter m2)
  have r : μ {x | (fun s : Fin t => x (s + 1)) = h} =
      Kernel.partialTraj (X := fun _ => A) (stepK P) 0 t x0 {y | hist t y = h} := by
    rw [← Kernel.traj_map_frestrictLe_apply, Measure.map_apply (Preorder.measurable_frestrictLe t) mh]
    rfl
  rw [l, r]
  simp_rw [cond]
  rw [lintegral_indicator_const mh, mul_comm]
end exist

/-! ## The game, the process, the lock-in time -/
section final
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- Definition 4 of the paper: `u i a > 0` if all players play the same action in `a`,
and `u i a = 0` otherwise. -/
def StrongCoordination (u : ι → (ι → S) → ℝ) : Prop :=
  ∀ i a, ((∃ k, ∀ j, a j = k) → 0 < u i a) ∧ ((¬ ∃ k, ∀ j, a j = k) → u i a = 0)

/-- Weight of action `k` of player `i` after the profiles `h 0, ..., h (t-1)`: the initial
probability times `exp (η i * sum of the payoffs that k would have earned)`. -/
noncomputable def weight (η : ι → ℝ) (u : ι → (ι → S) → ℝ) (p0 : ι → S → ℝ)
    (t : ℕ) (h : Fin t → (ι → S)) (i : ι) (k : S) : ℝ :=
  p0 i k * Real.exp (η i * ∑ s, u i (Function.update (h s) i k))

/-- Mixed action of player `i` at stage `t` after the history `h`: normalised weights. -/
noncomputable def mixed (η : ι → ℝ) (u : ι → (ι → S) → ℝ) (p0 : ι → S → ℝ)
    (t : ℕ) (h : Fin t → (ι → S)) (i : ι) (k : S) : ℝ :=
  weight η u p0 t h i k / ∑ l, weight η u p0 t h i l

variable [MeasurableSpace S]

/-- `a t ω` is the profile played at stage `t`. The process is an Exponential Weights process:
given any history `h` of length `t`, the players draw their actions at stage `t`
independently, player `i` with the probabilities `mixed η u p0 t h i`. -/
structure IsEWProcess {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : ι → ℝ) (u : ι → (ι → S) → ℝ) (p0 : ι → S → ℝ) (a : ℕ → Ω → (ι → S)) : Prop where
  meas : ∀ t, Measurable (a t)
  law : ∀ (t : ℕ) (h : Fin t → (ι → S)) (b : ι → S),
    μ.real {ω | (fun s : Fin t => a s ω) = h ∧ a t ω = b} =
      μ.real {ω | (fun s : Fin t => a s ω) = h} * ∏ i, mixed η u p0 t h i (b i)

/-- From stage `t` on, all players play one and the same action `k` at every stage. -/
def LockedFrom {Ω : Type} (a : ℕ → Ω → (ι → S)) (ω : Ω) (t : ℕ) : Prop :=
  ∃ k, ∀ s, t ≤ s → ∀ i, a s ω i = k

/-- The time `T`: the first stage from which on the same strict equilibrium is always played. -/
noncomputable def lockTime {Ω : Type} (a : ℕ → Ω → (ι → S)) (ω : Ω) : ℕ :=
  sInf {t | LockedFrom a ω t}

omit [Fintype S] [MeasurableSpace S] in
lemma u_update [Fintype S] [Nontrivial ι] {u : ι → (ι → S) → ℝ} (hu : StrongCoordination u) (b : ι → S) (i : ι) (k : S) :
    u i (Function.update b i k) = if others b i k then u i (fun _ => k) else 0 := by
  split_ifs with h
  · congr 1; funext j
    by_cases e : j = i
    · subst e; simp
    · simp [e, h j e]
  · refine (hu i _).2 ?_
    rintro ⟨l, hl⟩
    have h1 := hl i
    simp only [Function.update_self] at h1
    refine h fun j hj => ?_
    have := hl j
    rw [Function.update_of_ne hj] at this
    rw [this, h1]

omit [MeasurableSpace S] in
lemma weight_pos {η : ι → ℝ} {u : ι → (ι → S) → ℝ} {p0 : ι → S → ℝ} (h0 : ∀ i k, 0 < p0 i k)
    (t : ℕ) (h : Fin t → (ι → S)) (i : ι) (k : S) : 0 < weight η u p0 t h i k :=
  mul_pos (h0 i k) (Real.exp_pos _)

omit [MeasurableSpace S] in
lemma mixed_snoc [Nonempty S] [Nontrivial ι] {η : ι → ℝ} {u : ι → (ι → S) → ℝ} {p0 : ι → S → ℝ} (hu : StrongCoordination u)
    (h0 : ∀ i k, 0 < p0 i k) (t : ℕ) (h : Fin t → (ι → S)) (b : ι → S) :
    mixed η u p0 (t+1) (Fin.snoc (α := fun _ => ι → S) h b) =
      nxt (fun i k => η i * u i (fun _ => k)) (mixed η u p0 t h) b := by
  funext i k
  have hw : ∀ k, weight η u p0 (t+1) (Fin.snoc (α := fun _ => ι → S) h b) i k =
      weight η u p0 t h i k * fac (fun i k => η i * u i (fun _ => k)) b i k := by
    intro k
    unfold weight
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_add, Real.exp_add, u_update hu, ← mul_assoc]
    congr 1
    unfold fac
    split_ifs <;> simp
  unfold nxt mixed
  simp_rw [hw]
  have hpos : 0 < ∑ l, weight η u p0 t h i l := sum_pos (fun l _ => weight_pos h0 t h i l) univ_nonempty
  have hpos2 : 0 < ∑ l, weight η u p0 t h i l * fac (fun i k => η i * u i (fun _ => k)) b i l :=
    sum_pos (fun l _ => mul_pos (weight_pos h0 t h i l) (fac_pos b i l)) univ_nonempty
  have e : ∑ l, weight η u p0 t h i l / (∑ l, weight η u p0 t h i l) * fac (fun i k => η i * u i (fun _ => k)) b i l
      = (∑ l, weight η u p0 t h i l * fac (fun i k => η i * u i (fun _ => k)) b i l) / ∑ l, weight η u p0 t h i l := by
    rw [sum_div]; exact sum_congr rfl fun l _ => by ring
  rw [e]
  field_simp

omit [MeasurableSpace S] in
/-- after a unanimous play of a most likely action, it is the only most likely one -/
lemma persist [Nonempty S] [Nontrivial ι] {g p : ι → S → ℝ} (hg : ∀ i k, 0 < g i k) (hp : ∀ i k, 0 < p i k)
    {k l : S} (hk : qq p k = qmax p)
    (hl : qq (nxt g p (fun _ => k)) l = qmax (nxt g p (fun _ => k))) : l = k := by
  by_contra hne
  set b : ι → S := fun _ => k
  have ho : ∀ i, others b i k := fun i j _ => rfl
  have hn : ∀ i, ¬ others b i l := fun i h => hne (others_unique h (ho i))
  have N0 : ∀ i, 0 < ∑ l, p i l * fac g b i l := fun i => norm_pos hp b i
  have h1 : qq (nxt g p b) l < qq (nxt g p b) k := by
    unfold qq nxt
    rw [prod_div_distrib, prod_div_distrib, prod_mul_distrib, prod_mul_distrib]
    have D : 0 < ∏ i, ∑ l, p i l * fac g b i l := prod_pos fun i _ => N0 i
    refine div_lt_div_of_pos_right ?_ D
    have e1 : ∏ i, fac g b i l = 1 := prod_eq_one fun i _ => by simp [fac, hn i]
    have e2 : 1 < ∏ i, fac g b i k := by
      have : ∏ i, fac g b i k = Real.exp (∑ i, g i k) := by
        rw [Real.exp_sum]; exact prod_congr rfl fun i _ => by simp [fac, ho i]
      rw [this]; exact Real.one_lt_exp_iff.2 (sum_pos (fun i _ => hg i k) univ_nonempty)
    have e3 : ∏ i, p i l ≤ ∏ i, p i k := by
      change qq p l ≤ qq p k
      rw [hk]; exact le_sup' (qq p) (mem_univ l)
    have e4 : 0 < ∏ i, p i k := prod_pos fun i _ => hp i k
    rw [e1, mul_one]
    nlinarith
  have h2 : qq (nxt g p b) k ≤ qmax (nxt g p b) := le_sup' (qq (nxt g p b)) (mem_univ k)
  linarith

/-- the constant in the bound -/
noncomputable def cE (ι S : Type) [Fintype ι] [Fintype S] (A β : ℝ) : ℝ := 1 + cK ι S A β * cκ ι β

omit [DecidableEq ι] [DecidableEq S] [MeasurableSpace S] in
lemma V_bounds {A β : ℝ} (hA0 : 0 ≤ A) (hβ0 : 0 < β) {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ V ι S A β z - V ι S A β 1 ∧ V ι S A β z - V ι S A β 1 ≤ cE ι S A β * (z - 1) := by
  have κ0 : 0 ≤ cκ ι β := by unfold cκ; positivity
  have K0 : 0 ≤ cK ι S A β := by unfold cK cC; positivity
  unfold V cE
  set κ := cκ ι β
  set K := cK ι S A β
  have h1 : Real.exp (-κ * z) ≤ Real.exp (-κ * 1) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-κ * 1) - Real.exp (-κ * z) ≤ κ * (z - 1) := by
    have e : Real.exp (-κ * z) = Real.exp (-κ * 1) * Real.exp (-κ * (z - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (-κ * (z - 1))
    have h4 : Real.exp (-κ * 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-κ * 1)
    have h6 : 0 ≤ κ * (z - 1) := mul_nonneg κ0 (by linarith)
    rw [e]
    nlinarith
  constructor
  · nlinarith [mul_nonneg K0 (sub_nonneg.2 h1)]
  · nlinarith [mul_le_mul_of_nonneg_left h2 K0]

/-- **Such processes exist**: for every game, all rates and every interior start there is an
Exponential Weights process, so the theorem below is about something. -/
theorem exists_EWProcess {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    (u : ι → (ι → S) → ℝ) (η : ι → ℝ) (p0 : ι → S → ℝ) (h0 : ∀ i k, 0 < p0 i k) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → Ω → (ι → S)), IsEWProcess μ η u p0 a := by
  classical
  have mpos : ∀ t h i k, 0 ≤ mixed η u p0 t h i k := fun t h i k =>
    (div_pos (weight_pos h0 t h i k) (sum_pos (fun l _ => weight_pos h0 t h i l) univ_nonempty)).le
  have msum : ∀ t h i, ∑ k, mixed η u p0 t h i k = 1 := fun t h i => by
    unfold mixed; rw [← sum_div]
    exact div_self (sum_pos (fun l _ => weight_pos h0 t h i l) univ_nonempty).ne'
  have prpos : ∀ t h b, 0 ≤ pr (mixed η u p0 t h) b := fun t h b => prod_nonneg fun i _ => mpos t h i _
  let P : (t : ℕ) → (Fin t → (ι → S)) → PMF (ι → S) := fun t h =>
    PMF.ofFintype (fun b => ENNReal.ofReal (pr (mixed η u p0 t h) b)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => prpos t h b, sum_pr (msum t h), ENNReal.ofReal_one])
  obtain ⟨μ, hμ, hl⟩ := exists_path P
  refine ⟨ℕ → (ι → S), inferInstance, μ, hμ, fun t x => x (t + 1), fun t => measurable_pi_apply _,
    fun t h b => ?_⟩
  have := congrArg ENNReal.toReal (hl t h b)
  rw [ENNReal.toReal_mul] at this
  refine this.trans ?_
  congr 1
  change (ENNReal.ofReal (pr (mixed η u p0 t h) b)).toReal = _
  rw [ENNReal.toReal_ofReal (prpos t h b)]; rfl

/-- **Integrability of the lock-in time.** In every strong coordination game with at least two
players, for all learning rates `η i > 0`, there is a constant `C` (depending on the game and the
learning rates only) such that for every interior start `p0` and every Exponential Weights process
started there: almost surely the players end up playing one strict equilibrium for ever, the time
`T` from which on they do so is integrable, and `E[T] ≤ C * (1 / q0 - 1)`, where `q0` is the
largest probability that the first profile is a given strict equilibrium. -/
theorem lockTime_integrable [MeasurableSingletonClass S] [Nontrivial ι] [Nonempty S]
    (u : ι → (ι → S) → ℝ) (hu : StrongCoordination u) (η : ι → ℝ) (hη : ∀ i, 0 < η i) :
    ∃ C : ℝ, ∀ (p0 : ι → S → ℝ), (∀ i k, 0 < p0 i k) → (∀ i, ∑ k, p0 i k = 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (a : ℕ → Ω → (ι → S)), IsEWProcess μ η u p0 a →
        (∀ᵐ ω ∂μ, ∃ t, LockedFrom a ω t) ∧
        Integrable (fun ω => (lockTime a ω : ℝ)) μ ∧
        ∫ ω, (lockTime a ω : ℝ) ∂μ ≤
          C * (1 / (univ.sup' univ_nonempty fun k : S => ∏ i, p0 i k) - 1) := by
  classical
  let g : ι → S → ℝ := fun i k => η i * u i (fun _ => k)
  have hg : ∀ i k, 0 < g i k := fun i k => mul_pos (hη i) ((hu i _).1 ⟨k, fun _ => rfl⟩)
  -- the two constants of the game
  obtain ⟨A, hA⟩ : ∃ A, ∀ x : ι × S, Real.exp (g x.1 x.2) - 1 ≤ A :=
    ⟨univ.sup' univ_nonempty (fun x : ι × S => Real.exp (g x.1 x.2) - 1),
      fun x => le_sup' (fun x : ι × S => Real.exp (g x.1 x.2) - 1) (mem_univ x)⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_min (fun x : ι × S => 1 - Real.exp (- g x.1 x.2))
  set β := 1 - Real.exp (- g x0.1 x0.2) with hβdef
  have hβ0 : 0 < β := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hg x0.1 x0.2)); linarith
  have hA0 : 0 ≤ A := by
    have h1 := hA x0
    have h2 := Real.add_one_le_exp (g x0.1 x0.2)
    linarith [hg x0.1 x0.2]
  have E0 : 1 ≤ cE ι S A β := by
    have : 0 ≤ cK ι S A β * cκ ι β := by unfold cK cC cκ; positivity
    unfold cE; linarith
  set c := cE ι S A β
  refine ⟨2 * c * c, fun p0 h0 h1 Ω _ μ _ a ha => ?_⟩
  -- facts on the mixed actions
  have mpos : ∀ t h i k, 0 < mixed η u p0 t h i k := fun t h i k =>
    div_pos (weight_pos h0 t h i k) (sum_pos (fun l _ => weight_pos h0 t h i l) univ_nonempty)
  have msum : ∀ t h i, ∑ k, mixed η u p0 t h i k = 1 := fun t h i => by
    unfold mixed; rw [← sum_div]
    exact div_self (sum_pos (fun l _ => weight_pos h0 t h i l) univ_nonempty).ne'
  have qpos : ∀ t h, 0 < qmax (mixed η u p0 t h) := fun t h => by
    obtain ⟨k⟩ : Nonempty S := inferInstance
    exact (prod_pos fun i _ => mpos t h i k).trans_le (le_sup' (qq (mixed η u p0 t h)) (mem_univ k))
  have qle : ∀ t h, qmax (mixed η u p0 t h) ≤ 1 := fun t h =>
    sup'_le _ _ fun k _ => prod_le_one₀ (fun i _ => (mpos t h i k).le)
      fun i _ => p_le_one (mpos t h) (msum t h) i k
  let P : (t : ℕ) → (Fin t → (ι → S)) → (ι → S) → ℝ := fun t h b => pr (mixed η u p0 t h) b
  let U : (t : ℕ) → (Fin t → (ι → S)) → ℝ := fun t h =>
    V ι S A β (1 / qmax (mixed η u p0 t h)) - V ι S A β 1
  let d : (t : ℕ) → (Fin t → (ι → S)) → ℝ := fun t h => 1 - qmax (mixed η u p0 t h)
  let miss : (t : ℕ) → (Fin t → (ι → S)) → (ι → S) → Prop := fun t h b =>
    ¬ ∃ k, b = (fun _ => k) ∧ qq (mixed η u p0 t h) k = qmax (mixed η u p0 t h)
  have hP : ∀ t (h : Fin t → (ι → S)) (b : ι → S),
      μ.real {ω | past a t ω = h ∧ a t ω = b} = μ.real {ω | past a t ω = h} * P t h b := ha.law
  have hP0 : ∀ t h b, 0 ≤ P t h b := fun t h b => prod_nonneg fun i _ => (mpos t h i _).le
  have zge : ∀ t h, 1 ≤ 1 / qmax (mixed η u p0 t h) := fun t h =>
    (one_le_div (qpos t h)).2 (qle t h)
  have hU : ∀ t h, 0 ≤ U t h := fun t h => (V_bounds hA0 hβ0 (zge t h)).1
  have hd : ∀ t h, 0 ≤ d t h := fun t h => sub_nonneg.2 (qle t h)
  have hdrift : ∀ t h, ∑ b, P t h b * U (t+1) (Fin.snoc (α := fun _ => ι → S) h b) ≤ U t h - d t h := by
    intro t h
    have := drift (g := g) (mpos t h) (msum t h) (fun i k => hA (i,k)) hA0 hβ0 (fun i k => hx0 (i,k))
    simp only [U, d, P, mixed_snoc hu h0]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, sum_pr (msum t h)]
    linarith
  have hmin : ∀ t h, min 1 (U t h) ≤ (2 * c) * d t h := by
    intro t h
    have h2 := (V_bounds (ι := ι) (S := S) hA0 hβ0 (zge t h)).2
    have q0 := qpos t h
    have q1 := qle t h
    simp only [U, d]
    set q := qmax (mixed η u p0 t h)
    by_cases hq : q ≤ 1 / 2
    · exact (min_le_left _ _).trans (by nlinarith)
    · push Not at hq
      refine (min_le_right _ _).trans (h2.trans ?_)
      have : 1 / q - 1 ≤ 2 * (1 - q) := by
        rw [div_sub_one q0.ne', div_le_iff₀ q0]; nlinarith
      nlinarith
  have hmiss : ∀ t h [DecidablePred (miss t h)], ∑ b, (if miss t h b then P t h b else 0) ≤ d t h := by
    intro t h _
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' (univ_nonempty (α := S)) (qq (mixed η u p0 t h))
    have hnot : ¬ miss t h (fun _ => k) := not_not.2 ⟨k, rfl, hk.symm⟩
    have e : ∑ b, P t h b = 1 := sum_pr (msum t h)
    rw [← add_sum_erase univ _ (mem_univ (fun _ : ι => k))] at e ⊢
    rw [if_neg hnot, zero_add]
    have : P t h (fun _ => k) = qmax (mixed η u p0 t h) := hk.symm
    have h2 : ∑ b ∈ univ.erase (fun _ : ι => k), (if miss t h b then P t h b else 0) ≤
        ∑ b ∈ univ.erase (fun _ : ι => k), P t h b :=
      sum_le_sum fun b _ => by split_ifs; exacts [le_rfl, hP0 t h b]
    simp only [d]; linarith
  -- no miss from `t` on means locked from `t` on
  have lock : ∀ ω t, (∀ s, t ≤ s → ¬ miss s (past a s ω) (a s ω)) → LockedFrom a ω t := by
    intro ω t hno
    obtain ⟨k, hk1, hk2⟩ := not_not.1 (hno t le_rfl)
    have key : ∀ s, t ≤ s → a s ω = (fun _ => k) ∧
        qq (mixed η u p0 s (past a s ω)) k = qmax (mixed η u p0 s (past a s ω)) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact ⟨hk1, hk2⟩
      | succ s hs ih =>
        obtain ⟨l, hl1, hl2⟩ := not_not.1 (hno (s+1) (by omega))
        have hl2' := hl2
        rw [past_succ, mixed_snoc hu h0, ih.1] at hl2'
        have : l = k := persist hg (mpos s _) ih.2 hl2'
        subst this
        exact ⟨hl1, hl2⟩
    exact ⟨k, fun s hs i => by rw [(key s hs).1]⟩
  have contra : ∀ ω t, ¬ LockedFrom a ω t → ∃ s, t ≤ s ∧ miss s (past a s ω) (a s ω) := by
    intro ω t h
    by_contra hh; push Not at hh
    exact h (lock ω t hh)
  have hc2 : 0 ≤ 2 * c := by linarith
  have mb := fun T hT => mean_bound (μ := μ) ha.meas hP hU hdrift hd hmin hmiss hc2 T hT
  -- measurability
  have mL : ∀ t, MeasurableSet {ω | LockedFrom a ω t} := by
    intro t
    have : {ω | LockedFrom a ω t} = ⋃ k, ⋂ s, ⋂ (_ : t ≤ s), {ω | a s ω = fun _ => k} := by
      ext ω; simp [LockedFrom, funext_iff]
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      ha.meas s (measurableSet_singleton _)
  have mE : MeasurableSet {ω | ¬ ∃ t, LockedFrom a ω t} := by
    have : {ω | ¬ ∃ t, LockedFrom a ω t} = (⋃ t, {ω | LockedFrom a ω t})ᶜ := by ext ω; simp
    rw [this]; exact (MeasurableSet.iUnion mL).compl
  have mT : Measurable (lockTime a) := by
    refine measurable_of_Iic fun t => ?_
    have : lockTime a ⁻¹' Set.Iic t = {ω | LockedFrom a ω t} ∪ {ω | ¬ ∃ t, LockedFrom a ω t} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro h
        by_cases hh : ∃ t, LockedFrom a ω t
        · left
          obtain ⟨k, hk⟩ := Nat.sInf_mem (s := {t | LockedFrom a ω t}) hh
          exact ⟨k, fun s hs => hk s (h.trans hs)⟩
        · right; exact hh
      · rintro (h | h)
        · exact Nat.sInf_le h
        · have : {t | LockedFrom a ω t} = ∅ := by
            ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            exact fun ht => h ⟨t, ht⟩
          unfold lockTime; rw [this]; simp
    rw [this]; exact (mL t).union mE
  -- almost surely locked
  have as : ∀ᵐ ω ∂μ, ∃ t, LockedFrom a ω t := by
    rw [ae_iff]
    by_contra hne
    have hb : ∀ N : ℕ, (N : ℝ≥0∞) * μ {ω | ¬ ∃ t, LockedFrom a ω t} ≤
        ENNReal.ofReal (2 * c * U 0 Fin.elim0) := by
      intro N
      refine le_trans (le_of_eq ?_) (mb (fun ω => if ∃ t, LockedFrom a ω t then 0 else N) ?_)
      · rw [← lintegral_indicator_const mE]
        refine lintegral_congr fun ω => ?_
        by_cases h : ∃ t, LockedFrom a ω t <;> simp [Set.indicator, h]
      · intro ω t ht
        refine contra ω t fun hl => ?_
        rw [if_pos ⟨t, hl⟩] at ht; omega
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne (ENNReal.ofReal_ne_top (r := 2 * c * U 0 Fin.elim0))
    exact absurd (hb N) (not_le.2 hN)
  have main : ∫⁻ ω, (lockTime a ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (2 * c * U 0 Fin.elim0) :=
    mb (lockTime a) fun ω t ht => contra ω t fun hl => absurd (Nat.sInf_le hl) (not_le.2 ht)
  have mTr : Measurable fun ω => (lockTime a ω : ℝ) := measurable_from_nat.comp mT
  have cv : ∀ ω, ENNReal.ofReal (lockTime a ω : ℝ) = (lockTime a ω : ℝ≥0∞) := fun ω =>
    ENNReal.ofReal_natCast _
  have int : Integrable (fun ω => (lockTime a ω : ℝ)) μ := by
    refine ⟨mTr.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)]
    simp_rw [cv]
    exact main.trans_lt ENNReal.ofReal_lt_top
  refine ⟨as, int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)
    mTr.aestronglyMeasurable]
  simp_rw [cv]
  have hU00 : 0 ≤ 2 * c * U 0 Fin.elim0 := mul_nonneg hc2 (hU _ _)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top main).trans ?_
  rw [ENNReal.toReal_ofReal hU00, mul_assoc (2 * c)]
  refine mul_le_mul_of_nonneg_left ?_ hc2
  have m0 : mixed η u p0 0 Fin.elim0 = p0 := by
    funext i k; simp [mixed, weight, h1]
  have := (V_bounds (ι := ι) (S := S) hA0 hβ0 (zge 0 Fin.elim0)).2
  simp only [U]
  rw [m0] at this ⊢
  exact this
end final

#print axioms exists_EWProcess
#print axioms lockTime_integrable
