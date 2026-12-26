import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
An answer to the open question of S. Pulido, "The fundamental theorem of asset pricing, the hedging
problem and maximal claims in financial markets with short sales prohibitions", Annals of Applied
Probability 24 (2014), Section 5 (arXiv 1012.3102v6, p. 21), in its second, equivalent form:
if there is an equivalent local martingale measure and the supremum of `E^Q f` over the equivalent
supermartingale measures is attained at some `R`, is there an equivalent local martingale measure
`P'` with `E^{P'} f = E^R f`? The answer is no, already for one asset with a bounded price.
-/

open MeasureTheory Filter Topology ProbabilityTheory

namespace ShortBan

set_option linter.unusedSectionVars false

/-- Trading time `[0,1]`. -/
abbrev Time := Set.Icc (0 : ℝ) 1

/-! ### The definitions of the paper, for one asset that cannot be sold short -/

section Definitions

variable {Ω : Type} {m : MeasurableSpace Ω}

/-- `X` is a local martingale under `Q`: there are stopping times `τ n`, rising to the end of the
trading time `Q`-almost surely, such that every stopped process is a martingale. -/
def IsLocalMartingale (X : Time → Ω → ℝ) (F : Filtration Time m) (Q : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → Time,
    (∀ n t, MeasurableSet[F t] {ω | τ n ω ≤ t}) ∧
    (∀ ω, Monotone fun n => τ n ω) ∧
    (∀ᵐ ω ∂Q, Tendsto (fun n => τ n ω) atTop (𝓝 ⊤)) ∧
    ∀ n, Martingale (fun t ω => X (min t (τ n ω)) ω) F Q

/-- Probability measures with the same null sets as `P`. -/
def Equivalent (P Q : Measure Ω) : Prop := IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q

/-- `M_sup(S)`: equivalent measures under which the price is a supermartingale. -/
def Msup (P : Measure Ω) (F : Filtration Time m) (S : Time → Ω → ℝ) : Set (Measure Ω) :=
  {Q | Equivalent P Q ∧ Supermartingale S F Q}

/-- `M_loc(S)`: equivalent measures under which the price is a local martingale. -/
def Mloc (P : Measure Ω) (F : Filtration Time m) (S : Time → Ω → ℝ) : Set (Measure Ω) :=
  {Q | Equivalent P Q ∧ IsLocalMartingale S F Q}

/-- The usual conditions, a trivial start, and everything known at the end. -/
structure UsualConditions (P : Measure Ω) (F : Filtration Time m) : Prop where
  right_cont : ∀ t : Time, t < ⊤ → ∀ B : Set Ω,
    (∀ s : Time, t < s → MeasurableSet[F s] B) → MeasurableSet[F t] B
  complete : ∀ B : Set Ω, P B = 0 → MeasurableSet[F ⊥] B
  trivial_start : ∀ B : Set Ω, MeasurableSet[F ⊥] B → P B = 0 ∨ P Bᶜ = 0
  final : ∀ B : Set Ω, MeasurableSet[m] B → MeasurableSet[F ⊤] B

end Definitions

/-! ### The numbers of the example -/

/-- The price after `k` steps, if it has not yet stopped. -/
noncomputable def a (k : ℕ) : ℝ :=
  if k % 2 = 0 then 3 - 2 * (1 / 2) ^ (k / 2) else 3 - 3 / 2 * (1 / 2) ^ (k / 2)

/-- The price for ever after, if it stops in step `k + 1`. -/
noncomputable def b (k : ℕ) : ℝ :=
  if k % 2 = 0 then 3 - 5 / 2 * (1 / 2) ^ (k / 2) else 2 - 3 / 2 * (1 / 2) ^ (k / 2)

/-- The claim plus one. -/
noncomputable def V (k : ℕ) : ℝ := if k % 2 = 0 then 0 else 2 ^ (k / 2 + 1)

lemma a_even (n : ℕ) : a (2 * n) = 3 - 2 * (1 / 2) ^ n := by
  simp [a]
lemma a_odd (n : ℕ) : a (2 * n + 1) = 3 - 3 / 2 * (1 / 2) ^ n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [a, h1, h2]
lemma a_next (n : ℕ) : a (2 * n + 2) = 3 - (1 / 2) ^ n := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, a_even, pow_succ]; ring
lemma b_even (n : ℕ) : b (2 * n) = 3 - 5 / 2 * (1 / 2) ^ n := by
  simp [b]
lemma b_odd (n : ℕ) : b (2 * n + 1) = 2 - 3 / 2 * (1 / 2) ^ n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [b, h1, h2]
lemma V_even (n : ℕ) : V (2 * n) = 0 := by simp [V]
lemma V_odd (n : ℕ) : V (2 * n + 1) = 2 ^ (n + 1) := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [V, h1, h2]
lemma V_nonneg (k : ℕ) : 0 ≤ V k := by unfold V; split_ifs <;> positivity

lemma half_pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
lemma half_le (n : ℕ) : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma a_mem (k : ℕ) : 0 ≤ a k ∧ a k ≤ 3 := by
  have h1 := half_pos (k / 2); have h2 := half_le (k / 2)
  unfold a; split_ifs <;> constructor <;> linarith
lemma b_mem (k : ℕ) : 0 ≤ b k ∧ b k ≤ 3 := by
  have h1 := half_pos (k / 2); have h2 := half_le (k / 2)
  unfold b; split_ifs <;> constructor <;> linarith

/-! ### The price process: step `k` happens at time `1 - (1/2)^k` -/

/-- Time of step `k`. -/
noncomputable def tm (k : ℕ) : Time :=
  ⟨1 - (1 / 2) ^ k, by linarith [half_le k], by linarith [half_pos k]⟩

/-- State `ω = k` means: the price stops in step `k + 1`. It moves on at time `t` if that step is
still to come. -/
def Alive (t : Time) (ω : ℕ) : Prop := t < tm (ω + 1)

/-- Number of steps made up to time `t < 1`. -/
noncomputable def level (t : Time) : ℕ := sInf {k | Alive t k}

open Classical in
/-- The price. -/
noncomputable def S (t : Time) (ω : ℕ) : ℝ := if Alive t ω then a (level t) else b ω

/-- The price after `k` steps. -/
noncomputable def D (k ω : ℕ) : ℝ := if k ≤ ω then a k else b ω

lemma tm_lt {j k : ℕ} : tm j < tm k ↔ j < k := by
  have : StrictMono tm := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    show (1 : ℝ) - (1 / 2) ^ n < 1 - (1 / 2) ^ (n + 1)
    rw [pow_succ]; linarith [half_pos n]
  exact this.lt_iff_lt

lemma tm_le {j k : ℕ} : tm j ≤ tm k ↔ j ≤ k := by
  rw [← not_lt, tm_lt, not_lt]

lemma tm_lt_top (k : ℕ) : tm k < ⊤ := by
  show (1 : ℝ) - (1 / 2) ^ k < 1
  linarith [half_pos k]

lemma tm_zero : tm 0 = ⊥ := by
  apply Subtype.ext; show (1 : ℝ) - (1 / 2) ^ 0 = 0; norm_num

lemma tm_tendsto : Tendsto tm atTop (𝓝 ⊤) := by
  rw [tendsto_subtype_rng]
  have h : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := h.const_sub 1
  have h3 : (1 : ℝ) - 0 = ((⊤ : Time) : ℝ) := by show (1 : ℝ) - 0 = 1; norm_num
  rw [h3] at h2
  exact h2

lemma exists_alive {t : Time} (ht : t < ⊤) : ∃ k, Alive t k := by
  have h := tm_tendsto.eventually (lt_mem_nhds ht)
  obtain ⟨k, hk⟩ := h.exists
  exact ⟨k, hk.trans (tm_lt.mpr (Nat.lt_succ_self k))⟩

lemma alive_iff {t : Time} (ht : t < ⊤) (ω : ℕ) : Alive t ω ↔ level t ≤ ω := by
  constructor
  · intro h; exact Nat.sInf_le h
  · intro h
    have h1 : Alive t (level t) := Nat.sInf_mem (s := {k | Alive t k}) (exists_alive ht)
    exact lt_of_lt_of_le h1 (tm_le.mpr (by omega))

lemma not_alive_top (ω : ℕ) : ¬ Alive ⊤ ω := fun h => absurd h (not_lt.mpr le_top)

lemma S_eq {t : Time} (ht : t < ⊤) : S t = D (level t) := by
  funext ω; unfold S D; simp only [alive_iff ht]

lemma S_top : S ⊤ = b := by
  funext ω; unfold S; rw [ite_eq_right (not_alive_top ω)]

lemma level_eq {t : Time} {k : ℕ} (h1 : tm k ≤ t) (h2 : t < tm (k + 1)) : level t = k := by
  have ht : t < ⊤ := h2.trans (tm_lt_top _)
  refine le_antisymm ((alive_iff ht k).mp h2) ?_
  by_contra h
  push Not at h
  have h3 : Alive t (level t) := (alive_iff ht _).mpr le_rfl
  exact absurd (h3.trans_le (tm_le.mpr h)) (not_lt.mpr h1)

lemma level_tm (k : ℕ) : level (tm k) = k := level_eq le_rfl (tm_lt.mpr (Nat.lt_succ_self k))

lemma S_tm (k : ℕ) : S (tm k) = D k := by rw [S_eq (tm_lt_top k), level_tm]

lemma tm_level_le {t : Time} (ht : t < ⊤) : tm (level t) ≤ t := by
  rcases Nat.eq_zero_or_pos (level t) with h | h
  · rw [h, tm_zero]; exact bot_le
  · by_contra hc
    push Not at hc
    have : Alive t (level t - 1) := by
      unfold Alive; rwa [Nat.sub_add_cancel h]
    have := (alive_iff ht _).mp this
    omega

lemma lt_tm_level {t : Time} (ht : t < ⊤) : t < tm (level t + 1) := (alive_iff ht _).mpr le_rfl

lemma level_mono {s t : Time} (hst : s ≤ t) (ht : t < ⊤) : level s ≤ level t :=
  (alive_iff (hst.trans_lt ht) _).mp (hst.trans_lt (lt_tm_level ht))

lemma S_mem (t : Time) (ω : ℕ) : 0 ≤ S t ω ∧ S t ω ≤ 3 := by
  unfold S; split_ifs
  · exact a_mem _
  · exact b_mem _

lemma D_mem (k ω : ℕ) : 0 ≤ D k ω ∧ D k ω ≤ 3 := by
  unfold D; split_ifs
  · exact a_mem _
  · exact b_mem _

/-- What is known at time `t`: in which step the price has stopped, if it has. -/
def F : Filtration Time (⊤ : MeasurableSpace ℕ) where
  seq t :=
    { MeasurableSet' := fun B => ∀ ω ω', Alive t ω → Alive t ω' → (ω ∈ B ↔ ω' ∈ B)
      measurableSet_empty := fun _ _ _ _ => by simp
      measurableSet_compl := fun B h ω ω' h1 h2 => not_congr (h ω ω' h1 h2)
      measurableSet_iUnion := fun f h ω ω' h1 h2 => by
        simp only [Set.mem_iUnion]
        exact exists_congr fun i => h i ω ω' h1 h2 }
  mono' := fun s t hst B h ω ω' h1 h2 => h ω ω' (hst.trans_lt h1) (hst.trans_lt h2)
  le' := fun _ _ _ => trivial

lemma meas_iff (t : Time) (B : Set ℕ) :
    MeasurableSet[F t] B ↔ ∀ ω ω', Alive t ω → Alive t ω' → (ω ∈ B ↔ ω' ∈ B) := Iff.rfl

lemma S_adapted : StronglyAdapted F S := by
  intro t
  have : Measurable[F t] (S t) := by
    intro B _ 
    rw [meas_iff]
    intro ω ω' h1 h2
    simp only [Set.mem_preimage, S, ite_eq_left h1, ite_eq_left h2]
  exact Measurable.stronglyMeasurable this

lemma S_cadlag (ω : ℕ) : IsCadlag fun t => S t ω := by
  constructor
  · intro t
    rcases eq_or_lt_of_le (le_top : t ≤ ⊤) with rfl | ht
    · have : Set.Ioi (⊤ : Time) = ∅ := Set.Ioi_top
      rw [this]; unfold ContinuousWithinAt; rw [nhdsWithin_empty]; exact tendsto_bot
    · have h : ∀ᶠ s in 𝓝[>] t, S s ω = S t ω := by
        filter_upwards [Ioo_mem_nhdsGT (lt_tm_level ht)] with s hs
        have h1 : level s = level t := level_eq ((tm_level_le ht).trans hs.1.le) hs.2
        rw [S_eq (hs.2.trans (tm_lt_top _)), S_eq ht, h1]
      exact (tendsto_const_nhds (x := S t ω)).congr' (h.mono fun s hs => hs.symm)
  · intro t
    -- on the left of `t` the path is constant near `t`
    rcases eq_or_lt_of_le (le_top : t ≤ ⊤) with rfl | ht
    · refine ⟨b ω, (tendsto_const_nhds (x := b ω)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (tm_lt_top (ω + 1))] with s hs
      show b ω = S s ω
      unfold S; rw [ite_eq_right]; exact not_lt.mpr hs.1.le
    · rcases eq_or_lt_of_le (tm_level_le ht) with h | h
      · rcases Nat.eq_zero_or_pos (level t) with h0 | h0
        · have h1 : t = ⊥ := by rw [← h, h0, tm_zero]
          refine ⟨0, ?_⟩
          rw [h1, Set.Iio_bot, nhdsWithin_empty]; exact tendsto_bot
        · obtain ⟨j, hj⟩ : ∃ j, level t = j + 1 := ⟨level t - 1, by omega⟩
          rw [hj] at h
          refine ⟨D j ω, (tendsto_const_nhds (x := D j ω)).congr' ?_⟩
          have hlt : tm j < t := by rw [← h]; exact tm_lt.mpr (Nat.lt_succ_self j)
          filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
          have h2 : level s = j := level_eq hs.1.le (by rw [h]; exact hs.2)
          rw [S_eq (hs.2.trans ht), h2]
      · refine ⟨S t ω, (tendsto_const_nhds (x := S t ω)).congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h] with s hs
        have h2 : level s = level t := level_eq hs.1.le (hs.2.trans (lt_tm_level ht))
        rw [S_eq (hs.2.trans ht), S_eq ht, h2]

/-! ### Expectations of the price -/

section Measure

variable (μ : @Measure ℕ ⊤) [IsProbabilityMeasure μ]

/-- Probability that the price has not stopped after `k` steps. -/
noncomputable def G (k : ℕ) : ℝ := μ.real (Set.Ici k)

/-- Probability of state `k`. -/
noncomputable def q (k : ℕ) : ℝ := μ.real {k}

/-- Expected change of the price in step `k + 1`. -/
noncomputable def J (k : ℕ) : ℝ := a (k + 1) * G μ (k + 1) + b k * q μ k - a k * G μ k

lemma G_zero : G μ 0 = 1 := by
  have : Set.Ici (0 : ℕ) = Set.univ := by ext x; simp
  unfold G; rw [this]; simp

lemma G_succ (k : ℕ) : G μ k = q μ k + G μ (k + 1) := by
  have h : Set.Ici k = {k} ∪ Set.Ici (k + 1) := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
  unfold G q
  rw [h, measureReal_union (by simp) (MeasurableSet.of_discrete)]


lemma G_nonneg (k : ℕ) : 0 ≤ G μ k := measureReal_nonneg
lemma q_nonneg (k : ℕ) : 0 ≤ q μ k := measureReal_nonneg

lemma integrable_bdd (f : ℕ → ℝ) (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 3) : Integrable f μ :=
  Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 3
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf ω).1]; exact (hf ω).2)

lemma int_step (k : ℕ) (B : Set ℕ) (hB : Set.Ici k ⊆ B) :
    ∫ ω in B, D (k + 1) ω ∂μ = ∫ ω in B, D k ω ∂μ + J μ k := by
  have h1 : ∫ ω in B, D (k + 1) ω ∂μ - ∫ ω in B, D k ω ∂μ
      = ∫ ω in B, (D (k + 1) ω - D k ω) ∂μ :=
    (integral_sub (integrable_bdd μ _ (D_mem _)).integrableOn
      (integrable_bdd μ _ (D_mem _)).integrableOn).symm
  have h2 : ∫ ω in B, (D (k + 1) ω - D k ω) ∂μ = ∫ ω, (D (k + 1) ω - D k ω) ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : ¬ k ≤ x := fun h => hx (hB h)
    unfold D
    rw [ite_eq_right this, ite_eq_right (by omega), sub_self]
  have h3 : (fun ω => D (k + 1) ω - D k ω)
      = fun ω => ({k} : Set ℕ).indicator (fun _ => b k - a k) ω
        + (Set.Ici (k + 1)).indicator (fun _ => a (k + 1) - a k) ω := by
    funext ω
    unfold D
    rcases lt_trichotomy ω k with h | h | h
    · rw [Set.indicator_of_notMem (by simpa using h.ne), Set.indicator_of_notMem (by simp; omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · subst h
      rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by simp),
        ite_eq_right (by omega), ite_eq_left le_rfl]; ring
    · rw [Set.indicator_of_notMem (by simpa using h.ne'), Set.indicator_of_mem (by simp; omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]; ring
  have h4 : ∫ ω, (D (k + 1) ω - D k ω) ∂μ = J μ k := by
    rw [h3, integral_add ((integrable_const _).indicator MeasurableSet.of_discrete)
      ((integrable_const _).indicator MeasurableSet.of_discrete), integral_indicator_const _ MeasurableSet.of_discrete,
      integral_indicator_const _ MeasurableSet.of_discrete]
    have := G_succ μ k
    unfold J
    simp only [smul_eq_mul]
    change q μ k * _ + G μ (k + 1) * _ = _
    rw [this]; ring
  linarith

/-- If the expected change, times a sign `e`, is never positive, then the integrals of the price
over known events, times `e`, do not rise. -/
lemma int_mono (e : ℝ) (hJ : ∀ k, e * J μ k ≤ 0) {s t : Time} (hst : s ≤ t) (B : Set ℕ)
    (hB : MeasurableSet[F s] B) : e * ∫ ω in B, S t ω ∂μ ≤ e * ∫ ω in B, S s ω ∂μ := by
  rcases eq_or_lt_of_le (le_top : s ≤ ⊤) with rfl | hs
  · rw [top_le_iff.mp hst]
  by_cases hd : ∃ x ∈ B, level s ≤ x
  · obtain ⟨x, hxB, hx⟩ := hd
    have hsub : Set.Ici (level s) ⊆ B := fun y hy =>
      (hB x y ((alive_iff hs x).mpr hx) ((alive_iff hs y).mpr hy)).mp hxB
    have hstep : ∀ n, e * ∫ ω in B, D (level s + n) ω ∂μ ≤ e * ∫ ω in B, D (level s) ω ∂μ := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [← add_assoc, int_step μ (level s + n) B
          (fun y hy => hsub (le_trans (Nat.le_add_right _ _) hy)), mul_add]
        linarith [hJ (level s + n)]
    rcases eq_or_lt_of_le (le_top : t ≤ ⊤) with rfl | ht
    · rw [S_top, S_eq hs]
      have hlim : Tendsto (fun n => ∫ ω in B, D (level s + n) ω ∂μ) atTop
          (𝓝 (∫ ω in B, b ω ∂μ)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 3)
          (fun n => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _) ?_ ?_
        · intro n
          refine Eventually.of_forall fun ω => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (D_mem _ ω).1]; exact (D_mem _ ω).2
        · refine Eventually.of_forall fun ω => ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop ω] with n hn
          unfold D; rw [ite_eq_right (by omega)]
      exact le_of_tendsto (hlim.const_mul e) (Eventually.of_forall hstep)
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (level_mono hst ht)
      rw [S_eq ht, S_eq hs, hn]; exact hstep n
  · push Not at hd
    have : ∫ ω in B, S t ω ∂μ = ∫ ω in B, S s ω ∂μ := by
      refine setIntegral_congr_fun trivial fun x hx => ?_
      have h1 : ¬ Alive s x := fun h => absurd ((alive_iff hs x).mp h) (not_le.mpr (hd x hx))
      have h2 : ¬ Alive t x := fun h => h1 (hst.trans_lt h)
      unfold S; simp only [ite_eq_right h1, ite_eq_right h2]
    rw [this]

lemma super_of_J (hJ : ∀ k, J μ k ≤ 0) : Supermartingale S F μ := by
  have h : Submartingale (-S) F μ := by
    refine submartingale_of_setIntegral_le (fun t => (S_adapted t).neg)
      (fun t => (integrable_bdd μ _ (S_mem t)).neg) fun s t hst B hB => ?_
    have := int_mono μ 1 (by simpa using hJ) hst B hB
    simp only [Pi.neg_apply, integral_neg]
    linarith
  simpa using h.neg

lemma mart_of_J (hJ : ∀ k, J μ k = 0) : Martingale S F μ := by
  refine martingale_iff.mpr ⟨super_of_J μ fun k => (hJ k).le, ?_⟩
  refine submartingale_of_setIntegral_le S_adapted
      (fun t => integrable_bdd μ _ (S_mem t)) fun s t hst B hB => ?_
  have := int_mono μ (-1) (fun k => by rw [hJ k]; simp) hst B hB
  linarith

lemma meas_Ici (k : ℕ) : MeasurableSet[F (tm k)] (Set.Ici k) := by
  intro ω ω' h1 h2
  rw [alive_iff (tm_lt_top k), level_tm] at h1 h2
  exact ⟨fun _ => h2, fun _ => h1⟩

lemma J_of_super (h : Supermartingale S F μ) (k : ℕ) : J μ k ≤ 0 := by
  have h1 := h.setIntegral_le (tm_le.mpr (Nat.le_succ k)) (meas_Ici k)
  rw [S_tm, S_tm, int_step μ k _ subset_rfl] at h1
  linarith

lemma J_of_local (h : IsLocalMartingale S F μ) (k : ℕ) : J μ k = 0 := by
  obtain ⟨τ, -, -, hlim, hmart⟩ := h
  have key : ∀ j, Tendsto (fun n => ∫ ω in Set.Ici k, S (min (tm j) (τ n ω)) ω ∂μ) atTop
      (𝓝 (∫ ω in Set.Ici k, S (tm j) ω ∂μ)) := by
    intro j
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 3)
      (fun n => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (S_mem _ ω).1]; exact (S_mem _ ω).2
    · refine ae_restrict_of_ae ?_
      filter_upwards [hlim] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (lt_mem_nhds (tm_lt_top j))] with n hn
      rw [min_eq_left hn.le]
  have heq : ∀ n, ∫ ω in Set.Ici k, S (min (tm k) (τ n ω)) ω ∂μ
      = ∫ ω in Set.Ici k, S (min (tm (k + 1)) (τ n ω)) ω ∂μ := fun n =>
    (hmart n).setIntegral_eq (tm_le.mpr (Nat.le_succ k)) (meas_Ici k)
  have h1 := tendsto_nhds_unique (key k) ((key (k + 1)).congr fun n => (heq n).symm)
  rw [S_tm, S_tm, int_step μ k _ subset_rfl] at h1
  linarith

lemma local_of_mart (h : Martingale S F μ) : IsLocalMartingale S F μ := by
  refine ⟨fun _ _ => ⊤, fun n t => ?_, fun _ => monotone_const,
    Eventually.of_forall fun _ => tendsto_const_nhds, fun n => ?_⟩
  · intro ω ω' _ _; exact Iff.rfl
  · simpa using h

/-! ### What the two steps of a round say -/

lemma J_even (n : ℕ) :
    J μ (2 * n) = (1 / 2) ^ n * (G μ (2 * n + 1) - 1 / 2 * G μ (2 * n)) := by
  have h := G_succ μ (2 * n)
  unfold J
  rw [a_odd, a_even, b_even, show q μ (2 * n) = G μ (2 * n) - G μ (2 * n + 1) by linarith]
  ring

lemma J_odd (n : ℕ) :
    J μ (2 * n + 1) = (1 + 1 / 2 * (1 / 2) ^ n) * G μ (2 * n + 2) - G μ (2 * n + 1) := by
  have h := G_succ μ (2 * n + 1)
  unfold J
  rw [show 2 * n + 1 + 1 = 2 * n + 2 from rfl] at *
  rw [a_odd, a_next, b_odd, show q μ (2 * n + 1) = G μ (2 * n + 1) - G μ (2 * n + 2) by linarith]
  ring

lemma sum_V (hJ : ∀ n, J μ (2 * n) ≤ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), q μ k * V k ≤ 1 - 2 ^ n * G μ (2 * n) := by
  induction n with
  | zero => simp [G_zero]
  | succ n ih =>
    have h1 := hJ n
    rw [J_even] at h1
    have h2 : G μ (2 * n + 1) ≤ 1 / 2 * G μ (2 * n) := by
      by_contra hc
      push Not at hc
      nlinarith [half_pos n, mul_pos (half_pos n) (sub_pos.mpr hc)]
    have h3 := G_succ μ (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      V_even, V_odd, show q μ (2 * n + 1) = G μ (2 * n + 1) - G μ (2 * n + 1 + 1) by linarith,
      pow_succ]
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

/-- A bound on the partial sums gives integrability and a bound on the expectation. -/
lemma int_V {c : ℝ} (hc : ∀ n, ∑ k ∈ Finset.range (2 * n), q μ k * V k ≤ c) :
    Integrable V μ ∧ ∫ ω, V ω ∂μ ≤ c := by
  have hnn : ∀ k, 0 ≤ q μ k * V k := fun k => mul_nonneg (q_nonneg μ k) (V_nonneg k)
  have hall : ∀ n, ∑ k ∈ Finset.range n, q μ k * V k ≤ c := fun n =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ 2 * n))
      fun k _ _ => hnn k).trans (hc n)
  have hint : Integrable V μ := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall V_nonneg), lintegral_countable']
    refine lt_of_le_of_lt (ENNReal.tsum_le_of_sum_range_le (c := ENNReal.ofReal c) fun n => ?_)
      ENNReal.ofReal_lt_top
    have : ∀ k, ENNReal.ofReal (V k) * μ {k} = ENNReal.ofReal (q μ k * V k) := by
      intro k
      rw [mul_comm (q μ k), ENNReal.ofReal_mul (V_nonneg k)]
      congr 1
      exact (ofReal_measureReal (measure_ne_top μ _)).symm
    simp only [this]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
    exact ENNReal.ofReal_le_ofReal (hall n)
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  exact Real.tsum_le_of_sum_range_le hnn hall

lemma le_int_V (hint : Integrable V μ) {c : ℝ}
    (hc : ∀ n, ∑ k ∈ Finset.range n, q μ k * V k ≤ c) (n : ℕ) :
    ∑ k ∈ Finset.range n, q μ k * V k ≤ ∫ ω, V ω ∂μ := by
  have hnn : ∀ k, 0 ≤ q μ k * V k := fun k => mul_nonneg (q_nonneg μ k) (V_nonneg k)
  rw [integral_countable hint]
  exact (_root_.summable_of_sum_range_le hnn hc).sum_le_tsum _ fun k _ => hnn k

lemma super_bound (hJ : ∀ k, J μ k ≤ 0) : Integrable V μ ∧ ∫ ω, V ω ∂μ ≤ 1 := by
  refine int_V μ fun n => (sum_V μ (fun n => hJ _) n).trans ?_
  have : 0 ≤ 2 ^ n * G μ (2 * n) := mul_nonneg (by positivity) (G_nonneg μ _)
  linarith

lemma local_bound (hJ : ∀ k, J μ k = 0) : ∫ ω, V ω ∂μ ≤ 2 / 3 := by
  have key : ∀ n, (1 + 2 * (1 / 2) ^ n) / 3 ≤ 2 ^ n * G μ (2 * n) := by
    intro n
    induction n with
    | zero => simp [G_zero]; norm_num
    | succ n ih =>
      have h1 := hJ (2 * n)
      rw [J_even] at h1
      have h2 : G μ (2 * n + 1) = 1 / 2 * G μ (2 * n) := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (half_pos n).ne'
        · linarith
      have h3 := hJ (2 * n + 1)
      rw [J_odd, h2] at h3
      have hx := half_pos n
      have hx1 := half_le n
      set x : ℝ := (1 / 2) ^ n
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_succ, pow_succ]
      -- (1 + x/2) * c' = c, with c' = 2^(n+1) G(2n+2) and c = 2^n G(2n)
      have h4 : (1 + 1 / 2 * x) * (2 ^ n * 2 * G μ (2 * n + 2)) = 2 ^ n * G μ (2 * n) := by
        linear_combination (2 ^ n * 2) * h3
      have h5 : (1 + 1 / 2 * x) * ((1 + 2 * (x * (1 / 2))) / 3)
          ≤ (1 + 1 / 2 * x) * (2 ^ n * 2 * G μ (2 * n + 2)) := by
        rw [h4]; refine le_trans ?_ ih; nlinarith
      exact le_of_mul_le_mul_left h5 (by linarith)
  refine (int_V μ fun n => (sum_V μ (fun n => (hJ _).le) n).trans ?_).2
  linarith [key n, half_pos n]

end Measure

/-! ### The two measures -/

/-- A measure on the states with given probabilities of not having stopped. -/
lemma exists_measure (g : ℕ → ℝ) (h0 : g 0 = 1) (hd : ∀ k, g (k + 1) < g k)
    (hlim : Tendsto g atTop (𝓝 0)) :
    ∃ μ : @Measure ℕ ⊤, IsProbabilityMeasure μ ∧ (∀ k, 0 < q μ k) ∧ ∀ k, G μ k = g k := by
  have hnn : ∀ k, 0 ≤ g k - g (k + 1) := fun k => (sub_pos.mpr (hd k)).le
  have hs : HasSum (fun k => g k - g (k + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have : ∀ n, ∑ k ∈ Finset.range n, (g k - g (k + 1)) = 1 - g n := by
      intro n; rw [Finset.sum_range_sub', h0]
    simp only [this]
    simpa using hlim.const_sub 1
  have hs' : HasSum (fun k => ENNReal.ofReal (g k - g (k + 1))) 1 := by
    have h := CompleteLattice.summable.hasSum (f := fun k => ENNReal.ofReal (g k - g (k + 1)))
    rwa [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq, ENNReal.ofReal_one] at h
  let p : PMF ℕ := ⟨fun k => ENNReal.ofReal (g k - g (k + 1)), hs'⟩
  refine ⟨@PMF.toMeasure ℕ ⊤ p, inferInstance, ?_⟩
  have hq : ∀ k, q (@PMF.toMeasure ℕ ⊤ p) k = g k - g (k + 1) := by
    intro k
    unfold q Measure.real
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    exact ENNReal.toReal_ofReal (hnn k)
  refine ⟨fun k => by rw [hq]; exact sub_pos.mpr (hd k), fun k => ?_⟩
  induction k with
  | zero => rw [G_zero, h0]
  | succ k ih => have := G_succ (@PMF.toMeasure ℕ ⊤ p) k; rw [ih, hq] at this; linarith

lemma null_of_pos (μ : @Measure ℕ ⊤) (h : ∀ k, 0 < q μ k) (B : Set ℕ) (hB : μ B = 0) : B = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : μ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hB
  have h2 := h x
  unfold q Measure.real at h2
  rw [h1] at h2
  simp at h2

/-- Under `R` every step stops the price with probability one half. -/
lemma exists_R : ∃ μ : @Measure ℕ ⊤, IsProbabilityMeasure μ ∧ (∀ k, 0 < q μ k) ∧
    ∀ k, G μ k = (1 / 2) ^ k := by
  refine exists_measure _ (by norm_num) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [pow_succ]; linarith [half_pos k]

/-- Probability of going on in step `k + 1` under the martingale measure. -/
noncomputable def cont (k : ℕ) : ℝ := if k % 2 = 0 then 1 / 2 else 1 / (1 + 1 / 2 * (1 / 2) ^ (k / 2))

/-- Probability of not having stopped after `k` steps under the martingale measure. -/
noncomputable def gP : ℕ → ℝ
  | 0 => 1
  | k + 1 => gP k * cont k

lemma cont_mem (k : ℕ) : 0 < cont k ∧ cont k < 1 := by
  have h := half_pos (k / 2)
  unfold cont
  split_ifs
  · norm_num
  · refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith

lemma gP_pos (k : ℕ) : 0 < gP k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact mul_pos ih (cont_mem k).1

lemma gP_lt (k : ℕ) : gP (k + 1) < gP k := by
  show gP k * cont k < gP k
  nlinarith [gP_pos k, (cont_mem k).2]

lemma gP_even (n : ℕ) : gP (2 * n) ≤ (1 / 2) ^ n := by
  induction n with
  | zero => simp [gP]
  | succ n ih =>
    have h1 := gP_lt (2 * n + 1)
    have h2 : gP (2 * n + 1) = gP (2 * n) * (1 / 2) := by
      show gP (2 * n) * cont (2 * n) = _
      simp [cont]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    linarith

lemma gP_tendsto : Tendsto gP atTop (𝓝 0) := by
  have hanti : Antitone gP := antitone_nat_of_succ_le fun k => (gP_lt k).le
  have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ (k / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop (by norm_num))
  refine squeeze_zero (fun k => (gP_pos k).le) (fun k => ?_) h1
  exact (hanti (Nat.mul_div_le k 2)).trans (gP_even (k / 2))

lemma exists_P : ∃ μ : @Measure ℕ ⊤, IsProbabilityMeasure μ ∧ (∀ k, 0 < q μ k) ∧
    ∀ k, G μ k = gP k :=
  exists_measure _ rfl gP_lt gP_tendsto

/-! ### The answer -/

/-- **Answer to the open question of Pulido (2014), Section 5: no.**
There is a market with one asset, whose price is adapted, càdlàg and between 0 and 3, on a filtered
probability space with the usual conditions, and a claim `f ≥ -1`, such that
* there is an equivalent local martingale measure,
* `f` is integrable under every equivalent supermartingale measure, and the supremum of `E^Q f`
  over these measures is `0` and is attained,
* but `E^{P'} f ≤ -1/3` for every equivalent local martingale measure `P'`; so none of them gives
  the claim the value that is attained. -/
theorem pulido_question :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration Time m)
      (S : Time → Ω → ℝ) (f : Ω → ℝ),
      IsProbabilityMeasure P ∧ UsualConditions P F ∧
      StronglyAdapted F S ∧ (∀ ω, IsCadlag fun t => S t ω) ∧
      (∀ t ω, 0 ≤ S t ω ∧ S t ω ≤ 3) ∧ (∀ ω, -1 ≤ f ω) ∧
      (Mloc P F S).Nonempty ∧
      (∀ Q ∈ Msup P F S, Integrable f Q ∧ ∫ ω, f ω ∂Q ≤ 0) ∧
      (∃ R ∈ Msup P F S, ∫ ω, f ω ∂R = 0) ∧
      (∀ P' ∈ Mloc P F S, Integrable f P' ∧ ∫ ω, f ω ∂P' ≤ -1 / 3) := by
  obtain ⟨R, hR, hRq, hRG⟩ := exists_R
  obtain ⟨M, hM, hMq, hMG⟩ := exists_P
  have hval : ∀ (Q : @Measure ℕ ⊤), IsProbabilityMeasure Q → Integrable V Q →
      Integrable (fun ω => V ω - 1) Q ∧ ∫ ω, (V ω - 1) ∂Q = ∫ ω, V ω ∂Q - 1 := by
    intro Q hQ hV
    refine ⟨hV.sub (integrable_const _), ?_⟩
    rw [integral_sub hV (integrable_const _)]; simp
  refine ⟨ℕ, ⊤, R, F, S, fun ω => V ω - 1, hR, ?_, S_adapted, S_cadlag, S_mem,
    fun ω => by linarith [V_nonneg ω], ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t ht B hB ω ω' h1 h2
      have h3 := lt_tm_level ht
      obtain ⟨s, hs1, hs2⟩ := exists_between h3
      have hst : s < ⊤ := hs2.trans (tm_lt_top _)
      have hl : level s = level t := level_eq ((tm_level_le ht).trans hs1.le) hs2
      refine hB s hs1 ω ω' ?_ ?_
      · rw [alive_iff hst, hl]; exact (alive_iff ht ω).mp h1
      · rw [alive_iff hst, hl]; exact (alive_iff ht ω').mp h2
    · intro B hB
      rw [null_of_pos R hRq B hB]; exact @MeasurableSet.empty ℕ (F ⊥)
    · intro B hB
      have hal : ∀ ω, Alive ⊥ ω := fun ω => by
        rw [← tm_zero]; exact tm_lt.mpr (Nat.succ_pos ω)
      by_cases h0 : (0 : ℕ) ∈ B
      · right
        have : B = Set.univ := Set.eq_univ_of_forall fun x => (hB 0 x (hal 0) (hal x)).mp h0
        rw [this]; simp
      · left
        have : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          h0 ((hB 0 x (hal 0) (hal x)).mpr hx)
        rw [this]; simp
    · intro B _ ω ω' h1 _
      exact absurd h1 (not_alive_top ω)
  · -- the martingale measure
    refine ⟨M, ⟨hM, fun B hB => ?_, fun B hB => ?_⟩, local_of_mart M (mart_of_J M fun k => ?_)⟩
    · rw [null_of_pos R hRq B hB]; simp
    · rw [null_of_pos M hMq B hB]; simp
    · rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [J_even, hMG, hMG]
        have : gP (2 * n + 1) = gP (2 * n) * (1 / 2) := by
          show gP (2 * n) * cont (2 * n) = _
          simp [cont]
        rw [this]; ring
      · rw [J_odd, hMG, hMG]
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : (2 * n + 1) / 2 = n := by omega
        have : gP (2 * n + 2) = gP (2 * n + 1) * (1 / (1 + 1 / 2 * (1 / 2) ^ n)) := by
          show gP (2 * n + 1) * cont (2 * n + 1) = _
          unfold cont; rw [h1, h2]; simp
        rw [this]
        have := half_pos n
        field_simp
        ring
  · rintro Q ⟨⟨hQ, -, -⟩, hS⟩
    obtain ⟨h1, h2⟩ := super_bound Q (J_of_super Q hS)
    obtain ⟨h3, h4⟩ := hval Q hQ h1
    exact ⟨h3, by rw [h4]; linarith⟩
  · have hJR : ∀ k, J R k ≤ 0 := by
      intro k
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [J_even, hRG, hRG, pow_succ]; exact le_of_eq (by ring)
      · rw [J_odd, hRG, hRG, pow_succ _ (2 * n + 1)]
        have h1 := half_pos n; have h2 := half_le n; have h3 := half_pos (2 * n + 1)
        nlinarith
    refine ⟨R, ⟨⟨hR, fun _ h => h, fun _ h => h⟩, super_of_J R hJR⟩, ?_⟩
    obtain ⟨h1, h2⟩ := super_bound R hJR
    rw [(hval R hR h1).2]
    have hsum : ∀ n, ∑ k ∈ Finset.range (2 * n), q R k * V k = 1 - (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h3 := G_succ R (2 * n + 1)
        rw [hRG, hRG] at h3
        have h4 : q R (2 * n + 1) = 1 / 4 * ((1 / 2) ^ n * (1 / 2) ^ n) := by
          rw [show 2 * n + 1 + 1 = n + n + 2 by ring, show 2 * n + 1 = n + n + 1 by ring] at h3
          rw [show 2 * n + 1 = n + n + 1 by ring]
          rw [pow_succ, pow_add _ (n + n) 2, pow_add] at h3
          linarith
        have h5 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, V_even, V_odd, h4, pow_succ, pow_succ]
        linear_combination (1 / 2 * (1 / 2) ^ n) * h5
    have hall : ∀ n, ∑ k ∈ Finset.range n, q R k * V k ≤ 1 := fun n =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ 2 * n))
        fun k _ _ => mul_nonneg (q_nonneg R k) (V_nonneg k)).trans
        (by rw [hsum]; linarith [half_pos n])
    have hge : ∀ n : ℕ, 1 - ((1 : ℝ) / 2) ^ n ≤ ∫ ω, V ω ∂R := fun n => by
      rw [← hsum n]; exact le_int_V R h1 hall _
    have hlim : Tendsto (fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ n) atTop (𝓝 (1 - 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_sub 1
    have := le_of_tendsto' hlim hge
    linarith
  · rintro Q ⟨⟨hQ, -, -⟩, hS⟩
    have hJ := J_of_local Q hS
    obtain ⟨h1, -⟩ := super_bound Q fun k => (hJ k).le
    obtain ⟨h3, h4⟩ := hval Q hQ h1
    exact ⟨h3, by rw [h4]; linarith [local_bound Q hJ]⟩

end ShortBan

#print axioms ShortBan.pulido_question
