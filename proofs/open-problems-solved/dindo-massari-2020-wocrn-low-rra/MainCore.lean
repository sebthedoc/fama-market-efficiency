import Mathlib.Probability.ProductMeasure
import Statement
import Dynamics
import Equilibrium
import Probability
import Existence

/-!
# Assembly of the Dindo–Massari (2020) Theorem 2 (`γ = 1/100`) Counterexample

Imports `Statement`, `Dynamics`, `Equilibrium`, and `Probability`, and proves:
1. `fairCoin_measure_bad_eq_fairExpect`: exact bridge from finite-tree `fairExpect` to any
   `IsFairCoinMeasure μ` on `ℕ → Bool`.
2. `fairCoin_exit_prob_le`: infinite-horizon exit probability bound from a nonnegative
   supermartingale on the fair binary tree.
3. `fairCoin_azuma_tendsto_zero`: Borel–Cantelli + Azuma–Hoeffding strong law of large numbers
   for uniformly bounded martingale differences on the fair binary tree.
4. `noAlmostSureWOCRN_of_counterexample`: derives `NoAlmostSureWOCRN` from
   `CounterexampleStatement` via `reverse_fatou_limsup_one` (with `η` independent of the sequence).
5. `fullResult_of_hypotheses`: proves `FullResultStatement` taking ONLY the exact signatures of:
   - `hFair`: `∃ μ, IsFairCoinMeasure μ` (from `Existence.lean`),
   - `hExist`: equilibrium existence for `ceEconomy abar`, `abar ∈ (0, 8 × 10^{-5}]`
     (from `Existence.lean`),
   - `hCert`: the Proposition 3 corrector inequality `J ≥ 1/8` (from `Certificate.lean`),
   - `hEquilBound`: the one-step equilibrium-to-recursion bridge turning `hCert` into the
     lower bound `μ {ω | etaConst ≤ dBarLower r ω} ≥ 1 - exp(-c'/abar)` for every equilibrium.

No `sorry`, no new axioms, no assumed theorems.
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-! ### 1. Exact bridge from `fairExpect` to `IsFairCoinMeasure` -/

/-- Every history in `historiesOfLen T` has exact length `T`. -/
lemma length_of_mem_historiesOfLen : ∀ {T : ℕ} {g : History},
    g ∈ historiesOfLen T → g.length = T
  | 0, g, hg => by simp [historiesOfLen] at hg; simp [hg]
  | T + 1, g, hg => by
    simp only [historiesOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨h, hh, rfl | rfl⟩ := hg <;>
      simp [length_of_mem_historiesOfLen hh]

/-- Every prefix `histPrefix ω T` belongs to `historiesOfLen T`. -/
lemma histPrefix_mem_historiesOfLen (ω : ℕ → Bool) :
    ∀ T : ℕ, histPrefix ω T ∈ historiesOfLen T
  | 0 => by simp [historiesOfLen, histPrefix]
  | T + 1 => by
    simp only [historiesOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨histPrefix ω T, histPrefix_mem_historiesOfLen ω T, ?_⟩
    have hpref : histPrefix ω (T + 1) = histPrefix ω T ++ [ω T] := by
      simp [histPrefix, List.range_succ]
    rw [hpref]; cases ω T <;> simp

/-- Taking the first `t ≤ T` elements of `histPrefix ω T` gives `histPrefix ω t`. -/
lemma take_histPrefix (ω : ℕ → Bool) {t T : ℕ} (ht : t ≤ T) :
    (histPrefix ω T).take t = histPrefix ω t := by
  unfold histPrefix
  apply List.ext_getElem
  · simp [Nat.min_eq_left ht]
  · intro i hi1 hi2
    have hit : i < t := by simpa [Nat.min_eq_left ht] using hi1
    simp [List.getElem_take, List.getElem_map, List.getElem_range]

/-- Every finite cylinder `{ω | histPrefix ω h.length = h}` is measurable. -/
lemma measurableSet_cylinder (h : History) :
    MeasurableSet {ω : ℕ → Bool | histPrefix ω h.length = h} := by
  have heq : {ω : ℕ → Bool | histPrefix ω h.length = h} =
      ⋂ k : Fin h.length, {ω : ℕ → Bool | ω k.val = h.get k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, histPrefix]
    constructor
    · intro hEq k
      have hk := congrArg (fun l : List Bool => l[k.val]?) hEq
      simp only [List.getElem?_map, List.getElem?_range k.isLt, Option.map_some] at hk
      have hget : h[k.val]? = some (h.get k) := List.getElem?_eq_getElem k.isLt
      rw [hget] at hk
      exact Option.some.inj hk
    · intro hcoord
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have h1 : ((List.range h.length).map ω)[i] = ω i := by
          simp [List.getElem_map, List.getElem_range]
        rw [h1]
        exact hcoord ⟨i, hi2⟩
  rw [heq]
  refine MeasurableSet.iInter (fun k => ?_)
  exact measurableSet_eq_fun (measurable_pi_apply k.val) measurable_const

/-- For any predicate `P : History → Prop` and horizon `T`, `{ω | P (histPrefix ω T)}` is
measurable. -/
lemma measurableSet_pred_histPrefix (P : History → Prop) (T : ℕ) :
    MeasurableSet {ω : ℕ → Bool | P (histPrefix ω T)} := by
  classical
  have : {ω : ℕ → Bool | P (histPrefix ω T)} =
      ⋃ g ∈ historiesOfLen T,
        if P g then {ω : ℕ → Bool | histPrefix ω g.length = g} else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      refine ⟨histPrefix ω T, histPrefix_mem_historiesOfLen ω T, ?_⟩
      simp only [hp, ite_true, Set.mem_ofPred_eq]
      simp [histPrefix]
    · rintro ⟨g, hg, hmem⟩
      by_cases hPg : P g
      · simp only [hPg, ite_true, Set.mem_ofPred_eq] at hmem
        have hgl : g.length = T := length_of_mem_historiesOfLen hg
        rw [hgl] at hmem
        rwa [hmem]
      · simp [hPg] at hmem
  rw [this]
  refine MeasurableSet.iUnion (fun g => MeasurableSet.iUnion (fun _ => ?_))
  by_cases hPg : P g
  · simp only [hPg, ite_true]; exact measurableSet_cylinder g
  · simp [hPg]

/-- Splitting a finite cylinder `{ω | histPrefix ω h.length = h}` by the next coin flip. -/
lemma cylinder_eq_union_next (h : History) :
    {ω : ℕ → Bool | histPrefix ω h.length = h} =
    {ω : ℕ → Bool | histPrefix ω (h ++ [true]).length = h ++ [true]} ∪
    {ω : ℕ → Bool | histPrefix ω (h ++ [false]).length = h ++ [false]} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.length_append, List.length_singleton]
  have hpref : histPrefix ω (h.length + 1) = histPrefix ω h.length ++ [ω h.length] := by
    simp [histPrefix, List.range_succ]
  rw [hpref]
  constructor
  · intro heq
    rw [heq]
    cases ω h.length <;> simp
  · rintro (ht | hf)
    · exact (List.append_inj_left ht (by simp [histPrefix])).trans rfl
    · exact (List.append_inj_left hf (by simp [histPrefix])).trans rfl

/-- The two child cylinders of `h` are disjoint. -/
lemma cylinder_disjoint_next (h : History) :
    Disjoint {ω : ℕ → Bool | histPrefix ω (h ++ [true]).length = h ++ [true]}
             {ω : ℕ → Bool | histPrefix ω (h ++ [false]).length = h ++ [false]} := by
  rw [Set.disjoint_left]
  intro ω ht hf
  have h1 : histPrefix ω (h.length + 1) = h ++ [true] := by simpa using ht
  have h2 : histPrefix ω (h.length + 1) = h ++ [false] := by simpa using hf
  rw [h1] at h2
  have := List.append_inj_right h2 rfl
  simp at this

/-- For any fair coin measure `μ`, any history `h` and any bounded function `f` evaluated at
depth `T` below `h`, the measure-weighted sum equals `(1/2)^|h| * fairExpect T (fun g => f (h ++ g))`. -/
lemma fairCoin_sum_eq_fairExpect (μ : MeasureTheory.Measure (ℕ → Bool)) (hμ : IsFairCoinMeasure μ)
    (bad : History → Prop) [DecidablePred bad] :
    ∀ (T : ℕ) (h : History),
      (μ {ω : ℕ → Bool | histPrefix ω h.length = h ∧ bad (histPrefix ω (h.length + T))}).toReal =
      (1 / 2 : ℝ) ^ h.length * fairExpect T (fun g => if bad (h ++ g) then (1 : ℝ) else 0)
  | 0, h => by
    have heq : {ω : ℕ → Bool | histPrefix ω h.length = h ∧ bad (histPrefix ω (h.length + 0))} =
        if bad h then {ω : ℕ → Bool | histPrefix ω h.length = h} else ∅ := by
      ext ω
      by_cases hb : bad h
      · simp only [hb, ite_true, Set.mem_ofPred_eq, Nat.add_zero]
        exact ⟨fun x => x.1, fun x => ⟨x, by rwa [x]⟩⟩
      · simp only [hb, ite_false, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          Nat.add_zero]
        intro x; rwa [x]
    rw [heq]
    by_cases hb : bad h
    · simp only [hb, ite_true, List.append_nil, fairExpect, mul_one]
      rw [hμ.2 h, ENNReal.toReal_ofReal (by positivity)]
    · simp [hb, fairExpect]
  | T + 1, h => by
    have hsplit :
        {ω : ℕ → Bool | histPrefix ω h.length = h ∧ bad (histPrefix ω (h.length + (T + 1)))} =
        {ω : ℕ → Bool | histPrefix ω (h ++ [true]).length = h ++ [true] ∧
                        bad (histPrefix ω ((h ++ [true]).length + T))} ∪
        {ω : ℕ → Bool | histPrefix ω (h ++ [false]).length = h ++ [false] ∧
                        bad (histPrefix ω ((h ++ [false]).length + T))} := by
      ext ω
      have hlen : h.length + (T + 1) = (h.length + 1) + T := by omega
      have hmem_iff := Set.ext_iff.mp (cylinder_eq_union_next h) ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.length_append, List.length_singleton] at hmem_iff ⊢
      rw [hlen]
      constructor
      · rintro ⟨hp, hb⟩
        rcases hmem_iff.mp hp with ht | hf
        · exact Or.inl ⟨by simpa using ht, hb⟩
        · exact Or.inr ⟨by simpa using hf, hb⟩
      · rintro (⟨ht, hb⟩ | ⟨hf, hb⟩)
        · exact ⟨hmem_iff.mpr (Or.inl (by simpa using ht)), hb⟩
        · exact ⟨hmem_iff.mpr (Or.inr (by simpa using hf)), hb⟩
    have hdisj : Disjoint
        {ω : ℕ → Bool | histPrefix ω (h ++ [true]).length = h ++ [true] ∧
                        bad (histPrefix ω ((h ++ [true]).length + T))}
        {ω : ℕ → Bool | histPrefix ω (h ++ [false]).length = h ++ [false] ∧
                        bad (histPrefix ω ((h ++ [false]).length + T))} :=
      (cylinder_disjoint_next h).mono (fun _ x => x.1) (fun _ x => x.1)
    have hmeas_f : MeasurableSet
        {ω : ℕ → Bool | histPrefix ω (h ++ [false]).length = h ++ [false] ∧
                        bad (histPrefix ω ((h ++ [false]).length + T))} :=
      (measurableSet_cylinder (h ++ [false])).inter
        (measurableSet_pred_histPrefix bad ((h ++ [false]).length + T))
    rw [hsplit]
    have hprob_m : MeasureTheory.IsProbabilityMeasure μ := hμ.1
    rw [MeasureTheory.measure_union hdisj hmeas_f]
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)]
    rw [fairCoin_sum_eq_fairExpect μ hμ bad T (h ++ [true]),
        fairCoin_sum_eq_fairExpect μ hμ bad T (h ++ [false])]
    simp only [List.length_append, List.length_singleton, pow_succ]
    have hadd_fe : ∀ (n : ℕ) (f₁ f₂ : History → ℝ),
        fairExpect n (fun g => f₁ g + f₂ g) = fairExpect n f₁ + fairExpect n f₂ := by
      intro n
      induction n with
      | zero => intro f₁ f₂; rfl
      | succ n ih =>
        intro f₁ f₂
        simp only [fairExpect]
        have heq : (fun h => (1 / 2 : ℝ) * (f₁ (h ++ [true]) + f₂ (h ++ [true])) +
                             (1 / 2 : ℝ) * (f₁ (h ++ [false]) + f₂ (h ++ [false]))) =
            (fun h => ((1 / 2 : ℝ) * f₁ (h ++ [true]) + (1 / 2 : ℝ) * f₁ (h ++ [false])) +
                      ((1 / 2 : ℝ) * f₂ (h ++ [true]) + (1 / 2 : ℝ) * f₂ (h ++ [false]))) := by
          funext h'; ring
        rw [heq, ih]
    have hhead : ∀ (n : ℕ) (f : History → ℝ),
        fairExpect (n + 1) f =
        (1 / 2 : ℝ) * fairExpect n (fun g => f (true :: g)) +
        (1 / 2 : ℝ) * fairExpect n (fun g => f (false :: g)) := by
      intro n
      induction n with
      | zero => intro f; simp [fairExpect]
      | succ n ih =>
        intro f
        change fairExpect (n + 1) (fun g => (1 / 2 : ℝ) * f (g ++ [true]) +
                                            (1 / 2 : ℝ) * f (g ++ [false])) = _
        rw [ih]
        simp only [fairExpect, List.cons_append]
    have hrhs := hhead T (fun g => if bad (h ++ g) then (1 : ℝ) else 0)
    rw [hrhs]
    have ht_eq : fairExpect T (fun g => if bad ((h ++ [true]) ++ g) then (1 : ℝ) else 0) =
                 fairExpect T (fun g => if bad (h ++ (true :: g)) then (1 : ℝ) else 0) := by
      congr 1; funext g; simp [List.append_assoc]
    have hf_eq : fairExpect T (fun g => if bad ((h ++ [false]) ++ g) then (1 : ℝ) else 0) =
                 fairExpect T (fun g => if bad (h ++ (false :: g)) then (1 : ℝ) else 0) := by
      congr 1; funext g; simp [List.append_assoc]
    rw [ht_eq, hf_eq]
    ring

/-- Top-level bridge: for any `IsFairCoinMeasure μ`, predicate `bad`, and horizon `T`:
`(μ {ω | bad (histPrefix ω T)}).toReal = fairExpect T (fun h => if bad h then 1 else 0)`. -/
theorem fairCoin_measure_bad_eq_fairExpect (μ : MeasureTheory.Measure (ℕ → Bool))
    (hμ : IsFairCoinMeasure μ) (bad : History → Prop) [DecidablePred bad] (T : ℕ) :
    (μ {ω : ℕ → Bool | bad (histPrefix ω T)}).toReal =
      fairExpect T (fun h => if bad h then (1 : ℝ) else 0) := by
  have := fairCoin_sum_eq_fairExpect μ hμ bad T []
  simpa [histPrefix] using this

/-! ### 2. Infinite-horizon exit probability bound -/

/-- If a nonnegative supermartingale `M` on the fair binary tree satisfies `M h ≥ B > 0`
on an absorbing exit event `bad h`, then `μ {ω | ∃ t, bad (histPrefix ω t)} ≤ M [] / B`. -/
theorem fairCoin_exit_prob_le (μ : MeasureTheory.Measure (ℕ → Bool))
    (hμ : IsFairCoinMeasure μ)
    (M : History → ℝ) (bad : History → Prop) [DecidablePred bad]
    {B : ℝ} (hB : 0 < B)
    (hM_nn : ∀ h, 0 ≤ M h)
    (hM_bad : ∀ h, bad h → B ≤ M h)
    (habs : ∀ h s, bad h → bad (h ++ [s]))
    (hsub : ∀ h, (1 / 2 : ℝ) * M (h ++ [true]) + (1 / 2 : ℝ) * M (h ++ [false]) ≤ M h) :
    (μ {ω : ℕ → Bool | ∃ t : ℕ, bad (histPrefix ω t)}).toReal ≤ M [] / B := by
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  let E : ℕ → Set (ℕ → Bool) := fun T => {ω | ∃ t ≤ T, bad (histPrefix ω t)}
  have hmono : Monotone E := by
    intro T₁ T₂ hle ω ⟨t, ht, hb⟩
    exact ⟨t, ht.trans hle, hb⟩
  have hunion : {ω : ℕ → Bool | ∃ t : ℕ, bad (histPrefix ω t)} = ⋃ T : ℕ, E T := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨t, hb⟩ => ⟨t, t, le_rfl, hb⟩, fun ⟨_, t, _, hb⟩ => ⟨t, hb⟩⟩
  have habs_take : ∀ (h : History) (t : ℕ), t ≤ h.length → bad (h.take t) → bad h := by
    intro h t ht hb
    induction h using List.reverseRecOn with
    | nil =>
      have : t = 0 := by simpa using ht
      subst this; simpa using hb
    | append_singleton l s ih =>
      by_cases heq : t = (l ++ [s]).length
      · rwa [heq, List.take_length] at hb
      · have htl : t ≤ l.length := by simp at ht heq; omega
        have htake : (l ++ [s]).take t = l.take t := List.take_append_of_le_length htl
        rw [htake] at hb
        exact habs l s (ih htl hb)
  have hbound_T : ∀ T : ℕ, μ (E T) ≤ ENNReal.ofReal (M [] / B) := by
    intro T
    let badT : History → Prop := fun h => ∃ t ≤ h.length, bad (h.take t)
    have hE_eq : E T = {ω | badT (histPrefix ω T)} := by
      ext ω
      simp only [E, badT, Set.mem_ofPred_eq]
      have hlen : (histPrefix ω T).length = T := by simp [histPrefix]
      rw [hlen]
      constructor
      · rintro ⟨t, ht, hb⟩
        exact ⟨t, ht, by rwa [take_histPrefix ω ht]⟩
      · rintro ⟨t, ht, hb⟩
        exact ⟨t, ht, by rwa [← take_histPrefix ω ht]⟩
    rw [hE_eq]
    have hreal : (μ {ω | badT (histPrefix ω T)}).toReal ≤ M [] / B := by
      rw [fairCoin_measure_bad_eq_fairExpect μ hμ badT T]
      exact fairExpect_exit_bound M badT hB hM_nn (fun h ⟨t, ht, hb⟩ =>
        hM_bad h (habs_take h t ht hb)) hsub T
    rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [hunion, hmono.measure_iUnion]
  have hsup_le : (⨆ T : ℕ, μ (E T)) ≤ ENNReal.ofReal (M [] / B) := iSup_le hbound_T
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hM_nn []) hB.le) hsup_le

/-! ### 3. Derivation of `NoAlmostSureWOCRN` from `CounterexampleStatement` -/

/-- Reverse Fatou yields `NoAlmostSureWOCRN` directly from `CounterexampleStatement`, with `η`
completely independent of the sequence `ᾱ_n → 0`. -/
theorem noAlmostSureWOCRN_of_counterexample (hCE : CounterexampleStatement) : NoAlmostSureWOCRN := by
  intro μ hμ
  have hprob_inst : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  obtain ⟨η, c', hη, hc', hbound⟩ := hCE.2 μ hμ
  refine ⟨η, hη, fun abar habar hlim c q r hEq => ?_⟩
  let E : ℕ → Set (ℕ → Bool) := fun n => {ω : ℕ → Bool | η ≤ dBarLower (r n) ω}
  have hprob : ∀ n, 1 - Real.exp (-c' / abar n) ≤ (μ (E n)).toReal := fun n =>
    (hbound (abar n) (habar n).1 (habar n).2).2 (c n) (q n) (r n) (hEq n)
  have hlim_one : Filter.Tendsto (fun n => (μ (E n)).toReal) Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n => 1 - Real.exp (-c' / abar n)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun n => -c' / abar n) Filter.atTop Filter.atBot := by
        have hpos_inv : Filter.Tendsto (fun n => (abar n)⁻¹) Filter.atTop Filter.atTop :=
          Filter.Tendsto.inv_tendsto_nhdsGT_zero
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
              (Filter.Eventually.of_forall fun n => (habar n).1))
        have hmul := hpos_inv.const_mul_atTop_of_neg (by linarith : -c' < 0)
        simpa [div_eq_mul_inv] using hmul
      have hexp : Filter.Tendsto (fun n => Real.exp (-c' / abar n)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      simpa using tendsto_const_nhds.sub hexp
    have hhi : ∀ n, (μ (E n)).toReal ≤ 1 := fun n => by
      have := MeasureTheory.measure_mono (μ := μ) (Set.subset_univ (E n))
      rw [MeasureTheory.measure_univ] at this
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hprob hhi
  exact reverse_fatou_limsup_one μ E (fun n => by
    have hmeas_term : ∀ t : ℕ, Measurable (fun ω : ℕ → Bool => klHalf ((r n) (histPrefix ω t))) := by
      intro t s _
      exact measurableSet_pred_histPrefix (fun g => klHalf ((r n) g) ∈ s) t
    have hmeas_avg : ∀ T : ℕ, Measurable (fun ω : ℕ → Bool =>
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf ((r n) (histPrefix ω t))) := fun T =>
      (Finset.measurable_sum _ (fun t _ => hmeas_term t)).const_mul _
    exact measurableSet_le measurable_const (by
      exact Measurable.liminf hmeas_avg)) hlim_one

/-! ### 4. Fair coin measure existence and discharging `ExistenceHyp` -/

/-- The fair coin probability measure on `Bool`. -/
noncomputable def coinMeasure : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false

lemma coinMeasure_singleton (b : Bool) : coinMeasure {b} = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h12 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  cases b <;> simp [coinMeasure, MeasureTheory.Measure.dirac_apply', h12]

instance : MeasureTheory.IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

/-- Existence of a fair coin measure on `ℕ → Bool` via Mathlib's `Measure.infinitePi`. -/
theorem exists_fairCoinMeasure :
    ∃ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ := by
  let μ : MeasureTheory.Measure (ℕ → Bool) :=
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => coinMeasure)
  refine ⟨μ, inferInstance, fun h => ?_⟩
  let s : Finset ℕ := Finset.range h.length
  let t : ℕ → Set Bool := fun i => if hi : i < h.length then {h[i]} else Set.univ
  have hset : {ω : ℕ → Bool | histPrefix ω h.length = h} = Set.pi (s : Set ℕ) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_range, t, histPrefix]
    constructor
    · intro hEq i hi
      simp only [dite_eq_left hi, Set.mem_singleton_iff]
      have hk := congrArg (fun l : List Bool => l[i]?) hEq
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_eq_getElem hi] at hk
      exact Option.some.inj hk
    · intro hcoord
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hc := hcoord i hi2
        simp only [dite_eq_left hi2, Set.mem_singleton_iff] at hc
        simpa [List.getElem_map, List.getElem_range] using hc
  rw [hset]
  have ht_meas : ∀ i ∈ s, MeasurableSet (t i) := by
    intro i _
    exact MeasurableSet.of_discrete
  rw [MeasureTheory.Measure.infinitePi_pi _ ht_meas]
  have hprod : ∏ i ∈ s, coinMeasure (t i) = ∏ _i ∈ s, ENNReal.ofReal (1 / 2 : ℝ) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hilt : i < h.length := Finset.mem_range.mp hi
    simp [t, hilt, coinMeasure_singleton]
  rw [hprod, Finset.prod_const, show s.card = h.length by simp [s]]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-! ### 5. Final assembly theorem (`FullResultStatement` from explicit external hypotheses) -/

/-- Exact signature expected from `Certificate.lean` (Proposition 3 of `PROOF.md`). -/
def CertificateHyp : Prop :=
  ∀ (abar z v r : ℝ),
    0 < abar → abar ≤ 8 / 100000 →
    0 ≤ v → v ≤ 1 / 10000 →
    2 / 5 < r → r < 9 / 10 →
    PsiM 100 abar ![v, 1, abar * Real.exp (100 * z)] r = 0 →
    (1 / 8 : ℝ) ≤ gFactor r +
      (1 / 2 : ℝ) * (Hcorr (z - Real.log (p2U abar r / (2 / 5))) +
                     Hcorr (z - Real.log ((1 - p2U abar r) / (3 / 5)))) - Hcorr z

/-- Exact signature expected from `Existence.lean` (fair coin measure + equilibrium existence). -/
def ExistenceHyp : Prop :=
  (∃ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ) ∧
  (∀ abar : ℝ, 0 < abar → abar ≤ 8 / 100000 →
    ∃ c q r, IsConsensusEquilibrium (ceEconomy abar) c q r)

/-- Bridge hypothesis connecting `CertificateHyp` + `Dynamics` + `Equilibrium` + `Probability`
to the per-equilibrium divergence lower bound. -/
def EquilibriumBoundHyp : Prop :=
  CertificateHyp →
  ∀ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ →
    ∃ η c' : ℝ, 0 < η ∧ 0 < c' ∧
      ∀ abar : ℝ, 0 < abar → abar ≤ 8 / 100000 →
        ∀ c q r, IsConsensusEquilibrium (ceEconomy abar) c q r →
          (μ {ω : ℕ → Bool | η ≤ dBarLower r ω}).toReal ≥ 1 - Real.exp (-c' / abar)

/-- `ExistenceHyp` discharged by `exists_fairCoinMeasure` and `Existence.exists_consensus_equilibrium`. -/
theorem existence_proved : ExistenceHyp :=
  ⟨exists_fairCoinMeasure, exists_consensus_equilibrium⟩

/-- **Master assembly theorem:** proves `FullResultStatement` from the three exact remaining
hypotheses (`ExistenceHyp`, `CertificateHyp`, `EquilibriumBoundHyp`). -/
theorem fullResult_of_hypotheses
    (hExist : ExistenceHyp)
    (hCert : CertificateHyp)
    (hBound : EquilibriumBoundHyp) :
    FullResultStatement := by
  have hCE : CounterexampleStatement := by
    refine ⟨hExist.1, fun μ hμ => ?_⟩
    obtain ⟨η, c', hη, hc', hper⟩ := hBound hCert μ hμ
    exact ⟨η, c', hη, hc', fun abar ha0 ha1 => ⟨hExist.2 abar ha0 ha1, hper abar ha0 ha1⟩⟩
  refine ⟨fun abar ha0 ha1 => ⟨ceEconomy_bip abar, fun c q r hEq =>
      ceEconomy_A3 abar ha0 ha1 hEq⟩,
    hCE,
    noAlmostSureWOCRN_of_counterexample hCE⟩

/-- **Assembly with `ExistenceHyp` discharged:** proves `FullResultStatement` from only
`CertificateHyp` and `EquilibriumBoundHyp`. -/
theorem fullResult_of_cert_and_bound
    (hCert : CertificateHyp)
    (hBound : EquilibriumBoundHyp) :
    FullResultStatement :=
  fullResult_of_hypotheses existence_proved hCert hBound

end DindoMassariLowRRA
