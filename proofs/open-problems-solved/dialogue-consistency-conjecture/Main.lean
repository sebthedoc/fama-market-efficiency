import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Di Tillio, Lehrer and Samet, "Monologues, dialogues, and common priors",
Theoretical Economics 17 (2022) 587-615, p. 596:
"Unlike part (i), part (ii) of Theorem 2 assumes strictly internal sequences. We conjecture that
part (ii) holds also for just internal sequences".
The conjecture is false: the pair `p¹ = p² = (1/2)^(k+1)` satisfies the condition on selections and is
not a positive dialogue with a common prior.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace DLS

universe u

/-! ### The definitions of the paper -/

/-- A countable probability space with an event. -/
structure Space where
  Ω : Type u
  [countable : Countable Ω]
  [ms : MeasurableSpace Ω]
  [discrete : DiscreteMeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  E : Set Ω

attribute [instance] Space.countable Space.ms Space.discrete Space.prob

variable (S : Space.{u})

/-- Conditional probability of `E` given `A`. -/
noncomputable def cond (A : Set S.Ω) : ℝ := S.μ.real (S.E ∩ A) / S.μ.real A

/-- A monologue: a learning process (partitions, each refining the one before) and a state at which
the conditional probabilities of `E` are `p`, all well defined. It is positive when the information
of the whole process has positive probability. -/
def PositiveMonologue (p : ℕ → ℝ) : Prop :=
  ∃ (S : Space.{u}) (π : ℕ → Setoid S.Ω) (ω : S.Ω),
    (∀ k, π (k + 1) ≤ π k) ∧
    (∀ k, 0 < S.μ {x | π k x ω}) ∧
    (∀ k, cond S {x | π k x ω} = p k) ∧
    0 < S.μ (⋂ k, {x | π k x ω})

section
variable (s : Fin 2 → Setoid S.Ω)

/-- The states at which both posteriors are well defined, given the information `I`. -/
def defined (I : Fin 2 → S.Ω → Set S.Ω) : Set S.Ω := {x | ∀ i, S.μ (I i x) ≠ 0}

/-- The partition `π̂`: states with the same pair of posteriors, and the rest. -/
def hatOf (I : Fin 2 → S.Ω → Set S.Ω) (x : S.Ω) : Set S.Ω :=
  {y | (x ∈ defined S I ∧ y ∈ defined S I ∧ ∀ i, cond S (I i y) = cond S (I i x)) ∨
    (x ∉ defined S I ∧ y ∉ defined S I)}

/-- `info s k i x` is the element of agent `i`'s partition at stage `k+1` that contains `x`. -/
def info : ℕ → Fin 2 → S.Ω → Set S.Ω
  | 0, i, x => {y | s i y x}
  | k + 1, i, x => info k i x ∩ hatOf S (info k) x

end

/-- A positive dialogue with a common prior: a joint learning process with one prior and a state at
which both sequences of posteriors are well defined, equal the given ones, and are positive. -/
def PositiveDialogueCommonPrior (p : Fin 2 → ℕ → ℝ) : Prop :=
  ∃ (S : Space.{u}) (s : Fin 2 → Setoid S.Ω) (ω : S.Ω),
    (∀ k, ω ∈ defined S (info S s k)) ∧
    (∀ k i, cond S (info S s k i ω) = p i k) ∧
    (∀ i, 0 < S.μ (⋂ k, info S s k i ω))

def Internal (p : ℕ → ℝ) : Prop := ∀ k, 0 < p k ∧ p k < 1

/-- Part (ii) of Theorem 2 for internal sequences: the conjecture. -/
def Conjecture : Prop :=
  ∀ p : Fin 2 → ℕ → ℝ, (∀ i, Internal (p i)) →
    (∀ q : ℕ → ℝ, (∀ k, q k = p 0 k ∨ q k = p 1 k) → PositiveMonologue.{u} q) →
    PositiveDialogueCommonPrior.{u} p

/-! ### The counterexample sequence -/

noncomputable def a (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

lemma a_pos (k : ℕ) : 0 < a k := by unfold a; positivity
lemma a_lt (k : ℕ) : a k < 1 := by
  unfold a; exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
lemma a_succ (k : ℕ) : a (k + 1) = a k / 2 := by unfold a; rw [pow_succ]; ring
lemma a_le_half (k : ℕ) : a k ≤ 1 / 2 := by
  have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  simpa [a] using this

/-! ### It is a positive monologue -/

/-- Probability of the information set at stage `n+1`. -/
noncomputable def m (n : ℕ) : ℝ := (1 / 2) / (1 - a n)

lemma m_anti (n : ℕ) : m (n + 1) ≤ m n := by
  have h1 := a_lt n
  have h2 := a_succ n
  have h3 := a_pos n
  unfold m
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

lemma m_lim : Filter.Tendsto m Filter.atTop (nhds (1 / 2)) := by
  have h : Filter.Tendsto a Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have : Filter.Tendsto (fun n => (1/2 : ℝ) / (1 - a n)) Filter.atTop (nhds ((1/2) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h) (by norm_num)
  rw [sub_zero, div_one] at this
  exact this

/-- `none` is the state `ω`; `some n` are the states at which the event holds. -/
noncomputable def weight : Option ℕ → ℝ
  | none => 1 / 2
  | some n => m n - m (n + 1)

lemma weight_nonneg (x : Option ℕ) : 0 ≤ weight x := by
  cases x with
  | none => norm_num [weight]
  | some n => simp only [weight]; linarith [m_anti n]

lemma tail_sum (k : ℕ) : HasSum (fun n => weight (some (n + k))) (m k - 1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => weight_nonneg _)]
  have : ∀ N, ∑ n ∈ range N, weight (some (n + k)) = m k - m (N + k) := by
    intro N
    have h := sum_range_sub' (fun n => m (n + k)) N
    simp only [Nat.zero_add] at h
    rw [← h]
    refine sum_congr rfl fun n _ => ?_
    simp only [weight]
    rw [Nat.add_right_comm]
  simp only [this]
  exact (m_lim.comp (Filter.tendsto_add_atTop_nat k)).const_sub _

/-- The information at stage `k+1`: the states `ω` and `some n` with `n ≥ k`. -/
def block (k : ℕ) : Set (Option ℕ) := {x | ∀ n, x = some n → k ≤ n}

def π (k : ℕ) : Setoid (Option ℕ) := Setoid.ker fun x => x.bind fun n => if n < k then some n else none

lemma block_eq (k : ℕ) : {x | π k x none} = block k := by
  ext x
  cases x with
  | none => exact iff_of_true ((π k).refl' none) (fun n h => by simp at h)
  | some n =>
    change (if n < k then some n else none) = none ↔ ∀ j, some n = some j → k ≤ j
    simp

instance : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩

noncomputable def ν : Measure (Option ℕ) := Measure.sum fun x => ENNReal.ofReal (weight x) • Measure.dirac x

lemma ν_apply (A : Set (Option ℕ)) :
    ν A = ∑' x, A.indicator (fun y => ENNReal.ofReal (weight y)) x := by
  unfold ν
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ A <;> simp [h]

lemma ν_tail (k : ℕ) : ν ((fun n => some (n + k)) '' univ) = ENNReal.ofReal (m k - 1 / 2) := by
  have inj : Function.Injective fun n : ℕ => (some (n + k) : Option ℕ) := fun x y h => by
    simpa using h
  rw [ν_apply, ← _root_.tsum_subtype, tsum_image (fun y => ENNReal.ofReal (weight y)) inj.injOn,
    tsum_univ (fun n => ENNReal.ofReal (weight (some (n + k)))),
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => weight_nonneg _) (tail_sum k).summable,
    (tail_sum k).tsum_eq]

lemma half_le_m (k : ℕ) : 1 / 2 ≤ m k := by
  have h1 := a_lt k
  have h2 := a_pos k
  unfold m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma block_split (k : ℕ) : block k = {none} ∪ (fun n => some (n + k)) '' univ := by
  ext x
  cases x with
  | none => simp [block]
  | some n =>
    constructor
    · intro h
      have := h n rfl
      exact Or.inr ⟨n - k, mem_univ _, congrArg some (by omega)⟩
    · rintro (h | ⟨y, _, h⟩) j hj
      · exact absurd h (by simp)
      · have e1 := Option.some.inj h
        have e2 := Option.some.inj hj
        omega

lemma ν_block (k : ℕ) : ν (block k) = ENNReal.ofReal (m k) := by
  have d : Disjoint ({none} : Set (Option ℕ)) ((fun n => some (n + k)) '' univ) := by
    simp
  rw [block_split, measure_union d MeasurableSet.of_discrete, ν_tail]
  have : ν {none} = ENNReal.ofReal (1 / 2) := by
    rw [ν_apply, ← _root_.tsum_subtype, tsum_singleton (none : Option ℕ)
      (fun y => ENNReal.ofReal (weight y))]
    rfl
  rw [this, ← ENNReal.ofReal_add (by norm_num) (by linarith [half_le_m k])]
  congr 1; ring

lemma m_zero : m 0 = 1 := by norm_num [m, a]

instance : IsProbabilityMeasure ν := ⟨by
  have : block 0 = univ := by
    ext x; simp [block]
  rw [← this, ν_block, m_zero, ENNReal.ofReal_one]⟩

theorem positiveMonologue_a : PositiveMonologue.{0} a := by
  refine ⟨{ Ω := Option ℕ, μ := ν, E := {x | x ≠ none} }, π, none, ?_, ?_, ?_, ?_⟩
  · intro k x y h
    let f : ℕ → Option ℕ → Option ℕ := fun k x => x.bind fun n => if n < k then some n else none
    have comp : ∀ z, f k (f (k + 1) z) = f k z := by
      intro z
      cases z with
      | none => rfl
      | some n =>
        by_cases hn : n < k + 1
        · simp [f, hn]
        · simp [f, hn, show ¬ n < k by omega]
    change f k x = f k y
    have h' : f (k + 1) x = f (k + 1) y := h
    rw [← comp x, ← comp y, h']
  · intro k
    show 0 < ν {x | π k x none}
    rw [block_eq, ν_block, ENNReal.ofReal_pos]
    linarith [half_le_m k]
  · intro k
    show ν.real ({x | x ≠ none} ∩ {x | π k x none}) / ν.real {x | π k x none} = a k
    have e : {x : Option ℕ | x ≠ none} ∩ block k = (fun n => some (n + k)) '' univ := by
      rw [block_split]
      ext x
      cases x <;> simp
    have h0 := half_le_m k
    rw [block_eq, e, measureReal_def, measureReal_def, ν_tail, ν_block,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    have h1 := a_lt k
    have h2 : 1 - a k ≠ 0 := by linarith
    unfold m
    field_simp
    ring
  · show 0 < ν (⋂ k, {x | π k x none})
    have : {none} ⊆ ⋂ k, {x | π k x none} := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact mem_iInter.2 fun k => (π k).refl' none
    refine lt_of_lt_of_le ?_ (measure_mono this)
    rw [ν_apply, ← _root_.tsum_subtype, tsum_singleton (none : Option ℕ)
      (fun y => ENNReal.ofReal (weight y)), ENNReal.ofReal_pos]
    norm_num [weight]

/-! ### It is not a positive dialogue with a common prior -/

section
variable {S} {s : Fin 2 → Setoid S.Ω}

/-- `info` is a partition at every stage. -/
lemma info_partition (k : ℕ) (i : Fin 2) :
    (∀ x, x ∈ info S s k i x) ∧ (∀ x y, y ∈ info S s k i x → info S s k i y = info S s k i x) := by
  induction k generalizing i with
  | zero =>
    refine ⟨fun x => (s i).refl' x, fun x y h => ?_⟩
    ext z
    exact ⟨fun hz => (s i).trans' hz h, fun hz => (s i).trans' hz ((s i).symm' h)⟩
  | succ k ih =>
    have self : ∀ x, x ∈ hatOf S (info S s k) x := by
      intro x
      by_cases h : x ∈ defined S (info S s k)
      · exact Or.inl ⟨h, h, fun _ => rfl⟩
      · exact Or.inr ⟨h, h⟩
    have same : ∀ x y, y ∈ hatOf S (info S s k) x →
        hatOf S (info S s k) y = hatOf S (info S s k) x := by
      intro x y h
      ext z
      rcases h with ⟨hx, hy, e⟩ | ⟨hx, hy⟩
      · simp only [hatOf, mem_setOf_eq, hx, hy, true_and, not_true, false_and, or_false, e]
      · simp only [hatOf, mem_setOf_eq, hx, hy, false_and, false_or]
    refine ⟨fun x => ⟨(ih i).1 x, self x⟩, fun x y h => ?_⟩
    simp only [info]
    rw [(ih i).2 x y h.1, same x y h.2]

/-- A union of cells on each of which the probability of `E` is `c` has probability of `E` equal
to `c` times its probability. -/
lemma union_cells (cell : S.Ω → Set S.Ω) (hself : ∀ x, x ∈ cell x)
    (hsame : ∀ x y, y ∈ cell x → cell y = cell x) (T : Set S.Ω) (hT : ∀ x ∈ T, cell x ⊆ T)
    (c : ℝ) (hc : ∀ x ∈ T, S.μ.real (S.E ∩ cell x) = c * S.μ.real (cell x)) (h0 : 0 ≤ c) :
    S.μ.real (S.E ∩ T) = c * S.μ.real T := by
  set F := cell '' T
  have hF : F.Countable := (to_countable T).image _
  have hd : F.PairwiseDisjoint id := by
    rintro A ⟨x, _, rfl⟩ B ⟨y, _, rfl⟩ ne
    refine disjoint_left.2 fun z hx hy => ne ?_
    rw [← hsame x z hx, hsame y z hy]
  have hU : ⋃ A ∈ F, A = T := by
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; exact hT x hx hz
    · intro hz; exact ⟨cell z, ⟨z, hz, rfl⟩, hself z⟩
  have e1 : S.μ T = ∑' A : F, S.μ A := by
    conv_lhs => rw [← hU]
    exact measure_biUnion hF hd fun _ _ => MeasurableSet.of_discrete
  have e2 : S.μ (S.E ∩ T) = ∑' A : F, S.μ (S.E ∩ A) := by
    conv_lhs => rw [← hU, inter_iUnion₂]
    exact measure_biUnion hF (hd.mono fun _ => inter_subset_right)
      fun _ _ => MeasurableSet.of_discrete
  have e3 : ∀ A : F, S.μ (S.E ∩ A) = ENNReal.ofReal c * S.μ A := by
    rintro ⟨_, x, hx, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := cell x), hc x hx, ENNReal.ofReal_mul h0]
  have : S.μ (S.E ∩ T) = ENNReal.ofReal c * S.μ T := by
    rw [e2, e1, tsum_congr e3, ENNReal.tsum_mul_left]
  rw [measureReal_def, this, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, measureReal_def]

end

theorem not_dialogue : ¬ PositiveDialogueCommonPrior.{u} (fun _ => a) := by
  rintro ⟨S, s, ω, hdef, hpost, hpos⟩
  -- the states with the same announcements as `ω` before stage `k+1`
  let C : ℕ → Set S.Ω := fun k => {x | ∀ j < k, x ∈ hatOf S (info S s j) ω}
  -- those at which agent `i` then makes the same announcement as at `ω`
  let Q : ℕ → Fin 2 → Set S.Ω := fun k i =>
    {x | x ∈ C k ∧ S.μ (info S s k i x) ≠ 0 ∧ cond S (info S s k i x) = a k}
  have hsub : ∀ k i x, x ∈ C k → info S s k i x ⊆ C k := by
    intro k i
    induction k with
    | zero => intro x _ y _ j hj; omega
    | succ k ih =>
      intro x hx y hy j hj
      have hxk : x ∈ C k := fun j hj => hx j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact ih x hxk hy.1 j h
      · have h1 : x ∈ hatOf S (info S s j) ω := hx j (by omega)
        have h2 := hy.2
        rcases h1 with ⟨hω, hx', e1⟩ | ⟨hω, _⟩
        · rcases h2 with ⟨_, hy', e2⟩ | ⟨hx'', _⟩
          · exact Or.inl ⟨hω, hy', fun i => (e2 i).trans (e1 i)⟩
          · exact absurd hx' hx''
        · exact absurd (hdef j) hω
  have hC : ∀ k, C (k + 1) = Q k 0 ∩ Q k 1 := by
    intro k
    ext x
    constructor
    · intro hx
      have hxk : x ∈ C k := fun j hj => hx j (by omega)
      rcases hx k (by omega) with ⟨_, hx', e⟩ | ⟨hω, _⟩
      · exact ⟨⟨hxk, hx' 0, (e 0).trans (hpost k 0)⟩, ⟨hxk, hx' 1, (e 1).trans (hpost k 1)⟩⟩
      · exact absurd (hdef k) hω
    · rintro ⟨⟨hxk, n0, c0⟩, ⟨_, n1, c1⟩⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hxk j h
      · refine Or.inl ⟨hdef j, fun i => ?_, fun i => ?_⟩
        · fin_cases i <;> assumption
        · rw [hpost j i]; fin_cases i <;> assumption
  have hCQ : ∀ k i, C (k + 1) ⊆ Q k i := by
    intro k i x hx
    rw [hC k] at hx
    fin_cases i
    exacts [hx.1, hx.2]
  have hQC : ∀ k i, Q k i ⊆ C k := fun k i x hx => hx.1
  -- `Q k i` is a union of cells, with the announced probability on each
  have hQsat : ∀ k i x, x ∈ Q k i → info S s k i x ⊆ Q k i := by
    intro k i x hx y hy
    have e := (info_partition (s := s) k i).2 x y hy
    exact ⟨hsub k i x hx.1 hy, by rw [e]; exact hx.2.1, by rw [e]; exact hx.2.2⟩
  have hcell : ∀ k i x, x ∈ Q k i →
      S.μ.real (S.E ∩ info S s k i x) = a k * S.μ.real (info S s k i x) := by
    intro k i x hx
    have h := hx.2.2
    unfold cond at h
    have ne : S.μ.real (info S s k i x) ≠ 0 := (measureReal_ne_zero_iff).2 hx.2.1
    exact (div_eq_iff ne).1 h
  have hQ : ∀ k i, S.μ.real (S.E ∩ Q k i) = a k * S.μ.real (Q k i) := fun k i =>
    union_cells _ (info_partition k i).1 (info_partition k i).2 _ (hQsat k i) _ (hcell k i)
      (a_pos k).le
  have diffE : ∀ A B : Set S.Ω, B ⊆ A →
      S.μ.real (S.E ∩ (A \ B)) = S.μ.real (S.E ∩ A) - S.μ.real (S.E ∩ B) := by
    intro A B h
    rw [inter_sdiff_distrib_left, measureReal_sdiff (inter_subset_inter_right _ h)
      MeasurableSet.of_discrete]
  -- the event has little probability on the states that drop out
  have drop : ∀ k i, S.μ.real (S.E ∩ (C (k + 1) \ Q (k + 1) i))
      ≤ a k * (S.μ.real (Q k i) - S.μ.real (Q (k + 1) i)) := by
    intro k i
    set U := ⋃ x ∈ C (k + 1) \ Q (k + 1) i, info S s k i x with hU
    have cellQ : ∀ x ∈ C (k + 1), info S s k i x ⊆ Q k i := fun x hx =>
      hQsat k i x (hCQ k i hx)
    have UQ : U ⊆ Q k i := iUnion₂_subset fun x hx => cellQ x hx.1
    have UQ' : U ⊆ Q k i \ Q (k + 1) i := by
      intro y hy
      refine ⟨UQ hy, fun hy' => ?_⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      apply hx.2
      have hyC : y ∈ C (k + 1) := hQC (k + 1) i hy'
      have exy := (info_partition (s := s) k i).2 x y hyx
      have hxk : x ∈ C k := fun j hj => hx.1 j (by omega)
      have next : info S s (k + 1) i x = info S s (k + 1) i y := by
        have hx' : hatOf S (info S s k) x = hatOf S (info S s k) y := by
          have h1 := (hx.1 k (by omega))
          have h2 := (hyC k (by omega))
          ext z
          rcases h1 with ⟨hω, hxd, e1⟩ | ⟨hω, _⟩
          · rcases h2 with ⟨_, hyd, e2⟩ | ⟨hω', _⟩
            · simp only [hatOf, mem_setOf_eq, hxd, hyd, true_and, not_true, false_and, or_false,
                e1, e2]
            · exact absurd hω hω'
          · exact absurd (hdef k) hω
        simp only [info]
        rw [exy, hx']
      refine ⟨hx.1, ?_, ?_⟩
      · rw [next]; exact hy'.2.1
      · rw [next]; exact hy'.2.2
    have Usat : ∀ y ∈ U, info S s k i y ⊆ U := by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      rw [(info_partition (s := s) k i).2 x y hyx]
      exact subset_biUnion_of_mem (u := fun x => info S s k i x) hx
    have hEU : S.μ.real (S.E ∩ U) = a k * S.μ.real U :=
      union_cells _ (info_partition k i).1 (info_partition k i).2 _ Usat _
        (fun y hy => hcell k i y (UQ hy)) (a_pos k).le
    have sub : C (k + 1) \ Q (k + 1) i ⊆ U := fun x hx =>
      mem_iUnion₂.2 ⟨x, hx, (info_partition k i).1 x⟩
    have QQ : Q (k + 1) i ⊆ Q k i := fun x hx => hCQ k i (hQC (k + 1) i hx)
    calc S.μ.real (S.E ∩ (C (k + 1) \ Q (k + 1) i))
        ≤ S.μ.real (S.E ∩ U) := measureReal_mono (inter_subset_inter_right _ sub)
      _ = a k * S.μ.real U := hEU
      _ ≤ a k * S.μ.real (Q k i \ Q (k + 1) i) :=
        mul_le_mul_of_nonneg_left (measureReal_mono UQ') (a_pos k).le
      _ = a k * (S.μ.real (Q k i) - S.μ.real (Q (k + 1) i)) := by
        rw [measureReal_sdiff QQ MeasurableSet.of_discrete]
  -- positivity
  set w := S.μ.real (⋂ k, info S s k 0 ω) with hw
  have wpos : 0 < w := by
    rw [hw, measureReal_def]
    exact ENNReal.toReal_pos (hpos 0).ne' (measure_ne_top _ _)
  have ωC : ∀ k, ω ∈ C k := by
    intro k j _
    exact Or.inl ⟨hdef j, hdef j, fun _ => rfl⟩
  have wQ : ∀ k i, w ≤ S.μ.real (Q k i) := by
    intro k i
    refine measureReal_mono (Subset.trans ?_ (hCQ k i))
    exact Subset.trans (iInter_subset _ (k + 1)) (hsub (k + 1) 0 ω (ωC _))
  -- what one agent gains must be on states that drop out for the other
  have key : ∀ n, w ≤ 4 * (S.μ.real (Q n 0) - S.μ.real (Q (n + 1) 0))
      + 2 * (S.μ.real (Q (n + 1) 1) - S.μ.real (Q (n + 2) 1)) := by
    intro n
    have d1 := drop n 0
    have d2 := drop (n + 1) 1
    have inC : Q (n + 1) 1 \ C (n + 2) ⊆ C (n + 1) \ Q (n + 1) 0 := by
      rintro x ⟨h1, h2⟩
      refine ⟨hQC _ _ h1, fun h0 => h2 ?_⟩
      rw [hC (n + 1)]; exact ⟨h0, h1⟩
    have m1 : S.μ.real (S.E ∩ (Q (n + 1) 1 \ C (n + 2)))
        ≤ S.μ.real (S.E ∩ (C (n + 1) \ Q (n + 1) 0)) :=
      measureReal_mono (inter_subset_inter_right _ inC)
    rw [diffE _ _ (hCQ (n + 1) 1), hQ] at m1
    have split : S.μ.real (S.E ∩ C (n + 2))
        = S.μ.real (S.E ∩ (C (n + 2) \ Q (n + 2) 1)) + a (n + 2) * S.μ.real (Q (n + 2) 1) := by
      rw [diffE _ _ (hQC (n + 2) 1), hQ]; ring
    have le1 : S.μ.real (Q (n + 2) 1) ≤ S.μ.real (Q (n + 1) 1) :=
      measureReal_mono (Subset.trans (hQC _ _) (hCQ _ _))
    have h2 := mul_le_mul_of_nonneg_left le1 (a_pos (n + 2)).le
    have s1 := a_succ n
    have s2 : a (n + 2) = a n / 4 := by rw [a_succ, a_succ]; ring
    have hw1 := mul_le_mul_of_nonneg_left (wQ (n + 1) 1) (by linarith [a_pos n] : (0:ℝ) ≤ a n / 4)
    refine le_of_mul_le_mul_left ?_ (show 0 < a n / 4 by linarith [a_pos n])
    rw [s2] at split h2
    rw [s1] at m1 d2
    nlinarith
  -- sum
  have total : ∀ N : ℕ, (N : ℝ) * w ≤ 6 := by
    intro N
    have h := sum_le_sum (s := range N) fun n _ => key n
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_range_sub' (fun n => S.μ.real (Q n 0)),
      sum_range_sub' (fun n => S.μ.real (Q (n + 1) 1))] at h
    have b1 : S.μ.real (Q 0 0) ≤ 1 := measureReal_le_one
    have b2 : S.μ.real (Q (0 + 1) 1) ≤ 1 := measureReal_le_one
    have n1 : 0 ≤ S.μ.real (Q N 0) := measureReal_nonneg
    have n2 : 0 ≤ S.μ.real (Q (N + 1) 1) := measureReal_nonneg
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / w)
  rw [div_lt_iff₀ wpos] at hN
  exact absurd (total N) (not_le.2 hN)

/-- The conjecture of Di Tillio, Lehrer and Samet is false. -/
theorem conjecture_false : ¬ Conjecture.{0} := by
  intro h
  refine not_dialogue (h (fun _ => a) (fun _ k => ⟨a_pos k, a_lt k⟩) fun q hq => ?_)
  have : q = a := funext fun k => (hq k).elim id id
  rw [this]; exact positiveMonologue_a

end DLS

#print axioms DLS.conjecture_false
