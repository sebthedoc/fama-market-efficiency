import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset BigOperators

noncomputable section
namespace Exploration

/-- Probabilities, cost and values of one box with `m` prizes. -/
structure Box (m : ℕ) where
  p : Fin m → ℝ
  c : ℝ
  a : Fin m → ℝ
  b : Fin m → ℝ
  p_nonneg : ∀ j, 0 ≤ p j
  p_sum : ∑ j, p j = 1
  c_nonneg : 0 ≤ c
  a_nonneg : ∀ j, 0 ≤ a j
  b_nonneg : ∀ j, 0 ≤ b j

variable {m : ℕ}

/-- `x` is a fair cap of the box when the agent's value of prize `j` is `v j`. -/
def IsCap (B : Box m) (v : Fin m → ℝ) (x : ℝ) : Prop := ∑ j, B.p j * max (v j - x) 0 = B.c

lemma cap_cont (B : Box m) (v : Fin m → ℝ) : Continuous fun x => ∑ j, B.p j * max (v j - x) 0 := by
  fun_prop

lemma cap_exists (B : Box m) (v : Fin m → ℝ) : ∃ x, IsCap B v x := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, |v j| ≤ M :=
    ⟨∑ j, |v j|, fun j => single_le_sum (f := fun j => |v j|) (fun i _ => abs_nonneg _) (mem_univ j)⟩
  have h1 : ∑ j, B.p j * max (v j - M) 0 = 0 := by
    apply sum_eq_zero; intro j _
    rw [max_eq_right (by linarith [le_abs_self (v j), hM j]), mul_zero]
  have h2 : B.c ≤ ∑ j, B.p j * max (v j - (-M - B.c)) 0 := by
    calc B.c = ∑ j, B.p j * B.c := by rw [← sum_mul, B.p_sum, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (le_max_of_le_left (by linarith [neg_abs_le (v j), hM j])) (B.p_nonneg j)
  have := mem_range_of_exists_le_of_exists_ge (cap_cont B v) ⟨M, by rw [h1]; exact B.c_nonneg⟩ ⟨_, h2⟩
  exact this

/-- Layer lemma: if the weights `w` above every level `y > x` sum to at most zero, they lose against a
monotone `q`. -/
lemma layer (S : Finset (Fin m)) (w k : Fin m → ℝ) (q : ℝ → ℝ) (hq : Monotone q) (x : ℝ)
    (hx : ∀ j ∈ S, x ≤ k j) (h : ∀ y, x < y → ∑ j ∈ S with y ≤ k j, w j ≤ 0) :
    ∑ j ∈ S, w j * q (k j) ≤ (∑ j ∈ S, w j) * q x := by
  classical
  induction S using Finset.strongInduction generalizing x with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := S.exists_min_image k hS
      -- first raise the level to the least key z
      have hz : (∑ j ∈ S, w j) * q (k i) ≤ (∑ j ∈ S, w j) * q x := by
        rcases eq_or_lt_of_le (hx i hi) with e | l
        · rw [e]
        · have := h (k i) l
          rw [filter_true_of_mem hmin] at this
          exact mul_le_mul_of_nonpos_left (hq l.le) this
      refine le_trans ?_ hz
      -- split off the prizes at the least key
      set S' := S.filter (fun j => k i < k j)
      have hss : S' ⊂ S := filter_ssubset.mpr ⟨i, hi, lt_irrefl _⟩
      have key := ih S' hss (k i) (fun j hj => ((mem_filter.mp hj).2).le) (by
        intro y hy
        have : S'.filter (fun j => y ≤ k j) = S.filter (fun j => y ≤ k j) := by
          ext j; simp only [S', mem_filter]; constructor
          · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
          · rintro ⟨a, c⟩; exact ⟨⟨a, lt_of_lt_of_le hy c⟩, c⟩
        rw [this]; exact h y (lt_of_le_of_lt (hx i hi) hy))
      rw [← sum_filter_add_sum_filter_not S (fun j => k i < k j) (fun j => w j * q (k j)),
        ← sum_filter_add_sum_filter_not S (fun j => k i < k j) w, add_mul]
      refine add_le_add key (le_of_eq ?_)
      rw [sum_mul]; apply sum_congr rfl; intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      rw [le_antisymm (not_lt.mp hj2) (hmin j hj1)]
    · rw [not_nonempty_iff_eq_empty.mp hS]; simp

/-- **One box.** Any payments `t ≥ 0` with cap `φ` can be replaced by payments between 0 and `b` whose
capped values are nowhere higher and which earn at least as much against every chance `q` of being chosen
that rises with the capped value. -/
theorem box_lemma (B : Box m) (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j) (φ : ℝ)
    (hφ : IsCap B (fun j => B.a j + t j) φ) :
    ∃ t' : Fin m → ℝ, ∃ x : ℝ, (∀ j, 0 ≤ t' j ∧ t' j ≤ B.b j) ∧ IsCap B (fun j => B.a j + t' j) x ∧
      (∀ j, min (B.a j + t' j) x ≤ min (B.a j + t j) φ) ∧
      ∀ q : ℝ → ℝ, Monotone q → (∀ y, 0 ≤ q y) →
        ∑ j, B.p j * (B.b j - t j) * q (min (B.a j + t j) φ) ≤
        ∑ j, B.p j * (B.b j - t' j) * q (min (B.a j + t' j) x) := by
  classical
  -- key of prize j before the change, with overpaid prizes below the cap cut to b
  let v : Fin m → ℝ := fun j => if B.a j + t j ≤ φ then B.a j + min (t j) (B.b j) else B.a j + t j
  have hva : ∀ j, B.a j ≤ v j := by
    intro j; simp only [v]; split_ifs <;> linarith [ht j, B.b_nonneg j, le_min (ht j) (B.b_nonneg j)]
  have hvt : ∀ j, v j ≤ B.a j + t j := by
    intro j; simp only [v]; split_ifs <;> linarith [min_le_left (t j) (B.b j)]
  have hvb : ∀ j, v j ≤ φ → v j ≤ B.a j + B.b j := by
    intro j; simp only [v]; split_ifs with h
    · intro _; linarith [min_le_right (t j) (B.b j)]
    · intro h'; exact absurd h' h
  have hcapv : ∑ j, B.p j * max (v j - φ) 0 = B.c := by
    rw [← hφ]; apply sum_congr rfl; intro j _
    simp only [v]; split_ifs with h
    · rw [max_eq_right (by linarith [min_le_left (t j) (B.b j)]), max_eq_right (by linarith)]
    · rfl
  -- what the prizes with key at least y could be worth at most, above y
  let F : ℝ → ℝ := fun y => ∑ j, if y ≤ v j then B.p j * max (B.a j + B.b j - y) 0 else 0
  have hFanti : ∀ y₁ y₂, y₁ ≤ y₂ → F y₂ ≤ F y₁ := by
    intro y₁ y₂ h; apply sum_le_sum; intro j _
    have h0 := B.p_nonneg j
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) h0
    · exact absurd (h.trans h1) h2
    · exact mul_nonneg h0 (le_max_right _ _)
    · exact le_rfl
  let Z : Set ℝ := {y | y ≤ φ ∧ B.c ≤ F y}
  have hZne : Z.Nonempty := by
    refine ⟨min φ (-B.c), min_le_left _ _, ?_⟩
    have hy : min φ (-B.c) ≤ -B.c := min_le_right _ _
    calc B.c = ∑ j, B.p j * B.c := by rw [← sum_mul, B.p_sum, one_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro j _
        rw [if_pos (by linarith [hva j, B.a_nonneg j, B.c_nonneg])]
        exact mul_le_mul_of_nonneg_left
          (le_max_of_le_left (by linarith [B.a_nonneg j, B.b_nonneg j])) (B.p_nonneg j)
  have hZb : BddAbove Z := ⟨φ, fun y hy => hy.1⟩
  let x := sSup Z
  have hxφ : x ≤ φ := csSup_le hZne fun y hy => hy.1
  have hlt : ∀ y, x < y → y ≤ φ → F y < B.c := by
    intro y h1 h2; by_contra h
    exact absurd (le_csSup hZb (show y ∈ Z from ⟨h2, not_lt.mp h⟩)) (not_le.mpr h1)
  -- shift bound: moving the level by d changes a sum of p * max(.,0) by at most d
  have shift : ∀ (u : Fin m → ℝ) (y z : ℝ), z ≤ y →
      ∑ j, B.p j * max (u j - z) 0 ≤ ∑ j, B.p j * max (u j - y) 0 + (y - z) := by
    intro u y z h
    have : ∑ j, B.p j * max (u j - y) 0 + (y - z) = ∑ j, B.p j * (max (u j - y) 0 + (y - z)) := by
      simp only [mul_add, sum_add_distrib]; rw [← sum_mul, B.p_sum, one_mul]
    rw [this]; apply sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (B.p_nonneg j)
    apply max_le
    · linarith [le_max_left (u j - y) 0]
    · linarith [le_max_right (u j - y) 0]
  have hFx : B.c ≤ F x := by
    apply le_of_forall_pos_le_add; intro ε hε
    have ev : ∀ᶠ z in nhds x, ∀ j, v j < x → v j < z := by
      rw [Filter.eventually_all]; intro j
      by_cases h : v j < x
      · filter_upwards [lt_mem_nhds h] with z hz _ using hz
      · exact Filter.Eventually.of_forall fun z h' => absurd h' h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨z, hz, hzx⟩ := exists_lt_of_lt_csSup hZne (show x - min δ ε < x by
      have := lt_min hδ hε; linarith)
    have hzle : z ≤ x := le_csSup hZb hz
    have hd : dist z x < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ ε]
    have hsame : ∀ j, z ≤ v j → x ≤ v j := by
      intro j h; by_contra h'; exact absurd (hball hd j (not_le.mp h')) (not_lt.mpr h)
    calc B.c ≤ F z := hz.2
      _ ≤ ∑ j, ((if x ≤ v j then B.p j * max (B.a j + B.b j - x) 0 else 0) + B.p j * (x - z)) := by
          apply sum_le_sum; intro j _
          have h0 := B.p_nonneg j
          have h3 : 0 ≤ B.p j * (x - z) := mul_nonneg h0 (by linarith)
          split_ifs with h1 h2 h2
          · rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ h0
            apply max_le
            · linarith [le_max_left (B.a j + B.b j - x) 0]
            · linarith [le_max_right (B.a j + B.b j - x) 0]
          · exact absurd (hsame j h1) h2
          · exact add_nonneg (mul_nonneg h0 (le_max_right _ _)) h3
          · linarith
      _ = F x + (x - z) := by rw [sum_add_distrib, ← sum_mul, B.p_sum, one_mul]
      _ ≤ F x + ε := by linarith [min_le_right δ ε]
  have hax : ∑ j, B.p j * max (B.a j - x) 0 ≤ B.c := by
    rcases eq_or_lt_of_le hxφ with e | l
    · rw [e, ← hcapv]; apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [hva j]) le_rfl) (B.p_nonneg j)
    · apply le_of_forall_pos_le_add; intro ε hε
      have h1 : x < min φ (x + ε) := lt_min l (by linarith)
      have h2 := hlt _ h1 (min_le_left _ _)
      have h3 := shift B.a (min φ (x + ε)) x h1.le
      have h4 : ∑ j, B.p j * max (B.a j - min φ (x + ε)) 0 ≤ F (min φ (x + ε)) := by
        apply sum_le_sum; intro j _
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [B.b_nonneg j]) le_rfl) (B.p_nonneg j)
        · rw [max_eq_right (by linarith [hva j, not_le.mp h]), mul_zero]
      linarith [min_le_right φ (x + ε)]
  -- the prizes whose value is spread between lo and hi
  let P : Fin m → Prop := fun j => x ≤ v j ∧ x ≤ B.a j + B.b j
  have hsh : ∑ j, (if P j then B.p j * (B.a j + B.b j - x) else 0) = F x := by
    apply sum_congr rfl; intro j _
    by_cases h1 : x ≤ v j
    · by_cases h2 : x ≤ B.a j + B.b j
      · rw [if_pos (show P j from ⟨h1, h2⟩), if_pos h1, max_eq_left (by linarith)]
      · rw [if_neg (show ¬ P j from fun h => h2 h.2), if_pos h1, max_eq_right (by linarith), mul_zero]
    · rw [if_neg (show ¬ P j from fun h => h1 h.1), if_neg h1]
  have hsl : ∑ j, (if P j then B.p j * (max x (B.a j) - x) else 0) ≤ B.c := by
    refine le_trans (sum_le_sum fun j _ => ?_) hax
    have e : max x (B.a j) - x = max (B.a j - x) 0 := by
      rw [← max_sub_sub_right, sub_self, max_comm]
    split_ifs
    · rw [e]
    · exact mul_nonneg (B.p_nonneg j) (le_max_right _ _)
  obtain ⟨θ, hθ, hθc⟩ : ∃ θ ∈ Set.Icc (0:ℝ) 1,
      ∑ j, (if P j then B.p j * (max x (B.a j) + θ * (B.a j + B.b j - max x (B.a j)) - x) else 0) = B.c := by
    have hc : ContinuousOn (fun θ : ℝ =>
        ∑ j, (if P j then B.p j * (max x (B.a j) + θ * (B.a j + B.b j - max x (B.a j)) - x) else 0))
        (Set.Icc 0 1) := by
      apply Continuous.continuousOn; apply continuous_finsetSum; intro j _
      split_ifs <;> fun_prop
    have := intermediate_value_Icc zero_le_one hc
    apply this
    constructor
    · simpa using hsl
    · have : B.c ≤ _ := hsh ▸ hFx
      simpa using this
  let t' : Fin m → ℝ := fun j =>
    if P j then max x (B.a j) + θ * (B.a j + B.b j - max x (B.a j)) - B.a j
    else if x ≤ v j then B.b j else v j - B.a j
  have hlohi : ∀ j, P j → max x (B.a j) ≤ B.a j + B.b j := fun j h =>
    max_le h.2 (by linarith [B.b_nonneg j])
  have hP : ∀ j, P j → x ≤ B.a j + t' j ∧ 0 ≤ t' j ∧ t' j ≤ B.b j := by
    intro j h
    have h1 := hlohi j h
    have h2 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
    have h3 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
    simp only [t', if_pos h]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left x (B.a j), le_max_right x (B.a j)]
  have hR : ∀ j, ¬ P j → x ≤ v j → t' j = B.b j ∧ B.a j + B.b j < x := by
    intro j h h1
    refine ⟨by simp only [t', if_neg h, if_pos h1], ?_⟩
    by_contra h2; exact h ⟨h1, not_lt.mp h2⟩
  have hN : ∀ j, v j < x → t' j = v j - B.a j ∧ v j = B.a j + min (t j) (B.b j) := by
    intro j h
    have hn : ¬ P j := fun h' => absurd h'.1 (not_le.mpr h)
    refine ⟨by simp only [t', if_neg hn, if_neg (not_le.mpr h)], ?_⟩
    simp only [v]; split_ifs with h1
    · rfl
    · exfalso; simp only [v, if_neg h1] at h; linarith
  refine ⟨t', x, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j
    · exact (hP j h).2
    · by_cases h1 : x ≤ v j
      · rw [(hR j h h1).1]; exact ⟨B.b_nonneg j, le_rfl⟩
      · obtain ⟨e1, e2⟩ := hN j (not_le.mp h1)
        rw [e1, e2]; constructor
        · linarith [le_min (ht j) (B.b_nonneg j)]
        · linarith [min_le_right (t j) (B.b j)]
  · unfold IsCap; rw [← hθc]; apply sum_congr rfl; intro j _
    by_cases h : P j
    · rw [if_pos h, max_eq_left (by linarith [(hP j h).1])]
      simp only [t', if_pos h]; ring
    · rw [if_neg h]
      by_cases h1 : x ≤ v j
      · obtain ⟨e1, e2⟩ := hR j h h1
        show B.p j * max (B.a j + t' j - x) 0 = 0
        rw [e1, max_eq_right (by linarith), mul_zero]
      · have h2 := not_le.mp h1
        show B.p j * max (B.a j + t' j - x) 0 = 0
        rw [(hN j h2).1, max_eq_right (by linarith), mul_zero]
  · intro j
    apply le_min _ ((min_le_right _ _).trans hxφ)
    by_cases h1 : x ≤ v j
    · exact (min_le_right _ _).trans (h1.trans (hvt j))
    · rw [(hN j (not_le.mp h1)).1]
      exact (min_le_left _ _).trans (by linarith [hvt j])
  · intro q hq hq0
    -- old terms in terms of v
    have old : ∀ j, B.p j * (B.b j - t j) * q (min (B.a j + t j) φ) ≤
        B.p j * (B.a j + B.b j - v j) * q (min (v j) φ) := by
      intro j
      have h0 := B.p_nonneg j
      simp only [v]; split_ifs with h
      · rcases le_total (t j) (B.b j) with h1 | h1
        · rw [min_eq_left h1]; apply le_of_eq; ring
        · rw [min_eq_right h1]
          have : B.p j * (B.b j - t j) * q (min (B.a j + t j) φ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)) (hq0 _)
          simpa using this
      · apply le_of_eq; ring
    refine (sum_le_sum fun j _ => old j).trans ?_
    rw [← sum_filter_add_sum_filter_not univ (fun j => x ≤ v j),
      ← sum_filter_add_sum_filter_not univ (fun j => x ≤ v j) (fun j => B.p j * (B.b j - t' j) * _)]
    apply add_le_add
    · have l := layer (univ.filter fun j => x ≤ v j) (fun j => B.p j * (B.a j + B.b j - v j))
        (fun j => min (v j) φ) q hq x
        (fun j hj => le_min (mem_filter.mp hj).2 hxφ) (by
          intro y hy
          by_cases hyφ : y ≤ φ
          · have e : ((univ.filter fun j => x ≤ v j).filter fun j => y ≤ min (v j) φ) =
                univ.filter fun j => y ≤ v j := by
              ext j; simp only [mem_filter, mem_univ, true_and, le_min_iff]
              exact ⟨fun h => h.2.1, fun h => ⟨hy.le.trans h, h, hyφ⟩⟩
            rw [e, sum_filter]
            have h1 := hlt y hy hyφ
            have h2 : B.c ≤ ∑ j, B.p j * max (v j - y) 0 := by
              rw [← hcapv]; apply sum_le_sum; intro j _
              exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (B.p_nonneg j)
            have h3 : ∑ j, (if y ≤ v j then B.p j * (B.a j + B.b j - v j) else 0) ≤
                F y - ∑ j, B.p j * max (v j - y) 0 := by
              rw [← sum_sub_distrib]; apply sum_le_sum; intro j _
              split_ifs with h
              · rw [max_eq_left (sub_nonneg.mpr h), ← mul_sub]
                exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (B.a j + B.b j - y) 0]) (B.p_nonneg j)
              · rw [max_eq_right (by linarith)]; simp
            linarith
          · rw [filter_false_of_mem, sum_empty]
            intro j _ h; exact hyφ (h.trans (min_le_right _ _)))
      refine l.trans ?_
      have new : ∑ j ∈ univ.filter (fun j => x ≤ v j), B.p j * (B.b j - t' j) * q (min (B.a j + t' j) x) =
          (∑ j ∈ univ.filter (fun j => x ≤ v j), B.p j * (B.b j - t' j)) * q x := by
        rw [sum_mul]; apply sum_congr rfl; intro j hj
        have h1 := (mem_filter.mp hj).2
        by_cases h : P j
        · rw [min_eq_right (hP j h).1]
        · rw [(hR j h h1).1]; simp
      rw [new]
      apply mul_le_mul_of_nonneg_right _ (hq0 x)
      have h1 : ∑ j ∈ univ.filter (fun j => x ≤ v j), B.p j * (B.b j - t' j) = F x - B.c := by
        rw [← hsh, ← hθc, ← sum_sub_distrib, sum_filter]; apply sum_congr rfl; intro j _
        by_cases h : P j
        · rw [if_pos h, if_pos h, if_pos h.1]; simp only [t', if_pos h]; ring
        · rw [if_neg h, if_neg h]
          split_ifs with h2
          · rw [(hR j h h2).1]; ring
          · ring
      have h2 : ∑ j ∈ univ.filter (fun j => x ≤ v j), B.p j * (B.a j + B.b j - v j) ≤
          F x - ∑ j, B.p j * max (v j - x) 0 := by
        rw [sum_filter, ← sum_sub_distrib]; apply sum_le_sum; intro j _
        split_ifs with h
        · rw [max_eq_left (sub_nonneg.mpr h), ← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (B.a j + B.b j - x) 0]) (B.p_nonneg j)
        · rw [max_eq_right (by linarith)]; simp
      have h3 : B.c ≤ ∑ j, B.p j * max (v j - x) 0 := by
        rw [← hcapv]; apply sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (B.p_nonneg j)
      linarith
    · apply sum_le_sum; intro j hj
      have h1 := not_le.mp (mem_filter.mp hj).2
      rw [(hN j h1).1, min_eq_left (h1.le.trans hxφ), add_sub_cancel, min_eq_left h1.le]
      apply le_of_eq; ring

/-! ## The search of the agent -/

variable {n : ℕ}

/-- What has been seen so far: `none` for a closed box, `some j` for a box opened with prize `j`. -/
abbrev State (n m : ℕ) := Fin n → Option (Fin m)

/-- Adaptive policies of at most `k` steps. In each step the agent stops, selecting a box or nothing, or
names a box to open and goes on in a way that may depend on the prize found. -/
def Pol (n m : ℕ) : ℕ → Type
  | 0 => Option (Fin n)
  | k + 1 => Option (Fin n) ⊕ (Fin n × (Fin m → Pol n m k))

instance polFinite (n m : ℕ) : ∀ k, Finite (Pol n m k)
  | 0 => inferInstanceAs (Finite (Option (Fin n)))
  | k + 1 => by
    haveI := polFinite n m k
    exact inferInstanceAs (Finite (Option (Fin n) ⊕ (Fin n × (Fin m → Pol n m k))))

/-- The value `u` of the selected prize; nothing is had from a closed box or without a selection. -/
def pick (u : Fin n → Fin m → ℝ) (s : State n m) : Option (Fin n) → ℝ
  | none => 0
  | some i => match s i with
    | none => 0
    | some j => u i j

/-- Expected value of the selected prize less the expected costs `c` of the boxes opened. Naming a box
that is open already changes nothing and costs nothing. -/
def ev (p u : Fin n → Fin m → ℝ) (c : Fin n → ℝ) : (k : ℕ) → Pol n m k → State n m → ℝ
  | 0, o, s => pick u s o
  | _ + 1, Sum.inl o, s => pick u s o
  | k + 1, Sum.inr (i, f), s => match s i with
    | some j => ev p u c k (f j) s
    | none => -c i + ∑ j, p i j * ev p u c k (f j) (Function.update s i (some j))

/-- Expected payoff of the agent under the contract `t`. -/
def agent (B : Fin n → Box m) (t : Fin n → Fin m → ℝ) (π : Pol n m n) : ℝ :=
  ev (fun i => (B i).p) (fun i j => (B i).a j + t i j) (fun i => (B i).c) n π fun _ => none

/-- Expected payoff of the principal under the contract `t`. -/
def principal (B : Fin n → Box m) (t : Fin n → Fin m → ℝ) (π : Pol n m n) : ℝ :=
  ev (fun i => (B i).p) (fun i j => (B i).b j - t i j) (fun _ => 0) n π fun _ => none

/-- `π` is a best policy of the agent under the contract `t`. -/
def AgentOptimal (B : Fin n → Box m) (t : Fin n → Fin m → ℝ) (π : Pol n m n) : Prop :=
  ∀ π', agent B t π' ≤ agent B t π

lemma pick_lin (u w : Fin n → Fin m → ℝ) (e : ℝ) (s : State n m) (o : Option (Fin n)) :
    pick (fun i j => u i j + e * w i j) s o = pick u s o + e * pick w s o := by
  rcases o with _ | i
  · simp [pick]
  · rcases h : s i with _ | j <;> simp [pick, h]

lemma ev_lin (p u w : Fin n → Fin m → ℝ) (c : Fin n → ℝ) (e : ℝ) : ∀ (k : ℕ) (π : Pol n m k) (s : State n m),
    ev p (fun i j => u i j + e * w i j) c k π s = ev p u c k π s + e * ev p w (fun _ => 0) k π s
  | 0, o, s => pick_lin u w e s o
  | _ + 1, Sum.inl o, s => pick_lin u w e s o
  | k + 1, Sum.inr (i, f), s => by
    rcases h : s i with _ | j
    · simp only [ev, h, ev_lin p u w c e k]
      simp only [mul_add, sum_add_distrib, neg_zero, zero_add, mul_sum]
      rw [add_assoc]; congr 2; apply sum_congr rfl; intro j _; ring
    · simp only [ev, h, ev_lin p u w c e k]

lemma ev_cont (p : Fin n → Fin m → ℝ) (c : Fin n → ℝ) : ∀ (k : ℕ) (π : Pol n m k) (s : State n m),
    Continuous fun u : Fin n → Fin m → ℝ => ev p u c k π s := by
  have hp : ∀ (o : Option (Fin n)) (s : State n m), Continuous fun u : Fin n → Fin m → ℝ => pick u s o := by
    intro o s
    rcases o with _ | i
    · simp only [pick]; fun_prop
    · rcases h : s i with _ | j <;> simp only [pick, h] <;> fun_prop
  intro k
  induction k with
  | zero => intro o s; exact hp o s
  | succ k ih =>
    rintro (o | ⟨i, f⟩) s
    · exact hp o s
    · rcases h : s i with _ | j
      · simp only [ev, h]
        have hj : ∀ j, Continuous fun u => ev p u c k (f j) (Function.update s i (some j)) :=
          fun j => ih _ _
        fun_prop
      · simp only [ev, h]; exact ih _ _

/-! ## Expectation over the prizes of all boxes -/

/-- Expectation when the prize of every box `i` is drawn by `p i`, independently. -/
def E (p : Fin n → Fin m → ℝ) (F : (Fin n → Fin m) → ℝ) : ℝ := ∑ ω, (∏ k, p k (ω k)) * F ω

lemma E_mono {p : Fin n → Fin m → ℝ} (hp : ∀ i j, 0 ≤ p i j) {F G : (Fin n → Fin m) → ℝ}
    (h : ∀ ω, F ω ≤ G ω) : E p F ≤ E p G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prod_nonneg fun k _ => hp k _)

lemma E_const {p : Fin n → Fin m → ℝ} (h1 : ∀ i, ∑ j, p i j = 1) (x : ℝ) : E p (fun _ => x) = x := by
  have h : ∑ ω : Fin n → Fin m, ∏ k, p k (ω k) = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin m))) p
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp [h1]
  unfold E; rw [← sum_mul, h, one_mul]

lemma E_add (p : Fin n → Fin m → ℝ) (F G : (Fin n → Fin m) → ℝ) :
    E p (fun ω => F ω + G ω) = E p F + E p G := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sum (p : Fin n → Fin m → ℝ) (F : Fin n → (Fin n → Fin m) → ℝ) :
    E p (fun ω => ∑ i, F i ω) = ∑ i, E p (F i) := by
  simp only [E, mul_sum]; exact sum_comm

/-- The prize of box `i` may be drawn first. -/
lemma E_update {p : Fin n → Fin m → ℝ} (h1 : ∀ i, ∑ j, p i j = 1) (i : Fin n) (F : (Fin n → Fin m) → ℝ) :
    E p F = ∑ j, p i j * E p (fun ω => F (Function.update ω i j)) := by
  have key : ∀ (ω : Fin n → Fin m) (j : Fin m),
      p i j * ∏ k, p k (ω k) = p i (ω i) * ∏ k, p k (Function.update ω i j k) := by
    intro ω j
    rw [← mul_prod_erase univ (fun k => p k (ω k)) (mem_univ i),
      ← mul_prod_erase univ (fun k => p k (Function.update ω i j k)) (mem_univ i), Function.update_self]
    have : ∏ k ∈ univ.erase i, p k (Function.update ω i j k) = ∏ k ∈ univ.erase i, p k (ω k) := by
      apply prod_congr rfl; intro k hk
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [this]; ring
  let f : Fin m × (Fin n → Fin m) → Fin m × (Fin n → Fin m) := fun x => (x.2 i, Function.update x.2 i x.1)
  have hf : Function.Involutive f := by
    rintro ⟨j, ω⟩; simp [f]
  have e1 : ∑ j, p i j * E p (fun ω => F (Function.update ω i j)) =
      ∑ x : Fin m × (Fin n → Fin m), p i x.1 * (∏ k, p k (x.2 k)) * F (Function.update x.2 i x.1) := by
    rw [Fintype.sum_prod_type]; simp only [E, mul_sum, mul_assoc]
  have e2 : E p F = ∑ x : Fin m × (Fin n → Fin m), p i x.1 * (∏ k, p k (x.2 k)) * F x.2 := by
    rw [Fintype.sum_prod_type_right]; unfold E; apply sum_congr rfl; intro ω _
    dsimp only; rw [← sum_mul, ← sum_mul, h1, one_mul]
  rw [e1, e2]
  refine (Fintype.sum_equiv hf.toPerm _ _ ?_).symm
  rintro ⟨j, ω⟩
  show p i j * (∏ k, p k (ω k)) * F (Function.update ω i j) =
    p i (ω i) * (∏ k, p k (Function.update ω i j k)) * F (Function.update ω i j)
  rw [key]

/-! ## The index policy -/

/-- Height of box `i`: the agent's value if it is open, the capped value of the drawn prize if not. -/
def ht (v : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) (i : Fin n) : ℝ :=
  match s i with
  | some j => v i j
  | none => min (v i (ω i)) (φ i)

/-- The best height, or zero. -/
def M (v : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) : ℝ :=
  univ.fold max 0 (ht v φ s ω)

/-- Box `i` has the best height, ties going to the larger number of the box, and it is not negative. -/
def Win (h : Fin n → ℝ) (i : Fin n) : Prop := 0 ≤ h i ∧ ∀ k, toLex (h k, k) ≤ toLex (h i, i)

/-- The prize behind box `i`. -/
def prize (s : State n m) (ω : Fin n → Fin m) (i : Fin n) : Fin m := (s i).getD (ω i)

open Classical in
/-- What the principal gets from the winner. -/
def gain (v w : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) : ℝ :=
  ∑ i, if Win (ht v φ s ω) i then w i (prize s ω i) else 0

lemma ht_le_M (v : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) (i : Fin n) :
    ht v φ s ω i ≤ M v φ s ω := (Finset.le_fold_max _).mpr (Or.inr ⟨i, mem_univ _, le_rfl⟩)

lemma M_nonneg (v : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) :
    0 ≤ M v φ s ω := (Finset.le_fold_max _).mpr (Or.inl le_rfl)

lemma M_le {v : Fin n → Fin m → ℝ} {φ : Fin n → ℝ} {s : State n m} {ω : Fin n → Fin m} {x : ℝ}
    (h0 : 0 ≤ x) (h : ∀ i, ht v φ s ω i ≤ x) : M v φ s ω ≤ x :=
  (Finset.fold_max_le _).mpr ⟨h0, fun i _ => h i⟩

lemma ht_other {v : Fin n → Fin m → ℝ} {φ : Fin n → ℝ} {s : State n m} {ω : Fin n → Fin m} {i k : Fin n}
    (j : Fin m) (hk : k ≠ i) :
    ht v φ (Function.update s i (some j)) ω k = ht v φ s (Function.update ω i j) k := by
  simp only [ht, Function.update_of_ne hk]

lemma ht_new (v : Fin n → Fin m → ℝ) (φ : Fin n → ℝ) (s : State n m) (ω : Fin n → Fin m) (i : Fin n)
    (j : Fin m) : ht v φ (Function.update s i (some j)) ω i = v i j := by
  simp only [ht, Function.update_self]

lemma ht_closed {v : Fin n → Fin m → ℝ} {φ : Fin n → ℝ} {s : State n m} {i : Fin n} (hi : s i = none)
    (ω : Fin n → Fin m) (j : Fin m) : ht v φ s (Function.update ω i j) i = min (v i j) (φ i) := by
  simp only [ht, hi, Function.update_self]

lemma M_step {v : Fin n → Fin m → ℝ} {φ : Fin n → ℝ} {s : State n m} {i : Fin n} (hi : s i = none)
    (ω : Fin n → Fin m) (j : Fin m) :
    M v φ (Function.update s i (some j)) ω ≤ M v φ s (Function.update ω i j) + max (v i j - φ i) 0 := by
  have h0 := M_nonneg v φ s (Function.update ω i j)
  apply M_le (add_nonneg h0 (le_max_right _ _))
  intro k
  have h1 := ht_le_M v φ s (Function.update ω i j) k
  by_cases hk : k = i
  · subst hk
    rw [ht_new]; rw [ht_closed hi] at h1
    rcases le_total (v k j) (φ k) with h | h
    · rw [min_eq_left h] at h1; linarith [le_max_right (v k j - φ k) 0]
    · rw [min_eq_right h] at h1; linarith [le_max_left (v k j - φ k) 0]
  · rw [ht_other j hk]; linarith [le_max_right (v i j - φ i) 0]

section search
variable (p v w : Fin n → Fin m → ℝ) (c φ : Fin n → ℝ)

lemma split_cap (h1 : ∀ i, ∑ j, p i j = 1)
    (hφ : ∀ i, ∑ j, p i j * max (v i j - φ i) 0 = c i) (s : State n m) (i : Fin n) :
    E p (M v φ s) =
      -c i + ∑ j, p i j * E p (fun ω => M v φ s (Function.update ω i j) + max (v i j - φ i) 0) := by
  rw [E_update h1 i]
  have : ∀ j, p i j * E p (fun ω => M v φ s (Function.update ω i j) + max (v i j - φ i) 0) =
      p i j * E p (fun ω => M v φ s (Function.update ω i j)) + p i j * max (v i j - φ i) 0 := by
    intro j; rw [E_add, E_const h1, mul_add]
  simp only [this, sum_add_distrib, hφ]; ring

/-- No policy gives the agent more than the expected best height. -/
lemma upper (hp : ∀ i j, 0 ≤ p i j) (h1 : ∀ i, ∑ j, p i j = 1)
    (hφ : ∀ i, ∑ j, p i j * max (v i j - φ i) 0 = c i) :
    ∀ (k : ℕ) (π : Pol n m k) (s : State n m), ev p v c k π s ≤ E p (M v φ s) := by
  have hpick : ∀ (o : Option (Fin n)) (s : State n m), pick v s o ≤ E p (M v φ s) := by
    intro o s
    rw [← E_const h1 (pick v s o)]
    apply E_mono hp; intro ω
    rcases o with _ | i
    · exact M_nonneg _ _ _ _
    · rcases h : s i with _ | j
      · simp only [pick, h]; exact M_nonneg _ _ _ _
      · have := ht_le_M v φ s ω i
        simp only [ht, h] at this; simpa only [pick, h] using this
  intro k
  induction k with
  | zero => intro o s; exact hpick o s
  | succ k ih =>
    rintro (o | ⟨i, f⟩) s
    · exact hpick o s
    · rcases h : s i with _ | j
      · simp only [ev, h]
        rw [split_cap p v c φ h1 hφ s i]
        refine add_le_add_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp i j)) _
        exact (ih (f j) _).trans (E_mono hp fun ω => M_step h ω j)
      · simp only [ev, h]; exact ih _ _

/-- Key by which the agent goes: the value of an open box, the cap of a closed one. -/
def idx (s : State n m) (i : Fin n) : ℝ := match s i with
  | some j => v i j
  | none => φ i

lemma ht_le_idx (s : State n m) (ω : Fin n → Fin m) (i : Fin n) : ht v φ s ω i ≤ idx v φ s i := by
  rcases h : s i with _ | j <;> simp only [ht, idx, h]
  · exact min_le_right _ _
  · exact le_rfl

lemma lex_mono {x y : ℝ} (h : x ≤ y) (i : Fin n) : toLex (x, i) ≤ toLex (y, i) := by
  rw [Prod.Lex.toLex_le_toLex]
  rcases eq_or_lt_of_le h with e | l
  · right; exact ⟨e, le_rfl⟩
  · left; exact l

lemma lex_fst {x y : ℝ} {i k : Fin n} (h : toLex (x, i) ≤ toLex (y, k)) : x ≤ y := by
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

lemma win_unique {h : Fin n → ℝ} {i k : Fin n} (h1 : Win h i) (h2 : Win h k) : i = k := by
  have := le_antisymm (h1.2 k) (h2.2 i)
  exact (congrArg (fun x => (ofLex x).2) this).symm

lemma gain_of_win {s : State n m} {ω : Fin n → Fin m} {i : Fin n} (h : Win (ht v φ s ω) i) :
    gain v w φ s ω = w i (prize s ω i) := by
  classical
  unfold gain
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro k _ hk
    have : ¬ Win (ht v φ s ω) k := fun h' => hk (win_unique h' h)
    simp [this]
  · intro h'; exact absurd (mem_univ i) h'

/-- Opening the closed box with the best key changes the winner in no case. -/
lemma step_eq {s : State n m} {i : Fin n} (hi : s i = none) (h0 : 0 ≤ φ i)
    (top : ∀ k, toLex (idx v φ s k, k) ≤ toLex (φ i, i)) (ω : Fin n → Fin m) (j : Fin m) :
    M v φ (Function.update s i (some j)) ω = M v φ s (Function.update ω i j) + max (v i j - φ i) 0 ∧
    gain v w φ (Function.update s i (some j)) ω = gain v w φ s (Function.update ω i j) := by
  classical
  have hle : ∀ k, toLex (ht v φ s (Function.update ω i j) k, k) ≤ toLex (φ i, i) := fun k =>
    (lex_mono (ht_le_idx v φ s _ k) k).trans (top k)
  have hpr : prize (Function.update s i (some j)) ω = prize s (Function.update ω i j) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [prize, hi]
    · simp [prize, Function.update_of_ne hk]
  rcases le_or_gt (v i j) (φ i) with h | h
  · have hh : ht v φ (Function.update s i (some j)) ω = ht v φ s (Function.update ω i j) := by
      funext k
      by_cases hk : k = i
      · subst hk; rw [ht_new, ht_closed hi, min_eq_left h]
      · exact ht_other j hk
    constructor
    · rw [max_eq_right (by linarith), add_zero]; simp only [M, hh]
    · simp only [gain, hh, hpr]
  · have w1 : Win (ht v φ s (Function.update ω i j)) i := by
      refine ⟨?_, fun k => ?_⟩ <;> rw [ht_closed hi, min_eq_right h.le]
      · exact h0
      · exact hle k
    have w2 : Win (ht v φ (Function.update s i (some j)) ω) i := by
      refine ⟨by rw [ht_new]; linarith, fun k => ?_⟩
      rw [ht_new]
      by_cases hk : k = i
      · subst hk; rw [ht_new]
      · rw [ht_other j hk]; exact (hle k).trans (lex_mono h.le i)
    constructor
    · apply le_antisymm (M_step hi ω j)
      have a1 : M v φ s (Function.update ω i j) ≤ φ i := M_le h0 fun k => lex_fst (hle k)
      have a2 := ht_le_M v φ (Function.update s i (some j)) ω i
      rw [ht_new] at a2
      rw [max_eq_left (by linarith)]; linarith
    · rw [gain_of_win v w φ w1, gain_of_win v w φ w2, hpr]

/-- The index policy reaches the bound, and the principal then has the expected gain from the winner. -/
lemma attain (h1 : ∀ i, ∑ j, p i j = 1)
    (hφ : ∀ i, ∑ j, p i j * max (v i j - φ i) 0 = c i) :
    ∀ (k : ℕ) (s : State n m), (univ.filter fun i => s i = none).card ≤ k →
      ∃ π : Pol n m k, ev p v c k π s = E p (M v φ s) ∧
        ev p w (fun _ => 0) k π s = E p (gain v w φ s) := by
  classical
  -- the cases in which the agent stops
  have stop : ∀ s : State n m, (∀ i, s i = none → 0 ≤ φ i →
        ¬ ∀ k, toLex (idx v φ s k, k) ≤ toLex (φ i, i)) →
      ∃ o : Option (Fin n), pick v s o = E p (M v φ s) ∧ pick w s o = E p (gain v w φ s) := by
    intro s hs
    have conv : ∀ (o : Option (Fin n)), (∀ ω, M v φ s ω = pick v s o ∧ gain v w φ s ω = pick w s o) →
        pick v s o = E p (M v φ s) ∧ pick w s o = E p (gain v w φ s) := by
      intro o h
      rw [show M v φ s = fun _ => pick v s o from funext fun ω => (h ω).1,
        show gain v w φ s = fun _ => pick w s o from funext fun ω => (h ω).2, E_const h1, E_const h1]
      exact ⟨rfl, rfl⟩
    by_cases hneg : ∀ i, idx v φ s i < 0
    · refine ⟨none, conv none fun ω => ⟨?_, ?_⟩⟩
      · exact le_antisymm (M_le le_rfl fun i => (ht_le_idx v φ s ω i).trans (hneg i).le) (M_nonneg _ _ _ _)
      · unfold gain; simp only [pick]; apply sum_eq_zero; intro i _
        rw [ite_eq_right_iff]; intro hw
        exact absurd (hw.1.trans (ht_le_idx v φ s ω i)) (not_le.mpr (hneg i))
    · push Not at hneg
      obtain ⟨i0, hi0⟩ := hneg
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun k => toLex (idx v φ s k, k)) ⟨i0, mem_univ _⟩
      have hi' : ∀ k, toLex (idx v φ s k, k) ≤ toLex (idx v φ s i, i) := fun k => hi k (mem_univ k)
      have hpos : 0 ≤ idx v φ s i := hi0.trans (lex_fst (hi' i0))
      rcases h : s i with _ | j
      · have e : idx v φ s i = φ i := by simp only [idx, h]
        rw [e] at hi' hpos
        exact absurd hi' (hs i h hpos)
      · have e : idx v φ s i = v i j := by simp only [idx, h]
        rw [e] at hi' hpos
        refine ⟨some i, conv _ fun ω => ?_⟩
        have eh : ht v φ s ω i = v i j := by simp only [ht, h]
        have hw : Win (ht v φ s ω) i := by
          refine ⟨by rw [eh]; exact hpos, fun k => ?_⟩
          rw [eh]; exact (lex_mono (ht_le_idx v φ s ω k) k).trans (hi' k)
        constructor
        · simp only [pick, h]
          apply le_antisymm (M_le hpos fun k => ?_) (eh ▸ ht_le_M v φ s ω i)
          have := lex_fst (hw.2 k); rwa [eh] at this
        · rw [gain_of_win v w φ hw]; simp [pick, prize, h]
  intro k
  induction k with
  | zero =>
    intro s hs
    exact stop s fun i hi _ => by
      have : i ∈ univ.filter fun i => s i = none := by simp [hi]
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)] at this
      exact absurd this (Finset.notMem_empty i)
  | succ k ih =>
    intro s hs
    by_cases hex : ∃ i, s i = none ∧ 0 ≤ φ i ∧ ∀ k, toLex (idx v φ s k, k) ≤ toLex (φ i, i)
    · obtain ⟨i, hi, h0, top⟩ := hex
      have hcard : ∀ j, (univ.filter fun l => (Function.update s i (some j)) l = none).card ≤ k := by
        intro j
        have : (univ.filter fun l => (Function.update s i (some j)) l = none) ⊂
            univ.filter fun l => s l = none := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i, by simp [hi], by simp⟩
          · intro l hl
            by_cases e : l = i
            · subst e; simp at hl
            · simpa [Function.update_of_ne e] using hl
        have := Finset.card_lt_card this
        omega
      choose f hf1 hf2 using fun j => ih (Function.update s i (some j)) (hcard j)
      refine ⟨Sum.inr (i, f), ?_, ?_⟩
      · simp only [ev, hi, hf1]
        rw [split_cap p v c φ h1 hφ s i]
        congr 1; apply sum_congr rfl; intro j _; congr 2; funext ω
        exact (step_eq v w φ hi h0 top ω j).1
      · simp only [ev, hi, hf2, neg_zero, zero_add]
        rw [E_update h1 i]
        apply sum_congr rfl; intro j _; congr 2; funext ω
        exact (step_eq v w φ hi h0 top ω j).2
    · obtain ⟨o, ho⟩ := stop s fun i hi h0 h => hex ⟨i, hi, h0, h⟩
      exact ⟨Sum.inl o, ho⟩

open Classical in
/-- Probability that box `i` wins when its height is `x`. -/
def q (κ : Fin n → Fin m → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  E p fun ω => if 0 ≤ x ∧ ∀ k, k ≠ i → toLex (κ k (ω k), k) ≤ toLex (x, i) then 1 else 0

lemma q_nonneg (hp : ∀ i j, 0 ≤ p i j) (κ : Fin n → Fin m → ℝ) (i : Fin n) (x : ℝ) : 0 ≤ q p κ i x := by
  classical
  exact sum_nonneg fun ω _ => mul_nonneg (prod_nonneg fun k _ => hp k _) (by dsimp only; split_ifs <;> norm_num)

/-- A higher own height and lower heights of the others make winning more likely. -/
lemma q_mono (hp : ∀ i j, 0 ≤ p i j) {κ κ' : Fin n → Fin m → ℝ} (hκ : ∀ i j, κ' i j ≤ κ i j) (i : Fin n)
    {x y : ℝ} (h : x ≤ y) : q p κ i x ≤ q p κ' i y := by
  classical
  apply E_mono hp; intro ω
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1.trans h, fun k hk =>
      (lex_mono (hκ k _) k).trans ((h1.2 k hk).trans (lex_mono h i))⟩ h2
  · norm_num
  · exact le_rfl

lemma gain_eq (h1 : ∀ i, ∑ j, p i j = 1) :
    E p (gain v w φ fun _ => none) =
      ∑ i, ∑ j, p i j * w i j * q p (fun i j => min (v i j) (φ i)) i (min (v i j) (φ i)) := by
  classical
  unfold gain; rw [E_sum]; apply sum_congr rfl; intro i _
  rw [E_update h1 i]; apply sum_congr rfl; intro j _
  rw [mul_assoc]; congr 1
  unfold q E; rw [mul_sum]; apply sum_congr rfl; intro ω _
  have e : Win (ht v φ (fun _ => none) (Function.update ω i j)) i ↔
      (0 ≤ min (v i j) (φ i) ∧ ∀ k, k ≠ i → toLex (min (v k (ω k)) (φ k), k) ≤ toLex (min (v i j) (φ i), i)) := by
    unfold Win; simp only [ht, Function.update_self]
    refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k => ?_⟩
    · simpa [Function.update_of_ne hk] using h k
    · by_cases hk : k = i
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k hk
  dsimp only
  by_cases hw : Win (ht v φ (fun _ => none) (Function.update ω i j)) i
  · have hw' := e.mp hw
    rw [ite_eq_left hw, ite_eq_left hw']
    simp only [prize, Option.getD_none, Function.update_self]; ring
  · have hw' := fun h => hw (e.mpr h)
    rw [ite_eq_right hw, ite_eq_right hw']; ring

end search

/-! ## The theorem -/

/-- Every contract has a bounded contract, with a best answer of the agent, which gives the principal as
much as some best answer to the first contract (the index policy) does. -/
lemma bounded_as_good (B : Fin n → Box m) (t : Fin n → Fin m → ℝ) (h0 : ∀ i j, 0 ≤ t i j) :
    ∃ π, AgentOptimal B t π ∧ ∃ t', (∀ i j, 0 ≤ t' i j ∧ t' i j ≤ (B i).b j) ∧
      ∃ π', AgentOptimal B t' π' ∧ principal B t π ≤ principal B t' π' := by
  have hp : ∀ i j, 0 ≤ (B i).p j := fun i => (B i).p_nonneg
  have h1 : ∀ i, ∑ j, (B i).p j = 1 := fun i => (B i).p_sum
  have hcard : (univ.filter fun i : Fin n => (fun _ => none : State n m) i = none).card ≤ n := by simp
  choose φ hφ using fun i => cap_exists (B i) fun j => (B i).a j + t i j
  choose t' x hb hx hκ hq using fun i => box_lemma (B i) (t i) (h0 i) (φ i) (hφ i)
  obtain ⟨π, hA, hP⟩ := attain (fun i => (B i).p) (fun i j => (B i).a j + t i j)
    (fun i j => (B i).b j - t i j) (fun i => (B i).c) φ h1 hφ n (fun _ => none) hcard
  obtain ⟨π', hA', hP'⟩ := attain (fun i => (B i).p) (fun i j => (B i).a j + t' i j)
    (fun i j => (B i).b j - t' i j) (fun i => (B i).c) x h1 hx n (fun _ => none) hcard
  refine ⟨π, ?_, t', hb, π', ?_, ?_⟩
  · intro ρ; unfold agent; rw [hA]; exact upper _ _ _ φ hp h1 hφ n ρ _
  · intro ρ; unfold agent; rw [hA']; exact upper _ _ _ x hp h1 hx n ρ _
  · unfold principal; rw [hP, hP', gain_eq _ _ _ _ h1, gain_eq _ _ _ _ h1]
    apply sum_le_sum; intro i _
    refine (hq i (q (fun i => (B i).p) (fun i j => min ((B i).a j + t i j) (φ i)) i)
      (fun y z h => q_mono _ hp (fun _ _ => le_rfl) i h) (q_nonneg _ hp _ i)).trans ?_
    apply sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_left (q_mono _ hp hκ i le_rfl)
      (mul_nonneg (hp i j) (by linarith [(hb i j).2]))

/-- With ties broken in favour of the principal, a bounded contract loses less than any share `e`. -/
lemma nearly (B : Fin n → Box m) (t : Fin n → Fin m → ℝ) (h0 : ∀ i j, 0 ≤ t i j) (π : Pol n m n)
    (hπ : AgentOptimal B t π) (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∃ t', (∀ i j, 0 ≤ t' i j ∧ t' i j ≤ (B i).b j) ∧
      ∃ π', AgentOptimal B t' π' ∧ (1 - e) * principal B t π ≤ principal B t' π' := by
  let te : Fin n → Fin m → ℝ := fun i j => t i j + e * ((B i).b j - t i j)
  have hA : ∀ ρ, agent B te ρ = agent B t ρ + e * principal B t ρ := by
    intro ρ; unfold agent principal
    rw [← ev_lin]; congr 1; funext i j; simp only [te]; ring
  have hP : ∀ ρ, principal B te ρ = (1 - e) * principal B t ρ := by
    intro ρ; unfold principal
    have := ev_lin (fun i => (B i).p) (fun i j => (B i).b j - t i j) (fun i j => (B i).b j - t i j)
      (fun _ => 0) (-e) n ρ fun _ => none
    have e2 : (fun i j => (B i).b j - te i j) =
        fun i j => (B i).b j - t i j + -e * ((B i).b j - t i j) := by
      funext i j; simp only [te]; ring
    rw [e2, this]; ring
  have hte : ∀ i j, 0 ≤ te i j := by
    intro i j
    have a1 := mul_nonneg (sub_nonneg.mpr he1.le) (h0 i j)
    have a2 := mul_nonneg he.le ((B i).b_nonneg j)
    simp only [te]; linarith
  obtain ⟨ρ, hρ, t', hb, π', hπ', hle⟩ := bounded_as_good B te hte
  refine ⟨t', hb, π', hπ', le_trans ?_ hle⟩
  rw [hP]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have a1 := hρ π
  rw [hA, hA] at a1
  exact le_of_mul_le_mul_left (by linarith [hπ ρ]) he

/-- **Paying more than the prize is worth is never needed.** For every instance there is a contract with
all transfers between zero and the principal's value of the prize, and a best answer of the agent to it,
that gives the principal at least as much as any contract with nonnegative transfers and any best answer
of the agent to that contract. -/
theorem bounded_transfers_optimal (B : Fin n → Box m) :
    ∃ t', (∀ i j, 0 ≤ t' i j ∧ t' i j ≤ (B i).b j) ∧ ∃ π', AgentOptimal B t' π' ∧
      ∀ t, (∀ i j, 0 ≤ t i j) → ∀ π, AgentOptimal B t π → principal B t π ≤ principal B t' π' := by
  classical
  let C : Pol n m n → Set (Fin n → Fin m → ℝ) := fun π =>
    Set.Icc 0 (fun i j => (B i).b j) ∩ {t | AgentOptimal B t π}
  have hmem : ∀ t π, t ∈ C π ↔ (∀ i j, 0 ≤ t i j ∧ t i j ≤ (B i).b j) ∧ AgentOptimal B t π := by
    intro t π
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨fun i j => ⟨a i j, b i j⟩, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨fun i j => (a i j).1, fun i j => (a i j).2⟩, c⟩
  have cA : ∀ π, Continuous fun t => agent B t π := fun π =>
    (ev_cont _ _ n π _).comp (by fun_prop : Continuous fun (t : Fin n → Fin m → ℝ) i j => (B i).a j + t i j)
  have cP : ∀ π, Continuous fun t => principal B t π := fun π =>
    (ev_cont _ _ n π _).comp (by fun_prop : Continuous fun (t : Fin n → Fin m → ℝ) i j => (B i).b j - t i j)
  have hC : ∀ π, IsCompact (C π) := by
    intro π
    apply isCompact_Icc.inter_right
    have : {t | AgentOptimal B t π} = ⋂ π', {t | agent B t π' ≤ agent B t π} := by
      ext t; simp [AgentOptimal]
    rw [this]; exact isClosed_iInter fun π' => isClosed_le (cA π') (cA π)
  have hmax : ∀ π, ∃ t, (C π).Nonempty → t ∈ C π ∧ ∀ t' ∈ C π, principal B t' π ≤ principal B t π := by
    intro π
    by_cases h : (C π).Nonempty
    · obtain ⟨t, h1, h2⟩ := (hC π).exists_isMaxOn h (cP π).continuousOn
      exact ⟨t, fun _ => ⟨h1, fun t' h' => h2 h'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hmax
  haveI := Fintype.ofFinite (Pol n m n)
  obtain ⟨π0, -, t0, hb0, π0', ho0, -⟩ := bounded_as_good B (fun _ _ => 0) fun _ _ => le_rfl
  obtain ⟨π', h1, h2⟩ := Finset.exists_max_image (univ.filter fun π => (C π).Nonempty)
    (fun π => principal B (T π) π) ⟨π0', by simp only [mem_filter, mem_univ, true_and]; exact ⟨t0, (hmem _ _).mpr ⟨hb0, ho0⟩⟩⟩
  have hin := (hT π' (mem_filter.mp h1).2).1
  refine ⟨T π', ((hmem _ _).mp hin).1, π', ((hmem _ _).mp hin).2, ?_⟩
  intro t h0 π hπ
  by_contra hlt
  rw [not_le] at hlt
  set X := principal B t π
  set V := principal B (T π') π'
  have hd : 0 < X - V := by linarith
  have hY : 0 < |X| + (X - V) := by linarith [abs_nonneg X]
  let e := (X - V) / (2 * (|X| + (X - V)))
  have he : 0 < e := by positivity
  have he1 : e < 1 := by
    rw [div_lt_one (by positivity)]; linarith [abs_nonneg X]
  obtain ⟨t1, hb1, ρ, hρ, hle⟩ := nearly B t h0 π hπ e he he1
  have hne : (C ρ).Nonempty := ⟨t1, (hmem _ _).mpr ⟨hb1, hρ⟩⟩
  have a1 := (hT ρ hne).2 t1 ((hmem _ _).mpr ⟨hb1, hρ⟩)
  have a2 := h2 ρ (by simp only [mem_filter, mem_univ, true_and]; exact hne)
  have a3 : (1 - e) * X ≤ V := hle.trans (a1.trans a2)
  have a4 : e * (2 * (|X| + (X - V))) = X - V := div_mul_cancel₀ _ (by positivity)
  have a5 : e * X ≤ e * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) he.le
  have a6 : 0 < e * (X - V) := mul_pos he hd
  nlinarith

#print axioms bounded_transfers_optimal

end Exploration
