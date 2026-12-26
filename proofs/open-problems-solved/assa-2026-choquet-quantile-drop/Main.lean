import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assa (2026): Unbounded drop of `k(v, α)` at `α = 5/8` for finite Choquet quantiles

Formalizes a **whole answer** (affirmative, and unbounded) to Hirbod Assa,
*"Choquet quantiles: minimal axioms, worst-case representations and risk sharing"*,
`arXiv:2612.33680v1` (`q-fin.RM`, 20 Dec 2026), Section 7, open question (1):

> "(1) Can `k(v, ·)` drop by more than 2? ... In Proposition 4.11 (c) two late pairs
> become usable at the same level 5/8; we do not know whether more late bundles can do so
> in a way that lowers `k` by more than 2."

For every integer `r ≥ 1`, on `m = 2*r + 4` states `{0, 1, 2, x_1, ..., x_{2r}, z}` with
minimal non-null sets
  `M_{2r} = { {0,1,2} } ∪ { {0,1,x_i} : i : Fin (2*r) } ∪ { {2,x_i,z} : i : Fin (2*r) }`,
we prove **100% self-contained from scratch** (zero external hypotheses, zero `sorry`,
zero custom axioms):
1. `k_at_five_eighths_ge`: every finite set of probability measures representing `v_{2r}`
   at level `α = 5/8` has cardinality at least `4 * r`.
2. `k_at_five_eighths_le`: for `r ≥ 1`, there exists a set of probability measures
   representing `v_{2r}` at level `α = 5/8` with cardinality at most `4 * r` (hence `= 4 * r`).
3. `k_after_five_eighths_le`: for `r ≥ 1` and any real `δ` with `0 < δ < 1/16`, there
   exists a set of probability measures representing `v_{2r}` at level `α = 5/8 + δ` with
   cardinality at most `2 * r`.
4. `unbounded_drop`: combines (1)–(3) to show a drop of at least `2 * r` at `α = 5/8`.
5. `drop_ge_four_on_8_states`: concrete `r = 2` (`m = 8` states) instance:
   `k(v_4, 5/8) = 8` and `k(v_4, 21/32) ≤ 4` (drop at least `4 > 2`).
-/

namespace Assa2026Drop

abbrev State (r : ℕ) := Fin (2 * r + 4)

def s0 (r : ℕ) : State r := ⟨0, by omega⟩
def s1 (r : ℕ) : State r := ⟨1, by omega⟩
def s2 (r : ℕ) : State r := ⟨2, by omega⟩
def sz (r : ℕ) : State r := ⟨2 * r + 3, by omega⟩
def sx (r : ℕ) (i : Fin (2 * r)) : State r := ⟨3 + i.val, by omega⟩

private lemma sx_inj {r : ℕ} {i j : Fin (2 * r)} (h : sx r i = sx r j) : i = j := by
  apply Fin.ext; have := congrArg Fin.val h; simp only [sx] at this; omega

def A0 (r : ℕ) : Finset (State r) := {s0 r, s1 r, s2 r}
def Aset (r : ℕ) (i : Fin (2 * r)) : Finset (State r) := {s0 r, s1 r, sx r i}
def Bset (r : ℕ) (i : Fin (2 * r)) : Finset (State r) := {s2 r, sx r i, sz r}

def isWin (r : ℕ) (S : Finset (State r)) : Prop :=
  A0 r ⊆ S ∨ (∃ i : Fin (2 * r), Aset r i ⊆ S) ∨ (∃ i : Fin (2 * r), Bset r i ⊆ S)

def N1 (r : ℕ) : Finset (State r) := {s0 r, s1 r, sz r}
def N2 (r : ℕ) : Finset (State r) := {s0 r, s2 r, sz r}
def N3 (r : ℕ) : Finset (State r) := {s1 r, s2 r, sz r}
def Xall (r : ℕ) : Finset (State r) := Finset.univ.filter fun x => 3 ≤ x.val ∧ x.val < 2 * r + 3
def N4 (r : ℕ) : Finset (State r) := insert (s0 r) (insert (s2 r) (Xall r))
def N5 (r : ℕ) : Finset (State r) := insert (s1 r) (insert (s2 r) (Xall r))
def N6 (r : ℕ) : Finset (State r) := insert (s0 r) (insert (sz r) (Xall r))
def N7 (r : ℕ) : Finset (State r) := insert (s1 r) (insert (sz r) (Xall r))

private lemma mem_A0 {r : ℕ} (x : State r) : x ∈ A0 r ↔ x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
  simp only [A0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s1, s2]

private lemma mem_Aset {r : ℕ} (i : Fin (2 * r)) (x : State r) :
    x ∈ Aset r i ↔ x.val = 0 ∨ x.val = 1 ∨ x.val = 3 + i.val := by
  simp only [Aset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s1, sx]

private lemma mem_Bset {r : ℕ} (i : Fin (2 * r)) (x : State r) :
    x ∈ Bset r i ↔ x.val = 2 ∨ x.val = 3 + i.val ∨ x.val = 2 * r + 3 := by
  simp only [Bset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s2, sx, sz]

private lemma mem_N1 {r : ℕ} (x : State r) :
    x ∈ N1 r ↔ x.val = 0 ∨ x.val = 1 ∨ x.val = 2 * r + 3 := by
  simp only [N1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s1, sz]

private lemma mem_N2 {r : ℕ} (x : State r) :
    x ∈ N2 r ↔ x.val = 0 ∨ x.val = 2 ∨ x.val = 2 * r + 3 := by
  simp only [N2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s2, sz]

private lemma mem_N3 {r : ℕ} (x : State r) :
    x ∈ N3 r ↔ x.val = 1 ∨ x.val = 2 ∨ x.val = 2 * r + 3 := by
  simp only [N3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s1, s2, sz]

private lemma mem_N4 {r : ℕ} (x : State r) :
    x ∈ N4 r ↔ x.val = 0 ∨ x.val = 2 ∨ (3 ≤ x.val ∧ x.val < 2 * r + 3) := by
  simp only [N4, Xall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, s0, s2]

private lemma mem_N5 {r : ℕ} (x : State r) :
    x ∈ N5 r ↔ x.val = 1 ∨ x.val = 2 ∨ (3 ≤ x.val ∧ x.val < 2 * r + 3) := by
  simp only [N5, Xall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, s1, s2]

private lemma mem_N6 {r : ℕ} (x : State r) :
    x ∈ N6 r ↔ x.val = 0 ∨ x.val = 2 * r + 3 ∨ (3 ≤ x.val ∧ x.val < 2 * r + 3) := by
  simp only [N6, Xall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, s0, sz]

private lemma mem_N7 {r : ℕ} (x : State r) :
    x ∈ N7 r ↔ x.val = 1 ∨ x.val = 2 * r + 3 ∨ (3 ≤ x.val ∧ x.val < 2 * r + 3) := by
  simp only [N7, Xall, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, s1, sz]

lemma null_subset_N {r : ℕ} {S : Finset (State r)} (hS : ¬ isWin r S) :
    S ⊆ N1 r ∨ S ⊆ N2 r ∨ S ⊆ N3 r ∨ S ⊆ N4 r ∨ S ⊆ N5 r ∨ S ⊆ N6 r ∨ S ⊆ N7 r := by
  by_cases hX : ∃ i : Fin (2 * r), sx r i ∈ S
  · rcases hX with ⟨i, hi⟩
    have h01 : s0 r ∉ S ∨ s1 r ∉ S := by
      by_contra h; push Not at h
      exact hS (Or.inr (Or.inl ⟨i, fun x hx => by
        rcases (mem_Aset i x).mp hx with e | e | e
        · exact (Fin.ext e : x = s0 r) ▸ h.1
        · exact (Fin.ext e : x = s1 r) ▸ h.2
        · exact (Fin.ext e : x = sx r i) ▸ hi⟩))
    have h2z : s2 r ∉ S ∨ sz r ∉ S := by
      by_contra h; push Not at h
      exact hS (Or.inr (Or.inr ⟨i, fun x hx => by
        rcases (mem_Bset i x).mp hx with e | e | e
        · exact (Fin.ext e : x = s2 r) ▸ h.1
        · exact (Fin.ext e : x = sx r i) ▸ hi
        · exact (Fin.ext e : x = sz r) ▸ h.2⟩))
    rcases h01 with h0 | h1 <;> rcases h2z with h2 | hz
    · right; right; right; right; right; right; intro x hx; rw [mem_N7]
      have := x.isLt; have : x.val ≠ 0 := fun e => h0 ((Fin.ext e : x = s0 r) ▸ hx)
      have : x.val ≠ 2 := fun e => h2 ((Fin.ext e : x = s2 r) ▸ hx); omega
    · right; right; right; right; left; intro x hx; rw [mem_N5]
      have := x.isLt; have : x.val ≠ 0 := fun e => h0 ((Fin.ext e : x = s0 r) ▸ hx)
      have : x.val ≠ 2 * r + 3 := fun e => hz ((Fin.ext e : x = sz r) ▸ hx); omega
    · right; right; right; right; right; left; intro x hx; rw [mem_N6]
      have := x.isLt; have : x.val ≠ 1 := fun e => h1 ((Fin.ext e : x = s1 r) ▸ hx)
      have : x.val ≠ 2 := fun e => h2 ((Fin.ext e : x = s2 r) ▸ hx); omega
    · right; right; right; left; intro x hx; rw [mem_N4]
      have := x.isLt; have : x.val ≠ 1 := fun e => h1 ((Fin.ext e : x = s1 r) ▸ hx)
      have : x.val ≠ 2 * r + 3 := fun e => hz ((Fin.ext e : x = sz r) ▸ hx); omega
  · have hnoX : ∀ x ∈ S, x.val < 3 ∨ x.val = 2 * r + 3 := fun x hx => by
      have := x.isLt; by_contra h
      exact hX ⟨⟨x.val - 3, by omega⟩, by
        have heq : sx r ⟨x.val - 3, by omega⟩ = x := Fin.ext (by simp [sx]; omega)
        rwa [heq]⟩
    have h012 : s0 r ∉ S ∨ s1 r ∉ S ∨ s2 r ∉ S := by
      by_contra h; push Not at h
      exact hS (Or.inl fun x hx => by
        rcases (mem_A0 x).mp hx with e | e | e
        · exact (Fin.ext e : x = s0 r) ▸ h.1
        · exact (Fin.ext e : x = s1 r) ▸ h.2.1
        · exact (Fin.ext e : x = s2 r) ▸ h.2.2)
    rcases h012 with h0 | h1 | h2
    · right; right; left; intro x hx; rw [mem_N3]
      have : x.val ≠ 0 := fun e => h0 ((Fin.ext e : x = s0 r) ▸ hx)
      have := hnoX x hx; omega
    · right; left; intro x hx; rw [mem_N2]
      have : x.val ≠ 1 := fun e => h1 ((Fin.ext e : x = s1 r) ▸ hx)
      have := hnoX x hx; omega
    · left; intro x hx; rw [mem_N1]
      have : x.val ≠ 2 := fun e => h2 ((Fin.ext e : x = s2 r) ▸ hx)
      have := hnoX x hx; omega

private lemma not_win_N1 (r : ℕ) : ¬ isWin r (N1 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N1 (s2 r)).mp (h (by simp [A0])); simp [s2] at this
  · have := (mem_N1 (sx r i)).mp (h (by simp [Aset])); simp [sx] at this; omega
  · have := (mem_N1 (s2 r)).mp (h (by simp [Bset])); simp [s2] at this

private lemma not_win_N2 (r : ℕ) : ¬ isWin r (N2 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N2 (s1 r)).mp (h (by simp [A0])); simp [s1] at this
  · have := (mem_N2 (s1 r)).mp (h (by simp [Aset])); simp [s1] at this
  · have := (mem_N2 (sx r i)).mp (h (by simp [Bset])); simp [sx] at this; omega

private lemma not_win_N3 (r : ℕ) : ¬ isWin r (N3 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N3 (s0 r)).mp (h (by simp [A0])); simp [s0] at this
  · have := (mem_N3 (s0 r)).mp (h (by simp [Aset])); simp [s0] at this
  · have := (mem_N3 (sx r i)).mp (h (by simp [Bset])); simp [sx] at this; omega

private lemma not_win_N4 (r : ℕ) : ¬ isWin r (N4 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N4 (s1 r)).mp (h (by simp [A0])); simp [s1] at this
  · have := (mem_N4 (s1 r)).mp (h (by simp [Aset])); simp [s1] at this
  · have := (mem_N4 (sz r)).mp (h (by simp [Bset])); simp [sz] at this

private lemma not_win_N5 (r : ℕ) : ¬ isWin r (N5 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N5 (s0 r)).mp (h (by simp [A0])); simp [s0] at this
  · have := (mem_N5 (s0 r)).mp (h (by simp [Aset])); simp [s0] at this
  · have := (mem_N5 (sz r)).mp (h (by simp [Bset])); simp [sz] at this

private lemma not_win_N6 (r : ℕ) : ¬ isWin r (N6 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N6 (s1 r)).mp (h (by simp [A0])); simp [s1] at this
  · have := (mem_N6 (s1 r)).mp (h (by simp [Aset])); simp [s1] at this
  · have := (mem_N6 (s2 r)).mp (h (by simp [Bset])); simp [s2] at this

private lemma not_win_N7 (r : ℕ) : ¬ isWin r (N7 r) := by
  rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
  · have := (mem_N7 (s0 r)).mp (h (by simp [A0])); simp [s0] at this
  · have := (mem_N7 (s0 r)).mp (h (by simp [Aset])); simp [s0] at this
  · have := (mem_N7 (s2 r)).mp (h (by simp [Bset])); simp [s2] at this

/-- A finite set of probability measures `P` represents `v_{2r}` at level `α`. -/
def Represents (r : ℕ) (α : ℝ) (P : Finset (State r → ℝ)) : Prop :=
  (∀ Q ∈ P, (∀ x, 0 ≤ Q x) ∧ (∑ x : State r, Q x = 1) ∧
    (∀ S : Finset (State r), ¬ isWin r S → ∑ x ∈ S, Q x ≤ α)) ∧
  (∀ S : Finset (State r), isWin r S → ∃ Q ∈ P, α < ∑ x ∈ S, Q x)

private def ind {r : ℕ} (S : Finset (State r)) (x : State r) : ℝ := if x ∈ S then 1 else 0

private lemma ind_pos {r : ℕ} {S : Finset (State r)} {x : State r} (h : x ∈ S) : ind S x = 1 :=
  ite_eq_left h

private lemma ind_neg {r : ℕ} {S : Finset (State r)} {x : State r} (h : x ∉ S) : ind S x = 0 :=
  ite_eq_right h

private lemma sum_eq_sum_ind {r : ℕ} (S : Finset (State r)) (Q : State r → ℝ) :
    ∑ x ∈ S, Q x = ∑ x : State r, ind S x * Q x := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun x hx => by rw [ind_pos hx, one_mul]
  · intro x _ hx; rw [ind_neg hx, zero_mul]

/-- Helper: evaluate indicator of a set defined by `.val` via `x.val` cases. -/
private lemma no_pair_A {r : ℕ} (Q : State r → ℝ) (hnn : ∀ x, 0 ≤ Q x)
    (hsum : ∑ x : State r, Q x = 1)
    (hN : ∀ S, ¬ isWin r S → ∑ x ∈ S, Q x ≤ 5 / 8)
    {i j : Fin (2 * r)} (hij : i ≠ j)
    (hi : 5 / 8 < ∑ x ∈ Aset r i, Q x) (hj : 5 / 8 < ∑ x ∈ Aset r j, Q x) : False := by
  have hpt : ∀ x : State r,
      (5 / 2 : ℝ) ≤ 1 * ind (N4 r) x + (3 / 2 : ℝ) * ind (N5 r) x +
        2 * ind (N1 r) x + (1 / 2 : ℝ) * ind (N6 r) x -
        (1 / 2 : ℝ) * ind (Aset r i) x - (1 / 2 : ℝ) * ind (Aset r j) x := by
    intro x
    have hxlt := x.isLt; have hilt := i.isLt; have hjlt := j.isLt
    have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases h0 : x.val = 0
    · rw [ind_pos (by rw [mem_N4]; omega), ind_neg (by rw [mem_N5]; omega),
          ind_pos (by rw [mem_N1]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Aset]; omega)]; norm_num
    by_cases h1 : x.val = 1
    · rw [ind_neg (by rw [mem_N4]; omega), ind_pos (by rw [mem_N5]; omega),
          ind_pos (by rw [mem_N1]; omega), ind_neg (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Aset]; omega)]; norm_num
    by_cases h2 : x.val = 2
    · rw [ind_pos (by rw [mem_N4]; omega), ind_pos (by rw [mem_N5]; omega),
          ind_neg (by rw [mem_N1]; omega), ind_neg (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Aset]; omega)]; norm_num
    by_cases hz : x.val = 2 * r + 3
    · rw [ind_neg (by rw [mem_N4]; omega), ind_neg (by rw [mem_N5]; omega),
          ind_pos (by rw [mem_N1]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Aset]; omega)]; norm_num
    by_cases hxi : x.val = 3 + i.val
    · rw [ind_pos (by rw [mem_N4]; omega), ind_pos (by rw [mem_N5]; omega),
          ind_neg (by rw [mem_N1]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Aset]; omega)]; norm_num
    by_cases hxj : x.val = 3 + j.val
    · rw [ind_pos (by rw [mem_N4]; omega), ind_pos (by rw [mem_N5]; omega),
          ind_neg (by rw [mem_N1]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Aset]; omega)]; norm_num
    · rw [ind_pos (by rw [mem_N4]; omega), ind_pos (by rw [mem_N5]; omega),
          ind_neg (by rw [mem_N1]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Aset]; omega)]; norm_num
  have hbound : (5 / 2 : ℝ) * (∑ x : State r, Q x) ≤
      1 * (∑ x ∈ N4 r, Q x) + (3 / 2 : ℝ) * (∑ x ∈ N5 r, Q x) +
      2 * (∑ x ∈ N1 r, Q x) + (1 / 2 : ℝ) * (∑ x ∈ N6 r, Q x) -
      (1 / 2 : ℝ) * (∑ x ∈ Aset r i, Q x) - (1 / 2 : ℝ) * (∑ x ∈ Aset r j, Q x) := by
    rw [sum_eq_sum_ind (N4 r), sum_eq_sum_ind (N5 r), sum_eq_sum_ind (N1 r),
        sum_eq_sum_ind (N6 r), sum_eq_sum_ind (Aset r i), sum_eq_sum_ind (Aset r j)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_right (hpt x) (hnn x); linarith
  have hN4 := hN (N4 r) (not_win_N4 r); have hN5 := hN (N5 r) (not_win_N5 r)
  have hN1 := hN (N1 r) (not_win_N1 r); have hN6 := hN (N6 r) (not_win_N6 r)
  rw [hsum] at hbound; linarith

private lemma no_pair_B {r : ℕ} (Q : State r → ℝ) (hnn : ∀ x, 0 ≤ Q x)
    (hsum : ∑ x : State r, Q x = 1)
    (hN : ∀ S, ¬ isWin r S → ∑ x ∈ S, Q x ≤ 5 / 8)
    {i j : Fin (2 * r)} (hij : i ≠ j)
    (hi : 5 / 8 < ∑ x ∈ Bset r i, Q x) (hj : 5 / 8 < ∑ x ∈ Bset r j, Q x) : False := by
  have hpt : ∀ x : State r,
      (5 / 2 : ℝ) ≤ (3 / 2 : ℝ) * ind (N5 r) x + 1 * ind (N2 r) x +
        1 * ind (N3 r) x + (3 / 2 : ℝ) * ind (N6 r) x -
        (1 / 2 : ℝ) * ind (Bset r i) x - (1 / 2 : ℝ) * ind (Bset r j) x := by
    intro x
    have hxlt := x.isLt; have hilt := i.isLt; have hjlt := j.isLt
    have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases h0 : x.val = 0
    · rw [ind_neg (by rw [mem_N5]; omega), ind_pos (by rw [mem_N2]; omega),
          ind_neg (by rw [mem_N3]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Bset]; omega), ind_neg (by rw [mem_Bset]; omega)]; norm_num
    by_cases h1 : x.val = 1
    · rw [ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N2]; omega),
          ind_pos (by rw [mem_N3]; omega), ind_neg (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Bset]; omega), ind_neg (by rw [mem_Bset]; omega)]; norm_num
    by_cases h2 : x.val = 2
    · rw [ind_pos (by rw [mem_N5]; omega), ind_pos (by rw [mem_N2]; omega),
          ind_pos (by rw [mem_N3]; omega), ind_neg (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Bset]; omega), ind_pos (by rw [mem_Bset]; omega)]; norm_num
    by_cases hz : x.val = 2 * r + 3
    · rw [ind_neg (by rw [mem_N5]; omega), ind_pos (by rw [mem_N2]; omega),
          ind_pos (by rw [mem_N3]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Bset]; omega), ind_pos (by rw [mem_Bset]; omega)]; norm_num
    by_cases hxi : x.val = 3 + i.val
    · rw [ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N2]; omega),
          ind_neg (by rw [mem_N3]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_pos (by rw [mem_Bset]; omega), ind_neg (by rw [mem_Bset]; omega)]; norm_num
    by_cases hxj : x.val = 3 + j.val
    · rw [ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N2]; omega),
          ind_neg (by rw [mem_N3]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Bset]; omega), ind_pos (by rw [mem_Bset]; omega)]; norm_num
    · rw [ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N2]; omega),
          ind_neg (by rw [mem_N3]; omega), ind_pos (by rw [mem_N6]; omega),
          ind_neg (by rw [mem_Bset]; omega), ind_neg (by rw [mem_Bset]; omega)]; norm_num
  have hbound : (5 / 2 : ℝ) * (∑ x : State r, Q x) ≤
      (3 / 2 : ℝ) * (∑ x ∈ N5 r, Q x) + 1 * (∑ x ∈ N2 r, Q x) +
      1 * (∑ x ∈ N3 r, Q x) + (3 / 2 : ℝ) * (∑ x ∈ N6 r, Q x) -
      (1 / 2 : ℝ) * (∑ x ∈ Bset r i, Q x) - (1 / 2 : ℝ) * (∑ x ∈ Bset r j, Q x) := by
    rw [sum_eq_sum_ind (N5 r), sum_eq_sum_ind (N2 r), sum_eq_sum_ind (N3 r),
        sum_eq_sum_ind (N6 r), sum_eq_sum_ind (Bset r i), sum_eq_sum_ind (Bset r j)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_right (hpt x) (hnn x); linarith
  have hN5 := hN (N5 r) (not_win_N5 r); have hN2 := hN (N2 r) (not_win_N2 r)
  have hN3 := hN (N3 r) (not_win_N3 r); have hN6 := hN (N6 r) (not_win_N6 r)
  rw [hsum] at hbound; linarith

private lemma no_pair_AB {r : ℕ} (Q : State r → ℝ) (hnn : ∀ x, 0 ≤ Q x)
    (hsum : ∑ x : State r, Q x = 1)
    (hN : ∀ S, ¬ isWin r S → ∑ x ∈ S, Q x ≤ 5 / 8)
    (i j : Fin (2 * r))
    (hi : 5 / 8 < ∑ x ∈ Aset r i, Q x) (hj : 5 / 8 < ∑ x ∈ Bset r j, Q x) : False := by
  by_cases hij : i = j
  · subst hij
    have hpt : ∀ x : State r,
        ind (Aset r i) x + ind (Bset r i) x ≤ ind (N5 r) x + ind (N6 r) x := by
      intro x
      have hxlt := x.isLt; have hilt := i.isLt
      by_cases h0 : x.val = 0
      · rw [ind_pos (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Bset]; omega),
            ind_neg (by rw [mem_N5]; omega), ind_pos (by rw [mem_N6]; omega)]; norm_num
      by_cases h1 : x.val = 1
      · rw [ind_pos (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Bset]; omega),
            ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N6]; omega)]
      by_cases h2 : x.val = 2
      · rw [ind_neg (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Bset]; omega),
            ind_pos (by rw [mem_N5]; omega), ind_neg (by rw [mem_N6]; omega)]; norm_num
      by_cases hz : x.val = 2 * r + 3
      · rw [ind_neg (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Bset]; omega),
            ind_neg (by rw [mem_N5]; omega), ind_pos (by rw [mem_N6]; omega)]
      by_cases hxi : x.val = 3 + i.val
      · rw [ind_pos (by rw [mem_Aset]; omega), ind_pos (by rw [mem_Bset]; omega),
            ind_pos (by rw [mem_N5]; omega), ind_pos (by rw [mem_N6]; omega)]
      · rw [ind_neg (by rw [mem_Aset]; omega), ind_neg (by rw [mem_Bset]; omega),
            ind_pos (by rw [mem_N5]; omega), ind_pos (by rw [mem_N6]; omega)]; norm_num
    have hbound : (∑ x ∈ Aset r i, Q x) + (∑ x ∈ Bset r i, Q x) ≤
        (∑ x ∈ N5 r, Q x) + (∑ x ∈ N6 r, Q x) := by
      rw [sum_eq_sum_ind (Aset r i), sum_eq_sum_ind (Bset r i),
          sum_eq_sum_ind (N5 r), sum_eq_sum_ind (N6 r)]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_right (hpt x) (hnn x); linarith
    have hN5 := hN (N5 r) (not_win_N5 r); have hN6 := hN (N6 r) (not_win_N6 r)
    linarith
  · have hpt : ∀ x : State r, ind (Aset r i) x + ind (Bset r j) x ≤ 1 := by
      intro x
      have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
      by_cases ha : x ∈ Aset r i
      · rw [ind_pos ha, ind_neg (by intro hb; rw [mem_Aset] at ha; rw [mem_Bset] at hb; omega)]; norm_num
      · rw [ind_neg ha]; unfold ind; split_ifs <;> norm_num
    have hbound : (∑ x ∈ Aset r i, Q x) + (∑ x ∈ Bset r j, Q x) ≤ ∑ x : State r, Q x := by
      rw [sum_eq_sum_ind (Aset r i), sum_eq_sum_ind (Bset r j)]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_right (hpt x) (hnn x); linarith
    rw [hsum] at hbound; linarith

/-- Theorem 1 (Lower bound): every representation of `v_{2r}` at `α = 5/8` uses at least `4 * r` priors. -/
theorem k_at_five_eighths_ge (r : ℕ) (P : Finset (State r → ℝ))
    (hrep : Represents r (5 / 8) P) : 4 * r ≤ P.card := by
  classical
  have hA : ∀ i : Fin (2 * r), ∃ Q ∈ P, 5 / 8 < ∑ x ∈ Aset r i, Q x :=
    fun i => hrep.2 (Aset r i) (Or.inr (Or.inl ⟨i, Finset.Subset.refl _⟩))
  have hB : ∀ i : Fin (2 * r), ∃ Q ∈ P, 5 / 8 < ∑ x ∈ Bset r i, Q x :=
    fun i => hrep.2 (Bset r i) (Or.inr (Or.inr ⟨i, Finset.Subset.refl _⟩))
  let f : Fin (2 * r) ⊕ Fin (2 * r) → P := fun s =>
    match s with
    | Sum.inl i => ⟨Classical.choose (hA i), (Classical.choose_spec (hA i)).1⟩
    | Sum.inr i => ⟨Classical.choose (hB i), (Classical.choose_spec (hB i)).1⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        by_contra hne
        have hij : i ≠ j := fun e => hne (congrArg Sum.inl e)
        have hQeq : Classical.choose (hA i) = Classical.choose (hA j) := congrArg Subtype.val hab
        have hspec := hrep.1 _ (Classical.choose_spec (hA i)).1
        have h2 := (Classical.choose_spec (hA j)).2; rw [← hQeq] at h2
        exact no_pair_A _ hspec.1 hspec.2.1 hspec.2.2 hij (Classical.choose_spec (hA i)).2 h2
      | inr j =>
        have hQeq : Classical.choose (hA i) = Classical.choose (hB j) := congrArg Subtype.val hab
        have hspec := hrep.1 _ (Classical.choose_spec (hA i)).1
        have h2 := (Classical.choose_spec (hB j)).2; rw [← hQeq] at h2
        exact False.elim (no_pair_AB _ hspec.1 hspec.2.1 hspec.2.2 i j (Classical.choose_spec (hA i)).2 h2)
    | inr i =>
      cases b with
      | inl j =>
        have hQeq : Classical.choose (hB i) = Classical.choose (hA j) := congrArg Subtype.val hab
        have hspec := hrep.1 _ (Classical.choose_spec (hA j)).1
        have h2 := (Classical.choose_spec (hB i)).2; rw [hQeq] at h2
        exact False.elim (no_pair_AB _ hspec.1 hspec.2.1 hspec.2.2 j i (Classical.choose_spec (hA j)).2 h2)
      | inr j =>
        by_contra hne
        have hij : i ≠ j := fun e => hne (congrArg Sum.inr e)
        have hQeq : Classical.choose (hB i) = Classical.choose (hB j) := congrArg Subtype.val hab
        have hspec := hrep.1 _ (Classical.choose_spec (hB i)).1
        have h2 := (Classical.choose_spec (hB j)).2; rw [← hQeq] at h2
        exact no_pair_B _ hspec.1 hspec.2.1 hspec.2.2 hij (Classical.choose_spec (hB i)).2 h2
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Generic 5-point prior supported on `{0, 1, 2, sx i, z}`. -/
private def mkPrior5 (r : ℕ) (w0 w1 w2 wi wz : ℝ) (i : Fin (2 * r)) (x : State r) : ℝ :=
  if x.val = 0 then w0
  else if x.val = 1 then w1
  else if x.val = 2 then w2
  else if x.val = 3 + i.val then wi
  else if x.val = 2 * r + 3 then wz
  else 0

private lemma sum_mkPrior5_eq (r : ℕ) (w0 w1 w2 wi wz : ℝ) (i : Fin (2 * r))
    (S : Finset (State r)) :
    ∑ x ∈ S, mkPrior5 r w0 w1 w2 wi wz i x =
      (if s0 r ∈ S then w0 else 0) + (if s1 r ∈ S then w1 else 0) +
      (if s2 r ∈ S then w2 else 0) + (if sx r i ∈ S then wi else 0) +
      (if sz r ∈ S then wz else 0) := by
  have hilt := i.isLt
  have hsum_all : ∀ (g : State r → ℝ),
      (∀ x, x ∉ ({s0 r, s1 r, s2 r, sx r i, sz r} : Finset (State r)) → g x = 0) →
      ∑ x ∈ S, g x =
        (if s0 r ∈ S then g (s0 r) else 0) + (if s1 r ∈ S then g (s1 r) else 0) +
        (if s2 r ∈ S then g (s2 r) else 0) + (if sx r i ∈ S then g (sx r i) else 0) +
        (if sz r ∈ S then g (sz r) else 0) := by
    intro g hg
    let T : Finset (State r) := {s0 r, s1 r, s2 r, sx r i, sz r}
    have hST : ∑ x ∈ S, g x = ∑ x ∈ S ∩ T, g x := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      intro x hx hnot; exact hg x fun hT => hnot (Finset.mem_inter.mpr ⟨hx, hT⟩)
    rw [hST, show S ∩ T = T.filter (· ∈ S) by ext x; simp [and_comm], Finset.sum_filter]
    have h01 : s0 r ≠ s1 r := fun e => by have := congrArg Fin.val e; simp [s0, s1] at this
    have h02 : s0 r ≠ s2 r := fun e => by have := congrArg Fin.val e; simp [s0, s2] at this
    have h0i : s0 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s0, sx] at this; omega
    have h0z : s0 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s0, sz] at this
    have h12 : s1 r ≠ s2 r := fun e => by have := congrArg Fin.val e; simp [s1, s2] at this
    have h1i : s1 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s1, sx] at this; omega
    have h1z : s1 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s1, sz] at this
    have h2i : s2 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s2, sx] at this; omega
    have h2z : s2 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s2, sz] at this
    have hiz : sx r i ≠ sz r := fun e => by have := congrArg Fin.val e; simp [sx, sz] at this; omega
    change ∑ x ∈ ({s0 r, s1 r, s2 r, sx r i, sz r} : Finset (State r)), (if x ∈ S then g x else 0) = _
    rw [Finset.sum_insert (by simp [h01, h02, h0i, h0z]),
        Finset.sum_insert (by simp [h12, h1i, h1z]),
        Finset.sum_insert (by simp [h2i, h2z]),
        Finset.sum_insert (by simp [hiz]), Finset.sum_singleton]; ring
  rw [hsum_all]
  · have e0 : mkPrior5 r w0 w1 w2 wi wz i (s0 r) = w0 := by unfold mkPrior5; simp [s0]
    have e1 : mkPrior5 r w0 w1 w2 wi wz i (s1 r) = w1 := by unfold mkPrior5; simp [s1]
    have e2 : mkPrior5 r w0 w1 w2 wi wz i (s2 r) = w2 := by unfold mkPrior5; simp [s2]
    have ei : mkPrior5 r w0 w1 w2 wi wz i (sx r i) = wi := by
      unfold mkPrior5
      rw [ite_eq_right (by simp [sx]), ite_eq_right (by simp [sx]; omega),
          ite_eq_right (by simp [sx]; omega), ite_eq_left (by simp [sx])]
    have ez : mkPrior5 r w0 w1 w2 wi wz i (sz r) = wz := by
      unfold mkPrior5
      rw [ite_eq_right (by simp [sz]), ite_eq_right (by simp [sz]),
          ite_eq_right (by simp [sz]), ite_eq_right (by simp [sz]; omega),
          ite_eq_left (by simp [sz])]
    rw [e0, e1, e2, ei, ez]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s1, s2, sx, sz, not_or] at hx
    unfold mkPrior5
    rw [ite_eq_right hx.1, ite_eq_right hx.2.1, ite_eq_right hx.2.2.1,
        ite_eq_right hx.2.2.2.1, ite_eq_right hx.2.2.2.2]

private lemma sum_mkPrior5_univ (r : ℕ) (w0 w1 w2 wi wz : ℝ) (i : Fin (2 * r)) :
    ∑ x : State r, mkPrior5 r w0 w1 w2 wi wz i x = w0 + w1 + w2 + wi + wz := by
  rw [sum_mkPrior5_eq]; simp

private lemma mkPrior5_nonneg (r : ℕ) {w0 w1 w2 wi wz : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hi : 0 ≤ wi) (hz : 0 ≤ wz)
    (i : Fin (2 * r)) (x : State r) : 0 ≤ mkPrior5 r w0 w1 w2 wi wz i x := by
  unfold mkPrior5; split_ifs <;> linarith

private lemma mkPrior5_null_le (r : ℕ) {w0 w1 w2 wi wz α : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hi : 0 ≤ wi) (hz : 0 ≤ wz)
    (hN1 : w0 + w1 + wz ≤ α) (hN2 : w0 + w2 + wz ≤ α) (hN3 : w1 + w2 + wz ≤ α)
    (hN4 : w0 + w2 + wi ≤ α) (hN5 : w1 + w2 + wi ≤ α)
    (hN6 : w0 + wi + wz ≤ α) (hN7 : w1 + wi + wz ≤ α)
    (i : Fin (2 * r)) {S : Finset (State r)} (hS : ¬ isWin r S) :
    ∑ x ∈ S, mkPrior5 r w0 w1 w2 wi wz i x ≤ α := by
  have hilt := i.isLt
  have hmono : ∀ {T : Finset (State r)}, S ⊆ T →
      ∑ x ∈ S, mkPrior5 r w0 w1 w2 wi wz i x ≤ ∑ x ∈ T, mkPrior5 r w0 w1 w2 wi wz i x :=
    fun hST => Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ => mkPrior5_nonneg r h0 h1 h2 hi hz i x
  rcases null_subset_N hS with h | h | h | h | h | h | h
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_left (by rw [mem_N1]; simp [s0]; try omega), ite_eq_left (by rw [mem_N1]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N1]; simp [s2]; try omega), ite_eq_right (by rw [mem_N1]; simp [sx]; try omega),
        ite_eq_left (by rw [mem_N1]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_left (by rw [mem_N2]; simp [s0]; try omega), ite_eq_right (by rw [mem_N2]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N2]; simp [s2]; try omega), ite_eq_right (by rw [mem_N2]; simp [sx]; omega),
        ite_eq_left (by rw [mem_N2]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_right (by rw [mem_N3]; simp [s0]; try omega), ite_eq_left (by rw [mem_N3]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N3]; simp [s2]; try omega), ite_eq_right (by rw [mem_N3]; simp [sx]; omega),
        ite_eq_left (by rw [mem_N3]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_left (by rw [mem_N4]; simp [s0]; try omega), ite_eq_right (by rw [mem_N4]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N4]; simp [s2]; try omega), ite_eq_left (by rw [mem_N4]; simp [sx]; omega),
        ite_eq_right (by rw [mem_N4]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_right (by rw [mem_N5]; simp [s0]; try omega), ite_eq_left (by rw [mem_N5]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N5]; simp [s2]; try omega), ite_eq_left (by rw [mem_N5]; simp [sx]; omega),
        ite_eq_right (by rw [mem_N5]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_left (by rw [mem_N6]; simp [s0]; try omega), ite_eq_right (by rw [mem_N6]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N6]; simp [s2]; try omega), ite_eq_left (by rw [mem_N6]; simp [sx]; try omega),
        ite_eq_left (by rw [mem_N6]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior5_eq]
    rw [ite_eq_right (by rw [mem_N7]; simp [s0]; try omega), ite_eq_left (by rw [mem_N7]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N7]; simp [s2]; try omega), ite_eq_left (by rw [mem_N7]; simp [sx]; try omega),
        ite_eq_left (by rw [mem_N7]; simp [sz]; try omega)]; linarith

/-- Theorem 2 (Upper bound at `α = 5/8`): for every `r ≥ 1`, `4 * r` explicit priors represent `v_{2r}` at `5/8`. -/
theorem k_at_five_eighths_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ P : Finset (State r → ℝ), P.card ≤ 4 * r ∧ Represents r (5 / 8) P := by
  classical
  let QA : Fin (2 * r) → (State r → ℝ) := fun i => mkPrior5 r (4/16) (4/16) (3/16) (3/16) (2/16) i
  let QB : Fin (2 * r) → (State r → ℝ) := fun i => mkPrior5 r (1/8) (1/8) (2/8) (2/8) (2/8) i
  let PA : Finset (State r → ℝ) := Finset.univ.image QA
  let PB : Finset (State r → ℝ) := Finset.univ.image QB
  refine ⟨PA ∪ PB, ?_, ?_, ?_⟩
  · calc (PA ∪ PB).card ≤ PA.card + PB.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (2 * r))).card + (Finset.univ : Finset (Fin (2 * r))).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 4 * r := by simp; omega
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      exact ⟨fun x => mkPrior5_nonneg r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i x,
        by rw [sum_mkPrior5_univ]; norm_num,
        fun S hS => mkPrior5_null_le r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i hS⟩
    · rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      exact ⟨fun x => mkPrior5_nonneg r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i x,
        by rw [sum_mkPrior5_univ]; norm_num,
        fun S hS => mkPrior5_null_le r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i hS⟩
  · intro S hS
    have hwin_mono : ∀ {T : Finset (State r)} {Q : State r → ℝ},
        T ⊆ S → (∀ x, 0 ≤ Q x) → (5 / 8 : ℝ) < ∑ x ∈ T, Q x → (5 / 8 : ℝ) < ∑ x ∈ S, Q x :=
      fun hTS hnn hgt => lt_of_lt_of_le hgt (Finset.sum_le_sum_of_subset_of_nonneg hTS fun x _ _ => hnn x)
    rcases hS with hA0 | ⟨i, hAi⟩ | ⟨i, hBi⟩
    · let i0 : Fin (2 * r) := ⟨0, by omega⟩
      refine ⟨QA i0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hA0 (fun x => mkPrior5_nonneg r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i0 x)
      rw [sum_mkPrior5_eq]
      rw [ite_eq_left (by rw [mem_A0]; simp [s0]), ite_eq_left (by rw [mem_A0]; simp [s1]),
          ite_eq_left (by rw [mem_A0]; simp [s2]), ite_eq_right (by rw [mem_A0]; simp [sx]; omega),
          ite_eq_right (by rw [mem_A0]; simp [sz])]; norm_num
    · have hilt := i.isLt
      refine ⟨QA i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hAi (fun x => mkPrior5_nonneg r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i x)
      rw [sum_mkPrior5_eq]
      rw [ite_eq_left (by rw [mem_Aset]; simp [s0]), ite_eq_left (by rw [mem_Aset]; simp [s1]),
          ite_eq_right (by rw [mem_Aset]; simp [s2]; omega), ite_eq_left (by rw [mem_Aset]; simp [sx]),
          ite_eq_right (by rw [mem_Aset]; simp [sz]; omega)]; norm_num
    · have hilt := i.isLt
      refine ⟨QB i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hBi (fun x => mkPrior5_nonneg r (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i x)
      rw [sum_mkPrior5_eq]
      rw [ite_eq_right (by rw [mem_Bset]; simp [s0]; omega), ite_eq_right (by rw [mem_Bset]; simp [s1]; omega),
          ite_eq_left (by rw [mem_Bset]; simp [s2]), ite_eq_left (by rw [mem_Bset]; simp [sx]),
          ite_eq_left (by rw [mem_Bset]; simp [sz])]; norm_num

/-- Generic 6-point prior supported on `{0, 1, 2, sx i, sx j, z}` with `i ≠ j`. -/
private def mkPrior6 (r : ℕ) (w0 w1 w2 wi wj wz : ℝ) (i j : Fin (2 * r)) (x : State r) : ℝ :=
  if x.val = 0 then w0
  else if x.val = 1 then w1
  else if x.val = 2 then w2
  else if x.val = 3 + i.val then wi
  else if x.val = 3 + j.val then wj
  else if x.val = 2 * r + 3 then wz
  else 0

private lemma sum_mkPrior6_eq (r : ℕ) (w0 w1 w2 wi wj wz : ℝ) {i j : Fin (2 * r)} (hij : i ≠ j)
    (S : Finset (State r)) :
    ∑ x ∈ S, mkPrior6 r w0 w1 w2 wi wj wz i j x =
      (if s0 r ∈ S then w0 else 0) + (if s1 r ∈ S then w1 else 0) +
      (if s2 r ∈ S then w2 else 0) + (if sx r i ∈ S then wi else 0) +
      (if sx r j ∈ S then wj else 0) + (if sz r ∈ S then wz else 0) := by
  have hilt := i.isLt; have hjlt := j.isLt
  have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hsum_all : ∀ (g : State r → ℝ),
      (∀ x, x ∉ ({s0 r, s1 r, s2 r, sx r i, sx r j, sz r} : Finset (State r)) → g x = 0) →
      ∑ x ∈ S, g x =
        (if s0 r ∈ S then g (s0 r) else 0) + (if s1 r ∈ S then g (s1 r) else 0) +
        (if s2 r ∈ S then g (s2 r) else 0) + (if sx r i ∈ S then g (sx r i) else 0) +
        (if sx r j ∈ S then g (sx r j) else 0) + (if sz r ∈ S then g (sz r) else 0) := by
    intro g hg
    let T : Finset (State r) := {s0 r, s1 r, s2 r, sx r i, sx r j, sz r}
    have hST : ∑ x ∈ S, g x = ∑ x ∈ S ∩ T, g x := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      intro x hx hnot; exact hg x fun hT => hnot (Finset.mem_inter.mpr ⟨hx, hT⟩)
    rw [hST, show S ∩ T = T.filter (· ∈ S) by ext x; simp [and_comm], Finset.sum_filter]
    have h01 : s0 r ≠ s1 r := fun e => by have := congrArg Fin.val e; simp [s0, s1] at this
    have h02 : s0 r ≠ s2 r := fun e => by have := congrArg Fin.val e; simp [s0, s2] at this
    have h0i : s0 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s0, sx] at this; omega
    have h0j : s0 r ≠ sx r j := fun e => by have := congrArg Fin.val e; simp [s0, sx] at this; omega
    have h0z : s0 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s0, sz] at this
    have h12 : s1 r ≠ s2 r := fun e => by have := congrArg Fin.val e; simp [s1, s2] at this
    have h1i : s1 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s1, sx] at this; omega
    have h1j : s1 r ≠ sx r j := fun e => by have := congrArg Fin.val e; simp [s1, sx] at this; omega
    have h1z : s1 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s1, sz] at this
    have h2i : s2 r ≠ sx r i := fun e => by have := congrArg Fin.val e; simp [s2, sx] at this; omega
    have h2j : s2 r ≠ sx r j := fun e => by have := congrArg Fin.val e; simp [s2, sx] at this; omega
    have h2z : s2 r ≠ sz r := fun e => by have := congrArg Fin.val e; simp [s2, sz] at this
    have hixj : sx r i ≠ sx r j := fun e => hij (sx_inj e)
    have hiz : sx r i ≠ sz r := fun e => by have := congrArg Fin.val e; simp [sx, sz] at this; omega
    have hjz : sx r j ≠ sz r := fun e => by have := congrArg Fin.val e; simp [sx, sz] at this; omega
    change ∑ x ∈ ({s0 r, s1 r, s2 r, sx r i, sx r j, sz r} : Finset (State r)), (if x ∈ S then g x else 0) = _
    rw [Finset.sum_insert (by simp [h01, h02, h0i, h0j, h0z]),
        Finset.sum_insert (by simp [h12, h1i, h1j, h1z]),
        Finset.sum_insert (by simp [h2i, h2j, h2z]),
        Finset.sum_insert (by simp [hixj, hiz]),
        Finset.sum_insert (by simp [hjz]), Finset.sum_singleton]; ring
  rw [hsum_all]
  · have e0 : mkPrior6 r w0 w1 w2 wi wj wz i j (s0 r) = w0 := by unfold mkPrior6; simp [s0]
    have e1 : mkPrior6 r w0 w1 w2 wi wj wz i j (s1 r) = w1 := by unfold mkPrior6; simp [s1]
    have e2 : mkPrior6 r w0 w1 w2 wi wj wz i j (s2 r) = w2 := by unfold mkPrior6; simp [s2]
    have ei : mkPrior6 r w0 w1 w2 wi wj wz i j (sx r i) = wi := by
      unfold mkPrior6
      rw [ite_eq_right (by simp [sx]), ite_eq_right (by simp [sx]; omega),
          ite_eq_right (by simp [sx]; omega), ite_eq_left (by simp [sx])]
    have ej : mkPrior6 r w0 w1 w2 wi wj wz i j (sx r j) = wj := by
      unfold mkPrior6
      rw [ite_eq_right (by simp [sx]), ite_eq_right (by simp [sx]; omega),
          ite_eq_right (by simp [sx]; omega), ite_eq_right (by simp [sx]; omega),
          ite_eq_left (by simp [sx])]
    have ez : mkPrior6 r w0 w1 w2 wi wj wz i j (sz r) = wz := by
      unfold mkPrior6
      rw [ite_eq_right (by simp [sz]), ite_eq_right (by simp [sz]),
          ite_eq_right (by simp [sz]), ite_eq_right (by simp [sz]; omega),
          ite_eq_right (by simp [sz]; omega), ite_eq_left (by simp [sz])]
    rw [e0, e1, e2, ei, ej, ez]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s0, s1, s2, sx, sz, not_or] at hx
    unfold mkPrior6
    rw [ite_eq_right hx.1, ite_eq_right hx.2.1, ite_eq_right hx.2.2.1,
        ite_eq_right hx.2.2.2.1, ite_eq_right hx.2.2.2.2.1, ite_eq_right hx.2.2.2.2.2]

private lemma sum_mkPrior6_univ (r : ℕ) (w0 w1 w2 wi wj wz : ℝ) {i j : Fin (2 * r)} (hij : i ≠ j) :
    ∑ x : State r, mkPrior6 r w0 w1 w2 wi wj wz i j x = w0 + w1 + w2 + wi + wj + wz := by
  rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]; simp

private lemma mkPrior6_nonneg (r : ℕ) {w0 w1 w2 wi wj wz : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hi : 0 ≤ wi) (hj : 0 ≤ wj) (hz : 0 ≤ wz)
    (i j : Fin (2 * r)) (x : State r) : 0 ≤ mkPrior6 r w0 w1 w2 wi wj wz i j x := by
  unfold mkPrior6; split_ifs <;> linarith

private lemma mkPrior6_null_le (r : ℕ) {w0 w1 w2 wi wj wz α : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hi : 0 ≤ wi) (hj : 0 ≤ wj) (hz : 0 ≤ wz)
    (hN1 : w0 + w1 + wz ≤ α) (hN2 : w0 + w2 + wz ≤ α) (hN3 : w1 + w2 + wz ≤ α)
    (hN4 : w0 + w2 + wi + wj ≤ α) (hN5 : w1 + w2 + wi + wj ≤ α)
    (hN6 : w0 + wi + wj + wz ≤ α) (hN7 : w1 + wi + wj + wz ≤ α)
    {i j : Fin (2 * r)} (hij : i ≠ j) {S : Finset (State r)} (hS : ¬ isWin r S) :
    ∑ x ∈ S, mkPrior6 r w0 w1 w2 wi wj wz i j x ≤ α := by
  have hilt := i.isLt; have hjlt := j.isLt
  have hmono : ∀ {T : Finset (State r)}, S ⊆ T →
      ∑ x ∈ S, mkPrior6 r w0 w1 w2 wi wj wz i j x ≤ ∑ x ∈ T, mkPrior6 r w0 w1 w2 wi wj wz i j x :=
    fun hST => Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ => mkPrior6_nonneg r h0 h1 h2 hi hj hz i j x
  rcases null_subset_N hS with h | h | h | h | h | h | h
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_left (by rw [mem_N1]; simp [s0]; try omega), ite_eq_left (by rw [mem_N1]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N1]; simp [s2]; try omega), ite_eq_right (by rw [mem_N1]; simp [sx]; try omega),
        ite_eq_right (by rw [mem_N1]; simp [sx]; omega), ite_eq_left (by rw [mem_N1]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_left (by rw [mem_N2]; simp [s0]; try omega), ite_eq_right (by rw [mem_N2]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N2]; simp [s2]; try omega), ite_eq_right (by rw [mem_N2]; simp [sx]; omega),
        ite_eq_right (by rw [mem_N2]; simp [sx]; omega), ite_eq_left (by rw [mem_N2]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_right (by rw [mem_N3]; simp [s0]; try omega), ite_eq_left (by rw [mem_N3]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N3]; simp [s2]; try omega), ite_eq_right (by rw [mem_N3]; simp [sx]; omega),
        ite_eq_right (by rw [mem_N3]; simp [sx]; omega), ite_eq_left (by rw [mem_N3]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_left (by rw [mem_N4]; simp [s0]; try omega), ite_eq_right (by rw [mem_N4]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N4]; simp [s2]; try omega), ite_eq_left (by rw [mem_N4]; simp [sx]; omega),
        ite_eq_left (by rw [mem_N4]; simp [sx]; try omega), ite_eq_right (by rw [mem_N4]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_right (by rw [mem_N5]; simp [s0]; try omega), ite_eq_left (by rw [mem_N5]; simp [s1]; try omega),
        ite_eq_left (by rw [mem_N5]; simp [s2]; try omega), ite_eq_left (by rw [mem_N5]; simp [sx]; omega),
        ite_eq_left (by rw [mem_N5]; simp [sx]; try omega), ite_eq_right (by rw [mem_N5]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_left (by rw [mem_N6]; simp [s0]; try omega), ite_eq_right (by rw [mem_N6]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N6]; simp [s2]; try omega), ite_eq_left (by rw [mem_N6]; simp [sx]; try omega),
        ite_eq_left (by rw [mem_N6]; simp [sx]; omega), ite_eq_left (by rw [mem_N6]; simp [sz]; try omega)]; linarith
  · refine le_trans (hmono h) ?_; rw [sum_mkPrior6_eq r _ _ _ _ _ _ hij]
    rw [ite_eq_right (by rw [mem_N7]; simp [s0]; try omega), ite_eq_left (by rw [mem_N7]; simp [s1]; try omega),
        ite_eq_right (by rw [mem_N7]; simp [s2]; try omega), ite_eq_left (by rw [mem_N7]; simp [sx]; try omega),
        ite_eq_left (by rw [mem_N7]; simp [sx]; omega), ite_eq_left (by rw [mem_N7]; simp [sz]; try omega)]; linarith

/-- Theorem 3 (Upper bound just above `5/8`): for every `r ≥ 1` and every real `0 < δ < 1/16`,
    `2 * r` explicit priors represent `v_{2r}` at `α = 5/8 + δ`. -/
theorem k_after_five_eighths_le {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) :
    ∃ P : Finset (State r → ℝ), P.card ≤ 2 * r ∧ Represents r (5 / 8 + δ) P := by
  classical
  let idx1 : Fin r → Fin (2 * r) := fun s => ⟨2 * s.val, by omega⟩
  let idx2 : Fin r → Fin (2 * r) := fun s => ⟨2 * s.val + 1, by omega⟩
  have hne : ∀ s : Fin r, idx1 s ≠ idx2 s := fun s e => by
    have := congrArg Fin.val e; simp [idx1, idx2] at this
  let PAf : Fin r → (State r → ℝ) := fun s =>
    mkPrior6 r (1/4 + δ) (1/4 + δ) (1/8) (1/8) (1/8) (1/8 - 2 * δ) (idx1 s) (idx2 s)
  let PBf : Fin r → (State r → ℝ) := fun s =>
    mkPrior6 r (1/8 - δ) (1/8 - δ) (1/4 + δ) (1/8) (1/8) (1/4 + δ) (idx1 s) (idx2 s)
  let PA : Finset (State r → ℝ) := Finset.univ.image PAf
  let PB : Finset (State r → ℝ) := Finset.univ.image PBf
  refine ⟨PA ∪ PB, ?_, ?_, ?_⟩
  · calc (PA ∪ PB).card ≤ PA.card + PB.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin r)).card + (Finset.univ : Finset (Fin r)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r := by simp; omega
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨s, _, rfl⟩
      exact ⟨fun x => mkPrior6_nonneg r (by linarith) (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by linarith) _ _ x,
        by rw [sum_mkPrior6_univ r _ _ _ _ _ _ (hne s)]; ring,
        fun S hS => mkPrior6_null_le r (by linarith) (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (hne s) hS⟩
    · rcases Finset.mem_image.mp hB with ⟨s, _, rfl⟩
      exact ⟨fun x => mkPrior6_nonneg r (by linarith) (by linarith) (by linarith) (by norm_num)
          (by norm_num) (by linarith) _ _ x,
        by rw [sum_mkPrior6_univ r _ _ _ _ _ _ (hne s)]; ring,
        fun S hS => mkPrior6_null_le r (by linarith) (by linarith) (by linarith) (by norm_num)
          (by norm_num) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (hne s) hS⟩
  · intro S hS
    have hwin_mono : ∀ {T : Finset (State r)} {Q : State r → ℝ},
        T ⊆ S → (∀ x, 0 ≤ Q x) → (5 / 8 + δ) < ∑ x ∈ T, Q x → (5 / 8 + δ) < ∑ x ∈ S, Q x :=
      fun hTS hnn hgt => lt_of_lt_of_le hgt (Finset.sum_le_sum_of_subset_of_nonneg hTS fun x _ _ => hnn x)
    rcases hS with hA0 | ⟨i, hAi⟩ | ⟨i, hBi⟩
    · let s0r : Fin r := ⟨0, by omega⟩
      refine ⟨PAf s0r, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hA0 (fun x => mkPrior6_nonneg r (by linarith) (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) _ _ x)
      rw [sum_mkPrior6_eq r _ _ _ _ _ _ (hne s0r)]
      rw [ite_eq_left (by rw [mem_A0]; simp [s0]), ite_eq_left (by rw [mem_A0]; simp [s1]),
          ite_eq_left (by rw [mem_A0]; simp [s2]), ite_eq_right (by rw [mem_A0]; simp [sx, idx1, s0r]),
          ite_eq_right (by rw [mem_A0]; simp [sx, idx2, s0r]),
          ite_eq_right (by rw [mem_A0]; simp [sz])]; linarith
    · have hilt := i.isLt
      let s : Fin r := ⟨i.val / 2, by omega⟩
      refine ⟨PAf s, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hAi (fun x => mkPrior6_nonneg r (by linarith) (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) _ _ x)
      rw [sum_mkPrior6_eq r _ _ _ _ _ _ (hne s)]
      by_cases hev : i.val % 2 = 0
      · rw [ite_eq_left (by rw [mem_Aset]; simp [s0]), ite_eq_left (by rw [mem_Aset]; simp [s1]),
            ite_eq_right (by rw [mem_Aset]; simp [s2]; omega),
            ite_eq_left (by rw [mem_Aset]; simp [sx, idx1, s]; omega),
            ite_eq_right (by rw [mem_Aset]; simp [sx, idx2, s]; omega),
            ite_eq_right (by rw [mem_Aset]; simp [sz]; omega)]; linarith
      · rw [ite_eq_left (by rw [mem_Aset]; simp [s0]), ite_eq_left (by rw [mem_Aset]; simp [s1]),
            ite_eq_right (by rw [mem_Aset]; simp [s2]; omega),
            ite_eq_right (by rw [mem_Aset]; simp [sx, idx1, s]; omega),
            ite_eq_left (by rw [mem_Aset]; simp [sx, idx2, s]; omega),
            ite_eq_right (by rw [mem_Aset]; simp [sz]; omega)]; linarith
    · have hilt := i.isLt
      let s : Fin r := ⟨i.val / 2, by omega⟩
      refine ⟨PBf s, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      apply hwin_mono hBi (fun x => mkPrior6_nonneg r (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by linarith) _ _ x)
      rw [sum_mkPrior6_eq r _ _ _ _ _ _ (hne s)]
      by_cases hev : i.val % 2 = 0
      · rw [ite_eq_right (by rw [mem_Bset]; simp [s0]; omega),
            ite_eq_right (by rw [mem_Bset]; simp [s1]; omega),
            ite_eq_left (by rw [mem_Bset]; simp [s2]),
            ite_eq_left (by rw [mem_Bset]; simp [sx, idx1, s]; omega),
            ite_eq_right (by rw [mem_Bset]; simp [sx, idx2, s]; omega),
            ite_eq_left (by rw [mem_Bset]; simp [sz])]; linarith
      · rw [ite_eq_right (by rw [mem_Bset]; simp [s0]; omega),
            ite_eq_right (by rw [mem_Bset]; simp [s1]; omega),
            ite_eq_left (by rw [mem_Bset]; simp [s2]),
            ite_eq_right (by rw [mem_Bset]; simp [sx, idx1, s]; omega),
            ite_eq_left (by rw [mem_Bset]; simp [sx, idx2, s]; omega),
            ite_eq_left (by rw [mem_Bset]; simp [sz])]; linarith

/-- Main theorem (unbounded drop): for every `r ≥ 1` and every `0 < δ < 1/16`,
    `k(v_{2r}, 5/8) = 4*r` and `k(v_{2r}, 5/8 + δ) ≤ 2*r`, giving a drop of at least `2*r`. -/
theorem unbounded_drop {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) :
    (∀ P, Represents r (5 / 8) P → 4 * r ≤ P.card) ∧
    (∃ P1, P1.card ≤ 4 * r ∧ Represents r (5 / 8) P1) ∧
    (∃ P2, P2.card ≤ 2 * r ∧ Represents r (5 / 8 + δ) P2) :=
  ⟨k_at_five_eighths_ge r, k_at_five_eighths_le hr, k_after_five_eighths_le hr hδ0 hδ1⟩

/-- Concrete `r = 2` (`m = 8` states) counterexample to `drop ≤ 2`:
    `k(v_4, 5/8) = 8` and `k(v_4, 21/32) ≤ 4` (drop at least `4 > 2`). -/
theorem drop_ge_four_on_8_states :
    (∀ P, Represents 2 (5 / 8) P → 8 ≤ P.card) ∧
    (∃ P1, P1.card ≤ 8 ∧ Represents 2 (5 / 8) P1) ∧
    (∃ P2, P2.card ≤ 4 ∧ Represents 2 (21 / 32) P2) := by
  have h := unbounded_drop (r := 2) (by omega) (δ := 1 / 32) (by norm_num) (by norm_num)
  have heq : (5 / 8 + 1 / 32 : ℝ) = 21 / 32 := by norm_num
  rwa [heq] at h

end Assa2026Drop

#print axioms Assa2026Drop.k_at_five_eighths_ge
#print axioms Assa2026Drop.k_at_five_eighths_le
#print axioms Assa2026Drop.k_after_five_eighths_le
#print axioms Assa2026Drop.unbounded_drop
#print axioms Assa2026Drop.drop_ge_four_on_8_states
