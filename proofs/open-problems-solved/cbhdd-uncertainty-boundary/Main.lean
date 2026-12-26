import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

/-!
Christensen, Baumgartner, Hannemose, Dahl, Dahl, "Structural Limits of the Information-Theoretic
Uncertainty Decomposition", arXiv:2609.39591v2, Conjecture 1 (Infeasible boundary), pages 4-5:
"Let TU^D_max = max_{P in D} TU(P) denote the maximum TU value attainable by points in D. Then, for a
fixed total uncertainty TU < TU^D_max, only points in D can minimize the aleatoric uncertainty AU."

Below: the conjecture as printed fails for every N >= 2 and every C >= N + 2.
-/

open Finset Real

namespace Uncertainty

variable {N C : ℕ}

/-- `P = (p_1, ..., p_N)`: each row is a probability vector on `C` classes. -/
def IsConfig (P : Fin N → Fin C → ℝ) : Prop :=
  ∀ i, (∀ j, 0 ≤ P i j) ∧ ∑ j, P i j = 1

/-- Shannon entropy with natural logarithm, `0 log 0 = 0`. -/
noncomputable def H (p : Fin C → ℝ) : ℝ := ∑ j, negMulLog (p j)

/-- The mean prediction `q = (1/N) ∑ p_i`. -/
noncomputable def mean (P : Fin N → Fin C → ℝ) : Fin C → ℝ := fun j => (∑ i, P i j) / N

/-- Aleatoric uncertainty `AU = (1/N) ∑ H(p_i)`. -/
noncomputable def AU (P : Fin N → Fin C → ℝ) : ℝ := (∑ i, H (P i)) / N

/-- Total uncertainty `TU = H(q)`. -/
noncomputable def TU (P : Fin N → Fin C → ℝ) : ℝ := H (mean P)

open Classical in
/-- Definition 1, eq. (5): at most two entries lie strictly between 0 and 1. -/
def InD (P : Fin N → Fin C → ℝ) : Prop :=
  IsConfig P ∧ (univ.filter fun x : Fin N × Fin C => 0 < P x.1 x.2 ∧ P x.1 x.2 < 1).card ≤ 2

/-- `P` minimizes AU among all configurations with the same TU. -/
def Minimizes (P : Fin N → Fin C → ℝ) : Prop :=
  IsConfig P ∧ ∀ P' : Fin N → Fin C → ℝ, IsConfig P' → TU P' = TU P → AU P ≤ AU P'

/-- Conjecture 1 for given `N` and `C`. "TU is below the maximum of TU over D" is written as
"some point of D has a larger TU", which is the same thing. -/
def Conjecture1 (N C : ℕ) : Prop :=
  ∀ P : Fin N → Fin C → ℝ, Minimizes P → (∃ Q : Fin N → Fin C → ℝ, InD Q ∧ TU P < TU Q) → InD P

/-! ### The bound TU - AU ≤ log N, and equality for disjoint supports -/

lemma col_le (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    negMulLog ((∑ i, f i) / N) ≤ (∑ i, negMulLog (f i)) / N + (∑ i, f i) / N * log N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ i, f i * (-log ((∑ i, f i) / N)) ≤ negMulLog (f i) + f i * log N := by
    intro i
    rcases (hf i).eq_or_lt with h | h
    · simp [← h]
    · have hs : f i ≤ ∑ i, f i := single_le_sum (fun k _ => hf k) (mem_univ i)
      have hl : log (f i) ≤ log (∑ i, f i) := log_le_log h hs
      rw [log_div (h.trans_le hs).ne' hN'.ne', negMulLog]
      nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [← sum_mul, sum_add_distrib, ← sum_mul] at hsum
  have h2 := div_le_div_of_nonneg_right hsum hN'.le
  calc negMulLog ((∑ i, f i) / N) = (∑ i, f i) * (-log ((∑ i, f i) / N)) / N := by
        rw [negMulLog]; ring
    _ ≤ _ := h2
    _ = _ := by ring

lemma col_eq (hN : 0 < N) (f : Fin N → ℝ) (hd : ∀ i k, i ≠ k → f i = 0 ∨ f k = 0) :
    negMulLog ((∑ i, f i) / N) = (∑ i, negMulLog (f i)) / N + (∑ i, f i) / N * log N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h0 : ∀ k, k ≠ i → f k = 0 := fun k hk => (hd k i hk).resolve_right hi
    rw [sum_eq_single i (fun k _ hk => h0 k hk) (by simp),
      sum_eq_single i (fun k _ hk => by rw [h0 k hk, negMulLog_zero]) (by simp),
      negMulLog, negMulLog, log_div hi hN']
    ring
  · push Not at h
    simp [h]

lemma sum_mean (P : Fin N → Fin C → ℝ) (hN : 0 < N) (hP : IsConfig P) :
    ∑ j, (∑ i, P i j) / (N : ℝ) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← sum_div, sum_comm, sum_congr rfl fun i _ => (hP i).2]
  simp [hN']

lemma split_sum (P : Fin N → Fin C → ℝ) (hN : 0 < N) (hP : IsConfig P) :
    ∑ j, ((∑ i, negMulLog (P i j)) / N + (∑ i, P i j) / N * log N) = AU P + log N := by
  rw [sum_add_distrib, ← sum_mul, sum_mean P hN hP, one_mul, ← sum_div, sum_comm]
  rfl

/-- `TU - AU ≤ log N` for every configuration. -/
theorem TU_le (P : Fin N → Fin C → ℝ) (hN : 0 < N) (hP : IsConfig P) : TU P ≤ AU P + log N := by
  rw [← split_sum P hN hP]
  unfold TU H mean
  exact sum_le_sum fun j _ => col_le hN (fun i => P i j) fun i => (hP i).1 j

/-- Equality when no class is used by two rows. -/
theorem TU_eq (P : Fin N → Fin C → ℝ) (hN : 0 < N) (hP : IsConfig P)
    (hd : ∀ j i k, i ≠ k → P i j = 0 ∨ P k j = 0) : TU P = AU P + log N := by
  rw [← split_sum P hN hP]
  unfold TU H mean
  exact sum_congr rfl fun j _ => col_eq hN (fun i => P i j) (hd j)

/-! ### The configurations: row 1 mixes classes 1, 2; row 2 mixes classes 3, 4; the others are certain -/

/-- first class of a row -/
def a (h : N + 2 ≤ C) (i : Fin N) : Fin C :=
  ⟨if i.val = 0 then 0 else i.val + (if i.val = 1 then 1 else 2), by split_ifs <;> omega⟩

/-- second class of a row (unused, with weight 0, from the third row on) -/
def b (h : N + 2 ≤ C) (h2 : 2 ≤ N) (i : Fin N) : Fin C :=
  ⟨if i.val = 0 then 1 else 3, by split_ifs <;> omega⟩

/-- weight of the first class of each row -/
noncomputable def y (s t : ℝ) (i : Fin N) : ℝ := if i.val = 0 then s else if i.val = 1 then t else 1

noncomputable def T (h : N + 2 ≤ C) (h2 : 2 ≤ N) (s t : ℝ) : Fin N → Fin C → ℝ := fun i j =>
  if j = a h i then y s t i else if j = b h h2 i then 1 - y s t i else 0

lemma a_ne_b (h : N + 2 ≤ C) (h2 : 2 ≤ N) (i : Fin N) : b h h2 i ≠ a h i := by
  intro e
  have := congrArg Fin.val e
  simp only [a, b] at this
  split_ifs at this <;> omega

lemma sum_row (h : N + 2 ≤ C) (h2 : 2 ≤ N) (i : Fin N) (u v : ℝ) :
    ∑ j, (if j = a h i then u else if j = b h h2 i then v else 0) = u + v := by
  have : ∀ j, (if j = a h i then u else if j = b h h2 i then v else 0)
      = (if j = a h i then u else 0) + (if j = b h h2 i then v else 0) := by
    intro j
    by_cases h1 : j = a h i
    · have : j ≠ b h h2 i := fun e => a_ne_b h h2 i (e.symm.trans h1)
      simp [h1, (a_ne_b h h2 i).symm]
    · simp [h1]
  simp_rw [this, sum_add_distrib]
  simp

lemma y_mem {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (i : Fin N) :
    0 ≤ y s t i ∧ y s t i ≤ 1 := by
  unfold y; split_ifs <;> [exact hs; exact ht; norm_num]

lemma T_config (h : N + 2 ≤ C) (h2 : 2 ≤ N) {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    IsConfig (T h h2 s t) := by
  intro i
  have hy := y_mem hs ht i
  refine ⟨fun j => ?_, ?_⟩
  · unfold T; split_ifs <;> linarith
  · unfold T; rw [sum_row]; ring

lemma T_disjoint (h : N + 2 ≤ C) (h2 : 2 ≤ N) (s t : ℝ) (j : Fin C) (i k : Fin N) (hik : i ≠ k) :
    T h h2 s t i j = 0 ∨ T h h2 s t k j = 0 := by
  have hik' : i.val ≠ k.val := fun e => hik (Fin.ext e)
  simp only [T, a, b, y, Fin.ext_iff]
  split_ifs <;> first | omega | (left; norm_num; done) | (right; norm_num; done)

lemma T_AU (h : N + 2 ≤ C) (h2 : 2 ≤ N) (s t : ℝ) :
    AU (T h h2 s t) = (negMulLog s + negMulLog (1 - s) + (negMulLog t + negMulLog (1 - t))) / N := by
  have hrow : ∀ i, H (T h h2 s t i) = negMulLog (y s t i) + negMulLog (1 - y s t i) := by
    intro i
    rw [← sum_row h h2 i, H]
    refine sum_congr rfl fun j _ => ?_
    unfold T; split_ifs <;> simp
  have hy : ∀ i : Fin N, negMulLog (y s t i) + negMulLog (1 - y s t i)
      = (if i = ⟨0, by omega⟩ then negMulLog s + negMulLog (1 - s) else 0)
        + (if i = ⟨1, by omega⟩ then negMulLog t + negMulLog (1 - t) else 0) := by
    intro i
    simp only [y, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  unfold AU
  simp_rw [hrow, hy, sum_add_distrib]
  simp

/-- The numbers: two mixtures 1/16 : 15/16 together have less entropy than one mixture 1/2 : 1/2. -/
lemma numbers : negMulLog (1/16 : ℝ) + negMulLog (1 - 1/16) + (negMulLog (1/16) + negMulLog (1 - 1/16))
    < negMulLog (1/2) + negMulLog (1 - 1/2) + (negMulLog 1 + negMulLog (1 - 1)) := by
  have h16 : log (1/16 : ℝ) = -(4 * log 2) := by
    rw [one_div, log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have h2 : log (1/2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  have h15 : -log (15/16 : ℝ) ≤ 1/15 := by
    rw [← log_inv]
    have := log_le_sub_one_of_pos (show (0 : ℝ) < (15/16)⁻¹ by norm_num)
    norm_num at this ⊢; linarith
  have hl := log_two_gt_d9
  have e1 : (1 : ℝ) - 1/16 = 15/16 := by norm_num
  have e2 : (1 : ℝ) - 1/2 = 1/2 := by norm_num
  rw [e1, e2, sub_self, negMulLog_one, negMulLog_zero]
  simp only [negMulLog, h16, h2]
  linarith

/-- A point outside D minimizes AU at its TU. -/
theorem T_minimizes (h : N + 2 ≤ C) (h2 : 2 ≤ N) {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1) : Minimizes (T h h2 s t) := by
  have hN : 0 < N := by omega
  refine ⟨T_config h h2 hs ht, fun P' hP' e => ?_⟩
  have h1 := TU_le P' hN hP'
  have h3 := TU_eq _ hN (T_config h h2 hs ht) (T_disjoint h h2 s t)
  linarith

lemma T_not_D (h : N + 2 ≤ C) (h2 : 2 ≤ N) : ¬ InD (T h h2 (1/16) (1/16)) := by
  classical
  rintro ⟨-, hc⟩
  have hsub : ({(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩),
      (⟨1, by omega⟩, ⟨2, by omega⟩)} : Finset (Fin N × Fin C)) ⊆
      univ.filter fun x : Fin N × Fin C =>
        0 < T h h2 (1/16) (1/16) x.1 x.2 ∧ T h h2 (1/16) (1/16) x.1 x.2 < 1 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [T, a, b, y] <;> norm_num
  have h3 := card_le_card hsub
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton] at h3
  have := h3.trans (by convert hc)
  omega

lemma T_D (h : N + 2 ≤ C) (h2 : 2 ≤ N) : InD (T h h2 (1/2) 1) := by
  classical
  refine ⟨T_config h h2 (by norm_num) (by norm_num), ?_⟩
  have hsub : (univ.filter fun x : Fin N × Fin C =>
        0 < T h h2 (1/2) 1 x.1 x.2 ∧ T h h2 (1/2) 1 x.1 x.2 < 1) ⊆
      ({(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Fin N × Fin C)) := by
    rintro ⟨i, j⟩ hx
    simp only [mem_filter, mem_univ, true_and, T, a, b, y, Fin.ext_iff] at hx
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    split_ifs at hx <;> first | omega | (exfalso; linarith [hx.1, hx.2])
  have h3 := (card_le_card hsub).trans card_le_two
  convert h3

/-- Conjecture 1 is false for every `N ≥ 2` and `C ≥ N + 2`. -/
theorem conjecture1_false (N C : ℕ) (h2 : 2 ≤ N) (h : N + 2 ≤ C) : ¬ Conjecture1 N C := by
  intro hconj
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine T_not_D h h2 (hconj _ (T_minimizes h h2 (by norm_num) (by norm_num)) ⟨_, T_D h h2, ?_⟩)
  rw [TU_eq _ hN (T_config h h2 (by norm_num) (by norm_num)) (T_disjoint h h2 _ _),
    TU_eq _ hN (T_config h h2 (by norm_num) (by norm_num)) (T_disjoint h h2 _ _), T_AU, T_AU]
  have := div_lt_div_of_pos_right numbers hN'
  linarith

end Uncertainty

#print axioms Uncertainty.conjecture1_false
