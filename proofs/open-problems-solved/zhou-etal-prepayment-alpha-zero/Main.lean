import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
H. Zhou, Y. Wang, K. Varsos, N. Bishop, R. Savani, A. Calinescu, M. Wooldridge, "Selfishly
Prepaying in Financial Credit Networks", JAIR 81 (2024), p. 903: "there remains a need for a
conclusive answer regarding the existence of PSNE when firms seek to maximize their total assets
under the condition alpha = 0."
Here: a pure Nash equilibrium need not exist. The network has seven firms.
-/

open Finset

namespace Prepayment

section Model
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `l i j` is what bank `i` owes bank `j`; `e i` are the external assets of `i`. -/
structure Network (V : Type) where
  l : V → V → ℝ
  e : V → ℝ

def Network.Valid (N : Network V) : Prop :=
  (∀ i j, 0 ≤ N.l i j) ∧ (∀ i, N.l i i = 0) ∧ ∀ i, 0 ≤ N.e i

def Network.total (N : Network V) (i : V) : ℝ := ∑ j, N.l i j

/-- Total assets of bank `i` under the payments `x`. -/
def Network.assets (N : Network V) (x : V → V → ℝ) (i : V) : ℝ := N.e i + ∑ j, x j i

/-- Clearing payments with default cost `α`: a bank that can pay its debts pays them, any other bank
pays the share `α` of its assets, in proportion to its debts. -/
def IsClearing (α : ℝ) (N : Network V) (x : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧
  ∀ i j, x i j = if N.total i ≤ N.assets x i then N.l i j
    else α * N.assets x i * (N.l i j / N.total i)

/-- The maximal clearing payments. -/
def IsMaxClearing (α : ℝ) (N : Network V) (x : V → V → ℝ) : Prop :=
  IsClearing α N x ∧ ∀ y, IsClearing α N y → ∀ i j, y i j ≤ x i j

/-- A profile of prepayments: `(i, j) ∈ S` says that firm `i` prepays its whole debt to `j`. It is
feasible if only debts are prepaid and every firm can pay its prepayments from its external assets. -/
def Feasible (N : Network V) (S : Finset (V × V)) : Prop :=
  (∀ t ∈ S, 0 < N.l t.1 t.2) ∧ ∀ i, (∑ j, if (i, j) ∈ S then N.l i j else 0) ≤ N.e i

/-- The network after the prepayments in `S`: the prepaid debts are gone, and their amounts have
moved from the external assets of the debtors to those of the creditors. -/
def Network.after (N : Network V) (S : Finset (V × V)) : Network V where
  l i j := if (i, j) ∈ S then 0 else N.l i j
  e i := N.e i - (∑ j, if (i, j) ∈ S then N.l i j else 0) + ∑ j, if (j, i) ∈ S then N.l j i else 0

/-- `S` is a pure Nash equilibrium for total assets: it is feasible, and no firm `i` has a feasible
profile that differs only in its own prepayments and gives it larger total assets. -/
def IsPSNE (α : ℝ) (N : Network V) (S : Finset (V × V)) : Prop :=
  Feasible N S ∧
  ∀ i, ∀ S' : Finset (V × V), Feasible N S' → (∀ t : V × V, t.1 ≠ i → (t ∈ S' ↔ t ∈ S)) →
    ∀ x x', IsMaxClearing α (N.after S) x → IsMaxClearing α (N.after S') x' →
      (N.after S').assets x' i ≤ (N.after S).assets x i

/-! Tools. -/

/-- The share of its debts that a bank with assets `a` pays. -/
noncomputable def share (α L a : ℝ) : ℝ := if L ≤ a then 1 else α * a / L

lemma clearing_share {α : ℝ} {N : Network V} {x : V → V → ℝ} (h : IsClearing α N x) (i j : V) :
    x i j = share α (N.total i) (N.assets x i) * N.l i j := by
  rw [h.2 i j]; unfold share
  split_ifs <;> ring

/-- The assets determine the payments; a unique solution for the assets gives the maximal ones. -/
lemma solve {α : ℝ} {N : Network V} (hN : N.Valid) (hα : 0 ≤ α) (a : V → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (ha : ∀ i, a i = N.e i + ∑ j, share α (N.total j) (a j) * N.l j i)
    (hu : ∀ b : V → ℝ, (∀ i, 0 ≤ b i) →
      (∀ i, b i = N.e i + ∑ j, share α (N.total j) (b j) * N.l j i) → b = a) :
    (∃ x, IsMaxClearing α N x) ∧ ∀ x, IsMaxClearing α N x → N.assets x = a := by
  have key : ∀ x, IsClearing α N x → N.assets x = a := by
    intro x hx
    refine hu _ (fun i => add_nonneg (hN.2.2 i) (sum_nonneg fun j _ => hx.1 j i)) fun i => ?_
    conv_lhs => unfold Network.assets
    congr 1
    exact sum_congr rfl fun j _ => clearing_share hx j i
  have tot0 : ∀ i, 0 ≤ N.total i := fun i => sum_nonneg fun j _ => hN.1 i j
  refine ⟨⟨fun i j => share α (N.total i) (a i) * N.l i j, ?_, ?_⟩, fun x hx => key x hx.1⟩
  · have e : N.assets (fun i j => share α (N.total i) (a i) * N.l i j) = a :=
      funext fun i => (ha i).symm
    refine ⟨fun i j => mul_nonneg ?_ (hN.1 i j), fun i j => ?_⟩
    · unfold share
      split_ifs
      · exact zero_le_one
      · exact div_nonneg (mul_nonneg hα (ha0 i)) (tot0 i)
    · rw [e]
      simp only [share]
      by_cases h : N.total i ≤ a i
      · simp only [h, ite_true, one_mul]
      · simp only [h, ite_false]; ring
  · intro y hy i j
    rw [clearing_share hy i j, key y hy]
/-- The choice of prepayments, coded by two truth values. -/
def pick (t₁ t₂ : V × V) (c d : Bool) : Finset (V × V) :=
  (if c then {t₁} else ∅) ∪ (if d then {t₂} else ∅)

lemma eq_pick {t₁ t₂ : V × V} (T : Finset (V × V)) (h : ∀ t ∈ T, t = t₁ ∨ t = t₂) :
    ∃ c d, T = pick t₁ t₂ c d := by
  refine ⟨decide (t₁ ∈ T), decide (t₂ ∈ T), ?_⟩
  ext t
  unfold pick
  constructor
  · intro ht
    rcases h t ht with rfl | rfl <;> simp [ht]
  · intro ht
    by_cases h1 : t₁ ∈ T <;> by_cases h2 : t₂ ∈ T <;> simp [h1, h2] at ht
    · rcases ht with rfl | rfl <;> assumption
    · rw [ht]; exact h1
    · rw [ht]; exact h2

lemma mem_pick {t₁ t₂ t : V × V} {c d : Bool} :
    t ∈ pick t₁ t₂ c d ↔ (c = true ∧ t = t₁) ∨ (d = true ∧ t = t₂) := by
  cases c <;> cases d <;> simp [pick]
lemma share_ge {α L a : ℝ} (h : L ≤ a) : share α L a = 1 := by
  unfold share; simp only [h, ite_true]
lemma share_lt {α L a : ℝ} (h : a < L) : share α L a = α * a / L := by
  unfold share; simp only [not_le.2 h, ite_false]
lemma share_nonneg {α L a : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (ha : 0 ≤ a) : 0 ≤ share α L a := by
  unfold share; split_ifs
  · exact zero_le_one
  · positivity
lemma share_le {α L a : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (ha : 0 ≤ a) : share α L a ≤ 1 := by
  by_cases h : L ≤ a
  · rw [share_ge h]
  · push Not at h
    rw [share_lt h, div_le_one (by linarith)]
    nlinarith
end Model

/-! ### The network
0, 1 = the two firms that can prepay, 2 = X, 3 = Y, 4 = P (pays firm 1 if X or Y pays),
5 = Q (pays firm 0 if both pay), 6 = sink. -/
noncomputable def L0 (c d : Bool) : Fin 7 → Fin 7 → ℝ :=
  ![![0, 0, if c then 0 else 2, 0, 0, 0, 4],
    ![0, 0, 0, if d then 0 else 2, 0, 0, 4],
    ![0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 0, 0, 0],
    ![3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0]]
noncomputable def e0 (c d : Bool) : Fin 7 → ℝ :=
  ![if c then 0 else 2, if d then 0 else 2, if c then 2 else 0, if d then 2 else 0, 2, 1, 0]
/-- The network after firm 0 (if `c`) and firm 1 (if `d`) have prepaid. -/
noncomputable def N0 (c d : Bool) : Network (Fin 7) := ⟨L0 c d, e0 c d⟩

set_option maxHeartbeats 4000000 in
lemma after0 (c d : Bool) : (N0 false false).after (pick (0, 2) (1, 3) c d) = N0 c d := by
  unfold Network.after N0
  congr 1
  · ext u v
    cases c <;> cases d <;> fin_cases u <;> fin_cases v <;> simp [pick, L0]
  · ext u
    cases c <;> cases d <;> fin_cases u <;> simp [pick, L0, e0, Fin.sum_univ_succ]

lemma valid0 (c d : Bool) : (N0 c d).Valid := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> simp [N0, L0]
  · fin_cases i <;> simp [N0, L0]
  · cases c <;> cases d <;> fin_cases i <;> simp [N0, e0]

lemma feas_pick (c d : Bool) : Feasible (N0 false false) (pick (0, 2) (1, 3) c d) := by
  constructor
  · intro t ht
    rcases mem_pick.1 ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [N0, L0]
  · intro i
    cases c <;> cases d <;> fin_cases i <;> simp [pick, N0, L0, e0, Fin.sum_univ_succ]

lemma feas_only {S : Finset (Fin 7 × Fin 7)} (h : Feasible (N0 false false) S) :
    ∀ t ∈ S, t = (0, 2) ∨ t = (1, 3) := by
  rintro ⟨i, j⟩ ht
  have h1 := h.1 _ ht
  have h2 := (single_le_sum (f := fun j => if (i, j) ∈ S then (N0 false false).l i j else 0)
    (fun j _ => by split_ifs <;> [exact (valid0 _ _).1 i j; exact le_rfl])
    (mem_univ j)).trans (h.2 i)
  simp only [ht, ite_true] at h2
  clear ht h
  revert h1 h2
  fin_cases i <;> fin_cases j <;> norm_num [N0, L0, e0]

noncomputable def t0 (c d : Bool) : Fin 7 → ℝ :=
  ![if c then 4 else 6, if d then 4 else 6, 2, 2, 3, 3, 0]
lemma total0 (c d : Bool) (i : Fin 7) : (N0 c d).total i = t0 c d i := by
  cases c <;> cases d <;> fin_cases i <;>
    norm_num [Network.total, N0, L0, t0, Fin.sum_univ_succ]

/-- Total assets in the four profiles. -/
noncomputable def a0 : Bool → Bool → Fin 7 → ℝ
  | false, false => ![2, 2, 0, 0, 2, 1, 0]
  | false, true => ![2, 3, 0, 2, 3, 2, 0]
  | true, false => ![0, 5, 2, 0, 3, 2, 0]
  | true, true => ![3, 3, 2, 2, 4, 3, 0]

set_option maxHeartbeats 2000000 in
lemma sol0 (c d : Bool) : (∃ x, IsMaxClearing 0 (N0 c d) x) ∧
    ∀ x, IsMaxClearing 0 (N0 c d) x → (N0 c d).assets x = a0 c d := by
  refine solve (valid0 c d) le_rfl (a0 c d) ?_ ?_ ?_
  · intro i; cases c <;> cases d <;> fin_cases i <;> norm_num [a0]
  · intro i
    simp only [total0]
    cases c <;> cases d <;> fin_cases i <;>
      norm_num [a0, t0, N0, L0, e0, share, Fin.sum_univ_succ]
  · intro b hb h
    simp only [total0] at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    have r5 := share_le (L := 3) le_rfl zero_le_one (hb 5)
    have r4 := share_le (L := 3) le_rfl zero_le_one (hb 4)
    cases c <;> cases d <;>
      simp [t0, N0, L0, e0, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 r4 r5
    · have s0 : share 0 6 (b 0) = 0 := by rw [share_lt (by linarith)]; simp
      have s1 : share 0 6 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 2 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 0 := by rw [share_lt (by linarith)]; simp
      have s4 : share 0 3 (b 4) = 0 := by rw [share_lt (by linarith)]; simp
      have s5 : share 0 3 (b 5) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s0 : share 0 6 (b 0) = 0 := by rw [share_lt (by linarith)]; simp
      have s1 : share 0 4 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 2 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 1 := share_ge (by linarith)
      have s4 : share 0 3 (b 4) = 1 := share_ge (by linarith)
      have s5 : share 0 3 (b 5) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s0 : share 0 4 (b 0) = 0 := by rw [share_lt (by linarith)]; simp
      have s1 : share 0 6 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 2 (b 2) = 1 := share_ge (by linarith)
      have s3 : share 0 2 (b 3) = 0 := by rw [share_lt (by linarith)]; simp
      have s4 : share 0 3 (b 4) = 1 := share_ge (by linarith)
      have s5 : share 0 3 (b 5) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s0 : share 0 4 (b 0) = 0 := by rw [share_lt (by linarith)]; simp
      have s1 : share 0 4 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 2 (b 2) = 1 := share_ge (by linarith)
      have s3 : share 0 2 (b 3) = 1 := share_ge (by linarith)
      have s4 : share 0 3 (b 4) = 1 := share_ge (by linarith)
      have s5 : share 0 3 (b 5) = 1 := share_ge (by linarith)
      ext i; fin_cases i <;> simp [a0] <;> linarith

/-- **No pure Nash equilibrium need exist at `α = 0`.** The network is a proper one, in each
feasible profile the maximal clearing payments exist, and no feasible profile is an equilibrium. -/
theorem no_equilibrium :
    (N0 false false).Valid ∧
    (∀ S, Feasible (N0 false false) S → ∃ x, IsMaxClearing 0 ((N0 false false).after S) x) ∧
    ¬ ∃ S, IsPSNE 0 (N0 false false) S := by
  have hU : ∀ c d, (∃ x, IsMaxClearing 0 ((N0 false false).after (pick (0, 2) (1, 3) c d)) x) ∧
      ∀ x, IsMaxClearing 0 ((N0 false false).after (pick (0, 2) (1, 3) c d)) x →
        ((N0 false false).after (pick (0, 2) (1, 3) c d)).assets x = a0 c d :=
    fun c d => by rw [after0]; exact sol0 c d
  refine ⟨valid0 _ _, fun S hS => ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := eq_pick S (feas_only hS)
    exact (hU c d).1
  · rintro ⟨S, hS, hN⟩
    obtain ⟨c, d, rfl⟩ := eq_pick S (feas_only hS)
    have dev1 : ∀ c', a0 c' d 0 ≤ a0 c d 0 := by
      intro c'
      obtain ⟨x, hx⟩ := (hU c d).1
      obtain ⟨x', hx'⟩ := (hU c' d).1
      have := hN 0 _ (feas_pick c' d) (fun t ht => by
        have : t ≠ (0, 2) := fun h => ht (by rw [h])
        simp [mem_pick, this]) x x' hx hx'
      rwa [(hU c d).2 x hx, (hU c' d).2 x' hx'] at this
    have dev2 : ∀ d', a0 c d' 1 ≤ a0 c d 1 := by
      intro d'
      obtain ⟨x, hx⟩ := (hU c d).1
      obtain ⟨x', hx'⟩ := (hU c d').1
      have := hN 1 _ (feas_pick c d') (fun t ht => by
        have : t ≠ (1, 3) := fun h => ht (by rw [h])
        simp [mem_pick, this]) x x' hx hx'
      rwa [(hU c d).2 x hx, (hU c d').2 x' hx'] at this
    cases c <;> cases d
    · have := dev2 true; norm_num [a0] at this
    · have := dev1 true; norm_num [a0] at this
    · have := dev1 false; norm_num [a0] at this
    · have := dev2 false; norm_num [a0] at this

end Prepayment

#print axioms Prepayment.no_equilibrium
