import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
P. Kanellopoulos, M. Kyropoulou, H. Zhou, "Debt Transfers in Financial Networks: Complexity and
Equilibria", AAMAS 2023, p. 267: "Regarding Nash equilibria, do they always exist in debt transfer
games where banks wish to maximize their total assets and alpha in {0, 1}? Similarly, when banks wish
to maximize their equity, do equilibria always exist when alpha in [0, 1)?"
Here: no, for alpha = 0, for alpha = 1, and for every alpha in [0, 1).
-/

open Finset

namespace DebtTransfer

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

/-- Equity of bank `i` under the payments `x`. -/
noncomputable def Network.equity (N : Network V) (x : V → V → ℝ) (i : V) : ℝ :=
  max 0 (N.assets x i - N.total i)

/-- Clearing payments with default cost `α`: a bank that can pay its debts pays them, any other bank
pays the share `α` of its assets, in proportion to its debts. -/
def IsClearing (α : ℝ) (N : Network V) (x : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧
  ∀ i j, x i j = if N.total i ≤ N.assets x i then N.l i j
    else α * N.assets x i * (N.l i j / N.total i)

/-- The maximal clearing payments. -/
def IsMaxClearing (α : ℝ) (N : Network V) (x : V → V → ℝ) : Prop :=
  IsClearing α N x ∧ ∀ y, IsClearing α N y → ∀ i j, y i j ≤ x i j

/-- The claim `(j, i, k)`: `j` owes `i` as much as `i` owes `k`, so `i` may hand its claim on `j`
over to `k`. -/
def Eligible (N : Network V) (t : V × V × V) : Prop :=
  0 < N.l t.1 t.2.1 ∧ N.l t.1 t.2.1 = N.l t.2.1 t.2.2 ∧ t.1 ≠ t.2.2

/-- The network after the claims in `T` have been handed over: for `(j, i, k)` in `T` the debts from
`j` to `i` and from `i` to `k` are gone, and `j` owes `k` that much more. -/
def Network.after (N : Network V) (T : Finset (V × V × V)) : Network V where
  l u v := (if ∃ t ∈ T, (u = t.1 ∧ v = t.2.1) ∨ (u = t.2.1 ∧ v = t.2.2) then 0 else N.l u v)
    + ∑ t ∈ T, if u = t.1 ∧ v = t.2.2 then N.l t.1 t.2.1 else 0
  e := N.e

/-- Handing over one claim neither blocks another claim nor creates a new one, so a choice of claims
by every bank leads to one network, in whatever order the claims are handed over. -/
def Independent (N : Network V) : Prop :=
  (∀ t t', Eligible N t → Eligible N t' → t ≠ t' →
    (t.1, t.2.1) ≠ (t'.1, t'.2.1) ∧ (t.1, t.2.1) ≠ (t'.2.1, t'.2.2) ∧
    (t.2.1, t.2.2) ≠ (t'.2.1, t'.2.2)) ∧
  ∀ T : Finset (V × V × V), (∀ t ∈ T, Eligible N t) →
    ∀ t, Eligible (N.after T) t ↔ Eligible N t ∧ t ∉ T

/-- `T` is a pure Nash equilibrium: no bank `i` gains by choosing another set of its own claims
(those `t` with `t.2.1 = i`). -/
def IsNash (α : ℝ) (util : Network V → (V → V → ℝ) → V → ℝ) (N : Network V)
    (T : Finset (V × V × V)) : Prop :=
  (∀ t ∈ T, Eligible N t) ∧
  ∀ i, ∀ T' : Finset (V × V × V), (∀ t ∈ T', Eligible N t) →
    (∀ t, t.2.1 ≠ i → (t ∈ T' ↔ t ∈ T)) →
    ∀ x x', IsMaxClearing α (N.after T) x → IsMaxClearing α (N.after T') x' →
      util (N.after T') x' i ≤ util (N.after T) x i

/-- A proper debt transfer game with maximal clearing payments everywhere and no equilibrium. -/
def NoEquilibrium (α : ℝ) (util : Network V → (V → V → ℝ) → V → ℝ) (N : Network V) : Prop :=
  N.Valid ∧ Independent N ∧
  (∀ T : Finset (V × V × V), (∀ t ∈ T, Eligible N t) → ∃ x, IsMaxClearing α (N.after T) x) ∧
  ¬ ∃ T, IsNash α util N T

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

/-- The choice of claims, coded by two truth values. -/
def pick (t₁ t₂ : V × V × V) (c d : Bool) : Finset (V × V × V) :=
  (if c then {t₁} else ∅) ∪ (if d then {t₂} else ∅)

lemma eq_pick {t₁ t₂ : V × V × V} (T : Finset (V × V × V)) (h : ∀ t ∈ T, t = t₁ ∨ t = t₂) :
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

lemma mem_pick {t₁ t₂ t : V × V × V} {c d : Bool} :
    t ∈ pick t₁ t₂ c d ↔ (c = true ∧ t = t₁) ∨ (d = true ∧ t = t₂) := by
  cases c <;> cases d <;> simp [pick]

/-- Two banks with one claim each: if at each of the four choices one of them gains by changing its
mind, there is no equilibrium. -/
lemma circle {α : ℝ} {util : Network V → (V → V → ℝ) → V → ℝ} {N : Network V}
    {t₁ t₂ : V × V × V} (hE : ∀ t, Eligible N t ↔ t = t₁ ∨ t = t₂)
    (U : Bool → Bool → V → ℝ)
    (hU : ∀ c d, (∃ x, IsMaxClearing α (N.after (pick t₁ t₂ c d)) x) ∧
      ∀ x, IsMaxClearing α (N.after (pick t₁ t₂ c d)) x →
        util (N.after (pick t₁ t₂ c d)) x = U c d)
    (h : ∀ c d, (∃ c', U c d t₁.2.1 < U c' d t₁.2.1) ∨ (∃ d', U c d t₂.2.1 < U c d' t₂.2.1)) :
    (∀ T : Finset (V × V × V), (∀ t ∈ T, Eligible N t) → ∃ x, IsMaxClearing α (N.after T) x) ∧
    ¬ ∃ T, IsNash α util N T := by
  have ok : ∀ c d, ∀ t ∈ pick t₁ t₂ c d, Eligible N t := by
    intro c d t ht
    rw [hE]
    rcases mem_pick.1 ht with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  constructor
  · intro T hT
    obtain ⟨c, d, rfl⟩ := eq_pick T fun t ht => (hE t).1 (hT t ht)
    exact (hU c d).1
  · rintro ⟨T, hT, hN⟩
    obtain ⟨c, d, rfl⟩ := eq_pick T fun t ht => (hE t).1 (hT t ht)
    have dev1 : ∀ c', U c' d t₁.2.1 ≤ U c d t₁.2.1 := by
      intro c'
      obtain ⟨x, hx⟩ := (hU c d).1
      obtain ⟨x', hx'⟩ := (hU c' d).1
      have := hN t₁.2.1 (pick t₁ t₂ c' d) (ok c' d) (fun t ht => by
        have : t ≠ t₁ := fun h => ht (by rw [h])
        simp [mem_pick, this]) x x' hx hx'
      rwa [(hU c d).2 x hx, (hU c' d).2 x' hx'] at this
    have dev2 : ∀ d', U c d' t₂.2.1 ≤ U c d t₂.2.1 := by
      intro d'
      obtain ⟨x, hx⟩ := (hU c d).1
      obtain ⟨x', hx'⟩ := (hU c d').1
      have := hN t₂.2.1 (pick t₁ t₂ c d') (ok c d') (fun t ht => by
        have : t ≠ t₂ := fun h => ht (by rw [h])
        simp [mem_pick, this]) x x' hx hx'
      rwa [(hU c d).2 x hx, (hU c d').2 x' hx'] at this
    rcases h c d with ⟨c', h'⟩ | ⟨d', h'⟩
    · exact absurd (dev1 c') (not_le.2 h')
    · exact absurd (dev2 d') (not_le.2 h')

/-- Independence for two claims, from the four networks. -/
lemma independent_of {N : Network V} {t₁ t₂ : V × V × V}
    (hE : ∀ t, Eligible N t ↔ t = t₁ ∨ t = t₂)
    (hd : (t₁.1, t₁.2.1) ≠ (t₂.1, t₂.2.1) ∧ (t₁.1, t₁.2.1) ≠ (t₂.2.1, t₂.2.2) ∧
      (t₂.1, t₂.2.1) ≠ (t₁.2.1, t₁.2.2) ∧ (t₁.2.1, t₁.2.2) ≠ (t₂.2.1, t₂.2.2))
    (h : ∀ c d t, Eligible (N.after (pick t₁ t₂ c d)) t ↔
      (c = false ∧ t = t₁) ∨ (d = false ∧ t = t₂)) (hne : t₁ ≠ t₂) : Independent N := by
  constructor
  · intro t t' ht ht' hn
    rcases (hE t).1 ht with rfl | rfl <;> rcases (hE t').1 ht' with rfl | rfl
    · exact absurd rfl hn
    · exact ⟨hd.1, hd.2.1, hd.2.2.2⟩
    · exact ⟨hd.1.symm, hd.2.2.1, hd.2.2.2.symm⟩
    · exact absurd rfl hn
  · intro T hT t
    obtain ⟨c, d, rfl⟩ := eq_pick T fun t ht => (hE t).1 (hT t ht)
    rw [h, hE, mem_pick]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨Or.inl rfl, by simp [h1, hne]⟩
      · exact ⟨Or.inr rfl, by simp [h1, hne.symm]⟩
    · rintro ⟨rfl | rfl, h2⟩
      · left; simpa [hne] using h2
      · right; simpa [hne.symm] using h2

end Model

/-! ### Total assets, no default costs (`α = 1`): five banks. -/

/-- Debts after the choices `c` (bank 1) and `d` (bank 0). -/
noncomputable def L1 (c d : Bool) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 2, if d then 0 else 4, 0, 0],
    ![if c then 0 else 5, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0],
    ![if c then 5 else 0, if c then 0 else 5, 0, 0, 0],
    ![if d then 0 else 4, 2, if d then 4 else 0, 0, 0]]
noncomputable def e1 : Fin 5 → ℝ := ![3, 0, 0, 0, 0]
noncomputable def N1 (c d : Bool) : Network (Fin 5) := ⟨L1 c d, e1⟩

/-! ### Total assets, full default costs (`α = 0`): eight banks.
0 = J, 1 = A, 2 = B, 3 = X, 4 = Y, 5 = P (pays if one of X, Y pays), 6 = Q (pays if both pay),
7 = sink. -/
noncomputable def L0 (c d : Bool) : Fin 8 → Fin 8 → ℝ :=
  ![![0, if c then 0 else 2, if d then 0 else 2, if c then 2 else 0, if d then 2 else 0, 0, 0, 0],
    ![0, 0, 0, if c then 0 else 2, 0, 0, 0, 10],
    ![0, 0, 0, 0, if d then 0 else 2, 0, 0, 10],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]
noncomputable def e0 : Fin 8 → ℝ := ![4, 0, 0, 0, 0, 2, 2, 0]
noncomputable def N0 (c d : Bool) : Network (Fin 8) := ⟨L0 c d, e0⟩

/-! ### Equity, any `α` in `[0, 1)`: seven banks, with `K (1 - α) > 1`.
0 = J (has nothing), 1 = A, 2 = B, 3 = X, 4 = Y, 5 = P, 6 = Q. -/
noncomputable def LE (K : ℝ) (c d : Bool) : Fin 7 → Fin 7 → ℝ :=
  ![![0, if c then 0 else 2, if d then 0 else 2, if c then 2 else 0, if d then 2 else 0, 0, 0],
    ![0, 0, 0, if c then 0 else 2, 0, 0, 0],
    ![0, 0, 0, 0, if d then 0 else 2, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1],
    ![0, K + 1, 0, 0, 0, 0, 0],
    ![0, 0, K + 2, 0, 0, 0, 0]]
noncomputable def eE (K : ℝ) : Fin 7 → ℝ := ![0, 2, 2, 0, 0, K, K]
noncomputable def NE (K : ℝ) (c d : Bool) : Network (Fin 7) := ⟨LE K c d, eE K⟩

/-! The three families are the networks after the choices. -/

set_option maxHeartbeats 2000000 in
lemma after1 (c d : Bool) : (N1 false false).after (pick (3, 1, 0) (4, 0, 2) c d) = N1 c d := by
  unfold Network.after N1
  congr 1
  ext u v
  cases c <;> cases d <;> fin_cases u <;> fin_cases v <;> simp [pick, L1]

set_option maxHeartbeats 4000000 in
lemma after0 (c d : Bool) : (N0 false false).after (pick (0, 1, 3) (0, 2, 4) c d) = N0 c d := by
  unfold Network.after N0
  congr 1
  ext u v
  cases c <;> cases d <;> fin_cases u <;> fin_cases v <;> simp [pick, L0]

set_option maxHeartbeats 4000000 in
lemma afterE (K : ℝ) (c d : Bool) :
    (NE K false false).after (pick (0, 1, 3) (0, 2, 4) c d) = NE K c d := by
  unfold Network.after NE
  congr 1
  ext u v
  cases c <;> cases d <;> fin_cases u <;> fin_cases v <;> simp [pick, LE]

lemma valid1 (c d : Bool) : (N1 c d).Valid := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> simp [N1, L1]
  · fin_cases i <;> simp [N1, L1]
  · fin_cases i <;> simp [N1, e1]

lemma valid0 (c d : Bool) : (N0 c d).Valid := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> simp [N0, L0]
  · fin_cases i <;> simp [N0, L0]
  · fin_cases i <;> simp [N0, e0]

lemma validE {K : ℝ} (hK : 1 < K) (c d : Bool) : (NE K c d).Valid := by
  have h1 : 0 ≤ K := by linarith
  have h2 : 0 ≤ K + 1 := by linarith
  have h3 : 0 ≤ K + 2 := by linarith
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> simp [NE, LE, h2, h3]
  · fin_cases i <;> simp [NE, LE]
  · fin_cases i <;> simp [NE, eE, h1]

/-! Eligible claims in each network. -/

set_option maxHeartbeats 4000000 in
lemma elig1 (c d : Bool) (t : Fin 5 × Fin 5 × Fin 5) : Eligible (N1 c d) t ↔
    (c = false ∧ t = (3, 1, 0)) ∨ (d = false ∧ t = (4, 0, 2)) := by
  obtain ⟨j, i, k⟩ := t
  unfold Eligible N1
  cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L1]

set_option maxHeartbeats 16000000 in
lemma elig0 (c d : Bool) (t : Fin 8 × Fin 8 × Fin 8) : Eligible (N0 c d) t ↔
    (c = false ∧ t = (0, 1, 3)) ∨ (d = false ∧ t = (0, 2, 4)) := by
  obtain ⟨j, i, k⟩ := t
  unfold Eligible N0
  cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L0]

set_option maxHeartbeats 16000000 in
lemma eligE {K : ℝ} (hK : 1 < K) (c d : Bool) (t : Fin 7 × Fin 7 × Fin 7) :
    Eligible (NE K c d) t ↔
    (c = false ∧ t = (0, 1, 3)) ∨ (d = false ∧ t = (0, 2, 4)) := by
  have k1 : K + 1 ≠ 2 := by intro h; linarith
  have k2 : K + 2 ≠ 2 := by intro h; linarith
  have k3 : (1:ℝ) ≠ K + 1 := by intro h; linarith
  have k4 : (1:ℝ) ≠ K + 2 := by intro h; linarith
  have k5 : K + 1 ≠ 0 := by intro h; linarith
  have k6 : K + 2 ≠ 0 := by intro h; linarith
  have k7 : K ≠ 0 := by intro h; linarith
  obtain ⟨j, i, k⟩ := t
  unfold Eligible NE
  cases c <;> cases d <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [LE, k1, k2, k3, k4, k5, k6, k7]

/-! Assets in each network. -/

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

/-- Totals of the five banks. -/
noncomputable def t1 (c d : Bool) : Fin 5 → ℝ := ![if d then 2 else 6, if c then 1 else 6, 0, 5, 6]
lemma total1 (c d : Bool) (i : Fin 5) : (N1 c d).total i = t1 c d i := by
  cases c <;> cases d <;> fin_cases i <;>
    norm_num [Network.total, N1, L1, t1, Fin.sum_univ_succ]

noncomputable def a1 : Bool → Bool → Fin 5 → ℝ
  | false, false => ![9/2, 27/17, 3, 0, 9/34]
  | true, false => ![11/3, 14/9, 22/9, 0, 1]
  | false, true => ![81/17, 36/17, 4/17, 0, 6/17]
  | true, true => ![3, 7/3, 2/3, 0, 1]

lemma sol1 (c d : Bool) : (∃ x, IsMaxClearing 1 (N1 c d) x) ∧
    ∀ x, IsMaxClearing 1 (N1 c d) x → (N1 c d).assets x = a1 c d := by
  refine solve (valid1 c d) zero_le_one (a1 c d) ?_ ?_ ?_
  · intro i; cases c <;> cases d <;> fin_cases i <;> norm_num [a1]
  · intro i
    simp only [total1]
    cases c <;> cases d <;> fin_cases i <;>
      norm_num [a1, t1, N1, L1, e1, share, Fin.sum_univ_succ]
  · intro b hb h
    simp only [total1] at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    have r0 := share_le (L := t1 c d 0) zero_le_one le_rfl (hb 0)
    have r1 := share_le (L := t1 c d 1) zero_le_one le_rfl (hb 1)
    have r4 := share_le (L := t1 c d 4) zero_le_one le_rfl (hb 4)
    have q1 := share_nonneg (α := 1) (L := t1 c d 1) zero_le_one
      (by cases c <;> norm_num [t1]) (hb 1)
    have q4 := share_nonneg (α := 1) (L := t1 c d 4) zero_le_one (by norm_num [t1]) (hb 4)
    cases c <;> cases d <;>
      simp [t1, N1, L1, e1, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 r0 r1 r4 q1 q4
    · have s3 : share 1 5 (b 3) = 0 := by rw [h3, share_lt (by norm_num)]; norm_num
      have s4 : share 1 6 (b 4) = 1 * b 4 / 6 := share_lt (by linarith)
      have s1 : share 1 6 (b 1) = 1 * b 1 / 6 := share_lt (by linarith)
      have s0 : share 1 6 (b 0) = 1 * b 0 / 6 := share_lt (by linarith)
      ext i; fin_cases i <;> simp [a1] <;> linarith
    · have s3 : share 1 5 (b 3) = 0 := by rw [h3, share_lt (by norm_num)]; norm_num
      have s4 : share 1 6 (b 4) = 1 * b 4 / 6 := share_lt (by linarith)
      have s0 : share 1 2 (b 0) = 1 := share_ge (by linarith)
      have s1 : share 1 6 (b 1) = 1 * b 1 / 6 := share_lt (by linarith)
      ext i; fin_cases i <;> simp [a1] <;> linarith
    · have s3 : share 1 5 (b 3) = 0 := by rw [h3, share_lt (by norm_num)]; norm_num
      have s4 : share 1 6 (b 4) = 1 * b 4 / 6 := share_lt (by linarith)
      have s0 : share 1 6 (b 0) = 1 * b 0 / 6 := share_lt (by linarith)
      have s1 : share 1 1 (b 1) = 1 := share_ge (by linarith)
      ext i; fin_cases i <;> simp [a1] <;> linarith
    · have s3 : share 1 5 (b 3) = 0 := by rw [h3, share_lt (by norm_num)]; norm_num
      have s4 : share 1 6 (b 4) = 1 * b 4 / 6 := share_lt (by linarith)
      have s0 : share 1 2 (b 0) = 1 := share_ge (by linarith)
      have s1 : share 1 1 (b 1) = 1 := share_ge (by linarith)
      ext i; fin_cases i <;> simp [a1] <;> linarith

noncomputable def t0 (c d : Bool) : Fin 8 → ℝ :=
  ![4, if c then 10 else 12, if d then 10 else 12, 2, 2, 3, 4, 0]
lemma total0 (c d : Bool) (i : Fin 8) : (N0 c d).total i = t0 c d i := by
  cases c <;> cases d <;> fin_cases i <;>
    norm_num [Network.total, N0, L0, t0, Fin.sum_univ_succ]

noncomputable def a0 : Bool → Bool → Fin 8 → ℝ
  | false, false => ![4, 2, 2, 0, 0, 2, 2, 0]
  | true, false => ![4, 3, 2, 2, 0, 3, 3, 0]
  | false, true => ![4, 5, 0, 0, 2, 3, 3, 0]
  | true, true => ![4, 3, 4, 2, 2, 4, 4, 0]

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
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    have r5 := share_le (L := 3) le_rfl zero_le_one (hb 5)
    have r6 := share_le (L := 4) le_rfl zero_le_one (hb 6)
    cases c <;> cases d <;>
      simp [t0, N0, L0, e0, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 r5 r6
    all_goals
      have s0 : share 0 4 (b 0) = 1 := share_ge (by linarith)
    · have s1 : share 0 12 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 12 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 0 := by rw [share_lt (by linarith)]; simp
      have s4 : share 0 2 (b 4) = 0 := by rw [share_lt (by linarith)]; simp
      have s5 : share 0 3 (b 5) = 0 := by rw [share_lt (by linarith)]; simp
      have s6 : share 0 4 (b 6) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s1 : share 0 12 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 10 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 0 := by rw [share_lt (by linarith)]; simp
      have s4 : share 0 2 (b 4) = 1 := share_ge (by linarith)
      have s5 : share 0 3 (b 5) = 1 := share_ge (by linarith)
      have s6 : share 0 4 (b 6) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s1 : share 0 10 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 12 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 1 := share_ge (by linarith)
      have s4 : share 0 2 (b 4) = 0 := by rw [share_lt (by linarith)]; simp
      have s5 : share 0 3 (b 5) = 1 := share_ge (by linarith)
      have s6 : share 0 4 (b 6) = 0 := by rw [share_lt (by linarith)]; simp
      ext i; fin_cases i <;> simp [a0] <;> linarith
    · have s1 : share 0 10 (b 1) = 0 := by rw [share_lt (by linarith)]; simp
      have s2 : share 0 10 (b 2) = 0 := by rw [share_lt (by linarith)]; simp
      have s3 : share 0 2 (b 3) = 1 := share_ge (by linarith)
      have s4 : share 0 2 (b 4) = 1 := share_ge (by linarith)
      have s5 : share 0 3 (b 5) = 1 := share_ge (by linarith)
      have s6 : share 0 4 (b 6) = 1 := share_ge (by linarith)
      ext i; fin_cases i <;> simp [a0] <;> linarith

noncomputable def tE (K : ℝ) (c d : Bool) : Fin 7 → ℝ :=
  ![4, if c then 0 else 2, if d then 0 else 2, 2, 2, K + 1, K + 2]
lemma totalE (K : ℝ) (c d : Bool) (i : Fin 7) : (NE K c d).total i = tE K c d i := by
  cases c <;> cases d <;> fin_cases i <;>
    norm_num [Network.total, NE, LE, tE, Fin.sum_univ_succ]

noncomputable def aE (α K : ℝ) : Bool → Bool → Fin 7 → ℝ
  | false, false => ![0, 2 + (K + 1), 2 + (K + 2), 2, 2, K + 2, K + 2]
  | true, false => ![0, 2 + (K + 1), 2 + α * (K + 1), 0, 2, K + 1, K + 1]
  | false, true => ![0, 2 + (K + 1), 2 + α * (K + 1), 2, 0, K + 1, K + 1]
  | true, true => ![0, 2 + α * K, 2 + α * K, 0, 0, K, K]

set_option maxHeartbeats 2000000 in
lemma solE {α K : ℝ} (hα : 0 ≤ α) (hK : 1 < K) (c d : Bool) :
    (∃ x, IsMaxClearing α (NE K c d) x) ∧
    ∀ x, IsMaxClearing α (NE K c d) x → (NE K c d).assets x = aE α K c d := by
  have k1 : K + 1 ≠ 0 := by linarith
  have k2 : K + 2 ≠ 0 := by linarith
  have k0 : 0 < K := by linarith
  have u1 : ∀ s : ℝ, α * s / (K + 1) * (K + 1) = α * s := fun s => by field_simp
  have u2 : ∀ s : ℝ, α * s / (K + 2) * (K + 2) = α * s := fun s => by field_simp
  have z4 : share α 4 0 = 0 := by rw [share_lt (by norm_num)]; simp
  have z2 : share α 2 0 = 0 := by rw [share_lt (by norm_num)]; simp
  have o2 : share α 2 2 = 1 := share_ge le_rfl
  have g0 : ∀ s : ℝ, 0 ≤ s → share α 0 (2 + s) = 1 := fun s hs => share_ge (by linarith)
  have g2 : ∀ s : ℝ, 0 ≤ s → share α 2 (2 + s) = 1 := fun s hs => share_ge (by linarith)
  have p1 : share α (K + 1) (K + 2) = 1 := share_ge (by linarith)
  have p2 : share α (K + 1) (K + 1) = 1 := share_ge le_rfl
  have p3 : share α (K + 1) K = α * K / (K + 1) := share_lt (by linarith)
  have p4 : share α (K + 2) (K + 2) = 1 := share_ge le_rfl
  have p5 : share α (K + 2) (K + 1) = α * (K + 1) / (K + 2) := share_lt (by linarith)
  have p6 : share α (K + 2) K = α * K / (K + 2) := share_lt (by linarith)
  have w1 : 0 ≤ K + 1 := by linarith
  have w2 : 0 ≤ K + 2 := by linarith
  have w3 : 0 ≤ α * K := by positivity
  have w4 : 0 ≤ α * (K + 1) := by positivity
  refine solve (validE hK c d) hα (aE α K c d) ?_ ?_ ?_
  · intro i
    cases c <;> cases d <;> fin_cases i <;> simp [aE] <;> linarith
  · intro i
    simp only [totalE]
    cases c <;> cases d <;> fin_cases i <;>
      simp [aE, tE, NE, LE, eE, Fin.sum_univ_succ, z4, z2, o2, g0, g2, p1, p2, p3, p4, p5, p6,
        u1, u2, w1, w2, w3, w4] <;> ring
  · intro b hb h
    simp only [totalE] at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    have q5 := mul_nonneg (share_nonneg hα w1 (hb 5)) w1
    have q6 := mul_nonneg (share_nonneg hα w2 (hb 6)) w2
    cases c <;> cases d <;>
      simp [tE, NE, LE, eE, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 q5 q6 <;>
      simp only [h0, z4, zero_mul, zero_add, add_zero] at h1 h2 h3 h4
    · rw [h1, g2 _ q5] at h3; rw [h2, g2 _ q6] at h4
      norm_num at h3 h4
      rw [h3, h4, o2] at h5 h6
      have e5 : b 5 = K + 2 := by linarith
      have e6 : b 6 = K + 2 := by linarith
      rw [e5, p1] at h1; rw [e6, p4] at h2
      ext i; fin_cases i <;> simp [aE] <;> linarith
    · rw [h1, g2 _ q5] at h3
      norm_num at h3 h4
      rw [h3, h4, o2, z2] at h5 h6
      have e5 : b 5 = K + 1 := by linarith
      have e6 : b 6 = K + 1 := by linarith
      rw [e5, p2] at h1; rw [e6, p5, u2] at h2
      ext i; fin_cases i <;> simp [aE] <;> linarith
    · rw [h2, g2 _ q6] at h4
      norm_num at h3 h4
      rw [h3, h4, o2, z2] at h5 h6
      have e5 : b 5 = K + 1 := by linarith
      have e6 : b 6 = K + 1 := by linarith
      rw [e5, p2] at h1; rw [e6, p5, u2] at h2
      ext i; fin_cases i <;> simp [aE] <;> linarith
    · norm_num at h3 h4
      rw [h3, h4, z2] at h5 h6
      have e5 : b 5 = K := by linarith
      have e6 : b 6 = K := by linarith
      rw [e5, p3, u1] at h1; rw [e6, p6, u2] at h2
      ext i; fin_cases i <;> simp [aE] <;> linarith

/-! ### The answers -/

/-- Total assets, no default costs: a network of five banks without an equilibrium. -/
theorem assets_no_default_costs : NoEquilibrium 1 Network.assets (N1 false false) := by
  have hE : ∀ t, Eligible (N1 false false) t ↔ t = (3, 1, 0) ∨ t = (4, 0, 2) := by
    intro t; rw [elig1]; simp
  refine ⟨valid1 _ _, independent_of hE (by decide) (fun c d t => by rw [after1]; exact elig1 c d t)
    (by decide), ?_⟩
  refine circle hE a1 (fun c d => by rw [after1]; exact sol1 c d) fun c d => ?_
  cases c <;> cases d
  · exact Or.inr ⟨true, by norm_num [a1]⟩
  · exact Or.inl ⟨true, by norm_num [a1]⟩
  · exact Or.inl ⟨false, by norm_num [a1]⟩
  · exact Or.inr ⟨false, by norm_num [a1]⟩

/-- Total assets, full default costs: a network of eight banks without an equilibrium. -/
theorem assets_full_default_costs : NoEquilibrium 0 Network.assets (N0 false false) := by
  have hE : ∀ t, Eligible (N0 false false) t ↔ t = (0, 1, 3) ∨ t = (0, 2, 4) := by
    intro t; rw [elig0]; simp
  refine ⟨valid0 _ _, independent_of hE (by decide) (fun c d t => by rw [after0]; exact elig0 c d t)
    (by decide), ?_⟩
  refine circle hE a0 (fun c d => by rw [after0]; exact sol0 c d) fun c d => ?_
  cases c <;> cases d
  · exact Or.inl ⟨true, by norm_num [a0]⟩
  · exact Or.inr ⟨false, by norm_num [a0]⟩
  · exact Or.inr ⟨true, by norm_num [a0]⟩
  · exact Or.inl ⟨false, by norm_num [a0]⟩

/-- Equity, any default cost `α` in `[0, 1)`: a network of seven banks without an equilibrium. -/
theorem equity_default_costs {α K : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hK : 1 < K * (1 - α)) :
    NoEquilibrium α Network.equity (NE K false false) := by
  have hK1 : 1 < K := by nlinarith
  have hE : ∀ t, Eligible (NE K false false) t ↔ t = (0, 1, 3) ∨ t = (0, 2, 4) := by
    intro t; rw [eligE hK1]; simp
  have w3 : 0 ≤ α * K := by nlinarith
  have w4 : 0 ≤ α * (K + 1) := by nlinarith
  refine ⟨validE hK1 _ _, independent_of hE (by decide)
    (fun c d t => by rw [afterE]; exact eligE hK1 c d t) (by decide), ?_⟩
  refine circle hE (fun c d i => max 0 (aE α K c d i - tE K c d i)) (fun c d => ?_) (fun c d => ?_)
  · rw [afterE]
    refine ⟨(solE hα hK1 c d).1, fun x hx => ?_⟩
    funext i
    unfold Network.equity
    rw [(solE hα hK1 c d).2 x hx, totalE]
  · have m : ∀ p q : ℝ, 0 ≤ p → p < q → max 0 p < max 0 q := fun p q hp hq => by
      rw [max_eq_right hp, max_eq_right (hp.trans hq.le)]; exact hq
    cases c <;> cases d
    · refine Or.inl ⟨true, ?_⟩
      show max (0:ℝ) (2 + (K + 1) - 2) < max 0 (2 + (K + 1) - 0)
      exact m _ _ (by linarith) (by linarith)
    · refine Or.inr ⟨false, ?_⟩
      show max (0:ℝ) (2 + α * (K + 1) - 0) < max 0 (2 + (K + 2) - 2)
      exact m _ _ (by linarith) (by nlinarith)
    · refine Or.inr ⟨true, ?_⟩
      show max (0:ℝ) (2 + α * (K + 1) - 2) < max 0 (2 + α * K - 0)
      exact m _ _ (by linarith) (by nlinarith)
    · refine Or.inl ⟨false, ?_⟩
      show max (0:ℝ) (2 + α * K - 0) < max 0 (2 + (K + 1) - 2)
      exact m _ _ (by linarith) (by nlinarith)

/-- Both printed questions are answered no, the second one for every `α` in `[0, 1)`. -/
theorem answers :
    (∀ α : ℝ, α = 0 ∨ α = 1 → ∃ n, ∃ N : Network (Fin n), NoEquilibrium α Network.assets N) ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 → ∃ n, ∃ N : Network (Fin n), NoEquilibrium α Network.equity N) := by
  constructor
  · rintro α (rfl | rfl)
    · exact ⟨8, _, assets_full_default_costs⟩
    · exact ⟨5, _, assets_no_default_costs⟩
  · intro α h0 h1
    refine ⟨7, _, equity_default_costs (K := 2 / (1 - α)) h0 h1 ?_⟩
    rw [div_mul_cancel₀ _ (by linarith)]; norm_num

#print axioms answers

end DebtTransfer
