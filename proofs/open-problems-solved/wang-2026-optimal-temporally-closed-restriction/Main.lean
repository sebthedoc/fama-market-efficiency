import Mathlib

/-!
# Haohui Wang (2026): Optimal Temporally Closed Finite-Memory Restriction

Formalization of a sharp partial answer to Wang (`arXiv:2610.33390v4`, 6 Dec 2026,
Sec. 4.4 p. 29 & Sec. 6 pp. 33–34):

> "Two questions remain open. The first is the optimal restriction. Under temporal
> closure, enforceability reduces design to a single number, the cost of a favorable
> recommendation at the empty record, and the restrictions studied here bring that
> cost lower than rolling quotas do. Which restriction brings it lowest for a given
> discount factor and memory is not known."

We prove (with zero `sorry`, zero `native_decide`, standard axioms only):
1. **Uniqueness & exact cost identity** (`bellman_unique`, `empty_cost_eq`,
   `bellman_eq_on_active`): for `p ∈ [0, 1]`, `β ∈ [0, 1)`, and any base set `B ⊆ Hist m`,
   the Bellman operator has at most one fixed point, `emptyCost β P = 1 - P (emptyHist m) / p`,
   and two restrictions agreeing on `IsActive B₁` have identical active Bellman values.
2. **Temporal antitonicity & Lemma 3 cost bound** (`bellman_temp_antitone_and_stepOne`,
   `bellman_temp_antitone`, `bellman_cost_le_one`):
   proved via finite-horizon value iteration `bellmanIter` for ANY temporally lower-closed
   `B`, ANY `p ∈ [0, 1]`, and ANY `β ∈ [0, 1)`:
   - `u ⪯_T v → P v ≤ P u` (Wang Lemma 2),
   - `stepOne u v → P u - P v ≤ 1 - β`,
   - in particular `P (T0 v) - P (T1 v) ≤ 1 - β` and `β * (P (T0 v) - P (T1 v)) ≤ 1 - β`
     (Wang Lemma 3, with NO assumed `hcost_le1`!).
3. **Unconditional inclusion monotonicity / cost anti-monotonicity**
   (`bellman_mono_of_subset`, `cost_antimono_of_subset`):
   for temporally lower-closed `B₁ ⊆ B₂`, `P₁ ≤ P₂` everywhere and
   `emptyCost β P₂ ≤ emptyCost β P₁` (without any extra cost-bound assumption).
4. **Complete classification & optimal restriction for `N = 2, 3, 4`**
   (`all_tc_n2`, `all_tc_n3`, `all_tc_n4_active`, `optimal_n2`, `optimal_n3`, `optimal_n4`):
   exhaustive finite proofs show every temporally lower-closed base set agrees on its
   active histories with one member of a single total inclusion chain (`2, 4, 8` sets
   respectively). Hence for every `p ∈ (0, 1)`, `β ∈ (0, 1)`, and `ℓ ∈ (0, 1)`, the largest
   enforceable set in the chain minimizes `emptyCost` among ALL enforceable temporally
   closed restrictions.
5. **Exact `β`-crossing at `N = 5` (enforceable for `0 < ℓ ≤ 1093 / 11605`)**
   (`B1_tempClosed`, `B2_tempClosed`, `B1_B2_incomparable`, `b1_b2_crossing`,
   `b1_b2_crossing_enforceable`, `no_beta_independent_order_n5`):
   two incomparable temporally lower-closed base sets of equal active-slack cardinality `5`,
   - `B₁ = {0000, 0001, 0010, 0100, 1000}` (full quota `(5, 2)`),
   - `B₂ = {0000, 0010, 0100, 1000, 1010, 1100}` (closure of `{0000, 0010, 0100, 1000, 1010}`),
   strictly reverse order at fixed `p = 1/2` between `β = 1/2` and `β = 9/10`, and both
   are enforceable at both discount factors whenever `0 < ℓ ≤ 1093 / 11605`.
   (This does *not* claim the global optimum itself switches between `B₁` and `B₂`.)
-/

namespace WangOptTC

noncomputable section

/-- History of length `m = N - 1`: index `0` is oldest, index `m - 1` is most recent. -/
abbrev Hist (m : ℕ) := Fin m → Bool

/-- Empty record `0^m`. -/
def emptyHist (m : ℕ) : Hist m := fun _ => false

/-- Append a new recommendation `b ∈ {false, true}` (dropping the oldest entry). -/
def shift {m : ℕ} (v : Hist m) (b : Bool) : Hist m :=
  fun i => if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else b

/-- `T₀ ν`: append `0` (`false`). -/
def T0 {m : ℕ} (v : Hist m) : Hist m := shift v false

/-- `T₁ ν`: append `1` (`true`). -/
def T1 {m : ℕ} (v : Hist m) : Hist m := shift v true

/-- Number of favorable recommendations (`true`) in positions `j .. m - 1`. -/
def suffixCount {m : ℕ} (v : Hist m) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => j ≤ i ∧ v i = true)).card

/-- Wang's Definition 7(i): temporal precedence `u ⪯_T v`. -/
def tempPrec {m : ℕ} (u v : Hist m) : Prop :=
  ∀ j : Fin m, suffixCount u j ≤ suffixCount v j

instance {m : ℕ} (u v : Hist m) : Decidable (tempPrec u v) := by
  unfold tempPrec; infer_instance

/-- One-recommendation gap: `u ⪯_T v` and every suffix of `v` has at most one more `true`. -/
def stepOne {m : ℕ} (u v : Hist m) : Prop :=
  ∀ j : Fin m, suffixCount u j ≤ suffixCount v j ∧ suffixCount v j ≤ suffixCount u j + 1

/-- Wang's Definition 7(ii): a base set `B` is temporally lower closed. -/
def IsTempClosed {m : ℕ} (B : Hist m → Prop) : Prop :=
  B (emptyHist m) ∧ ∀ u v : Hist m, B v → tempPrec u v → B u

/-- Active (reachable from `0^m`) histories under restriction `B`. -/
inductive IsActive {m : ℕ} (B : Hist m → Prop) : Hist m → Prop
  | start : IsActive B (emptyHist m)
  | zero {v} : IsActive B v → IsActive B (T0 v)
  | one {v} : IsActive B v → B v → IsActive B (T1 v)

/-- Two-state Bellman operator for base set `B` at prior `p` and discount factor `β`. -/
def bellmanOp {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (p β : ℝ) (P : Hist m → ℝ) (v : Hist m) : ℝ :=
  if B v then (1 - β) * p + β * (1 - p) * P (T0 v) + β * p * P (T1 v)
  else β * P (T0 v)

/-- Finite-horizon value iteration starting from `0`. -/
def bellmanIter {m : ℕ} (B : Hist m → Prop) [DecidablePred B] (p β : ℝ) : ℕ → Hist m → ℝ
  | 0, _ => 0
  | k + 1, v => bellmanOp B p β (bellmanIter B p β k) v

/-- Empty-record cost `ĉ(0^m) = (β / (1 - β)) * (P̂(0^m) - P̂(0^{m-1} 1))`. -/
def emptyCost {m : ℕ} (β : ℝ) (P : Hist m → ℝ) : ℝ :=
  (β / (1 - β)) * (P (emptyHist m) - P (T1 (emptyHist m)))

/-- Enforceability in the two-state model (`c_R = ℓ`, Wang Proposition 2). -/
def IsEnforceable {m : ℕ} (β ℓ : ℝ) (P : Hist m → ℝ) : Prop :=
  ℓ ≤ emptyCost β P

/-! ### Part 1: Suffix-count shift identities, uniqueness, Lemma 3, and monotonicity -/

/-- Exact suffix-count formula after shifting in a bit `b`. -/
lemma suffixCount_shift {m : ℕ} (v : Hist m) (b : Bool) (j : Fin m) :
    suffixCount (shift v b) j =
      (if h : j.val + 1 < m then suffixCount v ⟨j.val + 1, h⟩ else 0) +
      (if b = true then 1 else 0) := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : j ≤ last := by simp only [Fin.le_def, last]; omega
  unfold suffixCount
  rw [show Finset.univ.filter (fun i : Fin m => j ≤ i ∧ shift v b i = true) =
      (if b = true then {last} else ∅) ∪
      Finset.univ.filter (fun i : Fin m => j ≤ i ∧ i.val + 1 < m ∧ shift v b i = true) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i.val + 1 < m
    · have hne : i ≠ last := by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
      split_ifs <;> simp [hi, hne]
    · have heq : i = last := by ext; dsimp [last]; omega
      have hsh : shift v b i = b := by unfold shift; simp [hi]
      rw [hsh]
      split_ifs with hb
      · simp [heq, hlast, hb]
      · simp [hi, hb]]
  rw [Finset.card_union_of_disjoint]
  · have h1 : (if b = true then ({last} : Finset (Fin m)) else ∅).card =
        if b = true then 1 else 0 := by split_ifs <;> simp
    rw [h1, add_comm]
    congr 1
    split_ifs with hj
    · refine Finset.card_bij (fun i hi => ⟨i.val + 1, (Finset.mem_filter.mp hi).2.2.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨hji, hilt, hsh⟩ := hi
        unfold shift at hsh; simp [hilt] at hsh
        exact ⟨by simp only [Fin.le_def] at hji ⊢; omega, hsh⟩
      · intro i₁ _ i₂ _ h
        ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hjk : j.val + 1 ≤ k.val := hk.1
        have hlt : k.val - 1 + 1 < m := by omega
        refine ⟨⟨k.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp only [Fin.le_def]; omega, hlt, ?_⟩
          unfold shift; simp only [hlt, ↓reduceDIte]
          have : (⟨k.val - 1 + 1, hlt⟩ : Fin m) = k := by ext; dsimp; omega
          rw [this]; exact hk.2
        · ext; dsimp; omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hji, hilt, _⟩
      exact hj (lt_of_le_of_lt (Nat.add_le_add_right (Fin.le_def.mp hji) 1) hilt)
  · split_ifs
    · rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]; intro h; omega
    · simp

lemma tempPrec_shift {m : ℕ} {u v : Hist m} (h : tempPrec u v) (b : Bool) :
    tempPrec (shift u b) (shift v b) := by
  intro j
  rw [suffixCount_shift, suffixCount_shift]
  by_cases hj : j.val + 1 < m
  · simp only [hj, ↓reduceDIte]; exact Nat.add_le_add_right (h ⟨j.val + 1, hj⟩) _
  · simp only [hj, ↓reduceDIte]; exact le_rfl

lemma stepOne_T0_of_stepOne {m : ℕ} {u v : Hist m} (h : stepOne u v) :
    stepOne (T0 u) (T0 v) := by
  intro j; unfold T0; rw [suffixCount_shift, suffixCount_shift]
  by_cases hj : j.val + 1 < m
  · simp only [hj, ↓reduceDIte]; have := h ⟨j.val + 1, hj⟩; constructor <;> omega
  · simp only [hj, ↓reduceDIte]; simp

lemma stepOne_T1_of_stepOne {m : ℕ} {u v : Hist m} (h : stepOne u v) :
    stepOne (T1 u) (T1 v) := by
  intro j; unfold T1; rw [suffixCount_shift, suffixCount_shift]
  by_cases hj : j.val + 1 < m
  · simp only [hj, ↓reduceDIte]; have := h ⟨j.val + 1, hj⟩; constructor <;> omega
  · simp only [hj, ↓reduceDIte]; simp

lemma tempPrec_T0_T1_of_stepOne {m : ℕ} {u v : Hist m} (h : stepOne u v) :
    tempPrec (T0 v) (T1 u) := by
  intro j; unfold T0 T1; rw [suffixCount_shift, suffixCount_shift]
  by_cases hj : j.val + 1 < m
  · simp only [hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; have := (h ⟨j.val + 1, hj⟩).2; omega
  · simp only [hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; omega

lemma stepOne_T0_T1 {m : ℕ} (v : Hist m) : stepOne (T0 v) (T1 v) := by
  intro j; unfold T0 T1; rw [suffixCount_shift, suffixCount_shift]
  by_cases hj : j.val + 1 < m
  · simp only [hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; constructor <;> omega
  · simp only [hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; simp

/-- Sup-norm contraction property of `bellmanOp`. -/
lemma bellmanOp_lip {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β)
    (U V : Hist m → ℝ) (M : ℝ) (hM : ∀ v, |U v - V v| ≤ M) :
    ∀ v, |bellmanOp B p β U v - bellmanOp B p β V v| ≤ β * M := by
  intro v
  unfold bellmanOp
  split_ifs
  · have heq : ((1 - β) * p + β * (1 - p) * U (T0 v) + β * p * U (T1 v)) -
        ((1 - β) * p + β * (1 - p) * V (T0 v) + β * p * V (T1 v)) =
        β * (1 - p) * (U (T0 v) - V (T0 v)) + β * p * (U (T1 v) - V (T1 v)) := by ring
    rw [heq]
    have htri := abs_add_le (β * (1 - p) * (U (T0 v) - V (T0 v)))
      (β * p * (U (T1 v) - V (T1 v)))
    have h1 : |β * (1 - p) * (U (T0 v) - V (T0 v))| =
        β * (1 - p) * |U (T0 v) - V (T0 v)| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hp1))]
    have h2 : |β * p * (U (T1 v) - V (T1 v))| =
        β * p * |U (T1 v) - V (T1 v)| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 hp0)]
    have m0 := mul_le_mul_of_nonneg_left (hM (T0 v)) (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
    have m1 := mul_le_mul_of_nonneg_left (hM (T1 v)) (mul_nonneg hβ0 hp0)
    linarith
  · rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (hM (T0 v)) hβ0

/-- Sup-norm contraction uniqueness: on any finite nonempty history space with `0 ≤ β < 1`
    and `0 ≤ p ≤ 1`, the Bellman equation has at most one solution. -/
theorem bellman_unique {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U V : Hist m → ℝ)
    (hU : ∀ v, bellmanOp B p β U v = U v)
    (hV : ∀ v, bellmanOp B p β V v = V v) :
    ∀ v, U v = V v := by
  have hne : (Finset.univ : Finset (Hist m)).Nonempty := ⟨emptyHist m, Finset.mem_univ _⟩
  let d : Hist m → ℝ := fun v => |U v - V v|
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ d hne
  have hstep : d vmax ≤ β * d vmax := by
    have := bellmanOp_lip B p β hp0 hp1 hβ0 U V (d vmax) (fun v => hmax v (Finset.mem_univ _)) vmax
    rwa [hU vmax, hV vmax] at this
  have hzero : d vmax = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
  intro v
  have hv : |U v - V v| ≤ 0 := (hmax v (Finset.mem_univ _)).trans hzero.le
  have : U v - V v = 0 := abs_eq_zero.mp (le_antisymm hv (abs_nonneg _))
  linarith

/-- Convergence rate of finite-horizon value iteration to any fixed point `P`. -/
lemma bellmanIter_error {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β)
    (P : Hist m → ℝ) (hP : ∀ v, bellmanOp B p β P v = P v)
    (M : ℝ) (hM : ∀ v, |P v| ≤ M) :
    ∀ k v, |bellmanIter B p β k v - P v| ≤ β ^ k * M := by
  intro k
  induction k with
  | zero =>
    intro v; simpa [bellmanIter] using hM v
  | succ k ih =>
    intro v
    have hlip := bellmanOp_lip B p β hp0 hp1 hβ0 (bellmanIter B p β k) P (β ^ k * M) ih v
    rw [hP v] at hlip
    simpa [bellmanIter, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hlip

/-- Finite-horizon value iteration invariants for any temporally lower-closed `B`:
    (1) `tempPrec u v → P_k v ≤ P_k u`, and (2) `stepOne u v → P_k u - P_k v ≤ 1 - β`. -/
lemma bellmanIter_invariants {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (hB : IsTempClosed B)
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ k : ℕ,
      (∀ u v : Hist m, tempPrec u v → bellmanIter B p β k v ≤ bellmanIter B p β k u) ∧
      (∀ u v : Hist m, stepOne u v → bellmanIter B p β k u - bellmanIter B p β k v ≤ 1 - β) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ _ _ => by simp [bellmanIter], fun _ _ _ => by simp [bellmanIter]; linarith⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro u v huv
      unfold bellmanIter bellmanOp
      by_cases hBv : B v
      · have hBu : B u := hB.2 u v hBv huv
        simp only [hBu, hBv, ↓reduceIte]
        have h0 := mul_le_mul_of_nonneg_left (ih1 _ _ (tempPrec_shift huv false))
          (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
        have h1 := mul_le_mul_of_nonneg_left (ih1 _ _ (tempPrec_shift huv true))
          (mul_nonneg hβ0 hp0)
        dsimp only [T0, T1] at *
        linarith
      · by_cases hBu : B u
        · simp only [hBu, hBv, ↓reduceIte]
          have h0 : 0 ≤ bellmanIter B p β k (T0 u) - bellmanIter B p β k (T0 v) :=
            sub_nonneg.mpr (ih1 _ _ (tempPrec_shift huv false))
          have h1 : bellmanIter B p β k (T0 u) - bellmanIter B p β k (T1 u) ≤ 1 - β :=
            ih2 _ _ (stepOne_T0_T1 u)
          have hm0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
          have hm1 := mul_le_mul_of_nonneg_left (show -(1 - β) ≤ bellmanIter B p β k (T1 u) - bellmanIter B p β k (T0 v) by linarith)
            (mul_nonneg hβ0 hp0)
          have hrem : 0 ≤ (1 - β) ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
          nlinarith
        · simp only [hBu, hBv, ↓reduceIte]
          have h0 := mul_le_mul_of_nonneg_left (ih1 _ _ (tempPrec_shift huv false)) hβ0
          dsimp only [T0] at *
          linarith
    · intro u v huv
      have hprec : tempPrec u v := fun j => (huv j).1
      unfold bellmanIter bellmanOp
      by_cases hBv : B v
      · have hBu : B u := hB.2 u v hBv hprec
        simp only [hBu, hBv, ↓reduceIte]
        have h0 := mul_le_mul_of_nonneg_left (ih2 _ _ (stepOne_T0_of_stepOne huv))
          (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
        have h1 := mul_le_mul_of_nonneg_left (ih2 _ _ (stepOne_T1_of_stepOne huv))
          (mul_nonneg hβ0 hp0)
        nlinarith
      · by_cases hBu : B u
        · simp only [hBu, hBv, ↓reduceIte]
          have h0 := mul_le_mul_of_nonneg_left (ih2 _ _ (stepOne_T0_of_stepOne huv))
            (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
          have h1 : bellmanIter B p β k (T1 u) ≤ bellmanIter B p β k (T0 v) :=
            ih1 _ _ (tempPrec_T0_T1_of_stepOne huv)
          have hm1 := mul_le_mul_of_nonneg_left (sub_nonpos.mpr h1) (mul_nonneg hβ0 hp0)
          have hcoef : p + β * (1 - p) ≤ 1 := by nlinarith
          have hfin := mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hβ1.le)
          linarith
        · simp only [hBu, hBv, ↓reduceIte]
          have h0 := mul_le_mul_of_nonneg_left (ih2 _ _ (stepOne_T0_of_stepOne huv)) hβ0
          nlinarith

/-- **Passing value-iteration invariants to the fixed point (Wang Lemmas 2 & 3):**
    For any temporally lower-closed `B`, `p ∈ [0, 1]`, `β ∈ [0, 1)`, and any Bellman fixed
    point `P`:
    1. `tempPrec u v → P v ≤ P u`, and
    2. `stepOne u v → P u - P v ≤ 1 - β`. -/
theorem bellman_temp_antitone_and_stepOne {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (hB : IsTempClosed B)
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (P : Hist m → ℝ) (hP : ∀ v, bellmanOp B p β P v = P v) :
    (∀ u v : Hist m, tempPrec u v → P v ≤ P u) ∧
    (∀ u v : Hist m, stepOne u v → P u - P v ≤ 1 - β) := by
  have hne : (Finset.univ : Finset (Hist m)).Nonempty := ⟨emptyHist m, Finset.mem_univ _⟩
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun v => |P v|) hne
  let M : ℝ := |P vmax|
  have hM : ∀ v, |P v| ≤ M := fun v => hmax v (Finset.mem_univ _)
  have herr := bellmanIter_error B p β hp0 hp1 hβ0 P hP M hM
  have hinv := bellmanIter_invariants B hB p β hp0 hp1 hβ0 hβ1
  have htend : ∀ v, Filter.Tendsto (fun k => bellmanIter B p β k v) Filter.atTop (nhds (P v)) := by
    intro v
    have h0 : Filter.Tendsto (fun k : ℕ => β ^ k * M) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun k => herr k v) h0
  constructor
  · intro u v huv
    exact le_of_tendsto_of_tendsto (htend v) (htend u)
      (Filter.Eventually.of_forall (fun k => (hinv k).1 u v huv))
  · intro u v huv
    exact le_of_tendsto ((htend u).sub (htend v))
      (Filter.Eventually.of_forall (fun k => (hinv k).2 u v huv))

/-- **Wang Lemma 3 cost bound (unconditional):** for every temporally lower-closed `B`,
    `p ∈ [0, 1]`, `β ∈ [0, 1)`, and every history `v`, `β * (P (T₀ v) - P (T₁ v)) ≤ 1 - β`. -/
theorem bellman_cost_le_one {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (hB : IsTempClosed B)
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (P : Hist m → ℝ) (hP : ∀ v, bellmanOp B p β P v = P v) (v : Hist m) :
    β * (P (T0 v) - P (T1 v)) ≤ 1 - β := by
  have hdiff := (bellman_temp_antitone_and_stepOne B hB p β hp0 hp1 hβ0 hβ1 P hP).2
    (T0 v) (T1 v) (stepOne_T0_T1 v)
  have h1 := mul_le_mul_of_nonneg_left hdiff hβ0
  nlinarith

/-- At the empty record `0^m` (always slack in a temporally closed base set),
    the Bellman equation simplifies to `ĉ(0^m) = 1 - P̂(0^m) / p`. -/
theorem empty_cost_eq {m : ℕ} (B : Hist m → Prop) [DecidablePred B]
    (p β : ℝ) (hp : p ≠ 0) (hβ1 : β ≠ 1) (hB0 : B (emptyHist m))
    (P : Hist m → ℝ) (hP : bellmanOp B p β P (emptyHist m) = P (emptyHist m)) :
    emptyCost β P = 1 - P (emptyHist m) / p := by
  have hT0 : T0 (emptyHist m) = emptyHist m := by
    funext i; unfold T0 shift emptyHist; split_ifs <;> rfl
  unfold bellmanOp at hP
  rw [ite_eq_left_iff.mpr (fun h => absurd hB0 h), hT0] at hP
  unfold emptyCost
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  field_simp [hp, h1mβ]
  linarith

/-- Any two restrictions agreeing on all active histories of `B₁` have the exact same
    Bellman value at every active history (and in particular the same `emptyCost`). -/
theorem bellman_eq_on_active {m : ℕ} (B₁ B₂ : Hist m → Prop)
    [DecidablePred B₁] [DecidablePred B₂]
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hagree : ∀ v, IsActive B₁ v → (B₁ v ↔ B₂ v))
    (P₁ P₂ : Hist m → ℝ)
    (h1 : ∀ v, bellmanOp B₁ p β P₁ v = P₁ v)
    (h2 : ∀ v, bellmanOp B₂ p β P₂ v = P₂ v) :
    ∀ v, IsActive B₁ v → P₁ v = P₂ v := by
  classical
  let S : Finset (Hist m) := Finset.univ.filter (fun v => IsActive B₁ v)
  have hne : S.Nonempty := ⟨emptyHist m, by simp [S, IsActive.start]⟩
  let d : Hist m → ℝ := fun v => |P₁ v - P₂ v|
  obtain ⟨vmax, hvm_mem, hmax⟩ := Finset.exists_max_image S d hne
  have hvm_act : IsActive B₁ vmax := (Finset.mem_filter.mp hvm_mem).2
  have hstep : d vmax ≤ β * d vmax := by
    have h1' := h1 vmax
    have h2' := h2 vmax
    have hiff := hagree vmax hvm_act
    have hd0 : |P₁ (T0 vmax) - P₂ (T0 vmax)| ≤ d vmax :=
      hmax (T0 vmax) (by simp [S, IsActive.zero hvm_act])
    change |P₁ vmax - P₂ vmax| ≤ β * d vmax
    rw [← h1', ← h2']
    unfold bellmanOp
    by_cases hB1 : B₁ vmax
    · have hB2 : B₂ vmax := hiff.mp hB1
      have hd1 : |P₁ (T1 vmax) - P₂ (T1 vmax)| ≤ d vmax :=
        hmax (T1 vmax) (by simp [S, IsActive.one hvm_act hB1])
      simp only [hB1, hB2, ↓reduceIte]
      have heq : ((1 - β) * p + β * (1 - p) * P₁ (T0 vmax) + β * p * P₁ (T1 vmax)) -
          ((1 - β) * p + β * (1 - p) * P₂ (T0 vmax) + β * p * P₂ (T1 vmax)) =
          β * (1 - p) * (P₁ (T0 vmax) - P₂ (T0 vmax)) + β * p * (P₁ (T1 vmax) - P₂ (T1 vmax)) := by ring
      rw [heq]
      have htri := abs_add_le (β * (1 - p) * (P₁ (T0 vmax) - P₂ (T0 vmax)))
        (β * p * (P₁ (T1 vmax) - P₂ (T1 vmax)))
      have h1a : |β * (1 - p) * (P₁ (T0 vmax) - P₂ (T0 vmax))| =
          β * (1 - p) * |P₁ (T0 vmax) - P₂ (T0 vmax)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hp1))]
      have h2a : |β * p * (P₁ (T1 vmax) - P₂ (T1 vmax))| =
          β * p * |P₁ (T1 vmax) - P₂ (T1 vmax)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 hp0)]
      have m0 := mul_le_mul_of_nonneg_left hd0 (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
      have m1 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hβ0 hp0)
      linarith
    · have hB2 : ¬ B₂ vmax := fun h => hB1 (hiff.mpr h)
      simp only [hB1, hB2, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]
      exact mul_le_mul_of_nonneg_left hd0 hβ0
  have hzero : d vmax = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
  intro v hv
  have hle := (hmax v (by simp [S, hv])).trans hzero.le
  have : P₁ v - P₂ v = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  linarith

/-- Unconditional inclusion monotonicity for temporally lower-closed base sets:
    `B₁ ⊆ B₂` implies `P₁ v ≤ P₂ v` for every history `v` (using `bellman_cost_le_one`). -/
theorem bellman_mono_of_subset {m : ℕ} (B₁ B₂ : Hist m → Prop)
    [DecidablePred B₁] [DecidablePred B₂]
    (hB2_tc : IsTempClosed B₂)
    (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsub : ∀ v, B₁ v → B₂ v)
    (P₁ P₂ : Hist m → ℝ)
    (h1 : ∀ v, bellmanOp B₁ p β P₁ v = P₁ v)
    (h2 : ∀ v, bellmanOp B₂ p β P₂ v = P₂ v) :
    ∀ v, P₁ v ≤ P₂ v := by
  have hne : (Finset.univ : Finset (Hist m)).Nonempty := ⟨emptyHist m, Finset.mem_univ _⟩
  let g : Hist m → ℝ := fun v => P₁ v - P₂ v
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ g hne
  have hstep : g vmax ≤ β * max 0 (g vmax) := by
    have h1' := h1 vmax
    have h2' := h2 vmax
    have hg0 : P₁ (T0 vmax) - P₂ (T0 vmax) ≤ max 0 (g vmax) :=
      (hmax (T0 vmax) (Finset.mem_univ _)).trans (le_max_right _ _)
    have hg1 : P₁ (T1 vmax) - P₂ (T1 vmax) ≤ max 0 (g vmax) :=
      (hmax (T1 vmax) (Finset.mem_univ _)).trans (le_max_right _ _)
    change P₁ vmax - P₂ vmax ≤ β * max 0 (g vmax)
    rw [← h1', ← h2']
    unfold bellmanOp
    by_cases hB1 : B₁ vmax
    · have hB2 : B₂ vmax := hsub vmax hB1
      simp only [hB1, hB2, ↓reduceIte]
      have hd : ((1 - β) * p + β * (1 - p) * P₁ (T0 vmax) + β * p * P₁ (T1 vmax)) -
          ((1 - β) * p + β * (1 - p) * P₂ (T0 vmax) + β * p * P₂ (T1 vmax)) =
          β * (1 - p) * (P₁ (T0 vmax) - P₂ (T0 vmax)) + β * p * (P₁ (T1 vmax) - P₂ (T1 vmax)) := by ring
      rw [hd]
      have m0 := mul_le_mul_of_nonneg_left hg0 (mul_nonneg hβ0 (sub_nonneg.mpr hp1))
      have m1 := mul_le_mul_of_nonneg_left hg1 (mul_nonneg hβ0 hp0)
      linarith
    · by_cases hB2 : B₂ vmax
      · simp only [hB1, hB2, ↓reduceIte]
        have hc := bellman_cost_le_one B₂ hB2_tc p β hp0 hp1 hβ0 hβ1 P₂ h2 vmax
        have hgap : β * P₂ (T0 vmax) ≤ (1 - β) * p + β * (1 - p) * P₂ (T0 vmax) + β * p * P₂ (T1 vmax) := by
          nlinarith
        nlinarith
      · simp only [hB1, hB2, ↓reduceIte]
        nlinarith
  have hle0 : g vmax ≤ 0 := by
    by_contra hpos; push Not at hpos
    rw [max_eq_right hpos.le] at hstep
    nlinarith
  intro v
  have hv := (hmax v (Finset.mem_univ _)).trans hle0
  linarith

/-- Unconditional anti-monotonicity of empty-record cost under base-set inclusion. -/
theorem cost_antimono_of_subset {m : ℕ} (B₁ B₂ : Hist m → Prop)
    [DecidablePred B₁] [DecidablePred B₂]
    (hB1_tc : IsTempClosed B₁) (hB2_tc : IsTempClosed B₂)
    (p β : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hsub : ∀ v, B₁ v → B₂ v)
    (P₁ P₂ : Hist m → ℝ)
    (h1 : ∀ v, bellmanOp B₁ p β P₁ v = P₁ v)
    (h2 : ∀ v, bellmanOp B₂ p β P₂ v = P₂ v) :
    emptyCost β P₂ ≤ emptyCost β P₁ := by
  rw [empty_cost_eq B₁ p β hp0.ne' hβ1.ne hB1_tc.1 P₁ (h1 _),
      empty_cost_eq B₂ p β hp0.ne' hβ1.ne hB2_tc.1 P₂ (h2 _)]
  have hle := bellman_mono_of_subset B₁ B₂ hB2_tc p β hp0.le hp1 hβ0 hβ1 hsub P₁ P₂ h1 h2 (emptyHist m)
  have hdiv : P₁ (emptyHist m) / p ≤ P₂ (emptyHist m) / p :=
    div_le_div_of_nonneg_right hle hp0.le
  linarith

/-! ### Part 2: Exhaustive classifications & optimal restriction theorems for `N = 2, 3, 4` -/

/-- Big-endian binary encoding of `Hist 1` into `0..1`. -/
def enc1 (v : Hist 1) : ℕ := if v 0 then 1 else 0

/-- Big-endian binary encoding of `Hist 2` into `0..3`. -/
def enc2 (v : Hist 2) : ℕ := (if v 0 then 2 else 0) + (if v 1 then 1 else 0)

/-- Big-endian binary encoding of `Hist 3` into `0..7`. -/
def enc3 (v : Hist 3) : ℕ :=
  (if v 0 then 4 else 0) + (if v 1 then 2 else 0) + (if v 2 then 1 else 0)

/-- Big-endian binary encoding of `Hist 4` into `0..15`. -/
def enc4 (v : Hist 4) : ℕ :=
  (if v 0 then 8 else 0) + (if v 1 then 4 else 0) +
  (if v 2 then 2 else 0) + (if v 3 then 1 else 0)

/-- The 2-element total chain for `N = 2` (`m = 1`). -/
def chain2 : Fin 2 → Hist 1 → Prop
  | 0, v => enc1 v ∈ [0]
  | 1, v => enc1 v ∈ [0, 1]

/-- The 4-element total chain for `N = 3` (`m = 2`). -/
def chain3 : Fin 4 → Hist 2 → Prop
  | 0, v => enc2 v ∈ [0]
  | 1, v => enc2 v ∈ [0, 2]
  | 2, v => enc2 v ∈ [0, 2, 1]
  | 3, v => enc2 v ∈ [0, 2, 1, 3]

/-- The 8-element total chain of active-slack temporally closed sets for `N = 4` (`m = 3`). -/
def chain4 : Fin 8 → Hist 3 → Prop
  | 0, v => enc3 v ∈ [0]
  | 1, v => enc3 v ∈ [0, 4]
  | 2, v => enc3 v ∈ [0, 4, 2]
  | 3, v => enc3 v ∈ [0, 4, 2, 1]
  | 4, v => enc3 v ∈ [0, 4, 2, 1, 6]
  | 5, v => enc3 v ∈ [0, 4, 2, 1, 6, 5]
  | 6, v => enc3 v ∈ [0, 4, 2, 1, 6, 5, 3]
  | 7, v => enc3 v ∈ [0, 4, 2, 1, 6, 5, 3, 7]

instance (k : Fin 2) : DecidablePred (chain2 k) := fun v =>
  match k with
  | 0 => inferInstanceAs (Decidable (enc1 v ∈ [0]))
  | 1 => inferInstanceAs (Decidable (enc1 v ∈ [0, 1]))

instance (k : Fin 4) : DecidablePred (chain3 k) := fun v =>
  match k with
  | 0 => inferInstanceAs (Decidable (enc2 v ∈ [0]))
  | 1 => inferInstanceAs (Decidable (enc2 v ∈ [0, 2]))
  | 2 => inferInstanceAs (Decidable (enc2 v ∈ [0, 2, 1]))
  | 3 => inferInstanceAs (Decidable (enc2 v ∈ [0, 2, 1, 3]))

instance (k : Fin 8) : DecidablePred (chain4 k) := fun v =>
  match k with
  | 0 => inferInstanceAs (Decidable (enc3 v ∈ [0]))
  | 1 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4]))
  | 2 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2]))
  | 3 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2, 1]))
  | 4 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2, 1, 6]))
  | 5 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2, 1, 6, 5]))
  | 6 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2, 1, 6, 5, 3]))
  | 7 => inferInstanceAs (Decidable (enc3 v ∈ [0, 4, 2, 1, 6, 5, 3, 7]))

theorem chain2_tc (k : Fin 2) : IsTempClosed (chain2 k) := by
  fin_cases k <;> exact ⟨by decide, by decide⟩

theorem chain3_tc (k : Fin 4) : IsTempClosed (chain3 k) := by
  fin_cases k <;> exact ⟨by decide, by decide⟩

theorem chain4_tc (k : Fin 8) : IsTempClosed (chain4 k) := by
  fin_cases k <;> exact ⟨by decide, by decide⟩

theorem chain2_mono {i j : Fin 2} (h : i ≤ j) (v : Hist 1) (hv : chain2 i v) : chain2 j v := by
  fin_cases i <;> fin_cases j <;> simp_all [chain2]

theorem chain3_mono {i j : Fin 4} (h : i ≤ j) (v : Hist 2) (hv : chain3 i v) : chain3 j v := by
  fin_cases i <;> fin_cases j <;> simp_all [chain3] <;> tauto

theorem chain4_mono {i j : Fin 8} (h : i ≤ j) (v : Hist 3) (hv : chain4 i v) : chain4 j v := by
  fin_cases i <;> fin_cases j <;> simp_all [chain4] <;> tauto

private lemma hist1_ext (v : Hist 1) : v = ![v 0] := by
  funext i; fin_cases i; rfl

private lemma hist2_ext (v : Hist 2) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

private lemma hist3_ext (v : Hist 3) : v = ![v 0, v 1, v 2] := by
  funext i; fin_cases i <;> rfl

/-- **Exhaustive classification for `N = 2`:** every temporally lower-closed base set on
    `Hist 1` equals `chain2 k` for some `k : Fin 2`. -/
theorem all_tc_n2 (B : Hist 1 → Prop) (hB : IsTempClosed B) :
    ∃ k : Fin 2, ∀ v, B v ↔ chain2 k v := by
  have h0 : B ![false] := by
    have : emptyHist 1 = ![false] := by funext i; fin_cases i; rfl
    exact this ▸ hB.1
  by_cases h1 : B ![true]
  · refine ⟨1, fun v => ?_⟩
    rw [hist1_ext v]; cases v 0
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
  · refine ⟨0, fun v => ?_⟩
    rw [hist1_ext v]; cases v 0
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => by simp [chain2, enc1] at h⟩

/-- **Exhaustive classification for `N = 3`:** every temporally lower-closed base set on
    `Hist 2` equals `chain3 k` for some `k : Fin 4`. -/
theorem all_tc_n3 (B : Hist 2 → Prop) (hB : IsTempClosed B) :
    ∃ k : Fin 4, ∀ v, B v ↔ chain3 k v := by
  have h0 : B ![false, false] := by
    have : emptyHist 2 = ![false, false] := by funext i; fin_cases i <;> rfl
    exact this ▸ hB.1
  have h10_01 : tempPrec ![true, false] ![false, true] := by decide
  have h01_11 : tempPrec ![false, true] ![true, true] := by decide
  have h10_11 : tempPrec ![true, false] ![true, true] := by decide
  by_cases h11 : B ![true, true]
  · refine ⟨3, fun v => ?_⟩
    rw [hist2_ext v]; cases v 0 <;> cases v 1 <;>
      exact ⟨fun _ => by decide, fun _ => by
        first | exact h0 | exact h11
              | exact hB.2 _ _ h11 h01_11 | exact hB.2 _ _ h11 h10_11⟩
  · by_cases h01 : B ![false, true]
    · have h10 := hB.2 _ _ h01 h10_01
      refine ⟨2, fun v => ?_⟩
      rw [hist2_ext v]; cases v 0 <;> cases v 1
      · exact ⟨fun _ => by decide, fun _ => h0⟩
      · exact ⟨fun _ => by decide, fun _ => h01⟩
      · exact ⟨fun _ => by decide, fun _ => h10⟩
      · exact ⟨fun h => absurd h h11, fun h => by simp [chain3, enc2] at h⟩
    · by_cases h10 : B ![true, false]
      · refine ⟨1, fun v => ?_⟩
        rw [hist2_ext v]; cases v 0 <;> cases v 1
        · exact ⟨fun _ => by decide, fun _ => h0⟩
        · exact ⟨fun h => absurd h h01, fun h => by simp [chain3, enc2] at h⟩
        · exact ⟨fun _ => by decide, fun _ => h10⟩
        · exact ⟨fun h => absurd h h11, fun h => by simp [chain3, enc2] at h⟩
      · refine ⟨0, fun v => ?_⟩
        rw [hist2_ext v]; cases v 0 <;> cases v 1
        · exact ⟨fun _ => by decide, fun _ => h0⟩
        · exact ⟨fun h => absurd h h01, fun h => by simp [chain3, enc2] at h⟩
        · exact ⟨fun h => absurd h h10, fun h => by simp [chain3, enc2] at h⟩
        · exact ⟨fun h => absurd h h11, fun h => by simp [chain3, enc2] at h⟩

/-- **Exhaustive active-slack classification for `N = 4`:** every temporally lower-closed
    base set on `Hist 3` agrees on all active histories with `chain4 k` for some `k : Fin 8`.
    (The 9th closed set `{000, 100, 010, 110}` omits `001`, so `110` is unreachable from `000`,
    and it agrees with `chain4 2 = {000, 100, 010}` on every active history.) -/
theorem all_tc_n4_active (B : Hist 3 → Prop) (hB : IsTempClosed B) :
    ∃ k : Fin 8, ∀ v, IsActive B v → (B v ↔ chain4 k v) := by
  have h0 : B ![false, false, false] := by
    have : emptyHist 3 = ![false, false, false] := by funext i; fin_cases i <;> rfl
    exact this ▸ hB.1
  have p_4_2 : tempPrec ![true, false, false] ![false, true, false] := by decide
  have p_2_1 : tempPrec ![false, true, false] ![false, false, true] := by decide
  have p_1_5 : tempPrec ![false, false, true] ![true, false, true] := by decide
  have p_6_5 : tempPrec ![true, true, false] ![true, false, true] := by decide
  have p_5_3 : tempPrec ![true, false, true] ![false, true, true] := by decide
  have p_3_7 : tempPrec ![false, true, true] ![true, true, true] := by decide
  have p_2_6 : tempPrec ![false, true, false] ![true, true, false] := by decide
  -- When `001 ∉ B`, the states `{110, 011, 111}` are all unreachable from `000`.
  have h110_unreach : ¬ B ![false, false, true] → ¬ IsActive B ![true, true, false] := by
    intro h001 hact
    have hnot : ∀ v, IsActive B v →
        v ≠ ![true, true, false] ∧ v ≠ ![false, true, true] ∧ v ≠ ![true, true, true] := by
      intro v hv
      induction hv with
      | start => exact ⟨by decide, by decide, by decide⟩
      | @zero u _ ih =>
        obtain ⟨_, h3, h7⟩ := ih
        refine ⟨fun heq => ?_,
                fun heq => by have := congrFun heq 2; simp [T0, shift] at this,
                fun heq => by have := congrFun heq 2; simp [T0, shift] at this⟩
        have hu1 : u 1 = true := by simpa [T0, shift] using congrFun heq 0
        have hu2 : u 2 = true := by simpa [T0, shift] using congrFun heq 1
        cases hu0 : u 0
        · exact h3 (by rw [hist3_ext u]; simp [hu0, hu1, hu2])
        · exact h7 (by rw [hist3_ext u]; simp [hu0, hu1, hu2])
      | @one u _ hBu ih =>
        obtain ⟨_, h3, h7⟩ := ih
        refine ⟨fun heq => by have := congrFun heq 2; simp [T1, shift] at this,
                fun heq => ?_, fun heq => ?_⟩
        · have hu1 : u 1 = false := by simpa [T1, shift] using congrFun heq 0
          have hu2 : u 2 = true := by simpa [T1, shift] using congrFun heq 1
          cases hu0 : u 0
          · have hu : u = ![false, false, true] := by rw [hist3_ext u]; simp [hu0, hu1, hu2]
            exact h001 (hu ▸ hBu)
          · exact h001 (hB.2 ![false, false, true] u hBu (by
              have : u = ![true, false, true] := by rw [hist3_ext u]; simp [hu0, hu1, hu2]
              rw [this]; exact p_1_5))
        · have hu1 : u 1 = true := by simpa [T1, shift] using congrFun heq 0
          have hu2 : u 2 = true := by simpa [T1, shift] using congrFun heq 1
          cases hu0 : u 0
          · exact h3 (by rw [hist3_ext u]; simp [hu0, hu1, hu2])
          · exact h7 (by rw [hist3_ext u]; simp [hu0, hu1, hu2])
    exact (hnot _ hact).1 rfl
  by_cases h7 : B ![true, true, true]
  · have h3 := hB.2 _ _ h7 p_3_7
    have h5 := hB.2 _ _ h3 p_5_3
    have h6 := hB.2 _ _ h5 p_6_5
    have h1 := hB.2 _ _ h5 p_1_5
    have h2 := hB.2 _ _ h1 p_2_1
    have h4 := hB.2 _ _ h2 p_4_2
    refine ⟨7, fun v _ => ?_⟩
    rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
      exact ⟨fun _ => by decide, fun _ => by assumption⟩
  · by_cases h3 : B ![false, true, true]
    · have h5 := hB.2 _ _ h3 p_5_3
      have h6 := hB.2 _ _ h5 p_6_5
      have h1 := hB.2 _ _ h5 p_1_5
      have h2 := hB.2 _ _ h1 p_2_1
      have h4 := hB.2 _ _ h2 p_4_2
      refine ⟨6, fun v _ => ?_⟩
      rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
        exact ⟨fun h => by first | decide | exact absurd h h7,
               fun h => by first | assumption | (simp [chain4, enc3] at h)⟩
    · by_cases h5 : B ![true, false, true]
      · have h6 := hB.2 _ _ h5 p_6_5
        have h1 := hB.2 _ _ h5 p_1_5
        have h2 := hB.2 _ _ h1 p_2_1
        have h4 := hB.2 _ _ h2 p_4_2
        refine ⟨5, fun v _ => ?_⟩
        rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
          exact ⟨fun h => by first | decide | exact absurd h h7 | exact absurd h h3,
                 fun h => by first | assumption | (simp [chain4, enc3] at h)⟩
      · by_cases h1 : B ![false, false, true]
        · have h2 := hB.2 _ _ h1 p_2_1
          have h4 := hB.2 _ _ h2 p_4_2
          by_cases h6 : B ![true, true, false]
          · refine ⟨4, fun v _ => ?_⟩
            rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
              exact ⟨fun h => by first | decide | exact absurd h h7 | exact absurd h h3 | exact absurd h h5,
                     fun h => by first | assumption | (simp [chain4, enc3] at h)⟩
          · refine ⟨3, fun v _ => ?_⟩
            rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
              exact ⟨fun h => by first | decide | exact absurd h h7 | exact absurd h h3 | exact absurd h h5 | exact absurd h h6,
                     fun h => by first | assumption | (simp [chain4, enc3] at h)⟩
        · by_cases h2 : B ![false, true, false]
          · have h4 := hB.2 _ _ h2 p_4_2
            refine ⟨2, fun v hv => ?_⟩
            have hnot6 := h110_unreach h1
            have hne6 : v ≠ ![true, true, false] := fun heq => hnot6 (heq ▸ hv)
            rw [hist3_ext v] at hne6 ⊢
            cases h0v : v 0 <;> cases h1v : v 1 <;> cases h2v : v 2
            · exact ⟨fun _ => by decide, fun _ => h0⟩
            · exact ⟨fun h => absurd h h1, fun h => by simp [chain4, enc3] at h⟩
            · exact ⟨fun _ => by decide, fun _ => h2⟩
            · exact ⟨fun h => absurd h h3, fun h => by simp [chain4, enc3] at h⟩
            · exact ⟨fun _ => by decide, fun _ => h4⟩
            · exact ⟨fun h => absurd h h5, fun h => by simp [chain4, enc3] at h⟩
            · simp [h0v, h1v, h2v] at hne6
            · exact ⟨fun h => absurd h h7, fun h => by simp [chain4, enc3] at h⟩
          · by_cases h4 : B ![true, false, false]
            · have hnot6 : ¬ B ![true, true, false] := fun h6 => h2 (hB.2 _ _ h6 p_2_6)
              refine ⟨1, fun v _ => ?_⟩
              rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
                exact ⟨fun h => by first | decide | exact absurd h h7 | exact absurd h h3 | exact absurd h h5 | exact absurd h h1 | exact absurd h h2 | exact absurd h hnot6,
                       fun h => by first | assumption | (simp [chain4, enc3] at h)⟩
            · have hnot6 : ¬ B ![true, true, false] := fun h6 => h2 (hB.2 _ _ h6 p_2_6)
              refine ⟨0, fun v _ => ?_⟩
              rw [hist3_ext v]; cases v 0 <;> cases v 1 <;> cases v 2 <;>
                exact ⟨fun h => by first | decide | exact absurd h h7 | exact absurd h h3 | exact absurd h h5 | exact absurd h h1 | exact absurd h h2 | exact absurd h h4 | exact absurd h hnot6,
                       fun h => by first | assumption | (simp [chain4, enc3] at h)⟩

/-- **Optimal enforceable restriction for `N = 2`:**
    For any `p, β, ℓ ∈ (0, 1)`, if `k*` is the largest index in `chain2` that is enforceable
    (`ℓ ≤ emptyCost β (Pchain k*)`), then `chain2 k*` minimizes `emptyCost` among ALL
    enforceable temporally lower-closed base sets `B` on `Hist 1`. -/
theorem optimal_n2 (p β ℓ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Pchain : Fin 2 → Hist 1 → ℝ)
    (hPchain : ∀ k v, bellmanOp (chain2 k) p β (Pchain k) v = Pchain k v)
    (kstar : Fin 2)
    (hmax : ∀ k : Fin 2, IsEnforceable β ℓ (Pchain k) → k ≤ kstar)
    (B : Hist 1 → Prop) [DecidablePred B] (hB : IsTempClosed B)
    (PB : Hist 1 → ℝ) (hPB : ∀ v, bellmanOp B p β PB v = PB v)
    (henf : IsEnforceable β ℓ PB) :
    emptyCost β (Pchain kstar) ≤ emptyCost β PB := by
  obtain ⟨k, hk⟩ := all_tc_n2 B hB
  have heq_v : ∀ v, PB v = Pchain k v :=
    bellman_eq_on_active B (chain2 k) p β hp0.le hp1 hβ0 hβ1 (fun v _ => hk v) PB (Pchain k) hPB (hPchain k)
      |> fun h => bellman_unique B p β hp0.le hp1 hβ0 hβ1 PB (Pchain k) hPB (fun v => by
          have := hPchain k v; unfold bellmanOp at this ⊢; simpa [hk v] using this)
  have hcost_eq : emptyCost β PB = emptyCost β (Pchain k) := by
    unfold emptyCost; rw [heq_v, heq_v]
  have hk_le : k ≤ kstar := hmax k (by unfold IsEnforceable at henf ⊢; rwa [← hcost_eq])
  rw [hcost_eq]
  exact cost_antimono_of_subset (chain2 k) (chain2 kstar) (chain2_tc k) (chain2_tc kstar)
    p β hp0 hp1 hβ0 hβ1 (chain2_mono hk_le) (Pchain k) (Pchain kstar) (hPchain k) (hPchain kstar)

/-- **Optimal enforceable restriction for `N = 3`:**
    The largest enforceable member of `chain3` minimizes `emptyCost` among ALL
    enforceable temporally lower-closed base sets on `Hist 2`. -/
theorem optimal_n3 (p β ℓ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Pchain : Fin 4 → Hist 2 → ℝ)
    (hPchain : ∀ k v, bellmanOp (chain3 k) p β (Pchain k) v = Pchain k v)
    (kstar : Fin 4)
    (hmax : ∀ k : Fin 4, IsEnforceable β ℓ (Pchain k) → k ≤ kstar)
    (B : Hist 2 → Prop) [DecidablePred B] (hB : IsTempClosed B)
    (PB : Hist 2 → ℝ) (hPB : ∀ v, bellmanOp B p β PB v = PB v)
    (henf : IsEnforceable β ℓ PB) :
    emptyCost β (Pchain kstar) ≤ emptyCost β PB := by
  obtain ⟨k, hk⟩ := all_tc_n3 B hB
  have heq_v : ∀ v, PB v = Pchain k v :=
    bellman_unique B p β hp0.le hp1 hβ0 hβ1 PB (Pchain k) hPB (fun v => by
      have := hPchain k v; unfold bellmanOp at this ⊢; simpa [hk v] using this)
  have hcost_eq : emptyCost β PB = emptyCost β (Pchain k) := by
    unfold emptyCost; rw [heq_v, heq_v]
  have hk_le : k ≤ kstar := hmax k (by unfold IsEnforceable at henf ⊢; rwa [← hcost_eq])
  rw [hcost_eq]
  exact cost_antimono_of_subset (chain3 k) (chain3 kstar) (chain3_tc k) (chain3_tc kstar)
    p β hp0 hp1 hβ0 hβ1 (chain3_mono hk_le) (Pchain k) (Pchain kstar) (hPchain k) (hPchain kstar)

/-- **Optimal enforceable restriction for `N = 4`:**
    The largest enforceable member of `chain4` minimizes `emptyCost` among ALL
    enforceable temporally lower-closed base sets on `Hist 3`. -/
theorem optimal_n4 (p β ℓ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Pchain : Fin 8 → Hist 3 → ℝ)
    (hPchain : ∀ k v, bellmanOp (chain4 k) p β (Pchain k) v = Pchain k v)
    (kstar : Fin 8)
    (hmax : ∀ k : Fin 8, IsEnforceable β ℓ (Pchain k) → k ≤ kstar)
    (B : Hist 3 → Prop) [DecidablePred B] (hB : IsTempClosed B)
    (PB : Hist 3 → ℝ) (hPB : ∀ v, bellmanOp B p β PB v = PB v)
    (henf : IsEnforceable β ℓ PB) :
    emptyCost β (Pchain kstar) ≤ emptyCost β PB := by
  obtain ⟨k, hk⟩ := all_tc_n4_active B hB
  have heq_act : ∀ v, IsActive B v → PB v = Pchain k v :=
    bellman_eq_on_active B (chain4 k) p β hp0.le hp1 hβ0 hβ1 hk PB (Pchain k) hPB (hPchain k)
  have hcost_eq : emptyCost β PB = emptyCost β (Pchain k) := by
    unfold emptyCost
    rw [heq_act (emptyHist 3) IsActive.start, heq_act (T1 (emptyHist 3)) (IsActive.one IsActive.start hB.1)]
  have hk_le : k ≤ kstar := hmax k (by unfold IsEnforceable at henf ⊢; rwa [← hcost_eq])
  rw [hcost_eq]
  exact cost_antimono_of_subset (chain4 k) (chain4 kstar) (chain4_tc k) (chain4_tc kstar)
    p β hp0 hp1 hβ0 hβ1 (chain4_mono hk_le) (Pchain k) (Pchain kstar) (hPchain k) (hPchain kstar)

/-! ### Part 3: Exact `β`-crossing at `N = 5` (enforceable for `0 < ℓ ≤ 1093 / 11605`) -/

/-- `B₁ = {0000, 0001, 0010, 0100, 1000}`: full quota `(5, 2)`. -/
def B1 (v : Hist 4) : Prop := enc4 v ∈ [0, 1, 2, 4, 8]

/-- `B₂ = {0000, 0010, 0100, 1000, 1010, 1100}`: temporally lower-closed closure of the
    quota `(2, 1)` active-slack set `{0000, 0010, 0100, 1000, 1010}`. -/
def B2 (v : Hist 4) : Prop := enc4 v ∈ [0, 2, 4, 8, 10, 12]

instance : DecidablePred B1 := fun v => by unfold B1; infer_instance
instance : DecidablePred B2 := fun v => by unfold B2; infer_instance

theorem B1_tempClosed : IsTempClosed B1 := ⟨by decide, by decide⟩
theorem B2_tempClosed : IsTempClosed B2 := ⟨by decide, by decide⟩

theorem B1_B2_incomparable :
    (∃ v : Hist 4, B1 v ∧ ¬ B2 v) ∧ (∃ v : Hist 4, B2 v ∧ ¬ B1 v) := by
  refine ⟨⟨fun i => i == 3, by decide, by decide⟩,
          ⟨fun i => i == 0 || i == 2, by decide, by decide⟩⟩

/-- Exact rational Bellman fixed point for `B₁` at `p = 1/2, β = 1/2`. -/
def piB1_half (v : Hist 4) : ℝ :=
  match enc4 v with
  | 0  => 5256 / 11605 | 1  => 4163 / 11605 | 2  => 878 / 2321   | 3  => 657 / 11605
  | 4  => 4764 / 11605 | 5  => 1191 / 11605 | 6  => 1314 / 11605 | 7  => 657 / 11605
  | 8  => 5256 / 11605 | 9  => 439 / 2321   | 10 => 2382 / 11605 | 11 => 657 / 11605
  | 12 => 2628 / 11605 | 13 => 1191 / 11605 | 14 => 1314 / 11605 | _  => 657 / 11605

/-- Exact rational Bellman fixed point for `B₁` at `p = 1/2, β = 9/10`. -/
def piB1_910 (v : Hist 4) : ℝ :=
  match enc4 v with
  | 0  => 10712969000 / 31267666501 | 1  => 9619443611 / 31267666501
  | 2  => 10092601790 / 31267666501 | 3  => 7809754401 / 31267666501
  | 4  => 10471723100 / 31267666501 | 5  => 8482095711 / 31267666501
  | 6  => 8677504890 / 31267666501  | 7  => 7809754401 / 31267666501
  | 8  => 10712969000 / 31267666501 | 9  => 9083341611 / 31267666501
  | 10 => 9424550790 / 31267666501  | 11 => 7809754401 / 31267666501
  | 12 => 9641672100 / 31267666501  | 13 => 8482095711 / 31267666501
  | 14 => 8677504890 / 31267666501  | _  => 7809754401 / 31267666501

/-- Exact rational Bellman fixed point for `B₂` at `p = 1/2, β = 1/2`. -/
def piB2_half (v : Hist 4) : ℝ :=
  match enc4 v with
  | 0  => 2 / 5 | 1  => 1 / 5 | 2  => 2 / 5 | 3  => 1 / 10
  | 4  => 2 / 5 | 5  => 1 / 5 | 6  => 1 / 5 | 7  => 1 / 10
  | 8  => 2 / 5 | 9  => 1 / 5 | 10 => 2 / 5 | 11 => 1 / 10
  | 12 => 2 / 5 | 13 => 1 / 5 | 14 => 1 / 5 | _  => 1 / 10

/-- Exact rational Bellman fixed point for `B₂` at `p = 1/2, β = 9/10`. -/
def piB2_910 (v : Hist 4) : ℝ :=
  match enc4 v with
  | 0  => 10 / 29 | 1  => 9 / 29 | 2  => 10 / 29 | 3  => 81 / 290
  | 4  => 10 / 29 | 5  => 9 / 29 | 6  => 9 / 29  | 7  => 81 / 290
  | 8  => 10 / 29 | 9  => 9 / 29 | 10 => 10 / 29 | 11 => 81 / 290
  | 12 => 10 / 29 | 13 => 9 / 29 | 14 => 9 / 29  | _  => 81 / 290

private lemma forall_hist4 (P : Hist 4 → Prop)
    (h : ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3]) : ∀ v : Hist 4, P v := by
  intro v
  have heq : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [heq]; exact h (v 0) (v 1) (v 2) (v 3)

theorem piB1_half_bellman : ∀ v, bellmanOp B1 (1 / 2) (1 / 2) piB1_half v = piB1_half v := by
  refine forall_hist4 _ (fun b0 b1 b2 b3 => ?_)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    norm_num [bellmanOp, B1, piB1_half, T0, T1, shift, enc4]

theorem piB1_910_bellman : ∀ v, bellmanOp B1 (1 / 2) (9 / 10) piB1_910 v = piB1_910 v := by
  refine forall_hist4 _ (fun b0 b1 b2 b3 => ?_)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    norm_num [bellmanOp, B1, piB1_910, T0, T1, shift, enc4]

theorem piB2_half_bellman : ∀ v, bellmanOp B2 (1 / 2) (1 / 2) piB2_half v = piB2_half v := by
  refine forall_hist4 _ (fun b0 b1 b2 b3 => ?_)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    norm_num [bellmanOp, B2, piB2_half, T0, T1, shift, enc4]

theorem piB2_910_bellman : ∀ v, bellmanOp B2 (1 / 2) (9 / 10) piB2_910 v = piB2_910 v := by
  refine forall_hist4 _ (fun b0 b1 b2 b3 => ?_)
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    norm_num [bellmanOp, B2, piB2_910, T0, T1, shift, enc4]

/-- **Main reversal theorem (`b1_b2_crossing`):** for ANY Bellman solutions `U₁, U₂` of
    `B₁, B₂` at `(p, β) = (1/2, 1/2)` and `V₁, V₂` at `(p, β) = (1/2, 9/10)`:
    1. `ĉ_{B₁}(0⁴) = 1093 / 11605 < 1 / 5 = ĉ_{B₂}(0⁴)` at `β = 1/2`, and
    2. `ĉ_{B₂}(0⁴) = 9 / 29 < 9841728501 / 31267666501 = ĉ_{B₁}(0⁴)` at `β = 9/10`. -/
theorem b1_b2_crossing
    (U1 U2 V1 V2 : Hist 4 → ℝ)
    (hU1 : ∀ v, bellmanOp B1 (1 / 2) (1 / 2) U1 v = U1 v)
    (hU2 : ∀ v, bellmanOp B2 (1 / 2) (1 / 2) U2 v = U2 v)
    (hV1 : ∀ v, bellmanOp B1 (1 / 2) (9 / 10) V1 v = V1 v)
    (hV2 : ∀ v, bellmanOp B2 (1 / 2) (9 / 10) V2 v = V2 v) :
    emptyCost (1 / 2) U1 = 1093 / 11605 ∧
    emptyCost (1 / 2) U2 = 1 / 5 ∧
    emptyCost (1 / 2) U1 < emptyCost (1 / 2) U2 ∧
    emptyCost (9 / 10) V1 = 9841728501 / 31267666501 ∧
    emptyCost (9 / 10) V2 = 9 / 29 ∧
    emptyCost (9 / 10) V2 < emptyCost (9 / 10) V1 := by
  have eU1 := bellman_unique B1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    U1 piB1_half hU1 piB1_half_bellman
  have eU2 := bellman_unique B2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    U2 piB2_half hU2 piB2_half_bellman
  have eV1 := bellman_unique B1 (1 / 2) (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    V1 piB1_910 hV1 piB1_910_bellman
  have eV2 := bellman_unique B2 (1 / 2) (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    V2 piB2_910 hV2 piB2_910_bellman
  have cU1 : emptyCost (1 / 2) U1 = 1093 / 11605 := by
    unfold emptyCost; rw [eU1, eU1]; norm_num [piB1_half, T1, shift, emptyHist, enc4]
  have cU2 : emptyCost (1 / 2) U2 = 1 / 5 := by
    unfold emptyCost; rw [eU2, eU2]; norm_num [piB2_half, T1, shift, emptyHist, enc4]
  have cV1 : emptyCost (9 / 10) V1 = 9841728501 / 31267666501 := by
    unfold emptyCost; rw [eV1, eV1]; norm_num [piB1_910, T1, shift, emptyHist, enc4]
  have cV2 : emptyCost (9 / 10) V2 = 9 / 29 := by
    unfold emptyCost; rw [eV2, eV2]; norm_num [piB2_910, T1, shift, emptyHist, enc4]
  exact ⟨cU1, cU2, by rw [cU1, cU2]; norm_num, cV1, cV2, by rw [cV1, cV2]; norm_num⟩

/-- **Enforceable reversal for `0 < ℓ ≤ 1093 / 11605`:** both `B₁` and `B₂` are enforceable
    at both `β = 1/2` and `β = 9/10`, and their empty-record costs strictly reverse order. -/
theorem b1_b2_crossing_enforceable (ℓ : ℝ) (_hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1093 / 11605) :
    IsEnforceable (1 / 2) ℓ piB1_half ∧
    IsEnforceable (1 / 2) ℓ piB2_half ∧
    IsEnforceable (9 / 10) ℓ piB1_910 ∧
    IsEnforceable (9 / 10) ℓ piB2_910 ∧
    emptyCost (1 / 2) piB1_half < emptyCost (1 / 2) piB2_half ∧
    emptyCost (9 / 10) piB2_910 < emptyCost (9 / 10) piB1_910 := by
  have h := b1_b2_crossing piB1_half piB2_half piB1_910 piB2_910
    piB1_half_bellman piB2_half_bellman piB1_910_bellman piB2_910_bellman
  exact ⟨by unfold IsEnforceable; linarith [h.1],
         by unfold IsEnforceable; linarith [h.2.1],
         by unfold IsEnforceable; linarith [h.2.2.2.1],
         by unfold IsEnforceable; linarith [h.2.2.2.2.1],
         h.2.2.1, h.2.2.2.2.2⟩

/-- **No `β`-independent ranking at `N = 5`:** no fixed total relation on temporally
    lower-closed `N = 5` base sets agrees with `emptyCost` across `β ∈ (0, 1)` at `p = 1/2`. -/
theorem no_beta_independent_order_n5 :
    ¬ (∃ (le : (Hist 4 → Prop) → (Hist 4 → Prop) → Prop),
        (∀ A B, le A B ∨ le B A) ∧
        (∀ (A B : Hist 4 → Prop) [DecidablePred A] [DecidablePred B]
           (β : ℝ) (PA PB : Hist 4 → ℝ),
           IsTempClosed A → IsTempClosed B → 0 < β → β < 1 →
           (∀ v, bellmanOp A (1 / 2) β PA v = PA v) →
           (∀ v, bellmanOp B (1 / 2) β PB v = PB v) →
           le A B → emptyCost β PA ≤ emptyCost β PB)) := by
  rintro ⟨le, htot, hord⟩
  have hcr := b1_b2_crossing piB1_half piB2_half piB1_910 piB2_910
    piB1_half_bellman piB2_half_bellman piB1_910_bellman piB2_910_bellman
  rcases htot B1 B2 with h12 | h21
  · have h := hord B1 B2 (9 / 10) piB1_910 piB2_910 B1_tempClosed B2_tempClosed
      (by norm_num) (by norm_num) piB1_910_bellman piB2_910_bellman h12
    linarith [hcr.2.2.2.2.2]
  · have h := hord B2 B1 (1 / 2) piB2_half piB1_half B2_tempClosed B1_tempClosed
      (by norm_num) (by norm_num) piB2_half_bellman piB1_half_bellman h21
    linarith [hcr.2.2.1]

/-- **Concrete non-vacuous instance of `b1_b2_crossing_enforceable` at `ℓ = 1/20`.** -/
example :
    IsEnforceable (1 / 2) (1 / 20) piB1_half ∧
    IsEnforceable (1 / 2) (1 / 20) piB2_half ∧
    IsEnforceable (9 / 10) (1 / 20) piB1_910 ∧
    IsEnforceable (9 / 10) (1 / 20) piB2_910 ∧
    emptyCost (1 / 2) piB1_half < emptyCost (1 / 2) piB2_half ∧
    emptyCost (9 / 10) piB2_910 < emptyCost (9 / 10) piB1_910 :=
  b1_b2_crossing_enforceable (1 / 20) (by norm_num) (by norm_num)

end
end WangOptTC

#print axioms WangOptTC.bellman_unique
#print axioms WangOptTC.bellman_temp_antitone_and_stepOne
#print axioms WangOptTC.bellman_cost_le_one
#print axioms WangOptTC.bellman_mono_of_subset
#print axioms WangOptTC.cost_antimono_of_subset
#print axioms WangOptTC.empty_cost_eq
#print axioms WangOptTC.bellman_eq_on_active
#print axioms WangOptTC.all_tc_n2
#print axioms WangOptTC.all_tc_n3
#print axioms WangOptTC.all_tc_n4_active
#print axioms WangOptTC.optimal_n2
#print axioms WangOptTC.optimal_n3
#print axioms WangOptTC.optimal_n4
#print axioms WangOptTC.B1_tempClosed
#print axioms WangOptTC.B2_tempClosed
#print axioms WangOptTC.B1_B2_incomparable
#print axioms WangOptTC.b1_b2_crossing
#print axioms WangOptTC.b1_b2_crossing_enforceable
#print axioms WangOptTC.no_beta_independent_order_n5
