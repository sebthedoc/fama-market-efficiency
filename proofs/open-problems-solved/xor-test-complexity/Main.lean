import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Soloviev and Halpern, Information Acquisition Under Resource Limitations in a Noisy Environment
(J. ACM 69(3), 2022; arXiv 2005.10383v1), Section 5: the formulae of maximal test complexity under
the uniform distribution are exactly the XOR of all variables and its negation.
-/

open Finset

namespace XorComplexity

variable {n : ℕ}

/-- A truth assignment to the variables `v₁, …, vₙ`. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A formula up to logical equivalence: a function from assignments to truth values. -/
abbrev Formula (n : ℕ) := Assignment n → Bool

/-- The XOR of all `n` variables: true iff an odd number of variables is true. -/
def xorF (n : ℕ) : Formula n := fun A => decide (Odd (univ.filter fun i => A i = true).card)

/-- Probability that a test of variable `i`, whose truth value is `b`, gives the outcome `o`:
the right answer has probability `1/2 + α i`. -/
noncomputable def pr (α : Fin n → ℝ) (i : Fin n) (b o : Bool) : ℝ :=
  if o = b then 1/2 + α i else 1/2 - α i

/-- A strategy with exactly `k` tests. The next variable may depend on all earlier outcomes. After
the tests the agent makes no guess (`none`) or guesses a truth value. -/
inductive Strategy (n : ℕ) : ℕ → Type
  | finish (a : Option Bool) : Strategy n 0
  | test {k : ℕ} (i : Fin n) (next : Bool → Strategy n k) : Strategy n (k + 1)

/-- Expected payoff when nature has chosen `A`: `g` for a right guess, `b` for a wrong one,
`0` for no guess. -/
noncomputable def payoffAt (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) (A : Assignment n) :
    {k : ℕ} → Strategy n k → ℝ
  | _, .finish none => 0
  | _, .finish (some c) => if c = φ A then g else b
  | _, .test i next => ∑ o : Bool, pr α i (A i) o * payoffAt α g b φ A (next o)

/-- Expected payoff under the uniform distribution on assignments. -/
noncomputable def expectedPayoff (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) {k : ℕ}
    (σ : Strategy n k) : ℝ :=
  ∑ A : Assignment n, (1/2 : ℝ)^n * payoffAt α g b φ A σ

/-- The numbers of tests with which some strategy has a positive expected payoff. -/
def Enough (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) : Set ℕ :=
  {k | ∃ σ : Strategy n k, 0 < expectedPayoff α g b φ σ}

/-- The test complexity: the least number of tests with which some strategy has a positive
expected payoff. -/
noncomputable def cpl (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) : ℕ := sInf (Enough α g b φ)

/-- The threshold `q(b, g)` of the paper. -/
noncomputable def threshold (g b : ℝ) : ℝ := (b + g) / (2 * (b - g))

/-! ### From strategies to sequences of outcomes -/

/-- weight of a sequence of tests and outcomes under `A` -/
noncomputable def W (α : Fin n → ℝ) (A : Assignment n) (S : List (Fin n × Bool)) : ℝ :=
  (S.map fun t => pr α t.1 (A t.1) t.2).prod

lemma exists_seq (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) {k : ℕ} (σ : Strategy n k) :
    ∀ w : Assignment n → ℝ, 0 < ∑ A, w A * payoffAt α g b φ A σ →
      ∃ S : List (Fin n × Bool), S.length = k ∧ ∃ c : Bool,
        0 < ∑ A, w A * W α A S * (if c = φ A then g else b) := by
  induction σ with
  | finish a =>
    intro w h
    cases a with
    | none => simp [payoffAt] at h
    | some c => exact ⟨[], rfl, c, by simpa [payoffAt, W] using h⟩
  | test i next ih =>
    intro w h
    have e : ∑ A, w A * payoffAt α g b φ A (.test i next)
        = ∑ o : Bool, ∑ A, (w A * pr α i (A i) o) * payoffAt α g b φ A (next o) := by
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      simp only [payoffAt, mul_sum]
      exact sum_congr rfl fun o _ => by ring
    rw [e] at h
    obtain ⟨o, ho⟩ : ∃ o : Bool, 0 < ∑ A, (w A * pr α i (A i) o) * payoffAt α g b φ A (next o) := by
      by_contra hcon
      push Not at hcon
      exact absurd h (not_lt.mpr (sum_nonpos fun o _ => hcon o))
    obtain ⟨S, hS, c, hc⟩ := ih o (fun A => w A * pr α i (A i) o) ho
    refine ⟨(i, o) :: S, by simp [hS], c, ?_⟩
    have e2 : ∑ A, w A * W α A ((i, o) :: S) * (if c = φ A then g else b)
        = ∑ A, w A * pr α i (A i) o * W α A S * (if c = φ A then g else b) := by
      refine sum_congr rfl fun A _ => ?_
      simp only [W, List.map_cons, List.prod_cons]; ring
    rw [e2]; exact hc

lemma exists_idle (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) (i : Fin n) (k : ℕ) :
    ∃ σ : Strategy n k, ∀ A, payoffAt α g b φ A σ = 0 := by
  induction k with
  | zero => exact ⟨.finish none, fun A => rfl⟩
  | succ k ih =>
    obtain ⟨σ, h⟩ := ih
    exact ⟨.test i fun _ => σ, fun A => by simp [payoffAt, h]⟩

lemma exists_strategy (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) (c : Bool)
    (S : List (Fin n × Bool)) :
    ∃ σ : Strategy n S.length, ∀ A,
      payoffAt α g b φ A σ = W α A S * (if c = φ A then g else b) := by
  induction S with
  | nil => exact ⟨.finish (some c), fun A => by simp [payoffAt, W]⟩
  | cons t S ih =>
    obtain ⟨σ, h⟩ := ih
    obtain ⟨τ, h'⟩ := exists_idle α g b φ t.1 S.length
    refine ⟨.test t.1 fun o => if o = t.2 then σ else τ, fun A => ?_⟩
    rcases t with ⟨i, o⟩
    cases o <;> simp [payoffAt, W, h, h', mul_assoc]

/-- truth value as a sign -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- total weight and signed weight of a sequence -/
noncomputable def Z (α : Fin n → ℝ) (S : List (Fin n × Bool)) : ℝ := ∑ A, W α A S
noncomputable def D (α : Fin n → ℝ) (φ : Formula n) (S : List (Fin n × Bool)) : ℝ :=
  ∑ A, W α A S * sg (φ A)

lemma mem_enough_iff (α : Fin n → ℝ) {g b : ℝ} (hgb : b < g) (φ : Formula n) (k : ℕ) :
    k ∈ Enough α g b φ ↔ ∃ S : List (Fin n × Bool), S.length = k ∧
      -(g + b) * Z α S < (g - b) * |D α φ S| := by
  have key : ∀ (S : List (Fin n × Bool)) (c : Bool),
      ∑ A, W α A S * (if c = φ A then g else b)
        = 1/2 * ((g + b) * Z α S + (g - b) * (sg c * D α φ S)) := by
    intro S c
    simp only [Z, D, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    cases c <;> cases φ A <;> simp [sg] <;> ring
  have hn : (0:ℝ) < (1/2)^n := by positivity
  have hs : ∀ σ : Strategy n k, 0 < expectedPayoff α g b φ σ ↔
      0 < ∑ A, 1 * payoffAt α g b φ A σ := by
    intro σ
    simp only [expectedPayoff, ← mul_sum, one_mul]
    exact ⟨fun h => (pos_iff_pos_of_mul_pos h).mp hn, fun h => mul_pos hn h⟩
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨S, hS, c, hc⟩ := exists_seq α g b φ σ (fun _ => 1) ((hs σ).mp h)
    refine ⟨S, hS, ?_⟩
    simp only [one_mul] at hc
    rw [key] at hc
    have h1 : sg c * D α φ S ≤ |D α φ S| := by
      cases c
      · simpa [sg] using neg_abs_le (D α φ S) |> fun h => by linarith
      · simpa [sg] using le_abs_self (D α φ S)
    have := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hgb).le
    linarith
  · rintro ⟨S, hS, h⟩
    obtain ⟨c, hc⟩ : ∃ c, sg c * D α φ S = |D α φ S| := by
      rcases abs_choice (D α φ S) with h | h
      · exact ⟨true, by simp [sg, h]⟩
      · exact ⟨false, by simp [sg, h]⟩
    subst hS
    obtain ⟨σ, hσ⟩ := exists_strategy α g b φ c S
    refine ⟨σ, (hs σ).mpr ?_⟩
    simp only [one_mul, hσ]
    rw [key, hc]; linarith

/-! ### Weights as products over the variables -/

/-- weight of the tests of variable `i`, if its value is `b` -/
noncomputable def u (α : Fin n → ℝ) (S : List (Fin n × Bool)) (i : Fin n) (b : Bool) : ℝ :=
  (S.map fun t => if t.1 = i then pr α i b t.2 else 1).prod

lemma W_eq (α : Fin n → ℝ) (A : Assignment n) (S : List (Fin n × Bool)) :
    W α A S = ∏ i, u α S i (A i) := by
  induction S with
  | nil => simp [W, u]
  | cons t S ih =>
    have : ∀ i, u α (t :: S) i (A i) = (if t.1 = i then pr α i (A i) t.2 else 1) * u α S i (A i) :=
      fun i => by simp [u]
    simp only [this, prod_mul_distrib, ← ih]
    simp [W]

lemma u_nonneg {α : Fin n → ℝ} (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1/2)
    (S : List (Fin n × Bool)) (i : Fin n) (b : Bool) : 0 ≤ u α S i b := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  have := h0 i; have := h1 i
  simp only [pr]; split_ifs <;> linarith

lemma sum_prod_bool (f : Fin n → Bool → ℝ) :
    ∑ A : Assignment n, ∏ i, f i (A i) = ∏ i, (f i true + f i false) := by
  rw [← Fintype.prod_sum]
  simp

lemma Z_eq (α : Fin n → ℝ) (S : List (Fin n × Bool)) :
    Z α S = ∏ i, (u α S i true + u α S i false) := by
  simp only [Z, W_eq]; exact sum_prod_bool _

/-- the parity sign -/
def chi (A : Assignment n) : ℝ := ∏ i, (if A i = true then (-1 : ℝ) else 1)

lemma sg_xorF (A : Assignment n) : sg (xorF n A) = -chi A := by
  simp only [chi, prod_ite, prod_const, one_pow, mul_one, xorF, sg]
  rcases Nat.even_or_odd (univ.filter fun i => A i = true).card with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · simp [h.neg_one_pow, h]

lemma D_xor (α : Fin n → ℝ) (S : List (Fin n × Bool)) :
    |D α (xorF n) S| = ∏ i, |u α S i true - u α S i false| := by
  have : D α (xorF n) S
      = -∑ A : Assignment n, ∏ i, (u α S i (A i) * (if A i = true then (-1:ℝ) else 1)) := by
    simp only [D, sg_xorF, W_eq, chi, prod_mul_distrib, mul_neg, sum_neg_distrib]
  rw [this, sum_prod_bool (fun i b => u α S i b * (if b = true then (-1:ℝ) else 1)), abs_neg,
    abs_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [abs_sub_comm]; congr 1; simp; ring

/-! ### Formulae that change with every variable -/

lemma const_of_update (G : Assignment n → ℝ) (h : ∀ A j b, G (Function.update A j b) = G A)
    (A : Assignment n) : G A = G fun _ => false := by
  have : ∀ t : Finset (Fin n), G (fun i => if i ∈ t then false else A i) = G A := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [← ih, ← h (fun i => if i ∈ t then false else A i) j false]
      congr 1; funext i
      by_cases hi : i = j <;> simp [Function.update_apply, hi]
  simpa using (this univ).symm

lemma chi_update (A : Assignment n) (j : Fin n) (b : Bool) :
    chi (Function.update A j b)
      = (if b = true then (-1:ℝ) else 1) * ∏ i ∈ univ.erase j, (if A i = true then (-1:ℝ) else 1) := by
  rw [chi, ← mul_prod_erase univ _ (mem_univ j)]
  congr 1
  · simp
  · exact prod_congr rfl fun i hi => by simp [Function.update_of_ne (ne_of_mem_erase hi)]

lemma xor_or_not_of_forall {φ : Formula n}
    (h : ∀ A j, φ (Function.update A j true) ≠ φ (Function.update A j false)) :
    φ = xorF n ∨ φ = fun A => !(xorF n A) := by
  have hG : ∀ A j b, sg (φ (Function.update A j b)) * chi (Function.update A j b)
      = sg (φ A) * chi A := by
    intro A j b
    have hA : A = Function.update A j (A j) := (Function.update_eq_self j A).symm
    have h' := h A j
    have aux : ∀ b c, sg (φ (Function.update A j b)) * chi (Function.update A j b)
        = sg (φ (Function.update A j c)) * chi (Function.update A j c) := by
      intro b c
      rw [chi_update, chi_update]
      revert h'
      cases b <;> cases c <;> cases φ (Function.update A j true) <;>
        cases φ (Function.update A j false) <;> simp [sg]
    have := aux b (A j)
    rwa [← hA] at this
  have hc := const_of_update (fun A => sg (φ A) * chi A) hG
  have h1 : chi (fun _ : Fin n => false) = 1 := by simp [chi]
  have hx : ∀ A, sg (φ A) * sg (xorF n A) = -sg (φ fun _ => false) := by
    intro A
    have := hc A
    simp only [h1, mul_one] at this
    rw [sg_xorF, mul_neg, this]
  cases h0 : φ fun _ => false
  · left; funext A
    have := hx A
    rw [h0] at this
    revert this
    cases φ A <;> cases xorF n A <;> norm_num [sg]
  · right; funext A
    have := hx A
    rw [h0] at this
    revert this
    cases φ A <;> cases xorF n A <;> norm_num [sg]

/-! ### The main step -/

/-- flip the outcomes of the tests of the variables with `s i = true` -/
def flipS (s : Assignment n) (S : List (Fin n × Bool)) : List (Fin n × Bool) :=
  S.map fun t => (t.1, xor t.2 (s t.1))

lemma u_flip (α : Fin n → ℝ) (s : Assignment n) (S : List (Fin n × Bool)) (i : Fin n) (b : Bool) :
    u α (flipS s S) i b = u α S i (xor b (s i)) := by
  simp only [u, flipS, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases h : t.1 = i
  · subst h
    obtain ⟨i, o⟩ := t
    cases o <;> cases b <;> cases hs : s i <;> simp [pr, hs]
  · simp [h]

lemma u_filter (α : Fin n → ℝ) (j : Fin n) (S : List (Fin n × Bool)) (i : Fin n) (b : Bool) :
    u α (S.filter fun t => t.1 ≠ j) i b = if i = j then 1 else u α S i b := by
  induction S with
  | nil => simp [u]
  | cons t S ih =>
    have hc : u α (t :: S) i b = (if t.1 = i then pr α i b t.2 else 1) * u α S i b := by simp [u]
    by_cases h : t.1 = j
    · rw [List.filter_cons_of_neg (by simpa using h), ih, hc]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi, show t.1 ≠ i from fun e => hi (e ▸ h)]
    · rw [List.filter_cons_of_pos (by simpa using h)]
      have : u α (t :: S.filter fun t => t.1 ≠ j) i b
          = (if t.1 = i then pr α i b t.2 else 1) * u α (S.filter fun t => t.1 ≠ j) i b := by
        simp [u]
      rw [this, ih, hc]
      by_cases hi : i = j
      · simp [hi, h]
      · simp [hi]

/-- Core inequality. `U` are the weights of a sequence that does not test `j`; `φ` does not depend
on `j` at `a`. Some choice of flips gives `φ` at least the signed weight of the parity. -/
lemma core {φ : Formula n} {j : Fin n} {a : Assignment n}
    (hφ : φ (Function.update a j true) = φ (Function.update a j false))
    (U : Fin n → Bool → ℝ) (hU : ∀ i b, 0 ≤ U i b) (hj : ∀ b, U j b = 1)
    (M : ℝ) (hM : ∀ s : Assignment n,
      |∑ A : Assignment n, (∏ i, U i (xor (A i) (s i))) * sg (φ A)| ≤ M) :
    2 * ∏ i ∈ univ.erase j, (|U i true - U i false| * (U i true + U i false))
      ≤ M * ∏ i ∈ univ.erase j, (U i true + U i false) := by
  set v : Fin n → Bool → ℝ := fun i s =>
    if i = j then (if s = true then 0 else 1) else (if s = true then -U i (!a i) else U i (a i)) with hv
  set H : Fin n → Bool → ℝ := fun i b =>
    if i = j then 1 else if b = a i then U i (a i) ^ 2 - U i (!a i) ^ 2 else 0 with hH
  have e1 : ∀ A : Assignment n,
      ∑ s : Assignment n, (∏ i, v i (s i)) * ∏ i, U i (xor (A i) (s i)) = ∏ i, H i (A i) := by
    intro A
    simp only [← prod_mul_distrib]
    rw [sum_prod_bool (fun i s => v i s * U i (xor (A i) s))]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · subst hi; simp [hv, hH, hj]
    · simp only [hv, hH, hi, ite_false]
      cases A i <;> cases a i <;> simp <;> ring
  have e2 : ∑ s : Assignment n, (∏ i, v i (s i)) *
      (∑ A : Assignment n, (∏ i, U i (xor (A i) (s i))) * sg (φ A))
      = ∑ A : Assignment n, (∏ i, H i (A i)) * sg (φ A) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [← e1 A, sum_mul]
    exact sum_congr rfl fun s _ => by ring
  have e3 : ∑ A : Assignment n, (∏ i, H i (A i)) * sg (φ A)
      = 2 * sg (φ (Function.update a j true)) *
        ∏ i ∈ univ.erase j, (U i (a i) ^ 2 - U i (!a i) ^ 2) := by
    have hne : Function.update a j true ≠ Function.update a j false := by
      intro h; simpa using congrFun h j
    rw [← sum_subset (subset_univ {Function.update a j true, Function.update a j false})]
    · rw [sum_pair hne, ← hφ]
      have : ∀ b, ∏ i, H i (Function.update a j b i)
          = ∏ i ∈ univ.erase j, (U i (a i) ^ 2 - U i (!a i) ^ 2) := by
        intro b
        rw [← mul_prod_erase univ _ (mem_univ j)]
        rw [show H j (Function.update a j b j) = 1 by simp [hH], one_mul]
        exact prod_congr rfl fun i hi => by
          simp [hH, ne_of_mem_erase hi, Function.update_of_ne (ne_of_mem_erase hi)]
      rw [this, this]; ring
    · intro A _ hA
      have : ∃ i, i ≠ j ∧ A i ≠ a i := by
        by_contra hcon
        push Not at hcon
        apply hA
        have : A = Function.update a j (A j) := by
          funext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi, hcon i hi]
        rw [this]
        cases A j <;> simp
      obtain ⟨i, hi, hAi⟩ := this
      rw [prod_eq_zero (mem_univ i) (by simp [hH, hi, hAi]), zero_mul]
  have habs : |∑ A : Assignment n, (∏ i, H i (A i)) * sg (φ A)|
      = 2 * ∏ i ∈ univ.erase j, (|U i true - U i false| * (U i true + U i false)) := by
    rw [e3, abs_mul, abs_mul, abs_prod]
    have h1 : |sg (φ (Function.update a j true))| = 1 := by
      cases φ (Function.update a j true) <;> simp [sg]
    rw [h1, abs_two, mul_one]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have hp : 0 ≤ U i true + U i false := add_nonneg (hU _ _) (hU _ _)
    rw [show |U i true - U i false| * (U i true + U i false)
      = |(U i true - U i false) * (U i true + U i false)| by rw [abs_mul, abs_of_nonneg hp]]
    cases a i
    · rw [abs_sub_comm]; congr 1; simp; ring
    · congr 1; simp; ring
  have hsum : ∑ s : Assignment n, |∏ i, v i (s i)| = ∏ i ∈ univ.erase j, (U i true + U i false) := by
    simp only [abs_prod]
    rw [sum_prod_bool (fun i s => |v i s|), ← mul_prod_erase univ _ (mem_univ j)]
    rw [show |v j true| + |v j false| = 1 by simp [hv], one_mul]
    refine prod_congr rfl fun i hi => ?_
    simp only [hv, ne_of_mem_erase hi, ite_false]
    cases a i <;> simp [abs_of_nonneg (hU i _)] <;> ring
  rw [← habs, ← e2, ← hsum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM s) (abs_nonneg _)

/-- Any formula other than the XOR and its negation needs strictly fewer tests. -/
theorem fewer_tests {α : Fin n → ℝ} (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) (hq : g + b ≤ 0) {φ : Formula n}
    (hx : φ ≠ xorF n) (hx' : φ ≠ fun A => !(xorF n A)) {k : ℕ}
    (hk : k ∈ Enough α g b (xorF n)) : ∃ k' < k, k' ∈ Enough α g b φ := by
  have hgb : b < g := by linarith
  obtain ⟨S, hS, h⟩ := (mem_enough_iff α hgb _ k).mp hk
  obtain ⟨a, j, ha⟩ : ∃ a j, φ (Function.update a j true) = φ (Function.update a j false) := by
    by_contra hcon
    push Not at hcon
    rcases xor_or_not_of_forall hcon with e | e
    exacts [hx e, hx' e]
  rw [D_xor, Z_eq] at h
  set σ : Fin n → ℝ := fun i => u α S i true + u α S i false with hσ
  set δ : Fin n → ℝ := fun i => |u α S i true - u α S i false| with hδ
  have hun := u_nonneg h0 h1 S
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => add_nonneg (hun _ _) (hun _ _)
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => abs_nonneg _
  have hδσ : ∀ i, δ i ≤ σ i := fun i => abs_le.mpr
    ⟨by have := hun i true; have := hun i false; simp only [hσ]; linarith,
     by have := hun i true; have := hun i false; simp only [hσ]; linarith⟩
  have hpos : 0 < ∏ i, δ i := by
    have h2 : 0 ≤ -(g + b) * ∏ i, σ i := mul_nonneg (by linarith) (prod_nonneg fun i _ => hσ0 i)
    exact (pos_iff_pos_of_mul_pos (lt_of_le_of_lt h2 h)).mp (by linarith)
  have hδpos : ∀ i, 0 < δ i := fun i => lt_of_le_of_ne (hδ0 i) fun e =>
    hpos.ne' (prod_eq_zero (mem_univ i) e.symm)
  set S' := S.filter fun t => t.1 ≠ j with hS'
  have hlen : S'.length < S.length := by
    refine lt_of_le_of_ne (List.length_filter_le _ _) fun e => ?_
    have e' : S' = S := (List.filter_sublist (l := S)).eq_of_length e
    have : δ j = 0 := by
      have h3 := u_filter α j S j
      rw [← hS', e'] at h3
      simp [hδ, h3]
    exact (hδpos j).ne' this
  by_contra hcon
  push Not at hcon
  set Q := ∏ i ∈ univ.erase j, σ i with hQ
  set P := ∏ i ∈ univ.erase j, δ i with hP
  have hQpos : 0 < Q := prod_pos fun i _ => lt_of_lt_of_le (hδpos i) (hδσ i)
  have hU : ∀ i, i ≠ j → ∀ c, u α S' i c = u α S i c := fun i hi c => by
    rw [hS', u_filter]; simp [hi]
  have hUj : ∀ c, u α S' j c = 1 := fun c => by rw [hS', u_filter]; simp
  have hZ : ∀ s, Z α (flipS s S') = 2 * Q := by
    intro s
    rw [Z_eq, ← mul_prod_erase univ _ (mem_univ j)]
    simp only [u_flip, hUj]
    rw [show (1:ℝ) + 1 = 2 by norm_num, hQ]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [hU i (ne_of_mem_erase hi), hU i (ne_of_mem_erase hi)]
    cases s i <;> simp [hσ, add_comm]
  have hr : 0 < g - b := by linarith
  have hM : ∀ s : Assignment n,
      |∑ A : Assignment n, (∏ i, u α S' i (xor (A i) (s i))) * sg (φ A)|
        ≤ -(g + b) * (2 * Q) / (g - b) := by
    intro s
    have h4 := hcon S'.length (hS ▸ hlen)
    rw [mem_enough_iff α hgb] at h4
    push Not at h4
    have h5 := h4 (flipS s S') (by simp [flipS])
    rw [hZ] at h5
    rw [le_div_iff₀ hr, mul_comm]
    simpa only [D, W_eq, u_flip] using h5
  have hc := core ha (u α S') (u_nonneg h0 h1 S') hUj _ hM
  have r1 : ∏ i ∈ univ.erase j, (|u α S' i true - u α S' i false| * (u α S' i true + u α S' i false))
      = P * Q := by
    rw [hP, hQ, ← prod_mul_distrib]
    exact prod_congr rfl fun i hi => by simp [hU i (ne_of_mem_erase hi), hδ, hσ]
  have r2 : ∏ i ∈ univ.erase j, (u α S' i true + u α S' i false) = Q :=
    prod_congr rfl fun i hi => by simp [hU i (ne_of_mem_erase hi), hσ]
  rw [r1, r2] at hc
  have hc2 : 2 * P ≤ -(g + b) * (2 * Q) / (g - b) :=
    le_of_mul_le_mul_right (by linarith [hc]) hQpos
  rw [le_div_iff₀ hr] at hc2
  have h6 : -(g + b) * (σ j * Q) < (g - b) * (δ j * P) := by
    have := h
    rwa [← mul_prod_erase univ σ (mem_univ j), ← mul_prod_erase univ δ (mem_univ j)] at this
  have h7 : -(g + b) * (δ j * Q) ≤ -(g + b) * (σ j * Q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hδσ j) hQpos.le) (by linarith)
  have h8 : δ j * ((g - b) * P) ≤ δ j * (-(g + b) * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) (hδpos j).le
  linarith

/-! ### The complexity of the XOR exists -/

lemma exists_uniform (α : Fin n → ℝ) (m : ℕ) :
    ∃ S : List (Fin n × Bool), ∀ i b, u α S i b = pr α i b true ^ m := by
  induction m with
  | zero => exact ⟨[], fun i b => by simp [u]⟩
  | succ m ih =>
    obtain ⟨S, h⟩ := ih
    refine ⟨S ++ (List.finRange n).map fun i => (i, true), fun i b => ?_⟩
    have : u α ((List.finRange n).map fun i => (i, true)) i b = pr α i b true := by
      simp only [u, List.map_map]
      rw [← List.ofFn_eq_map, List.prod_ofFn]
      simp
    have ha : ∀ S T : List (Fin n × Bool), u α (S ++ T) i b = u α S i b * u α T i b := by
      intro S T; simp [u]
    rw [ha, h, this, pow_succ]

lemma xor_enough {α : Fin n → ℝ} (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) : (Enough α g b (xorF n)).Nonempty := by
  have hgb : b < g := by linarith
  set ρ : Fin n → ℝ := fun i => (1/2 - α i) / (1/2 + α i) with hρ
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => div_nonneg (by linarith [h1 i]) (by linarith [h0 i])
  have hρ1 : ∀ i, ρ i < 1 := fun i => by
    rw [hρ, div_lt_one (by linarith [h0 i])]; linarith [h0 i]
  have t0 : ∀ i, Filter.Tendsto (fun m : ℕ => ρ i ^ m) Filter.atTop (nhds 0) :=
    fun i => tendsto_pow_atTop_nhds_zero_of_lt_one (hρ0 i) (hρ1 i)
  have t1 : Filter.Tendsto (fun m : ℕ => (g - b) * ∏ i, (1 - ρ i ^ m)
      - (-(g + b)) * ∏ i, (1 + ρ i ^ m)) Filter.atTop
      (nhds ((g - b) * ∏ _i : Fin n, ((1:ℝ) - 0) - (-(g + b)) * ∏ _i : Fin n, ((1:ℝ) + 0))) :=
    ((tendsto_finsetProd _ fun i _ => (t0 i).const_sub 1).const_mul _).sub
      ((tendsto_finsetProd _ fun i _ => (t0 i).const_add 1).const_mul _)
  have hlim : 0 < (g - b) * ∏ _i : Fin n, ((1:ℝ) - 0) - (-(g + b)) * ∏ _i : Fin n, ((1:ℝ) + 0) := by
    simp; linarith
  obtain ⟨m, hm⟩ := (t1.eventually (lt_mem_nhds hlim)).exists
  obtain ⟨S, hS⟩ := exists_uniform α m
  refine ⟨S.length, (mem_enough_iff α hgb _ _).mpr ⟨S, rfl, ?_⟩⟩
  rw [D_xor, Z_eq]
  set c : Fin n → ℝ := fun i => (1/2 + α i) ^ m with hc
  have hc0 : ∀ i, 0 < c i := fun i => pow_pos (by linarith [h0 i]) _
  have uT : ∀ i, u α S i true = c i := fun i => by rw [hS]; simp [pr, hc]
  have uF : ∀ i, u α S i false = c i * ρ i ^ m := fun i => by
    have : (1/2 + α i) ≠ 0 := by linarith [h0 i]
    rw [hS]; simp only [pr, hc, hρ, div_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ this)]; simp
  have a1 : ∏ i, |u α S i true - u α S i false| = (∏ i, c i) * ∏ i, (1 - ρ i ^ m) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : ρ i ^ m ≤ 1 := pow_le_one₀ (hρ0 i) (hρ1 i).le
    rw [uT, uF, abs_of_nonneg]
    · ring
    · nlinarith [hc0 i]
  have a2 : ∏ i, (u α S i true + u α S i false) = (∏ i, c i) * ∏ i, (1 + ρ i ^ m) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [uT, uF]; ring
  rw [a1, a2]
  have := mul_pos (prod_pos fun i (_ : i ∈ univ) => hc0 i) hm
  linarith

lemma enough_not (α : Fin n → ℝ) {g b : ℝ} (hgb : b < g) (φ : Formula n) :
    Enough α g b (fun A => !(φ A)) = Enough α g b φ := by
  ext k
  rw [mem_enough_iff α hgb, mem_enough_iff α hgb]
  have : ∀ S, D α (fun A => !(φ A)) S = -D α φ S := by
    intro S
    simp only [D, ← sum_neg_distrib]
    exact sum_congr rfl fun A _ => by cases φ A <;> simp [sg]
  simp [this]

/-! ### The conjecture -/

/-- Every formula has a test complexity: the set in its definition is not empty. -/
theorem enough_nonempty {α : Fin n → ℝ} (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) (hq : 0 ≤ threshold g b) (φ : Formula n) :
    (Enough α g b φ).Nonempty := by
  have hgb : b < g := by linarith
  have hs : g + b ≤ 0 := by
    by_contra h
    push Not at h
    exact absurd hq (not_le.mpr (div_neg_of_pos_of_neg (by linarith) (by linarith)))
  obtain ⟨k, hk⟩ := xor_enough h0 h1 hg hb
  by_cases hx : φ = xorF n
  · exact ⟨k, hx ▸ hk⟩
  by_cases hx' : φ = fun A => !(xorF n A)
  · exact ⟨k, by rw [hx', enough_not α hgb]; exact hk⟩
  obtain ⟨k', -, h⟩ := fewer_tests h0 h1 hg hb hs hx hx' hk
  exact ⟨k', h⟩

/-- **The conjecture.** Uniform distribution, tests with accuracies `0 < α i ≤ 1/2`, payoffs
`g > 0 > b` with threshold `q(b, g) ≥ 0`. A formula in `n` variables has maximal test complexity
if and only if it is the XOR of all `n` variables or its negation. -/
theorem maximal_iff_xor {α : Fin n → ℝ} (h0 : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) (hq : 0 ≤ threshold g b) (φ : Formula n) :
    (∀ ψ : Formula n, cpl α g b ψ ≤ cpl α g b φ) ↔
      (φ = xorF n ∨ φ = fun A => !(xorF n A)) := by
  have hgb : b < g := by linarith
  have hs : g + b ≤ 0 := by
    by_contra h
    push Not at h
    exact absurd hq (not_le.mpr (div_neg_of_pos_of_neg (by linarith) (by linarith)))
  have hn : cpl α g b (fun A => !(xorF n A)) = cpl α g b (xorF n) := by
    rw [cpl, cpl, enough_not α hgb]
  have hlt : ∀ ψ : Formula n, ψ ≠ xorF n → ψ ≠ (fun A => !(xorF n A)) →
      cpl α g b ψ < cpl α g b (xorF n) := by
    intro ψ hx hx'
    obtain ⟨k', hk', h⟩ := fewer_tests h0 h1 hg hb hs hx hx' (Nat.sInf_mem (xor_enough h0 h1 hg hb))
    exact lt_of_le_of_lt (Nat.sInf_le h) hk'
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact absurd (h (xorF n)) (not_le.mpr (hlt φ hcon.1 hcon.2))
  · intro h ψ
    have hφ : cpl α g b φ = cpl α g b (xorF n) := by
      rcases h with e | e
      · rw [e]
      · rw [e, hn]
    rw [hφ]
    by_cases hx : ψ = xorF n
    · rw [hx]
    by_cases hx' : ψ = fun A => !(xorF n A)
    · rw [hx', hn]
    exact (hlt ψ hx hx').le

end XorComplexity

#print axioms XorComplexity.enough_nonempty
#print axioms XorComplexity.maximal_iff_xor
