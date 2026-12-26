import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-!
Soloviev and Halpern, Information Acquisition Under Resource Limitations in a Noisy Environment
(J. ACM 69(3), 2022; arXiv 2005.10383v1), Section 6, last paragraph: the game in which the agent
must make a guess. Under the uniform distribution the XOR of all variables still has maximal test
complexity.
-/

open Finset

namespace XorForcedGuess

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
the tests the agent must guess a truth value: there is no option of making no guess. -/
inductive Strategy (n : ℕ) : ℕ → Type
  | guess (c : Bool) : Strategy n 0
  | test {k : ℕ} (i : Fin n) (next : Bool → Strategy n k) : Strategy n (k + 1)

/-- Expected payoff when nature has chosen `A`: `g` for a right guess, `b` for a wrong one. -/
noncomputable def payoffAt (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) (A : Assignment n) :
    {k : ℕ} → Strategy n k → ℝ
  | _, .guess c => if c = φ A then g else b
  | _, .test i next => ∑ o : Bool, pr α i (A i) o * payoffAt α g b φ A (next o)

/-- Expected payoff under the uniform distribution on assignments. -/
noncomputable def expectedPayoff (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) {k : ℕ}
    (σ : Strategy n k) : ℝ :=
  ∑ A : Assignment n, (1/2 : ℝ)^n * payoffAt α g b φ A σ

/-- The numbers of tests with which some strategy has a positive expected payoff. -/
def Enough (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) : Set ℕ :=
  {k | ∃ σ : Strategy n k, 0 < expectedPayoff α g b φ σ}

/-- The test complexity: the least number of tests with which some strategy has a positive
expected payoff, and `⊤` (infinity) if there is no such number. -/
noncomputable def cpl (α : Fin n → ℝ) (g b : ℝ) (φ : Formula n) : ℕ∞ :=
  ⨅ k ∈ Enough α g b φ, (k : ℕ∞)

/-! ### Sums of products over the variables -/

/-- truth value as a sign -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sum_prod_bool (f : Fin n → Bool → ℝ) :
    ∑ A : Assignment n, ∏ i, f i (A i) = ∏ i, (f i true + f i false) := by
  rw [← Fintype.prod_sum]
  simp

lemma sg_xorF (A : Assignment n) :
    sg (xorF n A) = -∏ i, (if A i = true then (-1 : ℝ) else 1) := by
  simp only [prod_ite, prod_const, one_pow, mul_one, xorF, sg]
  rcases Nat.even_or_odd (univ.filter fun i => A i = true).card with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · simp [h.neg_one_pow, h]

lemma abs_sum_xor (U : Fin n → Bool → ℝ) :
    |∑ A : Assignment n, (∏ i, U i (A i)) * sg (xorF n A)| = ∏ i, |U i true - U i false| := by
  have : ∑ A : Assignment n, (∏ i, U i (A i)) * sg (xorF n A)
      = -∑ A : Assignment n, ∏ i, (U i (A i) * (if A i = true then (-1:ℝ) else 1)) := by
    simp only [sg_xorF, prod_mul_distrib, mul_neg, sum_neg_distrib]
  rw [this, sum_prod_bool (fun i b => U i b * (if b = true then (-1:ℝ) else 1)), abs_neg,
    abs_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [abs_sub_comm]; congr 1; simp; ring

/-- Undoing the noise: averaged over all sign patterns `s`, the signed weight of any formula is at
least that of XOR. -/
lemma spread (φ : Formula n) (U : Fin n → Bool → ℝ) (hU : ∀ i b, 0 ≤ U i b) :
    2 ^ n * ∏ i, |U i true - U i false| ≤
      ∑ s : Assignment n, |∑ A : Assignment n, (∏ i, U i (xor (A i) (s i))) * sg (φ A)| := by
  set l : Fin n → Bool → ℝ := fun i b => if b = true then -U i true else U i false with hl
  set c : Fin n → ℝ := fun i => U i false ^ 2 - U i true ^ 2 with hc
  set D : Assignment n → ℝ := fun s => ∑ A, (∏ i, U i (xor (A i) (s i))) * sg (φ A) with hD
  set E : Assignment n → ℝ := fun s => ∑ B, (∏ i, l i (xor (B i) (s i))) * sg (φ B) with hE
  have hS : ∀ i, 0 ≤ U i true + U i false := fun i => add_nonneg (hU _ _) (hU _ _)
  have kernel : ∀ A B : Assignment n,
      ∑ s : Assignment n, (∏ i, U i (xor (A i) (s i))) * ∏ i, l i (xor (B i) (s i))
        = if A = B then ∏ i, c i else 0 := by
    intro A B
    simp only [← prod_mul_distrib]
    rw [sum_prod_bool (fun i s => U i (xor (A i) s) * l i (xor (B i) s))]
    split_ifs with h
    · subst h
      refine prod_congr rfl fun i _ => ?_
      simp only [hl, hc]; cases A i <;> simp <;> ring
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      refine prod_eq_zero (mem_univ i) ?_
      simp only [hl]
      revert hi; cases A i <;> cases B i <;> simp <;> ring
  have total : ∑ s, D s * E s = 2 ^ n * ∏ i, c i := by
    have h1 : ∀ s, D s * E s = ∑ A, ∑ B, sg (φ A) * sg (φ B) *
        ((∏ i, U i (xor (A i) (s i))) * ∏ i, l i (xor (B i) (s i))) := by
      intro s
      simp only [hD, hE, sum_mul_sum]
      exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ A : Assignment n, ∑ s : Assignment n, ∑ B, sg (φ A) * sg (φ B) *
        ((∏ i, U i (xor (A i) (s i))) * ∏ i, l i (xor (B i) (s i))) = ∏ i, c i := by
      intro A
      rw [sum_comm]
      simp only [← mul_sum, kernel]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      cases φ A <;> simp [sg]
    simp only [h2]
    simp
  have hEb : ∀ s, |E s| ≤ ∏ i, (U i true + U i false) := by
    intro s
    calc |E s| ≤ ∑ B : Assignment n, ∏ i, |l i (xor (B i) (s i))| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
          rw [abs_mul, abs_prod]
          have : |sg (φ B)| = 1 := by cases φ B <;> simp [sg]
          rw [this, mul_one]
      _ = ∏ i, (U i true + U i false) := by
          rw [sum_prod_bool (fun i b => |l i (xor b (s i))|)]
          refine prod_congr rfl fun i _ => ?_
          simp only [hl]
          cases s i <;> simp [abs_of_nonneg (hU i _)] <;> ring
  have hcabs : |∏ i, c i|
      = (∏ i, |U i true - U i false|) * ∏ i, (U i true + U i false) := by
    rw [abs_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [show |U i true - U i false| * (U i true + U i false)
      = |(U i true - U i false) * (U i true + U i false)| by rw [abs_mul, abs_of_nonneg (hS i)]]
    rw [← abs_neg]; congr 1; simp only [hc]; ring
  have hmain : (2 ^ n * ∏ i, |U i true - U i false|) * ∏ i, (U i true + U i false)
      ≤ (∑ s, |D s|) * ∏ i, (U i true + U i false) := by
    calc (2 ^ n * ∏ i, |U i true - U i false|) * ∏ i, (U i true + U i false)
        = |∑ s, D s * E s| := by
          rw [total, abs_mul, hcabs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ n)]; ring
      _ ≤ ∑ s, |D s| * ∏ i, (U i true + U i false) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hEb s) (abs_nonneg _)
      _ = _ := by rw [sum_mul]
  rcases (prod_nonneg fun i _ => hS i : 0 ≤ ∏ i, (U i true + U i false)).eq_or_lt with h0 | h0
  · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp h0.symm
    have : |U i true - U i false| = 0 := by
      have h1 := hU i true
      have h2 := hU i false
      rw [show U i true = 0 by linarith, show U i false = 0 by linarith]; simp
    rw [prod_eq_zero (mem_univ i) this, mul_zero]
    exact sum_nonneg fun s _ => abs_nonneg _
  · exact le_of_mul_le_mul_right hmain h0

/-! ### From a strategy for XOR to strategies for another formula -/

lemma guess_value (φ : Formula n) (g b : ℝ) (w : Assignment n → ℝ) (c : Bool) :
    ∑ A, w A * (if c = φ A then g else b)
      = 1/2 * ((g + b) * ∑ A, w A + (g - b) * (sg c * ∑ A, w A * sg (φ A))) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  cases c <;> cases φ A <;> simp [sg] <;> ring

lemma sum_flip (U : Fin n → Bool → ℝ) (s : Assignment n) :
    ∑ A : Assignment n, ∏ i, U i (xor (A i) (s i)) = ∑ A : Assignment n, ∏ i, U i (A i) := by
  rw [sum_prod_bool U, sum_prod_bool (fun i b => U i (xor b (s i)))]
  refine prod_congr rfl fun i _ => ?_
  cases s i <;> simp [add_comm]

lemma transfer {α : Fin n → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ} (hgb : b ≤ g)
    (φ : Formula n) {k : ℕ} (σ : Strategy n k) :
    ∀ U : Fin n → Bool → ℝ, (∀ i b, 0 ≤ U i b) → ∃ τ : Assignment n → Strategy n k,
      2 ^ n * ∑ A : Assignment n, (∏ i, U i (A i)) * payoffAt α g b (xorF n) A σ ≤
        ∑ s : Assignment n, ∑ A : Assignment n,
          (∏ i, U i (xor (A i) (s i))) * payoffAt α g b φ A (τ s) := by
  induction σ with
  | guess c =>
    intro U hU
    have pick : ∀ s : Assignment n, ∃ c' : Bool,
        sg c' * ∑ A, (∏ i, U i (xor (A i) (s i))) * sg (φ A)
          = |∑ A, (∏ i, U i (xor (A i) (s i))) * sg (φ A)| := by
      intro s
      rcases abs_choice (∑ A, (∏ i, U i (xor (A i) (s i))) * sg (φ A)) with h | h
      · exact ⟨true, by rw [h]; simp [sg]⟩
      · exact ⟨false, by rw [h]; simp [sg]⟩
    choose c' hc' using pick
    refine ⟨fun s => .guess (c' s), ?_⟩
    simp only [payoffAt, guess_value, hc', sum_flip]
    have hx : sg c * ∑ A, (∏ i, U i (A i)) * sg (xorF n A) ≤ ∏ i, |U i true - U i false| := by
      rw [← abs_sum_xor U]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, show |sg c| = 1 by cases c <;> simp [sg], one_mul]
    have hs := spread φ U hU
    have hgb' : 0 ≤ g - b := sub_nonneg.mpr hgb
    have h2 : (0:ℝ) ≤ 2 ^ n := by positivity
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx h2) hgb'
    have e2 := mul_le_mul_of_nonneg_left hs hgb'
    nlinarith [e1, e2]
  | test i next ih =>
    intro U hU
    -- weights after the outcome `o` of a test of `i`
    let U' : Bool → Fin n → Bool → ℝ := fun o j x => U j x * (if j = i then pr α i x o else 1)
    have hpr : ∀ x o, 0 ≤ pr α i x o := by
      intro x o
      have := h0 i; have := h1 i
      simp only [pr]; split_ifs <;> linarith
    have hU' : ∀ o j x, 0 ≤ U' o j x := by
      intro o j x
      refine mul_nonneg (hU _ _) ?_
      split_ifs
      · exact hpr _ _
      · exact zero_le_one
    have hprod : ∀ (o : Bool) (A : Assignment n),
        ∏ j, U' o j (A j) = (∏ j, U j (A j)) * pr α i (A i) o := by
      intro o A
      have hi : ∏ j, (if j = i then pr α i (A j) o else 1) = pr α i (A i) o := by
        rw [prod_ite_eq' univ i (fun j => pr α i (A j) o)]
        exact if_pos (mem_univ i)
      simp only [U', prod_mul_distrib, hi]
    choose τ hτ using fun o => ih o (U' o) (hU' o)
    refine ⟨fun s => .test i fun o => τ (xor o (s i)) s, ?_⟩
    have left : 2 ^ n * ∑ A : Assignment n, (∏ j, U j (A j)) *
          payoffAt α g b (xorF n) A (.test i next)
        = ∑ o : Bool, 2 ^ n * ∑ A : Assignment n, (∏ j, U' o j (A j)) *
          payoffAt α g b (xorF n) A (next o) := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun A _ => ?_
      simp only [payoffAt, mul_sum, hprod]
      exact sum_congr rfl fun o _ => by ring
    have flip_pr : ∀ x o t : Bool, pr α i x (xor o t) = pr α i (xor x t) o := by
      intro x o t; cases x <;> cases o <;> cases t <;> simp [pr]
    have right : ∑ s : Assignment n, ∑ A : Assignment n, (∏ j, U j (xor (A j) (s j))) *
          payoffAt α g b φ A (.test i fun o => τ (xor o (s i)) s)
        = ∑ o : Bool, ∑ s : Assignment n, ∑ A : Assignment n,
          (∏ j, U' o j (xor (A j) (s j))) * payoffAt α g b φ A (τ o s) := by
      rw [sum_comm (s := (univ : Finset Bool))]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm (s := (univ : Finset Bool))]
      refine sum_congr rfl fun A _ => ?_
      have hp : ∀ o, ∏ j, U' o j (xor (A j) (s j))
          = (∏ j, U j (xor (A j) (s j))) * pr α i (xor (A i) (s i)) o :=
        fun o => hprod o fun j => xor (A j) (s j)
      simp only [payoffAt, hp, ← flip_pr, Fintype.sum_bool]
      cases s i <;> simp <;> ring
    rw [left, right]
    exact sum_le_sum fun o _ => hτ o

/-- If `k` tests are enough for XOR, they are enough for every formula. -/
theorem enough_of_enough_xor {α : Fin n → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) (φ : Formula n) :
    Enough α g b (xorF n) ⊆ Enough α g b φ := by
  rintro k ⟨σ, hσ⟩
  have hn : (0:ℝ) < (1/2)^n := by positivity
  obtain ⟨τ, hτ⟩ := transfer h0 h1 (by linarith : b ≤ g) φ σ (fun _ _ => 1) (fun _ _ => zero_le_one)
  simp only [expectedPayoff, ← mul_sum] at hσ
  have hpos : 0 < ∑ A : Assignment n, payoffAt α g b (xorF n) A σ :=
    (pos_iff_pos_of_mul_pos hσ).mp hn
  simp only [prod_const_one, one_mul] at hτ
  have : 0 < ∑ s : Assignment n, ∑ A : Assignment n, payoffAt α g b φ A (τ s) :=
    lt_of_lt_of_le (by positivity) hτ
  obtain ⟨s, -, hs⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Assignment n => (0:ℝ))
    (g := fun s => ∑ A : Assignment n, payoffAt α g b φ A (τ s)) (by simpa using this)
  refine ⟨τ s, ?_⟩
  simp only [expectedPayoff, ← mul_sum]
  exact mul_pos hn hs

/-- The negation of XOR needs the same numbers of tests as XOR. -/
theorem enough_not_xor {α : Fin n → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) :
    Enough α g b (fun A => !(xorF n A)) = Enough α g b (xorF n) := by
  refine Set.Subset.antisymm ?_ (enough_of_enough_xor h0 h1 hg hb _)
  have neg : ∀ {k : ℕ} (σ : Strategy n k), ∃ τ : Strategy n k, ∀ A,
      payoffAt α g b (xorF n) A τ = payoffAt α g b (fun A => !(xorF n A)) A σ := by
    intro k σ
    induction σ with
    | guess c => exact ⟨.guess !c, fun A => by
        cases c <;> cases h : xorF n A <;> simp [payoffAt, h]⟩
    | test i next ih =>
      choose τ hτ using ih
      exact ⟨.test i τ, fun A => by simp [payoffAt, hτ]⟩
  rintro k ⟨σ, hσ⟩
  obtain ⟨τ, hτ⟩ := neg σ
  exact ⟨τ, by simpa only [expectedPayoff, hτ] using hσ⟩

/-- **The conjecture.** The agent must guess. Uniform distribution, accuracies `0 ≤ α i ≤ 1/2`,
payoffs `g > 0 > b`. Among all formulae in `n` variables the test complexity is maximal for the XOR
of all `n` variables and for its negation. -/
theorem xor_hardest {α : Fin n → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1/2) {g b : ℝ}
    (hg : 0 < g) (hb : b < 0) (φ : Formula n) :
    cpl α g b φ ≤ cpl α g b (xorF n) ∧ cpl α g b φ ≤ cpl α g b (fun A => !(xorF n A)) := by
  have h : cpl α g b φ ≤ cpl α g b (xorF n) :=
    biInf_mono (enough_of_enough_xor h0 h1 hg hb φ)
  refine ⟨h, ?_⟩
  have e : cpl α g b (fun A => !(xorF n A)) = cpl α g b (xorF n) := by
    simp only [cpl, enough_not_xor h0 h1 hg hb]
  rw [e]; exact h

end XorForcedGuess

#print axioms XorForcedGuess.xor_hardest
