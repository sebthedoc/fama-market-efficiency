import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Neyman & Roughgarden (AAAI 2022), Question 5.2: Expected Arbitrage

Source: Eric Neyman and Tim Roughgarden,
"Strictly Proper Contract Functions Can Be Arbitrage-Free",
AAAI 2022, arXiv:2109.01308v2, Section 5, Definition 5.1 & Question 5.2.

Main results formalized here:
1. For any `n` and any strictly proper scoring rule `s : Simplex n → Fin n → ℝ`:
   - For `m = 1`: `Π₀(P; j) = s(p₀; j)` is strictly proper and free of expected arbitrage.
   - For `m = 2`: `Πᵢ(P; j) = s(pᵢ; j) - s(p_{i+1}; j)` (indices mod 2) is strictly proper
     and free of expected arbitrage.
   - For `m = 3`: the cyclic contract function `Πᵢ(P; j) = s(pᵢ; j) - s(p_{i+1}; j)` (indices mod 3)
     is strictly proper and free of expected arbitrage.
2. Instantiating with the quadratic (Brier) scoring rule `brier n p j = 2 p_j - ∑ l, p_l^2`
   gives an unconditional positive answer to Question 5.2 for all `1 ≤ m ≤ 3` and all `n`.
3. Partial negative / obstruction result for `m ≥ 4`: no doubly-stochastic linear-in-`brier`
   contract function `Πᵢ(P; j) = brier(pᵢ; j) - ∑ k, w i k * brier(pₖ; j)` (with `w ≥ 0`,
   `w i i = 0`, row sums `1`) can be free of expected arbitrage for `m ≥ 4` and `n = 2`.
   (The full question for `m ≥ 4` over arbitrary nonlinear contract functions remains open.)
-/

open scoped BigOperators

namespace NeymanRoughgarden

/-- The probability simplex `Δ_n`. -/
def Simplex (n : ℕ) := { p : Fin n → ℝ // (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }

/-- A multi-expert contract function `Π : (Δ_n)^m × [n] → ℝ^m`. -/
abbrev ContractFunction (m n : ℕ) := (Fin m → Simplex n) → Fin n → Fin m → ℝ

/-- A single-expert scoring rule `s : Δ_n × [n] → ℝ` is strictly proper if reporting the true
belief uniquely maximizes expected score on `Δ_n`. -/
def StrictlyProperRule {n : ℕ} (s : Simplex n → Fin n → ℝ) : Prop :=
  ∀ (b x : Simplex n), x ≠ b →
    ∑ j, b.val j * s x j < ∑ j, b.val j * s b j

/-- Weak inequality corollary of strict propriety. -/
lemma StrictlyProperRule.le {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) (b x : Simplex n) :
    ∑ j, b.val j * s x j ≤ ∑ j, b.val j * s b j := by
  by_cases h : x = b
  · subst h; exact le_rfl
  · exact le_of_lt (hs b x h)

/-- A contract function `Π` is strictly proper if each expert `i`'s reward uniquely maximizes
expert `i`'s expected score at their true belief `b`, for any fixed reports `p_{-i}` of others. -/
def StrictlyProper {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ∀ (i : Fin m) (b x : Simplex n) (P : Fin m → Simplex n),
    x ≠ b →
    ∑ j, b.val j * cf (Function.update P i x) j i <
      ∑ j, b.val j * cf (Function.update P i b) j i

/-- Definition 5.1 (Neyman & Roughgarden 2022): `cf` admits expected arbitrage if some coalition
`C ⊆ [m]` can deviate from `P` to `Q` (agreeing outside `C`) so that every `i ∈ C` weakly
expects at least as large a coalition total reward, and some `i ∈ C` strictly does. -/
def AdmitsExpectedArbitrage {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ∃ (C : Finset (Fin m)) (P Q : Fin m → Simplex n),
    (∀ i, i ∉ C → P i = Q i) ∧
    (∀ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k ≤
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k) ∧
    (∃ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k <
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k)

/-- `cf` is free of expected arbitrage if it does not admit expected arbitrage. -/
def FreeOfExpectedArbitrage {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ¬ AdmitsExpectedArbitrage cf

/-! ### The quadratic (Brier) scoring rule -/

/-- The quadratic (Brier) scoring rule `s_quad(p; j) = 2 p_j - ∑ l, p_l^2`. -/
def brier (n : ℕ) (p : Simplex n) (j : Fin n) : ℝ :=
  2 * p.val j - ∑ l, (p.val l) ^ 2

/-- Exact expected-score gap identity for the Brier scoring rule. -/
lemma brier_expected_diff {n : ℕ} (b x : Simplex n) :
    ∑ j, b.val j * (brier n b j - brier n x j) =
      ∑ j, (b.val j - x.val j) ^ 2 := by
  have hb : ∑ j, b.val j = 1 := b.property.2
  calc
    ∑ j, b.val j * (brier n b j - brier n x j)
        = ∑ j, b.val j * (2 * b.val j - 2 * x.val j -
            ∑ l, (b.val l) ^ 2 + ∑ l, (x.val l) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [brier]; ring
    _ = 2 * ∑ j, (b.val j) ^ 2 - 2 * ∑ j, b.val j * x.val j -
          (∑ j, b.val j) * (∑ l, (b.val l) ^ 2) +
          (∑ j, b.val j) * (∑ l, (x.val l) ^ 2) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ j, b.val j * (2 * b.val j) = 2 * ∑ j, (b.val j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j, b.val j * (2 * x.val j) = 2 * ∑ j, b.val j * x.val j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h3 : ∑ j, b.val j * ∑ l, (b.val l) ^ 2 = (∑ j, b.val j) * ∑ l, (b.val l) ^ 2 := by
            rw [Finset.sum_mul]
          have h4 : ∑ j, b.val j * ∑ l, (x.val l) ^ 2 = (∑ j, b.val j) * ∑ l, (x.val l) ^ 2 := by
            rw [Finset.sum_mul]
          rw [h1, h2, h3, h4]
    _ = ∑ j, (b.val j) ^ 2 - 2 * ∑ j, b.val j * x.val j + ∑ j, (x.val j) ^ 2 := by
          rw [hb]; ring
    _ = ∑ j, (b.val j - x.val j) ^ 2 := by
          have : ∀ j : Fin n, (b.val j - x.val j) ^ 2 =
              (b.val j) ^ 2 - 2 * (b.val j * x.val j) + (x.val j) ^ 2 := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The Brier scoring rule is strictly proper on `Δ_n` for every `n`. -/
theorem brier_strictlyProperRule (n : ℕ) : StrictlyProperRule (brier n) := by
  intro b x hne
  have hdiff : ∑ j, b.val j * brier n b j - ∑ j, b.val j * brier n x j =
      ∑ j, (b.val j - x.val j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub] using brier_expected_diff b x
  have hpos : 0 < ∑ j, (b.val j - x.val j) ^ 2 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (b.val j - x.val j) ^ 2 :=
      fun j _ => sq_nonneg _
    have hle : 0 ≤ ∑ j, (b.val j - x.val j) ^ 2 := Finset.sum_nonneg hnonneg
    refine lt_of_le_of_ne hle (fun hzero => hne ?_)
    have hzero' : ∑ j, (b.val j - x.val j) ^ 2 = 0 := hzero.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero'
    apply Subtype.ext
    funext j
    have hj := hall j (Finset.mem_univ j)
    have hsub : b.val j - x.val j = 0 := sq_eq_zero_iff.mp hj
    linarith
  linarith

/-! ### Part 1: Positive solution for `m = 1, 2, 3` and all `n` -/

/-- Single-expert contract function. -/
def singleRule {n : ℕ} (s : Simplex n → Fin n → ℝ) : ContractFunction 1 n :=
  fun P j _ => s (P 0) j

theorem singleRule_strictlyProper {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) : StrictlyProper (singleRule s) := by
  intro i b x P hne
  fin_cases i
  simpa [singleRule] using hs b x hne

theorem singleRule_freeOfExpectedArbitrage {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) : FreeOfExpectedArbitrage (singleRule s) := by
  rintro ⟨C, P, Q, _, _, ⟨i, hi, hlt⟩⟩
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  have hC : C = {0} := by
    ext k; fin_cases k; simp [hi]
  subst hC
  have hbound := hs.le (P 0) (Q 0)
  simp only [Finset.sum_singleton, singleRule] at hlt
  linarith

/-- Cyclic difference contract function: `Πᵢ(P; j) = s(pᵢ; j) - s(p_{i+1 mod m}; j)`. -/
def cyclicRule (m : ℕ) [NeZero m] {n : ℕ} (s : Simplex n → Fin n → ℝ) : ContractFunction m n :=
  fun P j i => s (P i) j - s (P (i + 1)) j

theorem cyclicRule_strictlyProper {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : Simplex n → Fin n → ℝ} (hs : StrictlyProperRule s) :
    StrictlyProper (cyclicRule m s) := by
  intro i b x P hne
  have hne_succ : i + 1 ≠ i := by
    intro heq
    have hval : (i + 1).val = i.val := congrArg Fin.val heq
    have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
    rw [Fin.val_add, h1] at hval
    have hi_lt : i.val < m := i.isLt
    by_cases hwrap : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hupd_b : Function.update P i b (i + 1) = P (i + 1) :=
    Function.update_of_ne hne_succ b P
  have hupd_x : Function.update P i x (i + 1) = P (i + 1) :=
    Function.update_of_ne hne_succ x P
  have hdiff := hs b x hne
  have hl : ∑ j, b.val j * cyclicRule m s (Function.update P i x) j i =
      ∑ j, b.val j * s x j - ∑ j, b.val j * s (P (i + 1)) j := by
    simp only [cyclicRule, Function.update_self, hupd_x, mul_sub, Finset.sum_sub_distrib]
  have hr : ∑ j, b.val j * cyclicRule m s (Function.update P i b) j i =
      ∑ j, b.val j * s b j - ∑ j, b.val j * s (P (i + 1)) j := by
    simp only [cyclicRule, Function.update_self, hupd_b, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Helper: when a coalition sum reduces to `s(P a) - s(P c)` with `c ∉ C`, no expected arbitrage
can occur for that coalition. -/
private lemma no_arb_pair_telescope {m n : ℕ} [NeZero m] {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s)
    {C : Finset (Fin m)} {P Q : Fin m → Simplex n}
    (hagree : ∀ i, i ∉ C → P i = Q i)
    (a c : Fin m) (ha : a ∈ C) (hc : c ∉ C)
    (hsum : ∀ (R : Fin m → Simplex n) (j : Fin n),
      ∑ k ∈ C, cyclicRule m s R j k = s (R a) j - s (R c) j)
    (hle : ∀ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cyclicRule m s P j k ≤
      ∑ j, (P i).val j * ∑ k ∈ C, cyclicRule m s Q j k) :
    ¬ ∃ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cyclicRule m s P j k <
      ∑ j, (P i).val j * ∑ k ∈ C, cyclicRule m s Q j k := by
  have hQeq : Q c = P c := (hagree c hc).symm
  have hpa_le : ∑ j, (P a).val j * s (P a) j ≤ ∑ j, (P a).val j * s (Q a) j := by
    have h := hle a ha
    simp_rw [hsum, hQeq, mul_sub, Finset.sum_sub_distrib] at h
    linarith
  have hQa : Q a = P a := by
    by_contra hne
    have hlt := hs (P a) (Q a) hne
    linarith
  rintro ⟨i, _, hlt⟩
  simp_rw [hsum, hQa, hQeq] at hlt
  exact lt_irrefl _ hlt

/-- For `m = 2` and any `n`, the cyclic rule is free of expected arbitrage. -/
theorem cyclicRule_two_freeOfExpectedArbitrage {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) : FreeOfExpectedArbitrage (cyclicRule 2 s) := by
  rintro ⟨C, P, Q, hagree, hle, hlt⟩
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {0, 1} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hC
    obtain ⟨i, _, hi⟩ := hlt
    have hsum : ∀ R j, ∑ k ∈ ({0, 1} : Finset (Fin 2)), cyclicRule 2 s R j k = 0 := by
      intro R j; simp [cyclicRule]; ring
    simp_rw [hsum, mul_zero, Finset.sum_const_zero] at hi
    exact lt_irrefl _ hi
  · have hC : C = {0} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hC
    exact no_arb_pair_telescope hs hagree 0 1 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]) hle hlt
  · have hC : C = {1} := by ext k; fin_cases k <;> simp [h0, h1]
    subst hC
    exact no_arb_pair_telescope hs hagree 1 0 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]) hle hlt
  · have hC : C = ∅ := by ext k; fin_cases k <;> simp [h0, h1]
    subst hC
    obtain ⟨i, hi, _⟩ := hlt
    simp at hi

/-- For `m = 3` and any `n`, the cyclic rule `Πᵢ(P; j) = s(pᵢ; j) - s(p_{i+1 mod 3}; j)`
is free of expected arbitrage. -/
theorem cyclicRule_three_freeOfExpectedArbitrage {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) : FreeOfExpectedArbitrage (cyclicRule 3 s) := by
  rintro ⟨C, P, Q, hagree, hle, hlt⟩
  by_cases h0 : (0 : Fin 3) ∈ C <;>
    by_cases h1 : (1 : Fin 3) ∈ C <;>
    by_cases h2 : (2 : Fin 3) ∈ C
  · -- C = {0, 1, 2}
    have hC : C = {0, 1, 2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    obtain ⟨i, _, hi⟩ := hlt
    have hsum : ∀ R j, ∑ k ∈ ({0, 1, 2} : Finset (Fin 3)), cyclicRule 3 s R j k = 0 := by
      intro R j; simp [cyclicRule]; ring
    simp_rw [hsum, mul_zero, Finset.sum_const_zero] at hi
    exact lt_irrefl _ hi
  · -- C = {0, 1}
    have hC : C = {0, 1} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 0 2 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]; ring) hle hlt
  · -- C = {0, 2} = {2, 0}
    have hC : C = {0, 2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 2 1 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]; ring) hle hlt
  · -- C = {0}
    have hC : C = {0} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 0 1 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]) hle hlt
  · -- C = {1, 2}
    have hC : C = {1, 2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 1 0 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]; ring) hle hlt
  · -- C = {1}
    have hC : C = {1} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 1 2 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]) hle hlt
  · -- C = {2}
    have hC : C = {2} := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    exact no_arb_pair_telescope hs hagree 2 0 (by simp) (by simp)
      (fun R j => by simp [cyclicRule]) hle hlt
  · -- C = ∅
    have hC : C = ∅ := by ext k; fin_cases k <;> simp [h0, h1, h2]
    subst hC
    obtain ⟨i, hi, _⟩ := hlt
    simp at hi

/-- Unconditional positive answer to Question 5.2 for `m = 1` and all `n`. -/
theorem exists_free_of_expected_arbitrage_m1 (n : ℕ) :
    ∃ cf : ContractFunction 1 n, StrictlyProper cf ∧ FreeOfExpectedArbitrage cf :=
  ⟨singleRule (brier n),
   singleRule_strictlyProper (brier_strictlyProperRule n),
   singleRule_freeOfExpectedArbitrage (brier_strictlyProperRule n)⟩

/-- Unconditional positive answer to Question 5.2 for `m = 2` and all `n`. -/
theorem exists_free_of_expected_arbitrage_m2 (n : ℕ) :
    ∃ cf : ContractFunction 2 n, StrictlyProper cf ∧ FreeOfExpectedArbitrage cf :=
  ⟨cyclicRule 2 (brier n),
   cyclicRule_strictlyProper (by omega) (brier_strictlyProperRule n),
   cyclicRule_two_freeOfExpectedArbitrage (brier_strictlyProperRule n)⟩

/-- Unconditional positive answer to Question 5.2 for `m = 3` and all `n`. -/
theorem exists_free_of_expected_arbitrage_m3 (n : ℕ) :
    ∃ cf : ContractFunction 3 n, StrictlyProper cf ∧ FreeOfExpectedArbitrage cf :=
  ⟨cyclicRule 3 (brier n),
   cyclicRule_strictlyProper (by omega) (brier_strictlyProperRule n),
   cyclicRule_three_freeOfExpectedArbitrage (brier_strictlyProperRule n)⟩

/-- Combined positive answer to Question 5.2 for all `1 ≤ m ≤ 3` and all `n`. -/
theorem exists_free_of_expected_arbitrage_le3 (m n : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    ∃ cf : ContractFunction m n, StrictlyProper cf ∧ FreeOfExpectedArbitrage cf := by
  match m with
  | 1 => exact exists_free_of_expected_arbitrage_m1 n
  | 2 => exact exists_free_of_expected_arbitrage_m2 n
  | 3 => exact exists_free_of_expected_arbitrage_m3 n

/-! ### Part 2: Obstruction for `m ≥ 4` (linear-in-`brier` contract functions) -/

/-- A linear-in-`brier` contract function determined by a weight matrix `w`. -/
def linearBrierRule {m : ℕ} (w : Fin m → Fin m → ℝ) : ContractFunction m 2 :=
  fun P j i => brier 2 (P i) j - ∑ k, w i k * brier 2 (P k) j

/-- Binary simplex point `(t, 1 - t)` for `0 ≤ t ≤ 1`. -/
def binPt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Simplex 2 :=
  ⟨fun j => if j = 0 then t else 1 - t,
   fun j => by fin_cases j <;> simp <;> linarith,
   by simp [Fin.sum_univ_two]⟩

/-- Expected Brier score difference between two binary points. -/
private lemma brier2_exp_diff (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j : Fin 2, (binPt p hp0 hp1).val j *
      (brier 2 (binPt q hq0 hq1) j - brier 2 (binPt p hp0 hp1) j) =
      -2 * (p - q) ^ 2 := by
  have h := brier_expected_diff (binPt p hp0 hp1) (binPt q hq0 hq1)
  have hl : ∑ j : Fin 2, (binPt p hp0 hp1).val j *
      (brier 2 (binPt p hp0 hp1) j - brier 2 (binPt q hq0 hq1) j) =
      ∑ j : Fin 2, (binPt p hp0 hp1).val j *
      (brier 2 (binPt q hq0 hq1) j - brier 2 (binPt p hp0 hp1) j) * (-1) := by
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_mul] at hl
  have hsq : ∑ j : Fin 2, ((binPt p hp0 hp1).val j - (binPt q hq0 hq1).val j) ^ 2 =
      2 * (p - q) ^ 2 := by
    simp [Fin.sum_univ_two, binPt]; ring
  linarith

private lemma brier2_exp_diff_other (p r q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j : Fin 2, (binPt p hp0 hp1).val j *
      (brier 2 (binPt q hq0 hq1) j - brier 2 (binPt r hr0 hr1) j) =
      2 * (p - r) ^ 2 - 2 * (p - q) ^ 2 := by
  simp [Fin.sum_univ_two, brier, binPt]; ring

/-- For any stochastic weight matrix `w` with `0 ≤ w i k`, `w i i = 0`, and `∑ k, w i k = 1`
on `m ≥ 4` experts, there exist distinct `a, b : Fin m` with `w a b < 1` and `w b a < 1`. -/
lemma exists_pair_lt_one {m : ℕ} (hm : 4 ≤ m) (w : Fin m → Fin m → ℝ)
    (hnn : ∀ i k, 0 ≤ w i k) (hrow : ∀ i, ∑ k, w i k = 1) :
    ∃ a b : Fin m, a ≠ b ∧ w a b < 1 ∧ w b a < 1 := by
  classical
  -- Each row `i` has at most one `k` with `w i k = 1`.
  have hrow_one : ∀ i : Fin m, (Finset.univ.filter (fun k => w i k = 1)).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr ?_
    intro k1 hk1 k2 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    by_contra hne
    have hsum_ge : w i k1 + w i k2 ≤ ∑ k, w i k := by
      have hsub : ({k1, k2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      calc w i k1 + w i k2 = ∑ k ∈ ({k1, k2} : Finset (Fin m)), w i k := by
            simp [Finset.sum_pair hne]
        _ ≤ ∑ k, w i k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn i k)
    linarith [hrow i]
  let S : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (w p.1 p.2 = 1 ∨ w p.2 p.1 = 1))
  let E : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p => p.1 = p.2 → False)
  let O1 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => w p.1 p.2 = 1)
  let O2 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => w p.2 p.1 = 1)
  have hO1_card : O1.card ≤ m := by
    have hbi : O1 = Finset.univ.biUnion
        (fun i => (Finset.univ.filter (fun k => w i k = 1)).image (fun k => (i, k))) := by
      ext ⟨i, k⟩; simp [O1]
    rw [hbi]
    calc (Finset.univ.biUnion _).card
        ≤ ∑ i : Fin m, ((Finset.univ.filter (fun k => w i k = 1)).image (fun k => (i, k))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin m, (Finset.univ.filter (fun k => w i k = 1)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hrow_one i
      _ = m := by simp
  have hO2_card : O2.card ≤ m := by
    have hmap : O2 = O1.image Prod.swap := by
      ext ⟨i, k⟩; simp [O1, O2, Prod.swap]
    rw [hmap]
    exact le_trans Finset.card_image_le hO1_card
  have hS_card : S.card ≤ 2 * m := by
    have hsub : S ⊆ O1 ∪ O2 := by
      intro p hp
      simp only [S, O1, O2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    calc S.card ≤ (O1 ∪ O2).card := Finset.card_le_card hsub
      _ ≤ O1.card + O2.card := Finset.card_union_le O1 O2
      _ ≤ m + m := Nat.add_le_add hO1_card hO2_card
      _ = 2 * m := by omega
  have hE_card : E.card = m * m - m := by
    have hcompl : E = Finset.univ \ (Finset.univ.image (fun i : Fin m => (i, i))) := by
      ext ⟨i, k⟩; simp [E]
    rw [hcompl, Finset.card_sdiff]
    have hdiag : (Finset.univ.image (fun i : Fin m => (i, i))).card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij; exact congrArg Prod.fst hij
    simp [hdiag]
  have hlt_card : S.card < E.card := by
    have hmul : 3 * m < m * m := by nlinarith
    omega
  have hnot_sub : ¬ E ⊆ S := fun hsub => not_lt_of_ge (Finset.card_le_card hsub) hlt_card
  obtain ⟨⟨a, b⟩, hEab, hnotSab⟩ := Finset.not_subset.mp hnot_sub
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hEab
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or] at hnotSab
  have hne : a ≠ b := hEab
  have hnot1 : w a b ≠ 1 := (hnotSab hne).1
  have hnot2 : w b a ≠ 1 := (hnotSab hne).2
  have hle1 : w a b ≤ 1 := by
    calc w a b ≤ ∑ k, w a k := Finset.single_le_sum (fun k _ => hnn a k) (Finset.mem_univ b)
      _ = 1 := hrow a
  have hle2 : w b a ≤ 1 := by
    calc w b a ≤ ∑ k, w b k := Finset.single_le_sum (fun k _ => hnn b k) (Finset.mem_univ a)
      _ = 1 := hrow b
  exact ⟨a, b, hne, lt_of_le_of_ne hle1 hnot1, lt_of_le_of_ne hle2 hnot2⟩

/-- Obstruction for `m ≥ 4`: no linear-in-`brier` contract function with `w ≥ 0`, `w i i = 0`,
and row sums `1` is free of expected arbitrage for `m ≥ 4` and `n = 2`. -/
theorem linearBrierRule_admits_expected_arbitrage_ge4 {m : ℕ} (hm : 4 ≤ m)
    (w : Fin m → Fin m → ℝ)
    (hnn : ∀ i k, 0 ≤ w i k) (hdiag : ∀ i, w i i = 0) (hrow : ∀ i, ∑ k, w i k = 1) :
    AdmitsExpectedArbitrage (linearBrierRule w) := by
  classical
  obtain ⟨a, b, hne, hwab, hwba⟩ := exists_pair_lt_one hm w hnn hrow
  have hca_pos : 0 < 1 - w b a := by linarith
  have hcb_pos : 0 < 1 - w a b := by linarith
  have hca_le : 1 - w b a ≤ 1 := by linarith [hnn b a]
  have hcb_le : 1 - w a b ≤ 1 := by linarith [hnn a b]
  let ε : ℝ := min (1 - w b a) (1 - w a b) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_ca : ε < 1 - w b a := by
    change min (1 - w b a) (1 - w a b) / 2 < 1 - w b a
    have : min (1 - w b a) (1 - w a b) ≤ 1 - w b a := min_le_left _ _
    linarith
  have hε_lt_cb : ε < 1 - w a b := by
    change min (1 - w b a) (1 - w a b) / 2 < 1 - w a b
    have : min (1 - w b a) (1 - w a b) ≤ 1 - w a b := min_le_right _ _
    linarith
  have hε_le1 : ε ≤ 1 := by linarith
  have h1mε_pos : 0 ≤ 1 - ε := by linarith
  have h1mε_le1 : 1 - ε ≤ 1 := by linarith
  let p0 : Simplex 2 := binPt 0 le_rfl (by norm_num)
  let p1 : Simplex 2 := binPt 1 (by norm_num) le_rfl
  let q0 : Simplex 2 := binPt ε (le_of_lt hε_pos) hε_le1
  let q1 : Simplex 2 := binPt (1 - ε) h1mε_pos h1mε_le1
  let C : Finset (Fin m) := {a, b}
  let P : Fin m → Simplex 2 := fun i => if i = a then p0 else if i = b then p1 else p0
  let Q : Fin m → Simplex 2 := fun i => if i = a then q0 else if i = b then q1 else p0
  have hPa : P a = p0 := by simp [P]
  have hPb : P b = p1 := by simp [P, hne.symm]
  have hQa : Q a = q0 := by simp [Q]
  have hQb : Q b = q1 := by simp [Q, hne.symm]
  have hagree : ∀ i, i ∉ C → P i = Q i := by
    intro i hi
    simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [P, Q, hi.1, hi.2]
  have hcoal_diff : ∀ j : Fin 2,
      (∑ k ∈ C, linearBrierRule w Q j k) - (∑ k ∈ C, linearBrierRule w P j k) =
        (1 - w b a) * (brier 2 q0 j - brier 2 p0 j) +
        (1 - w a b) * (brier 2 q1 j - brier 2 p1 j) := by
    intro j
    have hdiff_k : ∀ k : Fin m,
        linearBrierRule w Q j k - linearBrierRule w P j k =
          (brier 2 (Q k) j - brier 2 (P k) j) -
          (w k a * (brier 2 q0 j - brier 2 p0 j) + w k b * (brier 2 q1 j - brier 2 p1 j)) := by
      intro k
      simp only [linearBrierRule]
      have hsum_diff : ∑ t, w k t * brier 2 (Q t) j - ∑ t, w k t * brier 2 (P t) j =
          w k a * (brier 2 q0 j - brier 2 p0 j) + w k b * (brier 2 q1 j - brier 2 p1 j) := by
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ t, t ∉ C →
            w k t * brier 2 (Q t) j - w k t * brier 2 (P t) j = 0 := by
          intro t ht; rw [← hagree t ht]; ring
        rw [← Finset.sum_subset (Finset.subset_univ C) (fun t _ ht => hzero t ht)]
        simp [C, Finset.sum_pair hne, hPa, hPb, hQa, hQb, mul_sub]
      linarith
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff_k]
    simp only [C, Finset.sum_pair hne, hPa, hPb, hQa, hQb, hdiag]
    ring
  have hexp_a : ∑ j : Fin 2, (P a).val j * ∑ k ∈ C, linearBrierRule w Q j k -
      ∑ j : Fin 2, (P a).val j * ∑ k ∈ C, linearBrierRule w P j k > 0 := by
    rw [← Finset.sum_sub_distrib]
    have heq : ∑ j : Fin 2, ((P a).val j * ∑ k ∈ C, linearBrierRule w Q j k -
          (P a).val j * ∑ k ∈ C, linearBrierRule w P j k) =
        (1 - w b a) * (-2 * (0 - ε) ^ 2) +
        (1 - w a b) * (2 * (0 - 1) ^ 2 - 2 * (0 - (1 - ε)) ^ 2) := by
      calc _ = ∑ j : Fin 2, p0.val j *
              ((1 - w b a) * (brier 2 q0 j - brier 2 p0 j) +
               (1 - w a b) * (brier 2 q1 j - brier 2 p1 j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPa, ← mul_sub, hcoal_diff]
        _ = (1 - w b a) * ∑ j : Fin 2, p0.val j * (brier 2 q0 j - brier 2 p0 j) +
            (1 - w a b) * ∑ j : Fin 2, p0.val j * (brier 2 q1 j - brier 2 p1 j) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [brier2_exp_diff 0 ε, brier2_exp_diff_other 0 1 (1 - ε)]
    rw [heq]
    nlinarith
  have hexp_b : ∑ j : Fin 2, (P b).val j * ∑ k ∈ C, linearBrierRule w Q j k -
      ∑ j : Fin 2, (P b).val j * ∑ k ∈ C, linearBrierRule w P j k > 0 := by
    rw [← Finset.sum_sub_distrib]
    have heq : ∑ j : Fin 2, ((P b).val j * ∑ k ∈ C, linearBrierRule w Q j k -
          (P b).val j * ∑ k ∈ C, linearBrierRule w P j k) =
        (1 - w b a) * (2 * (1 - 0) ^ 2 - 2 * (1 - ε) ^ 2) +
        (1 - w a b) * (-2 * (1 - (1 - ε)) ^ 2) := by
      calc _ = ∑ j : Fin 2, p1.val j *
              ((1 - w b a) * (brier 2 q0 j - brier 2 p0 j) +
               (1 - w a b) * (brier 2 q1 j - brier 2 p1 j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPb, ← mul_sub, hcoal_diff]
        _ = (1 - w b a) * ∑ j : Fin 2, p1.val j * (brier 2 q0 j - brier 2 p0 j) +
            (1 - w a b) * ∑ j : Fin 2, p1.val j * (brier 2 q1 j - brier 2 p1 j) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [brier2_exp_diff_other 1 0 ε, brier2_exp_diff 1 (1 - ε)]
    rw [heq]
    nlinarith
  refine ⟨C, P, Q, hagree, ?_, ⟨a, by simp [C], by linarith⟩⟩
  intro i hi
  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> linarith

end NeymanRoughgarden

#print axioms NeymanRoughgarden.exists_free_of_expected_arbitrage_le3
#print axioms NeymanRoughgarden.linearBrierRule_admits_expected_arbitrage_ge4
