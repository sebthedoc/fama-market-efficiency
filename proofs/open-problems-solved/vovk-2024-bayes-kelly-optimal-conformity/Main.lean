import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Vovk (2024): Optimal Conformity Measure and Betting Martingale

Source: Vladimir Vovk, "An optimality property of the Bayes–Kelly algorithm",
arXiv:2402.03035v1 [stat.ME] (5 Feb 2024), Section 4, p. 9.

Printed question:
  "When only given the alternative hypothesis Q, how do we choose the pair (A, B),
   where B is the betting martingale, optimally?"

This file formalizes two results:
1. `vovk_optimal_pair_exists`: For any finite alphabet / horizon (modeled via a finite
   nonempty type `A` of bag-preorder conformity measures) and finite outcome bin space `α`,
   there exists an optimal pair `(aStar, fStar)` attaining the supremum of expected log
   wealth `E_Q[log f]` over all conformity measures `a : A` and all valid betting densities
   `f : α → ℝ` (`0 ≤ f`, `∑ f = |α|`), equal to `max_{a : A} D(push a ‖ U)`.
   (This includes a self-contained proof of the finite discrete form of Vovk's Theorem 3.2,
   eq. (8), via Gibbs' inequality.)
2. `greedy_conformity_strictly_suboptimal`: For `Z = Fin 3`, `N = 3`, and the explicit
   3-point distribution `Q_ex` with `Q_ex (1, 0, 2) = 1/2`, `Q_ex (0, 1, 0) = 1/4`,
   `Q_ex (2, 0, 1) = 1/4`:
   - The unique step-2-optimal conformity choices (over all 9 pairs `(r01, r02) ∈ Rel × Rel`,
     including all ties) are `(lt, lt)` and `(gt, gt)`, achieving `(3/4) * log 3 - log 2`.
   - Every greedy choice paired with ANY step-3 total preorder (all 27 rank functions
     `rk : Fin 3 → Fin 3` on `{0, 1, 2}` and all 3 comparisons `r001 : Rel` on `{0, 0, 1}`,
     including all ties) achieves total 3-step KL at most `log 3 - (3/4) * log 2`.
   - The non-greedy choice `(lt, gt)` has step-2 KL equal to `0`, yet paired with
     `rk = id` (`0 < 1 < 2`) and `r001 = gt` (`1 < 0`) achieves total 3-step KL equal to
     `(11/8) * log 3 - log 2`.
   - The exact strict gap is `(1/8) * log (27 / 4) > 0`.
3. `vovk_counterexample_nonvacuous`: Concrete non-vacuity check verifying all hypotheses
   of both theorems simultaneously on `Q_ex`.
-/

namespace VovkBayesKelly

open scoped BigOperators

/-! ## Core definitions: KL divergence from uniform and expected log payoff -/

noncomputable def klUnifTerm (card : ℝ) (p : ℝ) : ℝ :=
  if p = 0 then 0 else p * Real.log (card * p)

noncomputable def klUnif {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, klUnifTerm (Fintype.card α : ℝ) (p x)

noncomputable def expectedLogPayoff {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x : α, if p x = 0 then 0 else p x * Real.log (f x)

def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

def IsBettingDensity {α : Type*} [Fintype α] (f : α → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∑ x : α, f x = (Fintype.card α : ℝ)

/-! ## Gibbs' inequality and Theorem 1 (finite extension of Vovk's eq. (8)) -/

theorem expectedLogPayoff_le_klUnif {α : Type*} [Fintype α] [Nonempty α]
    (p f : α → ℝ) (hp : IsProbDist p) (hf : IsBettingDensity f)
    (hpos : ∀ x, 0 < p x → 0 < f x) :
    expectedLogPayoff p f ≤ klUnif p := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : α,
      (if p x = 0 then 0 else p x * Real.log (f x)) -
        klUnifTerm (Fintype.card α : ℝ) (p x) ≤
      f x / (Fintype.card α : ℝ) - p x := by
    intro x
    by_cases hx : p x = 0
    · simp only [klUnifTerm, hx, ↓reduceIte, sub_self, sub_zero]
      exact div_nonneg (hf.1 x) (le_of_lt hcard_pos)
    · have hpx : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hx)
      have hfx : 0 < f x := hpos x hpx
      have hnp : 0 < (Fintype.card α : ℝ) * p x := mul_pos hcard_pos hpx
      have hdiv_pos : 0 < f x / ((Fintype.card α : ℝ) * p x) := div_pos hfx hnp
      have hlog : Real.log (f x / ((Fintype.card α : ℝ) * p x)) ≤
          f x / ((Fintype.card α : ℝ) * p x) - 1 :=
        Real.log_le_sub_one_of_pos hdiv_pos
      have hlog_eq : Real.log (f x / ((Fintype.card α : ℝ) * p x)) =
          Real.log (f x) - Real.log ((Fintype.card α : ℝ) * p x) :=
        Real.log_div (ne_of_gt hfx) (ne_of_gt hnp)
      simp only [klUnifTerm, hx, ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog) (le_of_lt hpx)
      calc
        p x * Real.log (f x) - p x * Real.log ((Fintype.card α : ℝ) * p x)
            = p x * (Real.log (f x) - Real.log ((Fintype.card α : ℝ) * p x)) := by ring
        _ ≤ p x * (f x / ((Fintype.card α : ℝ) * p x) - 1) := hmul
        _ = f x / (Fintype.card α : ℝ) - p x := by field_simp [hx, ne_of_gt hcard_pos]
  have hsum : expectedLogPayoff p f - klUnif p ≤
      ∑ x : α, (f x / (Fintype.card α : ℝ) - p x) := by
    rw [expectedLogPayoff, klUnif, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => hterm x
  have hrhs : ∑ x : α, (f x / (Fintype.card α : ℝ) - p x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hf.2, hp.2,
      div_self (ne_of_gt hcard_pos), sub_self]
  linarith

theorem bayesKelly_attains_klUnif {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : IsProbDist p) :
    let fStar : α → ℝ := fun x => (Fintype.card α : ℝ) * p x
    IsBettingDensity fStar ∧
    (∀ x, 0 < p x → 0 < fStar x) ∧
    expectedLogPayoff p fStar = klUnif p := by
  intro fStar
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨fun x => mul_nonneg (le_of_lt hcard_pos) (hp.1 x), ?_⟩,
          fun x hx => mul_pos hcard_pos hx,
          rfl⟩
  simp only [fStar, ← Finset.mul_sum, hp.2, mul_one]

/-- **Theorem 1 (Finite extension of Vovk's eq. (8)).**
For any finite nonempty set `A` of bag-preorder conformity measures and finite nonempty
outcome bin space `α`, there exists an optimal conformity measure `aStar : A` and its
Bayes–Kelly betting density `fStar` that jointly maximize `expectedLogPayoff` over all
`(a, f)` and attain `max_{a : A} klUnif (push a)`. -/
theorem vovk_optimal_pair_exists {A α : Type*}
    [Fintype A] [Nonempty A] [Fintype α] [Nonempty α]
    (push : A → α → ℝ)
    (hpush : ∀ a, IsProbDist (push a)) :
    ∃ (aStar : A) (fStar : α → ℝ),
      IsBettingDensity fStar ∧
      (∀ x, 0 < push aStar x → 0 < fStar x) ∧
      expectedLogPayoff (push aStar) fStar = klUnif (push aStar) ∧
      (∀ a : A, klUnif (push a) ≤ klUnif (push aStar)) ∧
      (∀ (a : A) (f : α → ℝ),
        IsBettingDensity f →
        (∀ x, 0 < push a x → 0 < f x) →
        expectedLogPayoff (push a) f ≤ expectedLogPayoff (push aStar) fStar) := by
  obtain ⟨aStar, _, haStar⟩ :=
    Finset.exists_max_image (Finset.univ : Finset A) (fun a => klUnif (push a))
      Finset.univ_nonempty
  let fStar : α → ℝ := fun x => (Fintype.card α : ℝ) * push aStar x
  obtain ⟨hfStar_den, hfStar_pos, hfStar_eq⟩ := bayesKelly_attains_klUnif (push aStar) (hpush aStar)
  refine ⟨aStar, fStar, hfStar_den, hfStar_pos, hfStar_eq,
    fun a => haStar a (Finset.mem_univ a), ?_⟩
  intro a f hf hpos
  calc
    expectedLogPayoff (push a) f
        ≤ klUnif (push a) := expectedLogPayoff_le_klUnif (push a) f (hpush a) hf hpos
    _ ≤ klUnif (push aStar) := haStar a (Finset.mem_univ a)
    _ = expectedLogPayoff (push aStar) fStar := hfStar_eq.symm

/-! ## Theorem 2: Exact non-myopicity counterexample on `Z = Fin 3`, `N = 3` -/

/-- Total preorder comparison between two conformity scores (including ties). -/
inductive Rel : Type
  | lt
  | gt
  | eq
  deriving DecidableEq, Repr

instance : Fintype Rel where
  elems := {Rel.lt, Rel.gt, Rel.eq}
  complete x := by cases x <;> simp

/-- Exact 3-point alternative distribution on `Fin 3 × Fin 3 × Fin 3`. -/
noncomputable def Q_ex : Fin 3 × Fin 3 × Fin 3 → ℝ
  | (1, 0, 2) => 1 / 2
  | (0, 1, 0) => 1 / 4
  | (2, 0, 1) => 1 / 4
  | _ => 0

theorem Q_ex_isProbDist : IsProbDist Q_ex := by
  constructor
  · intro ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [Q_ex]
  · simp only [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three, Q_ex]

/-- Conformal p-value bin probability for a uniform spread over `[lt_cnt, lt_cnt + eq_cnt)`. -/
noncomputable def binProb (lt_cnt eq_cnt n : ℕ) (b : Fin n) : ℝ :=
  if lt_cnt ≤ b.val ∧ b.val < lt_cnt + eq_cnt then (1 : ℝ) / (eq_cnt : ℝ) else 0

/-- Step-2 bin probabilities for `z_2 = 0` in `{0, x}` under comparison `r` of `0` vs `x`. -/
noncomputable def s2_first (r : Rel) (b : Fin 2) : ℝ :=
  match r with
  | .lt => binProb 0 1 2 b
  | .gt => binProb 1 1 2 b
  | .eq => binProb 0 2 2 b

/-- Step-2 bin probabilities for `z_2 = x` in `{0, x}` under comparison `r` of `0` vs `x`. -/
noncomputable def s2_second (r : Rel) (b : Fin 2) : ℝ :=
  match r with
  | .lt => binProb 1 1 2 b
  | .gt => binProb 0 1 2 b
  | .eq => binProb 0 2 2 b

/-- Marginal step-2 distribution of `b_2 ∈ Fin 2` under `Q_ex` and `(r01, r02)`. -/
noncomputable def step2Dist (r01 r02 : Rel) (b : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * s2_first r01 b +
  (1 / 4 : ℝ) * s2_second r01 b +
  (1 / 4 : ℝ) * s2_first r02 b

/-- Step-3 bin probabilities for `z_3 = x` in `{0, 1, 2}` under rank function `rk : Fin 3 → Fin 3`. -/
noncomputable def s3_123 (rk : Fin 3 → Fin 3) (x : Fin 3) (b : Fin 3) : ℝ :=
  let lt_cnt := (Finset.univ.filter fun y : Fin 3 => rk y < rk x).card
  let eq_cnt := (Finset.univ.filter fun y : Fin 3 => rk y = rk x).card
  binProb lt_cnt eq_cnt 3 b

/-- Step-3 bin probabilities for `z_3 = 0` in `{0, 0, 1}` under comparison `r001` of `0` vs `1`. -/
noncomputable def s3_001 (r001 : Rel) (b : Fin 3) : ℝ :=
  match r001 with
  | .lt => binProb 0 2 3 b
  | .gt => binProb 1 2 3 b
  | .eq => binProb 0 3 3 b

/-- Joint distribution of `(b_2, b_3) ∈ Fin 2 × Fin 3` under `Q_ex` and `(r01, r02, rk, r001)`. -/
noncomputable def jointDist (r01 r02 : Rel) (rk : Fin 3 → Fin 3) (r001 : Rel)
    (b : Fin 2 × Fin 3) : ℝ :=
  (1 / 2 : ℝ) * s2_first r01 b.1 * s3_123 rk 2 b.2 +
  (1 / 4 : ℝ) * s2_second r01 b.1 * s3_001 r001 b.2 +
  (1 / 4 : ℝ) * s2_first r02 b.1 * s3_123 rk 1 b.2

/-! ### Helper log lemmas (pure integer arithmetic via `Real.log_lt_log`) -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

private lemma log_five_eighths_bound :
    (5 / 8 : ℝ) * Real.log 5 + (3 / 8 : ℝ) * Real.log 3 - 2 * Real.log 2 <
    (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  have h : Real.log ((5 : ℝ) ^ 5) < Real.log ((3 : ℝ) ^ 3 * (2 : ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

private lemma log_half_bound :
    (0 : ℝ) < (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  have h : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

private lemma kl_step2_3_1 :
    klUnifTerm 2 (3 / 4) + klUnifTerm 2 (1 / 4) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

private lemma kl_step2_5_3 :
    klUnifTerm 2 (5 / 8) + klUnifTerm 2 (3 / 8) =
    (5 / 8 : ℝ) * Real.log 5 + (3 / 8 : ℝ) * Real.log 3 - 2 * Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h4]
  ring

private lemma kl_step2_half_single :
    klUnifTerm 2 (1 / 2) = 0 := by
  unfold klUnifTerm
  norm_num

/-! ### Exact step-2 KL analysis across all 9 choices of `(r01, r02)` -/

theorem step2_kl_eval (r01 r02 : Rel) :
    klUnif (step2Dist r01 r02) =
      match r01, r02 with
      | .lt, .lt => (3 / 4 : ℝ) * Real.log 3 - Real.log 2
      | .gt, .gt => (3 / 4 : ℝ) * Real.log 3 - Real.log 2
      | .lt, .gt => 0
      | .gt, .lt => 0
      | .eq, .eq => 0
      | _, _ => (5 / 8 : ℝ) * Real.log 5 + (3 / 8 : ℝ) * Real.log 3 - 2 * Real.log 2 := by
  rw [klUnif]
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  rw [hcard, Fin.sum_univ_two]
  cases r01 <;> cases r02 <;>
    simp only [step2Dist, s2_first, s2_second, binProb] <;>
    norm_num [Fin.val_zero, Fin.val_one]
  · exact kl_step2_3_1
  · exact kl_step2_half_single
  · exact kl_step2_5_3
  · exact kl_step2_half_single
  · rw [add_comm]; exact kl_step2_3_1
  · rw [add_comm]; exact kl_step2_5_3
  · exact kl_step2_5_3
  · rw [add_comm]; exact kl_step2_5_3
  · exact kl_step2_half_single

theorem step2_kl_le_greedy (r01 r02 : Rel) :
    klUnif (step2Dist r01 r02) ≤ (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
  rw [step2_kl_eval]
  cases r01 <;> cases r02 <;>
    first
    | exact le_rfl
    | exact le_of_lt log_five_eighths_bound
    | exact le_of_lt log_half_bound

theorem step2_kl_eq_greedy_iff (r01 r02 : Rel) :
    klUnif (step2Dist r01 r02) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ↔
      (r01 = .lt ∧ r02 = .lt) ∨ (r01 = .gt ∧ r02 = .gt) := by
  rw [step2_kl_eval]
  cases r01 <;> cases r02 <;> simp only [reduceCtorEq, and_false, false_and, or_self,
    and_self, true_or, or_true, iff_false] <;>
    first
    | exact ne_of_lt log_five_eighths_bound
    | exact ne_of_lt log_half_bound

/-! ### Exact row-sum bounds for step 3 (all 27 rank functions & all 3 comparisons on `{0,0,1}`) -/

private lemma s3_001_sum_kl_le (r001 : Rel) :
    (∑ j : Fin 3, klUnifTerm 6 ((1 / 4 : ℝ) * s3_001 r001 j)) ≤
    (1 / 4 : ℝ) * Real.log 3 - (1 / 2 : ℝ) * Real.log 2 := by
  rw [Fin.sum_univ_three]
  cases r001 <;>
    simp only [s3_001, binProb, klUnifTerm] <;>
    norm_num [Fin.val_zero, Fin.val_one]
  · -- lt: two bins of 1/8
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    rw [h4]; linarith
  · -- gt: two bins of 1/8
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    rw [h4]; linarith
  · -- eq: three bins of 1/12
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h23 : Real.log (2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

private lemma row0_kl_le_of_notie :
    klUnifTerm 6 (1 / 2) + klUnifTerm 6 (1 / 4) + klUnifTerm 6 0 =
    (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

private lemma row0_kl_le_of_pair_tie :
    klUnifTerm 6 (3 / 8) + klUnifTerm 6 (3 / 8) + klUnifTerm 6 0 ≤
    (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    have : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h9, h4]
  have hcmp : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hcmp
  push_cast at hcmp
  linarith

private lemma row0_kl_le_of_01_tie :
    klUnifTerm 6 (1 / 8) + klUnifTerm 6 (1 / 8) + klUnifTerm 6 (1 / 2) ≤
    (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h4]
  linarith [log_two_pos]

private lemma row0_kl_le_of_all_tie :
    klUnifTerm 6 (1 / 4) + klUnifTerm 6 (1 / 4) + klUnifTerm 6 (1 / 4) ≤
    (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
  unfold klUnifTerm
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log_two_pos]

private lemma s3_123_eval (rk : Fin 3 → Fin 3) (x b : Fin 3) :
    s3_123 rk x b = binProb
      ((if rk 0 < rk x then 1 else 0) + (if rk 1 < rk x then 1 else 0) + (if rk 2 < rk x then 1 else 0))
      ((if rk 0 = rk x then 1 else 0) + (if rk 1 = rk x then 1 else 0) + (if rk 2 = rk x then 1 else 0))
      3 b := by
  simp only [s3_123, Finset.card_filter, Fin.sum_univ_three]

private lemma row0_sum_kl_le (rk : Fin 3 → Fin 3) :
    (∑ j : Fin 3, klUnifTerm 6 ((1 / 2 : ℝ) * s3_123 rk 2 j + (1 / 4 : ℝ) * s3_123 rk 1 j)) ≤
    (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
  have hnotie : ∀ p q r : ℝ, p + q + r = klUnifTerm 6 (1/2) + klUnifTerm 6 (1/4) + klUnifTerm 6 0 →
      p + q + r ≤ (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
    intro _ _ _ h; rw [h]; exact le_of_eq row0_kl_le_of_notie
  have h01 : ∀ p q r : ℝ, p + q + r = klUnifTerm 6 (1/8) + klUnifTerm 6 (1/8) + klUnifTerm 6 (1/2) →
      p + q + r ≤ (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
    intro _ _ _ h; rw [h]; exact row0_kl_le_of_01_tie
  have hpair : ∀ p q r : ℝ, p + q + r = klUnifTerm 6 (3/8) + klUnifTerm 6 (3/8) + klUnifTerm 6 0 →
      p + q + r ≤ (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
    intro _ _ _ h; rw [h]; exact row0_kl_le_of_pair_tie
  have hall : ∀ p q r : ℝ, p + q + r = klUnifTerm 6 (1/4) + klUnifTerm 6 (1/4) + klUnifTerm 6 (1/4) →
      p + q + r ≤ (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
    intro _ _ _ h; rw [h]; exact row0_kl_le_of_all_tie
  rw [Fin.sum_univ_three]
  simp only [s3_123_eval, binProb, Fin.val_zero, Fin.val_one]
  by_cases h01eq : rk 0 = rk 1
  · by_cases h12eq : rk 1 = rk 2
    · -- All three tied: (1/4, 1/4, 1/4)
      have h02eq : rk 0 = rk 2 := h01eq.trans h12eq
      simp only [h01eq, h12eq, h02eq, lt_self_iff_false, ↓reduceIte]
      norm_num; exact row0_kl_le_of_all_tie
    · -- rk 0 = rk 1 ≠ rk 2: (1/2, 1/8, 1/8) or (1/8, 1/8, 1/2)
      rcases lt_or_gt_of_ne h12eq with h12lt | h21lt
      · have h02lt : rk 0 < rk 2 := h01eq ▸ h12lt
        simp only [h01eq, h12eq, h02lt, h12lt, ne_of_lt h12lt, ne_of_gt h12lt,
          lt_self_iff_false, not_lt_of_gt h12lt, not_lt_of_gt h02lt, ↓reduceIte]
        norm_num; exact row0_kl_le_of_01_tie
      · have h20lt : rk 2 < rk 0 := h01eq ▸ h21lt
        simp only [h01eq, h12eq, h21lt, h20lt, ne_of_lt h21lt, ne_of_gt h21lt,
          lt_self_iff_false, not_lt_of_gt h21lt, not_lt_of_gt h20lt, ↓reduceIte]
        norm_num; exact h01 _ _ _ (by ring)
  · by_cases h12eq : rk 1 = rk 2
    · -- rk 1 = rk 2 ≠ rk 0: (3/8, 3/8, 0) or (0, 3/8, 3/8)
      rcases lt_or_gt_of_ne h01eq with h01lt | h10lt
      · have h02lt : rk 0 < rk 2 := h12eq ▸ h01lt
        simp only [h01eq, h12eq, h01lt, h02lt, ne_of_lt h01lt, ne_of_lt h02lt,
          lt_self_iff_false, not_lt_of_gt h01lt, not_lt_of_gt h02lt, ↓reduceIte]
        norm_num; exact hpair _ _ _ (by ring)
      · have h20lt : rk 2 < rk 0 := h12eq ▸ h10lt
        simp only [h01eq, h12eq, h10lt, h20lt, ne_of_gt h10lt, ne_of_gt h20lt,
          lt_self_iff_false, not_lt_of_gt h10lt, not_lt_of_gt h20lt, ↓reduceIte]
        norm_num; exact row0_kl_le_of_pair_tie
    · by_cases h02eq : rk 0 = rk 2
      · -- rk 0 = rk 2 ≠ rk 1: (1/4, 1/4, 1/4)
        rcases lt_or_gt_of_ne h01eq with h01lt | h10lt
        · have h21lt : rk 2 < rk 1 := h02eq ▸ h01lt
          simp only [h01eq, h12eq, h02eq, h01lt, h21lt, ne_of_lt h01lt, ne_of_lt h21lt,
            lt_self_iff_false, not_lt_of_gt h01lt, not_lt_of_gt h21lt, ↓reduceIte]
          norm_num; exact row0_kl_le_of_all_tie
        · have h12lt : rk 1 < rk 2 := h02eq ▸ h10lt
          simp only [h01eq, h12eq, h02eq, h10lt, h12lt, ne_of_gt h10lt, ne_of_gt h12lt,
            lt_self_iff_false, not_lt_of_gt h10lt, not_lt_of_gt h12lt, ↓reduceIte]
          norm_num; exact row0_kl_le_of_all_tie
      · -- All three distinct: 6 permutations of (1/2, 1/4, 0)
        rcases lt_or_gt_of_ne h01eq with h01lt | h10lt <;>
        rcases lt_or_gt_of_ne h12eq with h12lt | h21lt <;>
        rcases lt_or_gt_of_ne h02eq with h02lt | h20lt
        · -- 0 < 1 < 2
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h01lt, h12lt, h02lt, lt_self_iff_false,
            not_lt_of_gt h01lt, not_lt_of_gt h12lt, not_lt_of_gt h02lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)
        · exfalso; exact lt_asymm (lt_trans h01lt h12lt) h20lt
        · -- 0 < 2 < 1
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h01lt, h21lt, h02lt, lt_self_iff_false,
            not_lt_of_gt h01lt, not_lt_of_gt h21lt, not_lt_of_gt h02lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)
        · -- 2 < 0 < 1
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h01lt, h21lt, h20lt, lt_self_iff_false,
            not_lt_of_gt h01lt, not_lt_of_gt h21lt, not_lt_of_gt h20lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)
        · -- 1 < 0 < 2
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h10lt, h12lt, h02lt, lt_self_iff_false,
            not_lt_of_gt h10lt, not_lt_of_gt h12lt, not_lt_of_gt h02lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)
        · -- 1 < 2 < 0
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h10lt, h12lt, h20lt, lt_self_iff_false,
            not_lt_of_gt h10lt, not_lt_of_gt h12lt, not_lt_of_gt h20lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)
        · exfalso; exact lt_asymm (lt_trans h21lt h10lt) h02lt
        · -- 2 < 1 < 0
          simp only [h01eq, h12eq, h02eq, ne_comm.mp h01eq, ne_comm.mp h12eq, ne_comm.mp h02eq,
            h10lt, h21lt, h20lt, lt_self_iff_false,
            not_lt_of_gt h10lt, not_lt_of_gt h21lt, not_lt_of_gt h20lt, ↓reduceIte]
          norm_num; exact hnotie _ _ _ (by ring)

/-- For EVERY greedy step-2 choice and EVERY step-3 total preorder (including all ties),
the total 3-step KL divergence is at most `log 3 - (3/4) * log 2`. -/
theorem greedy_total_kl_le (r01 r02 : Rel)
    (hgreedy : klUnif (step2Dist r01 r02) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2)
    (rk : Fin 3 → Fin 3) (r001 : Rel) :
    klUnif (jointDist r01 r02 rk r001) ≤ Real.log 3 - (3 / 4 : ℝ) * Real.log 2 := by
  have hcases := (step2_kl_eq_greedy_iff r01 r02).mp hgreedy
  rw [klUnif]
  have hcard : Fintype.card (Fin 2 × Fin 3) = 6 := by simp
  rw [hcard, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hrow0 := row0_sum_kl_le rk
  have hrow1 := s3_001_sum_kl_le r001
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case (lt, lt): b_2 = 0 carries {1, 2}, b_2 = 1 carries {0, 0, 1}
    have heq0 : (∑ j : Fin 3, klUnifTerm 6 (jointDist .lt .lt rk r001 (0, j))) =
        ∑ j : Fin 3, klUnifTerm 6 ((1 / 2 : ℝ) * s3_123 rk 2 j + (1 / 4 : ℝ) * s3_123 rk 1 j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [jointDist, s2_first, s2_second, binProb]
    have heq1 : (∑ j : Fin 3, klUnifTerm 6 (jointDist .lt .lt rk r001 (1, j))) =
        ∑ j : Fin 3, klUnifTerm 6 ((1 / 4 : ℝ) * s3_001 r001 j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [jointDist, s2_first, s2_second, binProb]
    rw [show ((∑ x : Fin 3, klUnifTerm (↑(6 : ℕ)) (jointDist .lt .lt rk r001 (0, x))) +
              ∑ x : Fin 3, klUnifTerm (↑(6 : ℕ)) (jointDist .lt .lt rk r001 (1, x))) =
             (∑ j : Fin 3, klUnifTerm 6 ((1 / 2 : ℝ) * s3_123 rk 2 j + (1 / 4 : ℝ) * s3_123 rk 1 j)) +
             (∑ j : Fin 3, klUnifTerm 6 ((1 / 4 : ℝ) * s3_001 r001 j)) by
        push_cast; rw [heq0, heq1]]
    linarith
  · -- Case (gt, gt): b_2 = 0 carries {0, 0, 1}, b_2 = 1 carries {1, 2}
    have heq0 : (∑ j : Fin 3, klUnifTerm 6 (jointDist .gt .gt rk r001 (0, j))) =
        ∑ j : Fin 3, klUnifTerm 6 ((1 / 4 : ℝ) * s3_001 r001 j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [jointDist, s2_first, s2_second, binProb]
    have heq1 : (∑ j : Fin 3, klUnifTerm 6 (jointDist .gt .gt rk r001 (1, j))) =
        ∑ j : Fin 3, klUnifTerm 6 ((1 / 2 : ℝ) * s3_123 rk 2 j + (1 / 4 : ℝ) * s3_123 rk 1 j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [jointDist, s2_first, s2_second, binProb]
    rw [show ((∑ x : Fin 3, klUnifTerm (↑(6 : ℕ)) (jointDist .gt .gt rk r001 (0, x))) +
              ∑ x : Fin 3, klUnifTerm (↑(6 : ℕ)) (jointDist .gt .gt rk r001 (1, x))) =
             (∑ j : Fin 3, klUnifTerm 6 ((1 / 4 : ℝ) * s3_001 r001 j)) +
             (∑ j : Fin 3, klUnifTerm 6 ((1 / 2 : ℝ) * s3_123 rk 2 j + (1 / 4 : ℝ) * s3_123 rk 1 j)) by
        push_cast; rw [heq0, heq1]]
    linarith

/-! ### Exact non-greedy witness achieving `(11/8) * log 3 - log 2` -/

theorem nongreedy_step2_kl_zero : klUnif (step2Dist .lt .gt) = 0 := by
  rw [step2_kl_eval]

theorem nongreedy_total_kl_eq :
    klUnif (jointDist .lt .gt id .gt) = (11 / 8 : ℝ) * Real.log 3 - Real.log 2 := by
  rw [klUnif]
  have hcard : Fintype.card (Fin 2 × Fin 3) = 6 := by simp
  rw [hcard, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [jointDist, s2_first, s2_second, s3_123, s3_001, id,
    Finset.card_filter, Fin.sum_univ_three, binProb, klUnifTerm]
  norm_num [Fin.val_zero, Fin.val_one]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    have : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h9, h4]
  ring

theorem exact_gap_eq :
    ((11 / 8 : ℝ) * Real.log 3 - Real.log 2) - (Real.log 3 - (3 / 4 : ℝ) * Real.log 2) =
    (1 / 8 : ℝ) * Real.log (27 / 4) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    have : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h27, h4]
  ring

theorem exact_gap_pos :
    Real.log 3 - (3 / 4 : ℝ) * Real.log 2 < (11 / 8 : ℝ) * Real.log 3 - Real.log 2 := by
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * Real.log (27 / 4) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  linarith [exact_gap_eq]

/-- **Theorem 2 (Non-myopicity of optimal conformity measures on `Z = Fin 3`, `N = 3`).**
For the explicit 3-point distribution `Q_ex`, every step-2-optimal conformity measure
(over all 9 comparisons including ties) is strictly outperformed over 3 steps (for every
step-3 total preorder, including all ties) by the non-greedy choice `(lt, gt, id, gt)`,
whose step-2 KL divergence is `0`, by at least `(1/8) * log (27 / 4) > 0`. -/
theorem greedy_conformity_strictly_suboptimal :
    IsProbDist Q_ex ∧
    klUnif (step2Dist .lt .gt) = 0 ∧
    (∀ r01 r02 : Rel, klUnif (step2Dist r01 r02) ≤ (3 / 4 : ℝ) * Real.log 3 - Real.log 2) ∧
    (∀ (r01 r02 : Rel) (rk : Fin 3 → Fin 3) (r001 : Rel),
      klUnif (step2Dist r01 r02) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 →
      klUnif (jointDist r01 r02 rk r001) + (1 / 8 : ℝ) * Real.log (27 / 4) ≤
        klUnif (jointDist .lt .gt id .gt)) ∧
    0 < (1 / 8 : ℝ) * Real.log (27 / 4) := by
  refine ⟨Q_ex_isProbDist, nongreedy_step2_kl_zero, step2_kl_le_greedy, ?_,
    mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩
  intro r01 r02 rk r001 hgreedy
  have hle := greedy_total_kl_le r01 r02 hgreedy rk r001
  rw [nongreedy_total_kl_eq]
  linarith [exact_gap_eq]

/-! ## Mandatory non-vacuity check: concrete instance satisfying all hypotheses -/

theorem nongreedy_jointDist_isProbDist : IsProbDist (jointDist .lt .gt id .gt) := by
  constructor
  · intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [jointDist, s2_first, s2_second, s3_123, s3_001, id,
        Finset.card_filter, Fin.sum_univ_three, binProb] <;>
      norm_num [Fin.val_zero, Fin.val_one]
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [jointDist, s2_first, s2_second, s3_123, s3_001, id,
      Finset.card_filter, Fin.sum_univ_three, binProb]
    norm_num [Fin.val_zero, Fin.val_one]

theorem step2Dist_isProbDist (r01 r02 : Rel) : IsProbDist (step2Dist r01 r02) := by
  constructor
  · intro b
    cases r01 <;> cases r02 <;> fin_cases b <;>
      simp only [step2Dist, s2_first, s2_second, binProb] <;>
      norm_num [Fin.val_zero, Fin.val_one]
  · rw [Fin.sum_univ_two]
    cases r01 <;> cases r02 <;>
      simp only [step2Dist, s2_first, s2_second, binProb] <;>
      norm_num [Fin.val_zero, Fin.val_one]

/-- **Main theorem (no pair `(A, B)` is optimal at both `N = 2` and `N = 3`).**
For the explicit 3-point alternative `Q_ex` on `Fin 3 × Fin 3 × Fin 3`, Theorem 3.2 of
Vovk (2024) does not extend "at each step `N`": there is no conformity measure
`A = (r01, r02, rk, r001)` (allowing arbitrary ties on every bag) and betting densities
`(f2, f3)` such that `(A, f2)` is optimal at `N = 2` and `(A, f3)` is optimal at `N = 3`
simultaneously. -/
theorem no_pair_optimal_at_both_2_and_3 :
    ¬ ∃ (r01 r02 : Rel) (rk : Fin 3 → Fin 3) (r001 : Rel)
        (f2 : Fin 2 → ℝ) (f3 : Fin 2 × Fin 3 → ℝ),
      IsBettingDensity f2 ∧
      (∀ b, 0 < step2Dist r01 r02 b → 0 < f2 b) ∧
      IsBettingDensity f3 ∧
      (∀ b, 0 < jointDist r01 r02 rk r001 b → 0 < f3 b) ∧
      (∀ (r01' r02' : Rel) (g2 : Fin 2 → ℝ),
        IsBettingDensity g2 →
        (∀ b, 0 < step2Dist r01' r02' b → 0 < g2 b) →
        expectedLogPayoff (step2Dist r01' r02') g2 ≤
          expectedLogPayoff (step2Dist r01 r02) f2) ∧
      (∀ (r01' r02' : Rel) (rk' : Fin 3 → Fin 3) (r001' : Rel) (g3 : Fin 2 × Fin 3 → ℝ),
        IsBettingDensity g3 →
        (∀ b, 0 < jointDist r01' r02' rk' r001' b → 0 < g3 b) →
        expectedLogPayoff (jointDist r01' r02' rk' r001') g3 ≤
          expectedLogPayoff (jointDist r01 r02 rk r001) f3) := by
  rintro ⟨r01, r02, rk, r001, f2, f3, hf2_den, hf2_pos, hf3_den, hf3_pos, hopt2, hopt3⟩
  -- Step 1: N = 2 optimality forces `klUnif (step2Dist r01 r02) = (3/4) log 3 - log 2`.
  have hlt2_prob : IsProbDist (step2Dist .lt .lt) := step2Dist_isProbDist .lt .lt
  obtain ⟨g2_den, g2_pos, g2_eq⟩ := bayesKelly_attains_klUnif (step2Dist .lt .lt) hlt2_prob
  have h2_lower : (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ≤ klUnif (step2Dist r01 r02) := by
    have hkl_lt : klUnif (step2Dist .lt .lt) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
      rw [step2_kl_eval]
    have h1 := hopt2 .lt .lt _ g2_den g2_pos
    have h2 := expectedLogPayoff_le_klUnif (step2Dist r01 r02) f2
      (step2Dist_isProbDist r01 r02) hf2_den hf2_pos
    linarith [g2_eq, hkl_lt]
  have h2_eq : klUnif (step2Dist r01 r02) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 :=
    le_antisymm (step2_kl_le_greedy r01 r02) h2_lower
  -- Step 2: N = 3 optimality contradicts the strict gap from `greedy_conformity_strictly_suboptimal`.
  have hjoint_prob : IsProbDist (jointDist r01 r02 rk r001) := by
    have hcases := (step2_kl_eq_greedy_iff r01 r02).mp h2_eq
    have hs3_123_nonneg : ∀ (x j : Fin 3), 0 ≤ s3_123 rk x j := by
      intro x j; simp only [s3_123, binProb]; split_ifs <;> positivity
    have hs3_001_nonneg : ∀ j : Fin 3, 0 ≤ s3_001 r001 j := by
      intro j; cases r001 <;> simp only [s3_001, binProb] <;> split_ifs <;> positivity
    have hs3_123_sum : ∀ x : Fin 3, ∑ j : Fin 3, s3_123 rk x j = 1 := by
      intro x
      have hdisj : Disjoint (Finset.univ.filter fun y : Fin 3 => rk y < rk x)
          (Finset.univ.filter fun y : Fin 3 => rk y = rk x) := by
        rw [Finset.disjoint_filter]
        intro y _ hlt heq; exact ne_of_lt hlt heq
      have hcard_le : (Finset.univ.filter fun y : Fin 3 => rk y < rk x).card +
          (Finset.univ.filter fun y : Fin 3 => rk y = rk x).card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_univ _) (by simp)
      have heq_pos : 1 ≤ (Finset.univ.filter fun y : Fin 3 => rk y = rk x).card :=
        Finset.card_pos.mpr ⟨x, by simp⟩
      simp only [s3_123, Fin.sum_univ_three, binProb, Fin.val_zero, Fin.val_one]
      set lc := (Finset.univ.filter fun y : Fin 3 => rk y < rk x).card with hlc
      set ec := (Finset.univ.filter fun y : Fin 3 => rk y = rk x).card with hec
      have hec_le : ec ≤ 3 := by omega
      have hlc_le : lc ≤ 3 := by omega
      interval_cases ec <;> interval_cases lc <;> (try omega) <;> norm_num
    have hs3_001_sum : ∑ j : Fin 3, s3_001 r001 j = 1 := by
      rw [Fin.sum_univ_three]
      cases r001 <;> simp only [s3_001, binProb] <;> norm_num [Fin.val_zero, Fin.val_one]
    constructor
    · intro ⟨i, j⟩
      have h1 : 0 ≤ s2_first r01 i := by cases r01 <;> simp [s2_first, binProb] <;> split_ifs <;> positivity
      have h2 : 0 ≤ s2_second r01 i := by cases r01 <;> simp [s2_second, binProb] <;> split_ifs <;> positivity
      have h3 : 0 ≤ s2_first r02 i := by cases r02 <;> simp [s2_first, binProb] <;> split_ifs <;> positivity
      unfold jointDist
      exact add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (hs3_123_nonneg _ _))
                    (mul_nonneg (mul_nonneg (by norm_num) h2) (hs3_001_nonneg _)))
        (mul_nonneg (mul_nonneg (by norm_num) h3) (hs3_123_nonneg _ _))
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [jointDist, s2_first, s2_second, binProb, Fin.val_zero, Fin.val_one] <;>
        norm_num [Finset.sum_add_distrib, ← Finset.mul_sum, hs3_123_sum, hs3_001_sum]
  obtain ⟨g3_den, g3_pos, g3_eq⟩ :=
    bayesKelly_attains_klUnif (jointDist .lt .gt id .gt) nongreedy_jointDist_isProbDist
  have h3_opt := hopt3 .lt .gt id .gt _ g3_den g3_pos
  have h3_le := expectedLogPayoff_le_klUnif (jointDist r01 r02 rk r001) f3
    hjoint_prob hf3_den hf3_pos
  have hgap := (greedy_conformity_strictly_suboptimal).2.2.2.1 r01 r02 rk r001 h2_eq
  have hgap_pos : 0 < (1 / 8 : ℝ) * Real.log (27 / 4) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  linarith [g3_eq]

/-- Non-vacuity witness: instantiating Theorem 1 and Theorem 2 on the explicit 2-element
family `{greedy = (lt, lt, id, lt), nongreedy = (lt, gt, id, gt)}` satisfies every hypothesis
simultaneously and proves that the non-greedy pair strictly beats the greedy pair. -/
theorem vovk_counterexample_nonvacuous :
    let push : Bool → (Fin 2 × Fin 3) → ℝ := fun b =>
      if b then jointDist .lt .gt id .gt else jointDist .lt .lt id .lt
    (∀ b, IsProbDist (push b)) ∧
    IsProbDist Q_ex ∧
    klUnif (step2Dist .lt .lt) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
    klUnif (step2Dist .lt .gt) = 0 ∧
    (∃ (aStar : Bool) (fStar : (Fin 2 × Fin 3) → ℝ),
      IsBettingDensity fStar ∧
      expectedLogPayoff (push aStar) fStar = klUnif (push aStar) ∧
      ∀ b : Bool, klUnif (push b) ≤ klUnif (push aStar)) ∧
    klUnif (push false) < klUnif (push true) := by
  intro push
  have hpush : ∀ b, IsProbDist (push b) := by
    intro b; cases b
    · constructor
      · intro ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp only [push, Bool.false_eq_true, ↓reduceIte,
            jointDist, s2_first, s2_second, s3_123, s3_001, id,
            Finset.card_filter, Fin.sum_univ_three, binProb] <;>
          norm_num [Fin.val_zero, Fin.val_one]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [push, Bool.false_eq_true, ↓reduceIte,
          jointDist, s2_first, s2_second, s3_123, s3_001, id,
          Finset.card_filter, Fin.sum_univ_three, binProb]
        norm_num [Fin.val_zero, Fin.val_one]
    · exact nongreedy_jointDist_isProbDist
  obtain ⟨aStar, fStar, hfStar_den, _, hfStar_eq, hmax, _⟩ :=
    vovk_optimal_pair_exists push hpush
  have hg : klUnif (step2Dist .lt .lt) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    rw [step2_kl_eval]
  have hstrict : klUnif (push false) < klUnif (push true) := by
    have h1 := greedy_total_kl_le .lt .lt hg id .lt
    rw [show push false = jointDist .lt .lt id .lt from rfl,
        show push true = jointDist .lt .gt id .gt from rfl,
        nongreedy_total_kl_eq]
    linarith [exact_gap_pos]
  exact ⟨hpush, Q_ex_isProbDist, hg, nongreedy_step2_kl_zero,
    ⟨aStar, fStar, hfStar_den, hfStar_eq, hmax⟩, hstrict⟩

#print axioms vovk_optimal_pair_exists
#print axioms greedy_conformity_strictly_suboptimal
#print axioms no_pair_optimal_at_both_2_and_3
#print axioms vovk_counterexample_nonvacuous

end VovkBayesKelly
