/-
S. Alpern and B. Chen, "Optimizing Voting Order on Sequential Juries: A Median Voter Theorem and Beyond",
arXiv 2006.14045v2 (Social Choice and Welfare 58, 2022, 527-565), p. 24:
"Conjecture 1. For any fixed set of an odd number of distinct abilities for a jury, the ordering that
produces the highest reliability is the ADO."
Answer: no. For the five abilities 1/4, 5/16, 3/8, 7/16, 1/2 another order is strictly more reliable.
The theorem to read is `Jury.conjecture_false` at the end, with the definitions before it.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Jury

/-! ### The model (Sections 4.1 and 4.2 of the paper) -/

/-- Density on [-1, 1] of the signal of a juror of ability `a` when Nature is in state A (p. 10). -/
noncomputable def fA (a s : ℝ) : ℝ := (1 + a * s) / 2

/-- The same when Nature is in state B (p. 10). -/
noncomputable def fB (a s : ℝ) : ℝ := (1 - a * s) / 2

/-- The honest threshold, equation (5), p. 11, for a juror of ability `a` who, from the prior and the earlier
votes, gives state A the probability `θ`. -/
noncomputable def τ (a θ : ℝ) : ℝ :=
  if θ = 1 / 2 then 0
  else if a < 2 * θ - 1 ∧ θ > 1 / 2 then -1
  else if a < 1 - 2 * θ ∧ θ < 1 / 2 then 1
  else (1 - 2 * θ) / a

/-- The chance that a juror votes A (signal at least the threshold `t`) in state A and in state B. -/
noncomputable def voteA (a t : ℝ) : ℝ := ∫ s in t..1, fA a s
noncomputable def voteA' (a t : ℝ) : ℝ := ∫ s in t..1, fB a s

/-- The chance that a juror votes B (signal below the threshold `t`) in state A and in state B. -/
noncomputable def voteB (a t : ℝ) : ℝ := ∫ s in (-1)..t, fA a s
noncomputable def voteB' (a t : ℝ) : ℝ := ∫ s in (-1)..t, fB a s

/-- The jurors of the list still have to vote, in this order. So far there were `x` votes for A and `y` for B;
this history has probability `pA` in state A and `pB` in state B. The states have prior chance 1/2, so by
Bayes' rule the next juror gives A the chance `pA / (pA + pB)`. The value is the probability that this history
happens and that the majority verdict is correct in the end. -/
noncomputable def play : List ℝ → ℕ → ℕ → ℝ → ℝ → ℝ
  | [], x, y, pA, pB => if y < x then pA / 2 else pB / 2
  | a :: l, x, y, pA, pB =>
      play l (x + 1) y (pA * voteA a (τ a (pA / (pA + pB)))) (pB * voteA' a (τ a (pA / (pA + pB)))) +
      play l x (y + 1) (pA * voteB a (τ a (pA / (pA + pB)))) (pB * voteB' a (τ a (pA / (pA + pB))))

/-- Reliability of a voting order: the probability that the majority verdict is correct (p. 11). -/
noncomputable def reliability (l : List ℝ) : ℝ := play l 0 0 1 1

/-- Definition 2, p. 24: for abilities `a 0 < ... < a (2m)` the Ascending-Descending Order is
`a m, ..., a (2m), a (m-1), ..., a 0`. -/
def ADO (m : ℕ) (a : Fin (2 * m + 1) → ℝ) : List ℝ :=
  (List.ofFn a).drop m ++ ((List.ofFn a).take m).reverse

/-- Conjecture 1, p. 24: among all orders of the jury the ADO has the highest reliability. -/
def Conjecture : Prop :=
  ∀ (m : ℕ) (a : Fin (2 * m + 1) → ℝ), StrictMono a → (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
    ∀ l : List ℝ, l.Perm (List.ofFn a) → reliability l ≤ reliability (ADO m a)

/-! ### The same with fractions -/

def τq (a θ : ℚ) : ℚ :=
  if θ = 1 / 2 then 0
  else if a < 2 * θ - 1 ∧ θ > 1 / 2 then -1
  else if a < 1 - 2 * θ ∧ θ < 1 / 2 then 1
  else (1 - 2 * θ) / a

def playq : List ℚ → ℕ → ℕ → ℚ → ℚ → ℚ
  | [], x, y, pA, pB => if y < x then pA / 2 else pB / 2
  | a :: l, x, y, pA, pB =>
      let t := τq a (pA / (pA + pB))
      playq l (x + 1) y (pA * ((1 - t) / 2 + a * (1 - t ^ 2) / 4)) (pB * ((1 - t) / 2 - a * (1 - t ^ 2) / 4)) +
      playq l x (y + 1) (pA * ((t + 1) / 2 + a * (t ^ 2 - 1) / 4)) (pB * ((t + 1) / 2 - a * (t ^ 2 - 1) / 4))

lemma int_lin (c u v : ℝ) : ∫ s in u..v, (1 + c * s) / 2 = (v - u) / 2 + c * (v ^ 2 - u ^ 2) / 4 := by
  have h : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun s : ℝ => s / 2 + c * s ^ 2 / 4) ((1 + c * x) / 2) x := by
    intro x _
    have h1 := (hasDerivAt_id x).div_const 2
    have h2 := (((hasDerivAt_id x).pow 2).const_mul c).div_const 4
    refine (h1.add h2).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp only [id, Nat.cast_ofNat]; ring
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma int_fB (c u v : ℝ) : ∫ s in u..v, (1 - c * s) / 2 = (v - u) / 2 - c * (v ^ 2 - u ^ 2) / 4 := by
  have h := int_lin (-c) u v
  have e : (fun s : ℝ => (1 - c * s) / 2) = fun s : ℝ => (1 + -c * s) / 2 := by funext s; ring
  rw [e, h]; ring

lemma τ_cast (a θ : ℚ) : τ (a : ℝ) (θ : ℝ) = ((τq a θ : ℚ) : ℝ) := by
  have h1 : ((θ : ℝ) = 1 / 2) ↔ θ = 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by push_cast; ring]; exact Rat.cast_inj
  have h2 : ((a : ℝ) < 2 * θ - 1 ∧ (θ : ℝ) > 1 / 2) ↔ (a < 2 * θ - 1 ∧ θ > 1 / 2) := by
    rw [show (2 * (θ : ℝ) - 1) = ((2 * θ - 1 : ℚ) : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by push_cast; ring]
    simp only [gt_iff_lt, Rat.cast_lt]
  have h3 : ((a : ℝ) < 1 - 2 * θ ∧ (θ : ℝ) < 1 / 2) ↔ (a < 1 - 2 * θ ∧ θ < 1 / 2) := by
    rw [show (1 - 2 * (θ : ℝ)) = ((1 - 2 * θ : ℚ) : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by push_cast; ring]
    simp only [Rat.cast_lt]
  unfold τ τq
  simp only [h1, h2, h3]
  split_ifs <;> push_cast <;> ring

lemma play_cast (l : List ℚ) : ∀ (x y : ℕ) (pA pB : ℚ),
    play (l.map (fun q : ℚ => (q : ℝ))) x y pA pB = ((playq l x y pA pB : ℚ) : ℝ) := by
  induction l with
  | nil => intro x y pA pB; simp only [List.map_nil, play, playq]; split_ifs <;> push_cast <;> ring
  | cons a l ih =>
    intro x y pA pB
    have ht : τ (a : ℝ) ((pA : ℝ) / (pA + pB)) = ((τq a (pA / (pA + pB)) : ℚ) : ℝ) := by
      rw [← τ_cast]; push_cast; ring_nf
    simp only [List.map_cons, play, playq, voteA, voteA', voteB, voteB', fA, fB, ht, int_lin, int_fB]
    rw [Rat.cast_add, ← ih, ← ih]
    push_cast
    ring_nf

/-- The abilities of the counterexample. -/
noncomputable def abil : Fin (2 * 2 + 1) → ℝ := ![1 / 4, 5 / 16, 3 / 8, 7 / 16, 1 / 2]

/-- The order 5/16, 7/16, 1/2, 3/8, 1/4 is strictly more reliable than the ADO 3/8, 7/16, 1/2, 5/16, 1/4. -/
theorem better : reliability (ADO 2 abil) < reliability [5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] := by
  have e1 : ADO 2 abil = ([3 / 8, 7 / 16, 1 / 2, 5 / 16, 1 / 4] : List ℚ).map (fun q : ℚ => (q : ℝ)) := by
    simp [ADO, abil, List.ofFn_succ]
  have e2 : ([5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] : List ℝ) =
      ([5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] : List ℚ).map (fun q : ℚ => (q : ℝ)) := by
    simp
  have key : playq [3 / 8, 7 / 16, 1 / 2, 5 / 16, 1 / 4] 0 0 1 1 <
      playq [5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] 0 0 1 1 := by decide +kernel
  have c1 := play_cast [3 / 8, 7 / 16, 1 / 2, 5 / 16, 1 / 4] 0 0 1 1
  have c2 := play_cast [5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] 0 0 1 1
  rw [Rat.cast_one] at c1 c2
  rw [e1, e2, reliability, reliability, c1, c2]
  exact Rat.cast_lt.2 key

/-- **Conjecture 1 of Alpern and Chen is false.** -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  refine absurd (h 2 abil ?_ ?_ [5 / 16, 7 / 16, 1 / 2, 3 / 8, 1 / 4] ?_) (not_le.2 better)
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num [abil]
  · intro i
    fin_cases i <;> norm_num [abil]
  · have : List.ofFn abil = [1 / 4, 5 / 16, 3 / 8, 7 / 16, 1 / 2] := by simp [abil, List.ofFn_succ]
    rw [this]
    generalize (1 / 4 : ℝ) = a, (5 / 16 : ℝ) = b, (3 / 8 : ℝ) = c, (7 / 16 : ℝ) = d, (1 / 2 : ℝ) = e
    have h1 : [b, d, e, c, a].Perm [a, b, d, e, c] := (List.perm_append_comm (l₁ := [b, d, e, c]) (l₂ := [a]))
    have h2 : [d, e, c].Perm [c, d, e] := (List.perm_append_comm (l₁ := [d, e]) (l₂ := [c]))
    exact h1.trans ((h2.cons b).cons a)

end Jury

#print axioms Jury.conjecture_false
