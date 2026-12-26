import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counterexample to the converse of Theorem 2 in Sato & Shimizu (JET 2026)
Hiroto Sato and Konan Shimizu, "Value of Information in Social Learning",
arXiv:2503.05015v4 (30 Jul 2026) / Journal of Economic Theory, Vol. 237, 106232 (Oct 2026).

Counterexample (valid for every full-support prior μ₀ ∈ (0, 1)):
  - π'  : symmetric binary signal with error p' = 1/4:
            π'(s_l | L) = π'(s_h | H) = 3/4,  π'(s_h | L) = π'(s_l | H) = 1/4.
  - π   : mixture of full information (λ = 2/5) and BSS(p = 1/10) (1 - λ = 3/5):
            π(· | H) = (0, 3/50, 27/50, 2/5)
            π(· | L) = (2/5, 27/50, 3/50, 0).

Main formalized facts:
  1. `suff_cond_fails`: Proposition 2's inequality fails strictly (1/2 > 2/5).
  2. `pi_valid`, `pi'_valid`, `garbling_valid`, `garbling_produces_pi'`:
     π ≽_B π' via explicit garbling G (proves i = 1).
  3. `tv_overlap_ge_pow_all_ge2`: for EVERY i ≥ 2,
     (3/5)^i ≤ ∑_{k=0}^{i} C(i, k) * min((1/4)^k (3/4)^(i-k), (3/4)^k (1/4)^(i-k)),
     which by Proposition 2 means π''(2/5)^⊗i ≽_B (π')^⊗i for every i ≥ 2.
  4. `lemma8_recurrence_bound`: verifies the induction bound from Lemma 8 of the paper.
-/

namespace SatoShimizuCounterexample

/-- Signals for `π`: `0 = s0` (conclusive L), `1 = sl`, `2 = sh`, `3 = s1` (conclusive H). -/
def piH : Fin 4 → ℚ
  | 0 => 0
  | 1 => 3 / 50
  | 2 => 27 / 50
  | 3 => 2 / 5

def piL : Fin 4 → ℚ
  | 0 => 2 / 5
  | 1 => 27 / 50
  | 2 => 3 / 50
  | 3 => 0

/-- Signals for `π'`: `0 = sl'`, `1 = sh'`. -/
def pi'H : Fin 2 → ℚ
  | 0 => 1 / 4
  | 1 => 3 / 4

def pi'L : Fin 2 → ℚ
  | 0 => 3 / 4
  | 1 => 1 / 4

/-- Explicit garbling matrix `G(s' | s)` proving `π ≽_B π'`. -/
def G : Fin 4 → Fin 2 → ℚ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 29 / 48
  | 1, 1 => 19 / 48
  | 2, 0 => 19 / 48
  | 2, 1 => 29 / 48
  | 3, 0 => 0
  | 3, 1 => 1

/-- Both rows of `π` are valid probability distributions. -/
theorem pi_valid :
    (∀ s : Fin 4, 0 ≤ piH s ∧ 0 ≤ piL s) ∧
    (piH 0 + piH 1 + piH 2 + piH 3 = 1) ∧
    (piL 0 + piL 1 + piL 2 + piL 3 = 1) := by
  refine ⟨?_, by norm_num [piH], by norm_num [piL]⟩
  intro s; fin_cases s <;> norm_num [piH, piL]

/-- Both rows of `π'` are valid probability distributions. -/
theorem pi'_valid :
    (∀ s : Fin 2, 0 ≤ pi'H s ∧ 0 ≤ pi'L s) ∧
    (pi'H 0 + pi'H 1 = 1) ∧
    (pi'L 0 + pi'L 1 = 1) := by
  refine ⟨?_, by norm_num [pi'H], by norm_num [pi'L]⟩
  intro s; fin_cases s <;> norm_num [pi'H, pi'L]

/-- `G` is a valid stochastic matrix. -/
theorem garbling_valid :
    (∀ s : Fin 4, ∀ s' : Fin 2, 0 ≤ G s s') ∧
    (∀ s : Fin 4, G s 0 + G s 1 = 1) := by
  constructor
  · intro s s'; fin_cases s <;> fin_cases s' <;> norm_num [G]
  · intro s; fin_cases s <;> norm_num [G]

/-- `G ∘ π = π'` in both states `H` and `L`, establishing Blackwell dominance `π ≽_B π'`. -/
theorem garbling_produces_pi' :
    (∀ s' : Fin 2,
      piH 0 * G 0 s' + piH 1 * G 1 s' + piH 2 * G 2 s' + piH 3 * G 3 s' = pi'H s') ∧
    (∀ s' : Fin 2,
      piL 0 * G 0 s' + piL 1 * G 1 s' + piL 2 * G 2 s' + piL 3 * G 3 s' = pi'L s') := by
  constructor <;> (intro s'; fin_cases s' <;> norm_num [piH, piL, pi'H, pi'L, G])

/-- The conclusive signal probability of `π` in each state is `2/5` (independent of `μ₀ ∈ (0,1)`). -/
theorem pi_conclusive_eq :
    min (piL 0) (piH 3) = 2 / 5 := by
  norm_num [piL, piH]

/-- Proposition 2's sufficient-condition inequality fails strictly:
    `1 - ∑ min{π'(s|L), π'(s|H)} = 1/2 > 2/5 = min{π(μ=0|L), π(μ=1|H)}`. -/
theorem suff_cond_fails :
    ¬ (1 - (min (pi'L 0) (pi'H 0) + min (pi'L 1) (pi'H 1)) ≤ min (piL 0) (piH 3)) := by
  norm_num [pi'L, pi'H, piL, piH]

/-- Total-variation overlap `1 - TV((π')^⊗i)` for `i` i.i.d. draws of `BSS(1/4)`. -/
def tvOverlap (i : ℕ) : ℚ :=
  (Finset.range (i + 1)).sum fun k =>
    (Nat.choose i k : ℚ) *
      min ((1 / 4 : ℚ) ^ k * (3 / 4 : ℚ) ^ (i - k))
          ((3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (i - k))

/-- Direct check at `i = 2`: `(3/5)^2 = 9/25 ≤ 1/2 = tvOverlap 2`. -/
theorem tv_overlap_i2 : (3 / 5 : ℚ) ^ 2 ≤ tvOverlap 2 := by
  unfold tvOverlap
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Central-two-term lower bound for odd `i = 2m + 1`. -/
def centralOdd (m : ℕ) : ℚ :=
  2 * (Nat.choose (2 * m + 1) m : ℚ) * (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m

/-- Central-term lower bound for even `i = 2m + 2`. -/
def centralEven (m : ℕ) : ℚ :=
  (Nat.choose (2 * m + 2) (m + 1) : ℚ) * (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ (m + 1)

/-- Binomial step identity: `(m + 2) * C(2m + 3, m + 1) = 2 * (2m + 3) * C(2m + 1, m)`. -/
private theorem choose_odd_step (m : ℕ) :
    (m + 2) * Nat.choose (2 * m + 3) (m + 1) = 2 * (2 * m + 3) * Nat.choose (2 * m + 1) m := by
  have h2 : (m + 2) * Nat.choose (2 * m + 3) (m + 2) = (2 * m + 3) * Nat.choose (2 * m + 2) (m + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
    linarith
  have hsym : Nat.choose (2 * m + 3) (m + 2) = Nat.choose (2 * m + 3) (m + 1) :=
    (Nat.choose_symm_of_eq_add (n := 2 * m + 3) (a := m + 1) (b := m + 2) (by omega)).symm
  rw [hsym] at h2
  have hpas : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_succ_succ (2 * m + 1) m
    have hs : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
      (Nat.choose_symm_of_eq_add (n := 2 * m + 1) (a := m) (b := m + 1) (by omega)).symm
    change Nat.choose (2 * m + 2) (m + 1) = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) at h
    rw [hs] at h
    omega
  rw [hpas] at h2
  linarith

/-- Induction: for all `m ≥ 1`, `centralOdd m ≥ (3/5)^(2m + 1)`. -/
theorem central_odd_ge_pow : ∀ m : ℕ, 1 ≤ m → (3 / 5 : ℚ) ^ (2 * m + 1) ≤ centralOdd m
  | 0, hm => by omega
  | 1, _ => by
    unfold centralOdd
    norm_num [Nat.choose]
  | m + 2, _ => by
    have ih := central_odd_ge_pow (m + 1) (by omega)
    have hstep : (9 / 25 : ℚ) * centralOdd (m + 1) ≤ centralOdd (m + 2) := by
      have hc_nat := choose_odd_step (m + 1)
      have hc : ((m + 3 : ℕ) : ℚ) * (Nat.choose (2 * (m + 1) + 3) (m + 2) : ℚ) =
          2 * ((2 * (m + 1) + 3 : ℕ) : ℚ) * (Nat.choose (2 * (m + 1) + 1) (m + 1) : ℚ) := by
        exact_mod_cast hc_nat
      have hm_pos : (0 : ℚ) < ((m + 3 : ℕ) : ℚ) := by positivity
      have hrat : (Nat.choose (2 * (m + 2) + 1) (m + 2) : ℚ) =
          (2 * (2 * (m + 1) + 3 : ℚ) / (m + 3 : ℚ)) * (Nat.choose (2 * (m + 1) + 1) (m + 1) : ℚ) := by
        have hidx1 : 2 * (m + 2) + 1 = 2 * (m + 1) + 3 := by omega
        rw [hidx1]
        have : (m + 3 : ℚ) * (Nat.choose (2 * (m + 1) + 3) (m + 2) : ℚ) =
            2 * (2 * (m + 1) + 3 : ℚ) * (Nat.choose (2 * (m + 1) + 1) (m + 1) : ℚ) := by
          push_cast at hc
          linarith
        field_simp [hm_pos.ne']
        linarith
      have hfac : (9 / 25 : ℚ) ≤ (2 * (2 * (m + 1) + 3 : ℚ) / (m + 3 : ℚ)) * (3 / 16 : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        linarith
      have hrel : centralOdd (m + 2) =
          ((2 * (2 * (m + 1) + 3 : ℚ) / (m + 3 : ℚ)) * (3 / 16 : ℚ)) * centralOdd (m + 1) := by
        unfold centralOdd
        rw [hrat]
        ring
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hfac (by unfold centralOdd; positivity)
    calc (3 / 5 : ℚ) ^ (2 * (m + 2) + 1)
        = (9 / 25 : ℚ) * (3 / 5 : ℚ) ^ (2 * (m + 1) + 1) := by ring
      _ ≤ (9 / 25 : ℚ) * centralOdd (m + 1) := by nlinarith
      _ ≤ centralOdd (m + 2) := hstep

/-- For all `m ≥ 1`, `centralEven m = (3/4) * centralOdd m ≥ (3/5)^(2m + 2)`. -/
theorem central_even_ge_pow (m : ℕ) (hm : 1 ≤ m) :
    (3 / 5 : ℚ) ^ (2 * m + 2) ≤ centralEven m := by
  have hodd := central_odd_ge_pow m hm
  have heq : centralEven m = (3 / 4 : ℚ) * centralOdd m := by
    unfold centralEven centralOdd
    have hpas : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      have h := Nat.choose_succ_succ (2 * m + 1) m
      have hs : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
        (Nat.choose_symm_of_eq_add (n := 2 * m + 1) (a := m) (b := m + 1) (by omega)).symm
      change Nat.choose (2 * m + 2) (m + 1) = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) at h
      rw [hs] at h
      omega
    rw [hpas]
    push_cast
    ring
  rw [heq]
  have hpos : (0 : ℚ) ≤ (3 / 5 : ℚ) ^ (2 * m + 1) := by positivity
  calc (3 / 5 : ℚ) ^ (2 * m + 2)
      = (3 / 5 : ℚ) * (3 / 5 : ℚ) ^ (2 * m + 1) := by ring
    _ ≤ (3 / 4 : ℚ) * (3 / 5 : ℚ) ^ (2 * m + 1) := by nlinarith
    _ ≤ (3 / 4 : ℚ) * centralOdd m := by nlinarith

/-- Every term of `tvOverlap i` is non-negative. -/
private theorem tvOverlap_term_nonneg (i k : ℕ) :
    0 ≤ (Nat.choose i k : ℚ) *
      min ((1 / 4 : ℚ) ^ k * (3 / 4 : ℚ) ^ (i - k))
          ((3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (i - k)) := by
  apply mul_nonneg
  · exact Nat.cast_nonneg _
  · exact le_min (by positivity) (by positivity)

/-- For odd `i = 2m + 1`, `centralOdd m ≤ tvOverlap (2m + 1)`. -/
theorem central_odd_le_tvOverlap (m : ℕ) :
    centralOdd m ≤ tvOverlap (2 * m + 1) := by
  unfold centralOdd tvOverlap
  have hm_mem : m ∈ Finset.range (2 * m + 1 + 1) := Finset.mem_range.mpr (by omega)
  have hm1_mem : m + 1 ∈ Finset.range (2 * m + 1 + 1) := Finset.mem_range.mpr (by omega)
  have hne : m ≠ m + 1 := by omega
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum_le : ({m, m + 1} : Finset ℕ).sum (fun k =>
      (Nat.choose (2 * m + 1) k : ℚ) *
        min ((1 / 4 : ℚ) ^ k * (3 / 4 : ℚ) ^ (2 * m + 1 - k))
            ((3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (2 * m + 1 - k))) ≤
      (Finset.range (2 * m + 1 + 1)).sum (fun k =>
      (Nat.choose (2 * m + 1) k : ℚ) *
        min ((1 / 4 : ℚ) ^ k * (3 / 4 : ℚ) ^ (2 * m + 1 - k))
            ((3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (2 * m + 1 - k))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => tvOverlap_term_nonneg _ k)
  rw [Finset.sum_pair hne] at hsum_le
  have hsub1 : 2 * m + 1 - m = m + 1 := by omega
  have hsub2 : 2 * m + 1 - (m + 1) = m := by omega
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
    (Nat.choose_symm_of_eq_add (n := 2 * m + 1) (a := m) (b := m + 1) (by omega)).symm
  have hmin1 : min ((1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ (m + 1))
                   ((3 / 4 : ℚ) ^ m * (1 / 4 : ℚ) ^ (m + 1)) =
               (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m := by
    rw [mul_comm ((3 / 4 : ℚ) ^ m) ((1 / 4 : ℚ) ^ (m + 1))]
    apply min_eq_right
    have : (1 / 4 : ℚ) * ((1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ m) ≤
           (3 / 4 : ℚ) * ((1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ m) := by nlinarith [show (0 : ℚ) ≤ (1 / 4) ^ m * (3 / 4) ^ m by positivity]
    linarith [show (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m = (1 / 4) * ((1 / 4) ^ m * (3 / 4) ^ m) by ring,
              show (1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ (m + 1) = (3 / 4) * ((1 / 4) ^ m * (3 / 4) ^ m) by ring]
  have hmin2 : min ((1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m)
                   ((3 / 4 : ℚ) ^ (m + 1) * (1 / 4 : ℚ) ^ m) =
               (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m := by
    apply min_eq_left
    have : (1 / 4 : ℚ) * ((1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ m) ≤
           (3 / 4 : ℚ) * ((1 / 4 : ℚ) ^ m * (3 / 4 : ℚ) ^ m) := by nlinarith [show (0 : ℚ) ≤ (1 / 4) ^ m * (3 / 4) ^ m by positivity]
    linarith [show (1 / 4 : ℚ) ^ (m + 1) * (3 / 4 : ℚ) ^ m = (1 / 4) * ((1 / 4) ^ m * (3 / 4) ^ m) by ring,
              show (3 / 4 : ℚ) ^ (m + 1) * (1 / 4 : ℚ) ^ m = (3 / 4) * ((1 / 4) ^ m * (3 / 4) ^ m) by ring]
  rw [hsub1, hsub2, hsym, hmin1, hmin2] at hsum_le
  linarith

/-- For even `i = 2m + 2`, `centralEven m ≤ tvOverlap (2m + 2)`. -/
theorem central_even_le_tvOverlap (m : ℕ) :
    centralEven m ≤ tvOverlap (2 * m + 2) := by
  unfold centralEven tvOverlap
  have hmem : m + 1 ∈ Finset.range (2 * m + 2 + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (fun k _ => tvOverlap_term_nonneg (2 * m + 2) k) hmem
  have hsub : 2 * m + 2 - (m + 1) = m + 1 := by omega
  rw [hsub, mul_comm ((3 / 4 : ℚ) ^ (m + 1)) ((1 / 4 : ℚ) ^ (m + 1)), min_self] at hle
  linarith

/-- Key inequality for ALL `i ≥ 2`:
    `1 - TV((π')^⊗i) ≥ (3/5)^i`, equivalently `TV((π')^⊗i) ≤ 1 - (3/5)^i`.
    By Proposition 2 of Sato & Shimizu (2026), this implies `π''(2/5)^⊗i ≽_B (π')^⊗i`
    for every `i ≥ 2`. -/
theorem tv_overlap_ge_pow_all_ge2 (i : ℕ) (hi : 2 ≤ i) :
    (3 / 5 : ℚ) ^ i ≤ tvOverlap i := by
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨m, hm⟩
  · subst hk
    by_cases hk1 : k = 1
    · subst hk1; exact tv_overlap_i2
    · have hm : 1 ≤ k - 1 := by omega
      have heq : k + k = 2 * (k - 1) + 2 := by omega
      rw [heq]
      exact le_trans (central_even_ge_pow (k - 1) hm) (central_even_le_tvOverlap (k - 1))
  · have hm1 : 1 ≤ m := by omega
    subst hm
    exact le_trans (central_odd_ge_pow m hm1) (central_odd_le_tvOverlap m)

/-- Closed-form induction for Lemma 8's recurrence with `p = 3/5`:
    if `V 1 = (1 - p) * Ufull + p * U0` and `V (i + 1) ≥ (1 - p) * Ufull + p * V i`,
    then `V i ≥ (1 - p^i) * Ufull + p^i * U0` for every `i ≥ 1`. -/
theorem lemma8_recurrence_bound (p Ufull U0 : ℝ) (hp : 0 ≤ p) (V : ℕ → ℝ)
    (h1 : V 1 = (1 - p) * Ufull + p * U0)
    (hstep : ∀ i : ℕ, 1 ≤ i → (1 - p) * Ufull + p * V i ≤ V (i + 1)) :
    ∀ i : ℕ, 1 ≤ i → (1 - p ^ i) * Ufull + p ^ i * U0 ≤ V i
  | 0, h => by omega
  | 1, _ => by
    rw [h1]; norm_num
  | i + 2, _ => by
    have ih := lemma8_recurrence_bound p Ufull U0 hp V h1 hstep (i + 1) (by omega)
    have hs := hstep (i + 1) (by omega)
    have hm : p * ((1 - p ^ (i + 1)) * Ufull + p ^ (i + 1) * U0) ≤ p * V (i + 1) :=
      mul_le_mul_of_nonneg_left ih hp
    linarith [show (1 - p ^ (i + 2)) * Ufull + p ^ (i + 2) * U0 =
      (1 - p) * Ufull + p * ((1 - p ^ (i + 1)) * Ufull + p ^ (i + 1) * U0) by ring]

end SatoShimizuCounterexample

#print axioms SatoShimizuCounterexample.pi_valid
#print axioms SatoShimizuCounterexample.pi'_valid
#print axioms SatoShimizuCounterexample.garbling_valid
#print axioms SatoShimizuCounterexample.garbling_produces_pi'
#print axioms SatoShimizuCounterexample.pi_conclusive_eq
#print axioms SatoShimizuCounterexample.suff_cond_fails
#print axioms SatoShimizuCounterexample.tv_overlap_i2
#print axioms SatoShimizuCounterexample.central_odd_ge_pow
#print axioms SatoShimizuCounterexample.central_even_ge_pow
#print axioms SatoShimizuCounterexample.tv_overlap_ge_pow_all_ge2
#print axioms SatoShimizuCounterexample.lemma8_recurrence_bound

/-! ## Formal Sequential Social Learning Game and Main Theorem -/

namespace SatoShimizuFull

open SatoShimizuCounterexample

/-- Binary state prior probability: `true = H` has prior `μ₀`, `false = L` has prior `1 - μ₀`. -/
def priorProb (μ₀ : ℝ) (θ : Bool) : ℝ :=
  if θ then μ₀ else 1 - μ₀

lemma priorProb_nonneg {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1) (θ : Bool) :
    0 ≤ priorProb μ₀ θ := by
  unfold priorProb; cases θ <;> simp <;> linarith

lemma priorProb_sum (μ₀ : ℝ) : ∑ θ : Bool, priorProb μ₀ θ = 1 := by
  rw [Fintype.sum_bool]; unfold priorProb; simp

/-- A finite signal (information structure) on a binary state `Bool`. -/
structure Signal (S : Type*) [Fintype S] where
  prob : Bool → S → ℝ
  nonneg : ∀ θ s, 0 ≤ prob θ s
  sum_one : ∀ θ, ∑ s : S, prob θ s = 1

/-- Real-valued version of `π` on `Fin 4`. -/
def piSig : Signal (Fin 4) where
  prob θ s := if θ then (piH s : ℝ) else (piL s : ℝ)
  nonneg θ s := by
    cases θ <;> fin_cases s <;> norm_num [piH, piL]
  sum_one θ := by
    cases θ <;> simp [Fin.sum_univ_four, piH, piL] <;> norm_num

/-- Real-valued version of `π'` on `Fin 2`. -/
def pi'Sig : Signal (Fin 2) where
  prob θ s := if θ then (pi'H s : ℝ) else (pi'L s : ℝ)
  nonneg θ s := by
    cases θ <;> fin_cases s <;> norm_num [pi'H, pi'L]
  sum_one θ := by
    cases θ <;> simp [Fin.sum_univ_two, pi'H, pi'L] <;> norm_num

/-- Blackwell dominance `π₁ ≽_B π₂` via a Markov kernel (garbling) `K`. -/
def BlackwellGE {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (π₁ : Signal S₁) (π₂ : Signal S₂) : Prop :=
  ∃ K : S₁ → S₂ → ℝ,
    (∀ s₁ s₂, 0 ≤ K s₁ s₂) ∧
    (∀ s₁, ∑ s₂ : S₂, K s₁ s₂ = 1) ∧
    (∀ θ s₂, ∑ s₁ : S₁, π₁.prob θ s₁ * K s₁ s₂ = π₂.prob θ s₂)

/-- A signal is a mixture of full information and no information (posterior support `⊆ {0, μ₀, 1}`):
every signal realization is either conclusive for `H`, conclusive for `L`, or uninformative. -/
def Mixture {S : Type*} [Fintype S] (π : Signal S) : Prop :=
  ∀ s : S, π.prob true s = 0 ∨ π.prob false s = 0 ∨ π.prob true s = π.prob false s

/-- Step 5: No mixture of full and no information lies strictly or weakly between `π` and `π'`. -/
theorem no_mixture_between {S : Type*} [Fintype S] (π'' : Signal S)
    (hmix : Mixture π'') (h1 : BlackwellGE piSig π'') (h2 : BlackwellGE π'' pi'Sig) : False := by
  classical
  obtain ⟨K, hK_nn, hK_sum, hK_eq⟩ := h1
  obtain ⟨M, hM_nn, hM_sum, hM_eq⟩ := h2
  let conclH : Finset S := Finset.univ.filter (fun s => π''.prob false s = 0)
  -- Any garbling of π has conclusive-H probability ≤ 2/5.
  have hconcl_le : ∑ s ∈ conclH, π''.prob true s ≤ 2 / 5 := by
    have hK_zero : ∀ s ∈ conclH, K 0 s = 0 ∧ K 1 s = 0 ∧ K 2 s = 0 := by
      intro s hs
      have h0 : π''.prob false s = 0 := (Finset.mem_filter.mp hs).2
      have hsum0 : ∑ t : Fin 4, piSig.prob false t * K t s = 0 := by
        rw [hK_eq false s, h0]
      rw [Fin.sum_univ_four] at hsum0
      have ht0 : 0 ≤ piSig.prob false 0 * K 0 s := mul_nonneg (piSig.nonneg false 0) (hK_nn 0 s)
      have ht1 : 0 ≤ piSig.prob false 1 * K 1 s := mul_nonneg (piSig.nonneg false 1) (hK_nn 1 s)
      have ht2 : 0 ≤ piSig.prob false 2 * K 2 s := mul_nonneg (piSig.nonneg false 2) (hK_nn 2 s)
      have ht3 : 0 ≤ piSig.prob false 3 * K 3 s := mul_nonneg (piSig.nonneg false 3) (hK_nn 3 s)
      simp only [piSig, Bool.false_eq_true, ↓reduceIte, piL] at ht0 ht1 ht2 ht3 hsum0
      push_cast at ht0 ht1 ht2 ht3 hsum0
      exact ⟨by linarith, by linarith, by linarith⟩
    have hrow : ∀ s ∈ conclH, π''.prob true s = (2 / 5 : ℝ) * K 3 s := by
      intro s hs
      have hz := hK_zero s hs
      rw [← hK_eq true s, Fin.sum_univ_four, hz.1, hz.2.1, hz.2.2]
      simp [piSig, piH]
    calc ∑ s ∈ conclH, π''.prob true s
        = ∑ s ∈ conclH, (2 / 5 : ℝ) * K 3 s := Finset.sum_congr rfl hrow
      _ = (2 / 5 : ℝ) * ∑ s ∈ conclH, K 3 s := by rw [← Finset.mul_sum]
      _ ≤ (2 / 5 : ℝ) * ∑ s : S, K 3 s := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_univ_sum_of_nonneg (fun s => hK_nn 3 s)
      _ = 2 / 5 := by rw [hK_sum 3, mul_one]
  -- Any mixture dominating π' has conclusive-H probability ≥ 1/2.
  have hconcl_ge : (1 / 2 : ℝ) ≤ ∑ s ∈ conclH, π''.prob true s := by
    have hdiff : pi'Sig.prob true 1 - pi'Sig.prob false 1 = 1 / 2 := by
      simp [pi'Sig, pi'H, pi'L]; norm_num
    have hM_le1 : ∀ s : S, M s 1 ≤ 1 := by
      intro s
      have := hM_sum s
      rw [Fin.sum_univ_two] at this
      linarith [hM_nn s 0]
    have hterm_le : ∀ s : S,
        (π''.prob true s - π''.prob false s) * M s 1 ≤
          if s ∈ conclH then π''.prob true s else 0 := by
      intro s
      rcases hmix s with hH0 | hL0 | heq
      · by_cases hs : s ∈ conclH
        · rw [ite_eq_left hs, hH0]; nlinarith [π''.nonneg false s, hM_nn s 1]
        · rw [ite_eq_right hs, hH0]; nlinarith [π''.nonneg false s, hM_nn s 1]
      · have hs : s ∈ conclH := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hL0⟩
        rw [ite_eq_left hs, hL0]; nlinarith [π''.nonneg true s, hM_le1 s]
      · rw [heq, sub_self, zero_mul]
        split_ifs
        · exact π''.nonneg false s
        · exact le_rfl
    calc (1 / 2 : ℝ) = pi'Sig.prob true 1 - pi'Sig.prob false 1 := hdiff.symm
      _ = (∑ s : S, π''.prob true s * M s 1) - (∑ s : S, π''.prob false s * M s 1) := by
          rw [hM_eq true 1, hM_eq false 1]
      _ = ∑ s : S, (π''.prob true s - π''.prob false s) * M s 1 := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext s; ring
      _ ≤ ∑ s : S, if s ∈ conclH then π''.prob true s else 0 :=
          Finset.sum_le_sum (fun s _ => hterm_le s)
      _ = ∑ s ∈ conclH, π''.prob true s := by
          simp
  linarith

/-- Strategy of agent `i` (0-indexed): maps history `Fin i → A` and signal `S` to a distribution on `A`. -/
abbrev AgentStrategy (S A : Type*) (i : ℕ) := (Fin i → A) → S → A → ℝ

/-- A strategy is valid if it puts nonnegative probabilities summing to 1 on `A` after every `(h, s)`. -/
def ValidStrat {S A : Type*} [Fintype A] {i : ℕ} (σ : AgentStrategy S A i) : Prop :=
  ∀ h s, (∀ a : A, 0 ≤ σ h s a) ∧ ∑ a : A, σ h s a = 1

/-- Strategy profile for all agents `i : ℕ`. -/
abbrev StrategyProfile (S A : Type*) := ∀ i : ℕ, AgentStrategy S A i

def ValidProfile {S A : Type*} [Fintype A] (σ : StrategyProfile S A) : Prop :=
  ∀ i, ValidStrat (σ i)

/-- Probability of history `h : Fin i → A` given state `θ` under signal `π` and profile `σ`. -/
noncomputable def histProb {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) (σ : StrategyProfile S A) (θ : Bool) :
    ∀ i : ℕ, (Fin i → A) → ℝ
  | 0, _ => 1
  | i + 1, h =>
      histProb π σ θ i (Fin.init h) *
        ∑ s : S, π.prob θ s * σ i (Fin.init h) s (h (Fin.last i))

lemma histProb_nonneg {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) {σ : StrategyProfile S A} (hσ : ValidProfile σ) (θ : Bool) :
    ∀ i h, 0 ≤ histProb π σ θ i h
  | 0, _ => by simp [histProb]
  | i + 1, h => by
      unfold histProb
      refine mul_nonneg (histProb_nonneg π hσ θ i (Fin.init h)) ?_
      exact Finset.sum_nonneg fun s _ => mul_nonneg (π.nonneg θ s) ((hσ i _ s).1 _)

lemma init_snoc_eq {α : Type*} {n : ℕ} (h : Fin n → α) (a : α) :
    Fin.init (Fin.snoc (α := fun _ => α) h a) = h := by
  funext j; simp [Fin.init, Fin.snoc_castSucc]

lemma histProb_sum {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) {σ : StrategyProfile S A} (hσ : ValidProfile σ) (θ : Bool) :
    ∀ i, ∑ h : Fin i → A, histProb π σ θ i h = 1
  | 0 => by simp [histProb]
  | i + 1 => by
      let e : (Fin i → A) × A ≃ (Fin (i + 1) → A) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun h => (Fin.init h, h (Fin.last i))
          left_inv := fun ⟨h, a⟩ => Prod.ext (by funext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
          right_inv := fun h => Fin.snoc_init_self h }
      rw [← Fintype.sum_equiv e
        (fun p => histProb π σ θ (i + 1) (Fin.snoc p.1 p.2))
        (fun h => histProb π σ θ (i + 1) h) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ h : Fin i → A,
          ∑ a : A, histProb π σ θ (i + 1) (Fin.snoc h a) = histProb π σ θ i h := by
        intro h
        have hinit : ∀ a : A, Fin.init (Fin.snoc (α := fun _ => A) h a) = h := fun a => init_snoc_eq h a
        simp only [histProb, hinit, Fin.snoc_last, ← Finset.mul_sum]
        have hsum_a : ∑ a : A, ∑ s : S, π.prob θ s * σ i h s a = 1 := by
          rw [Finset.sum_comm]
          calc ∑ s : S, ∑ a : A, π.prob θ s * σ i h s a
              = ∑ s : S, π.prob θ s * ∑ a : A, σ i h s a := by
                  congr 1; ext s; rw [← Finset.mul_sum]
            _ = ∑ s : S, π.prob θ s := by
                  congr 1; ext s; rw [(hσ i h s).2, mul_one]
            _ = 1 := π.sum_one θ
        rw [hsum_a, mul_one]
      simp_rw [hinner]
      exact histProb_sum π hσ θ i

/-- Expected payoff of agent `i` (0-indexed) given profile `σ`. -/
noncomputable def agentPayoff {S A : Type*} [Fintype S] [Fintype A]
    (μ₀ : ℝ) (π : Signal S) (u : Bool → A → ℝ) (σ : StrategyProfile S A) (i : ℕ) : ℝ :=
  ∑ θ : Bool, priorProb μ₀ θ *
    ∑ h : Fin i → A, histProb π σ θ i h *
      ∑ s : S, π.prob θ s *
        ∑ a : A, σ i h s a * u θ a

lemma histProb_congr_lt {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) (σ₁ σ₂ : StrategyProfile S A) (θ : Bool) :
    ∀ i, (∀ j < i, σ₁ j = σ₂ j) → ∀ h, histProb π σ₁ θ i h = histProb π σ₂ θ i h
  | 0, _, _ => rfl
  | i + 1, heq, h => by
      unfold histProb
      rw [histProb_congr_lt π σ₁ σ₂ θ i (fun j hj => heq j (Nat.lt_succ_of_lt hj)),
          heq i (Nat.lt_succ_self i)]

lemma histProb_update_self {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) (σ : StrategyProfile S A) (θ : Bool) (i : ℕ) (τ : AgentStrategy S A i)
    (h : Fin i → A) :
    histProb π (Function.update σ i τ) θ i h = histProb π σ θ i h :=
  histProb_congr_lt π _ _ θ i (fun j hj => Function.update_of_ne (ne_of_lt hj) τ σ) h

/-- Nash/Bayes-Nash equilibrium: valid profile where no agent can gain by a unilateral deviation. -/
def IsEquilibrium {S A : Type*} [Fintype S] [Fintype A]
    (μ₀ : ℝ) (π : Signal S) (u : Bool → A → ℝ) (σ : StrategyProfile S A) : Prop :=
  ValidProfile σ ∧
  ∀ i : ℕ, ∀ τ : AgentStrategy S A i, ValidStrat τ →
    agentPayoff μ₀ π u (Function.update σ i τ) i ≤ agentPayoff μ₀ π u σ i

/-- Social value order (Definition 1 of Sato & Shimizu 2026):
`π₁ ≽_S π₂` iff for every finite decision problem `(A, u)` and every equilibrium under `π₁` and `π₂`,
every agent obtains at least as high an expected payoff under `π₁` as under `π₂`. -/
def SocialGE {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (μ₀ : ℝ) (π₁ : Signal S₁) (π₂ : Signal S₂) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (u : Bool → A → ℝ)
    (σ₁ : StrategyProfile S₁ A) (σ₂ : StrategyProfile S₂ A),
    IsEquilibrium μ₀ π₁ u σ₁ → IsEquilibrium μ₀ π₂ u σ₂ →
    ∀ i : ℕ, agentPayoff μ₀ π₂ u σ₂ i ≤ agentPayoff μ₀ π₁ u σ₁ i

/-- Full-information payoff `Ufull = E[max_a u(θ, a)]`. -/
noncomputable def Ufull {A : Type*} [Fintype A] [Nonempty A] (μ₀ : ℝ) (u : Bool → A → ℝ) : ℝ :=
  ∑ θ : Bool, priorProb μ₀ θ * Finset.univ.sup' Finset.univ_nonempty (u θ)

/-- Zero-information (prior) payoff `U0 = max_a E[u(θ, a)]`. -/
noncomputable def U0 {A : Type*} [Fintype A] [Nonempty A] (μ₀ : ℝ) (u : Bool → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * u θ a)

lemma U0_le_Ufull {A : Type*} [Fintype A] [Nonempty A] {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1)
    (u : Bool → A → ℝ) : U0 μ₀ u ≤ Ufull μ₀ u := by
  unfold U0 Ufull
  refine Finset.sup'_le _ _ fun a _ => ?_
  refine Finset.sum_le_sum fun θ _ => ?_
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (u θ) (Finset.mem_univ a)) (priorProb_nonneg h0 h1 θ)

/-- Existence of a pure-strategy equilibrium for every signal `π` and finite decision problem `(A, u)`
by sequential best replies. -/
noncomputable def eqPrefix {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (μ₀ : ℝ) (π : Signal S) (u : Bool → A → ℝ) :
    ∀ n : ℕ, { σ : ∀ i : Fin n, AgentStrategy S A i.val // ∀ i : Fin n, ValidStrat (σ i) }
  | 0 => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1 =>
      let prev := eqPrefix μ₀ π u n
      let extProfile : StrategyProfile S A := fun j =>
        if hj : j < n then prev.1 ⟨j, hj⟩ else fun _ _ _ => 0
      let score := fun (h : Fin n → A) (s : S) (a : A) =>
        ∑ θ : Bool, priorProb μ₀ θ * histProb π extProfile θ n h * π.prob θ s * u θ a
      let bestA := fun (h : Fin n → A) (s : S) =>
        (Finset.exists_max_image Finset.univ (score h s) Finset.univ_nonempty).choose
      let newStrat : AgentStrategy S A n := fun h s a => by
        classical exact if a = bestA h s then 1 else 0
      ⟨fun i => if hi : i.val < n then prev.1 ⟨i.val, hi⟩ else
                  cast (congrArg (AgentStrategy S A) (show n = i.val by omega)) newStrat,
       fun i => by
        by_cases hi : i.val < n
        · simp only [dite_eq_left hi]; exact prev.2 ⟨i.val, hi⟩
        · simp only [dite_eq_right hi]
          have hcast : ∀ {a b : ℕ} (hab : a = b) (s : AgentStrategy S A a),
              ValidStrat s → ValidStrat (cast (congrArg (AgentStrategy S A) hab) s) := by
            rintro _ _ rfl s hs; exact hs
          apply hcast (show n = i.val by omega)
          intro h s
          classical
          refine ⟨fun a => by dsimp only [newStrat]; split_ifs <;> norm_num, ?_⟩
          simp [newStrat]⟩

theorem exists_equilibrium {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (μ₀ : ℝ) (π : Signal S) (u : Bool → A → ℝ) :
    ∃ σ : StrategyProfile S A, IsEquilibrium μ₀ π u σ := by
  classical
  let σ : StrategyProfile S A := fun i => (eqPrefix μ₀ π u (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩
  have hprefix_agree : ∀ n m (i : ℕ) (hi : i < n) (hm : i < m),
      (eqPrefix μ₀ π u n).1 ⟨i, hi⟩ = (eqPrefix μ₀ π u m).1 ⟨i, hm⟩ := by
    have hstep : ∀ n (i : ℕ) (hi : i < n),
        (eqPrefix μ₀ π u (n + 1)).1 ⟨i, Nat.lt_succ_of_lt hi⟩ = (eqPrefix μ₀ π u n).1 ⟨i, hi⟩ := by
      intro n i hi
      change (if h : i < n then (eqPrefix μ₀ π u n).1 ⟨i, h⟩ else _) = (eqPrefix μ₀ π u n).1 ⟨i, hi⟩
      rw [dite_eq_left hi]
    intro n m i hi hm
    have hto_base : ∀ k (hk : i < k),
        (eqPrefix μ₀ π u k).1 ⟨i, hk⟩ = (eqPrefix μ₀ π u (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩ := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
          intro hk
          by_cases heq : k = i
          · subst heq; rfl
          · have hlt : i < k := by omega
            rw [hstep k i hlt, ih hlt]
    rw [hto_base n hi, hto_base m hm]
  have hvalid : ValidProfile σ := fun i => (eqPrefix μ₀ π u (i + 1)).2 ⟨i, Nat.lt_succ_self i⟩
  refine ⟨σ, hvalid, ?_⟩
  intro i τ hτ
  let extProfile : StrategyProfile S A := fun j =>
    if hj : j < i then (eqPrefix μ₀ π u i).1 ⟨j, hj⟩ else fun _ _ _ => 0
  have hhist_eq : ∀ θ h, histProb π σ θ i h = histProb π extProfile θ i h := by
    intro θ h
    refine histProb_congr_lt π σ extProfile θ i ?_ h
    intro j hj
    dsimp only [σ, extProfile]
    rw [dite_eq_left hj]
    exact hprefix_agree (j + 1) i j (Nat.lt_succ_self j) hj
  let score := fun (h : Fin i → A) (s : S) (a : A) =>
    ∑ θ : Bool, priorProb μ₀ θ * histProb π extProfile θ i h * π.prob θ s * u θ a
  let bestA := fun (h : Fin i → A) (s : S) =>
    (Finset.exists_max_image Finset.univ (score h s) Finset.univ_nonempty).choose
  have hbest_max : ∀ h s a, score h s a ≤ score h s (bestA h s) := fun h s a =>
    (Finset.exists_max_image Finset.univ (score h s) Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)
  have hσi : σ i = fun h s a => if a = bestA h s then 1 else 0 := by
    change (if h : i < i then (eqPrefix μ₀ π u i).1 ⟨i, h⟩ else
      cast (congrArg (AgentStrategy S A) (show i = i by rfl)) _) = _
    rw [dite_eq_right (Nat.lt_irrefl i)]
    rfl
  have hpay_rewrite : ∀ ρ : AgentStrategy S A i,
      (∑ θ : Bool, priorProb μ₀ θ *
        ∑ h : Fin i → A, histProb π σ θ i h *
          ∑ s : S, π.prob θ s * ∑ a : A, ρ h s a * u θ a) =
      ∑ h : Fin i → A, ∑ s : S, ∑ a : A, ρ h s a * score h s a := by
    intro ρ
    calc ∑ θ : Bool, priorProb μ₀ θ *
            ∑ h : Fin i → A, histProb π σ θ i h *
              ∑ s : S, π.prob θ s * ∑ a : A, ρ h s a * u θ a
        = ∑ θ : Bool, ∑ h : Fin i → A, ∑ s : S, ∑ a : A,
            ρ h s a * (priorProb μ₀ θ * histProb π extProfile θ i h * π.prob θ s * u θ a) := by
          congr 1; ext θ
          rw [Finset.mul_sum]
          congr 1; ext h
          rw [hhist_eq θ h, Finset.mul_sum, Finset.mul_sum]
          congr 1; ext s
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1; ext a; ring
      _ = ∑ h : Fin i → A, ∑ s : S, ∑ a : A, ρ h s a * score h s a := by
          rw [Finset.sum_comm]
          congr 1; ext h
          rw [Finset.sum_comm]
          congr 1; ext s
          rw [Finset.sum_comm]
          congr 1; ext a
          rw [← Finset.mul_sum]
  unfold agentPayoff
  simp_rw [histProb_update_self, Function.update_self]
  rw [hpay_rewrite τ, hpay_rewrite (σ i)]
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => ?_
  calc ∑ a : A, τ h s a * score h s a
      ≤ ∑ a : A, τ h s a * score h s (bestA h s) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbest_max h s a) ((hτ h s).1 a)
    _ = (∑ a : A, τ h s a) * score h s (bestA h s) := by rw [← Finset.sum_mul]
    _ = score h s (bestA h s) := by rw [(hτ h s).2, one_mul]
    _ = ∑ a : A, σ i h s a * score h s a := by
        rw [hσi]; simp

/-- Step 4 (Agent 0, i.e. paper's agent 1): explicit garbling `G` implies `V_0(π') ≤ V_0(π)`. -/
lemma agent0_payoff_le {A : Type*} [Fintype A] [Nonempty A]
    (μ₀ : ℝ) (u : Bool → A → ℝ)
    (σ₁ : StrategyProfile (Fin 4) A) (σ₂ : StrategyProfile (Fin 2) A)
    (heq₁ : IsEquilibrium μ₀ piSig u σ₁) (hσ₂ : ValidProfile σ₂) :
    agentPayoff μ₀ pi'Sig u σ₂ 0 ≤ agentPayoff μ₀ piSig u σ₁ 0 := by
  let τ : AgentStrategy (Fin 4) A 0 := fun h s a => ∑ s' : Fin 2, (G s s' : ℝ) * σ₂ 0 h s' a
  have hτ_valid : ValidStrat τ := by
    intro h s
    refine ⟨fun a => Finset.sum_nonneg fun s' _ => mul_nonneg (by fin_cases s <;> fin_cases s' <;> norm_num [G]) ((hσ₂ 0 h s').1 a), ?_⟩
    unfold τ
    rw [Finset.sum_comm]
    calc ∑ s' : Fin 2, ∑ a : A, (G s s' : ℝ) * σ₂ 0 h s' a
        = ∑ s' : Fin 2, (G s s' : ℝ) * ∑ a : A, σ₂ 0 h s' a := by
            congr 1; ext s'; rw [← Finset.mul_sum]
      _ = ∑ s' : Fin 2, (G s s' : ℝ) := by
            congr 1; ext s'; rw [(hσ₂ 0 h s').2, mul_one]
      _ = 1 := by fin_cases s <;> simp [Fin.sum_univ_two, G] <;> norm_num
  have hG_eq : ∀ θ s', ∑ s : Fin 4, piSig.prob θ s * (G s s' : ℝ) = pi'Sig.prob θ s' := by
    intro θ s'
    cases θ <;> fin_cases s' <;> simp [Fin.sum_univ_four, piSig, pi'Sig, piH, piL, pi'H, pi'L, G] <;> norm_num
  have hmatch : agentPayoff μ₀ pi'Sig u σ₂ 0 = agentPayoff μ₀ piSig u (Function.update σ₁ 0 τ) 0 := by
    unfold agentPayoff
    simp_rw [histProb_update_self, Function.update_self, histProb, one_mul]
    congr 1; ext θ; congr 1; congr 1; ext h
    unfold τ
    calc ∑ s' : Fin 2, pi'Sig.prob θ s' * ∑ a : A, σ₂ 0 h s' a * u θ a
        = ∑ s' : Fin 2, (∑ s : Fin 4, piSig.prob θ s * (G s s' : ℝ)) * ∑ a : A, σ₂ 0 h s' a * u θ a := by
            congr 1; ext s'; rw [hG_eq θ s']
      _ = ∑ s' : Fin 2, ∑ s : Fin 4, piSig.prob θ s * ((G s s' : ℝ) * ∑ a : A, σ₂ 0 h s' a * u θ a) := by
            congr 1; ext s'; rw [Finset.sum_mul]; congr 1; ext s; ring
      _ = ∑ s : Fin 4, piSig.prob θ s * ∑ s' : Fin 2, (G s s' : ℝ) * ∑ a : A, σ₂ 0 h s' a * u θ a := by
            rw [Finset.sum_comm]; congr 1; ext s; rw [← Finset.mul_sum]
      _ = ∑ s : Fin 4, piSig.prob θ s * ∑ a : A, (∑ s' : Fin 2, (G s s' : ℝ) * σ₂ 0 h s' a) * u θ a := by
            congr 1; ext s; congr 1
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1; ext a; congr 1; ext s'; ring
  rw [hmatch]
  exact heq₁.2 0 τ hτ_valid

/-- Product probability of a vector of `n` i.i.d. signals drawn from `π` in state `θ`. -/
def prodSigProb {S : Type*} [Fintype S] (π : Signal S) (θ : Bool) (n : ℕ) (v : Fin n → S) : ℝ :=
  ∏ j : Fin n, π.prob θ (v j)

lemma prodSigProb_nonneg {S : Type*} [Fintype S] (π : Signal S) (θ : Bool) (n : ℕ) (v : Fin n → S) :
    0 ≤ prodSigProb π θ n v := by
  unfold prodSigProb
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha]
  exact mul_nonneg (π.nonneg θ (v a)) ih

lemma prodSigProb_sum {S : Type*} [Fintype S] (π : Signal S) (θ : Bool) (n : ℕ) :
    ∑ v : Fin n → S, prodSigProb π θ n v = 1 := by
  unfold prodSigProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : S) => π.prob θ s)]
  exact Finset.prod_eq_one fun _ _ => π.sum_one θ

/-- Conditional probability of history `h : Fin i → A` given the vector of signals `v : Fin i → S`. -/
def condHistProb {S A : Type*} (σ : StrategyProfile S A) :
    ∀ i : ℕ, (Fin i → S) → (Fin i → A) → ℝ
  | 0, _, _ => 1
  | i + 1, v, h =>
      condHistProb σ i (Fin.init v) (Fin.init h) *
        σ i (Fin.init h) (v (Fin.last i)) (h (Fin.last i))

lemma condHistProb_nonneg {S A : Type*} [Fintype A] {σ : StrategyProfile S A} (hσ : ValidProfile σ) :
    ∀ i v h, 0 ≤ condHistProb σ i v h
  | 0, _, _ => by simp [condHistProb]
  | i + 1, v, h => by
      unfold condHistProb
      exact mul_nonneg (condHistProb_nonneg hσ i _ _) ((hσ i _ _).1 _)

lemma histProb_eq_sum_condHistProb {S A : Type*} [Fintype S] [Fintype A]
    (π : Signal S) (σ : StrategyProfile S A) (θ : Bool) :
    ∀ i h, histProb π σ θ i h = ∑ v : Fin i → S, prodSigProb π θ i v * condHistProb σ i v h
  | 0, _ => by simp [histProb, prodSigProb, condHistProb]
  | i + 1, h => by
      let e : (Fin i → S) × S ≃ (Fin (i + 1) → S) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun v => (Fin.init v, v (Fin.last i))
          left_inv := fun ⟨v, s⟩ => Prod.ext (by funext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
          right_inv := fun v => Fin.snoc_init_self v }
      rw [← Fintype.sum_equiv e
        (fun p => prodSigProb π θ (i + 1) (Fin.snoc p.1 p.2) * condHistProb σ (i + 1) (Fin.snoc p.1 p.2) h)
        (fun v => prodSigProb π θ (i + 1) v * condHistProb σ (i + 1) v h) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      unfold histProb
      rw [histProb_eq_sum_condHistProb π σ θ i (Fin.init h)]
      rw [Finset.sum_mul]
      congr 1; ext v
      rw [Finset.mul_sum]
      congr 1; ext s
      have hp : prodSigProb π θ (i + 1) (Fin.snoc v s) = prodSigProb π θ i v * π.prob θ s := by
        unfold prodSigProb
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hinit : Fin.init (Fin.snoc (α := fun _ => S) v s) = v := init_snoc_eq v s
      simp only [condHistProb, hinit, Fin.snoc_last, hp]
      ring

lemma condHistProb_sum_h {S A : Type*} [Fintype A] {σ : StrategyProfile S A} (hσ : ValidProfile σ) :
    ∀ i v, ∑ h : Fin i → A, condHistProb σ i v h = 1
  | 0, _ => by simp [condHistProb]
  | i + 1, v => by
      let e : (Fin i → A) × A ≃ (Fin (i + 1) → A) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun h => (Fin.init h, h (Fin.last i))
          left_inv := fun ⟨h, a⟩ => Prod.ext (by funext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
          right_inv := fun h => Fin.snoc_init_self h }
      rw [← Fintype.sum_equiv e
        (fun p => condHistProb σ (i + 1) v (Fin.snoc p.1 p.2))
        (fun h => condHistProb σ (i + 1) v h) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ h : Fin i → A,
          ∑ a : A, condHistProb σ (i + 1) v (Fin.snoc h a) = condHistProb σ i (Fin.init v) h := by
        intro h
        have hinit : ∀ a : A, Fin.init (Fin.snoc (α := fun _ => A) h a) = h := fun a => init_snoc_eq h a
        simp only [condHistProb, hinit, Fin.snoc_last, ← Finset.mul_sum, (hσ i h _).2, mul_one]
      simp_rw [hinner]
      exact condHistProb_sum_h hσ i (Fin.init v)

/-- Maximum expected payoff achievable from observing `n` i.i.d. draws of signal `π`. -/
noncomputable def obsSignalMax {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (μ₀ : ℝ) (π : Signal S) (u : Bool → A → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin n → S,
    Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ n v * u θ a)

/-- Step 1: Under any signal `π` and valid profile `σ`, agent `i` gets at most `obsSignalMax` of `i + 1` signals. -/
lemma agentPayoff_le_obsSignalMax {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1) (π : Signal S) (u : Bool → A → ℝ)
    {σ : StrategyProfile S A} (hσ : ValidProfile σ) (i : ℕ) :
    agentPayoff μ₀ π u σ i ≤ obsSignalMax μ₀ π u (i + 1) := by
  let e : (Fin i → S) × S ≃ (Fin (i + 1) → S) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun v => (Fin.init v, v (Fin.last i))
      left_inv := fun ⟨v, s⟩ => Prod.ext (by funext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
      right_inv := fun v => Fin.snoc_init_self v }
  unfold agentPayoff obsSignalMax
  have hrew :
      (∑ θ : Bool, priorProb μ₀ θ *
        ∑ h : Fin i → A, histProb π σ θ i h *
          ∑ s : S, π.prob θ s * ∑ a : A, σ i h s a * u θ a) =
      ∑ v : Fin i → S, ∑ s : S, ∑ h : Fin i → A, ∑ a : A,
        (condHistProb σ i v h * σ i h s a) *
          (∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a) := by
    calc ∑ θ : Bool, priorProb μ₀ θ *
            ∑ h : Fin i → A, histProb π σ θ i h *
              ∑ s : S, π.prob θ s * ∑ a : A, σ i h s a * u θ a
        = ∑ θ : Bool, ∑ h : Fin i → A, ∑ v : Fin i → S, ∑ s : S, ∑ a : A,
            (condHistProb σ i v h * σ i h s a) *
              (priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a) := by
          congr 1; ext θ
          rw [Finset.mul_sum]; congr 1; ext h
          rw [histProb_eq_sum_condHistProb π σ θ i h, Finset.sum_mul, Finset.mul_sum]
          congr 1; ext v
          rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext s
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; ext a
          have hp : prodSigProb π θ (i + 1) (Fin.snoc v s) = prodSigProb π θ i v * π.prob θ s := by
            unfold prodSigProb; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hp]; ring
      _ = ∑ v : Fin i → S, ∑ s : S, ∑ h : Fin i → A, ∑ a : A,
            (condHistProb σ i v h * σ i h s a) *
              (∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a) := by
          trans (∑ h : Fin i → A, ∑ v : Fin i → S, ∑ s : S, ∑ a : A, ∑ θ : Bool,
            (condHistProb σ i v h * σ i h s a) *
              (priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            refine Finset.sum_congr rfl fun h _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
  rw [hrew]
  have hrhs : ∑ v : Fin (i + 1) → S,
        Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) v * u θ a) =
      ∑ v : Fin i → S, ∑ s : S,
        Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a) := by
    rw [← Fintype.sum_equiv e
      (fun p => Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc p.1 p.2) * u θ a))
      (fun v => Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) v * u θ a))
      (fun _ => rfl)]
    exact Fintype.sum_prod_type _
  rw [hrhs]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun s _ => ?_
  let M := Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a)
  calc ∑ h : Fin i → A, ∑ a : A,
          (condHistProb σ i v h * σ i h s a) *
            (∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a)
      ≤ ∑ h : Fin i → A, ∑ a : A, (condHistProb σ i v h * σ i h s a) * M := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a' => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb π θ (i + 1) (Fin.snoc v s) * u θ a') (Finset.mem_univ a))
          (mul_nonneg (condHistProb_nonneg hσ i v h) ((hσ i h s).1 a))
    _ = ∑ h : Fin i → A, (condHistProb σ i v h * ∑ a : A, σ i h s a) * M := by
        congr 1; ext h; rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ h : Fin i → A, condHistProb σ i v h) * M := by
        simp_rw [(hσ i _ s).2, mul_one]; rw [← Finset.sum_mul]
    _ = M := by rw [condHistProb_sum_h hσ i v, one_mul]

/-- The real-valued overlap of `n` i.i.d. draws from `pi'Sig` equals `(tvOverlap n : ℝ)`. -/
lemma sum_min_pi'_eq_tvOverlap (n : ℕ) :
    (∑ v : Fin n → Fin 2, min (prodSigProb pi'Sig true n v) (prodSigProb pi'Sig false n v)) =
      (tvOverlap n : ℝ) := by
  have hterm : ∀ v : Fin n → Fin 2,
      min (prodSigProb pi'Sig true n v) (prodSigProb pi'Sig false n v) =
        min ((1 / 4 : ℝ) ^ (Finset.univ.filter (fun j : Fin n => v j = 0)).card *
             (3 / 4 : ℝ) ^ (n - (Finset.univ.filter (fun j : Fin n => v j = 0)).card))
            ((3 / 4 : ℝ) ^ (Finset.univ.filter (fun j : Fin n => v j = 0)).card *
             (1 / 4 : ℝ) ^ (n - (Finset.univ.filter (fun j : Fin n => v j = 0)).card)) := by
    intro v
    let S0 := Finset.univ.filter (fun j : Fin n => v j = 0)
    have hcard : (Finset.univ.filter (fun j : Fin n => ¬ v j = 0)).card = n - S0.card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun j => v j = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      change S0.card + (Finset.univ.filter (fun j : Fin n => ¬ v j = 0)).card = n at hadd
      omega
    have hprod_eq : ∀ (a b : ℝ),
        (∏ j : Fin n, if v j = 0 then a else b) = a ^ S0.card * b ^ (n - S0.card) := by
      intro a b
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => v j = 0)]
      have h1 : ∏ j ∈ S0, (if v j = 0 then a else b) = a ^ S0.card := by
        calc ∏ j ∈ S0, (if v j = 0 then a else b)
            = ∏ _j ∈ S0, a := Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = a ^ S0.card := Finset.prod_const a
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ v j = 0), (if v j = 0 then a else b) =
          b ^ (n - S0.card) := by
        calc ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ v j = 0), (if v j = 0 then a else b)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ v j = 0), b :=
              Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = b ^ (Finset.univ.filter (fun j : Fin n => ¬ v j = 0)).card := Finset.prod_const b
          _ = b ^ (n - S0.card) := by rw [hcard]
      rw [h1, h2]
    have hH : prodSigProb pi'Sig true n v = (1 / 4 : ℝ) ^ S0.card * (3 / 4 : ℝ) ^ (n - S0.card) := by
      unfold prodSigProb
      have : ∀ j : Fin n, pi'Sig.prob true (v j) = if v j = 0 then (1 / 4 : ℝ) else 3 / 4 := by
        intro j; generalize hv : v j = x; fin_cases x <;> simp [pi'Sig, pi'H] <;> norm_num
      simp_rw [this]; exact hprod_eq (1 / 4) (3 / 4)
    have hL : prodSigProb pi'Sig false n v = (3 / 4 : ℝ) ^ S0.card * (1 / 4 : ℝ) ^ (n - S0.card) := by
      unfold prodSigProb
      have : ∀ j : Fin n, pi'Sig.prob false (v j) = if v j = 0 then (3 / 4 : ℝ) else 1 / 4 := by
        intro j; generalize hv : v j = x; fin_cases x <;> simp [pi'Sig, pi'L] <;> norm_num
      simp_rw [this]; exact hprod_eq (3 / 4) (1 / 4)
    rw [hH, hL]
  simp_rw [hterm]
  let f : ℕ → ℝ := fun k => min ((1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (n - k)) ((3 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (n - k))
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun v => Finset.univ.filter (fun j => v j = 0)
      invFun := fun s j => if j ∈ s then 0 else 1
      left_inv := fun v => by
        funext j; dsimp only
        generalize hv : v j = x
        fin_cases x
        · simp [hv]
        · simp [hv]
      right_inv := fun s => by ext j; by_cases h : j ∈ s <;> simp [h] }
  change (∑ v : Fin n → Fin 2, f (e v).card) = (tvOverlap n : ℝ)
  rw [Fintype.sum_equiv e (fun v => f (e v).card) (fun s => f s.card) (fun _ => rfl)]
  change (∑ s : Finset (Fin n), f s.card) = (tvOverlap n : ℝ)
  have hpow : (Finset.univ : Finset (Finset (Fin n))) = Finset.univ.powerset := by
    ext s; simp
  rw [show (∑ s : Finset (Fin n), f s.card) = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, f s.card from by
    rw [← hpow]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (f := fun s : Finset (Fin n) => f s.card)
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)))]
  unfold tvOverlap
  have hcast_sum : ∀ (t : Finset ℕ) (g : ℕ → ℚ), ((∑ k ∈ t, g k : ℚ) : ℝ) = ∑ k ∈ t, (g k : ℝ) := by
    intro t g; refine Finset.induction_on t (by simp) fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Rat.cast_add, ih]
  rw [hcast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfib : (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hfib, Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (Nat.choose n k : ℝ) * f k =
    ((((Nat.choose n k : ℚ) * min ((1 / 4 : ℚ) ^ k * (3 / 4 : ℚ) ^ (n - k))
      ((3 / 4 : ℚ) ^ k * (1 / 4 : ℚ) ^ (n - k))) : ℚ) : ℝ)
  have hcpow : ∀ (q : ℚ) (m : ℕ), ((q ^ m : ℚ) : ℝ) = (q : ℝ) ^ m := fun q m => by
    induction m with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ, Rat.cast_mul, ih]
  have hmin_cast : ∀ (a b : ℚ), ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := fun a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left ((Rat.cast_le (K := ℝ)).mpr h)]
    · rw [min_eq_right h, min_eq_right ((Rat.cast_le (K := ℝ)).mpr h)]
  rw [Rat.cast_mul, Rat.cast_natCast, hmin_cast, Rat.cast_mul, Rat.cast_mul,
      hcpow, hcpow, hcpow, hcpow]
  simp [f]

/-- Step 2: `obsSignalMax` of `n ≥ 2` draws from `pi'Sig` is at most `(1 - (3/5)^n) * Ufull + (3/5)^n * U0`. -/
lemma obsSignalMax_pi'_le {A : Type*} [Fintype A] [Nonempty A]
    {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1) (u : Bool → A → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    obsSignalMax μ₀ pi'Sig u n ≤ (1 - (3 / 5 : ℝ) ^ n) * Ufull μ₀ u + (3 / 5 : ℝ) ^ n * U0 μ₀ u := by
  let m : (Fin n → Fin 2) → ℝ := fun v => min (prodSigProb pi'Sig true n v) (prodSigProb pi'Sig false n v)
  let w : ℝ := ∑ v : Fin n → Fin 2, m v
  have hpoint : ∀ v : Fin n → Fin 2,
      Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb pi'Sig θ n v * u θ a) ≤
      m v * U0 μ₀ u + ∑ θ : Bool, priorProb μ₀ θ * (prodSigProb pi'Sig θ n v - m v) *
        Finset.univ.sup' Finset.univ_nonempty (u θ) := by
    intro v
    refine Finset.sup'_le _ _ fun a _ => ?_
    have hsplit : (∑ θ : Bool, priorProb μ₀ θ * prodSigProb pi'Sig θ n v * u θ a) =
        m v * (∑ θ : Bool, priorProb μ₀ θ * u θ a) +
        ∑ θ : Bool, priorProb μ₀ θ * (prodSigProb pi'Sig θ n v - m v) * u θ a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext θ; ring
    rw [hsplit]
    have hm_nn : 0 ≤ m v := le_min (prodSigProb_nonneg pi'Sig true n v) (prodSigProb_nonneg pi'Sig false n v)
    have ht1 : m v * (∑ θ : Bool, priorProb μ₀ θ * u θ a) ≤ m v * U0 μ₀ u :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun a' => ∑ θ : Bool, priorProb μ₀ θ * u θ a') (Finset.mem_univ a)) hm_nn
    have ht2 : ∑ θ : Bool, priorProb μ₀ θ * (prodSigProb pi'Sig θ n v - m v) * u θ a ≤
        ∑ θ : Bool, priorProb μ₀ θ * (prodSigProb pi'Sig θ n v - m v) *
          Finset.univ.sup' Finset.univ_nonempty (u θ) := by
      refine Finset.sum_le_sum fun θ _ => ?_
      have hdiff_nn : 0 ≤ prodSigProb pi'Sig θ n v - m v := by
        cases θ
        · exact sub_nonneg.mpr (min_le_right _ _)
        · exact sub_nonneg.mpr (min_le_left _ _)
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (u θ) (Finset.mem_univ a))
        (mul_nonneg (priorProb_nonneg h0 h1 θ) hdiff_nn)
    linarith
  have hbound_w : obsSignalMax μ₀ pi'Sig u n ≤ (1 - w) * Ufull μ₀ u + w * U0 μ₀ u := by
    unfold obsSignalMax
    calc ∑ v : Fin n → Fin 2,
            Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ θ : Bool, priorProb μ₀ θ * prodSigProb pi'Sig θ n v * u θ a)
        ≤ ∑ v : Fin n → Fin 2,
            (m v * U0 μ₀ u + ∑ θ : Bool, priorProb μ₀ θ * (prodSigProb pi'Sig θ n v - m v) *
              Finset.univ.sup' Finset.univ_nonempty (u θ)) :=
          Finset.sum_le_sum fun v _ => hpoint v
      _ = (∑ v : Fin n → Fin 2, m v) * U0 μ₀ u +
          ∑ θ : Bool, priorProb μ₀ θ * (∑ v : Fin n → Fin 2, (prodSigProb pi'Sig θ n v - m v)) *
            Finset.univ.sup' Finset.univ_nonempty (u θ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1; congr 1; ext θ
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = w * U0 μ₀ u + (1 - w) * Ufull μ₀ u := by
          congr 1
          have hrem : ∀ θ : Bool, ∑ v : Fin n → Fin 2, (prodSigProb pi'Sig θ n v - m v) = 1 - w := by
            intro θ; rw [Finset.sum_sub_distrib, prodSigProb_sum]
          simp_rw [hrem]
          unfold Ufull
          rw [Finset.mul_sum]
          congr 1; ext θ; ring
      _ = (1 - w) * Ufull μ₀ u + w * U0 μ₀ u := by ring
  have hw_ge : (3 / 5 : ℝ) ^ n ≤ w := by
    have htv := tv_overlap_ge_pow_all_ge2 n hn
    have htv_r : (3 / 5 : ℝ) ^ n ≤ (tvOverlap n : ℝ) := by
      have h : (((3 / 5 : ℚ) ^ n : ℚ) : ℝ) ≤ (tvOverlap n : ℝ) := (Rat.cast_le (K := ℝ)).mpr htv
      have hpow : ∀ m : ℕ, (((3 / 5 : ℚ) ^ m : ℚ) : ℝ) = (3 / 5 : ℝ) ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ k ih => rw [pow_succ, pow_succ, Rat.cast_mul, ih]; norm_num
      rwa [hpow n] at h
    rw [← sum_min_pi'_eq_tvOverlap n] at htv_r
    exact htv_r
  have hU : U0 μ₀ u ≤ Ufull μ₀ u := U0_le_Ufull h0 h1 u
  nlinarith

/-- Step 3: Under `piSig`, every equilibrium gives agent `i` (0-indexed) at least
`(1 - (3/5)^(i+1)) * Ufull + (3/5)^(i+1) * U0`. -/
lemma agentPayoff_pi_ge_bound {A : Type*} [Fintype A] [Nonempty A]
    {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1) (u : Bool → A → ℝ)
    (σ : StrategyProfile (Fin 4) A) (heq : IsEquilibrium μ₀ piSig u σ) :
    ∀ i : ℕ, (1 - (3 / 5 : ℝ) ^ (i + 1)) * Ufull μ₀ u + (3 / 5 : ℝ) ^ (i + 1) * U0 μ₀ u ≤
      agentPayoff μ₀ piSig u σ i := by
  classical
  let aL : A := (Finset.exists_max_image Finset.univ (u false) Finset.univ_nonempty).choose
  let aH : A := (Finset.exists_max_image Finset.univ (u true) Finset.univ_nonempty).choose
  let a0 : A := (Finset.exists_max_image Finset.univ (fun a => ∑ θ : Bool, priorProb μ₀ θ * u θ a) Finset.univ_nonempty).choose
  have haL : u false aL = Finset.univ.sup' Finset.univ_nonempty (u false) := by
    apply le_antisymm (Finset.le_sup' (u false) (Finset.mem_univ aL))
    refine Finset.sup'_le _ _ fun a _ =>
      (Finset.exists_max_image Finset.univ (u false) Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)
  have haH : u true aH = Finset.univ.sup' Finset.univ_nonempty (u true) := by
    apply le_antisymm (Finset.le_sup' (u true) (Finset.mem_univ aH))
    refine Finset.sup'_le _ _ fun a _ =>
      (Finset.exists_max_image Finset.univ (u true) Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)
  have ha0 : (∑ θ : Bool, priorProb μ₀ θ * u θ a0) = U0 μ₀ u := by
    apply le_antisymm (Finset.le_sup' (fun a => ∑ θ : Bool, priorProb μ₀ θ * u θ a) (Finset.mem_univ a0))
    refine Finset.sup'_le _ _ fun a _ =>
      (Finset.exists_max_image Finset.univ (fun a => ∑ θ : Bool, priorProb μ₀ θ * u θ a) Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)
  have hbase : (2 / 5 : ℝ) * Ufull μ₀ u + (3 / 5 : ℝ) * U0 μ₀ u ≤ agentPayoff μ₀ piSig u σ 0 := by
    let τ : AgentStrategy (Fin 4) A 0 := fun _ s a =>
      match s with
      | 0 => if a = aL then 1 else 0
      | 1 => if a = a0 then 1 else 0
      | 2 => if a = a0 then 1 else 0
      | 3 => if a = aH then 1 else 0
    have hτ : ValidStrat τ := fun _ s => by
      fin_cases s <;> refine ⟨fun a => by dsimp only [τ]; split_ifs <;> norm_num, by simp [τ]⟩
    have hval : agentPayoff μ₀ piSig u (Function.update σ 0 τ) 0 =
        (2 / 5 : ℝ) * Ufull μ₀ u + (3 / 5 : ℝ) * U0 μ₀ u := by
      unfold agentPayoff Ufull
      simp_rw [histProb_update_self, Function.update_self, histProb, one_mul, Fintype.sum_unique]
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp [Fin.sum_univ_four, piSig, piH, piL, τ, haL, haH, priorProb]
      rw [← ha0, Fintype.sum_bool]
      simp [priorProb]
      ring
    rw [← hval]
    exact heq.2 0 τ hτ
  have hstep : ∀ i : ℕ, (2 / 5 : ℝ) * Ufull μ₀ u + (3 / 5 : ℝ) * agentPayoff μ₀ piSig u σ i ≤
      agentPayoff μ₀ piSig u σ (i + 1) := by
    intro i
    let τ : AgentStrategy (Fin 4) A (i + 1) := fun h s a =>
      match s with
      | 0 => if a = aL then 1 else 0
      | 1 => if a = h (Fin.last i) then 1 else 0
      | 2 => if a = h (Fin.last i) then 1 else 0
      | 3 => if a = aH then 1 else 0
    have hτ : ValidStrat τ := fun h s => by
      fin_cases s <;> refine ⟨fun a => by dsimp only [τ]; split_ifs <;> norm_num, by simp [τ]⟩
    have hval : agentPayoff μ₀ piSig u (Function.update σ (i + 1) τ) (i + 1) =
        (2 / 5 : ℝ) * Ufull μ₀ u + (3 / 5 : ℝ) * agentPayoff μ₀ piSig u σ i := by
      unfold agentPayoff
      simp_rw [histProb_update_self, Function.update_self]
      have hmid : ∀ θ : Bool,
          (∑ h : Fin (i + 1) → A, histProb piSig σ θ (i + 1) h *
            ∑ s : Fin 4, piSig.prob θ s * ∑ a : A, τ h s a * u θ a) =
          (2 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (u θ) +
          (3 / 5 : ℝ) * ∑ h : Fin i → A, histProb piSig σ θ i h *
            ∑ s : Fin 4, piSig.prob θ s * ∑ a : A, σ i h s a * u θ a := by
        intro θ
        let e : (Fin i → A) × A ≃ (Fin (i + 1) → A) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun h => (Fin.init h, h (Fin.last i))
            left_inv := fun ⟨h, a⟩ => Prod.ext (by funext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
            right_inv := fun h => Fin.snoc_init_self h }
        have hsum_h : ∀ h : Fin (i + 1) → A,
            ∑ s : Fin 4, piSig.prob θ s * ∑ a : A, τ h s a * u θ a =
            (2 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (u θ) +
            (3 / 5 : ℝ) * u θ (h (Fin.last i)) := by
          intro h
          cases θ <;> simp [Fin.sum_univ_four, piSig, piH, piL, τ, haL, haH] <;> ring
        simp_rw [hsum_h, mul_add, Finset.sum_add_distrib]
        congr 1
        · calc ∑ h : Fin (i + 1) → A, histProb piSig σ θ (i + 1) h *
                  ((2 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (u θ))
              = (∑ h : Fin (i + 1) → A, histProb piSig σ θ (i + 1) h) *
                  ((2 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (u θ)) := by
                  rw [← Finset.sum_mul]
            _ = (2 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (u θ) := by
                  rw [histProb_sum piSig heq.1 θ (i + 1), one_mul]
        · rw [← Fintype.sum_equiv e
            (fun p => histProb piSig σ θ (i + 1) (Fin.snoc p.1 p.2) * ((3 / 5 : ℝ) * u θ p.2))
            (fun h => histProb piSig σ θ (i + 1) h * ((3 / 5 : ℝ) * u θ (h (Fin.last i))))
            (fun ⟨h, a⟩ => by simp [e, Fin.snoc_last])]
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          congr 1; ext h
          have hinit : ∀ a : A, Fin.init (Fin.snoc (α := fun _ => A) h a) = h := fun a => init_snoc_eq h a
          simp only [histProb, hinit, Fin.snoc_last]
          calc ∑ a : A, (histProb piSig σ θ i h * ∑ s : Fin 4, piSig.prob θ s * σ i h s a) * ((3 / 5 : ℝ) * u θ a)
              = (3 / 5 : ℝ) * (histProb piSig σ θ i h * ∑ a : A, ∑ s : Fin 4, piSig.prob θ s * (σ i h s a * u θ a)) := by
                  rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext a
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                  congr 1; ext s; ring
            _ = (3 / 5 : ℝ) * (histProb piSig σ θ i h * ∑ s : Fin 4, piSig.prob θ s * ∑ a : A, σ i h s a * u θ a) := by
                  rw [Finset.sum_comm]; congr 2; congr 1; ext s; rw [← Finset.mul_sum]
      simp_rw [hmid, mul_add, Finset.sum_add_distrib]
      unfold Ufull
      congr 1
      · rw [Finset.mul_sum]; congr 1; ext θ; ring
      · rw [Finset.mul_sum]; congr 1; ext θ; ring
    rw [← hval]
    exact heq.2 (i + 1) τ hτ
  intro i
  induction i with
  | zero => simp only [zero_add, pow_one]; linarith [hbase]
  | succ i ih =>
      have hs := hstep i
      have hm : (3 / 5 : ℝ) * ((1 - (3 / 5 : ℝ) ^ (i + 1)) * Ufull μ₀ u + (3 / 5 : ℝ) ^ (i + 1) * U0 μ₀ u) ≤
          (3 / 5 : ℝ) * agentPayoff μ₀ piSig u σ i :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      linarith [show (1 - (3 / 5 : ℝ) ^ (i + 2)) * Ufull μ₀ u + (3 / 5 : ℝ) ^ (i + 2) * U0 μ₀ u =
        (2 / 5 : ℝ) * Ufull μ₀ u + (3 / 5 : ℝ) * ((1 - (3 / 5 : ℝ) ^ (i + 1)) * Ufull μ₀ u + (3 / 5 : ℝ) ^ (i + 1) * U0 μ₀ u) by ring]

/-- **Main Theorem (Converse of Theorem 2 in Sato & Shimizu, JET 2026, is FALSE):**
For every interior prior `μ₀ ∈ (0, 1)`:
1. `piSig ≽_S pi'Sig` (in every finite decision problem, every equilibrium, and for every agent);
2. Both `piSig` and `pi'Sig` admit equilibria in every finite decision problem (`exists_equilibrium`);
3. No mixture `π''` of full and no information lies between `piSig` and `pi'Sig` in Blackwell order. -/
theorem sato_shimizu_converse_false {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ < 1) :
    SocialGE μ₀ piSig pi'Sig ∧
    ¬ ∃ (S : Type) (_ : Fintype S) (π'' : Signal S),
        Mixture π'' ∧ BlackwellGE piSig π'' ∧ BlackwellGE π'' pi'Sig := by
  refine ⟨?_, ?_⟩
  · intro A _ _ u σ₁ σ₂ heq₁ heq₂ i
    cases i with
    | zero => exact agent0_payoff_le μ₀ u σ₁ σ₂ heq₁ heq₂.1
    | succ j =>
        calc agentPayoff μ₀ pi'Sig u σ₂ (j + 1)
            ≤ obsSignalMax μ₀ pi'Sig u (j + 2) := agentPayoff_le_obsSignalMax h0 h1 pi'Sig u heq₂.1 (j + 1)
          _ ≤ (1 - (3 / 5 : ℝ) ^ (j + 2)) * Ufull μ₀ u + (3 / 5 : ℝ) ^ (j + 2) * U0 μ₀ u :=
              obsSignalMax_pi'_le h0 h1 u (j + 2) (by omega)
          _ ≤ agentPayoff μ₀ piSig u σ₁ (j + 1) :=
              agentPayoff_pi_ge_bound h0 h1 u σ₁ heq₁ (j + 1)
  · rintro ⟨S, _, π'', hmix, hb1, hb2⟩
    exact no_mixture_between π'' hmix hb1 hb2

end SatoShimizuFull

#print axioms SatoShimizuFull.no_mixture_between
#print axioms SatoShimizuFull.exists_equilibrium
#print axioms SatoShimizuFull.sato_shimizu_converse_false
