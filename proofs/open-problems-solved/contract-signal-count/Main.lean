/-
How many signals does an optimal mechanism with a menu of explicit contracts need?
(Castiglioni and Chen, arXiv 2407.05459v1, Program (EXP-menu).)

Answer checked here: the number of states, when there are at least two actions and two
outcomes (and one signal when there is only one action or only one outcome).
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open Finset

noncomputable section

namespace ContractSignals

/-! ## The model (Section 2 of the paper) -/

/-- An instance: prior `μ` over states `Θ`, for each state and action a distribution
`F θ a` over outcomes `Ω`, action costs `c`, rewards `r`, and the opt-out action `a0`. -/
structure Instance (Θ A Ω : Type) [Fintype Θ] [Fintype Ω] where
  μ : Θ → ℝ
  F : Θ → A → Ω → ℝ
  c : A → ℝ
  r : Ω → ℝ
  a0 : A
  μ_nonneg : ∀ θ, 0 ≤ μ θ
  μ_sum : ∑ θ, μ θ = 1
  F_nonneg : ∀ θ a ω, 0 ≤ F θ a ω
  F_sum : ∀ θ a, ∑ ω, F θ a ω = 1
  c_mem : ∀ a, 0 ≤ c a ∧ c a ≤ 1
  c_a0 : c a0 = 0
  r_mem : ∀ ω, 0 ≤ r ω ∧ r ω ≤ 1

variable {Θ A Ω S : Type} [Fintype Θ] [Fintype Ω] [Fintype S]

/-- A mechanism with a menu of explicit contracts: signalling probabilities `π θ s`,
one contract `p s` per signal (it does not depend on the state), and the action `a s`
the agent takes after signal `s`. -/
structure Mech (Θ A Ω S : Type) where
  π : Θ → S → ℝ
  p : S → Ω → ℝ
  a : S → A

/-- The constraints of (EXP-menu): `π θ ·` is a probability distribution, payments are
non-negative, and after each signal the action `a s` is a best response of the agent
(both sides multiplied by the probability of the signal). -/
structure Feasible (I : Instance Θ A Ω) (M : Mech Θ A Ω S) : Prop where
  π_nonneg : ∀ θ s, 0 ≤ M.π θ s
  π_sum : ∀ θ, ∑ s, M.π θ s = 1
  p_nonneg : ∀ s ω, 0 ≤ M.p s ω
  ic : ∀ s i,
    ∑ θ, I.μ θ * M.π θ s * ((∑ ω, I.F θ i ω * M.p s ω) - I.c i) ≤
    ∑ θ, I.μ θ * M.π θ s * ((∑ ω, I.F θ (M.a s) ω * M.p s ω) - I.c (M.a s))

/-- The principal's expected utility. -/
def value (I : Instance Θ A Ω) (M : Mech Θ A Ω S) : ℝ :=
  ∑ θ, I.μ θ * ∑ s, M.π θ s * ∑ ω, I.F θ (M.a s) ω * (I.r ω - M.p s ω)

/-- The signals that are ever sent. -/
def used (M : Mech Θ A Ω S) : Finset S := by
  classical exact univ.filter fun s => ∃ θ, M.π θ s ≠ 0

lemma mem_used (M : Mech Θ A Ω S) (s : S) : s ∈ used M ↔ ∃ θ, M.π θ s ≠ 0 := by
  classical simp [used]

/-- The part of the principal's utility that comes from signal `s`. -/
def sigValue (I : Instance Θ A Ω) (M : Mech Θ A Ω S) (s : S) : ℝ :=
  ∑ θ, I.μ θ * M.π θ s * ∑ ω, I.F θ (M.a s) ω * (I.r ω - M.p s ω)

lemma value_eq_sum (I : Instance Θ A Ω) (M : Mech Θ A Ω S) :
    value I M = ∑ s, sigValue I M s := by
  unfold value sigValue
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-! ## Upper bound: as many signals as states always suffice -/

/-- Carathéodory step: non-negative weights on non-negative vectors of `ℝ^Θ` can be moved,
keeping the weighted sum and not lowering a linear objective, to at most `|Θ|` of them. -/
lemma few_weights (v : S → Θ → ℝ) (hv : ∀ s θ, 0 ≤ v s θ) (V : S → ℝ)
    (hV : ∀ s, (∀ θ, v s θ = 0) → V s = 0) (lam : S → ℝ) (hlam : ∀ s, 0 ≤ lam s) :
    ∃ lam' : S → ℝ, (∀ s, 0 ≤ lam' s) ∧ (∀ θ, ∑ s, lam' s * v s θ = ∑ s, lam s * v s θ) ∧
      (∑ s, lam s * V s ≤ ∑ s, lam' s * V s) ∧
      (univ.filter fun s => lam' s ≠ 0).card ≤ Fintype.card Θ := by
  classical
  induction hn : (univ.filter fun s => lam s ≠ 0).card using Nat.strong_induction_on
    generalizing lam with
  | _ n ih =>
    set T := univ.filter fun s => lam s ≠ 0 with hT
    by_cases hsmall : T.card ≤ Fintype.card Θ
    · exact ⟨lam, hlam, fun _ => rfl, le_rfl, hsmall⟩
    have hdep : ¬ LinearIndependent ℝ (fun s : T => v s.1) := by
      intro h
      have := h.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
      exact hsmall this
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
    -- extend the dependence by zero
    let z : S → ℝ := fun s => if h : s ∈ T then g ⟨s, h⟩ else 0
    have hzT : ∀ s, s ∉ T → z s = 0 := fun s h => dif_neg h
    have hsum : ∀ f : S → ℝ, ∑ s, z s * f s = ∑ s : T, g s * f s.1 := by
      intro f
      rw [← sum_subset (subset_univ T) (fun s _ h => by rw [hzT s h, zero_mul])]
      rw [← sum_coe_sort T fun s => z s * f s]
      refine sum_congr rfl fun s _ => ?_
      simp [z, s.2]
    have hzv : ∀ θ, ∑ s, z s * v s θ = 0 := by
      intro θ
      rw [hsum fun s => v s θ]
      have := congrFun hg θ
      simpa [Finset.sum_apply] using this
    have hzne : z i.1 ≠ 0 := by simpa [z, i.2] using hi
    -- choose the sign: the objective does not fall and some coefficient is negative
    have key : ∃ w : S → ℝ, (∀ θ, ∑ s, w s * v s θ = 0) ∧ (∀ s, s ∉ T → w s = 0) ∧
        0 ≤ ∑ s, w s * V s ∧ ∃ s, w s < 0 := by
      have neg_case : (∑ s, z s * V s ≤ 0) → (∃ s, 0 < z s) →
          ∃ w : S → ℝ, (∀ θ, ∑ s, w s * v s θ = 0) ∧ (∀ s, s ∉ T → w s = 0) ∧
            0 ≤ ∑ s, w s * V s ∧ ∃ s, w s < 0 := by
        intro h1 ⟨s, hs⟩
        refine ⟨fun s => -z s, fun θ => ?_, fun s h => by simp [hzT s h], ?_, s, by simpa⟩
        · simp only [neg_mul, sum_neg_distrib, hzv θ, neg_zero]
        · simp only [neg_mul, sum_neg_distrib]; linarith
      have flat : (∀ s, 0 ≤ z s) → ∑ s, z s * V s = 0 := by
        intro h
        refine sum_eq_zero fun s _ => ?_
        rcases (h s).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        have : ∀ θ, v s θ = 0 := by
          intro θ
          have h2 := (sum_eq_zero_iff_of_nonneg
            fun t _ => mul_nonneg (h t) (hv t θ)).1 (hzv θ) s (mem_univ s)
          exact (mul_eq_zero.1 h2).resolve_left h0.ne'
        rw [hV s this, mul_zero]
      by_cases hneg : ∃ s, z s < 0
      · by_cases hobj : 0 ≤ ∑ s, z s * V s
        · exact ⟨z, hzv, hzT, hobj, hneg⟩
        · refine neg_case (le_of_lt (not_le.1 hobj)) ?_
          by_contra hpos
          push Not at hpos
          have h0 : ∑ s, (-z s) * V s = 0 := by
            refine sum_eq_zero fun s _ => ?_
            rcases (hpos s).eq_or_lt with h0 | h0
            · rw [h0, neg_zero, zero_mul]
            have : ∀ θ, v s θ = 0 := by
              intro θ
              have h1 : ∑ t, (-z t) * v t θ = 0 := by
                simp only [neg_mul, sum_neg_distrib, hzv θ, neg_zero]
              have h2 := (sum_eq_zero_iff_of_nonneg fun t _ =>
                mul_nonneg (neg_nonneg.2 (hpos t)) (hv t θ)).1 h1 s (mem_univ s)
              exact (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 h0.ne)
            rw [hV s this, mul_zero]
          simp only [neg_mul, sum_neg_distrib, neg_eq_zero] at h0
          exact hobj h0.symm.le
      · push Not at hneg
        refine neg_case (flat hneg).le ⟨i.1, lt_of_le_of_ne (hneg _) hzne.symm⟩
    obtain ⟨w, hwv, hwT, hwV, s1, hs1⟩ := key
    -- move along `w` until a first weight reaches zero
    let N := univ.filter fun s => w s < 0
    have hN : N.Nonempty := ⟨s1, by simp [N, hs1]⟩
    obtain ⟨k, hk, hmin⟩ := N.exists_min_image (fun s => lam s / (-w s)) hN
    have hwk : w k < 0 := (mem_filter.1 hk).2
    set t := lam k / (-w k) with ht
    have ht0 : 0 ≤ t := div_nonneg (hlam k) (by linarith)
    let lam2 : S → ℝ := fun s => lam s + t * w s
    have h2nn : ∀ s, 0 ≤ lam2 s := by
      intro s
      by_cases hs : w s < 0
      · have h := hmin s (by simp [N, hs])
        rw [le_div_iff₀ (by linarith : (0:ℝ) < -w s)] at h
        simp only [lam2]; linarith
      · exact add_nonneg (hlam s) (mul_nonneg ht0 (not_lt.1 hs))
    have h2v : ∀ θ, ∑ s, lam2 s * v s θ = ∑ s, lam s * v s θ := by
      intro θ
      simp only [lam2, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hwv θ, mul_zero, add_zero]
    have h2V : ∑ s, lam s * V s ≤ ∑ s, lam2 s * V s := by
      simp only [lam2, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      exact le_add_of_nonneg_right (mul_nonneg ht0 hwV)
    have hk0 : lam2 k = 0 := by
      have : w k ≠ 0 := hwk.ne
      simp only [lam2, ht]; field_simp; ring
    have hkT : k ∈ T := by
      by_contra h
      exact hwk.ne (hwT k h)
    have hlt : (univ.filter fun s => lam2 s ≠ 0).card < n := by
      rw [← hn]
      refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨k, hkT, by simp [hk0]⟩)
      intro s hs
      by_contra h
      have h1 : lam s = 0 := by simpa [hT] using h
      exact (mem_filter.1 hs).2 (by simp [lam2, h1, hwT s h])
    obtain ⟨l, l1, l2, l3, l4⟩ := ih _ hlt lam2 h2nn rfl
    exact ⟨l, l1, fun θ => (l2 θ).trans (h2v θ), h2V.trans l3, l4⟩

/-- **Upper bound.** For every instance and every feasible mechanism (with any finite set of
signals) there is a feasible mechanism with the same contracts and actions, at least the
same value, and at most as many signals as there are states. -/
theorem states_suffice (I : Instance Θ A Ω) (M : Mech Θ A Ω S) (h : Feasible I M) :
    ∃ M' : Mech Θ A Ω S, Feasible I M' ∧ M'.p = M.p ∧ M'.a = M.a ∧
      value I M ≤ value I M' ∧ (used M').card ≤ Fintype.card Θ := by
  classical
  let v : S → Θ → ℝ := fun s θ => I.μ θ * M.π θ s
  have hv : ∀ s θ, 0 ≤ v s θ := fun s θ => mul_nonneg (I.μ_nonneg θ) (h.π_nonneg θ s)
  have hV : ∀ s, (∀ θ, v s θ = 0) → sigValue I M s = 0 := fun s hs =>
    sum_eq_zero fun θ _ => by
      have : I.μ θ * M.π θ s = 0 := hs θ
      rw [this, zero_mul]
  obtain ⟨lam, hl0, hlv, hlV, hcard⟩ :=
    few_weights v hv (sigValue I M) hV (fun _ => 1) (fun _ => zero_le_one)
  have hμ : ∀ θ, ∑ s, lam s * v s θ = I.μ θ := by
    intro θ
    rw [hlv θ]
    simp only [one_mul, v, ← mul_sum, h.π_sum θ, mul_one]
  -- a signal that is still sent
  have hs0 : ∃ s0, lam s0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : ∀ θ, I.μ θ = 0 := fun θ => by
      rw [← hμ θ]; exact sum_eq_zero fun s _ => by rw [hc s, zero_mul]
    have := I.μ_sum
    rw [sum_eq_zero fun θ _ => h0 θ] at this
    exact zero_ne_one this
  obtain ⟨s0, hs0⟩ := hs0
  let π' : Θ → S → ℝ := fun θ s =>
    if I.μ θ = 0 then (if s = s0 then 1 else 0) else lam s * v s θ / I.μ θ
  have hw : ∀ θ s, I.μ θ * π' θ s = lam s * (I.μ θ * M.π θ s) := by
    intro θ s
    by_cases h0 : I.μ θ = 0
    · simp [h0]
    · simp only [π', if_neg h0, v]; field_simp
  refine ⟨⟨π', M.p, M.a⟩, ⟨?_, ?_, h.p_nonneg, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro θ s
    simp only [π']
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hl0 s) (hv s θ)) (I.μ_nonneg θ)
  · intro θ
    by_cases h0 : I.μ θ = 0
    · simp [π', h0]
    · simp only [π', if_neg h0]
      rw [← sum_div, hμ θ, div_self h0]
  · intro s i
    have e : ∀ X : Θ → ℝ, ∑ θ, I.μ θ * π' θ s * X θ = lam s * ∑ θ, I.μ θ * M.π θ s * X θ := by
      intro X
      rw [mul_sum]
      exact sum_congr rfl fun θ _ => by rw [hw]; ring
    change ∑ θ, I.μ θ * π' θ s * _ ≤ ∑ θ, I.μ θ * π' θ s * _
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (h.ic s i) (hl0 s)
  · have e : ∀ s, sigValue I ⟨π', M.p, M.a⟩ s = lam s * sigValue I M s := by
      intro s
      unfold sigValue
      rw [mul_sum]
      exact sum_congr rfl fun θ _ => by
        change I.μ θ * π' θ s * _ = _
        rw [hw]; ring
    rw [value_eq_sum, value_eq_sum, sum_congr rfl fun s _ => e s]
    simpa only [one_mul] using hlV
  · refine le_trans (card_le_card fun s hs => ?_) hcard
    obtain ⟨θ, hθ⟩ := (mem_used _ s).1 hs
    refine mem_filter.2 ⟨mem_univ _, fun h0 => hθ ?_⟩
    change π' θ s = 0
    simp only [π']
    split_ifs with h1 h2
    · exact absurd (h2 ▸ h0) hs0
    · rfl
    · rw [h0, zero_mul, zero_div]

/-! ## Lower bound: an instance that needs one signal per state -/

/-- `t` of state `k`: distinct numbers in `[1/4, 1/2)`. -/
def t (d : ℕ) (k : Fin d) : ℝ := 1 / 4 + (k : ℝ) / (4 * d)

lemma t_mem (d : ℕ) (k : Fin d) : 1 / 4 ≤ t d k ∧ t d k ≤ 1 / 2 := by
  have hd : (0:ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt k.2)
  have hk : (k:ℝ) ≤ d := by exact_mod_cast k.2.le
  have h1 : (k:ℝ) / (4 * d) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : (0:ℝ) ≤ (k:ℝ) / (4 * d) := by positivity
  unfold t
  constructor <;> linarith

lemma t_inj (d : ℕ) : Function.Injective (t d) := by
  intro a b h
  have hd : (0:ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt a.2)
  unfold t at h
  have h2 : (a:ℝ) / (4 * d) = (b:ℝ) / (4 * d) := by linarith
  have h3 : (a:ℝ) = b := by
    field_simp at h2
    exact h2
  exact Fin.ext (by exact_mod_cast h3)

/-- Probability of outcome 0 under action `i` in state `k`: action 0 (opt-out) gives
`t - 1/4`, every other action gives `2t - 1/4`. -/
def q (d n : ℕ) (k : Fin d) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then t d k - 1 / 4 else 2 * t d k - 1 / 4

lemma q_mem (d n : ℕ) (k : Fin d) (i : Fin (n + 2)) : 0 ≤ q d n k i ∧ q d n k i ≤ 1 := by
  have := t_mem d k
  unfold q
  split_ifs <;> constructor <;> linarith [this.1, this.2]

/-- The instance with `d` states, `n + 2` actions, `m + 2` outcomes and prior `μ`.
Cost of the opt-out is 0, of every other action `1/16`; the reward is 1 on outcome 0. -/
def hard (d n m : ℕ) (μ : Fin d → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1) :
    Instance (Fin d) (Fin (n + 2)) (Fin (m + 2)) where
  μ := μ
  F k i := Fin.cons (q d n k i) (Fin.cons (1 - q d n k i) fun _ => 0)
  c i := if i = 0 then 0 else 1 / 16
  r := Fin.cons 1 fun _ => 0
  a0 := 0
  μ_nonneg := hμ
  μ_sum := hμ1
  F_nonneg k i ω := by
    have := q_mem d n k i
    refine Fin.cases ?_ (fun j => ?_) ω
    · simpa using this.1
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa using this.2
      · simp
  F_sum k i := by simp [Fin.sum_univ_succ]
  c_mem i := by split_ifs <;> norm_num
  c_a0 := by simp
  r_mem ω := by
    refine Fin.cases ?_ (fun j => ?_) ω <;> simp

/-- The principal's utility in state `k` when the state is revealed. -/
def best (d : ℕ) (k : Fin d) : ℝ := 2 * t d k - 3 / 8 + 1 / (64 * t d k)

section
variable (d n m : ℕ) (μ : Fin d → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1)

lemma exp_pay (k : Fin d) (i : Fin (n + 2)) (p : Fin (m + 2) → ℝ) :
    ∑ ω, (hard d n m μ hμ hμ1).F k i ω * p ω = q d n k i * p 0 + (1 - q d n k i) * p 1 := by
  simp [hard, Fin.sum_univ_succ]

lemma exp_gain (k : Fin d) (i : Fin (n + 2)) (p : Fin (m + 2) → ℝ) :
    ∑ ω, (hard d n m μ hμ hμ1).F k i ω * ((hard d n m μ hμ hμ1).r ω - p ω)
      = q d n k i - (q d n k i * p 0 + (1 - q d n k i) * p 1) := by
  simp [hard, Fin.sum_univ_succ]; ring

/-- Each signal brings at most what full revelation would bring for the probability mass it
carries; if it brings that much, it carries mass on one state only. -/
lemma signal_bound {S : Type} [Fintype S] (M : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S)
    (h : Feasible (hard d n m μ hμ hμ1) M) (s : S) :
    sigValue (hard d n m μ hμ hμ1) M s ≤ ∑ k, μ k * M.π k s * best d k ∧
    ((∑ k, μ k * M.π k s * best d k) ≤ sigValue (hard d n m μ hμ hμ1) M s →
      ∀ k l, 0 < μ k * M.π k s → 0 < μ l * M.π l s → k = l) := by
  set w : Fin d → ℝ := fun k => μ k * M.π k s with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (hμ k) (h.π_nonneg k s)
  have hsv : sigValue (hard d n m μ hμ hμ1) M s =
      ∑ k, w k * (q d n k (M.a s) - (q d n k (M.a s) * M.p s 0
        + (1 - q d n k (M.a s)) * M.p s 1)) := by
    unfold sigValue
    exact sum_congr rfl fun k _ => by rw [exp_gain]; rfl
  have hp0 := h.p_nonneg s 0
  have hp1 := h.p_nonneg s 1
  have htpos : ∀ k, 0 < t d k := fun k => by linarith [(t_mem d k).1]
  change sigValue _ M s ≤ ∑ k, w k * best d k ∧ ((∑ k, w k * best d k) ≤ sigValue _ M s →
      ∀ k l, 0 < w k → 0 < w l → k = l)
  rw [hsv]
  by_cases ha : M.a s = 0
  · -- the opt-out is taken
    have hterm : ∀ k, w k * (q d n k (M.a s) - (q d n k (M.a s) * M.p s 0
        + (1 - q d n k (M.a s)) * M.p s 1)) ≤ w k * (t d k - 1 / 4) := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
      have hq := q_mem d n k (M.a s)
      have : q d n k (M.a s) = t d k - 1 / 4 := by simp [q, ha]
      rw [this] at hq ⊢
      have := mul_nonneg hq.1 hp0
      have := mul_nonneg (sub_nonneg.2 hq.2) hp1
      linarith
    have hgap : ∀ k, t d k - 1 / 4 < best d k := by
      intro k
      have h1 := (t_mem d k).1
      have : 0 < 1 / (64 * t d k) := by have := htpos k; positivity
      unfold best
      linarith
    have hle : ∀ k, w k * (t d k - 1 / 4) ≤ w k * best d k := fun k =>
      mul_le_mul_of_nonneg_left (hgap k).le (hw0 k)
    refine ⟨sum_le_sum fun k _ => (hterm k).trans (hle k), fun hge k l hk _ => ?_⟩
    have hstrict : ∑ k, w k * (t d k - 1 / 4) < ∑ k, w k * best d k :=
      sum_lt_sum (fun k _ => hle k)
        ⟨k, mem_univ _, mul_lt_mul_of_pos_left (hgap k) hk⟩
    have := sum_le_sum (s := univ) fun k (_ : k ∈ univ) => hterm k
    linarith
  · -- another action is taken
    have hq : ∀ k, q d n k (M.a s) = 2 * t d k - 1 / 4 := fun k => by simp [q, ha]
    set W := ∑ k, w k with hW
    set T := ∑ k, w k * t d k with hT
    set U := ∑ k, w k / t d k with hU
    have hW0 : 0 ≤ W := sum_nonneg fun k _ => hw0 k
    have hic := h.ic s 0
    have hdiff : ∑ k, w k * ((∑ ω, (hard d n m μ hμ hμ1).F k (M.a s) ω * M.p s ω)
          - (hard d n m μ hμ hμ1).c (M.a s))
        - ∑ k, w k * ((∑ ω, (hard d n m μ hμ hμ1).F k 0 ω * M.p s ω)
          - (hard d n m μ hμ hμ1).c 0) = (M.p s 0 - M.p s 1) * T - W / 16 := by
      rw [← sum_sub_distrib, hT, hW, mul_sum, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [exp_pay, exp_pay, hq]
      have h0 : q d n k 0 = t d k - 1 / 4 := by simp [q]
      have c1 : (hard d n m μ hμ hμ1).c (M.a s) = 1 / 16 := by simp [hard, ha]
      have c0 : (hard d n m μ hμ hμ1).c 0 = 0 := by simp [hard]
      rw [h0, c1, c0]; ring
    have hIC : W / 16 ≤ (M.p s 0 - M.p s 1) * T := by
      have h1 : ∑ k, w k * ((∑ ω, (hard d n m μ hμ hμ1).F k 0 ω * M.p s ω)
            - (hard d n m μ hμ hμ1).c 0)
          ≤ ∑ k, w k * ((∑ ω, (hard d n m μ hμ hμ1).F k (M.a s) ω * M.p s ω)
            - (hard d n m μ hμ hμ1).c (M.a s)) := hic
      linarith
    have hG : ∑ k, w k * (q d n k (M.a s) - (q d n k (M.a s) * M.p s 0
          + (1 - q d n k (M.a s)) * M.p s 1))
        = (2 * T - W / 4) * (1 - (M.p s 0 - M.p s 1)) - W * M.p s 1 := by
      have : ∀ k, w k * (q d n k (M.a s) - (q d n k (M.a s) * M.p s 0
          + (1 - q d n k (M.a s)) * M.p s 1))
          = (w k * t d k * 2 - w k / 4) * (1 - (M.p s 0 - M.p s 1)) - w k * M.p s 1 := by
        intro k; rw [hq]; ring
      rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← sum_mul, ← sum_mul,
        sum_sub_distrib, ← sum_mul, ← sum_div, ← hT, ← hW]
      ring
    have hB : ∑ k, w k * best d k = 2 * T - 3 * W / 8 + U / 64 := by
      have : ∀ k, w k * best d k = w k * t d k * 2 - w k * (3 / 8) + w k / t d k / 64 := by
        intro k
        have := (htpos k).ne'
        unfold best; field_simp <;> ring
      rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← sum_mul, ← sum_div, ← hT, ← hW, ← hU]
      ring
    rw [hG, hB]
    by_cases hWz : W = 0
    · have hz : ∀ k, w k = 0 := fun k =>
        (sum_eq_zero_iff_of_nonneg fun k _ => hw0 k).1 hWz k (mem_univ k)
      have hTz : T = 0 := sum_eq_zero fun k _ => by rw [hz k, zero_mul]
      have hUz : U = 0 := sum_eq_zero fun k _ => by rw [hz k, zero_div]
      refine ⟨by rw [hWz, hTz, hUz]; norm_num, fun _ k l hk _ => ?_⟩
      rw [hz k] at hk
      exact absurd hk (lt_irrefl _)
    have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hWz)
    have hTW : W / 4 ≤ T := by
      rw [hW, hT, sum_div]
      refine sum_le_sum fun k _ => ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (t_mem d k).1 (hw0 k)
    have hTpos : 0 < T := by linarith
    have hY : 0 ≤ 2 * T - W / 4 := by linarith
    have hpd : W / (16 * T) ≤ M.p s 0 - M.p s 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hbound : (2 * T - W / 4) * (1 - (M.p s 0 - M.p s 1)) - W * M.p s 1
        ≤ 2 * T - 3 * W / 8 + W ^ 2 / (64 * T) := by
      have h1 : (2 * T - W / 4) * (1 - (M.p s 0 - M.p s 1))
          ≤ (2 * T - W / 4) * (1 - W / (16 * T)) :=
        mul_le_mul_of_nonneg_left (by linarith) hY
      have h2 : (2 * T - W / 4) * (1 - W / (16 * T)) = 2 * T - 3 * W / 8 + W ^ 2 / (64 * T) := by
        field_simp; ring
      have := mul_nonneg hW0 hp1
      linarith
    -- the gap is a sum of squares
    set c := T / W with hc
    have hcpos : 0 < c := div_pos hTpos hWpos
    have hsos : ∑ k, w k * (t d k - c) ^ 2 / (t d k * c ^ 2) = U - W ^ 2 / T := by
      have : ∀ k, w k * (t d k - c) ^ 2 / (t d k * c ^ 2)
          = w k * t d k / c ^ 2 - w k * (2 / c) + w k / t d k := by
        intro k
        have := (htpos k).ne'
        have := hcpos.ne'
        field_simp; ring
      rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_sub_distrib, ← sum_div,
        ← sum_mul, ← hT, ← hW, ← hU, hc]
      have := hTpos.ne'
      field_simp; ring
    have hterm0 : ∀ k, 0 ≤ w k * (t d k - c) ^ 2 / (t d k * c ^ 2) := fun k => by
      have := htpos k
      have := hw0 k
      positivity
    have hge0 : 0 ≤ U - W ^ 2 / T := hsos ▸ sum_nonneg fun k _ => hterm0 k
    have e64 : W ^ 2 / (64 * T) = W ^ 2 / T / 64 := by
      rw [div_div, mul_comm T]
    refine ⟨by linarith, fun hge k l hk hl => ?_⟩
    have hz : ∑ k, w k * (t d k - c) ^ 2 / (t d k * c ^ 2) = 0 := by
      rw [hsos]; linarith
    have hat : ∀ k, 0 < w k → t d k = c := by
      intro k hk
      have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => hterm0 k).1 hz k (mem_univ k)
      rcases div_eq_zero_iff.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hk.ne'
        · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
      · exact absurd h2 (mul_pos (htpos k) (pow_pos hcpos 2)).ne'
    exact t_inj d ((hat k hk).trans (hat l hl).symm)

/-- Full revelation: one signal per state, the cheapest contract that makes action 1 a best
response. -/
def reveal : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) (Fin d) where
  π k s := if k = s then 1 else 0
  p s := Fin.cons (1 / (16 * t d s)) fun _ => 0
  a _ := 1

lemma reveal_feasible : Feasible (hard d n m μ hμ hμ1) (reveal d n m) := by
  have htpos : ∀ k, 0 < t d k := fun k => by linarith [(t_mem d k).1]
  refine ⟨fun k s => ?_, fun k => ?_, fun s ω => ?_, fun s i => ?_⟩
  · simp only [reveal]; split_ifs <;> norm_num
  · simp [reveal]
  · have := htpos s
    refine Fin.cases ?_ (fun j => ?_) ω
    · simp only [reveal, Fin.cons_zero]; positivity
    · simp [reveal]
  · have e : ∀ X : Fin d → ℝ, ∑ k, (hard d n m μ hμ hμ1).μ k * (reveal d n m).π k s * X k
        = μ s * X s := by
      intro X
      rw [sum_eq_single s]
      · simp [hard, reveal]
      · intro k _ hk; simp [reveal, hk]
      · simp
    rw [e, e]
    refine mul_le_mul_of_nonneg_left ?_ (hμ s)
    have h1 : (1 : Fin (n + 2)) ≠ 0 := one_ne_zero
    have ha : (reveal d n m).a s = 1 := rfl
    have hp1 : (reveal d n m).p s 1 = 0 := rfl
    have hp0 : (reveal d n m).p s 0 = 1 / (16 * t d s) := rfl
    rw [exp_pay, exp_pay, ha, hp0, hp1]
    have c1 : (hard d n m μ hμ hμ1).c 1 = 1 / 16 := by simp [hard]
    have hts := (htpos s).ne'
    by_cases hi : i = 0
    · have c0 : (hard d n m μ hμ hμ1).c i = 0 := by simp [hard, hi]
      have q0 : q d n s i = t d s - 1 / 4 := by simp [q, hi]
      have q1 : q d n s 1 = 2 * t d s - 1 / 4 := by simp [q]
      rw [c0, c1, q0, q1]
      apply le_of_eq
      field_simp; ring
    · have ci : (hard d n m μ hμ hμ1).c i = 1 / 16 := by simp [hard, hi]
      have qi : q d n s i = q d n s 1 := by simp [q, hi]
      rw [ci, c1, qi]

lemma reveal_value :
    value (hard d n m μ hμ hμ1) (reveal d n m) = ∑ k, μ k * best d k := by
  unfold value
  refine sum_congr rfl fun k _ => ?_
  change μ k * _ = _
  congr 1
  rw [sum_eq_single k]
  · have htpos : 0 < t d k := by linarith [(t_mem d k).1]
    have hts := htpos.ne'
    have q1 : q d n k 1 = 2 * t d k - 1 / 4 := by simp [q]
    have ha : (reveal d n m).a k = 1 := rfl
    have hp1 : (reveal d n m).p k 1 = 0 := rfl
    have hp0 : (reveal d n m).p k 0 = 1 / (16 * t d k) := rfl
    have hpi : (reveal d n m).π k k = 1 := by simp [reveal]
    rw [exp_gain, ha, hp0, hp1, hpi, q1]
    unfold best
    field_simp; ring
  · intro s _ hs; simp [reveal, Ne.symm hs]
  · simp

/-- **Lower bound.** In the instance `hard` (any full-support prior) full revelation, with
`d` signals, is feasible; no feasible mechanism with any finite set of signals does better; and
a feasible mechanism that does as well sends at least `d` different signals. -/
theorem needs_all_states (hfull : ∀ k, 0 < μ k) :
    Feasible (hard d n m μ hμ hμ1) (reveal d n m) ∧
    ∀ (S : Type) [Fintype S] (M : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S),
      Feasible (hard d n m μ hμ hμ1) M →
        value (hard d n m μ hμ hμ1) M ≤ value (hard d n m μ hμ hμ1) (reveal d n m) ∧
        (value (hard d n m μ hμ hμ1) (reveal d n m) ≤ value (hard d n m μ hμ hμ1) M →
          d ≤ (used M).card) := by
  refine ⟨reveal_feasible d n m μ hμ hμ1, fun S _ M h => ?_⟩
  classical
  have htot : ∑ s, ∑ k, μ k * M.π k s * best d k = ∑ k, μ k * best d k := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, ← mul_sum, h.π_sum k, mul_one]
  have hb := fun s => signal_bound d n m μ hμ hμ1 M h s
  rw [reveal_value, value_eq_sum, ← htot]
  refine ⟨sum_le_sum fun s _ => (hb s).1, fun hge => ?_⟩
  have heq : ∀ s, (∑ k, μ k * M.π k s * best d k) ≤ sigValue (hard d n m μ hμ hμ1) M s := by
    intro s
    by_contra hc
    have : ∑ s, sigValue (hard d n m μ hμ hμ1) M s < ∑ s, ∑ k, μ k * M.π k s * best d k :=
      sum_lt_sum (fun s _ => (hb s).1) ⟨s, mem_univ _, not_le.1 hc⟩
    linarith
  have hex : ∀ k, ∃ s, 0 < M.π k s := by
    intro k
    by_contra hc
    push Not at hc
    have : ∑ s, M.π k s ≤ 0 := sum_nonpos fun s _ => hc s
    rw [h.π_sum k] at this
    linarith
  choose f hf using hex
  have hinj : Function.Injective f := fun k l hkl =>
    (hb (f k)).2 (heq _) k l (mul_pos (hfull k) (hf k)) (mul_pos (hfull l) (hkl ▸ hf l))
  have : (univ.image f).card ≤ (used M).card := card_le_card fun s hs => by
    obtain ⟨k, _, rfl⟩ := mem_image.1 hs
    exact (mem_used M _).2 ⟨k, (hf k).ne'⟩
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this

end

/-! ## One action or one outcome: one signal suffices -/

/-- If there is only one action, or only one outcome, the mechanism that says nothing and
pays nothing is optimal. -/
theorem one_signal_suffices (I : Instance Θ A Ω)
    (hdeg : (∀ a : A, a = I.a0) ∨ (∀ ω ω' : Ω, ω = ω')) :
    let M0 : Mech Θ A Ω Unit := ⟨fun _ _ => 1, fun _ _ => 0, fun _ => I.a0⟩
    Feasible I M0 ∧ ∀ (S : Type) [Fintype S] (M : Mech Θ A Ω S), Feasible I M →
      value I M ≤ value I M0 := by
  intro M0
  refine ⟨⟨fun _ _ => zero_le_one, fun _ => by simp [M0], fun _ _ => le_rfl, fun _ i => ?_⟩,
    fun S _ M h => ?_⟩
  · refine sum_le_sum fun θ _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (I.μ_nonneg θ) zero_le_one)
    simp only [M0, mul_zero, sum_const_zero, zero_sub, I.c_a0, neg_zero]
    linarith [(I.c_mem i).1]
  · have hrow : ∀ θ a, ∑ ω, I.F θ a ω * I.r ω = ∑ ω, I.F θ I.a0 ω * I.r ω := by
      intro θ a
      rcases hdeg with h1 | h1
      · rw [h1 a]
      · have : ∀ b ω, I.F θ b ω = 1 := by
          intro b ω
          rw [← I.F_sum θ b]
          refine (sum_eq_single ω (fun x _ hx => absurd (h1 x ω) hx) (by simp)).symm
        simp only [this]
    unfold value
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (I.μ_nonneg θ)
    simp only [M0, sub_zero, one_mul, Fintype.sum_unique]
    calc ∑ s, M.π θ s * ∑ ω, I.F θ (M.a s) ω * (I.r ω - M.p s ω)
        ≤ ∑ s, M.π θ s * ∑ ω, I.F θ I.a0 ω * I.r ω := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (h.π_nonneg θ s)
          rw [← hrow θ (M.a s)]
          exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (sub_le_self _ (h.p_nonneg s ω)) (I.F_nonneg _ _ _)
      _ = _ := by rw [← sum_mul, h.π_sum θ, one_mul]

/-! ## The answer in one statement -/

/-- **The number of signals is the number of states.** Take `d ≥ 1` states, at least two
actions (`n + 2`) and at least two outcomes (`m + 2`).
(1) In every such instance, every feasible mechanism with any finite set of signals is matched
or beaten by one that sends at most `d` different signals.
(2) There is such an instance with an optimal mechanism, in which every optimal mechanism
sends at least `d` different signals. -/
theorem signal_count (d n m : ℕ) (hd : 0 < d) :
    (∀ (I : Instance (Fin d) (Fin (n + 2)) (Fin (m + 2))) (S : Type) [Fintype S]
        (M : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S), Feasible I M →
      ∃ M' : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S,
        Feasible I M' ∧ value I M ≤ value I M' ∧ (used M').card ≤ d) ∧
    (∃ I : Instance (Fin d) (Fin (n + 2)) (Fin (m + 2)),
      (∃ (M : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) (Fin d)), Feasible I M ∧
        ∀ (S : Type) [Fintype S] (M' : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S),
          Feasible I M' → value I M' ≤ value I M) ∧
      ∀ (S : Type) [Fintype S] (M : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) S), Feasible I M →
        (∀ M' : Mech (Fin d) (Fin (n + 2)) (Fin (m + 2)) (Fin d), Feasible I M' →
          value I M' ≤ value I M) →
        d ≤ (used M).card) := by
  refine ⟨fun I S _ M h => ?_, ?_⟩
  · obtain ⟨M', h1, _, _, h2, h3⟩ := states_suffice I M h
    exact ⟨M', h1, h2, by simpa using h3⟩
  · have hd' : (d : ℝ) ≠ 0 := by positivity
    have h0 : ∀ _ : Fin d, (0:ℝ) ≤ 1 / d := fun _ => by positivity
    have h1 : ∑ _k : Fin d, (1:ℝ) / d = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hfull : ∀ _ : Fin d, (0:ℝ) < 1 / d := fun _ => by
      have : (0:ℝ) < d := by exact_mod_cast hd
      positivity
    obtain ⟨hf, hrest⟩ := needs_all_states d n m (fun _ => 1 / d) h0 h1 hfull
    refine ⟨hard d n m (fun _ => 1 / d) h0 h1,
      ⟨reveal d n m, hf, fun S _ M' h => (hrest S M' h).1⟩, fun S _ M h hopt => ?_⟩
    exact (hrest S M h).2 (hopt _ hf)

#print axioms states_suffice
#print axioms needs_all_states
#print axioms one_signal_suffices
#print axioms signal_count

end ContractSignals
