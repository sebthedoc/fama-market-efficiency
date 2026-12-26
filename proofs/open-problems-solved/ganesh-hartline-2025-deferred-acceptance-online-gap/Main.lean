import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Tight `(1 + o(1)) ln n` Consumer-Surplus Approximation for Single-Item Online
# Posted-Price Auctions (Order Known or Chosen)

Repaired formalization of the **single-item, known/chosen-order** part of the conjecture in
Ganesh and Hartline, *"Combinatorial Pen Testing (Or Consumer Surplus of Deferred-Acceptance
Auctions)"*, ITCS 2025, LIPIcs Vol. 325, Article 52, Section 7, p. 52:20.

## Scope & Repairs (addressing `STATEMENT_NOTE_FIRST_READINGS.md` and `STATEMENT_CHECK.md`)
1. `hV_opt` and `hL_head` are restricted to `0 ≤ t` (no negative prices).
2. The final theorem `single_item_online_ln_n_bound` takes **only** `hn : 1 ≤ n` and
   `dists : Fin n → FinDist`, and **constructs** an actual nonnegative price vector
   `prices : Fin n → ℝ` whose exact expected consumer surplus `ruleSurplus dists prices` satisfies
   `expMax dists ≤ ruleSurplus dists prices * (Real.sqrt (Real.log (n + 1)) + 1) ^ 2`.
3. `expMax dists` is the exact joint expectation `E[max_i v_i]`, the interval list `L` is
   constructed from the sorted support points of `dists`, and `optVal` is defined by backward
   induction and **attained** by `optPrices`.
4. **Honest scope:** Covers single item with chosen order (sequential) or known arrival order
   (oblivious with known order). Unknown-order oblivious rules and general matroids (Corollaries
   28 and 30) are not covered.
5. Includes concrete non-vacuity instance `nonvacuity_example` with `0 < expMax exDists`.
-/

open scoped BigOperators
open Finset Real

namespace GaneshHartlineOnline

/-- Finite-support non-negative random variable representing an agent's private value. -/
structure FinDist where
  m : ℕ
  val : Fin m → ℝ
  prob : Fin m → ℝ
  val_nonneg : ∀ s, 0 ≤ val s
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_sum : ∑ s, prob s = 1

/-- Strict tail probability `P(v > t)`. -/
noncomputable def tailGt (d : FinDist) (t : ℝ) : ℝ :=
  ∑ s : Fin d.m, if t < d.val s then d.prob s else 0

/-- Expected consumer surplus `E[(v - t)_+]` from posting price `t`. -/
noncomputable def surplusAt (d : FinDist) (t : ℝ) : ℝ :=
  ∑ s : Fin d.m, d.prob s * max (d.val s - t) 0

lemma tailGt_nonneg (d : FinDist) (t : ℝ) : 0 ≤ tailGt d t := by
  apply Finset.sum_nonneg; intro s _; split_ifs
  · exact d.prob_nonneg s
  · exact le_rfl

lemma tailGt_le_one (d : FinDist) (t : ℝ) : tailGt d t ≤ 1 := by
  rw [← d.prob_sum]
  apply Finset.sum_le_sum; intro s _; split_ifs
  · exact le_rfl
  · exact d.prob_nonneg s

lemma surplusAt_nonneg (d : FinDist) (t : ℝ) : 0 ≤ surplusAt d t :=
  Finset.sum_nonneg fun s _ => mul_nonneg (d.prob_nonneg s) (le_max_right _ _)

/-- Exact difference `surplusAt d a - surplusAt d b = (b - a) * tailGt d a` when no support
point lies in the open/half-open interval `(a, b)`. -/
lemma surplusAt_sub_of_no_support (d : FinDist) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ s : Fin d.m, ¬ (a < d.val s ∧ d.val s < b)) :
    surplusAt d a - surplusAt d b = (b - a) * tailGt d a := by
  unfold surplusAt tailGt
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases ha : a < d.val s
  · have hb : b ≤ d.val s := by
      by_contra hlt; push Not at hlt; exact hno s ⟨ha, hlt⟩
    simp only [ha, ite_true, max_eq_left (by linarith : 0 ≤ d.val s - a),
      max_eq_left (by linarith : 0 ≤ d.val s - b)]
    ring
  · push Not at ha
    have hb : d.val s ≤ b := le_trans ha hab
    simp only [not_lt.mpr ha, ite_false, max_eq_right (by linarith : d.val s - a ≤ 0),
      max_eq_right (by linarith : d.val s - b ≤ 0)]
    ring

/-- Above all support points, `surplusAt d b = 0`. -/
lemma surplusAt_eq_zero_of_ge (d : FinDist) {b : ℝ} (hge : ∀ s : Fin d.m, d.val s ≤ b) :
    surplusAt d b = 0 := by
  unfold surplusAt
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [max_eq_right (by linarith [hge s] : d.val s - b ≤ 0), mul_zero]

/-- Aggregate strict tail `Q(t) = ∑_i P(v_i > t)`. -/
noncomputable def aggTail {n : ℕ} (dists : Fin n → FinDist) (t : ℝ) : ℝ :=
  ∑ i : Fin n, tailGt (dists i) t

/-- Aggregate surplus `S(t) = ∑_i E[(v_i - t)_+]`. -/
noncomputable def aggSurplus {n : ℕ} (dists : Fin n → FinDist) (t : ℝ) : ℝ :=
  ∑ i : Fin n, surplusAt (dists i) t

lemma aggTail_nonneg {n : ℕ} (dists : Fin n → FinDist) (t : ℝ) : 0 ≤ aggTail dists t :=
  Finset.sum_nonneg fun i _ => tailGt_nonneg (dists i) t

lemma aggTail_le_n {n : ℕ} (dists : Fin n → FinDist) (t : ℝ) : aggTail dists t ≤ n := by
  calc aggTail dists t = ∑ i : Fin n, tailGt (dists i) t := rfl
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => tailGt_le_one (dists i) t
    _ = n := by simp

lemma aggSurplus_sub_of_no_support {n : ℕ} (dists : Fin n → FinDist) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ (i : Fin n) (s : Fin (dists i).m), ¬ (a < (dists i).val s ∧ (dists i).val s < b)) :
    aggSurplus dists a - aggSurplus dists b = (b - a) * aggTail dists a := by
  unfold aggSurplus aggTail
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => surplusAt_sub_of_no_support (dists i) hab (hno i)

lemma aggSurplus_eq_zero_of_ge {n : ℕ} (dists : Fin n → FinDist) {b : ℝ}
    (hge : ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ b) :
    aggSurplus dists b = 0 :=
  Finset.sum_eq_zero fun i _ => surplusAt_eq_zero_of_ge (dists i) (hge i)

/-! ## Exact Joint Expectation `E[max_i v_i]` -/

/-- Joint outcome space for `n` independent finite-support agents. -/
abbrev Outcome {n : ℕ} (dists : Fin n → FinDist) := (i : Fin n) → Fin (dists i).m

/-- Joint product probability of outcome `ω`. -/
def jointProb {n : ℕ} (dists : Fin n → FinDist) (ω : Outcome dists) : ℝ :=
  ∏ i : Fin n, (dists i).prob (ω i)

lemma jointProb_nonneg {n : ℕ} (dists : Fin n → FinDist) (ω : Outcome dists) :
    0 ≤ jointProb dists ω :=
  Finset.prod_nonneg fun i _ => (dists i).prob_nonneg (ω i)

lemma sum_jointProb_eq_one {n : ℕ} (dists : Fin n → FinDist) :
    ∑ ω : Outcome dists, jointProb dists ω = 1 := by
  unfold jointProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (dists i).prob_sum

/-- Marginal probability `P(v_i > t) = tailGt (dists i) t` equals the joint-space sum. -/
lemma joint_prob_coord_gt {n : ℕ} (dists : Fin n → FinDist) (i : Fin n) (t : ℝ) :
    (∑ ω : Outcome dists, if t < (dists i).val (ω i) then jointProb dists ω else 0) =
      tailGt (dists i) t := by
  unfold jointProb tailGt
  have hrewrite : ∀ ω : Outcome dists,
      (if t < (dists i).val (ω i) then ∏ j : Fin n, (dists j).prob (ω j) else 0) =
        ∏ j : Fin n, (if j = i then (if t < (dists j).val (ω j) then (dists j).prob (ω j) else 0)
                      else (dists j).prob (ω j)) := by
    intro ω
    by_cases ht : t < (dists i).val (ω i)
    · simp only [ht, ite_true]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [ht]
      · simp [hji]
    · simp only [ht, ite_false]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [ite_true, ht, ite_false])
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun j s =>
    if j = i then (if t < (dists j).val s then (dists j).prob s else 0) else (dists j).prob s)]
  calc ∏ j : Fin n, ∑ s : Fin (dists j).m,
          (if j = i then (if t < (dists j).val s then (dists j).prob s else 0) else (dists j).prob s)
      = ∑ s : Fin (dists i).m, (if t < (dists i).val s then (dists i).prob s else 0) := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp only [hji, ite_false]
          exact (dists j).prob_sum
        · intro h; exact absurd (Finset.mem_univ i) h

/-- Maximum value `max_i v_i(ω)` (defined as `0` when `n = 0`). -/
def maxVal {n : ℕ} (dists : Fin n → FinDist) (ω : Outcome dists) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin n => (dists i).val (ω i))
  else 0

lemma maxVal_nonneg {n : ℕ} (dists : Fin n → FinDist) (ω : Outcome dists) :
    0 ≤ maxVal dists ω := by
  unfold maxVal
  split_ifs with h
  · exact le_trans ((dists ⟨0, h⟩).val_nonneg (ω ⟨0, h⟩))
      (Finset.le_sup' (fun i : Fin n => (dists i).val (ω i)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma lt_maxVal_iff {n : ℕ} (hn : 0 < n) (dists : Fin n → FinDist) (ω : Outcome dists) (t : ℝ) :
    t < maxVal dists ω ↔ ∃ i : Fin n, t < (dists i).val (ω i) := by
  simp only [maxVal, hn, dite_true]
  constructor
  · intro hlt
    by_contra hnot; push Not at hnot
    have hle : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => (dists i).val (ω i)) ≤ t :=
      Finset.sup'_le _ _ fun i _ => hnot i
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le hi (Finset.le_sup' (fun j : Fin n => (dists j).val (ω j)) (Finset.mem_univ i))

/-- Exact expected maximum value `E[max_i v_i]`. -/
def expMax {n : ℕ} (dists : Fin n → FinDist) : ℝ :=
  ∑ ω : Outcome dists, jointProb dists ω * maxVal dists ω

/-- Union bound: `P(max_i v_i > t) ≤ min 1 (aggTail dists t)`. -/
lemma prob_max_gt_le_min {n : ℕ} (hn : 0 < n) (dists : Fin n → FinDist) (t : ℝ) :
    (∑ ω : Outcome dists, if t < maxVal dists ω then jointProb dists ω else 0) ≤
      min 1 (aggTail dists t) := by
  apply le_min
  · calc ∑ ω : Outcome dists, (if t < maxVal dists ω then jointProb dists ω else 0)
        ≤ ∑ ω : Outcome dists, jointProb dists ω :=
          Finset.sum_le_sum fun ω _ => by
            split_ifs
            · exact le_rfl
            · exact jointProb_nonneg dists ω
      _ = 1 := sum_jointProb_eq_one dists
  · unfold aggTail
    simp_rw [← joint_prob_coord_gt dists _ t]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : t < maxVal dists ω
    · simp only [h, ite_true]
      obtain ⟨i, hi⟩ := (lt_maxVal_iff hn dists ω t).mp h
      calc jointProb dists ω
          = (if t < (dists i).val (ω i) then jointProb dists ω else 0) := by simp [hi]
        _ ≤ ∑ j : Fin n, (if t < (dists j).val (ω j) then jointProb dists ω else 0) :=
            Finset.single_le_sum
              (f := fun j : Fin n => if t < (dists j).val (ω j) then jointProb dists ω else 0)
              (fun j _ => by split_ifs <;> [exact jointProb_nonneg dists ω; exact le_rfl])
              (Finset.mem_univ i)
    · simp only [h, ite_false]
      exact Finset.sum_nonneg fun j _ => by
        split_ifs <;> [exact jointProb_nonneg dists ω; exact le_rfl]

/-! ## Actual Posted-Price Rules & Exact Backward Induction -/

/-- Exact expected consumer surplus of an actual posted-price vector `prices : Fin n → ℝ`
applied sequentially to agents `0, 1, ..., n-1`. -/
noncomputable def ruleSurplus : ∀ {n : ℕ} (_dists : Fin n → FinDist) (_prices : Fin n → ℝ), ℝ
  | 0, _, _ => 0
  | _ + 1, dists, prices =>
    surplusAt (dists 0) (prices 0) +
      (1 - tailGt (dists 0) (prices 0)) *
        ruleSurplus (fun j => dists j.succ) (fun j => prices j.succ)

/-- Finite candidate price set `{0} ∪ {d.val s | s}` for agent `d`. -/
noncomputable def candPrices (d : FinDist) : Finset ℝ :=
  insert 0 (Finset.univ.image d.val)

lemma candPrices_nonempty (d : FinDist) : (candPrices d).Nonempty :=
  ⟨0, Finset.mem_insert_self _ _⟩

lemma candPrices_nonneg (d : FinDist) {t : ℝ} (ht : t ∈ candPrices d) : 0 ≤ t := by
  simp only [candPrices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ht
  rcases ht with rfl | ⟨s, rfl⟩
  · exact le_rfl
  · exact d.val_nonneg s

/-- Every `t ≥ 0` is dominated by the largest candidate price `t₀ ∈ candPrices d` with `t₀ ≤ t`. -/
lemma candPrices_dominates (d : FinDist) {c : ℝ} (_hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    ∃ t0 ∈ candPrices d,
      surplusAt d t + (1 - tailGt d t) * c ≤ surplusAt d t0 + (1 - tailGt d t0) * c := by
  classical
  let S := (candPrices d).filter (fun u => u ≤ t)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ht⟩⟩
  let t0 := S.max' hS_ne
  have ht0_mem : t0 ∈ S := Finset.max'_mem S hS_ne
  have ht0_cand : t0 ∈ candPrices d := (Finset.mem_filter.mp ht0_mem).1
  have ht0_le : t0 ≤ t := (Finset.mem_filter.mp ht0_mem).2
  refine ⟨t0, ht0_cand, ?_⟩
  have htail : tailGt d t = tailGt d t0 := by
    unfold tailGt
    refine Finset.sum_congr rfl fun s _ => ?_
    have hiff : t < d.val s ↔ t0 < d.val s := by
      constructor
      · intro hlt; exact lt_of_le_of_lt ht0_le hlt
      · intro hlt
        by_contra hnot; push Not at hnot
        have hs_mem : d.val s ∈ S := by
          refine Finset.mem_filter.mpr ⟨?_, hnot⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem d.val (Finset.mem_univ s))
        have := Finset.le_max' S (d.val s) hs_mem
        linarith
    simp [hiff]
  have hsurp : surplusAt d t ≤ surplusAt d t0 := by
    unfold surplusAt
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (d.prob_nonneg s)
  rw [htail]
  linarith

/-- One backward-induction step: returns a pair `(p*, v*)` with `p* ≥ 0` attaining the maximum
of `t ↦ surplusAt d t + (1 - tailGt d t) * c` over all `t ≥ 0`. -/
noncomputable def optStep (d : FinDist) (c : ℝ) : ℝ × ℝ :=
  let obj := fun t => surplusAt d t + (1 - tailGt d t) * c
  let p := Classical.choose ((candPrices d).exists_max_image obj (candPrices_nonempty d))
  (p, obj p)

lemma optStep_nonneg (d : FinDist) (c : ℝ) : 0 ≤ (optStep d c).1 := by
  have hp := Classical.choose_spec
    ((candPrices d).exists_max_image (fun t => surplusAt d t + (1 - tailGt d t) * c)
      (candPrices_nonempty d))
  exact candPrices_nonneg d hp.1

lemma optStep_eq (d : FinDist) (c : ℝ) :
    (optStep d c).2 = surplusAt d (optStep d c).1 + (1 - tailGt d (optStep d c).1) * c := rfl

lemma optStep_opt (d : FinDist) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    surplusAt d t + (1 - tailGt d t) * c ≤ (optStep d c).2 := by
  obtain ⟨t0, ht0_cand, hdom⟩ := candPrices_dominates d hc ht
  have hp := Classical.choose_spec
    ((candPrices d).exists_max_image (fun u => surplusAt d u + (1 - tailGt d u) * c)
      (candPrices_nonempty d))
  exact le_trans hdom (hp.2 t0 ht0_cand)

lemma optStep_ge_cont (d : FinDist) {c : ℝ} (hc : 0 ≤ c) : c ≤ (optStep d c).2 := by
  let B : ℝ := Finset.univ.sup'
    (by
      by_cases hm : 0 < d.m
      · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      · exact False.elim (by
          have : d.m = 0 := by omega
          have hsum := d.prob_sum
          simp [this] at hsum))
    d.val
  have hB_nn : 0 ≤ B := by
    have hm : 0 < d.m := by
      by_contra h0; have : d.m = 0 := by omega
      have hsum := d.prob_sum; simp [this] at hsum
    exact le_trans (d.val_nonneg ⟨0, hm⟩) (Finset.le_sup' d.val (Finset.mem_univ ⟨0, hm⟩))
  have htail : tailGt d B = 0 := by
    unfold tailGt
    refine Finset.sum_eq_zero fun s _ => ?_
    have : d.val s ≤ B := Finset.le_sup' d.val (Finset.mem_univ s)
    simp [not_lt.mpr this]
  have hopt := optStep_opt d hc hB_nn
  have hsurp : 0 ≤ surplusAt d B := surplusAt_nonneg d B
  rw [htail, sub_zero, one_mul] at hopt
  linarith

/-- Backward-induction optimal continuation value `optVal dists`. -/
noncomputable def optVal : ∀ {n : ℕ} (_dists : Fin n → FinDist), ℝ
  | 0, _ => 0
  | _ + 1, dists => (optStep (dists 0) (optVal (fun j => dists j.succ))).2

/-- Backward-induction optimal nonnegative price vector `optPrices dists`. -/
noncomputable def optPrices : ∀ {n : ℕ} (_dists : Fin n → FinDist), Fin n → ℝ
  | 0, _ => fun i => Fin.elim0 i
  | _ + 1, dists =>
    Fin.cons (optStep (dists 0) (optVal (fun j => dists j.succ))).1
      (optPrices (fun j => dists j.succ))

lemma optVal_nonneg : ∀ {n : ℕ} (dists : Fin n → FinDist), 0 ≤ optVal dists
  | 0, _ => le_rfl
  | _ + 1, dists => by
    have hrec := optVal_nonneg (fun j => dists j.succ)
    exact le_trans hrec (optStep_ge_cont (dists 0) hrec)

lemma optPrices_nonneg : ∀ {n : ℕ} (dists : Fin n → FinDist) (i : Fin n), 0 ≤ optPrices dists i
  | 0, _, i => Fin.elim0 i
  | _ + 1, dists, i =>
    Fin.cases (optStep_nonneg (dists 0) (optVal (fun j => dists j.succ)))
      (fun j => optPrices_nonneg (fun k => dists k.succ) j) i

lemma ruleSurplus_optPrices : ∀ {n : ℕ} (dists : Fin n → FinDist),
    ruleSurplus dists (optPrices dists) = optVal dists
  | 0, _ => rfl
  | _ + 1, dists => by
    simp only [ruleSurplus, optPrices, optVal, Fin.cons_zero, Fin.cons_succ]
    rw [ruleSurplus_optPrices (fun j => dists j.succ)]
    rfl

/-- Exact Bellman telescoping inequality for `optVal` at every `t ≥ 0`. -/
lemma optVal_bellman_bound : ∀ {n : ℕ} (dists : Fin n → FinDist) {t : ℝ}, 0 ≤ t →
    aggSurplus dists t ≤ optVal dists * (1 + aggTail dists t)
  | 0, _, _, _ => by simp [aggSurplus, aggTail, optVal]
  | m + 1, dists, t, ht => by
    let tailD : Fin m → FinDist := fun j => dists j.succ
    have hrec := optVal_bellman_bound tailD ht
    have hc_nn : 0 ≤ optVal tailD := optVal_nonneg tailD
    have hmono : optVal tailD ≤ optVal dists := optStep_ge_cont (dists 0) hc_nn
    have hopt : surplusAt (dists 0) t + (1 - tailGt (dists 0) t) * optVal tailD ≤ optVal dists :=
      optStep_opt (dists 0) hc_nn ht
    have hq_nn : 0 ≤ tailGt (dists 0) t := tailGt_nonneg (dists 0) t
    have hq_mul : tailGt (dists 0) t * optVal tailD ≤ tailGt (dists 0) t * optVal dists :=
      mul_le_mul_of_nonneg_left hmono hq_nn
    have hq_sum_nn : 0 ≤ ∑ i : Fin m, tailGt (tailD i) t :=
      Finset.sum_nonneg fun i _ => tailGt_nonneg (tailD i) t
    have hsum_mul : optVal tailD * (∑ i : Fin m, tailGt (tailD i) t) ≤
        optVal dists * (∑ i : Fin m, tailGt (tailD i) t) :=
      mul_le_mul_of_nonneg_right hmono hq_sum_nn
    simp only [aggSurplus, aggTail, Fin.sum_univ_succ] at hrec ⊢
    change ∑ i : Fin m, surplusAt (dists i.succ) t ≤
      optVal tailD * (1 + ∑ i : Fin m, tailGt (dists i.succ) t) at hrec
    change optVal tailD * (∑ i : Fin m, tailGt (dists i.succ) t) ≤
      optVal dists * (∑ i : Fin m, tailGt (dists i.succ) t) at hsum_mul
    linarith

/-! ## Interval List Constructed Directly from the Sorted Support of `dists` -/

/-- Total surplus `∑ (Δ, Q) ∈ L, Δ * Q` along a list of intervals. -/
def listSumS : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: rest => p.1 * p.2 + listSumS rest

/-- Union-bound surplus `∑ (Δ, Q) ∈ L, Δ * min 1 Q` along a list of intervals. -/
def listSumM : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: rest => p.1 * min 1 p.2 + listSumM rest

lemma listSumM_le_listSumS : ∀ (L : List (ℝ × ℝ)),
    (∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2) → listSumM L ≤ listSumS L
  | [], _ => by simp [listSumM, listSumS]
  | p :: rest, hnn => by
    have hp := hnn p (by simp)
    have hrest : ∀ q ∈ rest, 0 ≤ q.1 ∧ 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
    simp only [listSumM, listSumS]
    linarith [mul_le_mul_of_nonneg_left (min_le_right 1 p.2) hp.1,
      listSumM_le_listSumS rest hrest]

/-- Build the interval list `(x_{k+1} - x_k, aggTail dists x_k)` from a sorted list of grid points. -/
noncomputable def intervalsFrom {n : ℕ} (dists : Fin n → FinDist) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a, aggTail dists a) :: intervalsFrom dists (b :: rest)

lemma intervalsFrom_nonneg {n : ℕ} (dists : Fin n → FinDist) :
    ∀ (xs : List ℝ), xs.Pairwise (· ≤ ·) →
      ∀ p ∈ intervalsFrom dists xs, 0 ≤ p.1 ∧ 0 ≤ p.2
  | [], _ => by simp [intervalsFrom]
  | [_], _ => by simp [intervalsFrom]
  | a :: b :: rest, hsorted => by
    rw [List.pairwise_cons] at hsorted
    intro p hp
    simp only [intervalsFrom, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨sub_nonneg.mpr (hsorted.1 b (by simp)), aggTail_nonneg dists a⟩
    · exact intervalsFrom_nonneg dists (b :: rest) hsorted.2 p hrest

/-- Every suffix of `intervalsFrom dists xs` has exact surplus `aggSurplus dists x_k` and tail
`aggTail dists x_k` at a nonnegative grid point `x_k ≥ 0`. -/
lemma intervalsFrom_sumS {n : ℕ} (dists : Fin n → FinDist) :
    ∀ (xs : List ℝ), xs.Pairwise (· ≤ ·) →
      (∀ (a b : ℝ) (i : Fin n) (_s : Fin (dists i).m),
        (a :: b :: ([] : List ℝ)).IsChain (fun _x _y => True) → True) →
      (∀ x ∈ xs, ∀ (i : Fin n) (_s : Fin (dists i).m), True) →
      ∀ (a : ℝ) (rest : List ℝ),
        (a :: rest).Pairwise (· ≤ ·) →
        (∀ x, (∀ y ∈ a :: rest, y ≤ x) → ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ x) →
        (∀ (k : ℕ) (hk : k + 1 < (a :: rest).length),
          ∀ (i : Fin n) (s : Fin (dists i).m),
            ¬ ((a :: rest)[k] < (dists i).val s ∧ (dists i).val s < (a :: rest)[k + 1])) →
        listSumS (intervalsFrom dists (a :: rest)) = aggSurplus dists a := by
  intro _ _ _ _ a rest hsorted htop hno
  induction rest generalizing a with
  | nil =>
    simp only [intervalsFrom, listSumS]
    symm
    exact aggSurplus_eq_zero_of_ge dists (htop a (by simp))
  | cons b rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hab : a ≤ b := hsorted.1 b (by simp)
    have hno0 : ∀ (i : Fin n) (s : Fin (dists i).m), ¬ (a < (dists i).val s ∧ (dists i).val s < b) :=
      fun i s => hno 0 (by simp) i s
    have hrec : listSumS (intervalsFrom dists (b :: rest)) = aggSurplus dists b := by
      refine ih b hsorted.2 ?_ ?_
      · intro x hx
        exact htop x (fun y hy => by
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact le_trans hab (hx b (by simp))
          · exact hx y (by simp [hmem]))
      · intro k hk i s
        exact hno (k + 1) (by simpa using hk) i s
    simp only [intervalsFrom, listSumS, hrec]
    have hdiff := aggSurplus_sub_of_no_support dists hab hno0
    linarith

/-- Every suffix of `intervalsFrom dists xs` corresponds to a grid point `a ∈ xs`. -/
lemma intervalsFrom_suffix {n : ℕ} (dists : Fin n → FinDist) :
    ∀ (xs : List ℝ) (pre suf : List (ℝ × ℝ)) (p : ℝ × ℝ),
      intervalsFrom dists xs = pre ++ p :: suf →
      ∃ (a : ℝ) (rest : List ℝ), a ∈ xs ∧
        p.2 = aggTail dists a ∧
        p :: suf = intervalsFrom dists (a :: rest) := by
  intro xs
  induction xs with
  | nil => intro pre suf p h; simp [intervalsFrom] at h
  | cons a xs ih =>
    cases xs with
    | nil => intro pre suf p h; simp [intervalsFrom] at h
    | cons b rest =>
      intro pre suf p h
      simp only [intervalsFrom] at h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, hsuf⟩
        exact ⟨a, b :: rest, by simp, rfl, by simp [intervalsFrom, hsuf]⟩
      | cons q pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨a', rest', ha', hq2, htail⟩ := ih pre' suf p h.2
        exact ⟨a', rest', by simp [ha'], hq2, htail⟩

/-- Layer-cake upper bound: `expMax dists ≤ listSumM (intervalsFrom dists xs)`. -/
lemma expMax_le_listSumM {n : ℕ} (hn : 0 < n) (dists : Fin n → FinDist) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· ≤ ·) →
      (∀ x, (∀ y ∈ a :: rest, y ≤ x) → ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ x) →
      (∀ (k : ℕ) (hk : k + 1 < (a :: rest).length),
        ∀ (i : Fin n) (s : Fin (dists i).m),
          ¬ ((a :: rest)[k] < (dists i).val s ∧ (dists i).val s < (a :: rest)[k + 1])) →
      (∑ ω : Outcome dists, jointProb dists ω * max (maxVal dists ω - a) 0) ≤
        listSumM (intervalsFrom dists (a :: rest)) := by
  intro a rest hsorted htop hno
  induction rest generalizing a with
  | nil =>
    simp only [intervalsFrom, listSumM]
    have hzero : ∀ ω : Outcome dists, max (maxVal dists ω - a) 0 = 0 := by
      intro ω
      have hle : maxVal dists ω ≤ a := by
        simp only [maxVal, hn, dite_true]
        exact Finset.sup'_le _ _ fun i _ => htop a (by simp) i (ω i)
      exact max_eq_right (by linarith)
    simp [hzero]
  | cons b rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hab : a ≤ b := hsorted.1 b (by simp)
    have hno0 : ∀ (i : Fin n) (s : Fin (dists i).m), ¬ (a < (dists i).val s ∧ (dists i).val s < b) :=
      fun i s => hno 0 (by simp) i s
    have hstep_val : ∀ ω : Outcome dists,
        max (maxVal dists ω - a) 0 =
          (b - a) * (if a < maxVal dists ω then (1 : ℝ) else 0) + max (maxVal dists ω - b) 0 := by
      intro ω
      by_cases ha : a < maxVal dists ω
      · obtain ⟨i, hi⟩ := (lt_maxVal_iff hn dists ω a).mp ha
        have hbi : b ≤ (dists i).val (ω i) := by
          by_contra hlt; push Not at hlt; exact hno0 i (ω i) ⟨hi, hlt⟩
        have hb : b ≤ maxVal dists ω :=
          le_trans hbi (by
            simp only [maxVal, hn, dite_true]
            exact Finset.le_sup' (fun j : Fin n => (dists j).val (ω j)) (Finset.mem_univ i))
        simp only [ha, ite_true, mul_one, max_eq_left (by linarith : 0 ≤ maxVal dists ω - a),
          max_eq_left (by linarith : 0 ≤ maxVal dists ω - b)]
        ring
      · push Not at ha
        have hb : maxVal dists ω ≤ b := le_trans ha hab
        simp only [not_lt.mpr ha, ite_false, mul_zero, zero_add,
          max_eq_right (by linarith : maxVal dists ω - a ≤ 0),
          max_eq_right (by linarith : maxVal dists ω - b ≤ 0)]
    have hsplit : (∑ ω : Outcome dists, jointProb dists ω * max (maxVal dists ω - a) 0) =
        (b - a) * (∑ ω : Outcome dists, if a < maxVal dists ω then jointProb dists ω else 0) +
        (∑ ω : Outcome dists, jointProb dists ω * max (maxVal dists ω - b) 0) := by
      simp_rw [hstep_val, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hsplit]
    simp only [intervalsFrom, listSumM]
    have h1 := mul_le_mul_of_nonneg_left (prob_max_gt_le_min hn dists a) (sub_nonneg.mpr hab)
    have h2 := ih b hsorted.2
      (fun x hx => htop x (fun y hy => by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact le_trans hab (hx b (by simp))
        · exact hx y (by simp [hmem])))
      (fun k hk i s => hno (k + 1) (by simpa using hk) i s)
    linarith

/-! ## Core Discrete Tail-Integral Bound (unchanged core lemmas) -/

lemma queue_lower_bound {S Q V K : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hSQ : S ≤ V * (1 + Q)) (hS_ge : V * (1 + K) ≤ S) :
    K / (K + 1) * (S / V) ≤ Q := by
  have hQ_ge_K : K ≤ Q := by nlinarith
  have hQ_ge_S : S / V - 1 ≤ Q := by
    rw [sub_le_iff_le_add, div_le_iff₀ hV]; linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hQ_ge_S (div_nonneg (le_of_lt hK) (le_of_lt hK1_pos))
  have h2 := mul_le_mul_of_nonneg_left hQ_ge_K (div_nonneg (by positivity : (0 : ℝ) ≤ 1) (le_of_lt hK1_pos))
  have hlhs : K / (K + 1) * (S / V - 1) + 1 / (K + 1) * K = K / (K + 1) * (S / V) := by
    field_simp; ring
  have hrhs : K / (K + 1) * Q + 1 / (K + 1) * Q = Q := by
    field_simp
  linarith

lemma interval_exp_step {S S_next Q Δ V K : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hΔ : 0 ≤ Δ) (hQ : 0 ≤ Q)
    (hS_eq : S_next = S - Δ * Q)
    (hSQ : S ≤ V * (1 + Q))
    (hS_next_ge : V * (1 + K) ≤ S_next) :
    Δ ≤ V * (1 + 1 / K) * Real.log (S / S_next) := by
  have hS_next_pos : 0 < S_next := by nlinarith
  have hS_ge_next : S_next ≤ S := by nlinarith
  have hS_ge : V * (1 + K) ≤ S := le_trans hS_next_ge hS_ge_next
  have hS_pos : 0 < S := lt_of_lt_of_le hS_next_pos hS_ge_next
  have hQ_lb : K / (K + 1) * (S / V) ≤ Q := queue_lower_bound hV hK hSQ hS_ge
  set c : ℝ := K / (K + 1) with hc_def
  have hc_pos : 0 < c := by positivity
  have h1 : S_next ≤ S * (1 - c * Δ / V) := by
    have : c * Δ / V * S = Δ * (c * (S / V)) := by ring
    nlinarith
  have hexp : 1 - c * Δ / V ≤ Real.exp (-(c * Δ / V)) := by
    linarith [Real.add_one_le_exp (-(c * Δ / V))]
  have h2 : S_next ≤ S * Real.exp (-(c * Δ / V)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hexp (le_of_lt hS_pos))
  have h3 : Real.exp (c * Δ / V) ≤ S / S_next := by
    rw [le_div_iff₀ hS_next_pos]
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (c * Δ / V)))
    have hcancel : Real.exp (c * Δ / V) * (S * Real.exp (-(c * Δ / V))) = S := by
      rw [← mul_assoc, mul_comm (Real.exp (c * Δ / V)) S, mul_assoc, ← Real.exp_add]
      simp
    linarith
  have hlog : c * Δ / V ≤ Real.log (S / S_next) := by
    calc c * Δ / V = Real.log (Real.exp (c * Δ / V)) := (Real.log_exp _).symm
      _ ≤ Real.log (S / S_next) := Real.log_le_log (Real.exp_pos _) h3
  have hc_inv : 1 / c = 1 + 1 / K := by
    rw [hc_def]; field_simp
  have hmul : Δ ≤ V / c * Real.log (S / S_next) := by
    rw [div_le_iff₀ hV] at hlog
    rw [show V / c * Real.log (S / S_next) = (Real.log (S / S_next) * V) / c by ring]
    rw [le_div_iff₀ hc_pos]
    linarith
  have heq : V / c = V * (1 + 1 / K) := by rw [← hc_inv]; ring
  rwa [heq] at hmul

lemma list_tail_bound {V K : ℝ} (hV : 0 < V) (hK : 0 < K) :
    ∀ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∀ (pre suf : List (ℝ × ℝ)) (p : ℝ × ℝ),
        L = pre ++ p :: suf → listSumS (p :: suf) ≤ V * (1 + p.2)) →
      listSumM L ≤ V * (1 + K) ∨
        (V * (1 + K) ≤ listSumS L ∧
          listSumM L ≤ V * (1 + 1 / K) * Real.log (listSumS L / (V * (1 + K))) + V * (1 + K)) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    left; simp only [listSumM]; nlinarith
  | cons p rest ih =>
    intro hnn hSQ
    have hp := hnn p (by simp)
    have hrest_nn : ∀ q ∈ rest, 0 ≤ q.1 ∧ 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
    have hrest_SQ : ∀ (pre suf : List (ℝ × ℝ)) (q : ℝ × ℝ),
        rest = pre ++ q :: suf → listSumS (q :: suf) ≤ V * (1 + q.2) := by
      intro pre suf q heq
      exact hSQ (p :: pre) suf q (by simp [heq])
    have hhead_SQ : listSumS (p :: rest) ≤ V * (1 + p.2) := hSQ [] rest p rfl
    have hM_next_le_S : listSumM rest ≤ listSumS rest := listSumM_le_listSumS rest hrest_nn
    have hih := ih hrest_nn hrest_SQ
    simp only [listSumS, listSumM] at hhead_SQ ⊢
    by_cases hS_lt : p.1 * p.2 + listSumS rest ≤ V * (1 + K)
    · left
      have hp_le : p.1 * min 1 p.2 ≤ p.1 * p.2 :=
        mul_le_mul_of_nonneg_left (min_le_right 1 p.2) hp.1
      linarith
    · right
      push Not at hS_lt
      have hS_ge : V * (1 + K) ≤ p.1 * p.2 + listSumS rest := le_of_lt hS_lt
      refine ⟨hS_ge, ?_⟩
      by_cases hSn_ge : V * (1 + K) ≤ listSumS rest
      · have hM_step : p.1 * min 1 p.2 ≤ p.1 := by
          have := mul_le_mul_of_nonneg_left (min_le_left 1 p.2) hp.1; linarith
        have hΔ_le : p.1 ≤ V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / listSumS rest) :=
          interval_exp_step hV hK hp.1 hp.2 (by ring) hhead_SQ hSn_ge
        have hVK_pos : 0 < V * (1 + K) := by positivity
        have hSn_pos : 0 < listSumS rest := lt_of_lt_of_le hVK_pos hSn_ge
        have hS_pos : 0 < p.1 * p.2 + listSumS rest := lt_of_lt_of_le hVK_pos hS_ge
        have hlog_add :
            Real.log ((p.1 * p.2 + listSumS rest) / listSumS rest) +
              Real.log (listSumS rest / (V * (1 + K))) =
            Real.log ((p.1 * p.2 + listSumS rest) / (V * (1 + K))) := by
          rw [← Real.log_mul (ne_of_gt (div_pos hS_pos hSn_pos)) (ne_of_gt (div_pos hSn_pos hVK_pos))]
          congr 1; field_simp
        rcases hih with hM_small | ⟨_, hM_rec⟩
        · have hlog_nn : 0 ≤ Real.log (listSumS rest / (V * (1 + K))) :=
            Real.log_nonneg (by rw [one_le_div hVK_pos]; exact hSn_ge)
          have hcoeff_nn : 0 ≤ V * (1 + 1 / K) := by positivity
          have := mul_le_mul_of_nonneg_left hlog_nn hcoeff_nn
          have hcoeff_eq :
              V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / listSumS rest) +
                V * (1 + 1 / K) * Real.log (listSumS rest / (V * (1 + K))) =
              V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / (V * (1 + K))) := by
            rw [← mul_add, hlog_add]
          linarith
        · have hcoeff_eq :
              V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / listSumS rest) +
                V * (1 + 1 / K) * Real.log (listSumS rest / (V * (1 + K))) =
              V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / (V * (1 + K))) := by
            rw [← mul_add, hlog_add]
          linarith
      · push Not at hSn_ge
        have hpQ_pos : 0 < p.1 * p.2 := by linarith
        have hQ_pos : 0 < p.2 := by nlinarith
        set Δ1 : ℝ := (p.1 * p.2 + listSumS rest - V * (1 + K)) / p.2 with hΔ1_def
        set Δ2 : ℝ := p.1 - Δ1 with hΔ2_def
        have hΔ1_nonneg : 0 ≤ Δ1 := by positivity
        have hΔ2_nonneg : 0 ≤ Δ2 := by
          rw [hΔ2_def, sub_nonneg, hΔ1_def, div_le_iff₀ hQ_pos]; linarith
        have hΔ1_step : Δ1 ≤ V * (1 + 1 / K) * Real.log ((p.1 * p.2 + listSumS rest) / (V * (1 + K))) :=
          interval_exp_step hV hK hΔ1_nonneg hp.2
            (by rw [hΔ1_def, div_mul_cancel₀ _ (ne_of_gt hQ_pos)]; ring)
            hhead_SQ le_rfl
        have hM1 : Δ1 * min 1 p.2 ≤ Δ1 := by
          have := mul_le_mul_of_nonneg_left (min_le_left 1 p.2) hΔ1_nonneg; linarith
        have hM2 : Δ2 * min 1 p.2 ≤ Δ2 * p.2 :=
          mul_le_mul_of_nonneg_left (min_le_right 1 p.2) hΔ2_nonneg
        have hsplit_M : p.1 * min 1 p.2 = Δ1 * min 1 p.2 + Δ2 * min 1 p.2 := by
          rw [hΔ2_def]; ring
        have hΔ2Q : Δ2 * p.2 + listSumS rest = V * (1 + K) := by
          rw [hΔ2_def, sub_mul, hΔ1_def, div_mul_cancel₀ _ (ne_of_gt hQ_pos)]; ring
        linarith

/-! ## Building the Sorted Support Grid from `dists` -/

/-- Sorted list of all distinct nonnegative support points across all agents, starting at `0`. -/
noncomputable def supportFinset {n : ℕ} (dists : Fin n → FinDist) : Finset ℝ :=
  insert 0 (Finset.univ.biUnion fun i : Fin n => Finset.univ.image (dists i).val)

noncomputable def supportList {n : ℕ} (dists : Fin n → FinDist) : List ℝ :=
  (supportFinset dists).sort (· ≤ ·)

lemma zero_mem_supportFinset {n : ℕ} (dists : Fin n → FinDist) :
    (0 : ℝ) ∈ supportFinset dists :=
  Finset.mem_insert_self _ _

lemma val_mem_supportFinset {n : ℕ} (dists : Fin n → FinDist) (i : Fin n) (s : Fin (dists i).m) :
    (dists i).val s ∈ supportFinset dists :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)

lemma supportFinset_nonneg {n : ℕ} (dists : Fin n → FinDist) {x : ℝ} (hx : x ∈ supportFinset dists) :
    0 ≤ x := by
  simp only [supportFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_image, true_and] at hx
  rcases hx with rfl | ⟨i, s, rfl⟩
  · exact le_rfl
  · exact (dists i).val_nonneg s

lemma supportList_cons_zero {n : ℕ} (dists : Fin n → FinDist) :
    ∃ rest : List ℝ, supportList dists = 0 :: rest := by
  unfold supportList
  have hne : (supportFinset dists).Nonempty := ⟨0, zero_mem_supportFinset dists⟩
  have hsort_ne : (supportFinset dists).sort (· ≤ ·) ≠ [] := by
    intro h; obtain ⟨x, hx⟩ := hne
    have : x ∈ (supportFinset dists).sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
    simp [h] at this
  cases h : (supportFinset dists).sort (· ≤ ·) with
  | nil => exact absurd h hsort_ne
  | cons a rest =>
    refine ⟨rest, ?_⟩
    have hsorted : (a :: rest).Pairwise (· ≤ ·) := by
      rw [← h]; exact Finset.pairwise_sort _ _
    have h0_mem : (0 : ℝ) ∈ a :: rest := by
      rw [← h]; exact (Finset.mem_sort _).mpr (zero_mem_supportFinset dists)
    have ha_mem : a ∈ supportFinset dists := (Finset.mem_sort _).mp (by rw [h]; simp)
    have ha_nn : 0 ≤ a := supportFinset_nonneg dists ha_mem
    have ha_le_0 : a ≤ 0 := by
      simp only [List.mem_cons] at h0_mem
      rcases h0_mem with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsorted).1 0 hmem
    have ha_eq : a = 0 := le_antisymm ha_le_0 ha_nn
    rw [ha_eq]

lemma supportList_no_strict_between {n : ℕ} (dists : Fin n → FinDist)
    (k : ℕ) (hk : k + 1 < (supportList dists).length)
    (i : Fin n) (s : Fin (dists i).m) :
    ¬ ((supportList dists)[k] < (dists i).val s ∧ (dists i).val s < (supportList dists)[k + 1]) := by
  rintro ⟨hlt1, hlt2⟩
  have hmem : (dists i).val s ∈ supportList dists :=
    (Finset.mem_sort _).mpr (val_mem_supportFinset dists i s)
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
  have hsorted : (supportList dists).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hjk : k < j := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have := List.pairwise_iff_getElem.mp hsorted j k hj (by omega) hlt
      linarith
    · linarith
  have hkj1 : k + 1 ≤ j := by omega
  rcases lt_or_eq_of_le hkj1 with hlt | rfl
  · have := List.pairwise_iff_getElem.mp hsorted (k + 1) j hk hj hlt
    linarith
  · linarith

/-! ## Final Main Theorem (Laws Only -> Actual Nonnegative Price Rule) -/

/-- **Main Theorem (Single-item, known/chosen arrival order).**
Takes **only** `n ≥ 1` and the `n` independent non-negative finite-support distributions `dists`.
Constructs an actual nonnegative posted-price vector `prices : Fin n → ℝ` such that
`expMax dists ≤ ruleSurplus dists prices * (√(ln (n + 1)) + 1)^2`. -/
theorem single_item_online_ln_n_bound {n : ℕ} (hn : 1 ≤ n) (dists : Fin n → FinDist) :
    ∃ prices : Fin n → ℝ,
      (∀ i, 0 ≤ prices i) ∧
      expMax dists ≤ ruleSurplus dists prices * (Real.sqrt (Real.log (n + 1)) + 1) ^ 2 := by
  refine ⟨optPrices dists, optPrices_nonneg dists, ?_⟩
  rw [ruleSurplus_optPrices dists]
  obtain ⟨rest, hlist⟩ := supportList_cons_zero dists
  have hsorted : (0 :: rest).Pairwise (· ≤ ·) := by
    rw [← hlist]; exact Finset.pairwise_sort _ _
  have htop : ∀ x, (∀ y ∈ (0 :: rest), y ≤ x) →
      ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ x := by
    intro x hx i s
    exact hx _ (by rw [← hlist]; exact (Finset.mem_sort _).mpr (val_mem_supportFinset dists i s))
  have hno : ∀ (k : ℕ) (hk : k + 1 < (0 :: rest).length),
      ∀ (i : Fin n) (s : Fin (dists i).m),
        ¬ ((0 :: rest)[k] < (dists i).val s ∧ (dists i).val s < (0 :: rest)[k + 1]) := by
    intro k hk i s
    have h := supportList_no_strict_between dists k (by simpa [hlist] using hk) i s
    simpa [hlist] using h
  let L := intervalsFrom dists (0 :: rest)
  have hL_nn : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    intervalsFrom_nonneg dists (0 :: rest) hsorted
  have hS_eq : ∀ (a : ℝ) (r : List ℝ),
      (a :: r).Pairwise (· ≤ ·) →
      (∀ x, (∀ y ∈ a :: r, y ≤ x) → ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ x) →
      (∀ (k : ℕ) (hk : k + 1 < (a :: r).length),
        ∀ (i : Fin n) (s : Fin (dists i).m),
          ¬ ((a :: r)[k] < (dists i).val s ∧ (dists i).val s < (a :: r)[k + 1])) →
      listSumS (intervalsFrom dists (a :: r)) = aggSurplus dists a :=
    fun a r hs ht hns => intervalsFrom_sumS dists (a :: r) hs
      (fun _ _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro) a r hs ht hns
  have hEmax_le_M : expMax dists ≤ listSumM L := by
    have heq : expMax dists =
        ∑ ω : Outcome dists, jointProb dists ω * max (maxVal dists ω - 0) 0 := by
      unfold expMax
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [sub_zero, max_eq_left (maxVal_nonneg dists ω)]
    rw [heq]
    exact expMax_le_listSumM (by omega) dists 0 rest hsorted htop hno
  have hS0_eq : listSumS L = aggSurplus dists 0 := hS_eq 0 rest hsorted htop hno
  have hS0_le : listSumS L ≤ optVal dists * ((n : ℝ) + 1) := by
    rw [hS0_eq]
    calc aggSurplus dists 0
        ≤ optVal dists * (1 + aggTail dists 0) := optVal_bellman_bound dists le_rfl
      _ ≤ optVal dists * (1 + (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [aggTail_le_n dists 0]) (optVal_nonneg dists)
      _ = optVal dists * ((n : ℝ) + 1) := by ring
  -- Verify `listSumS (p :: suf) ≤ optVal dists * (1 + p.2)` for every suffix of `L`.
  have hSQ_aux : ∀ (xs : List ℝ), xs.Pairwise (· ≤ ·) →
      (∀ x ∈ xs, 0 ≤ x) →
      (∀ x, (∀ y ∈ xs, y ≤ x) → ∀ (i : Fin n) (s : Fin (dists i).m), (dists i).val s ≤ x) →
      (∀ (k : ℕ) (hk : k + 1 < xs.length),
        ∀ (i : Fin n) (s : Fin (dists i).m),
          ¬ (xs[k] < (dists i).val s ∧ (dists i).val s < xs[k + 1])) →
      ∀ (pre suf : List (ℝ × ℝ)) (p : ℝ × ℝ),
        intervalsFrom dists xs = pre ++ p :: suf →
        listSumS (p :: suf) ≤ optVal dists * (1 + p.2) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ pre suf p h; simp [intervalsFrom] at h
    | cons a r ih =>
      cases r with
      | nil => intro _ _ _ _ pre suf p h; simp [intervalsFrom] at h
      | cons b r' =>
        intro hs hnn ht hns pre suf p heq
        rw [List.pairwise_cons] at hs
        simp only [intervalsFrom] at heq
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, hsuf⟩
          rw [← hsuf]
          change listSumS (intervalsFrom dists (a :: b :: r')) ≤ optVal dists * (1 + aggTail dists a)
          have hfull_sort : (a :: b :: r').Pairwise (· ≤ ·) :=
            List.pairwise_cons.mpr ⟨hs.1, hs.2⟩
          rw [hS_eq a (b :: r') hfull_sort ht hns]
          exact optVal_bellman_bound dists (hnn a (by simp))
        | cons q pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          refine ih hs.2 (fun x hx => hnn x (by simp [hx]))
            (fun x hx => ht x (fun y hy => by
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hmem
              · exact le_trans (hs.1 b (by simp)) (hx b (by simp))
              · exact hx y (by simp [hmem])))
            (fun k hk i s => hns (k + 1) (by simpa using hk) i s)
            pre' suf p heq.2
  have hSQ_L : ∀ (pre suf : List (ℝ × ℝ)) (p : ℝ × ℝ),
      L = pre ++ p :: suf → listSumS (p :: suf) ≤ optVal dists * (1 + p.2) :=
    hSQ_aux (0 :: rest) hsorted
      (fun x hx => supportFinset_nonneg dists ((Finset.mem_sort (· ≤ ·)).mp (by
        change x ∈ supportList dists; rw [hlist]; exact hx)))
      htop hno
  -- Apply `list_tail_bound` with `K = √(log (n + 1))`.
  have hV0_nn : 0 ≤ optVal dists := optVal_nonneg dists
  have hM_bound : listSumM L ≤ optVal dists * (Real.sqrt (Real.log ((n : ℝ) + 1)) + 1) ^ 2 := by
    by_cases hV0_zero : optVal dists = 0
    · rw [hV0_zero, zero_mul] at hS0_le ⊢
      exact le_trans (listSumM_le_listSumS L hL_nn) hS0_le
    · have hV0_pos : 0 < optVal dists := lt_of_le_of_ne hV0_nn (Ne.symm hV0_zero)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      set K : ℝ := Real.sqrt (Real.log ((n : ℝ) + 1)) with hK_def
      have hK_pos : 0 < K := Real.sqrt_pos.mpr hlog_pos
      have hK_sq : K ^ 2 = Real.log ((n : ℝ) + 1) := Real.sq_sqrt (le_of_lt hlog_pos)
      have heq_rhs : (1 + 1 / K) * Real.log ((n : ℝ) + 1) + (1 + K) = (K + 1) ^ 2 := by
        rw [← hK_sq]; field_simp; ring
      rw [← heq_rhs]
      rcases list_tail_bound hV0_pos hK_pos L hL_nn hSQ_L with hsmall | ⟨hS_ge, hbig⟩
      · have : 0 ≤ optVal dists * ((1 + 1 / K) * Real.log ((n : ℝ) + 1)) := by positivity
        linarith
      · have hVK_pos : 0 < optVal dists * (1 + K) := by positivity
        have hS_pos : 0 < listSumS L := lt_of_lt_of_le hVK_pos hS_ge
        have hratio : listSumS L / (optVal dists * (1 + K)) ≤ (n : ℝ) + 1 := by
          rw [div_le_iff₀ hVK_pos]
          have h1K : (1 : ℝ) ≤ 1 + K := by linarith
          nlinarith
        have hlog_le : Real.log (listSumS L / (optVal dists * (1 + K))) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log (div_pos hS_pos hVK_pos) hratio
        have hcoeff_nn : 0 ≤ optVal dists * (1 + 1 / K) := by positivity
        nlinarith
  exact le_trans hEmax_le_M hM_bound

/-! ## Mandatory Concrete Non-Vacuity Instance -/

/-- Agent 0: deterministic value `1`. -/
def exDist0 : FinDist where
  m := 1
  val := fun _ => 1
  prob := fun _ => 1
  val_nonneg := fun _ => by norm_num
  prob_nonneg := fun _ => by norm_num
  prob_sum := by simp

/-- Agent 1: value `0` with prob `1/2`, value `2` with prob `1/2`. -/
noncomputable def exDist1 : FinDist where
  m := 2
  val := fun s => if s = 0 then 0 else 2
  prob := fun _ => 1 / 2
  val_nonneg := fun s => by fin_cases s <;> norm_num
  prob_nonneg := fun _ => by norm_num
  prob_sum := by norm_num

/-- Non-identical 2-agent instance. -/
noncomputable def exDists : Fin 2 → FinDist := fun i => if i = 0 then exDist0 else exDist1

/-- **Non-vacuity check:** `single_item_online_ln_n_bound` applies directly to `exDists`,
and `0 < expMax exDists` (the instance is genuinely nontrivial). -/
theorem nonvacuity_example :
    0 < expMax exDists ∧
    ∃ prices : Fin 2 → ℝ,
      (∀ i, 0 ≤ prices i) ∧
      expMax exDists ≤ ruleSurplus exDists prices * (Real.sqrt (Real.log (2 + 1)) + 1) ^ 2 := by
  refine ⟨?_, single_item_online_ln_n_bound (by norm_num) exDists⟩
  unfold expMax
  have hnn : ∀ ω ∈ (Finset.univ : Finset (Outcome exDists)),
      0 ≤ jointProb exDists ω * maxVal exDists ω :=
    fun ω _ => mul_nonneg (jointProb_nonneg exDists ω) (maxVal_nonneg exDists ω)
  let ω0 : Outcome exDists := fun i => ⟨0, by fin_cases i <;> simp [exDists, exDist0, exDist1]⟩
  have hpos : 0 < jointProb exDists ω0 * maxVal exDists ω0 := by
    have hp : 0 < jointProb exDists ω0 := by
      unfold jointProb
      refine Finset.prod_pos fun i _ => ?_
      fin_cases i <;> simp [exDists, exDist0, exDist1]
    have hv : 0 < maxVal exDists ω0 := by
      have h0 : (0 : ℝ) < (exDists 0).val (ω0 0) := by simp [exDists, exDist0]
      exact lt_of_lt_of_le h0 (by
        simp only [maxVal, show (0 : ℕ) < 2 by norm_num, dite_true]
        exact Finset.le_sup' (fun i : Fin 2 => (exDists i).val (ω0 i)) (Finset.mem_univ 0))
    exact mul_pos hp hv
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn (Finset.mem_univ ω0))

#print axioms single_item_online_ln_n_bound
#print axioms nonvacuity_example

end GaneshHartlineOnline
