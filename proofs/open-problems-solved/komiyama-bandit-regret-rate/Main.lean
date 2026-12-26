import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Counterexample for two experts to the conjectured `T^{2/3}` bandit time exponent
  (`komiyama-bandit-regret-rate`)

Source problem: Komiyama, Mehta, and Mortazavi (2025), arXiv:2502.11483v1,
"No-Regret Incentive-Compatible Online Learning under Exact Truthfulness with
Non-Myopic Experts", Introduction (p. 2–3):
> "The T^{2/3} appears (rather than √T) because our mechanism is
> exploration-separated; we believe that this dependence on T is unimprovable
> for any truthful mechanism."

## Mechanism: Symmetric-Rate Clipped FPL-Bernoulli (`N = 2`)

Maintain an integer state `d : ℤ`, initialized to `d = 0`.
For a step-size parameter `η ∈ (0, 1]`, define:
- `p1 η d = 1 / (1 + exp(-η * d)) ∈ (0, 1)`
- `p2 η d = 1 / (1 + exp( η * d)) = 1 - p1 η d ∈ (0, 1)`
- `rate η d = min (p1 η d) (p2 η d) ∈ (0, 1/2]`

In each round `t`:
1. Select expert `I_t ∈ {1, 2}` with probabilities `(p1 η d, p2 η d)`.
2. Observe ONLY the selected expert's loss `l_{I_t, t} ∈ [0, 1]` (bandit feedback).
3. Draw an independent Bernoulli `Z_t ∈ {0, 1}` with probability
   `(rate η d / p_{I_t} η d) * l_{I_t, t} ∈ [0, 1]`.
4. Update `d ← d - Z_t` if `I_t = 1`, and `d ← d + Z_t` if `I_t = 2`.

## What this file proves (zero `sorry`, zero new axioms)

1. **Bandit feasibility (`rate_div_p1_mem_Icc`, `rate_div_p2_mem_Icc`)**:
   The Bernoulli update probability lies in `[0, 1]` for every `d : ℤ` and `l ∈ [0, 1]`.
2. **Exact Bandit Online IC-BI (Definition 6) (`stepExp_strictMono`,
   `valueFun_strictMono`, `bandit_online_ic_bi_round`,
   `bandit_online_ic_bi_multi`)**:
   The one-step Markov transition kernel preserves strict monotonicity in `d`
   for EVERY pair of losses `l1, l2 ∈ [0, 1]`. By backward induction, for
   every horizon `k`, every state `d : ℤ`, every realization of future opponent
   losses and outcomes, and every deviation sequence with strictly larger
   expected loss in at least one round, truthful reporting yields a strictly
   higher probability of selection at the target round `T'`.
3. **Adversarial expected regret `O(√T log T)` (`komiyama_bandit_regret_sqrt_T`)**:
   For every `T ≥ 1`, choosing `η = 1 / √T`, and every oblivious sequence of
   loss pairs `(l1_t, l2_t) ∈ [0, 1]²` of length `T`:
   `E[loss] - min(∑ l1_t, ∑ l2_t) ≤ √T * (log(1 + 3 * √T) + 2)`.
   This strictly improves the `T` exponent from `T^{2/3}` to `T^{1/2}` (up to
   a logarithmic factor) for `N = 2`.
4. **Definition 6 with explicit expert draw, product law `D`, strictly proper
   loss, and both experts (`bandit_online_ic_bi_def6_expert1`,
   `bandit_online_ic_bi_def6_expert2`)**:
   Defines the two-stage bandit draw explicitly (`banditStepExp`), proves it
   equals `stepExp`, models a strictly proper bounded loss `IsStrictlyProperLoss`
   and a finite-support round-by-round product law `RoundLaw` (allowing arbitrary
   joint dependence between outcome `o_s` and opponent report `r_opp` within each
   round), and proves strict inequality (4) for both expert 1 and expert 2.
-/

namespace KomiyamaBanditSqrtT

/-! ### Mechanism probabilities and elementary bounds -/

/-- Selection probability for expert 1 given state `d : ℤ` and step size `η`. -/
noncomputable def p1 (η : ℝ) (d : ℤ) : ℝ :=
  1 / (1 + Real.exp (-η * (d : ℝ)))

/-- Selection probability for expert 2 given state `d : ℤ` and step size `η`. -/
noncomputable def p2 (η : ℝ) (d : ℤ) : ℝ :=
  1 / (1 + Real.exp (η * (d : ℝ)))

/-- Symmetric Bernoulli update rate `min (p1 η d) (p2 η d)`. -/
noncomputable def rate (η : ℝ) (d : ℤ) : ℝ :=
  min (p1 η d) (p2 η d)

lemma p1_pos (η : ℝ) (d : ℤ) : 0 < p1 η d := by
  unfold p1
  positivity

lemma p2_pos (η : ℝ) (d : ℤ) : 0 < p2 η d := by
  unfold p2
  positivity

lemma p1_add_p2 (η : ℝ) (d : ℤ) : p1 η d + p2 η d = 1 := by
  unfold p1 p2
  have h1 : 0 < 1 + Real.exp (-η * (d : ℝ)) := by positivity
  have h2 : 0 < 1 + Real.exp (η * (d : ℝ)) := by positivity
  have hprod : Real.exp (-(η * (d : ℝ))) * Real.exp (η * (d : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [neg_mul] at h1 ⊢
  field_simp [h1.ne', h2.ne']
  nlinarith

lemma p1_lt_one (η : ℝ) (d : ℤ) : p1 η d < 1 := by
  linarith [p1_add_p2 η d, p2_pos η d]

lemma p2_lt_one (η : ℝ) (d : ℤ) : p2 η d < 1 := by
  linarith [p1_add_p2 η d, p1_pos η d]

lemma p2_eq_p1_neg (η : ℝ) (d : ℤ) : p2 η d = p1 η (-d) := by
  unfold p1 p2
  push_cast
  ring_nf

lemma p1_eq_p2_neg (η : ℝ) (d : ℤ) : p1 η d = p2 η (-d) := by
  rw [p2_eq_p1_neg]
  simp

lemma p1_mul_exp_eq_p2 (η : ℝ) (d : ℤ) :
    p1 η d * Real.exp (-η * (d : ℝ)) = p2 η d := by
  unfold p1 p2
  have h1 : 0 < 1 + Real.exp (-η * (d : ℝ)) := by positivity
  have h2 : 0 < 1 + Real.exp (η * (d : ℝ)) := by positivity
  have hprod : Real.exp (-(η * (d : ℝ))) * Real.exp (η * (d : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [neg_mul] at h1 ⊢
  field_simp [h1.ne', h2.ne']
  nlinarith

lemma p1_strictMono {η : ℝ} (hη : 0 < η) : StrictMono (p1 η) := by
  intro a b hab
  unfold p1
  have ha : 0 < 1 + Real.exp (-η * (a : ℝ)) := by positivity
  have hb : 0 < 1 + Real.exp (-η * (b : ℝ)) := by positivity
  have hlt : Real.exp (-η * (b : ℝ)) < Real.exp (-η * (a : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    have hab' : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab
    nlinarith
  exact one_div_lt_one_div_of_lt hb (by linarith)

lemma rate_pos (η : ℝ) (d : ℤ) : 0 < rate η d :=
  lt_min (p1_pos η d) (p2_pos η d)

lemma rate_le_p1 (η : ℝ) (d : ℤ) : rate η d ≤ p1 η d :=
  min_le_left _ _

lemma rate_le_p2 (η : ℝ) (d : ℤ) : rate η d ≤ p2 η d :=
  min_le_right _ _

lemma rate_neg (η : ℝ) (d : ℤ) : rate η (-d) = rate η d := by
  unfold rate
  rw [← p2_eq_p1_neg, ← p1_eq_p2_neg, min_comm]

/-- Bandit feedback feasibility: expert 1's Bernoulli flip probability is in `[0, 1]`. -/
lemma rate_div_p1_mem_Icc (η : ℝ) (d : ℤ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ (rate η d / p1 η d) * l ∧ (rate η d / p1 η d) * l ≤ 1 := by
  have hp1 : 0 < p1 η d := p1_pos η d
  have hfrac0 : 0 ≤ rate η d / p1 η d := div_nonneg (le_of_lt (rate_pos η d)) (le_of_lt hp1)
  have hfrac1 : rate η d / p1 η d ≤ 1 := (div_le_one hp1).mpr (rate_le_p1 η d)
  exact ⟨mul_nonneg hfrac0 hl0, by nlinarith⟩

/-- Bandit feedback feasibility: expert 2's Bernoulli flip probability is in `[0, 1]`. -/
lemma rate_div_p2_mem_Icc (η : ℝ) (d : ℤ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ (rate η d / p2 η d) * l ∧ (rate η d / p2 η d) * l ≤ 1 := by
  have hp2 : 0 < p2 η d := p2_pos η d
  have hfrac0 : 0 ≤ rate η d / p2 η d := div_nonneg (le_of_lt (rate_pos η d)) (le_of_lt hp2)
  have hfrac1 : rate η d / p2 η d ≤ 1 := (div_le_one hp2).mpr (rate_le_p2 η d)
  exact ⟨mul_nonneg hfrac0 hl0, by nlinarith⟩

lemma rate_eq_p2_of_nonneg {η : ℝ} (hη : 0 < η) {d : ℤ} (hd : 0 ≤ d) :
    rate η d = p2 η d := by
  apply min_eq_right
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold p1 p2
  have h1 : 0 < 1 + Real.exp (-η * (d : ℝ)) := by positivity
  have hle : Real.exp (-η * (d : ℝ)) ≤ Real.exp (η * (d : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact one_div_le_one_div_of_le h1 (by linarith)

lemma rate_eq_p1_of_nonpos {η : ℝ} (hη : 0 < η) {d : ℤ} (hd : d ≤ 0) :
    rate η d = p1 η d := by
  apply min_eq_left
  have hd' : (d : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hd
  unfold p1 p2
  have h2 : 0 < 1 + Real.exp (η * (d : ℝ)) := by positivity
  have hle : Real.exp (η * (d : ℝ)) ≤ Real.exp (-η * (d : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact one_div_le_one_div_of_le h2 (by linarith)

lemma rate_le_half (η : ℝ) (d : ℤ) : rate η d ≤ 1 / 2 := by
  have hsum := p1_add_p2 η d
  have h1 := rate_le_p1 η d
  have h2 := rate_le_p2 η d
  linarith

lemma rate_lt_half_of_ne_zero {η : ℝ} (hη : 0 < η) {d : ℤ} (hd : d ≠ 0) :
    rate η d < 1 / 2 := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hrate := rate_eq_p1_of_nonpos hη (le_of_lt hneg)
    rw [hrate]
    unfold p1
    have hd' : (d : ℝ) < 0 := Int.cast_lt.mpr hneg
    have hexp : 1 < Real.exp (-η * (d : ℝ)) := Real.one_lt_exp_iff.mpr (by nlinarith)
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < 1 + Real.exp (-η * (d : ℝ)))
    linarith
  · have hrate := rate_eq_p2_of_nonneg hη (le_of_lt hpos)
    rw [hrate]
    unfold p2
    have hd' : (0 : ℝ) < (d : ℝ) := Int.cast_lt.mpr hpos
    have hexp : 1 < Real.exp (η * (d : ℝ)) := Real.one_lt_exp_iff.mpr (by nlinarith)
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < 1 + Real.exp (η * (d : ℝ)))
    linarith

lemma rate_add_rate_succ_lt_one {η : ℝ} (hη : 0 < η) (d : ℤ) :
    rate η (d + 1) + rate η d < 1 := by
  by_cases hd : d = 0
  · subst hd
    have h1 : rate η 1 < 1 / 2 := rate_lt_half_of_ne_zero hη (by decide)
    have h0 : rate η 0 ≤ 1 / 2 := rate_le_half η 0
    have h01 : (0 : ℤ) + 1 = 1 := by decide
    rw [h01]
    linarith
  · have h0 : rate η d < 1 / 2 := rate_lt_half_of_ne_zero hη hd
    have h1 : rate η (d + 1) ≤ 1 / 2 := rate_le_half η (d + 1)
    linarith

/-! ### Exact one-step Markov kernel and Bandit Online IC-BI (Definition 6) -/

/-- Expected value of `f(D')` after one round from state `d` under losses `(l1, l2)`. -/
noncomputable def stepExp (η l1 l2 : ℝ) (f : ℤ → ℝ) (d : ℤ) : ℝ :=
  rate η d * l2 * f (d + 1) + rate η d * l1 * f (d - 1) +
    (1 - rate η d * (l1 + l2)) * f d

lemma stepExp_mono_f {η l1 l2 : ℝ} (hl10 : 0 ≤ l1) (hl11 : l1 ≤ 1)
    (hl20 : 0 ≤ l2) (hl21 : l2 ≤ 1) {f g : ℤ → ℝ}
    (hfg : ∀ d, f d ≤ g d) (d : ℤ) :
    stepExp η l1 l2 f d ≤ stepExp η l1 l2 g d := by
  unfold stepExp
  have hr : 0 ≤ rate η d := le_of_lt (rate_pos η d)
  have hr_half : rate η d ≤ 1 / 2 := rate_le_half η d
  have hstay : 0 ≤ 1 - rate η d * (l1 + l2) := by nlinarith
  have hup : 0 ≤ rate η d * l2 := mul_nonneg hr hl20
  have hdn : 0 ≤ rate η d * l1 := mul_nonneg hr hl10
  nlinarith [hfg (d + 1), hfg (d - 1), hfg d]

/-- One-step strict stochastic dominance: `stepExp` preserves strict monotonicity
for all `l1, l2 ∈ [0, 1]`. -/
theorem stepExp_strictMono {η l1 l2 : ℝ} (hη : 0 < η)
    (hl10 : 0 ≤ l1) (hl11 : l1 ≤ 1) (hl20 : 0 ≤ l2) (hl21 : l2 ≤ 1)
    {f : ℤ → ℝ} (hf : StrictMono f) :
    StrictMono (stepExp η l1 l2 f) := by
  refine strictMono_int_of_lt_succ fun d => ?_
  have hdiff :
      stepExp η l1 l2 f (d + 1) - stepExp η l1 l2 f d =
        (1 - rate η (d + 1) * l1 - rate η d * l2) * (f (d + 1) - f d) +
        rate η (d + 1) * l2 * (f (d + 2) - f (d + 1)) +
        rate η d * l1 * (f d - f (d - 1)) := by
    unfold stepExp
    have hsub : (d + 1 : ℤ) - 1 = d := by omega
    have hadd : (d + 1 : ℤ) + 1 = d + 2 := by omega
    rw [hsub, hadd]
    ring
  have hgap : 0 < f (d + 1) - f d := sub_pos.mpr (hf (by omega))
  have hgap_up : 0 ≤ f (d + 2) - f (d + 1) := le_of_lt (sub_pos.mpr (hf (by omega)))
  have hgap_dn : 0 ≤ f d - f (d - 1) := le_of_lt (sub_pos.mpr (hf (by omega)))
  have hr_sum : rate η (d + 1) + rate η d < 1 := rate_add_rate_succ_lt_one hη d
  have hr1 : 0 < rate η (d + 1) := rate_pos η (d + 1)
  have hr0 : 0 < rate η d := rate_pos η d
  have hcoef : 0 < 1 - rate η (d + 1) * l1 - rate η d * l2 := by nlinarith
  have hterm1 : 0 < (1 - rate η (d + 1) * l1 - rate η d * l2) * (f (d + 1) - f d) :=
    mul_pos hcoef hgap
  have hterm2 : 0 ≤ rate η (d + 1) * l2 * (f (d + 2) - f (d + 1)) :=
    mul_nonneg (mul_nonneg (le_of_lt hr1) hl20) hgap_up
  have hterm3 : 0 ≤ rate η d * l1 * (f d - f (d - 1)) :=
    mul_nonneg (mul_nonneg (le_of_lt hr0) hl10) hgap_dn
  linarith

/-- Multi-step selection probability `P(I_{t+k} = 1 | D_t = d)` under loss sequence `losses`. -/
noncomputable def valueFun (η : ℝ) : List (ℝ × ℝ) → ℤ → ℝ
  | [], d => p1 η d
  | (l1, l2) :: rest, d => stepExp η l1 l2 (valueFun η rest) d

/-- Exact backward induction: for every horizon `losses`, `valueFun` is strictly
increasing in the state `d : ℤ`. -/
theorem valueFun_strictMono {η : ℝ} (hη : 0 < η) :
    ∀ losses : List (ℝ × ℝ),
      (∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      StrictMono (valueFun η losses)
  | [], _ => p1_strictMono hη
  | (l1, l2) :: rest, h => by
    have hh := h (l1, l2) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact stepExp_strictMono hη hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (valueFun_strictMono hη rest hrest)

/-- Single-round strict truthfulness (expert 1): for any strictly increasing
continuation value `V`, any state `d : ℤ`, and any opponent loss `l2`, a strictly
lower expected loss `el1_true < el1_dev` strictly raises `stepExp`. -/
theorem bandit_online_ic_bi_round {η el1_true el1_dev l2 : ℝ}
    {V : ℤ → ℝ} (hV : StrictMono V) (d : ℤ) (hlt : el1_true < el1_dev) :
    stepExp η el1_dev l2 V d < stepExp η el1_true l2 V d := by
  have hdiff :
      stepExp η el1_true l2 V d - stepExp η el1_dev l2 V d =
        rate η d * (el1_dev - el1_true) * (V d - V (d - 1)) := by
    unfold stepExp
    ring
  have hr : 0 < rate η d := rate_pos η d
  have hgap : 0 < V d - V (d - 1) := sub_pos.mpr (hV (by omega))
  have hel : 0 < el1_dev - el1_true := sub_pos.mpr hlt
  linarith [mul_pos (mul_pos hr hel) hgap]

/-- Multi-round strict truthfulness (Bandit Online IC-BI, expert 1):
for any horizon `losses_true`, `losses_dev` with matching opponent losses `l2`,
every round having `el1_true ≤ el1_dev`, and at least one round having strict
`<`, truthful reporting strictly raises `P(I_{T'} = 1 | D_t = d)`. -/
theorem bandit_online_ic_bi_multi {η : ℝ} (hη : 0 < η) :
    ∀ (l_true l_dev : List (ℝ × ℝ)) (hlen : l_true.length = l_dev.length),
      (∀ p ∈ l_true, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      (∀ p ∈ l_dev, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      (∀ (i : ℕ) (hi : i < l_true.length),
        (l_true.get ⟨i, hi⟩).2 = (l_dev.get ⟨i, by omega⟩).2 ∧
        (l_true.get ⟨i, hi⟩).1 ≤ (l_dev.get ⟨i, by omega⟩).1) →
      (∃ (i : ℕ) (hi : i < l_true.length),
        (l_true.get ⟨i, hi⟩).1 < (l_dev.get ⟨i, by omega⟩).1) →
      ∀ d : ℤ, valueFun η l_dev d < valueFun η l_true d
  | [], [], _, _, _, _, ⟨i, hi, _⟩, _ => by simp at hi
  | (t1, t2) :: rt, (d1, d2) :: rd, hlen, ht, hd, hle, hlt, d => by
    have hlen_r : rt.length = rd.length := by simpa using hlen
    have ht_head := ht (t1, t2) (by simp)
    have hd_head := hd (d1, d2) (by simp)
    have ht_rest : ∀ p ∈ rt, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => ht p (List.mem_cons_of_mem _ hp)
    have hd_rest : ∀ p ∈ rd, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => hd p (List.mem_cons_of_mem _ hp)
    have h0 := hle 0 (by simp)
    have ht2_eq : t2 = d2 := h0.1
    have ht1_le : t1 ≤ d1 := h0.2
    have hle_rest : ∀ (i : ℕ) (hi : i < rt.length),
        (rt.get ⟨i, hi⟩).2 = (rd.get ⟨i, by omega⟩).2 ∧
        (rt.get ⟨i, hi⟩).1 ≤ (rd.get ⟨i, by omega⟩).1 :=
      fun i hi => hle (i + 1) (by simp; omega)
    have hV_true_mono : StrictMono (valueFun η rt) := valueFun_strictMono hη rt ht_rest
    -- First show pointwise weak inequality on the tail
    have htail_le : ∀ x : ℤ, valueFun η rd x ≤ valueFun η rt x := by
      have aux : ∀ (a b : List (ℝ × ℝ)) (hlb : a.length = b.length),
          (∀ p ∈ a, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
          (∀ p ∈ b, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
          (∀ (i : ℕ) (hi : i < a.length),
            (a.get ⟨i, hi⟩).2 = (b.get ⟨i, by omega⟩).2 ∧
            (a.get ⟨i, hi⟩).1 ≤ (b.get ⟨i, by omega⟩).1) →
          ∀ x : ℤ, valueFun η b x ≤ valueFun η a x := by
        intro a
        induction a with
        | nil =>
          intro b hlb _ _ _ x
          cases b with
          | nil => exact le_rfl
          | cons _ _ => simp at hlb
        | cons pa ra iha =>
          intro b hlb ha hb hleb x
          cases b with
          | nil => simp at hlb
          | cons pb rb =>
            have hlb_r : ra.length = rb.length := by simpa using hlb
            have ha_h := ha pa (by simp)
            have hb_h := hb pb (by simp)
            have h0' := hleb 0 (by simp)
            have htail' := iha rb hlb_r
              (fun p hp => ha p (List.mem_cons_of_mem _ hp))
              (fun p hp => hb p (List.mem_cons_of_mem _ hp))
              (fun i hi => hleb (i + 1) (by simp; omega))
            have hmono_ra := valueFun_strictMono hη ra (fun p hp => ha p (List.mem_cons_of_mem _ hp))
            calc valueFun η (pb :: rb) x
                = stepExp η pb.1 pb.2 (valueFun η rb) x := rfl
              _ ≤ stepExp η pb.1 pb.2 (valueFun η ra) x :=
                  stepExp_mono_f hb_h.1 hb_h.2.1 hb_h.2.2.1 hb_h.2.2.2 htail' x
              _ = stepExp η pb.1 pa.2 (valueFun η ra) x := by
                  have : pa.2 = pb.2 := h0'.1
                  rw [this]
              _ ≤ stepExp η pa.1 pa.2 (valueFun η ra) x := by
                  have hle0 : pa.1 ≤ pb.1 := h0'.2
                  rcases eq_or_lt_of_le hle0 with heq | hstrict
                  · rw [heq]
                  · exact le_of_lt (bandit_online_ic_bi_round hmono_ra x hstrict)
      exact aux rt rd hlen_r ht_rest hd_rest hle_rest
    rw [← ht2_eq]
    rcases hlt with ⟨i, hi, hstrict⟩
    cases i with
    | zero =>
      have hstrict0 : t1 < d1 := hstrict
      calc valueFun η ((d1, t2) :: rd) d
          = stepExp η d1 t2 (valueFun η rd) d := rfl
        _ ≤ stepExp η d1 t2 (valueFun η rt) d :=
            stepExp_mono_f hd_head.1 hd_head.2.1 ht_head.2.2.1 ht_head.2.2.2 htail_le d
        _ < stepExp η t1 t2 (valueFun η rt) d :=
            bandit_online_ic_bi_round hV_true_mono d hstrict0
    | succ j =>
      have hj : j < rt.length := by simpa using hi
      have htail_strict : ∀ x : ℤ, valueFun η rd x < valueFun η rt x :=
        bandit_online_ic_bi_multi hη rt rd hlen_r ht_rest hd_rest hle_rest ⟨j, hj, hstrict⟩
      -- Stay probability at d is strictly positive: 1 - rate * (d1 + t2) > 0 since rate ≤ 1/2
      have hstep_strict :
          stepExp η d1 t2 (valueFun η rd) d < stepExp η d1 t2 (valueFun η rt) d := by
        unfold stepExp
        have hr : 0 < rate η d := rate_pos η d
        have h1 := htail_strict (d + 1)
        have h2 := htail_strict (d - 1)
        have h3 := htail_strict d
        have hstay_nn : 0 ≤ 1 - rate η d * (d1 + t2) := by
          nlinarith [rate_le_half η d, hd_head.2.1, ht_head.2.2.2]
        by_cases hd0 : d = 0
        · subst hd0
          have h10 := htail_strict 1
          have hm10 := htail_strict (-1)
          have h00 := htail_strict 0
          have hstay_pos_or : 0 < 1 - rate η 0 * (d1 + t2) ∨ (0 < d1) := by
            by_contra hcon
            push Not at hcon
            have : d1 = 0 := le_antisymm hcon.2 hd_head.1
            have : rate η 0 * (d1 + t2) ≤ 1 / 2 := by nlinarith [rate_le_half η 0, ht_head.2.2.2]
            linarith
          rcases hstay_pos_or with hsp | hd1p
          · nlinarith [mul_nonneg (le_of_lt hr) ht_head.2.2.1, mul_nonneg (le_of_lt hr) hd_head.1]
          · nlinarith [mul_nonneg (le_of_lt hr) ht_head.2.2.1, mul_pos hr hd1p]
        · have hlt_half := rate_lt_half_of_ne_zero hη hd0
          have hsp : 0 < 1 - rate η d * (d1 + t2) := by nlinarith [hd_head.2.1, ht_head.2.2.2]
          nlinarith [mul_nonneg (le_of_lt hr) ht_head.2.2.1, mul_nonneg (le_of_lt hr) hd_head.1]
      calc valueFun η ((d1, t2) :: rd) d
          = stepExp η d1 t2 (valueFun η rd) d := rfl
        _ < stepExp η d1 t2 (valueFun η rt) d := hstep_strict
        _ ≤ stepExp η t1 t2 (valueFun η rt) d := by
            rcases eq_or_lt_of_le ht1_le with heq | hs
            · rw [heq]
            · exact le_of_lt (bandit_online_ic_bi_round hV_true_mono d hs)

/-! ### Exact adversarial regret bound `O(√T log T)` -/

/-- Exact Lyapunov potential for bounding expected loss minus arm 1's loss. -/
noncomputable def gPot (η : ℝ) (d : ℤ) : ℝ :=
  if 0 ≤ d then (d : ℝ) else (1 - Real.exp (-η * (d : ℝ))) / η

/-- Symmetric exponential potential for bounding `E[|D_T|]`. -/
noncomputable def phiPot (η : ℝ) (d : ℤ) : ℝ :=
  |(d : ℝ)| + (Real.exp (η * |(d : ℝ)|) - 1) / η

lemma gPot_le_abs {η : ℝ} (hη : 0 < η) (d : ℤ) : gPot η d ≤ |(d : ℝ)| := by
  unfold gPot
  split_ifs with hd
  · have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [abs_of_nonneg hd']
  · have hd' : (d : ℝ) < 0 := Int.cast_lt.mpr (lt_of_not_ge hd)
    have hnonpos : (1 - Real.exp (-η * (d : ℝ))) / η ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · have hexp : 1 ≤ Real.exp (-η * (d : ℝ)) := Real.one_le_exp (by nlinarith)
        linarith
      · exact le_of_lt hη
    linarith [abs_nonneg (d : ℝ)]

lemma exp_div_sub_one_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Real.exp η - 1) / η - 1 ≤ η := by
  have hbound : Real.exp η ≤ 1 + η + η ^ 2 := by
    have h := Real.exp_bound (x := η) (by rw [abs_of_pos hη0]; exact hη1) (n := 2) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, η ^ m / (m.factorial : ℝ) = 1 + η := by
      simp [Finset.sum_range_succ]
    rw [hsum] at h
    have hle := (abs_le.mp h).2
    norm_num at hle
    nlinarith [pow_nonneg (le_of_lt hη0) 2]
  have := (div_le_iff₀ hη0).mpr (by nlinarith : Real.exp η - 1 ≤ (1 + η) * η)
  linarith

lemma one_sub_one_sub_exp_neg_div_le_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    1 - (1 - Real.exp (-η)) / η ≤ η := by
  have hbound : Real.exp (-η) ≤ 1 - η + η ^ 2 := by
    have h := Real.exp_bound (x := -η) (by rw [abs_neg, abs_of_pos hη0]; exact hη1) (n := 2) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, (-η) ^ m / (m.factorial : ℝ) = 1 - η := by
      simp [Finset.sum_range_succ]
      ring
    rw [hsum] at h
    have hle := (abs_le.mp h).2
    norm_num at hle
    nlinarith [pow_nonneg (le_of_lt hη0) 2]
  have := (le_div_iff₀ hη0).mpr (by nlinarith : (1 - η) * η ≤ 1 - Real.exp (-η))
  linarith

lemma exp_neg_ge_one_sub (η : ℝ) : 1 - η ≤ Real.exp (-η) := by
  linarith [Real.add_one_le_exp (-η)]

lemma exp_ge_one_add (η : ℝ) : 1 + η ≤ Real.exp η := by
  linarith [Real.add_one_le_exp η]

/-- One-step drift inequality for the Lyapunov potential `gPot`:
`algLoss - l1 ≤ E[gPot(D') - gPot(d)] + 2 * η`. -/
theorem exp_step_gPot_bound {η l1 l2 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hl10 : 0 ≤ l1) (hl11 : l1 ≤ 1) (hl20 : 0 ≤ l2) (hl21 : l2 ≤ 1) (d : ℤ) :
    p1 η d * l1 + p2 η d * l2 - l1 ≤
      stepExp η l1 l2 (gPot η) d - gPot η d + 2 * η := by
  have hloss : p1 η d * l1 + p2 η d * l2 - l1 = p2 η d * (l2 - l1) := by
    have := p1_add_p2 η d
    nlinarith
  rw [hloss]
  have hstep : stepExp η l1 l2 (gPot η) d - gPot η d =
      rate η d * l2 * (gPot η (d + 1) - gPot η d) +
      rate η d * l1 * (gPot η (d - 1) - gPot η d) := by
    unfold stepExp
    ring
  rw [hstep]
  by_cases hpos : 1 ≤ d
  · -- Case 1: d ≥ 1 (exact equality with zero error!)
    have hd0 : 0 ≤ d := by omega
    have hdp : 0 ≤ d + 1 := by omega
    have hdm : 0 ≤ d - 1 := by omega
    rw [rate_eq_p2_of_nonneg hη0 hd0]
    simp only [gPot, hd0, hdp, hdm, ↓reduceIte]
    push_cast
    linarith
  · by_cases hzero : d = 0
    · -- Case 2: d = 0
      subst hzero
      have hrate : rate η 0 = p2 η 0 := rate_eq_p2_of_nonneg hη0 le_rfl
      rw [hrate]
      have hg0 : gPot η 0 = 0 := by simp [gPot]
      have hg1 : gPot η 1 = 1 := by simp [gPot]
      have hgm1 : gPot η (-1) = (1 - Real.exp η) / η := by
        simp [gPot]
      rw [show (0 : ℤ) + 1 = 1 by decide, show (0 : ℤ) - 1 = -1 by decide, hg0, hg1, hgm1]
      have hup : (Real.exp η - 1) / η - 1 ≤ η := exp_div_sub_one_le hη0 hη1
      have hlow : 0 ≤ (Real.exp η - 1) / η - 1 := by
        have h1 : (1 : ℝ) ≤ (Real.exp η - 1) / η :=
          (le_div_iff₀ hη0).mpr (by linarith [exp_ge_one_add η])
        linarith
      have hp2_le : p2 η 0 ≤ 1 := le_of_lt (p2_lt_one η 0)
      have hp2_pos : 0 < p2 η 0 := p2_pos η 0
      have heq_neg : (1 - Real.exp η) / η = -((Real.exp η - 1) / η) := by ring
      rw [heq_neg]
      have hmid : p2 η 0 * (l2 - l1) - (p2 η 0 * l2 * (1 - 0) + p2 η 0 * l1 * (-((Real.exp η - 1) / η) - 0)) =
          p2 η 0 * l1 * ((Real.exp η - 1) / η - 1) := by ring
      have hbound_mid : p2 η 0 * l1 * ((Real.exp η - 1) / η - 1) ≤ 2 * η := by
        have h1 : p2 η 0 * l1 ≤ 1 := by nlinarith
        have h2 : 0 ≤ p2 η 0 * l1 := mul_nonneg (le_of_lt hp2_pos) hl10
        nlinarith
      linarith
    · -- Case 3: d ≤ -1
      have hneg : d ≤ -1 := by omega
      have hdp_nonpos : d + 1 ≤ 0 := by omega
      have hdm_neg : ¬ (0 ≤ d - 1) := by omega
      have hd_neg : ¬ (0 ≤ d) := by omega
      have hg_d : gPot η d = (1 - Real.exp (-η * (d : ℝ))) / η := by simp [gPot, hd_neg]
      have hg_dm : gPot η (d - 1) = (1 - Real.exp (-η * ((d : ℝ) - 1))) / η := by
        unfold gPot
        rw [ite_eq_right hdm_neg]
        push_cast
        rfl
      have hg_dp : gPot η (d + 1) = (1 - Real.exp (-η * ((d : ℝ) + 1))) / η := by
        unfold gPot
        split_ifs with h
        · have heq : d + 1 = 0 := by omega
          have hd_eq : d = -1 := by omega
          subst hd_eq; simp
        · push_cast; rfl
      rw [rate_eq_p1_of_nonpos hη0 (by omega : d ≤ 0), hg_d, hg_dm, hg_dp]
      have hexp_p : Real.exp (-η * ((d : ℝ) + 1)) = Real.exp (-η * (d : ℝ)) * Real.exp (-η) := by
        rw [← Real.exp_add]; ring_nf
      have hexp_m : Real.exp (-η * ((d : ℝ) - 1)) = Real.exp (-η * (d : ℝ)) * Real.exp η := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_p, hexp_m]
      have hdp_diff :
          (1 - Real.exp (-η * (d : ℝ)) * Real.exp (-η)) / η - (1 - Real.exp (-η * (d : ℝ))) / η =
            Real.exp (-η * (d : ℝ)) * ((1 - Real.exp (-η)) / η) := by ring
      have hdm_diff :
          (1 - Real.exp (-η * (d : ℝ)) * Real.exp η) / η - (1 - Real.exp (-η * (d : ℝ))) / η =
            -Real.exp (-η * (d : ℝ)) * ((Real.exp η - 1) / η) := by ring
      rw [hdp_diff, hdm_diff]
      have hmul_p2 : p1 η d * Real.exp (-η * (d : ℝ)) = p2 η d := p1_mul_exp_eq_p2 η d
      have hsimp :
          p1 η d * l2 * (Real.exp (-η * (d : ℝ)) * ((1 - Real.exp (-η)) / η)) +
          p1 η d * l1 * (-Real.exp (-η * (d : ℝ)) * ((Real.exp η - 1) / η)) =
            p2 η d * (l2 * ((1 - Real.exp (-η)) / η) - l1 * ((Real.exp η - 1) / η)) := by
        calc _ = (p1 η d * Real.exp (-η * (d : ℝ))) *
                (l2 * ((1 - Real.exp (-η)) / η) - l1 * ((Real.exp η - 1) / η)) := by ring
          _ = p2 η d * (l2 * ((1 - Real.exp (-η)) / η) - l1 * ((Real.exp η - 1) / η)) := by
              rw [hmul_p2]
      rw [hsimp]
      have hA_le : 1 - (1 - Real.exp (-η)) / η ≤ η := one_sub_one_sub_exp_neg_div_le_eta hη0 hη1
      have hA_ge : 0 ≤ 1 - (1 - Real.exp (-η)) / η := by
        have h1 : (1 - Real.exp (-η)) / η ≤ 1 :=
          (div_le_iff₀ hη0).mpr (by linarith [exp_neg_ge_one_sub η])
        linarith
      have hB_le : (Real.exp η - 1) / η - 1 ≤ η := exp_div_sub_one_le hη0 hη1
      have hB_ge : 0 ≤ (Real.exp η - 1) / η - 1 := by
        have h1 : (1 : ℝ) ≤ (Real.exp η - 1) / η :=
          (le_div_iff₀ hη0).mpr (by linarith [exp_ge_one_add η])
        linarith
      have hp2_le : p2 η d ≤ 1 := le_of_lt (p2_lt_one η d)
      have hp2_pos : 0 < p2 η d := p2_pos η d
      have hdiff_g : p2 η d * (l2 - l1) -
          p2 η d * (l2 * ((1 - Real.exp (-η)) / η) - l1 * ((Real.exp η - 1) / η)) =
          p2 η d * (l2 * (1 - (1 - Real.exp (-η)) / η) + l1 * ((Real.exp η - 1) / η - 1)) := by ring
      have hinner : l2 * (1 - (1 - Real.exp (-η)) / η) + l1 * ((Real.exp η - 1) / η - 1) ≤ 2 * η := by
        nlinarith
      have hinner_nn : 0 ≤ l2 * (1 - (1 - Real.exp (-η)) / η) + l1 * ((Real.exp η - 1) / η - 1) := by
        nlinarith
      have houter : p2 η d * (l2 * (1 - (1 - Real.exp (-η)) / η) + l1 * ((Real.exp η - 1) / η - 1)) ≤ 2 * η := by
        nlinarith
      linarith

/-- One-step drift inequality for the symmetric potential `phiPot`:
`E[phiPot(D') - phiPot(d)] ≤ 3`. -/
theorem exp_step_phiPot_bound {η l1 l2 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hl10 : 0 ≤ l1) (hl11 : l1 ≤ 1) (hl20 : 0 ≤ l2) (hl21 : l2 ≤ 1) (d : ℤ) :
    stepExp η l1 l2 (phiPot η) d - phiPot η d ≤ 3 := by
  have hstep : stepExp η l1 l2 (phiPot η) d - phiPot η d =
      rate η d * l2 * (phiPot η (d + 1) - phiPot η d) +
      rate η d * l1 * (phiPot η (d - 1) - phiPot η d) := by
    unfold stepExp
    ring
  rw [hstep]
  have he_le : (Real.exp η - 1) / η ≤ 2 := by
    have := exp_div_sub_one_le hη0 hη1
    linarith
  have hphi_sym : ∀ x : ℤ, phiPot η (-x) = phiPot η x := by
    intro x
    unfold phiPot
    simp
  have hpos_case : ∀ k : ℤ, 1 ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      rate η k * b * (phiPot η (k + 1) - phiPot η k) +
      rate η k * a * (phiPot η (k - 1) - phiPot η k) ≤ 3 := by
    intro k hk a b ha0 _ hb0 hb1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
    have hkp : (0 : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k + 1 by omega)
    have hkm : (0 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k - 1 by omega)
    have hdiff_up : phiPot η (k + 1) - phiPot η k =
        1 + Real.exp (η * (k : ℝ)) * ((Real.exp η - 1) / η) := by
      unfold phiPot
      rw [abs_of_nonneg hk0, abs_of_nonneg hkp]
      push_cast
      have : Real.exp (η * ((k : ℝ) + 1)) = Real.exp (η * (k : ℝ)) * Real.exp η := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    have hdiff_dn : phiPot η (k - 1) - phiPot η k ≤ 0 := by
      unfold phiPot
      rw [abs_of_nonneg hk0, abs_of_nonneg hkm]
      push_cast
      have hle : Real.exp (η * ((k : ℝ) - 1)) ≤ Real.exp (η * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have := div_le_div_of_nonneg_right (by linarith : Real.exp (η * ((k : ℝ) - 1)) - 1 ≤ Real.exp (η * (k : ℝ)) - 1) (le_of_lt hη0)
      linarith
    have hrate : rate η k = 1 / (1 + Real.exp (η * (k : ℝ))) := by
      rw [rate_eq_p2_of_nonneg hη0 (by omega)]; rfl
    have hden_pos : 0 < 1 + Real.exp (η * (k : ℝ)) := by positivity
    have hterm_dn : rate η k * a * (phiPot η (k - 1) - phiPot η k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (rate_pos η k)) ha0) hdiff_dn
    have hterm_up_pos : 0 ≤ phiPot η (k + 1) - phiPot η k := by
      rw [hdiff_up]
      have : 0 ≤ (Real.exp η - 1) / η :=
        div_nonneg (by linarith [exp_ge_one_add η]) (le_of_lt hη0)
      have : 0 ≤ Real.exp (η * (k : ℝ)) := le_of_lt (Real.exp_pos _)
      nlinarith
    have hterm_up : rate η k * b * (phiPot η (k + 1) - phiPot η k) ≤ 2 := by
      have hb_step : rate η k * b * (phiPot η (k + 1) - phiPot η k) ≤
          rate η k * (phiPot η (k + 1) - phiPot η k) := by
        have hrk : 0 ≤ rate η k := le_of_lt (rate_pos η k)
        nlinarith [mul_nonneg hrk hterm_up_pos]
      rw [hrate, hdiff_up] at hb_step ⊢
      have hfrac : (1 / (1 + Real.exp (η * (k : ℝ)))) *
          (1 + Real.exp (η * (k : ℝ)) * ((Real.exp η - 1) / η)) ≤ 2 := by
        have hexp_pos : 0 < Real.exp (η * (k : ℝ)) := Real.exp_pos _
        rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
        nlinarith
      linarith
    linarith
  by_cases hpos : 1 ≤ d
  · exact hpos_case d hpos l1 l2 hl10 hl11 hl20 hl21
  · by_cases hzero : d = 0
    · subst hzero
      have hphi0 : phiPot η 0 = 0 := by simp [phiPot]
      have hphi1 : phiPot η 1 = 1 + (Real.exp η - 1) / η := by
        unfold phiPot; simp
      have hphim1 : phiPot η (-1) = phiPot η 1 := by
        simpa using hphi_sym 1
      rw [show (0 : ℤ) + 1 = 1 by decide, show (0 : ℤ) - 1 = -1 by decide, hphim1, hphi0, hphi1]
      have hr_le : rate η 0 ≤ 1 / 2 := rate_le_half η 0
      have hr_pos : 0 < rate η 0 := rate_pos η 0
      have h1_nonneg : 0 ≤ 1 + (Real.exp η - 1) / η := by
        have := div_nonneg (by linarith [exp_ge_one_add η] : 0 ≤ Real.exp η - 1) (le_of_lt hη0)
        linarith
      have hsum_le : rate η 0 * l2 + rate η 0 * l1 ≤ 1 := by nlinarith
      have h1_le3 : 1 + (Real.exp η - 1) / η ≤ 3 := by linarith
      nlinarith
    · -- d ≤ -1: reduce to positive case by symmetry k = -d
      have hk : 1 ≤ -d := by omega
      have h := hpos_case (-d) hk l2 l1 hl20 hl21 hl10 hl11
      have h1 : rate η (-d) = rate η d := rate_neg η d
      have h2 : phiPot η (-d + 1) = phiPot η (d - 1) := by
        rw [← hphi_sym (-d + 1)]; ring_nf
      have h3 : phiPot η (-d - 1) = phiPot η (d + 1) := by
        rw [← hphi_sym (-d - 1)]; ring_nf
      rw [h1, h2, h3, hphi_sym d] at h
      linarith

/-! ### Recursive finite-horizon expectation and main regret theorem -/

/-- Expected cumulative loss of the mechanism over `losses` starting at state `d`. -/
noncomputable def execLoss (η : ℝ) : List (ℝ × ℝ) → ℤ → ℝ
  | [], _ => 0
  | (l1, l2) :: rest, d =>
      (p1 η d * l1 + p2 η d * l2) + stepExp η l1 l2 (execLoss η rest) d

/-- Expected final value `E[f(D_T)]` after running `losses` starting at state `d`. -/
noncomputable def execFinal (η : ℝ) : List (ℝ × ℝ) → (ℤ → ℝ) → ℤ → ℝ
  | [], f, d => f d
  | (l1, l2) :: rest, f, d => stepExp η l1 l2 (execFinal η rest f) d

/-- Cumulative loss of expert 1 over `losses`. -/
def sumL1 : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (l1, _) :: rest => l1 + sumL1 rest

/-- Cumulative loss of expert 2 over `losses`. -/
def sumL2 : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (_, l2) :: rest => l2 + sumL2 rest

lemma stepExp_const (η l1 l2 c : ℝ) (d : ℤ) :
    stepExp η l1 l2 (fun _ => c) d = c := by
  unfold stepExp
  ring

lemma stepExp_add (η l1 l2 : ℝ) (f g : ℤ → ℝ) (d : ℤ) :
    stepExp η l1 l2 (fun x => f x + g x) d =
      stepExp η l1 l2 f d + stepExp η l1 l2 g d := by
  unfold stepExp
  ring

lemma stepExp_sub (η l1 l2 : ℝ) (f g : ℤ → ℝ) (d : ℤ) :
    stepExp η l1 l2 (fun x => f x - g x) d =
      stepExp η l1 l2 f d - stepExp η l1 l2 g d := by
  unfold stepExp
  ring

lemma execFinal_sub (η : ℝ) :
    ∀ (losses : List (ℝ × ℝ)) (f g : ℤ → ℝ) (d : ℤ),
      execFinal η losses (fun x => f x - g x) d =
        execFinal η losses f d - execFinal η losses g d
  | [], _, _, _ => rfl
  | (l1, l2) :: rest, f, g, d => by
    simp only [execFinal]
    have h := funext (execFinal_sub η rest f g)
    rw [h, stepExp_sub]

lemma execFinal_mono {η : ℝ} :
    ∀ (losses : List (ℝ × ℝ)),
      (∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      ∀ {f g : ℤ → ℝ}, (∀ x, f x ≤ g x) →
      ∀ d : ℤ, execFinal η losses f d ≤ execFinal η losses g d
  | [], _, _, _, hfg, d => hfg d
  | (l1, l2) :: rest, h, _, _, hfg, d => by
    have hh := h (l1, l2) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact stepExp_mono_f hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
      (execFinal_mono rest hrest hfg) d

/-- Telescoping regret bound against expert 1. -/
theorem execLoss_sub_sumL1_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ (losses : List (ℝ × ℝ)),
      (∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      ∀ d : ℤ,
        execLoss η losses d - sumL1 losses ≤
          execFinal η losses (gPot η) d - gPot η d + 2 * η * (losses.length : ℝ)
  | [], _, d => by simp [execLoss, sumL1, execFinal]
  | (l1, l2) :: rest, h, d => by
    have hh := h (l1, l2) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := fun x => execLoss_sub_sumL1_le hη0 hη1 rest hrest x
    have hmono := stepExp_mono_f (η := η) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 ih d
    have hconst : stepExp η l1 l2
        (fun x => execFinal η rest (gPot η) x - gPot η x + 2 * η * (rest.length : ℝ)) d =
        stepExp η l1 l2 (execFinal η rest (gPot η)) d -
        stepExp η l1 l2 (gPot η) d + 2 * η * (rest.length : ℝ) := by
      rw [stepExp_add, stepExp_sub, stepExp_const]
    have hleft : stepExp η l1 l2 (fun x => execLoss η rest x - sumL1 rest) d =
        stepExp η l1 l2 (execLoss η rest) d - sumL1 rest := by
      rw [stepExp_sub, stepExp_const]
    rw [hleft, hconst] at hmono
    have hstep_g := exp_step_gPot_bound hη0 hη1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 d
    simp only [execLoss, sumL1, execFinal, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Symmetry of the mechanism under swapping experts `(l1, l2) ↦ (l2, l1)` and `d ↦ -d`. -/
lemma execLoss_swap (η : ℝ) :
    ∀ (losses : List (ℝ × ℝ)) (d : ℤ),
      execLoss η (losses.map Prod.swap) (-d) = execLoss η losses d
  | [], _ => rfl
  | (l1, l2) :: rest, d => by
    simp only [List.map_cons, Prod.swap_prod_mk, execLoss]
    have h1 : p1 η (-d) * l2 + p2 η (-d) * l1 = p1 η d * l1 + p2 η d * l2 := by
      rw [← p2_eq_p1_neg, ← p1_eq_p2_neg]; ring
    have h2 : stepExp η l2 l1 (execLoss η (rest.map Prod.swap)) (-d) =
        stepExp η l1 l2 (execLoss η rest) d := by
      unfold stepExp
      rw [rate_neg]
      have ha : -d + 1 = -(d - 1) := by omega
      have hb : -d - 1 = -(d + 1) := by omega
      rw [ha, hb, execLoss_swap η rest (d - 1), execLoss_swap η rest (d + 1), execLoss_swap η rest d]
      ring
    rw [h1, h2]

lemma execFinal_swap (η : ℝ) :
    ∀ (losses : List (ℝ × ℝ)) (f : ℤ → ℝ) (d : ℤ),
      execFinal η (losses.map Prod.swap) f (-d) =
        execFinal η losses (fun x => f (-x)) d
  | [], _, _ => rfl
  | (l1, l2) :: rest, f, d => by
    simp only [List.map_cons, Prod.swap_prod_mk, execFinal]
    unfold stepExp
    rw [rate_neg]
    have ha : -d + 1 = -(d - 1) := by omega
    have hb : -d - 1 = -(d + 1) := by omega
    rw [ha, hb, execFinal_swap η rest f (d - 1), execFinal_swap η rest f (d + 1), execFinal_swap η rest f d]
    ring

lemma sumL1_swap : ∀ losses : List (ℝ × ℝ), sumL1 (losses.map Prod.swap) = sumL2 losses
  | [] => rfl
  | (_, l2) :: rest => by
    simp only [List.map_cons, Prod.swap_prod_mk, sumL1, sumL2, sumL1_swap rest]

/-- Telescoping regret bound against expert 2 (by symmetry). -/
theorem execLoss_sub_sumL2_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (losses : List (ℝ × ℝ))
    (h : ∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) (d : ℤ) :
    execLoss η losses d - sumL2 losses ≤
      execFinal η losses (fun x => gPot η (-x)) d - gPot η (-d) + 2 * η * (losses.length : ℝ) := by
  have hswap : ∀ p ∈ losses.map Prod.swap, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hq' := h q hq
    exact ⟨hq'.2.2.1, hq'.2.2.2, hq'.1, hq'.2.1⟩
  have hbound := execLoss_sub_sumL1_le hη0 hη1 (losses.map Prod.swap) hswap (-d)
  rw [execLoss_swap, sumL1_swap, execFinal_swap, List.length_map] at hbound
  exact hbound

/-- Finite-horizon bound on `E[phiPot(D_T)]`. -/
theorem execFinal_phiPot_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ (losses : List (ℝ × ℝ)),
      (∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      ∀ d : ℤ, execFinal η losses (phiPot η) d ≤ phiPot η d + 3 * (losses.length : ℝ)
  | [], _, d => by simp [execFinal]
  | (l1, l2) :: rest, h, d => by
    have hh := h (l1, l2) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := fun x => execFinal_phiPot_le hη0 hη1 rest hrest x
    have hmono := stepExp_mono_f (η := η) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 ih d
    rw [stepExp_add, stepExp_const] at hmono
    have hstep := exp_step_phiPot_bound hη0 hη1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 d
    simp only [execFinal, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- One-step Jensen inequality for `exp` under `stepExp`. -/
lemma exp_stepExp_le {η l1 l2 : ℝ} (hl10 : 0 ≤ l1) (hl11 : l1 ≤ 1)
    (hl20 : 0 ≤ l2) (hl21 : l2 ≤ 1) (f : ℤ → ℝ) (d : ℤ) :
    Real.exp (stepExp η l1 l2 f d) ≤ stepExp η l1 l2 (fun x => Real.exp (f x)) d := by
  unfold stepExp
  have hr : 0 ≤ rate η d := le_of_lt (rate_pos η d)
  have hr_half : rate η d ≤ 1 / 2 := rate_le_half η d
  have w1 : 0 ≤ rate η d * l2 := mul_nonneg hr hl20
  have w2 : 0 ≤ rate η d * l1 := mul_nonneg hr hl10
  have w3 : 0 ≤ 1 - rate η d * (l1 + l2) := by nlinarith
  have h12 :
      Real.exp (rate η d * l2 * f (d + 1) + rate η d * l1 * f (d - 1) +
        (1 - rate η d * (l1 + l2)) * f d) ≤
        (rate η d * l2) * Real.exp (f (d + 1)) +
        (rate η d * l1) * Real.exp (f (d - 1)) +
        (1 - rate η d * (l1 + l2)) * Real.exp (f d) := by
    by_cases hs : rate η d * l2 + rate η d * l1 = 0
    · have hw1 : rate η d * l2 = 0 := by linarith
      have hw2 : rate η d * l1 = 0 := by linarith
      have hw3 : 1 - rate η d * (l1 + l2) = 1 := by linarith
      rw [hw1, hw2, hw3]; simp
    · have hs_pos : 0 < rate η d * l2 + rate η d * l1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have hconv1 := convexOn_exp.2 (Set.mem_univ (f (d + 1))) (Set.mem_univ (f (d - 1)))
        (div_nonneg w1 (le_of_lt hs_pos)) (div_nonneg w2 (le_of_lt hs_pos))
        (by rw [← add_div, div_self hs_pos.ne'])
      simp only [smul_eq_mul] at hconv1
      have hconv2 := convexOn_exp.2
        (Set.mem_univ ((rate η d * l2 / (rate η d * l2 + rate η d * l1)) * f (d + 1) +
          (rate η d * l1 / (rate η d * l2 + rate η d * l1)) * f (d - 1)))
        (Set.mem_univ (f d))
        (le_of_lt hs_pos) w3 (by ring)
      simp only [smul_eq_mul] at hconv2
      have harg : (rate η d * l2 + rate η d * l1) *
            ((rate η d * l2 / (rate η d * l2 + rate η d * l1)) * f (d + 1) +
              (rate η d * l1 / (rate η d * l2 + rate η d * l1)) * f (d - 1)) +
          (1 - rate η d * (l1 + l2)) * f d =
          rate η d * l2 * f (d + 1) + rate η d * l1 * f (d - 1) +
            (1 - rate η d * (l1 + l2)) * f d := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs_pos.ne',
            ← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      rw [harg] at hconv2
      have hmul : (rate η d * l2 + rate η d * l1) *
            Real.exp ((rate η d * l2 / (rate η d * l2 + rate η d * l1)) * f (d + 1) +
              (rate η d * l1 / (rate η d * l2 + rate η d * l1)) * f (d - 1)) ≤
          rate η d * l2 * Real.exp (f (d + 1)) + rate η d * l1 * Real.exp (f (d - 1)) := by
        have := mul_le_mul_of_nonneg_left hconv1 (le_of_lt hs_pos)
        calc _ ≤ (rate η d * l2 + rate η d * l1) *
                (rate η d * l2 / (rate η d * l2 + rate η d * l1) * Real.exp (f (d + 1)) +
                  rate η d * l1 / (rate η d * l2 + rate η d * l1) * Real.exp (f (d - 1))) := this
          _ = rate η d * l2 * Real.exp (f (d + 1)) + rate η d * l1 * Real.exp (f (d - 1)) := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs_pos.ne',
                  ← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      linarith
  exact h12

/-- Multi-step Jensen inequality for `exp` under `execFinal`. -/
lemma exp_execFinal_le {η : ℝ} :
    ∀ (losses : List (ℝ × ℝ)),
      (∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      ∀ (f : ℤ → ℝ) (d : ℤ),
        Real.exp (execFinal η losses f d) ≤ execFinal η losses (fun x => Real.exp (f x)) d
  | [], _, _, _ => le_rfl
  | (l1, l2) :: rest, h, f, d => by
    have hh := h (l1, l2) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    calc Real.exp (stepExp η l1 l2 (execFinal η rest f) d)
        ≤ stepExp η l1 l2 (fun x => Real.exp (execFinal η rest f x)) d :=
          exp_stepExp_le hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 _ d
      _ ≤ stepExp η l1 l2 (execFinal η rest (fun x => Real.exp (f x))) d :=
          stepExp_mono_f hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
            (exp_execFinal_le rest hrest f) d

/-- `E[|D_T|] ≤ log(1 + 3 η T) / η` for every sequence `losses` of length `T`. -/
theorem execFinal_abs_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (losses : List (ℝ × ℝ))
    (h : ∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    execFinal η losses (fun x => |(x : ℝ)|) 0 ≤
      Real.log (1 + 3 * η * (losses.length : ℝ)) / η := by
  have hphi := execFinal_phiPot_le hη0 hη1 losses h 0
  have hphi0 : phiPot η 0 = 0 := by simp [phiPot]
  rw [hphi0, zero_add] at hphi
  have hle_phi : ∀ x : ℤ, (Real.exp (η * |(x : ℝ)|) - 1) / η ≤ phiPot η x := by
    intro x; unfold phiPot; linarith [abs_nonneg (x : ℝ)]
  have hexp_le : execFinal η losses (fun x => Real.exp (η * |(x : ℝ)|)) 0 ≤
      1 + 3 * η * (losses.length : ℝ) := by
    have h1 := execFinal_mono (η := η) losses h hle_phi 0
    have h2 : execFinal η losses (fun x => (Real.exp (η * |(x : ℝ)|) - 1) / η) 0 =
        (execFinal η losses (fun x => Real.exp (η * |(x : ℝ)|)) 0 - 1) / η := by
      have hscale : ∀ (ls : List (ℝ × ℝ)) (f : ℤ → ℝ) (c : ℝ) (d : ℤ),
          execFinal η ls (fun x => f x / c) d = execFinal η ls f d / c := by
        intro ls
        induction ls with
        | nil => intro f c d; rfl
        | cons p ps ih =>
          intro f c d
          simp only [execFinal]
          have : execFinal η ps (fun x => f x / c) = fun x => execFinal η ps f x / c :=
            funext (ih f c)
          rw [this]
          unfold stepExp
          ring
      have hconst_final : ∀ (ls : List (ℝ × ℝ)) (c : ℝ) (d : ℤ),
          execFinal η ls (fun _ => c) d = c := by
        intro ls
        induction ls with
        | nil => intro c d; rfl
        | cons p ps ih =>
          intro c d
          simp only [execFinal]
          have : execFinal η ps (fun _ => c) = fun _ => c := funext (ih c)
          rw [this, stepExp_const]
      rw [hscale, execFinal_sub, hconst_final]
    rw [h2] at h1
    have := (div_le_iff₀ hη0).mp (le_trans h1 hphi)
    linarith
  have hjensen := exp_execFinal_le (η := η) losses h (fun x => η * |(x : ℝ)|) 0
  have hmul_scale : execFinal η losses (fun x => η * |(x : ℝ)|) 0 =
      η * execFinal η losses (fun x => |(x : ℝ)|) 0 := by
    have aux : ∀ (ls : List (ℝ × ℝ)) (f : ℤ → ℝ) (c : ℝ) (d : ℤ),
        execFinal η ls (fun x => c * f x) d = c * execFinal η ls f d := by
      intro ls
      induction ls with
      | nil => intro f c d; rfl
      | cons p ps ih =>
        intro f c d
        simp only [execFinal]
        have : execFinal η ps (fun x => c * f x) = fun x => c * execFinal η ps f x :=
          funext (ih f c)
        rw [this]
        unfold stepExp
        ring
    exact aux losses _ η 0
  rw [hmul_scale] at hjensen
  have hpos_rhs : 0 < 1 + 3 * η * (losses.length : ℝ) := by positivity
  have hlog : η * execFinal η losses (fun x => |(x : ℝ)|) 0 ≤
      Real.log (1 + 3 * η * (losses.length : ℝ)) := by
    calc η * execFinal η losses (fun x => |(x : ℝ)|) 0
        = Real.log (Real.exp (η * execFinal η losses (fun x => |(x : ℝ)|) 0)) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (1 + 3 * η * (losses.length : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) (le_trans hjensen hexp_le)
  exact (le_div_iff₀ hη0).mpr (by linarith)

/-- **Main Theorem**: For `N = 2`, every horizon `T ≥ 1`, step size `η = 1 / √T`,
and every oblivious loss sequence `losses` of length `T` with entries in `[0, 1]`,
the Symmetric-Rate Clipped FPL-Bernoulli mechanism achieves expected regret at most
`√T * (log(1 + 3 * √T) + 2) = O(√T log T)`, while simultaneously satisfying exact
Bandit Online IC-BI (`bandit_online_ic_bi_multi`) and bandit feedback feasibility
(`rate_div_p1_mem_Icc`, `rate_div_p2_mem_Icc`). -/
theorem komiyama_bandit_regret_sqrt_T
    (losses : List (ℝ × ℝ))
    (hT : 1 ≤ losses.length)
    (h : ∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    let T : ℝ := (losses.length : ℝ)
    let η : ℝ := 1 / Real.sqrt T
    execLoss η losses 0 - min (sumL1 losses) (sumL2 losses) ≤
      Real.sqrt T * (Real.log (1 + 3 * Real.sqrt T) + 2) := by
  intro T η
  have hT_ge1 : (1 : ℝ) ≤ T := by
    dsimp [T]
    exact_mod_cast hT
  have hT_pos : 0 < T := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt T := by
    have := Real.sqrt_le_sqrt hT_ge1
    simpa using this
  have hsqrt_pos : 0 < Real.sqrt T := by linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge1
  have hηT : η * T = Real.sqrt T := by
    unfold η
    field_simp [hsqrt_pos.ne']
    exact (Real.sq_sqrt (le_of_lt hT_pos)).symm
  have hlog_div : Real.log (1 + 3 * η * T) / η = Real.sqrt T * Real.log (1 + 3 * Real.sqrt T) := by
    rw [show 3 * η * T = 3 * (η * T) by ring, hηT]
    unfold η
    field_simp [hsqrt_pos.ne']
  have habs := execFinal_abs_le hη0 hη1 losses h
  rw [hlog_div] at habs
  have hg1_le : execFinal η losses (gPot η) 0 ≤ execFinal η losses (fun x => |(x : ℝ)|) 0 :=
    execFinal_mono losses h (fun x => gPot_le_abs hη0 x) 0
  have hg2_le : execFinal η losses (fun x => gPot η (-x)) 0 ≤
      execFinal η losses (fun x => |(x : ℝ)|) 0 :=
    execFinal_mono losses h (fun x => by
      have := gPot_le_abs hη0 (-x)
      simpa using this) 0
  have hg0 : gPot η 0 = 0 := by simp [gPot]
  have hR1 : execLoss η losses 0 - sumL1 losses ≤
      Real.sqrt T * (Real.log (1 + 3 * Real.sqrt T) + 2) := by
    have hb := execLoss_sub_sumL1_le hη0 hη1 losses h 0
    rw [hg0, sub_zero] at hb
    linarith
  have hR2 : execLoss η losses 0 - sumL2 losses ≤
      Real.sqrt T * (Real.log (1 + 3 * Real.sqrt T) + 2) := by
    have hb := execLoss_sub_sumL2_le hη0 hη1 losses h 0
    rw [neg_zero, hg0, sub_zero] at hb
    linarith
  rcases le_total (sumL1 losses) (sumL2 losses) with h12 | h21
  · rw [min_eq_left h12]; exact hR1
  · rw [min_eq_right h21]; exact hR2

/-! ### Definition 6 (Bandit Online IC-BI): explicit expert draw, law `D`,
strictly proper loss, and both experts -/

/-- Explicit two-stage bandit step:
1. Draw expert `1` with probability `p1 η d` (observing only `l1`, flipping
   `Z ~ Bern((rate η d / p1 η d) * l1)`, updating `d ← d - Z`), or
2. Draw expert `2` with probability `p2 η d` (observing only `l2`, flipping
   `Z ~ Bern((rate η d / p2 η d) * l2)`, updating `d ← d + Z`). -/
noncomputable def banditStepExp (η l1 l2 : ℝ) (f : ℤ → ℝ) (d : ℤ) : ℝ :=
  p1 η d * (((rate η d / p1 η d) * l1) * f (d - 1) +
            (1 - (rate η d / p1 η d) * l1) * f d) +
  p2 η d * (((rate η d / p2 η d) * l2) * f (d + 1) +
            (1 - (rate η d / p2 η d) * l2) * f d)

/-- Averaging over the explicit expert draw cancels `p1, p2` and equals `stepExp`. -/
theorem banditStepExp_eq_stepExp (η l1 l2 : ℝ) (f : ℤ → ℝ) (d : ℤ) :
    banditStepExp η l1 l2 f d = stepExp η l1 l2 f d := by
  unfold banditStepExp stepExp
  have hp1 : p1 η d ≠ 0 := (p1_pos η d).ne'
  have hp2 : p2 η d ≠ 0 := (p2_pos η d).ne'
  have hsum : p1 η d + p2 η d = 1 := p1_add_p2 η d
  have h1 : p1 η d * (rate η d / p1 η d * l1) = rate η d * l1 := by
    rw [← mul_assoc, mul_div_cancel₀ _ hp1]
  have h2 : p2 η d * (rate η d / p2 η d * l2) = rate η d * l2 := by
    rw [← mul_assoc, mul_div_cancel₀ _ hp2]
  calc p1 η d * ((rate η d / p1 η d * l1) * f (d - 1) +
          (1 - rate η d / p1 η d * l1) * f d) +
        p2 η d * ((rate η d / p2 η d * l2) * f (d + 1) +
          (1 - rate η d / p2 η d * l2) * f d)
      = (p1 η d * (rate η d / p1 η d * l1)) * f (d - 1) +
        (p1 η d - p1 η d * (rate η d / p1 η d * l1)) * f d +
        (p2 η d * (rate η d / p2 η d * l2)) * f (d + 1) +
        (p2 η d - p2 η d * (rate η d / p2 η d * l2)) * f d := by ring
    _ = rate η d * l1 * f (d - 1) + (p1 η d - rate η d * l1) * f d +
        rate η d * l2 * f (d + 1) + (p2 η d - rate η d * l2) * f d := by rw [h1, h2]
    _ = rate η d * l2 * f (d + 1) + rate η d * l1 * f (d - 1) +
        (p1 η d + p2 η d - rate η d * (l1 + l2)) * f d := by ring
    _ = rate η d * l2 * f (d + 1) + rate η d * l1 * f (d - 1) +
        (1 - rate η d * (l1 + l2)) * f d := by rw [hsum]

/-- Expected loss of a report `r` under binary outcome belief `b = P(o = true)`. -/
def expectedLoss (loss : ℝ → Bool → ℝ) (b r : ℝ) : ℝ :=
  b * loss r true + (1 - b) * loss r false

/-- A bounded strictly proper loss on reports in `[0, 1]` and binary outcomes `Bool`. -/
structure IsStrictlyProperLoss (loss : ℝ → Bool → ℝ) : Prop where
  loss_mem_Icc : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ o : Bool, 0 ≤ loss r o ∧ loss r o ≤ 1
  strict_proper : ∀ b r : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ r → r ≤ 1 → r ≠ b →
    expectedLoss loss b b < expectedLoss loss b r

lemma expectedLoss_mem_Icc {loss : ℝ → Bool → ℝ} (hloss : IsStrictlyProperLoss loss)
    {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ expectedLoss loss b r ∧ expectedLoss loss b r ≤ 1 := by
  unfold expectedLoss
  have ht := hloss.loss_mem_Icc r hr0 hr1 true
  have hf := hloss.loss_mem_Icc r hr0 hr1 false
  exact ⟨by nlinarith, by nlinarith⟩

/-- A finite-support belief-independent distribution for one round over
`(outcome o_s, opponent report r_opp)` (allowing arbitrary joint dependence
between `o_s` and `r_opp` inside the round). Each entry is `(weight, o, r_opp)`. -/
structure RoundLaw where
  support : List (ℝ × Bool × ℝ)
  weights_nonneg : ∀ e ∈ support, 0 ≤ e.1
  weights_sum_one : (support.map Prod.fst).sum = 1
  reports_mem_Icc : ∀ e ∈ support, 0 ≤ e.2.2 ∧ e.2.2 ≤ 1

/-- Mean outcome probability `P(o = true)` under a `RoundLaw`. -/
def RoundLaw.outcomeProb (μ : RoundLaw) : ℝ :=
  (μ.support.map fun e => e.1 * if e.2.1 then 1 else 0).sum

/-- Mean opponent loss `E_{(o, r_opp) ~ μ}[loss r_opp o]` under a `RoundLaw`. -/
def RoundLaw.oppExpectedLoss (loss : ℝ → Bool → ℝ) (μ : RoundLaw) : ℝ :=
  (μ.support.map fun e => e.1 * loss e.2.2 e.2.1).sum

lemma RoundLaw.outcomeProb_mem_Icc (μ : RoundLaw) :
    0 ≤ μ.outcomeProb ∧ μ.outcomeProb ≤ 1 := by
  have aux : ∀ es : List (ℝ × Bool × ℝ),
      (∀ e ∈ es, 0 ≤ e.1) →
      0 ≤ (es.map fun e => e.1 * if e.2.1 then 1 else 0).sum ∧
      (es.map fun e => e.1 * if e.2.1 then 1 else 0).sum ≤ (es.map Prod.fst).sum := by
    intro es
    induction es with
    | nil => intro _; simp
    | cons e rest ih =>
      intro hw
      have he : 0 ≤ e.1 := hw e (by simp)
      have ihr := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      cases e.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        exact ⟨ihr.1, by linarith [ihr.2]⟩
      · simp only [↓reduceIte, mul_one]
        exact ⟨by linarith [ihr.1], by linarith [ihr.2]⟩
  have h := aux μ.support μ.weights_nonneg
  rw [μ.weights_sum_one] at h
  exact h

lemma RoundLaw.oppExpectedLoss_mem_Icc {loss : ℝ → Bool → ℝ}
    (hloss : IsStrictlyProperLoss loss) (μ : RoundLaw) :
    0 ≤ μ.oppExpectedLoss loss ∧ μ.oppExpectedLoss loss ≤ 1 := by
  have aux : ∀ es : List (ℝ × Bool × ℝ),
      (∀ e ∈ es, 0 ≤ e.1) →
      (∀ e ∈ es, 0 ≤ e.2.2 ∧ e.2.2 ≤ 1) →
      0 ≤ (es.map fun e => e.1 * loss e.2.2 e.2.1).sum ∧
      (es.map fun e => e.1 * loss e.2.2 e.2.1).sum ≤ (es.map Prod.fst).sum := by
    intro es
    induction es with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro hw hr
      have he : 0 ≤ e.1 := hw e (by simp)
      have hre := hr e (by simp)
      have hle := hloss.loss_mem_Icc e.2.2 hre.1 hre.2 e.2.1
      have ihr := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
                     (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      constructor <;> nlinarith
  have h := aux μ.support μ.weights_nonneg μ.reports_mem_Icc
  rw [μ.weights_sum_one] at h
  exact h

/-- One-round expectation of `banditStepExp` under a `RoundLaw μ` (with expert 1
reporting `r1`) reduces to `stepExp` evaluated at the round means, using only
affineness of `banditStepExp` in `(l1, l2)` (no product term!). -/
lemma expect_roundLaw_banditStepExp (η : ℝ) (loss : ℝ → Bool → ℝ)
    (μ : RoundLaw) (r1 : ℝ) (f : ℤ → ℝ) (d : ℤ) :
    (μ.support.map fun e =>
      e.1 * banditStepExp η (loss r1 e.2.1) (loss e.2.2 e.2.1) f d).sum =
      stepExp η (expectedLoss loss μ.outcomeProb r1) (μ.oppExpectedLoss loss) f d := by
  have aux : ∀ es : List (ℝ × Bool × ℝ),
      (es.map fun e => e.1 * stepExp η (loss r1 e.2.1) (loss e.2.2 e.2.1) f d).sum =
      rate η d * (es.map fun e => e.1 * loss e.2.2 e.2.1).sum * f (d + 1) +
      rate η d * (es.map fun e => e.1 * loss r1 e.2.1).sum * f (d - 1) +
      ((es.map Prod.fst).sum -
        rate η d * ((es.map fun e => e.1 * loss r1 e.2.1).sum +
                    (es.map fun e => e.1 * loss e.2.2 e.2.1).sum)) * f d := by
    intro es
    induction es with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold stepExp
      ring
  have hconv : (μ.support.map fun e =>
      e.1 * banditStepExp η (loss r1 e.2.1) (loss e.2.2 e.2.1) f d).sum =
      (μ.support.map fun e =>
        e.1 * stepExp η (loss r1 e.2.1) (loss e.2.2 e.2.1) f d).sum := by
    congr 1
    apply List.map_congr_left
    intro e _
    rw [banditStepExp_eq_stepExp]
  rw [hconv, aux μ.support, μ.weights_sum_one]
  have hmean1 : (μ.support.map fun e => e.1 * loss r1 e.2.1).sum =
      expectedLoss loss μ.outcomeProb r1 := by
    have aux1 : ∀ es : List (ℝ × Bool × ℝ),
        (es.map fun e => e.1 * loss r1 e.2.1).sum =
        (es.map fun e => e.1 * if e.2.1 then 1 else 0).sum * loss r1 true +
        ((es.map Prod.fst).sum -
          (es.map fun e => e.1 * if e.2.1 then 1 else 0).sum) * loss r1 false := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        cases e.2.1 <;> simp <;> ring
    rw [aux1 μ.support, μ.weights_sum_one]
    rfl
  rw [hmean1]
  rfl

/-- Exact probability `P(I_{T'} = 1 | D_t = d)` under a sequence of round laws `μ_s`
and expert 1 reports `r1_s`, using explicit two-stage bandit draws. -/
noncomputable def mechWinProb1 (η : ℝ) (loss : ℝ → Bool → ℝ) :
    List (RoundLaw × ℝ) → ℤ → ℝ
  | [], d => p1 η d
  | (μ, r1) :: rest, d =>
      (μ.support.map fun e =>
        e.1 * banditStepExp η (loss r1 e.2.1) (loss e.2.2 e.2.1)
          (mechWinProb1 η loss rest) d).sum

/-- Exact probability `P(I_{T'} = 2 | D_t = d)` under a sequence of round laws `μ_s`
and expert 2 reports `r2_s`, using explicit two-stage bandit draws. -/
noncomputable def mechWinProb2 (η : ℝ) (loss : ℝ → Bool → ℝ) :
    List (RoundLaw × ℝ) → ℤ → ℝ
  | [], d => p2 η d
  | (μ, r2) :: rest, d =>
      (μ.support.map fun e =>
        e.1 * banditStepExp η (loss e.2.2 e.2.1) (loss r2 e.2.1)
          (mechWinProb2 η loss rest) d).sum

/-- Reduction of `mechWinProb1` to `valueFun` evaluated at the round-by-round mean losses. -/
theorem mechWinProb1_eq_valueFun (η : ℝ) (loss : ℝ → Bool → ℝ) :
    ∀ (rounds : List (RoundLaw × ℝ)) (d : ℤ),
      mechWinProb1 η loss rounds d =
        valueFun η (rounds.map fun p =>
          (expectedLoss loss p.1.outcomeProb p.2, p.1.oppExpectedLoss loss)) d
  | [], _ => rfl
  | (μ, r1) :: rest, d => by
    simp only [mechWinProb1, List.map_cons, valueFun]
    have hrest : mechWinProb1 η loss rest =
        valueFun η (rest.map fun p =>
          (expectedLoss loss p.1.outcomeProb p.2, p.1.oppExpectedLoss loss)) :=
      funext (mechWinProb1_eq_valueFun η loss rest)
    rw [hrest, expect_roundLaw_banditStepExp]

/-- Symmetry: `mechWinProb2` equals `mechWinProb1` at the negated state `-d`. -/
theorem mechWinProb2_eq_mechWinProb1_neg (η : ℝ) (loss : ℝ → Bool → ℝ)
    (rounds : List (RoundLaw × ℝ)) (d : ℤ) :
    mechWinProb2 η loss rounds d = mechWinProb1 η loss rounds (-d) := by
  induction rounds generalizing d with
  | nil => exact p2_eq_p1_neg η d
  | cons hd rest ih =>
    rcases hd with ⟨μ, r2⟩
    simp only [mechWinProb2, mechWinProb1]
    have hfun : ∀ e : ℝ × Bool × ℝ,
        e.1 * banditStepExp η (loss e.2.2 e.2.1) (loss r2 e.2.1)
          (mechWinProb2 η loss rest) d =
        e.1 * banditStepExp η (loss r2 e.2.1) (loss e.2.2 e.2.1)
          (mechWinProb1 η loss rest) (-d) := by
      intro e
      rw [banditStepExp_eq_stepExp, banditStepExp_eq_stepExp]
      unfold stepExp
      rw [rate_neg, ih (d + 1), ih (d - 1), ih d,
          show -(d + 1) = -d - 1 by omega,
          show -(d - 1) = -d + 1 by omega]
      ring
    simp only [hfun]

/-- **Definition 6 (Bandit Online IC-BI), Expert 1:**
For any `η > 0`, any strictly proper bounded loss `loss`, any state `d : ℤ`
(encoding history and transcript `σ_{1:t-1}`), any product sequence of
belief-independent round laws `D = [μ_t, ..., μ_{T'-1}]` (each allowing
arbitrary joint dependence between outcome and opponent report), and any report
sequence `r_dev` in `[0, 1]` that differs from the true beliefs
`b_s = μ_s.outcomeProb` in at least one round, truthful reporting strictly
increases `P(I_{T'} = 1 | D_t = d)`. -/
theorem bandit_online_ic_bi_def6_expert1 {η : ℝ} (hη : 0 < η)
    {loss : ℝ → Bool → ℝ} (hloss : IsStrictlyProperLoss loss)
    (laws : List RoundLaw) (r_dev : List ℝ) (hlen : laws.length = r_dev.length)
    (hr_mem : ∀ r ∈ r_dev, 0 ≤ r ∧ r ≤ 1)
    (hdev : ∃ (i : ℕ) (hi : i < laws.length),
      r_dev.get ⟨i, by omega⟩ ≠ (laws.get ⟨i, hi⟩).outcomeProb)
    (d : ℤ) :
    mechWinProb1 η loss (laws.zip r_dev) d <
      mechWinProb1 η loss (laws.map fun μ => (μ, μ.outcomeProb)) d := by
  let l_true := (laws.map fun μ => (μ, μ.outcomeProb)).map fun p =>
    (expectedLoss loss p.1.outcomeProb p.2, p.1.oppExpectedLoss loss)
  let l_dev := (laws.zip r_dev).map fun p =>
    (expectedLoss loss p.1.outcomeProb p.2, p.1.oppExpectedLoss loss)
  rw [mechWinProb1_eq_valueFun, mechWinProb1_eq_valueFun]
  apply bandit_online_ic_bi_multi hη l_true l_dev (by simp [l_true, l_dev, hlen])
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨μ, _, rfl⟩
    have hb := μ.outcomeProb_mem_Icc
    have hl := expectedLoss_mem_Icc hloss hb.1 hb.2 hb.1 hb.2
    have ho := μ.oppExpectedLoss_mem_Icc hloss
    exact ⟨hl.1, hl.2, ho.1, ho.2⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hq_r : q.2 ∈ r_dev := (List.of_mem_zip hq).2
    have hb := q.1.outcomeProb_mem_Icc
    have hr := hr_mem q.2 hq_r
    have hl := expectedLoss_mem_Icc hloss hb.1 hb.2 hr.1 hr.2
    have ho := q.1.oppExpectedLoss_mem_Icc hloss
    exact ⟨hl.1, hl.2, ho.1, ho.2⟩
  · intro i hi
    have hi' : i < laws.length := by simpa [l_true] using hi
    have hri : i < r_dev.length := by omega
    have hget_t : l_true.get ⟨i, hi⟩ =
        (expectedLoss loss (laws.get ⟨i, hi'⟩).outcomeProb (laws.get ⟨i, hi'⟩).outcomeProb,
         (laws.get ⟨i, hi'⟩).oppExpectedLoss loss) := by
      simp [l_true]
    have hget_d : l_dev.get ⟨i, by simp [l_true, l_dev, hlen] at hi ⊢; omega⟩ =
        (expectedLoss loss (laws.get ⟨i, hi'⟩).outcomeProb (r_dev.get ⟨i, hri⟩),
         (laws.get ⟨i, hi'⟩).oppExpectedLoss loss) := by
      simp [l_dev]
    rw [hget_t, hget_d]
    refine ⟨rfl, ?_⟩
    have hb := (laws.get ⟨i, hi'⟩).outcomeProb_mem_Icc
    have hr := hr_mem _ (List.get_mem r_dev ⟨i, hri⟩)
    by_cases heq : r_dev.get ⟨i, hri⟩ = (laws.get ⟨i, hi'⟩).outcomeProb
    · rw [heq]
    · exact le_of_lt (hloss.strict_proper _ _ hb.1 hb.2 hr.1 hr.2 heq)
  · rcases hdev with ⟨i, hi, hne⟩
    refine ⟨i, by simpa [l_true] using hi, ?_⟩
    have hri : i < r_dev.length := by omega
    have hget_t : l_true.get ⟨i, by simpa [l_true] using hi⟩ =
        (expectedLoss loss (laws.get ⟨i, hi⟩).outcomeProb (laws.get ⟨i, hi⟩).outcomeProb,
         (laws.get ⟨i, hi⟩).oppExpectedLoss loss) := by
      simp [l_true]
    have hget_d : l_dev.get ⟨i, by simp [l_dev, hlen] at hi ⊢; omega⟩ =
        (expectedLoss loss (laws.get ⟨i, hi⟩).outcomeProb (r_dev.get ⟨i, hri⟩),
         (laws.get ⟨i, hi⟩).oppExpectedLoss loss) := by
      simp [l_dev]
    rw [hget_t, hget_d]
    have hb := (laws.get ⟨i, hi⟩).outcomeProb_mem_Icc
    have hr := hr_mem _ (List.get_mem r_dev ⟨i, hri⟩)
    exact hloss.strict_proper _ _ hb.1 hb.2 hr.1 hr.2 hne

/-- **Definition 6 (Bandit Online IC-BI), Expert 2** (follows from Expert 1 by symmetry `d ↦ -d`). -/
theorem bandit_online_ic_bi_def6_expert2 {η : ℝ} (hη : 0 < η)
    {loss : ℝ → Bool → ℝ} (hloss : IsStrictlyProperLoss loss)
    (laws : List RoundLaw) (r_dev : List ℝ) (hlen : laws.length = r_dev.length)
    (hr_mem : ∀ r ∈ r_dev, 0 ≤ r ∧ r ≤ 1)
    (hdev : ∃ (i : ℕ) (hi : i < laws.length),
      r_dev.get ⟨i, by omega⟩ ≠ (laws.get ⟨i, hi⟩).outcomeProb)
    (d : ℤ) :
    mechWinProb2 η loss (laws.zip r_dev) d <
      mechWinProb2 η loss (laws.map fun μ => (μ, μ.outcomeProb)) d := by
  rw [mechWinProb2_eq_mechWinProb1_neg, mechWinProb2_eq_mechWinProb1_neg]
  exact bandit_online_ic_bi_def6_expert1 hη hloss laws r_dev hlen hr_mem hdev (-d)

/-- **Named Definition 6 (`Bandit Online IC-BI`, arXiv:2502.11483v1, p. 6) for `N = 2`:**
For both experts `i : Fin 2`, every history/persistent transcript state `d : ℤ`,
every belief-independent product sequence of round laws `laws : List RoundLaw`
(each allowing arbitrary within-round correlation between outcome `o_s` and
opponent report `r_{-i,s}`), and every report sequence `r_dev` in `[0, 1]` that
deviates from expert `i`'s true beliefs `b_s = μ_s.outcomeProb` in at least one
upcoming round, truthful reporting strictly increases `P(I_{T'} = i | D_t = d)`
under the explicit two-stage bandit draw. (Since this holds strictly for every
target horizon `T'`, it strictly maximizes every non-myopic preference
`∑_{t'} α_i(t' | t) P(I_{t'} = i)` with `α_i(t' | t) ≥ 0` and at least one
strictly positive weight on an affected round.) -/
def BanditOnlineICBI (η : ℝ) (loss : ℝ → Bool → ℝ) : Prop :=
  ∀ (i : Fin 2) (d : ℤ) (laws : List RoundLaw) (r_dev : List ℝ)
    (hlen : laws.length = r_dev.length),
    (∀ r ∈ r_dev, 0 ≤ r ∧ r ≤ 1) →
    (∃ (j : ℕ) (hj : j < laws.length),
      r_dev.get ⟨j, by omega⟩ ≠ (laws.get ⟨j, hj⟩).outcomeProb) →
    let winProb := if i = 0 then mechWinProb1 η loss else mechWinProb2 η loss
    winProb (laws.zip r_dev) d < winProb (laws.map fun μ => (μ, μ.outcomeProb)) d

/-- The `N = 2` Symmetric-Rate Clipped FPL-Bernoulli mechanism satisfies the
exact named `BanditOnlineICBI` predicate (Definition 6) for every `η > 0` and
every bounded strictly proper loss. -/
theorem symmetric_rate_clipped_fpl_bernoulli_satisfies_def6
    {η : ℝ} (hη : 0 < η) {loss : ℝ → Bool → ℝ} (hloss : IsStrictlyProperLoss loss) :
    BanditOnlineICBI η loss := by
  intro i d laws r_dev hlen hr_mem hdev
  fin_cases i
  · exact bandit_online_ic_bi_def6_expert1 hη hloss laws r_dev hlen hr_mem hdev d
  · exact bandit_online_ic_bi_def6_expert2 hη hloss laws r_dev hlen hr_mem hdev d

/-- **Combined Final Theorem (`N = 2` experts, all `T ≥ 1`):**
For `N = 2` experts, every horizon `T ≥ 1`, step size `η = 1 / √T`, every
bounded strictly proper loss `loss`, and every oblivious loss sequence `losses`
of length `T` in `[0, 1]²`, the Symmetric-Rate Clipped FPL-Bernoulli mechanism:
1. uses only feasible bandit Bernoulli updates in `[0, 1]`,
2. satisfies exact `BanditOnlineICBI` (Definition 6, both experts, all
   transcripts `d : ℤ`, all horizons, and all belief-independent product laws
   `RoundLaw`), and
3. achieves expected regret at most `√T * (log(1 + 3 * √T) + 2) = O(√T log T)`. -/
theorem komiyama_bandit_regret_sqrt_T_N2
    (N : ℕ) (hN : N = 2)
    (losses : List (ℝ × ℝ))
    (hT : 1 ≤ losses.length)
    (h : ∀ p ∈ losses, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    {loss : ℝ → Bool → ℝ} (hloss : IsStrictlyProperLoss loss) :
    let T : ℝ := (losses.length : ℝ)
    let η : ℝ := 1 / Real.sqrt T
    N = 2 ∧
    (∀ d : ℤ, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      (0 ≤ (rate η d / p1 η d) * l ∧ (rate η d / p1 η d) * l ≤ 1) ∧
      (0 ≤ (rate η d / p2 η d) * l ∧ (rate η d / p2 η d) * l ≤ 1)) ∧
    BanditOnlineICBI η loss ∧
    execLoss η losses 0 - min (sumL1 losses) (sumL2 losses) ≤
      Real.sqrt T * (Real.log (1 + 3 * Real.sqrt T) + 2) := by
  intro T η
  have hT_pos : 0 < T := by
    have : (1 : ℝ) ≤ T := by dsimp [T]; exact_mod_cast hT
    linarith
  have hη : 0 < η := by positivity
  refine ⟨hN, ?_, symmetric_rate_clipped_fpl_bernoulli_satisfies_def6 hη hloss,
          komiyama_bandit_regret_sqrt_T losses hT h⟩
  intro d l hl0 hl1
  exact ⟨rate_div_p1_mem_Icc η d hl0 hl1, rate_div_p2_mem_Icc η d hl0 hl1⟩

#print axioms rate_div_p1_mem_Icc
#print axioms rate_div_p2_mem_Icc
#print axioms stepExp_strictMono
#print axioms valueFun_strictMono
#print axioms bandit_online_ic_bi_round
#print axioms bandit_online_ic_bi_multi
#print axioms banditStepExp_eq_stepExp
#print axioms mechWinProb1_eq_valueFun
#print axioms mechWinProb2_eq_mechWinProb1_neg
#print axioms bandit_online_ic_bi_def6_expert1
#print axioms bandit_online_ic_bi_def6_expert2
#print axioms symmetric_rate_clipped_fpl_bernoulli_satisfies_def6
#print axioms komiyama_bandit_regret_sqrt_T
#print axioms komiyama_bandit_regret_sqrt_T_N2

end KomiyamaBanditSqrtT
