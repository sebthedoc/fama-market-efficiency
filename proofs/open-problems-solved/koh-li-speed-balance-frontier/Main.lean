import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
Koh and Li, "Balanced Social Learning", arXiv 2610.25814v1, footnote 30:
"every point on the speed-balance frontier can be achieved with binary bad news experiments,
i.e., that varying p > 0 traces out the frontier."

We refute it in one environment: two actions, independent prior 3/10 each, types uniform on
[0,1/2]^2, full transparency, discount factor 1/4.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KohLi

/-! ## 1. Beliefs, choice probabilities and the finite-dimensional laws -/

section Algebra
variable {K : Type*} [Field K] [LinearOrder K]

/-- Record counts: `C i s` is how often action `i` has produced signal `s` so far.
Three signals: `0`, `1`, and `2` (= "bad"). -/
abbrev Cnt := Fin 2 → Fin 3 → ℕ

/-- Public belief that an action is high value, by Bayes' rule from the prior 3/10, when it
has produced signal `s` `c s` times; `h`, `l` are the signal probabilities if high / low. -/
def bel (h l : Fin 3 → K) (c : Fin 3 → ℕ) : K :=
  3 * (∏ s, h s ^ c s) / (3 * (∏ s, h s ^ c s) + 7 * (∏ s, l s ^ c s))

/-- Probability that action `a` beats action `b` when the belief gap is `g = μ_a - μ_b`
(types uniform on [0,1/2]^2); proved to be so in `nu_choice`. -/
def Fg (g : K) : K :=
  if g ≤ -(1/2) then 0 else if g ≤ 0 then 2 * (1/2 + g) ^ 2
  else if g ≤ 1/2 then 1 - 2 * (1/2 - g) ^ 2 else 1

/-- Probability that action `i` is chosen at record `C`. -/
def G (h l : Fin 3 → K) (C : Cnt) (i : Fin 2) : K := Fg (bel h l (C i) - bel h l (C (1 - i)))

/-- The record after action `i` produced signal `s`. -/
def add (C : Cnt) (i : Fin 2) (s : Fin 3) : Cnt :=
  fun j t => C j t + if j = i ∧ t = s then 1 else 0

/-- Signal probabilities of action `i` in state `θ`. -/
def w (h l : Fin 3 → K) (θ : Fin 2 → Bool) (i : Fin 2) : Fin 3 → K := if θ i then h else l

/-- `Ev h l θ t f C` : expected value of `f` of the record `t` periods after record `C`. -/
def Ev (h l : Fin 3 → K) (θ : Fin 2 → Bool) : ℕ → (Cnt → K) → Cnt → K
  | 0, f, C => f C
  | t+1, f, C => ∑ i, ∑ s,
      if G h l C i * w h l θ i s = 0 then 0
      else G h l C i * w h l θ i s * Ev h l θ t f (add C i s)

/-- Truncated discounted sum `Σ_{t<T} δ^t E[r(record_t)]`. -/
def Dsum (h l : Fin 3 → K) (θ : Fin 2 → Bool) (δ : K) (r : Cnt → K) : ℕ → Cnt → K
  | 0, _ => 0
  | T+1, C => r C + δ * ∑ i, ∑ s,
      if G h l C i * w h l θ i s = 0 then 0
      else G h l C i * w h l θ i s * Dsum h l θ δ r T (add C i s)

lemma prune (a b : K) : (if a = 0 then 0 else a * b) = a * b := by
  split_ifs with h
  · rw [h, zero_mul]
  · rfl

lemma Ev_succ (h l : Fin 3 → K) (θ t f C) :
    Ev h l θ (t+1) f C = ∑ i, ∑ s, G h l C i * w h l θ i s * Ev h l θ t f (add C i s) := by
  simp only [Ev, prune]

lemma Dsum_succ (h l : Fin 3 → K) (θ δ r T C) :
    Dsum h l θ δ r (T+1) C
      = r C + δ * ∑ i, ∑ s, G h l C i * w h l θ i s * Dsum h l θ δ r T (add C i s) := by
  simp only [Dsum, prune]

end Algebra

lemma Dsum_eq (h l : Fin 3 → ℝ) (θ δ r) : ∀ T C,
    Dsum h l θ δ r T C = ∑ t ∈ range T, δ ^ t * Ev h l θ t r C := by
  intro T
  induction T with
  | zero => simp [Dsum]
  | succ T ih =>
    intro C
    rw [Dsum_succ, sum_range_succ']
    simp only [ih, pow_zero, one_mul, Ev, prune, pow_succ']
    rw [add_comm]
    congr 1
    simp only [mul_sum, mul_add]
    have e1 : ∀ i : Fin 2,
        ∑ s : Fin 3, ∑ t ∈ range T, δ * (G h l C i * w h l θ i s * (δ ^ t * Ev h l θ t r (add C i s)))
        = ∑ t ∈ range T, ∑ s : Fin 3,
            δ * (G h l C i * w h l θ i s * (δ ^ t * Ev h l θ t r (add C i s))) :=
      fun i => sum_comm
    simp only [e1]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

/-! ### Rational evaluation -/

lemma bel_cast (h l : Fin 3 → ℚ) (c) :
    bel (fun s => (h s : ℝ)) (fun s => (l s : ℝ)) c = ((bel h l c : ℚ) : ℝ) := by
  simp [bel]

lemma Fg_cast (g : ℚ) : Fg (g : ℝ) = ((Fg g : ℚ) : ℝ) := by
  have c : ((1/2 : ℚ) : ℝ) = 1/2 := by norm_num
  have h1 : ((g : ℝ) ≤ -(1/2)) ↔ (g ≤ -(1/2)) := by
    rw [← c, ← Rat.cast_neg, Rat.cast_le]
  have h2 : ((g : ℝ) ≤ 0) ↔ (g ≤ 0) := by exact_mod_cast Iff.rfl
  have h3 : ((g : ℝ) ≤ 1/2) ↔ (g ≤ 1/2) := by rw [← c, Rat.cast_le]
  unfold Fg
  simp only [h1, h2, h3]
  split_ifs <;> push_cast <;> ring

lemma G_cast (h l : Fin 3 → ℚ) (C i) :
    G (fun s => (h s : ℝ)) (fun s => (l s : ℝ)) C i = ((G h l C i : ℚ) : ℝ) := by
  unfold G
  rw [bel_cast, bel_cast, ← Rat.cast_sub, Fg_cast]

lemma w_cast (h l : Fin 3 → ℚ) (θ i s) :
    w (fun s => (h s : ℝ)) (fun s => (l s : ℝ)) θ i s = ((w h l θ i s : ℚ) : ℝ) := by
  unfold w; split_ifs <;> rfl

lemma Ev_cast (h l : Fin 3 → ℚ) (θ) (f : Cnt → ℚ) : ∀ t C,
    Ev (fun s => (h s : ℝ)) (fun s => (l s : ℝ)) θ t (fun C => (f C : ℝ)) C
      = ((Ev h l θ t f C : ℚ) : ℝ) := by
  intro t
  induction t with
  | zero => intro C; rfl
  | succ t ih =>
    intro C
    rw [Ev_succ, Ev_succ]
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    rw [G_cast, w_cast, ih]

lemma Dsum_cast (h l : Fin 3 → ℚ) (θ) (δ : ℚ) (r : Cnt → ℚ) : ∀ t C,
    Dsum (fun s => (h s : ℝ)) (fun s => (l s : ℝ)) θ (δ : ℝ) (fun C => (r C : ℝ)) t C
      = ((Dsum h l θ δ r t C : ℚ) : ℝ) := by
  intro t
  induction t with
  | zero => intro C; simp [Dsum]
  | succ t ih =>
    intro C
    rw [Dsum_succ, Dsum_succ]
    push_cast
    congr 2
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    rw [G_cast, w_cast, ih]

/-! ## 2. The probability space and the learning process -/

/-- Uniform law on [0,1/2]. -/
noncomputable def unif : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc 0 (1/2))

instance : IsProbabilityMeasure unif := by
  constructor
  simp only [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  rw [show (1/2 - 0 : ℝ) = (2:ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Law of one agent's type `λ = (λ_1, λ_2)`: uniform on [0,1/2]^2 (density 4). -/
noncomputable def nu : Measure (ℝ × ℝ) := unif.prod unif

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

/-- An experiment with three signals: `h s` = probability of `s` if the action is high value,
`l s` = if it is low value. -/
structure Experiment where
  h : Fin 3 → ℝ
  l : Fin 3 → ℝ
  h_nonneg : ∀ s, 0 ≤ h s
  l_nonneg : ∀ s, 0 ≤ l s
  h_sum : ∑ s, h s = 1
  l_sum : ∑ s, l s = 1

variable (e : Experiment) (θ : Fin 2 → Bool)

lemma w_nonneg (i s) : 0 ≤ w e.h e.l θ i s := by
  unfold w; split_ifs
  exacts [e.h_nonneg s, e.l_nonneg s]

lemma w_sum (i) : ∑ s, w e.h e.l θ i s = 1 := by
  unfold w; split_ifs
  exacts [e.h_sum, e.l_sum]

/-- Law of one signal of action `i` in state `θ`. -/
noncomputable def sigLaw (i : Fin 2) : Measure (Fin 3) :=
  ∑ s, ENNReal.ofReal (w e.h e.l θ i s) • Measure.dirac s

lemma sigLaw_singleton (i s) : sigLaw e θ i {s} = ENNReal.ofReal (w e.h e.l θ i s) := by
  simp only [sigLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · simp

instance (i) : IsProbabilityMeasure (sigLaw e θ i) := by
  constructor
  simp only [sigLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => w_nonneg e θ i s), w_sum, ENNReal.ofReal_one]

/-- An outcome: every agent's type, and for each action its whole stream of signals. -/
abbrev Om := (ℕ → ℝ × ℝ) × (Fin 2 × ℕ → Fin 3)

/-- The law of outcomes given the state `θ`: types i.i.d. `nu`; signals independent,
with the law belonging to the value of their action. -/
noncomputable def P : Measure Om :=
  (Measure.infinitePi fun _ : ℕ => nu).prod
    (Measure.infinitePi fun q : Fin 2 × ℕ => sigLaw e θ q.1)

instance : IsProbabilityMeasure (P e θ) := by unfold P; infer_instance

/-- How often action `i` has been chosen. -/
def used (C : Cnt) (i : Fin 2) : ℕ := ∑ s, C i s

/-- The agent with type `x` takes action `0` if `x.1 + μ_0 ≥ x.2 + μ_1`, else action `1`
(ties have probability zero). -/
noncomputable def choose (C : Cnt) (x : ℝ × ℝ) : Fin 2 :=
  if x.2 + bel e.h e.l (C 1) ≤ x.1 + bel e.h e.l (C 0) then 0 else 1

/-- One period: agent `k` chooses, and the next unused signal of that action is published. -/
noncomputable def step (ω : Om) (k : ℕ) (C : Cnt) : Cnt :=
  add C (choose e C (ω.1 k)) (ω.2 (choose e C (ω.1 k), used C (choose e C (ω.1 k))))

noncomputable def run (ω : Om) : ℕ → ℕ → Cnt → Cnt
  | _, 0, C => C
  | k, n+1, C => run ω (k+1) n (step e ω k C)

/-- The public record at the start of date `t` under full transparency. -/
noncomputable def state (ω : Om) (t : ℕ) : Cnt := run e ω 0 t 0

/-- The action taken at date `t`. -/
noncomputable def act (ω : Om) (t : ℕ) : Fin 2 := choose e (state e ω t) (ω.1 t)

lemma run_succ (ω : Om) : ∀ n k C,
    run e ω k (n+1) C = step e ω (k+n) (run e ω k n C) := by
  intro n
  induction n with
  | zero => intro k C; rfl
  | succ n ih =>
    intro k C
    show run e ω (k+1) (n+1) (step e ω k C) = _
    rw [ih, show k+1+n = k+(n+1) by omega]
    rfl

lemma state_succ (ω : Om) (t) : state e ω (t+1) = step e ω t (state e ω t) := by
  unfold state; rw [run_succ, Nat.zero_add]

/-! ## 3. The law of the record (no assumption brought in) -/

/-- Probability that action 0 is chosen: the triangular distribution function. -/
lemma unif_Iic (c : ℝ) : unif (Set.Iic c) = ENNReal.ofReal (2 * max (min c (1/2)) 0) := by
  have h1 : Set.Iic c ∩ Set.Icc 0 (1/2) = Set.Icc 0 (min c (1/2)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, h1, Real.volume_Icc,
    smul_eq_mul, sub_zero, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  congr 1
  rcases le_total (min c (1/2)) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

lemma clamp_integral (g : ℝ) :
    ∫ x in (0:ℝ)..(1/2), max (min (x + g) (1/2)) 0 = Fg g / 4 := by
  have cont : Continuous fun x : ℝ => max (min (x + g) (1/2)) 0 := by fun_prop
  have int : ∀ a b : ℝ, IntervalIntegrable (fun x => max (min (x + g) (1/2)) 0) volume a b :=
    fun a b => cont.intervalIntegrable a b
  have zero : ∀ a b : ℝ, a ≤ b → b + g ≤ 0 →
      ∫ x in a..b, max (min (x + g) (1/2)) 0 = 0 := by
    intro a b hab hb
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact max_eq_right (le_trans (min_le_left _ _) (by linarith [hx.2]))
  have lin : ∀ a b : ℝ, a ≤ b → 0 ≤ a + g → b + g ≤ 1/2 →
      ∫ x in a..b, max (min (x + g) (1/2)) 0 = (b^2 - a^2)/2 + g * (b - a) := by
    intro a b hab ha hb
    rw [intervalIntegral.integral_congr (g := fun x => x + g)]
    · rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      simp only
      rw [min_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
  have top : ∀ a b : ℝ, a ≤ b → 1/2 ≤ a + g →
      ∫ x in a..b, max (min (x + g) (1/2)) 0 = (b - a)/2 := by
    intro a b hab ha
    rw [intervalIntegral.integral_congr (g := fun _ => (1/2:ℝ))]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      simp only
      rw [min_eq_right (by linarith [hx.1]), max_eq_left (by norm_num)]
  unfold Fg
  split_ifs with h1 h2 h3
  · rw [zero 0 (1/2) (by norm_num) (by linarith)]; simp
  · push Not at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 (-g)) (int (-g) (1/2)),
      zero 0 (-g) (by linarith) (by linarith),
      lin (-g) (1/2 ) (by linarith) (by linarith) (by linarith)]
    ring
  · push Not at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 (1/2 - g)) (int (1/2 - g) (1/2)),
      lin 0 (1/2 - g) (by linarith) (by linarith) (by linarith),
      top (1/2 - g) (1/2) (by linarith) (by linarith)]
    ring
  · push Not at h3
    rw [top 0 (1/2) (by norm_num) (by linarith)]; norm_num

lemma Fg_nonneg (g : ℝ) : 0 ≤ Fg g := by
  unfold Fg
  split_ifs with h1 h2 h3
  · exact le_rfl
  · positivity
  · push Not at h2; nlinarith
  · norm_num

/-- `ν{λ : λ_2 ≤ λ_1 + g} = Fg g`. -/
lemma nu_choice (g : ℝ) : nu {x | x.2 ≤ x.1 + g} = ENNReal.ofReal (Fg g) := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1 + g} :=
    measurableSet_le measurable_snd (measurable_fst.add_const g)
  unfold nu
  rw [Measure.prod_apply hm]
  have h1 : ∀ x : ℝ, unif (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 ≤ x.1 + g})
      = ENNReal.ofReal (2 * max (min (x + g) (1/2)) 0) := by
    intro x
    rw [← unif_Iic]; rfl
  simp_rw [h1]
  have cont : Continuous fun x : ℝ => 2 * max (min (x + g) (1/2)) 0 := by fun_prop
  rw [show unif = (2 : ℝ≥0∞) • volume.restrict (Set.Icc 0 (1/2)) from rfl,
    lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_Icc)
      (Eventually.of_forall fun x => by positivity),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_const_mul, clamp_integral]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma Fg_neg (g : ℝ) : Fg (-g) = 1 - Fg g := by
  unfold Fg
  split_ifs <;> first
    | (exfalso; linarith)
    | (ring_nf; done)
    | (have : g = 0 := by linarith
       subst this; norm_num)
    | (have : g = 1/2 := by linarith
       subst this; norm_num)
    | (have : g = -(1/2) := by linarith
       subst this; norm_num)

lemma G_add (h l : Fin 3 → ℝ) (C : Cnt) : G h l C 0 + G h l C 1 = 1 := by
  unfold G
  rw [show (1:Fin 2) - 0 = 1 by decide, show (1:Fin 2) - 1 = 0 by decide,
    show bel h l (C 1) - bel h l (C 0) = -(bel h l (C 0) - bel h l (C 1)) by ring, Fg_neg]
  ring

lemma choose_set (C : Cnt) (i : Fin 2) :
    MeasurableSet {x | choose e C x = i} ∧ nu {x | choose e C x = i} = ENNReal.ofReal (G e.h e.l C i) := by
  set g := bel e.h e.l (C 0) - bel e.h e.l (C 1) with hg
  have h0 : {x | choose e C x = 0} = {x : ℝ × ℝ | x.2 ≤ x.1 + g} := by
    ext x
    have : (x.2 + bel e.h e.l (C 1) ≤ x.1 + bel e.h e.l (C 0)) ↔ x.2 ≤ x.1 + g := by
      rw [hg]; constructor <;> intro <;> linarith
    simp only [Set.mem_ofPred_eq, choose, this]
    split_ifs with h <;> simp [h]
  have h1 : {x | choose e C x = 1} = {x : ℝ × ℝ | x.2 ≤ x.1 + g}ᶜ := by
    rw [← h0]; ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  have hm : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1 + g} :=
    measurableSet_le measurable_snd (measurable_fst.add_const g)
  have hG0 : G e.h e.l C 0 = Fg g := by
    unfold G; rw [show (1:Fin 2) - 0 = 1 by decide]
  fin_cases i
  · exact ⟨by rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, h0]; exact hm,
      by rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, h0, nu_choice, hG0]⟩
  · refine ⟨by rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, h1]; exact hm.compl, ?_⟩
    rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, h1, prob_compl_eq_one_sub hm, nu_choice]
    have : G e.h e.l C 1 = 1 - Fg g := by
      have := G_add e.h e.l C; rw [hG0] at this; linarith
    rw [this, ENNReal.ofReal_sub _ (Fg_nonneg _), ENNReal.ofReal_one]

/-- The event that, from date `k` and record `C`, the (action, signal) history is `h`. -/
def Hset : ℕ → Cnt → List (Fin 2 × Fin 3) → Set Om
  | _, _, [] => Set.univ
  | k, C, x :: h =>
      {ω | choose e C (ω.1 k) = x.1 ∧ ω.2 (x.1, used C x.1) = x.2} ∩ Hset (k+1) (add C x.1 x.2) h

noncomputable def wt : Cnt → List (Fin 2 × Fin 3) → ℝ
  | _, [] => 1
  | C, x :: h => G e.h e.l C x.1 * w e.h e.l θ x.1 x.2 * wt (add C x.1 x.2) h

def fold (C : Cnt) (h : List (Fin 2 × Fin 3)) : Cnt := h.foldl (fun C x => add C x.1 x.2) C

lemma used_add (C i s j) : used (add C i s) j = used C j + if j = i then 1 else 0 := by
  unfold used add
  rw [sum_add_distrib]
  congr 1
  by_cases h : j = i <;> simp [h]

lemma Hset_prod : ∀ (h : List (Fin 2 × Fin 3)) (k : ℕ) (C : Cnt),
    ∃ (T : Finset ℕ) (A : ℕ → Set (ℝ × ℝ)) (J : Finset (Fin 2 × ℕ)) (B : Fin 2 × ℕ → Set (Fin 3)),
      (∀ u ∈ T, k ≤ u) ∧ (∀ q ∈ J, used C q.1 ≤ q.2) ∧ (∀ u, MeasurableSet (A u)) ∧
      Hset e k C h = (Set.pi T A) ×ˢ (Set.pi J B) ∧
      (∏ u ∈ T, nu (A u)) * (∏ q ∈ J, sigLaw e θ q.1 (B q)) = ENNReal.ofReal (wt e θ C h)
      ∧ 0 ≤ wt e θ C h := by
  intro h
  induction h with
  | nil =>
    intro k C
    refine ⟨∅, fun _ => Set.univ, ∅, fun _ => Set.univ, by simp, by simp,
      fun _ => MeasurableSet.univ, ?_, by simp [wt], by simp [wt]⟩
    simp [Hset]
  | cons x h ih =>
    intro k C
    obtain ⟨T, A, J, B, hT, hJ, hA, hS, hP, h0⟩ := ih (k+1) (add C x.1 x.2)
    have kT : k ∉ T := fun hk => by have := hT k hk; omega
    set q : Fin 2 × ℕ := (x.1, used C x.1) with hq
    have qJ : q ∉ J := fun hc => by
      have := hJ q hc
      rw [used_add, hq] at this
      simp at this
    set A' := Function.update A k {y | choose e C y = x.1} with hA'
    set B' := Function.update B q {x.2} with hB'
    have eA : ∀ u ∈ T, A' u = A u := fun u hu => by
      rw [hA', Function.update_of_ne (fun c : u = k => kT (by rw [← c]; exact hu))]
    have eB : ∀ r ∈ J, B' r = B r := fun r hr => by
      rw [hB', Function.update_of_ne (fun c : r = q => qJ (by rw [← c]; exact hr))]
    have eAk : A' k = {y | choose e C y = x.1} := by rw [hA', Function.update_self]
    have eBq : B' q = {x.2} := by rw [hB', Function.update_self]
    have hG : 0 ≤ G e.h e.l C x.1 := by unfold G; exact Fg_nonneg _
    refine ⟨insert k T, A', insert q J, B', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact le_rfl
      · have := hT u hu; omega
    · intro r hr
      rcases mem_insert.1 hr with rfl | hr
      · exact le_rfl
      · have := hJ r hr
        rw [used_add] at this; omega
    · intro u
      by_cases hu : u = k
      · subst hu; rw [eAk]; exact (choose_set e C x.1).1
      · rw [hA', Function.update_of_ne hu]; exact hA u
    · have p1 : Set.pi (↑(insert k T)) A' = {f | f k ∈ {y | choose e C y = x.1}} ∩ Set.pi T A := by
        rw [coe_insert, Set.insert_pi, eAk, Set.pi_congr rfl (fun u hu => eA u (mem_coe.1 hu))]
        rfl
      have p2 : Set.pi (↑(insert q J)) B' = {f | f q ∈ ({x.2} : Set (Fin 3))} ∩ Set.pi J B := by
        rw [coe_insert, Set.insert_pi, eBq, Set.pi_congr rfl (fun u hu => eB u (mem_coe.1 hu))]
        rfl
      rw [Hset, hS, p1, p2]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff, hq]
      tauto
    · have pA : ∏ u ∈ T, nu (A' u) = ∏ u ∈ T, nu (A u) :=
        prod_congr rfl (fun u hu => by rw [eA u hu])
      have pB : ∏ r ∈ J, sigLaw e θ r.1 (B' r) = ∏ r ∈ J, sigLaw e θ r.1 (B r) :=
        prod_congr rfl (fun r hr => by rw [eB r hr])
      rw [prod_insert kT, prod_insert qJ, pA, pB, eAk, eBq,
        (choose_set e C x.1).2, sigLaw_singleton, wt,
        ENNReal.ofReal_mul (mul_nonneg hG (w_nonneg e θ _ _)), ENNReal.ofReal_mul hG, ← hP]
      ring
    · rw [wt]; exact mul_nonneg (mul_nonneg hG (w_nonneg e θ _ _)) h0

lemma Hset_meas (h k C) : MeasurableSet (Hset e k C h) := by
  obtain ⟨T, A, J, B, _, _, hA, hS, _, _⟩ := Hset_prod e (fun _ => true) h k C
  rw [hS]
  exact (MeasurableSet.pi (T.countable_toSet) fun u _ => hA u).prod
    (MeasurableSet.pi (J.countable_toSet) fun q _ => MeasurableSet.of_discrete)

lemma Hset_P (h k C) : P e θ (Hset e k C h) = ENNReal.ofReal (wt e θ C h) := by
  obtain ⟨T, A, J, B, _, _, hA, hS, hP, _⟩ := Hset_prod e θ h k C
  rw [hS, P, Measure.prod_prod, Measure.infinitePi_pi _ (fun u _ => hA u),
    Measure.infinitePi_pi _ (fun q _ => MeasurableSet.of_discrete), hP]

/-- All histories of length `n`. -/
def L : ℕ → Finset (List (Fin 2 × Fin 3))
  | 0 => {[]}
  | n+1 => ((univ : Finset (Fin 2 × Fin 3)) ×ˢ L n).image fun p => p.1 :: p.2

lemma sum_L (n) (F : List (Fin 2 × Fin 3) → ℝ) :
    ∑ h ∈ L (n+1), F h = ∑ x : Fin 2 × Fin 3, ∑ h ∈ L n, F (x :: h) := by
  rw [L, sum_image, sum_product]
  rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
  simp only [List.cons.injEq] at h
  simp [h.1, h.2]

lemma run_eq (f : Cnt → ℝ) (ω : Om) : ∀ n k C,
    f (run e ω k n C) = ∑ h ∈ L n, (Hset e k C h).indicator (fun _ => f (fold C h)) ω := by
  intro n
  induction n with
  | zero => intro k C; simp [L, Hset, fold, run]
  | succ n ih =>
    intro k C
    rw [sum_L]
    set x0 : Fin 2 × Fin 3 := (choose e C (ω.1 k), ω.2 (choose e C (ω.1 k), used C (choose e C (ω.1 k))))
    rw [sum_eq_single x0]
    · rw [show run e ω k (n+1) C = run e ω (k+1) n (add C x0.1 x0.2) from rfl, ih]
      refine sum_congr rfl fun h _ => ?_
      have hx : ω ∈ {ω : Om | choose e C (ω.1 k) = x0.1 ∧ ω.2 (x0.1, used C x0.1) = x0.2} :=
        ⟨rfl, rfl⟩
      have : ω ∈ Hset e k C (x0 :: h) ↔ ω ∈ Hset e (k+1) (add C x0.1 x0.2) h := by
        rw [Hset]; exact ⟨fun c => c.2, fun c => ⟨hx, c⟩⟩
      by_cases hh : ω ∈ Hset e (k+1) (add C x0.1 x0.2) h
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (this.2 hh)]; rfl
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (fun c => hh (this.1 c))]
    · intro x _ hx
      refine sum_eq_zero fun h _ => Set.indicator_of_notMem (fun c => hx ?_) _
      rw [Hset] at c
      obtain ⟨⟨c1, c2⟩, _⟩ := c
      have e1 : x.1 = x0.1 := c1.symm
      refine Prod.ext e1 ?_
      rw [← c2, e1]
    · simp

lemma Ev_eq_sum (f : Cnt → ℝ) : ∀ n C,
    Ev e.h e.l θ n f C = ∑ h ∈ L n, wt e θ C h * f (fold C h) := by
  intro n
  induction n with
  | zero => intro C; simp [L, wt, fold, Ev]
  | succ n ih =>
    intro C
    rw [sum_L, Ev_succ, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [wt, show fold C ((i, s) :: h) = fold (add C i s) h from rfl]
    ring

lemma integrable_run (f : Cnt → ℝ) (n) : Integrable (fun ω => f (state e ω n)) (P e θ) := by
  simp_rw [state, run_eq e f]
  exact integrable_finsetSum _ fun h _ => (integrable_const _).indicator (Hset_meas e h 0 0)

/-- THE LAW: the expectation of any function of the record at date `n` is `Ev`. -/
theorem law (f : Cnt → ℝ) (n) : ∫ ω, f (state e ω n) ∂(P e θ) = Ev e.h e.l θ n f 0 := by
  simp_rw [state, run_eq e f]
  rw [integral_finsetSum _ (fun h _ => (integrable_const _).indicator (Hset_meas e h 0 0)),
    Ev_eq_sum]
  refine sum_congr rfl fun h _ => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, h0⟩ := Hset_prod e θ h 0 0
  rw [integral_indicator_const _ (Hset_meas e h 0 0), smul_eq_mul, measureReal_def, Hset_P,
    ENNReal.toReal_ofReal h0]

lemma measurable_state (n) : Measurable fun ω => state e ω n := by
  classical
  refine measurable_to_countable' fun C => ?_
  have : (fun ω => state e ω n) ⁻¹' {C} = ⋃ h ∈ L n, ⋃ (_ : fold 0 h = C), Hset e 0 0 h := by
    ext ω
    have key := run_eq e (fun D => if D = C then (1:ℝ) else 0) ω n 0 0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop, state]
    constructor
    · intro h1
      rw [if_pos h1] at key
      by_contra c
      push Not at c
      rw [sum_eq_zero] at key
      · exact one_ne_zero key
      · intro h hh
        rw [Set.indicator_apply]
        split_ifs with a b
        · exact absurd a (c h hh b)
        all_goals rfl
    · rintro ⟨h, hh, hf, hω⟩
      by_contra c
      rw [if_neg c] at key
      have := (sum_eq_zero_iff_of_nonneg (fun g _ => Set.indicator_nonneg
        (fun _ _ => by split_ifs <;> norm_num) ω)).1 key.symm h hh
      rw [Set.indicator_of_mem hω, if_pos hf] at this
      exact one_ne_zero this
  rw [this]
  exact MeasurableSet.biUnion (L n).countable_toSet fun h _ =>
    MeasurableSet.iUnion fun _ => Hset_meas e h 0 0

/-! ## 4. Efficiency, balance `V` and speed `S` -/

/-- Regret at date `t`: best payoff `λ_i + θ_i` minus the payoff of the action taken. -/
noncomputable def pay (x : ℝ × ℝ) (i : Fin 2) : ℝ :=
  (if i = 0 then x.1 else x.2) + (if θ i then 1 else 0)

noncomputable def reg (ω : Om) (t : ℕ) : ℝ :=
  max (pay θ (ω.1 t) 0) (pay θ (ω.1 t) 1) - pay θ (ω.1 t) (act e ω t)

/-- The paper's efficiency event: per-period regret vanishes. -/
def Eff : Set Om := {ω | Tendsto (reg e θ ω) atTop (𝓝 0)}

/-- Prior probability of the state: each action is high with probability 3/10, independently. -/
noncomputable def prior (θ : Fin 2 → Bool) : ℝ := ∏ i, if θ i then 3/10 else 7/10

/-- `V`: the probability of the efficiency event. -/
noncomputable def V : ℝ := ∑ θ, prior θ * (P e θ).real (Eff e θ)

/-- `1{θ_{i_t} = max_i θ_i}`. -/
noncomputable def best (ω : Om) (t : ℕ) : ℝ :=
  if θ (act e ω t) = (θ 0 || θ 1) then 1 else 0

/-- `S_δ = (1-δ) E[ Σ_t δ^t 1{θ_{i_t} = max_i θ_i} ]`. -/
noncomputable def S (δ : ℝ) : ℝ :=
  (1 - δ) * ∑ θ, prior θ * ∫ ω, ∑' t, δ ^ t * best e θ ω t ∂(P e θ)

lemma prior_nonneg : 0 ≤ prior θ := by
  unfold prior; exact prod_nonneg fun i _ => by split_ifs <;> norm_num

/-- the four states -/
def th (a b : Bool) : Fin 2 → Bool := ![a, b]

lemma sum_states (F : (Fin 2 → Bool) → ℝ) :
    ∑ θ, F θ = F (th true true) + F (th true false) + F (th false true) + F (th false false) := by
  rw [show (univ : Finset (Fin 2 → Bool))
      = {th true true, th true false, th false true, th false false} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

lemma prior_th : prior (th true true) = 9/100 ∧ prior (th true false) = 21/100
    ∧ prior (th false true) = 21/100 ∧ prior (th false false) = 49/100 := by
  simp only [prior, th, Fin.prod_univ_two]; norm_num

/-! ### Speed: reduction to a finite sum -/

/-- Probability, at record `C`, of choosing an action whose value is the maximum. -/
noncomputable def rbest (C : Cnt) : ℝ :=
  ∑ i, G e.h e.l C i * if θ i = (θ 0 || θ 1) then 1 else 0

lemma Ev_add_one (f : Cnt → ℝ) : ∀ t C,
    Ev e.h e.l θ (t+1) f C = Ev e.h e.l θ t (fun D => Ev e.h e.l θ 1 f D) C := by
  intro t
  induction t with
  | zero => intro C; rfl
  | succ t ih =>
    intro C
    rw [Ev_succ, Ev_succ]
    simp_rw [ih]

lemma Ev_add_fun (f g : Cnt → ℝ) : ∀ t C,
    Ev e.h e.l θ t (fun D => f D + g D) C = Ev e.h e.l θ t f C + Ev e.h e.l θ t g C := by
  intro t
  induction t with
  | zero => intro C; rfl
  | succ t ih =>
    intro C
    simp only [Ev_succ, ih, mul_add, sum_add_distrib]

lemma Ev_one_used (j : Fin 2) (C : Cnt) :
    Ev e.h e.l θ 1 (fun D => (used D j : ℝ)) C = used C j + G e.h e.l C j := by
  rw [Ev_succ]
  simp only [Ev, used_add, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hi : ∀ i, ∑ s, G e.h e.l C i * w e.h e.l θ i s * ((used C j : ℝ) + if j = i then 1 else 0)
      = G e.h e.l C i * ((used C j : ℝ) + if j = i then 1 else 0) := by
    intro i
    rw [← sum_mul, ← mul_sum, w_sum, mul_one]
  simp only [hi]
  have := G_add e.h e.l C
  simp only [Fin.sum_univ_two, mul_add, mul_ite, mul_one, mul_zero]
  fin_cases j <;> norm_num <;> linear_combination (used C _ : ℝ) * this

lemma used_state (ω : Om) (t j) :
    (used (state e ω (t+1)) j : ℝ) = used (state e ω t) j + if act e ω t = j then 1 else 0 := by
  rw [state_succ, step, used_add, show choose e (state e ω t) (ω.1 t) = act e ω t from rfl]
  by_cases h : act e ω t = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma integrable_act (t j) :
    Integrable (fun ω => if act e ω t = j then (1:ℝ) else 0) (P e θ) := by
  have h1 : (fun ω => if act e ω t = j then (1:ℝ) else 0)
      = fun ω => (used (state e ω (t+1)) j : ℝ) - used (state e ω t) j := by
    funext ω; rw [used_state]; ring
  rw [h1]
  exact (integrable_run e θ (fun C => (used C j : ℝ)) (t+1)).sub
    (integrable_run e θ (fun C => (used C j : ℝ)) t)

lemma integral_act (t j) :
    ∫ ω, (if act e ω t = j then (1:ℝ) else 0) ∂(P e θ)
      = Ev e.h e.l θ t (fun C => G e.h e.l C j) 0 := by
  have h1 : (fun ω => if act e ω t = j then (1:ℝ) else 0)
      = fun ω => (used (state e ω (t+1)) j : ℝ) - used (state e ω t) j := by
    funext ω; rw [used_state]; ring
  rw [h1, integral_sub (integrable_run e θ (fun C => (used C j : ℝ)) (t+1))
      (integrable_run e θ (fun C => (used C j : ℝ)) t),
    law e θ (fun C => (used C j : ℝ)), law e θ (fun C => (used C j : ℝ)), Ev_add_one]
  simp only [Ev_one_used]
  rw [Ev_add_fun]; ring

lemma best_eq (ω t) : best e θ ω t = ∑ i : Fin 2,
    (if act e ω t = i then (1:ℝ) else 0) * (if θ i = (θ 0 || θ 1) then 1 else 0) := by
  unfold best
  rw [sum_eq_single (act e ω t)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

lemma integral_best (t) : Integrable (fun ω => best e θ ω t) (P e θ) ∧
    ∫ ω, best e θ ω t ∂(P e θ) = Ev e.h e.l θ t (rbest e θ) 0 := by
  simp_rw [best_eq]
  have hi : ∀ i ∈ (univ : Finset (Fin 2)), Integrable (fun ω =>
      (if act e ω t = i then (1:ℝ) else 0) * (if θ i = (θ 0 || θ 1) then 1 else 0)) (P e θ) :=
    fun i _ => (integrable_act e θ t i).mul_const _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_mul_const, integral_act]
  have lin : ∀ (n : ℕ) (C : Cnt), Ev e.h e.l θ n (rbest e θ) C
      = ∑ i : Fin 2, Ev e.h e.l θ n (fun D => G e.h e.l D i) C
          * (if θ i = (θ 0 || θ 1) then 1 else 0) := by
    intro n
    induction n with
    | zero => intro C; rfl
    | succ n ih =>
      intro C
      simp only [Ev_succ, ih, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
  rw [lin]

lemma best_01 (ω t) : 0 ≤ best e θ ω t ∧ best e θ ω t ≤ 1 := by
  unfold best; split_ifs <;> norm_num

variable {δ : ℝ}

lemma speed_tsum (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Summable (fun t => δ ^ t * Ev e.h e.l θ t (rbest e θ) 0) ∧
    (∀ t, 0 ≤ Ev e.h e.l θ t (rbest e θ) 0 ∧ Ev e.h e.l θ t (rbest e θ) 0 ≤ 1) ∧
    ∫ ω, ∑' t, δ ^ t * best e θ ω t ∂(P e θ) = ∑' t, δ ^ t * Ev e.h e.l θ t (rbest e θ) 0 := by
  have b01 : ∀ t, 0 ≤ Ev e.h e.l θ t (rbest e θ) 0 ∧ Ev e.h e.l θ t (rbest e θ) 0 ≤ 1 := by
    intro t
    rw [← (integral_best e θ t).2]
    refine ⟨integral_nonneg fun ω => (best_01 e θ ω t).1, ?_⟩
    calc ∫ ω, best e θ ω t ∂(P e θ) ≤ ∫ _, (1:ℝ) ∂(P e θ) :=
          integral_mono (integral_best e θ t).1 (integrable_const _)
            (fun ω => (best_01 e θ ω t).2)
      _ = 1 := by simp
  have geo := summable_geometric_of_lt_one h0 h1
  have sm : Summable (fun t => δ ^ t * Ev e.h e.l θ t (rbest e θ) 0) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg h0 _) (b01 t).1)
      (fun t => mul_le_of_le_one_right (pow_nonneg h0 _) (b01 t).2) geo
  refine ⟨sm, b01, ?_⟩
  have int : ∀ t, Integrable (fun ω => δ ^ t * best e θ ω t) (P e θ) :=
    fun t => (integral_best e θ t).1.const_mul _
  have val : ∀ t, ∫ ω, δ ^ t * best e θ ω t ∂(P e θ) = δ ^ t * Ev e.h e.l θ t (rbest e θ) 0 := by
    intro t; rw [integral_const_mul, (integral_best e θ t).2]
  have nm : ∀ t, ∫ ω, ‖δ ^ t * best e θ ω t‖ ∂(P e θ) = δ ^ t * Ev e.h e.l θ t (rbest e θ) 0 := by
    intro t
    rw [← val]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 _) (best_01 e θ ω t).1)
  rw [← integral_tsum_of_summable_integral_norm int (by simp_rw [nm]; exact sm)]
  simp_rw [val]

/-- The discounted sum lies between its truncation and the truncation plus the tail. -/
lemma speed_bounds (h0 : 0 ≤ δ) (h1 : δ < 1) (T : ℕ) :
    Dsum e.h e.l θ δ (rbest e θ) T 0 ≤ ∫ ω, ∑' t, δ ^ t * best e θ ω t ∂(P e θ) ∧
    ∫ ω, ∑' t, δ ^ t * best e θ ω t ∂(P e θ)
      ≤ Dsum e.h e.l θ δ (rbest e θ) T 0 + δ ^ T * (1 - δ)⁻¹ := by
  obtain ⟨sm, b01, eq⟩ := speed_tsum e θ h0 h1
  rw [eq, Dsum_eq]
  refine ⟨sm.sum_le_tsum _ (fun t _ => mul_nonneg (pow_nonneg h0 _) (b01 t).1), ?_⟩
  rw [← sm.sum_add_tsum_nat_add T]
  gcongr
  have geo := summable_geometric_of_lt_one h0 h1
  rw [← tsum_geometric_of_lt_one h0 h1, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun t => ?_) ((summable_nat_add_iff T).2 sm) (geo.mul_left _)
  rw [pow_add, mul_comm (δ ^ t)]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)) (b01 _).2

/-! ## 5. Events that happen almost surely -/

/-- Every type lies strictly inside the square. -/
def Inner (ω : Om) : Prop := ∀ t, (ω.1 t).1 ∈ Set.Ioo (0:ℝ) (1/2) ∧ (ω.1 t).2 ∈ Set.Ioo (0:ℝ) (1/2)

lemma unif_Ioo : ∀ᵐ x ∂unif, x ∈ Set.Ioo (0:ℝ) (1/2) := by
  unfold unif
  refine Measure.ae_smul_measure ?_ _
  rw [restrict_Ioo_eq_restrict_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

lemma ae_fst {p : (ℕ → ℝ × ℝ) → Prop} (h : ∀ᵐ f ∂(Measure.infinitePi fun _ : ℕ => nu), p f) :
    ∀ᵐ ω ∂(P e θ), p ω.1 := by
  unfold P
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma ae_snd {p : (Fin 2 × ℕ → Fin 3) → Prop}
    (h : ∀ᵐ f ∂(Measure.infinitePi fun q : Fin 2 × ℕ => sigLaw e θ q.1), p f) :
    ∀ᵐ ω ∂(P e θ), p ω.2 := by
  unfold P
  exact Measure.quasiMeasurePreserving_snd.ae h

lemma ae_inner : ∀ᵐ ω ∂(P e θ), Inner ω := by
  refine ae_fst e θ (p := fun f => ∀ t, (f t).1 ∈ Set.Ioo (0:ℝ) (1/2) ∧ (f t).2 ∈ Set.Ioo (0:ℝ) (1/2)) ?_
  rw [ae_all_iff]
  intro t
  have h1 : ∀ᵐ x ∂nu, x.1 ∈ Set.Ioo (0:ℝ) (1/2) ∧ x.2 ∈ Set.Ioo (0:ℝ) (1/2) := by
    unfold nu
    exact (Measure.quasiMeasurePreserving_fst.ae unif_Ioo).and
      (Measure.quasiMeasurePreserving_snd.ae unif_Ioo)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => nu) t).quasiMeasurePreserving.ae h1

/-- In i.i.d. draws, a set of positive probability is hit after every date. -/
lemma ae_often {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : Set X) (hR : MeasurableSet R) (pos : μ R ≠ 0) :
    ∀ᵐ f ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ n, ∃ t ≥ n, f t ∈ R := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have lt1 : μ Rᶜ < 1 := by
    rw [prob_compl_eq_one_sub hR]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) pos
  have bnd : ∀ m, (Measure.infinitePi fun _ : ℕ => μ) {f | ¬∃ t ≥ n, f t ∈ R} ≤ (μ Rᶜ) ^ m := by
    intro m
    have sub : {f : ℕ → X | ¬∃ t ≥ n, f t ∈ R} ⊆ Set.pi (Ico n (n+m)) (fun _ => Rᶜ) := by
      intro f hf t ht h
      exact hf ⟨t, (mem_Ico.1 (mem_coe.1 ht)).1, h⟩
    refine (measure_mono sub).trans ?_
    rw [Measure.infinitePi_pi _ (fun _ _ => hR.compl), prod_const, Nat.card_Ico]
    simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt1) bnd)
    (zero_le)

lemma ae_region (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) (pos : nu R ≠ 0) :
    ∀ᵐ ω ∂(P e θ), ∀ n, ∃ t ≥ n, ω.1 t ∈ R :=
  ae_fst e θ (p := fun f => ∀ n, ∃ t ≥ n, f t ∈ R) (ae_often nu R hR pos)

/-- Signals of probability zero never occur. -/
lemma ae_support : ∀ᵐ ω ∂(P e θ), ∀ q : Fin 2 × ℕ, w e.h e.l θ q.1 (ω.2 q) ≠ 0 := by
  refine ae_snd e θ (p := fun f => ∀ q : Fin 2 × ℕ, w e.h e.l θ q.1 (f q) ≠ 0) ?_
  rw [ae_all_iff]
  intro q
  have h1 : ∀ᵐ s ∂(sigLaw e θ q.1), w e.h e.l θ q.1 s ≠ 0 := by
    rw [ae_iff_of_countable]
    intro s hs c
    rw [sigLaw_singleton, c, ENNReal.ofReal_zero] at hs
    exact hs rfl
  exact (measurePreserving_eval_infinitePi (fun q : Fin 2 × ℕ => sigLaw e θ q.1)
    q).quasiMeasurePreserving.ae h1

/-- A signal of positive probability eventually occurs in the stream of an action. -/
lemma ae_occurs (i : Fin 2) (s : Fin 3) (pos : 0 < w e.h e.l θ i s) :
    ∀ᵐ ω ∂(P e θ), ∃ k, ω.2 (i, k) = s := by
  refine ae_snd e θ (p := fun f => ∃ k, f (i, k) = s) ?_
  rw [ae_iff]
  set μ := Measure.infinitePi fun q : Fin 2 × ℕ => sigLaw e θ q.1
  have lt1 : sigLaw e θ i {s}ᶜ < 1 := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, sigLaw_singleton]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num)
      (by simpa [ENNReal.ofReal_eq_zero] using not_le.2 pos)
  have bnd : ∀ m, μ {f | ¬∃ k, f (i, k) = s} ≤ (sigLaw e θ i {s}ᶜ) ^ m := by
    intro m
    set J : Finset (Fin 2 × ℕ) := (range m).image fun k => (i, k)
    have sub : {f : Fin 2 × ℕ → Fin 3 | ¬∃ k, f (i, k) = s} ⊆ Set.pi J (fun _ => ({s} : Set (Fin 3))ᶜ) := by
      intro f hf q hq h
      obtain ⟨k, _, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      exact hf ⟨k, h⟩
    refine (measure_mono sub).trans ?_
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    rw [prod_image (by intro a _ b _ h; simpa using h)]
    simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt1) bnd)
    (zero_le)

/-! ### Facts about the path of records -/

/-- The record counts exactly the used part of each signal stream. -/
lemma count_state (ω : Om) : ∀ t i s,
    state e ω t i s = ((range (used (state e ω t) i)).filter fun k => ω.2 (i, k) = s).card := by
  intro t
  induction t with
  | zero => intro i s; simp [state, run, used]
  | succ t ih =>
    intro i s
    rw [state_succ, step]
    set C := state e ω t
    set a := choose e C (ω.1 t)
    rw [used_add]
    by_cases h : i = a
    · subst h
      simp only [↓reduceIte, range_add_one, filter_insert, add, true_and]
      by_cases hs : s = ω.2 (a, used C a)
      · rw [if_pos hs, if_pos hs.symm, card_insert_of_notMem (by simp), ← ih]
      · rw [if_neg hs, if_neg (Ne.symm hs), add_zero, ← ih]
    · simp only [h, ↓reduceIte, add_zero, add, false_and]
      exact ih i s

lemma state_mono (ω : Om) {t t' : ℕ} (h : t ≤ t') (i s) : state e ω t i s ≤ state e ω t' i s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ih ?_
    rw [state_succ, step]
    exact Nat.le_add_right _ _

lemma used_mono (ω : Om) {t t' : ℕ} (h : t ≤ t') (i) : used (state e ω t) i ≤ used (state e ω t') i :=
  sum_le_sum fun s _ => state_mono e ω h i s

lemma used_step (ω : Om) (t) : used (state e ω (t+1)) (act e ω t) = used (state e ω t) (act e ω t) + 1 := by
  rw [state_succ, step, used_add]; simp [act]

/-- If an action is taken again and again, it is taken arbitrarily often. -/
lemma used_unbounded (ω : Om) (i) (h : ∀ n, ∃ t ≥ n, act e ω t = i) :
    ∀ N, ∃ n, N ≤ used (state e ω n) i := by
  intro N
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨t, ht, ha⟩ := h n
    refine ⟨t+1, ?_⟩
    have := used_step e ω t
    rw [ha] at this
    have := used_mono e ω ht i
    omega

/-! ## 6. The two experiments -/

/-- The three-signal experiment: signals `0`, `1` (= a, b) and `2` (= bad). -/
def hφ : Fin 3 → ℚ := ![3/10, 7/10, 0]
def lφ : Fin 3 → ℚ := ![3/25, 7/1000, 873/1000]

/-- The experiment of the counterexample: bad news whose intensity is random and observed
(3/5 with probability 3/10, 99/100 with probability 7/10). -/
noncomputable def phi : Experiment where
  h := fun s => (hφ s : ℝ)
  l := fun s => (lφ s : ℝ)
  h_nonneg := fun s => by fin_cases s <;> simp [hφ] <;> norm_num
  l_nonneg := fun s => by fin_cases s <;> simp [lφ] <;> norm_num
  h_sum := by simp [hφ, Fin.sum_univ_three]; norm_num
  l_sum := by simp [lφ, Fin.sum_univ_three]; norm_num

/-- Binary bad news `φ^p`: bad news (signal `2`) with probability `p` if the action is low
value, never if it is high value; otherwise signal `0`. Signal `1` is never used. -/
noncomputable def bbn (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Experiment where
  h := ![1, 0, 0]
  l := ![1 - p, 0, p]
  h_nonneg := fun s => by fin_cases s <;> simp
  l_nonneg := fun s => by fin_cases s <;> simp <;> linarith
  h_sum := by simp [Fin.sum_univ_three]
  l_sum := by simp [Fin.sum_univ_three]

/-! ### Balance of the three-signal experiment: lower bound -/

/-- Both actions have had a signal and none has had bad news. -/
def Succ (C : Cnt) : Prop := ∀ i, C i 2 = 0 ∧ 1 ≤ C i 0 + C i 1

instance : DecidablePred Succ := fun C => by unfold Succ; infer_instance

lemma bel_phi_nobad (c : Fin 3 → ℕ) (h : c 2 = 0) :
    bel phi.h phi.l c = 3 / (3 + 7 * ((2/5)^(c 0) * (1/100)^(c 1))) := by
  have a : (0:ℝ) < (3/10)^(c 0) * (7/10)^(c 1) := by positivity
  have e1 : (∏ s, phi.h s ^ c s) = (3/10)^(c 0) * (7/10)^(c 1) := by
    simp [phi, hφ, Fin.prod_univ_three, h]
  have e2 : (∏ s, phi.l s ^ c s)
      = ((3/10)^(c 0) * (7/10)^(c 1)) * ((2/5)^(c 0) * (1/100)^(c 1)) := by
    simp only [phi, lφ, Fin.prod_univ_three, h, pow_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Rat.cast_div, Rat.cast_ofNat]
    rw [show (3/25 : ℝ) = 3/10 * (2/5) by norm_num, show (7/1000 : ℝ) = 7/10 * (1/100) by norm_num,
      mul_pow, mul_pow]
    ring
  unfold bel
  rw [e1, e2]
  set x := (3/10 : ℝ)^(c 0) * (7/10)^(c 1)
  set y := (2/5 : ℝ)^(c 0) * (1/100)^(c 1)
  have hy : 0 < y := by positivity
  rw [show 3 * x + 7 * (x * y) = x * (3 + 7 * y) by ring, show 3 * x = x * 3 by ring,
    mul_div_mul_left _ _ a.ne']

lemma bel_phi_bad (c : Fin 3 → ℕ) (h : c 2 ≠ 0) : bel phi.h phi.l c = 0 := by
  have : (∏ s, phi.h s ^ c s) = 0 := by
    simp [phi, hφ, Fin.prod_univ_three, h]
  simp [bel, this]

lemma bel_nonneg (e : Experiment) (c) : 0 ≤ bel e.h e.l c := by
  unfold bel
  have a : 0 ≤ ∏ s, e.h s ^ c s := prod_nonneg fun s _ => pow_nonneg (e.h_nonneg s) _
  have b : 0 ≤ ∏ s, e.l s ^ c s := prod_nonneg fun s _ => pow_nonneg (e.l_nonneg s) _
  positivity

lemma bel_phi_le (c) : bel phi.h phi.l c ≤ 1 := by
  by_cases h : c 2 = 0
  · rw [bel_phi_nobad c h, div_le_one (by positivity)]
    have : (0:ℝ) ≤ 7 * ((2/5)^(c 0) * (1/100)^(c 1)) := by positivity
    linarith
  · rw [bel_phi_bad c h]; norm_num

/-- After `n ≥ 1` good signals (no bad) the belief is at least `3/(3+7 (2/5)^n)`. -/
lemma bel_phi_ge (c : Fin 3 → ℕ) (h : c 2 = 0) (n : ℕ) (hn : n ≤ c 0 + c 1) :
    3 / (3 + 7 * (2/5 : ℝ)^n) ≤ bel phi.h phi.l c := by
  rw [bel_phi_nobad c h]
  have : (2/5 : ℝ)^(c 0) * (1/100)^(c 1) ≤ (2/5)^n := by
    calc (2/5 : ℝ)^(c 0) * (1/100)^(c 1) ≤ (2/5)^(c 0) * (2/5)^(c 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/100:ℝ) ≤ 2/5) _) (by positivity)
      _ = (2/5)^(c 0 + c 1) := by rw [pow_add]
      _ ≤ (2/5)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  gcongr

lemma nu_pos_rect (a b c d : ℝ) (h1 : 0 ≤ a) (h2 : a < b) (h3 : b ≤ 1/2) (h4 : 0 ≤ c)
    (h5 : c < d) (h6 : d ≤ 1/2) : nu (Set.Ioo a b ×ˢ Set.Ioo c d) ≠ 0 := by
  have u : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1/2 → unif (Set.Ioo a b) ≠ 0 := by
    intro a b h1 h2 h3
    have : Set.Ioo a b ∩ Set.Icc 0 (1/2) = Set.Ioo a b :=
      Set.inter_eq_left.2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo, this, Real.volume_Ioo,
      smul_eq_mul]
    exact mul_ne_zero (by norm_num) (by simpa [ENNReal.ofReal_eq_zero] using h2)
  rw [nu, Measure.prod_prod]
  exact mul_ne_zero (u a b h1 h2 h3) (u c d h4 h5 h6)

lemma state_eventually (ω : Om) (i) (N : ℕ) (h : N ≤ used (state e ω n) i) (t) (ht : n ≤ t) :
    N ≤ used (state e ω t) i := h.trans (used_mono e ω ht i)

/-- From a success record, in state (high, high), learning is efficient. -/
lemma succ_eff (T : ℕ) : ∀ᵐ ω ∂(P phi (th true true)),
    Succ (state phi ω T) → ω ∈ Eff phi (th true true) := by
  have R0 : MeasurableSet (Set.Ioo (249/500 : ℝ) (1/2) ×ˢ Set.Ioo (0:ℝ) (1/500)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have R1 : MeasurableSet (Set.Ioo (0:ℝ) (1/500) ×ˢ Set.Ioo (249/500 : ℝ) (1/2)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  filter_upwards [ae_support phi (th true true),
    ae_region phi (th true true) _ R0
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)),
    ae_region phi (th true true) _ R1
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))] with ω sup h0 h1 hS
  have nobad : ∀ t i, state phi ω t i 2 = 0 := by
    intro t i
    rw [count_state, card_eq_zero, filter_eq_empty_iff]
    intro k _ c
    apply sup (i, k)
    rw [c]
    fin_cases i <;> simp [w, th, phi, hφ]
  have good : ∀ t ≥ T, ∀ i, 1/2 + 1/60 ≤ bel phi.h phi.l (state phi ω t i) := by
    intro t ht i
    have h1 : 1 ≤ state phi ω t i 0 + state phi ω t i 1 :=
      le_trans (hS i).2 (Nat.add_le_add (state_mono phi ω ht i 0) (state_mono phi ω ht i 1))
    refine le_trans ?_ (bel_phi_ge _ (nobad t i) 1 h1)
    norm_num
  have often : ∀ i : Fin 2, ∀ n, ∃ t ≥ n, act phi ω t = i := by
    intro i n
    fin_cases i
    · obtain ⟨t, ht, hr⟩ := h0 (max n T)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have a := good t (le_trans (le_max_right _ _) ht) 0
      have b := bel_phi_le (state phi ω t 1)
      show choose phi (state phi ω t) (ω.1 t) = 0
      unfold choose
      rw [if_pos]
      linarith [hr.1.1, hr.2.2]
    · obtain ⟨t, ht, hr⟩ := h1 (max n T)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have a := good t (le_trans (le_max_right _ _) ht) 1
      have b := bel_phi_le (state phi ω t 0)
      show choose phi (state phi ω t) (ω.1 t) = 1
      unfold choose
      rw [if_neg]
      push Not
      linarith [hr.1.2, hr.2.1]
  have lim : ∀ i : Fin 2, Tendsto (fun t => bel phi.h phi.l (state phi ω t i)) atTop (𝓝 1) := by
    intro i
    have low : Tendsto (fun n : ℕ => 3 / (3 + 7 * (2/5 : ℝ)^n)) atTop (𝓝 1) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2/5 by norm_num)
        (by norm_num : (2/5:ℝ) < 1)
      have := (tendsto_const_nhds (x := (3:ℝ))).div
        ((tendsto_const_nhds (x := (3:ℝ))).add (h.const_mul 7)) (by norm_num)
      have e1 : (3:ℝ) / (3 + 7 * 0) = 1 := by norm_num
      rw [e1] at this
      exact this
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 low ε hε
    obtain ⟨t0, ht0⟩ := used_unbounded phi ω i (often i) n
    refine ⟨t0, fun t ht => ?_⟩
    have u : n ≤ state phi ω t i 0 + state phi ω t i 1 := by
      have := ht0.trans (used_mono phi ω ht i)
      simpa [used, Fin.sum_univ_three, nobad t i] using this
    have a := bel_phi_ge _ (nobad t i) n u
    have b := bel_phi_le (state phi ω t i)
    have c := hn n le_rfl
    rw [Real.dist_eq, abs_lt] at c ⊢
    constructor <;> linarith [c.1, c.2]
  show Tendsto (reg phi (th true true) ω) atTop (𝓝 0)
  have bnd : Tendsto (fun t => (1 - bel phi.h phi.l (state phi ω t 0))
      + (1 - bel phi.h phi.l (state phi ω t 1))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (lim 0)
    have := this.add ((tendsto_const_nhds (x := (1:ℝ))).sub (lim 1))
    simpa using this
  have val : ∀ t, 0 ≤ reg phi (th true true) ω t ∧ reg phi (th true true) ω t
      ≤ (1 - bel phi.h phi.l (state phi ω t 0)) + (1 - bel phi.h phi.l (state phi ω t 1)) := by
    intro t
    have a := bel_phi_le (state phi ω t 0)
    have b := bel_phi_le (state phi ω t 1)
    unfold reg
    have e0 : pay (th true true) (ω.1 t) 0 = (ω.1 t).1 + 1 := by simp [pay, th]
    have e1 : pay (th true true) (ω.1 t) 1 = (ω.1 t).2 + 1 := by simp [pay, th]
    by_cases c : (ω.1 t).2 + bel phi.h phi.l (state phi ω t 1)
        ≤ (ω.1 t).1 + bel phi.h phi.l (state phi ω t 0)
    · have : act phi ω t = 0 := by unfold act choose; rw [if_pos c]
      rw [this, e0, e1]
      refine ⟨by linarith [le_max_left ((ω.1 t).1 + 1) ((ω.1 t).2 + 1)], ?_⟩
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    · have : act phi ω t = 1 := by unfold act choose; rw [if_neg c]
      rw [this, e0, e1]
      refine ⟨by linarith [le_max_right ((ω.1 t).1 + 1) ((ω.1 t).2 + 1)], ?_⟩
      rw [sub_le_iff_le_add]
      exact max_le (by push Not at c; linarith) (by linarith)
  exact squeeze_zero (fun t => (val t).1) (fun t => (val t).2) bnd

/-- In state (low, low) learning is efficient. -/
lemma low_eff : ∀ᵐ ω ∂(P phi (th false false)), ω ∈ Eff phi (th false false) := by
  have R0 : MeasurableSet (Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0:ℝ) (1/4)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have R1 : MeasurableSet (Set.Ioo (0:ℝ) (1/4) ×ˢ Set.Ioo (1/4 : ℝ) (1/2)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have pos : ∀ i, 0 < w phi.h phi.l (th false false) i 2 := by
    intro i; fin_cases i <;> simp [w, th, phi, lφ]
  filter_upwards [ae_occurs phi (th false false) 0 2 (pos 0),
    ae_occurs phi (th false false) 1 2 (pos 1),
    ae_region phi (th false false) _ R0
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)),
    ae_region phi (th false false) _ R1
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))] with ω b0 b1 h0 h1
  have occ : ∀ i : Fin 2, ∃ k, ω.2 (i, k) = 2 := by
    intro i; fin_cases i
    exacts [b0, b1]
  have zero : ∀ i : Fin 2, (∀ n, ∃ t ≥ n, act phi ω t = i) →
      ∃ t0, ∀ t ≥ t0, bel phi.h phi.l (state phi ω t i) = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := occ i
    obtain ⟨t0, ht0⟩ := used_unbounded phi ω i hi (k+1)
    refine ⟨t0, fun t ht => bel_phi_bad _ ?_⟩
    rw [count_state]
    refine (card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 ?_, hk⟩⟩).ne'
    exact ht0.trans (used_mono phi ω ht i)
  have some : (∀ n, ∃ t ≥ n, act phi ω t = 0) ∨ (∀ n, ∃ t ≥ n, act phi ω t = 1) := by
    by_contra c
    push Not at c
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := c
    have a := hn (max n m) (le_max_left _ _)
    have b := hm (max n m) (le_max_right _ _)
    omega
  have both : (∀ n, ∃ t ≥ n, act phi ω t = 0) ∧ (∀ n, ∃ t ≥ n, act phi ω t = 1) := by
    rcases some with h | h
    · refine ⟨h, fun n => ?_⟩
      obtain ⟨t0, ht0⟩ := zero 0 h
      obtain ⟨t, ht, hr⟩ := h1 (max n t0)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      show choose phi (state phi ω t) (ω.1 t) = 1
      unfold choose
      refine if_neg ?_
      rw [ht0 t (le_trans (le_max_right _ _) ht)]
      push Not
      have := bel_nonneg phi (state phi ω t 1)
      linarith [hr.1.2, hr.2.1]
    · refine ⟨fun n => ?_, h⟩
      obtain ⟨t0, ht0⟩ := zero 1 h
      obtain ⟨t, ht, hr⟩ := h0 (max n t0)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      show choose phi (state phi ω t) (ω.1 t) = 0
      unfold choose
      refine if_pos ?_
      rw [ht0 t (le_trans (le_max_right _ _) ht)]
      have := bel_nonneg phi (state phi ω t 0)
      linarith [hr.1.1, hr.2.2]
  obtain ⟨t0, ht0⟩ := zero 0 both.1
  obtain ⟨t1, ht1⟩ := zero 1 both.2
  show Tendsto (reg phi (th false false) ω) atTop (𝓝 0)
  refine tendsto_atTop_of_eventually_const (i₀ := max t0 t1) fun t ht => ?_
  have a := ht0 t (le_trans (le_max_left _ _) ht)
  have b := ht1 t (le_trans (le_max_right _ _) ht)
  unfold reg
  have e0 : pay (th false false) (ω.1 t) 0 = (ω.1 t).1 := by simp [pay, th]
  have e1 : pay (th false false) (ω.1 t) 1 = (ω.1 t).2 := by simp [pay, th]
  by_cases c : (ω.1 t).2 ≤ (ω.1 t).1
  · have : act phi ω t = 0 := by unfold act choose; rw [a, b, if_pos (by linarith)]
    rw [this, e0, e1, max_eq_left c, sub_self]
  · have : act phi ω t = 1 := by
      unfold act choose; rw [a, b, if_neg (fun h => c (by linarith))]
    rw [this, e0, e1, max_eq_right (by linarith), sub_self]

/-- In a state with exactly one high action, from some date on only that action is taken. -/
lemma mixed_eff (hi lo : Fin 2) (hne : hi ≠ lo) (θ : Fin 2 → Bool) (th1 : θ hi = true)
    (th0 : θ lo = false) : ∀ᵐ ω ∂(P phi θ), ω ∈ Eff phi θ := by
  have R0 : MeasurableSet (Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0:ℝ) (1/4)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have R1 : MeasurableSet (Set.Ioo (0:ℝ) (1/4) ×ˢ Set.Ioo (1/4 : ℝ) (1/2)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have pos : 0 < w phi.h phi.l θ lo 2 := by simp [w, th0, phi, lφ]
  filter_upwards [ae_occurs phi θ lo 2 pos, ae_support phi θ, ae_inner phi θ,
    ae_region phi θ _ R0
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)),
    ae_region phi θ _ R1
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))] with ω bad sup inn h0 h1
  have nobad : ∀ t, state phi ω t hi 2 = 0 := by
    intro t
    rw [count_state, card_eq_zero, filter_eq_empty_iff]
    intro k _ c
    apply sup (hi, k)
    rw [c]
    simp [w, th1, phi, hφ]
  -- at beliefs where `lo` is at 0, a type favouring `hi` picks it
  have pick : ∀ n, (∀ t ≥ n, bel phi.h phi.l (state phi ω t lo) = 0) →
      ∃ t ≥ n, act phi ω t = hi := by
    intro n hz
    have two : (hi = 0 ∧ lo = 1) ∨ (hi = 1 ∧ lo = 0) := by omega
    rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t, ht, hr⟩ := h0 n
      refine ⟨t, ht, ?_⟩
      show choose phi (state phi ω t) (ω.1 t) = 0
      unfold choose
      rw [if_pos]
      rw [hz t ht]
      have := bel_nonneg phi (state phi ω t 0)
      linarith [hr.1.1, hr.2.2]
    · obtain ⟨t, ht, hr⟩ := h1 n
      refine ⟨t, ht, ?_⟩
      show choose phi (state phi ω t) (ω.1 t) = 1
      unfold choose
      rw [if_neg]
      push Not
      rw [hz t ht]
      have := bel_nonneg phi (state phi ω t 1)
      linarith [hr.1.2, hr.2.1]
  have fin : ¬ ∀ n, ∃ t ≥ n, act phi ω t = lo := by
    intro often
    obtain ⟨k, hk⟩ := bad
    obtain ⟨t0, ht0⟩ := used_unbounded phi ω lo often (k+1)
    have zero : ∀ t ≥ t0, bel phi.h phi.l (state phi ω t lo) = 0 := by
      intro t ht
      refine bel_phi_bad _ ?_
      rw [count_state]
      refine (card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 ?_, hk⟩⟩).ne'
      exact ht0.trans (used_mono phi ω ht lo)
    obtain ⟨t2, ht2, hact⟩ := pick t0 zero
    have one : 1 ≤ used (state phi ω (t2+1)) hi := by
      have := used_step phi ω t2
      rw [hact] at this; omega
    obtain ⟨t, ht, ha⟩ := often (max (t2+1) t0)
    have a : 1/2 + 1/60 ≤ bel phi.h phi.l (state phi ω t hi) := by
      have u := one.trans (used_mono phi ω (le_trans (le_max_left _ _) ht) hi)
      have h1 : 1 ≤ state phi ω t hi 0 + state phi ω t hi 1 := by
        simpa [used, Fin.sum_univ_three, nobad t] using u
      refine le_trans ?_ (bel_phi_ge _ (nobad t) 1 h1)
      norm_num
    have b := zero t (le_trans (le_max_right _ _) ht)
    have i1 := (inn t).1
    have i2 := (inn t).2
    have two : (hi = 0 ∧ lo = 1) ∨ (hi = 1 ∧ lo = 0) := by omega
    rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : act phi ω t = 0 := by
        show choose phi (state phi ω t) (ω.1 t) = 0
        unfold choose
        rw [if_pos (by rw [b]; linarith [i1.1, i2.2])]
      rw [this] at ha; exact absurd ha (by decide)
    · have : act phi ω t = 1 := by
        show choose phi (state phi ω t) (ω.1 t) = 1
        unfold choose
        rw [if_neg (by rw [b]; push Not; linarith [i1.2, i2.1])]
      rw [this] at ha; exact absurd ha (by decide)
  push Not at fin
  obtain ⟨n, hn⟩ := fin
  show Tendsto (reg phi θ ω) atTop (𝓝 0)
  refine tendsto_atTop_of_eventually_const (i₀ := n) fun t ht => ?_
  have a : act phi ω t = hi := by
    have := hn t ht
    omega
  have i1 := (inn t).1
  have i2 := (inn t).2
  unfold reg
  rw [a]
  have two : (hi = 0 ∧ lo = 1) ∨ (hi = 1 ∧ lo = 0) := by omega
  rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e0 : pay θ (ω.1 t) 0 = (ω.1 t).1 + 1 := by simp [pay, th1]
    have e1 : pay θ (ω.1 t) 1 = (ω.1 t).2 := by simp [pay, th0]
    rw [e0, e1, max_eq_left (by linarith [i1.1, i2.2]), sub_self]
  · have e0 : pay θ (ω.1 t) 0 = (ω.1 t).1 := by simp [pay, th0]
    have e1 : pay θ (ω.1 t) 1 = (ω.1 t).2 + 1 := by simp [pay, th1]
    rw [e0, e1, max_eq_right (by linarith [i1.2, i2.1]), sub_self]

/-- The success probability within three periods, as computed. -/
def succ3 : ℚ := Ev hφ lφ (th true true) 3 (fun C => if Succ C then 1 else 0) 0

/-- The lower bound for the balance of the three-signal experiment. -/
def vStar : ℚ := 91/100 + 9/100 * succ3

lemma real_one_of_ae (θ) (A : Set Om) (h : ∀ᵐ ω ∂(P e θ), ω ∈ A) : (P e θ).real A = 1 := by
  have : (A : Set Om) =ᵐ[P e θ] (Set.univ : Set Om) := by
    filter_upwards [h] with ω hω
    exact ⟨fun _ => trivial, fun _ => hω⟩
  rw [measureReal_congr this, probReal_univ]

theorem V_phi_ge : (vStar : ℝ) ≤ V phi := by
  unfold V
  rw [sum_states]
  obtain ⟨p1, p2, p3, p4⟩ := prior_th
  rw [p1, p2, p3, p4,
    real_one_of_ae phi _ _ (mixed_eff 0 1 (by decide) (th true false) rfl rfl),
    real_one_of_ae phi _ _ (mixed_eff 1 0 (by decide) (th false true) rfl rfl),
    real_one_of_ae phi _ _ low_eff]
  have key : (succ3 : ℝ) ≤ (P phi (th true true)).real (Eff phi (th true true)) := by
    have c : (succ3 : ℝ)
        = ∫ ω, (if Succ (state phi ω 3) then (1:ℝ) else 0) ∂(P phi (th true true)) := by
      rw [law phi (th true true) (fun C => if Succ C then (1:ℝ) else 0), succ3, ← Ev_cast]
      congr 1
      funext C; split_ifs <;> simp
    have m : MeasurableSet {ω | Succ (state phi ω 3)} :=
      measurable_state phi 3 (MeasurableSet.of_discrete (s := {C | Succ C}))
    have i : ∫ ω, (if Succ (state phi ω 3) then (1:ℝ) else 0) ∂(P phi (th true true))
        = (P phi (th true true)).real {ω | Succ (state phi ω 3)} := by
      rw [← integral_indicator_one m]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [c, i]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [succ_eff 3] with ω h hs
    exact h hs
  unfold vStar
  push_cast
  linarith

/-! ### Balance of binary bad news: upper bound -/

variable (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)

/-- belief after `n` good signals under `φ^p`, with `q = 1 - p` -/
def bq {K : Type*} [Field K] (q : K) (n : ℕ) : K := 3 / (3 + 7 * q ^ n)

lemma bel_bbn_good (c : Fin 3 → ℕ) (hc1 : c 1 = 0) (hc2 : c 2 = 0) :
    bel (bbn p h0 h1).h (bbn p h0 h1).l c = bq (1 - p) (c 0) := by
  simp [bel, bbn, bq, Fin.prod_univ_three, hc1, hc2]

lemma bel_bbn_bad (c : Fin 3 → ℕ) (hc2 : c 2 ≠ 0) :
    bel (bbn p h0 h1).h (bbn p h0 h1).l c = 0 := by
  simp [bel, bbn, Fin.prod_univ_three, hc2]

lemma bq_mono {q q' : ℝ} (a : 0 ≤ q) (b : q ≤ q') (n) : bq q' n ≤ bq q n := by
  unfold bq
  have : q ^ n ≤ q' ^ n := pow_le_pow_left₀ a b n
  have : 0 ≤ q ^ n := pow_nonneg a n
  gcongr

lemma bq_le_one {q : ℝ} (a : 0 ≤ q) (n) : bq q n ≤ 1 := by
  unfold bq
  have : 0 ≤ q ^ n := pow_nonneg a n
  rw [div_le_one (by linarith)]; linarith

lemma bq_nonneg {q : ℝ} (a : 0 ≤ q) (n) : 0 ≤ bq q n := by
  unfold bq
  have : 0 ≤ q ^ n := pow_nonneg a n
  positivity

lemma bq_succ {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1) (n) : bq q n ≤ bq q (n+1) := by
  unfold bq
  have : q ^ (n+1) ≤ q ^ n := pow_le_pow_of_le_one a b (Nat.le_succ n)
  have : 0 ≤ q ^ (n+1) := pow_nonneg a _
  gcongr

lemma Fg_mono : Monotone (Fg : ℝ → ℝ) := by
  intro a b hab
  have h := measure_mono (μ := nu) (s := {x : ℝ × ℝ | x.2 ≤ x.1 + a}) (t := {x | x.2 ≤ x.1 + b})
    (fun x (hx : x.2 ≤ x.1 + a) => show x.2 ≤ x.1 + b by linarith)
  rw [nu_choice, nu_choice] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Fg_nonneg b)).1 h

lemma Fg_le_one (g : ℝ) : Fg g ≤ 1 := by
  have := Fg_nonneg (-g); rw [Fg_neg] at this; linarith

lemma Fg_top {g : ℝ} (h : 1/2 ≤ g) : Fg g = 1 := by
  unfold Fg
  split_ifs with a b c
  · linarith
  · linarith
  · have : g = 1/2 := le_antisymm c h
    subst this; norm_num
  · rfl

/-- Two actions with `n` and `m` good signals and no bad news. -/
def Good (C : Cnt) (n m : ℕ) : Prop :=
  C 0 0 = n ∧ C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 0 = m ∧ C 1 1 = 0 ∧ C 1 2 = 0

lemma good_add0 {C n m} (h : Good C n m) : Good (add C 0 0) (n+1) m := by
  unfold Good add at *; simp [h]

lemma good_add1 {C n m} (h : Good C n m) : Good (add C 1 0) n (m+1) := by
  unfold Good add at *; simp [h]

/-- Lower bound, for all `q ∈ [a,b]`, of the probability of being in the abandonment region
(belief gap at least 1/2) after `d` periods, both actions being high value. -/
noncomputable def Xab (a b : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, n, m => if 1/2 ≤ bq b n - bq a m ∨ 1/2 ≤ bq b m - bq a n then 1 else 0
  | d+1, n, m => if 1/2 ≤ bq b n - bq a m ∨ 1/2 ≤ bq b m - bq a n then 1 else
      min (Fg (bq b n - bq a m) * Xab a b d (n+1) m
            + (1 - Fg (bq b n - bq a m)) * Xab a b d n (m+1))
          (Fg (bq a n - bq b m) * Xab a b d (n+1) m
            + (1 - Fg (bq a n - bq b m)) * Xab a b d n (m+1))

/-- the abandonment region -/
def Aband (C : Cnt) : Prop :=
  C 0 2 = 0 ∧ C 1 2 = 0 ∧
  (1/2 ≤ bq (1-p) (C 0 0) - bq (1-p) (C 1 0) ∨ 1/2 ≤ bq (1-p) (C 1 0) - bq (1-p) (C 0 0))

noncomputable instance : DecidablePred (Aband p) := fun C => by
  unfold Aband; exact Classical.propDecidable _

noncomputable def iab (C : Cnt) : ℝ := if Aband p C then 1 else 0

lemma w_bbn (i : Fin 2) (s : Fin 3) :
    w (bbn p h0 h1).h (bbn p h0 h1).l (th true true) i s = if s = 0 then 1 else 0 := by
  have : th true true i = true := by fin_cases i <;> rfl
  unfold w; rw [this]
  fin_cases s <;> simp [bbn]

lemma Ev_bbn (f : Cnt → ℝ) (d C) :
    Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) (d+1) f C
      = G (bbn p h0 h1).h (bbn p h0 h1).l C 0
          * Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) d f (add C 0 0)
        + G (bbn p h0 h1).h (bbn p h0 h1).l C 1
          * Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) d f (add C 1 0) := by
  rw [Ev_succ]
  simp [w_bbn, Fin.sum_univ_two]

lemma G_good {C n m} (h : Good C n m) :
    G (bbn p h0 h1).h (bbn p h0 h1).l C 0 = Fg (bq (1-p) n - bq (1-p) m)
    ∧ G (bbn p h0 h1).h (bbn p h0 h1).l C 1 = 1 - Fg (bq (1-p) n - bq (1-p) m) := by
  obtain ⟨a, b, c, d, e', f⟩ := h
  have e0 : G (bbn p h0 h1).h (bbn p h0 h1).l C 0 = Fg (bq (1-p) n - bq (1-p) m) := by
    unfold G
    rw [show (1:Fin 2) - 0 = 1 by decide, bel_bbn_good p h0 h1 _ b c,
      bel_bbn_good p h0 h1 _ e' f, a, d]
  refine ⟨e0, ?_⟩
  have := G_add (bbn p h0 h1).h (bbn p h0 h1).l C
  rw [e0] at this; linarith

lemma ev_nonneg (e : Experiment) (θ) (f : Cnt → ℝ) (hf : ∀ C, 0 ≤ f C) : ∀ d C,
    0 ≤ Ev e.h e.l θ d f C := by
  intro d
  induction d with
  | zero => exact hf
  | succ d ih =>
    intro C
    rw [Ev_succ]
    refine sum_nonneg fun i _ => sum_nonneg fun s _ => ?_
    exact mul_nonneg (mul_nonneg (by unfold G; exact Fg_nonneg _) (w_nonneg e θ i s)) (ih _)

include h0 h1 in
/-- The abandonment region is never left. -/
lemma absorb : ∀ d C n m, Good C n m →
    (1/2 ≤ bq (1-p) n - bq (1-p) m ∨ 1/2 ≤ bq (1-p) m - bq (1-p) n) →
    1 ≤ Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) d (iab p) C := by
  have q0 : (0:ℝ) ≤ 1 - p := by linarith
  have q1 : 1 - p ≤ 1 := by linarith
  intro d
  induction d with
  | zero =>
    intro C n m g gap
    have : Aband p C := by
      unfold Aband
      rw [g.1, g.2.2.2.1]
      exact ⟨g.2.2.1, g.2.2.2.2.2, gap⟩
    simp [Ev, iab, this]
  | succ d ih =>
    intro C n m g gap
    rw [Ev_bbn, (G_good p h0 h1 g).1, (G_good p h0 h1 g).2]
    rcases gap with gap | gap
    · rw [Fg_top gap]
      have := ih _ _ _ (good_add0 g) (Or.inl (le_trans gap (by
        linarith [bq_succ q0 q1 n])))
      linarith
    · have z : Fg (bq (1-p) n - bq (1-p) m) = 0 := by
        rw [show bq (1-p) n - bq (1-p) m = -(bq (1-p) m - bq (1-p) n) by ring, Fg_neg, Fg_top gap]
        ring
      rw [z]
      have := ih _ _ _ (good_add1 g) (Or.inr (le_trans gap (by
        linarith [bq_succ q0 q1 m])))
      linarith

include h0 h1 in
lemma Xab_le (a b : ℝ) (qa : 0 ≤ a) (ha : a ≤ 1 - p) (hb : 1 - p ≤ b) : ∀ d C n m, Good C n m →
    Xab a b d n m ≤ Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) d (iab p) C := by
  have q0 : (0:ℝ) ≤ 1 - p := by linarith
  have low : ∀ k, bq b k ≤ bq (1-p) k := fun k => bq_mono q0 hb k
  have up : ∀ k, bq (1-p) k ≤ bq a k := fun k => bq_mono qa ha k
  have nn : ∀ d C, 0 ≤ Ev (bbn p h0 h1).h (bbn p h0 h1).l (th true true) d (iab p) C :=
    ev_nonneg (bbn p h0 h1) _ _ (fun C => by unfold iab; split_ifs <;> norm_num)
  have certain : ∀ n m, (1/2 ≤ bq b n - bq a m ∨ 1/2 ≤ bq b m - bq a n) →
      (1/2 ≤ bq (1-p) n - bq (1-p) m ∨ 1/2 ≤ bq (1-p) m - bq (1-p) n) := by
    intro n m h
    rcases h with h | h
    · exact Or.inl (by linarith [low n, up m])
    · exact Or.inr (by linarith [low m, up n])
  intro d
  induction d with
  | zero =>
    intro C n m g
    rw [Xab]
    split_ifs with h
    · exact absorb p h0 h1 0 C n m g (certain n m h)
    · exact nn 0 C
  | succ d ih =>
    intro C n m g
    rw [Xab]
    split_ifs with h
    · exact absorb p h0 h1 (d+1) C n m g (certain n m h)
    rw [Ev_bbn, (G_good p h0 h1 g).1, (G_good p h0 h1 g).2]
    have i0 := ih _ _ _ (good_add0 g)
    have i1 := ih _ _ _ (good_add1 g)
    set x := Fg (bq (1-p) n - bq (1-p) m)
    set lo := Fg (bq b n - bq a m)
    set hi := Fg (bq a n - bq b m)
    have l1 : lo ≤ x := Fg_mono (by linarith [low n, up m])
    have l2 : x ≤ hi := Fg_mono (by linarith [up n, low m])
    have x0 : 0 ≤ x := Fg_nonneg _
    have x1 : x ≤ 1 := Fg_le_one _
    set X0 := Xab a b d (n+1) m
    set X1 := Xab a b d n (m+1)
    have step : min (lo * X0 + (1 - lo) * X1) (hi * X0 + (1 - hi) * X1) ≤ x * X0 + (1 - x) * X1 := by
      rcases le_total X0 X1 with c | c
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_left _ _).trans (by nlinarith)
    refine step.trans ?_
    have y : 0 ≤ 1 - x := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left i0 x0) (mul_le_mul_of_nonneg_left i1 y)

/-- In the abandonment region, one high action is left for ever: not efficient. -/
lemma aband_not_eff (T : ℕ) : ∀ᵐ ω ∂(P (bbn p h0 h1) (th true true)),
    Aband p (state (bbn p h0 h1) ω T) → ω ∉ Eff (bbn p h0 h1) (th true true) := by
  have q0 : (0:ℝ) ≤ 1 - p := by linarith
  have q1 : 1 - p ≤ 1 := by linarith
  have R0 : MeasurableSet (Set.Ioo (3/8 : ℝ) (1/2) ×ˢ Set.Ioo (0:ℝ) (1/8)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have R1 : MeasurableSet (Set.Ioo (0:ℝ) (1/8) ×ˢ Set.Ioo (3/8 : ℝ) (1/2)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  set e := bbn p h0 h1 with he
  filter_upwards [ae_support e (th true true), ae_inner e (th true true),
    ae_region e (th true true) _ R0
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)),
    ae_region e (th true true) _ R1
      (nu_pos_rect _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))] with ω sup inn h0' h1' hA hE
  have zero : ∀ t i (s : Fin 3), s ≠ 0 → state e ω t i s = 0 := by
    intro t i s hs
    rw [count_state, card_eq_zero, filter_eq_empty_iff]
    intro k _ c
    apply sup (i, k)
    rw [he, w_bbn, c, if_neg hs]
  have good : ∀ t, Good (state e ω t) (state e ω t 0 0) (state e ω t 1 0) := fun t =>
    ⟨rfl, zero t 0 1 (by decide), zero t 0 2 (by decide), rfl, zero t 1 1 (by decide),
      zero t 1 2 (by decide)⟩
  have belief : ∀ t i, bel e.h e.l (state e ω t i) = bq (1-p) (state e ω t i 0) := by
    intro t i
    exact bel_bbn_good p h0 h1 _ (zero t i 1 (by decide)) (zero t i 2 (by decide))
  -- one action `lead` keeps a gap of 1/2 for ever, and the other is never taken again
  have main : ∀ lead other : Fin 2, lead ≠ other →
      1/2 ≤ bq (1-p) (state e ω T lead 0) - bq (1-p) (state e ω T other 0) →
      ∀ t ≥ T, act e ω t = lead ∧
        1/2 ≤ bq (1-p) (state e ω t lead 0) - bq (1-p) (state e ω t other 0) := by
    intro lead other hne gap
    have stepf : ∀ t, 1/2 ≤ bq (1-p) (state e ω t lead 0) - bq (1-p) (state e ω t other 0) →
        act e ω t = lead := by
      intro t g
      have i1 := (inn t).1
      have i2 := (inn t).2
      have two : (lead = 0 ∧ other = 1) ∨ (lead = 1 ∧ other = 0) := by omega
      rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show choose e (state e ω t) (ω.1 t) = 0
        unfold choose
        rw [if_pos]
        rw [belief, belief]; linarith [i1.1, i2.2]
      · show choose e (state e ω t) (ω.1 t) = 1
        unfold choose
        rw [if_neg]
        rw [belief, belief]; push Not; linarith [i1.2, i2.1]
    have inv : ∀ t ≥ T, 1/2 ≤ bq (1-p) (state e ω t lead 0) - bq (1-p) (state e ω t other 0) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact gap
      | succ t _ ih =>
        have a := stepf t ih
        have keep : state e ω (t+1) other 0 = state e ω t other 0 := by
          rw [state_succ, step, show choose e (state e ω t) (ω.1 t) = lead from a]
          simp [add, hne.symm]
        have mono : bq (1-p) (state e ω t lead 0) ≤ bq (1-p) (state e ω (t+1) lead 0) := by
          have m := state_mono e ω (Nat.le_succ t) lead 0
          exact monotone_nat_of_le_succ (bq_succ q0 q1) m
        rw [keep]; linarith
    exact fun t ht => ⟨stepf t (inv t ht), inv t ht⟩
  -- regret is at least 1/4 again and again
  have big : ∀ n, ∃ t ≥ n, 1/4 ≤ reg e (th true true) ω t := by
    intro n
    have e0 : ∀ t, pay (th true true) (ω.1 t) 0 = (ω.1 t).1 + 1 := fun t => by simp [pay, th]
    have e1 : ∀ t, pay (th true true) (ω.1 t) 1 = (ω.1 t).2 + 1 := fun t => by simp [pay, th]
    rcases hA.2.2 with g | g
    · obtain ⟨t, ht, hr⟩ := h1' (max n T)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have a := (main 0 1 (by decide) g t (le_trans (le_max_right _ _) ht)).1
      unfold reg
      rw [a, e0, e1]
      linarith [le_max_right ((ω.1 t).1 + 1) ((ω.1 t).2 + 1), hr.1.2, hr.2.1]
    · obtain ⟨t, ht, hr⟩ := h0' (max n T)
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have a := (main 1 0 (by decide) g t (le_trans (le_max_right _ _) ht)).1
      unfold reg
      rw [a, e0, e1]
      linarith [le_max_left ((ω.1 t).1 + 1) ((ω.1 t).2 + 1), hr.1.1, hr.2.2]
  have lim : Tendsto (reg e (th true true) ω) atTop (𝓝 0) := hE
  obtain ⟨n, hn⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))
  obtain ⟨t, ht, hb⟩ := big n
  exact absurd (hn t ht) (not_lt.2 hb)

include h0 h1 in
/-- `V(φ^p) ≤ 1 - 9/100 · (abandonment bound)`. -/
theorem V_bbn_le (a b : ℝ) (qa : 0 ≤ a) (ha : a ≤ 1 - p) (hb : 1 - p ≤ b) (d : ℕ) :
    V (bbn p h0 h1) ≤ 1 - 9/100 * Xab a b d 0 0 := by
  set e := bbn p h0 h1 with he
  unfold V
  rw [sum_states]
  obtain ⟨p1, p2, p3, p4⟩ := prior_th
  rw [p1, p2, p3, p4]
  have m : MeasurableSet {ω | Aband p (state e ω d)} :=
    measurable_state e d (MeasurableSet.of_discrete (s := {C | Aband p C}))
  have x : Xab a b d 0 0 ≤ (P e (th true true)).real {ω | Aband p (state e ω d)} := by
    have g : Good (0 : Cnt) 0 0 := by unfold Good; simp
    refine (Xab_le p h0 h1 a b qa ha hb d 0 0 0 g).trans_eq ?_
    rw [← he, ← law e (th true true) (iab p), ← integral_indicator_one m]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [iab, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have sumle : (P e (th true true)).real (Eff e (th true true))
      + (P e (th true true)).real {ω | Aband p (state e ω d)} ≤ 1 := by
    have dis : (P e (th true true)) (Eff e (th true true) ∩ {ω | Aband p (state e ω d)}) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [aband_not_eff p h0 h1 d] with ω h c
      exact h c.2 c.1
    have u := measureReal_union_add_inter (μ := P e (th true true)) (s := Eff e (th true true)) m
    have z : (P e (th true true)).real (Eff e (th true true) ∩ {ω | Aband p (state e ω d)}) = 0 := by
      rw [measureReal_def, dis, ENNReal.toReal_zero]
    rw [z, add_zero] at u
    rw [← u]
    exact measureReal_le_one
  have o1 : (P e (th true false)).real (Eff e (th true false)) ≤ 1 := measureReal_le_one
  have o2 : (P e (th false true)).real (Eff e (th false true)) ≤ 1 := measureReal_le_one
  have o3 : (P e (th false false)).real (Eff e (th false false)) ≤ 1 := measureReal_le_one
  linarith

/-! ### The numerical comparison of the balances -/

lemma V_margin : 1 - 9/100 * Xab 0 (1/5) 2 0 0 ≤ (vStar : ℝ) - 1/1000 := by
  have s : succ3 = 13592922573/278817781250 := by decide +kernel
  have x : (97/100 : ℝ) ≤ Xab 0 (1/5) 2 0 0 := by
    norm_num [Xab, bq, Fg]
  unfold vStar
  rw [s]
  push_cast
  linarith

/-! ### Speed of binary bad news: upper bound -/

/-- Records in a mixed state: action `hi` has `n` good signals and no bad news; the other
(low) action has `some m` good signals, or (`none`) has shown bad news. -/
def Rep (hi lo : Fin 2) (C : Cnt) (n : ℕ) (m : Option ℕ) : Prop :=
  C hi 0 = n ∧ C hi 1 = 0 ∧ C hi 2 = 0 ∧
  match m with
  | some m => C lo 0 = m ∧ C lo 1 = 0 ∧ C lo 2 = 0
  | none => C lo 2 ≠ 0

def bo {K : Type*} [Field K] (q : K) : Option ℕ → K
  | some m => bq q m
  | none => 0

/-- Upper bound, for all `q ∈ [a,b]`, of `Σ_{t<T} δ^t P(high action taken at t)` at `δ = 1/4`. -/
def W {K : Type*} [Field K] [LinearOrder K] (a b : K) : ℕ → ℕ → Option ℕ → K
  | 0, _, _ => 0
  | T+1, n, some m =>
      let x := 1 + 1/4 * W a b T (n+1) (some m)
      let d := W a b T n none
      let s := W a b T n (some (m+1))
      let y := 1/4 * max ((1-a) * d + a * s) ((1-b) * d + b * s)
      max (Fg (bq b n - bq a m) * x + (1 - Fg (bq b n - bq a m)) * y)
          (Fg (bq a n - bq b m) * x + (1 - Fg (bq a n - bq b m)) * y)
  | T+1, n, none =>
      let x := 1 + 1/4 * W a b T (n+1) none
      let y := 1/4 * W a b T n none
      max (Fg (bq b n) * x + (1 - Fg (bq b n)) * y) (Fg (bq a n) * x + (1 - Fg (bq a n)) * y)

lemma convex_bound {x lo hi u v : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    x * u + (1 - x) * v ≤ max (lo * u + (1 - lo) * v) (hi * u + (1 - hi) * v) := by
  rcases le_total v u with c | c
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

lemma D_le_W (hi lo : Fin 2) (two : (hi = 0 ∧ lo = 1) ∨ (hi = 1 ∧ lo = 0))
    (θ : Fin 2 → Bool) (th1 : θ hi = true) (th0 : θ lo = false)
    (a b : ℝ) (qa : 0 ≤ a) (ha : a ≤ 1 - p) (hb : 1 - p ≤ b) : ∀ T C n m, Rep hi lo C n m →
    Dsum (bbn p h0 h1).h (bbn p h0 h1).l θ (1/4) (rbest (bbn p h0 h1) θ) T C ≤ W a b T n m := by
  have q0 : (0:ℝ) ≤ 1 - p := by linarith
  have low : ∀ k, bq b k ≤ bq (1-p) k := fun k => bq_mono q0 hb k
  have up : ∀ k, bq (1-p) k ≤ bq a k := fun k => bq_mono qa ha k
  set e := bbn p h0 h1 with he
  have hne : hi ≠ lo := by omega
  have max_eq : (θ 0 || θ 1) = true := by
    rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [th1]
  have wh : ∀ s, w e.h e.l θ hi s = if s = 0 then 1 else 0 := by
    intro s; unfold w; rw [th1]; fin_cases s <;> simp [he, bbn]
  have wl : w e.h e.l θ lo 0 = 1 - p ∧ w e.h e.l θ lo 1 = 0 ∧ w e.h e.l θ lo 2 = p := by
    unfold w; rw [th0]; simp [he, bbn]
  intro T
  induction T with
  | zero => intro C n m _; simp [Dsum, W]
  | succ T ih =>
    intro C n m r
    have bh : bel e.h e.l (C hi) = bq (1-p) n := by
      rw [he, bel_bbn_good p h0 h1 _ r.2.1 r.2.2.1, r.1]
    have bl : bel e.h e.l (C lo) = bo (1-p) m := by
      cases m with
      | some m =>
        have r4 := r.2.2.2
        simp only at r4
        rw [he, bel_bbn_good p h0 h1 _ r4.2.1 r4.2.2, r4.1]; rfl
      | none => rw [he, bel_bbn_bad p h0 h1 _ r.2.2.2]; rfl
    set x := Fg (bq (1-p) n - bo (1-p) m) with hx
    have Gh : G e.h e.l C hi = x := by
      unfold G
      rw [show 1 - hi = lo by omega, bh, bl]
    have Gl : G e.h e.l C lo = 1 - x := by
      unfold G
      rw [show 1 - lo = hi by omega, bh, bl, hx,
        show bo (1-p) m - bq (1-p) n = -(bq (1-p) n - bo (1-p) m) by ring, Fg_neg]
    have x0 : 0 ≤ x := Fg_nonneg _
    have x1 : 0 ≤ 1 - x := by linarith [Fg_le_one (bq (1-p) n - bo (1-p) m)]
    have rb : rbest e θ C = x := by
      unfold rbest
      rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Fin.sum_univ_two, max_eq, th1, th0, Gh]; simp
      · rw [Fin.sum_univ_two, max_eq, th1, th0, Gh]; simp
    have split : ∀ F : Fin 2 → ℝ, ∑ i, F i = F hi + F lo := by
      intro F
      rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Fin.sum_univ_two]
      · rw [Fin.sum_univ_two, add_comm]
    rw [Dsum_succ, split, rb]
    simp only [Fin.sum_univ_three, wh, wl.1, wl.2.1, wl.2.2, Gh, Gl, if_pos, mul_zero,
      zero_mul, add_zero, mul_one, show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide,
      if_false]
    have rep_hi : Rep hi lo (add C hi 0) (n+1) m := by
      have l : ∀ s, add C hi 0 lo s = C lo s := by intro s; simp [add, hne.symm]
      refine ⟨by simp [add, r.1], by simp [add, r.2.1], by simp [add, r.2.2.1], ?_⟩
      cases m with
      | some m => simp only [l]; exact r.2.2.2
      | none => simp only [l]; exact r.2.2.2
    have rep_lo : ∀ s, add C lo s hi 0 = n ∧ add C lo s hi 1 = 0 ∧ add C lo s hi 2 = 0 := by
      intro s
      simp [add, hne, r.1, r.2.1, r.2.2.1]
    have i0 := ih _ _ _ rep_hi
    cases m with
    | some m =>
      have r4 := r.2.2.2
      simp only at r4
      have i1 := ih (add C lo 0) n (some (m+1))
        ⟨(rep_lo 0).1, (rep_lo 0).2.1, (rep_lo 0).2.2, by simp [add, r4]⟩
      have i2 := ih (add C lo 2) n none
        ⟨(rep_lo 2).1, (rep_lo 2).2.1, (rep_lo 2).2.2, by simp [add]⟩
      set D0 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C hi 0)
      set D1 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C lo 0)
      set D2 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C lo 2)
      set w0 := W a b T (n+1) (some m)
      set d := W a b T n none
      set s := W a b T n (some (m+1))
      set y := 1/4 * max ((1-a) * d + a * s) ((1-b) * d + b * s) with hy
      have val : x + 1/4 * (x * D0 + ((1 - x) * (1 - p) * D1 + (1 - x) * p * D2))
          = x * (1 + 1/4 * D0) + (1 - x) * (1/4 * ((1-p) * D1 + p * D2)) := by ring
      rw [val]
      have inner : (1-p) * D1 + p * D2 ≤ max ((1-a) * d + a * s) ((1-b) * d + b * s) := by
        have s1 : (1-p) * D1 + p * D2 ≤ (1-p) * s + (1 - (1-p)) * d := by
          have : p * D2 ≤ p * d := mul_le_mul_of_nonneg_left i2 h0
          have : (1-p) * D1 ≤ (1-p) * s := mul_le_mul_of_nonneg_left i1 q0
          linarith
        refine s1.trans ((convex_bound ha hb).trans_eq ?_)
        congr 1 <;> ring
      have B : x * (1 + 1/4 * D0) + (1 - x) * (1/4 * ((1-p) * D1 + p * D2))
          ≤ x * (1 + 1/4 * w0) + (1 - x) * y := by
        refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) x0)
          (mul_le_mul_of_nonneg_left (by rw [hy]; linarith) x1)
      refine B.trans ?_
      refine (convex_bound (lo := Fg (bq b n - bq a m)) (hi := Fg (bq a n - bq b m)) ?_ ?_).trans_eq rfl
      · exact Fg_mono (by show _ ≤ bq (1-p) n - bq (1-p) m; linarith [low n, up m])
      · exact Fg_mono (by show bq (1-p) n - bq (1-p) m ≤ _; linarith [up n, low m])
    | none =>
      have i1 := ih (add C lo 0) n none
        ⟨(rep_lo 0).1, (rep_lo 0).2.1, (rep_lo 0).2.2, by
          have := r.2.2.2; simpa [add] using this⟩
      have i2 := ih (add C lo 2) n none
        ⟨(rep_lo 2).1, (rep_lo 2).2.1, (rep_lo 2).2.2, by simp [add]⟩
      set D0 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C hi 0)
      set D1 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C lo 0)
      set D2 := Dsum e.h e.l θ (1/4) (rbest e θ) T (add C lo 2)
      set w0 := W a b T (n+1) none
      set d := W a b T n none
      have val : x + 1/4 * (x * D0 + ((1 - x) * (1 - p) * D1 + (1 - x) * p * D2))
          = x * (1 + 1/4 * D0) + (1 - x) * (1/4 * ((1-p) * D1 + p * D2)) := by ring
      rw [val]
      have inner : (1-p) * D1 + p * D2 ≤ d := by
        have : p * D2 ≤ p * d := mul_le_mul_of_nonneg_left i2 h0
        have : (1-p) * D1 ≤ (1-p) * d := mul_le_mul_of_nonneg_left i1 q0
        linarith
      have B : x * (1 + 1/4 * D0) + (1 - x) * (1/4 * ((1-p) * D1 + p * D2))
          ≤ x * (1 + 1/4 * w0) + (1 - x) * (1/4 * d) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) x0)
          (mul_le_mul_of_nonneg_left (by linarith) x1)
      refine B.trans ?_
      have xq : x = Fg (bq (1-p) n) := by rw [hx]; simp [bo]
      refine (convex_bound (lo := Fg (bq b n)) (hi := Fg (bq a n)) ?_ ?_).trans_eq rfl
      · rw [xq]; exact Fg_mono (low n)
      · rw [xq]; exact Fg_mono (up n)

/-! ### Speed: the whole sum over the four states -/

lemma rbest_same (b : Bool) : rbest e (th b b) = fun _ => (1:ℝ) := by
  funext C
  unfold rbest
  have : ∀ i, th b b i = b := by intro i; fin_cases i <;> rfl
  simp only [this, Bool.or_self, if_true, mul_one, Fin.sum_univ_two]
  exact G_add _ _ _

lemma same_integral (b : Bool) :
    ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best e (th b b) ω t ∂(P e (th b b)) = 4/3 := by
  have : ∀ ω t, best e (th b b) ω t = 1 := by
    intro ω t
    have c : ∀ i, th b b i = b := by intro i; fin_cases i <;> rfl
    simp [best, c]
  simp_rw [this, mul_one]
  rw [integral_const, probReal_univ, one_smul,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma S_formula : S e (1/4)
    = 58/100 + 3/4 * (21/100) *
      (∫ ω, ∑' t, (1/4 : ℝ) ^ t * best e (th true false) ω t ∂(P e (th true false))
       + ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best e (th false true) ω t ∂(P e (th false true))) := by
  unfold S
  rw [sum_states]
  obtain ⟨p1, p2, p3, p4⟩ := prior_th
  rw [p1, p2, p3, p4, same_integral, same_integral]
  ring

def rbestQ (θ : Fin 2 → Bool) (C : Cnt) : ℚ :=
  ∑ i, G hφ lφ C i * if θ i = (θ 0 || θ 1) then 1 else 0

lemma rbest_phi (θ) : rbest phi θ = fun C => (rbestQ θ C : ℝ) := by
  funext C
  unfold rbest rbestQ
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [show G phi.h phi.l C i = ((G hφ lφ C i : ℚ) : ℝ) from G_cast hφ lφ C i]
  split_ifs <;> simp

/-- truncated speed of the three-signal experiment in a mixed state -/
def Dphi (θ : Fin 2 → Bool) : ℚ := Dsum hφ lφ θ (1/4) (rbestQ θ) 6 0

/-- The lower bound for the speed of the three-signal experiment. -/
def sStar : ℚ := 58/100 + 3/4 * (21/100) * (Dphi (th true false) + Dphi (th false true))

lemma S_phi_ge : (sStar : ℝ) ≤ S phi (1/4) := by
  have k : ∀ θ, (Dphi θ : ℝ) ≤ ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best phi θ ω t ∂(P phi θ) := by
    intro θ
    have h := (speed_bounds phi θ (δ := 1/4) (by norm_num) (by norm_num) 6).1
    have c : Dsum phi.h phi.l θ (1/4) (rbest phi θ) 6 0 = (Dphi θ : ℝ) := by
      rw [rbest_phi, Dphi, ← Dsum_cast]
      norm_num [phi] <;> rfl
    rw [c] at h; exact h
  rw [S_formula, sStar]
  push_cast
  linarith [k (th true false), k (th false true)]

include h0 h1 in
lemma S_bbn_le (a b : ℝ) (qa : 0 ≤ a) (ha : a ≤ 1 - p) (hb : 1 - p ≤ b) :
    S (bbn p h0 h1) (1/4)
      ≤ 58/100 + 3/4 * (21/100) * (2 * (W a b 6 0 (some 0) + (1/4)^6 * (4/3))) := by
  have r : ∀ hi lo : Fin 2, Rep hi lo (0 : Cnt) 0 (some 0) := by
    intro hi lo; unfold Rep; simp
  have k : ∀ (hi lo : Fin 2), ((hi = 0 ∧ lo = 1) ∨ (hi = 1 ∧ lo = 0)) → ∀ θ : Fin 2 → Bool,
      θ hi = true → θ lo = false →
      ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best (bbn p h0 h1) θ ω t ∂(P (bbn p h0 h1) θ)
        ≤ W a b 6 0 (some 0) + (1/4)^6 * (4/3) := by
    intro hi lo two θ t1 t0
    have h := (speed_bounds (bbn p h0 h1) θ (δ := 1/4) (by norm_num) (by norm_num) 6).2
    have d := D_le_W p h0 h1 hi lo two θ t1 t0 a b qa ha hb 6 0 0 (some 0) (r hi lo)
    have e43 : ((1:ℝ) - 1/4)⁻¹ = 4/3 := by norm_num
    rw [e43] at h
    linarith
  have k1 := k 0 1 (Or.inl ⟨rfl, rfl⟩) (th true false) rfl rfl
  have k2 := k 1 0 (Or.inr ⟨rfl, rfl⟩) (th false true) rfl rfl
  rw [S_formula]
  linarith

/-! ### The numerical comparison of the speeds -/

lemma bq_cast (q : ℚ) (n : ℕ) : bq (q : ℝ) n = ((bq q n : ℚ) : ℝ) := by
  simp [bq]

lemma W_cast (a b : ℚ) : ∀ T n m, W (a : ℝ) (b : ℝ) T n m = ((W a b T n m : ℚ) : ℝ) := by
  intro T
  induction T with
  | zero => intro n m; simp [W]
  | succ T ih =>
    intro n m
    cases m with
    | some m =>
      simp only [W, ih, bq_cast, ← Rat.cast_sub, Fg_cast]
      push_cast <;> rfl
    | none =>
      simp only [W, ih, bq_cast, Fg_cast]
      push_cast <;> rfl

lemma S_q1 : 58/100 + 3/4 * (21/100) * (2 * (W (3/5 : ℚ) 1 6 0 (some 0) + (1/4)^6 * (4/3)))
    ≤ sStar - 1/10000 := by decide +kernel

lemma S_q2 : 58/100 + 3/4 * (21/100) * (2 * (W (1/5 : ℚ) (3/5) 6 0 (some 0) + (1/4)^6 * (4/3)))
    ≤ sStar - 1/10000 := by decide +kernel

lemma S_margin (a b : ℝ) (ab : (a = 3/5 ∧ b = 1) ∨ (a = 1/5 ∧ b = 3/5)) :
    58/100 + 3/4 * (21/100) * (2 * (W a b 6 0 (some 0) + (1/4)^6 * (4/3)))
      ≤ (sStar : ℝ) - 1/10000 := by
  rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := (Rat.cast_le (K := ℝ)).2 S_q1
    have c := W_cast (3/5) 1 6 0 (some 0)
    rw [show ((3/5 : ℚ) : ℝ) = 3/5 by norm_num, Rat.cast_one] at c
    rw [c]; push_cast at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).2 S_q2
    have c := W_cast (1/5) (3/5) 6 0 (some 0)
    rw [show ((3/5 : ℚ) : ℝ) = 3/5 by norm_num, show ((1/5 : ℚ) : ℝ) = 1/5 by norm_num] at c
    rw [c]; push_cast at h ⊢; exact h

/-! ## 7. The theorem -/

/-- **Footnote 30 is false.** No binary bad-news experiment `φ^p`, `p ∈ [0,1]`, comes within
`10⁻⁵` of the three-signal experiment `phi` in both balance `V` (the probability of the
efficiency event) and speed `S_δ` (`δ = 1/4`). -/
theorem no_binary_bad_news_reaches (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ¬ (V phi - 1/100000 ≤ V (bbn p h0 h1) ∧ S phi (1/4) - 1/100000 ≤ S (bbn p h0 h1) (1/4)) := by
  rintro ⟨hV, hS⟩
  have v := V_phi_ge
  have s := S_phi_ge
  by_cases c : 4/5 ≤ p
  · have u := V_bbn_le p h0 h1 0 (1/5) le_rfl (by linarith) (by linarith) 2
    have m := V_margin
    linarith
  · push Not at c
    have : ∃ a b : ℝ, ((a = 3/5 ∧ b = 1) ∨ (a = 1/5 ∧ b = 3/5)) ∧ 0 ≤ a ∧ a ≤ 1 - p ∧ 1 - p ≤ b := by
      by_cases d : p ≤ 2/5
      · exact ⟨3/5, 1, Or.inl ⟨rfl, rfl⟩, by norm_num, by linarith, by linarith⟩
      · push Not at d
        exact ⟨1/5, 3/5, Or.inr ⟨rfl, rfl⟩, by norm_num, by linarith, by linarith⟩
    obtain ⟨a, b, ab, qa, ha, hb⟩ := this
    have u := S_bbn_le p h0 h1 a b qa ha hb
    have m := S_margin a b ab
    linarith

/-- The conjecture as printed, for this environment: it is not true that for every experiment
some binary bad news does at least as well in both balance and speed. -/
theorem footnote30_false :
    ¬ ∀ e : Experiment, (∀ s, 0 < e.h s → 0 < e.l s) → e.h ≠ e.l →
      ∃ p : ℝ, ∃ h : 0 < p ∧ p < 1,
        V e ≤ V (bbn p h.1.le h.2.le) ∧ S e (1/4) ≤ S (bbn p h.1.le h.2.le) (1/4) := by
  intro H
  obtain ⟨p, h, hv, hs⟩ := H phi
    (fun s => by fin_cases s <;> simp [phi, hφ, lφ])
    (fun c => by
      have := congrFun c 2
      simp [phi, hφ, lφ] at this
      norm_num at this)
  exact no_binary_bad_news_reaches p h.1.le h.2.le ⟨by linarith, by linarith⟩

/-! ## 8. Speed read as the drift `KL[φ]` (Definition 2) -/

/-- `KL[φ] = E_{φ¹} log dφ¹/dφ⁰`. -/
noncomputable def KL (e : Experiment) : ℝ := ∑ s, e.h s * Real.log (e.h s / e.l s)

theorem no_binary_bad_news_reaches_KL (p : ℝ) (h0 : 0 ≤ p) (h1 : p < 1) :
    ¬ (V phi - 1/100000 ≤ V (bbn p h0 h1.le) ∧ KL phi ≤ KL (bbn p h0 h1.le)) := by
  rintro ⟨hV, hK⟩
  have v := V_phi_ge
  have c : p < 4/5 := by
    by_contra c
    push Not at c
    have u := V_bbn_le p h0 h1.le 0 (1/5) le_rfl (by linarith) (by linarith) 2
    have m := V_margin
    linarith
  have k1 : KL (bbn p h0 h1.le) = -Real.log (1 - p) := by
    simp [KL, bbn, Fin.sum_univ_three]
  have k2 : KL phi = 3/10 * Real.log (5/2) + 7/10 * Real.log 100 := by
    simp only [KL, phi, hφ, lφ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have l1 : -Real.log (1 - p) ≤ Real.log 5 := by
    rw [← Real.log_inv]
    apply Real.log_le_log (by have : 0 < 1 - p := by linarith
                              positivity)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have l2 : Real.log 5 < 3/10 * Real.log (5/2) + 7/10 * Real.log 100 := by
    have a : 0 < Real.log (5/2) := Real.log_pos (by norm_num)
    have b : Real.log 25 ≤ Real.log 100 := Real.log_le_log (by norm_num) (by norm_num)
    have d : Real.log 25 = 2 * Real.log 5 := by
      rw [show (25:ℝ) = 5^2 by norm_num, Real.log_pow]; norm_num
    have f : 0 < Real.log 5 := Real.log_pos (by norm_num)
    linarith
  rw [k1, k2] at hK
  linarith

/-! ## 9. The standing assumptions of the environment: path balance (Definition 1) -/

/-- `ℓ(x) = e^x / (1 + e^x)`. -/
noncomputable def ell (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

/-- `Γ_1(x) = ν{λ : λ_1 + ℓ(x_1) ≥ λ_2 + ℓ(x_2)}`. -/
noncomputable def Gam1 (x y : ℝ) : ℝ := nu.real {l | l.2 + ell y ≤ l.1 + ell x}

lemma Gam1_eq (x y : ℝ) : Gam1 x y = Fg (ell x - ell y) := by
  unfold Gam1
  have : {l : ℝ × ℝ | l.2 + ell y ≤ l.1 + ell x} = {l | l.2 ≤ l.1 + (ell x - ell y)} := by
    ext l; simp only [Set.mem_ofPred_eq]; constructor <;> intro <;> linarith
  rw [this, measureReal_def, nu_choice, ENNReal.toReal_ofReal (Fg_nonneg _)]

/-- `L(3/10)`. -/
noncomputable def L0 : ℝ := Real.log (3/7)

lemma ell_L0 : ell L0 = 3/10 := by
  unfold ell L0; rw [Real.exp_log (by norm_num)]; norm_num

lemma ell_lip (x y : ℝ) : |ell x - ell y| ≤ |x - y| := by
  have d : ∀ z, HasDerivAt ell (Real.exp z / (1 + Real.exp z)^2) z := by
    intro z
    have h := (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
      (by positivity : 1 + Real.exp z ≠ 0)
    have c : (Real.exp z * (1 + Real.exp z) - Real.exp z * Real.exp z) / (1 + Real.exp z)^2
        = Real.exp z / (1 + Real.exp z)^2 := by ring
    rw [c] at h; exact h
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ell) (s := Set.univ) (C := 1)
    (fun z _ => (d z).hasDerivWithinAt) (fun z _ => by
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [Real.exp_pos z]) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

lemma Fg_half (g : ℝ) : |Fg g - (1 - Fg g)| ≤ 4 * |g| := by
  have key : ∀ g : ℝ, 0 ≤ g → 0 ≤ Fg g - 1/2 ∧ Fg g - 1/2 ≤ 2 * g := by
    intro g hg
    have h0 : Fg (0:ℝ) = 1/2 := by norm_num [Fg]
    refine ⟨by have := Fg_mono hg; rw [h0] at this; linarith, ?_⟩
    unfold Fg
    split_ifs with a b c
    · linarith
    · have : g = 0 := le_antisymm b hg
      subst this; norm_num
    · nlinarith
    · push Not at c; linarith
  rcases le_total 0 g with h | h
  · have := key g h
    rw [abs_of_nonneg h, abs_le]; constructor <;> linarith [this.1, this.2]
  · have := key (-g) (by linarith)
    rw [Fg_neg] at this
    rw [abs_of_nonpos h, abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Path balance holds**: the initial-value problem `Ẋ = Γ(X)`, `X(0) = (L(μ_10), L(μ_20))`
has a solution, and every solution tends to `(+∞, +∞)`. -/
theorem path_balance :
    (∃ X Y : ℝ → ℝ, X 0 = L0 ∧ Y 0 = L0 ∧ ∀ t,
        HasDerivAt X (Gam1 (X t) (Y t)) t ∧ HasDerivAt Y (1 - Gam1 (X t) (Y t)) t) ∧
    (∀ X Y : ℝ → ℝ, X 0 = L0 → Y 0 = L0 → (∀ t, 0 ≤ t →
        HasDerivAt X (Gam1 (X t) (Y t)) t ∧ HasDerivAt Y (1 - Gam1 (X t) (Y t)) t) →
      Tendsto X atTop atTop ∧ Tendsto Y atTop atTop) := by
  have half : Fg (0:ℝ) = 1/2 := by norm_num [Fg]
  constructor
  · refine ⟨fun t => L0 + t/2, fun t => L0 + t/2, by simp, by simp, fun t => ?_⟩
    have d : HasDerivAt (fun t : ℝ => L0 + t/2) (1/2) t :=
      ((hasDerivAt_id t).div_const 2).const_add L0
    have g : Gam1 (L0 + t/2) (L0 + t/2) = 1/2 := by rw [Gam1_eq, sub_self, half]
    refine ⟨by rw [g]; exact d, by rw [g, show (1:ℝ) - 1/2 = 1/2 by norm_num]; exact d⟩
  · intro X Y x0 y0 h
    have diff : ∀ T, 0 ≤ T → X T - Y T = 0 := by
      intro T hT
      have der : ∀ t, 0 ≤ t → HasDerivAt (fun t => X t - Y t)
          (Gam1 (X t) (Y t) - (1 - Gam1 (X t) (Y t))) t :=
        fun t ht => (h t ht).1.sub (h t ht).2
      have gr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => X t - Y t)
        (f' := fun t => Gam1 (X t) (Y t) - (1 - Gam1 (X t) (Y t))) (δ := 0) (K := 4) (ε := 0)
        (a := 0) (b := T)
        (fun t ht => (der t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (der t ht.1).hasDerivWithinAt)
        (by simp [x0, y0])
        (fun t _ => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, Gam1_eq]
          exact (Fg_half _).trans (mul_le_mul_of_nonneg_left (ell_lip _ _) (by norm_num)))
        T ⟨hT, le_rfl⟩
      rw [gronwallBound_ε0_δ0] at gr
      exact norm_le_zero_iff.1 gr
    have eqX : ∀ T, 0 ≤ T → X T = L0 + T/2 := by
      intro T hT
      have der : ∀ t, 0 ≤ t → HasDerivAt (fun t => X t - (L0 + t/2)) 0 t := by
        intro t ht
        have g : Gam1 (X t) (Y t) = 1/2 := by
          rw [Gam1_eq, show X t = Y t by linarith [diff t ht], sub_self, half]
        have := ((h t ht).1.sub (((hasDerivAt_id t).div_const 2).const_add L0))
        rw [g, sub_self] at this; exact this
      have c := constant_of_has_deriv_right_zero (f := fun t => X t - (L0 + t/2)) (a := 0) (b := T)
        (fun t ht => (der t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (der t ht.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
      simp only [x0, zero_div, add_zero, sub_self] at c
      linarith
    have lim : Tendsto (fun t : ℝ => L0 + t/2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const (by norm_num))
    refine ⟨lim.congr' ?_, lim.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (eqX t ht).symm
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      rw [← eqX t ht]; linarith [diff t ht]

/-- The other standing assumptions on the environment and on the experiment `phi`:
prior interior with `max μ_i0 < 1 - λ̄`, `λ̄ = 1/2 ∈ (0,1)`, `φ¹ ≠ φ⁰`, `φ¹ ≪ φ⁰`
(the log-likelihood ratio takes finitely many finite values, hence is bounded). -/
theorem standing : ((0:ℝ) < 3/10 ∧ (3/10:ℝ) < 1 ∧ (3/10:ℝ) < 1 - 1/2) ∧ phi.h ≠ phi.l
    ∧ (∀ s, phi.l s = 0 → phi.h s = 0) := by
  refine ⟨by norm_num, fun c => ?_, fun s c => ?_⟩
  · have := congrFun c 2
    simp [phi, hφ, lφ] at this
    norm_num at this
  · fin_cases s <;> simp [phi, hφ, lφ] at c ⊢

/-! ## 10. The efficiency event is measurable, beliefs are Bayes posteriors, and the frontier -/

/-- The paper's event `E` is an event: it is measurable. -/
theorem measurable_Eff (e : Experiment) (θ : Fin 2 → Bool) : MeasurableSet (Eff e θ) := by
  have act_meas : ∀ t, MeasurableSet {ω | act e ω t = 0} := by
    intro t
    have : {ω | act e ω t = 0}
        = ⋃ C : Cnt, ((fun ω => state e ω t) ⁻¹' {C}) ∩ ((fun ω : Om => ω.1 t) ⁻¹' {x | choose e C x = 0}) := by
      ext ω; simp [act]
    rw [this]
    refine MeasurableSet.iUnion fun C => ?_
    exact (measurable_state e t (measurableSet_singleton C)).inter
      (((measurable_pi_apply t).comp measurable_fst) (choose_set e C 0).1)
  have pay_meas : ∀ t i, Measurable fun ω : Om => pay θ (ω.1 t) i := by
    intro t i
    have hx : Measurable fun ω : Om => ω.1 t := (measurable_pi_apply t).comp measurable_fst
    unfold pay
    split_ifs <;> first
      | exact (measurable_fst.comp hx).add_const _
      | exact (measurable_snd.comp hx).add_const _
  have reg_meas : ∀ t, Measurable fun ω => reg e θ ω t := by
    intro t
    have : (fun ω => reg e θ ω t) = fun ω => max (pay θ (ω.1 t) 0) (pay θ (ω.1 t) 1)
        - (if act e ω t = 0 then pay θ (ω.1 t) 0 else pay θ (ω.1 t) 1) := by
      funext ω
      unfold reg
      congr 1
      split_ifs with h
      · rw [h]
      · rw [show act e ω t = 1 by omega]
    rw [this]
    exact ((pay_meas t 0).max (pay_meas t 1)).sub
      (Measurable.ite (act_meas t) (pay_meas t 0) (pay_meas t 1))
  have : Eff e θ = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ t : ℕ, ⋂ _ : N ≤ t,
      {ω | |reg e θ ω t| < 1 / ((k:ℝ) + 1)} := by
    ext ω
    simp only [Eff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [Metric.tendsto_atTop]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k:ℝ) + 1)) (by positivity)
      exact ⟨N, fun t ht => by simpa [Real.dist_eq] using hN t ht⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun t ht => by simpa [Real.dist_eq] using lt_trans (hN t ht) hk⟩
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (reg_meas t).norm measurable_const

/-- Likelihood of the signals in record `c` if the action has value `v`. -/
def lik (e : Experiment) (v : Bool) (c : Fin 3 → ℕ) : ℝ := ∏ s, (if v then e.h s else e.l s) ^ c s

lemma prod_add (e : Experiment) (θ : Fin 2 → Bool) (C : Cnt) (i : Fin 2) (s : Fin 3) :
    ∏ j, lik e (θ j) (add C i s j) = (∏ j, lik e (θ j) (C j)) * w e.h e.l θ i s := by
  have one : ∀ j, lik e (θ j) (add C i s j)
      = lik e (θ j) (C j) * (if j = i then w e.h e.l θ i s else 1) := by
    intro j
    unfold lik add
    simp only [pow_add, prod_mul_distrib]
    congr 1
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, prod_eq_single s]
      · unfold w; split_ifs <;> simp_all
      · intro b _ hb; simp [hb]
      · simp
    · simp [h]
  simp only [one, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

lemma wt_factor (e : Experiment) : ∀ (h : List (Fin 2 × Fin 3)) (C : Cnt), ∃ A : ℝ, ∀ θ,
    wt e θ C h * (∏ j, lik e (θ j) (C j)) = A * ∏ j, lik e (θ j) (fold C h j) := by
  intro h
  induction h with
  | nil => intro C; exact ⟨1, fun θ => by simp [wt, fold]⟩
  | cons x h ih =>
    intro C
    obtain ⟨A, hA⟩ := ih (add C x.1 x.2)
    refine ⟨G e.h e.l C x.1 * A, fun θ => ?_⟩
    have := hA θ
    rw [prod_add] at this
    rw [wt, show fold C (x :: h) = fold (add C x.1 x.2) h from rfl]
    linear_combination G e.h e.l C x.1 * this

/-- **Bayes' rule.** After any public history `h` of actions and signals, the probability that
action `i` is of high value is `bel`, the number that the agents use in `choose`. -/
theorem bayes (e : Experiment) (h : List (Fin 2 × Fin 3)) (i : Fin 2) :
    ∑ θ, (if θ i then prior θ * wt e θ 0 h else 0)
      = bel e.h e.l (fold 0 h i) * ∑ θ, prior θ * wt e θ 0 h := by
  obtain ⟨A, hA⟩ := wt_factor e h 0
  have f : ∀ θ, wt e θ 0 h = A * (lik e (θ 0) (fold 0 h 0) * lik e (θ 1) (fold 0 h 1)) := by
    intro θ
    have z : ∀ v (j : Fin 2), lik e v ((0 : Cnt) j) = 1 := by
      intro v j; unfold lik; simp
    have := hA θ
    simp only [Fin.prod_univ_two, z, mul_one] at this
    exact this
  have nn : ∀ v c, 0 ≤ lik e v c := fun v c => prod_nonneg fun s _ =>
    pow_nonneg (by split_ifs; exacts [e.h_nonneg s, e.l_nonneg s]) _
  have b : ∀ c : Fin 3 → ℕ,
      bel e.h e.l c * (3/10 * lik e true c + 7/10 * lik e false c) = 3/10 * lik e true c := by
    intro c
    have t : lik e true c = ∏ s, e.h s ^ c s := by simp [lik]
    have fa : lik e false c = ∏ s, e.l s ^ c s := by simp [lik]
    unfold bel
    rw [← t, ← fa]
    by_cases z : 3 * lik e true c + 7 * lik e false c = 0
    · have a1 := nn true c
      have a2 := nn false c
      have : lik e true c = 0 := by linarith
      rw [this]; simp
    · have z' : 3/10 * lik e true c + 7/10 * lik e false c
          = (3 * lik e true c + 7 * lik e false c) / 10 := by ring
      rw [z']
      field_simp
  have p : ∀ a c : Bool, prior (th a c) = (if a then 3/10 else 7/10) * (if c then 3/10 else 7/10) := by
    intro a c; cases a <;> cases c <;> norm_num [prior, th, Fin.prod_univ_two]
  rw [sum_states, sum_states]
  simp only [f, p]
  have v0 : ∀ a c : Bool, th a c 0 = a := fun a c => rfl
  have v1 : ∀ a c : Bool, th a c 1 = c := fun a c => rfl
  simp only [v0, v1]
  have h2 : i = 0 ∨ i = 1 := by omega
  rcases h2 with rfl | rfl
  · simp only [v0, if_true, Bool.false_eq_true, if_false]
    linear_combination (-(A * (3/10 * lik e true (fold 0 h 1) + 7/10 * lik e false (fold 0 h 1))))
      * b (fold 0 h 0)
  · simp only [v1, if_true, Bool.false_eq_true, if_false]
    linear_combination (-(A * (3/10 * lik e true (fold 0 h 0) + 7/10 * lik e false (fold 0 h 0))))
      * b (fold 0 h 1)

lemma V_mem (e : Experiment) : 0 ≤ V e ∧ V e ≤ 1 := by
  unfold V
  refine ⟨sum_nonneg fun θ _ => mul_nonneg (prior_nonneg θ) measureReal_nonneg, ?_⟩
  refine le_trans (sum_le_sum fun θ _ =>
    mul_le_of_le_one_right (prior_nonneg θ) measureReal_le_one) (le_of_eq ?_)
  rw [sum_states]
  obtain ⟨p1, p2, p3, p4⟩ := prior_th
  rw [p1, p2, p3, p4]; norm_num

lemma S_mem (e : Experiment) : 0 ≤ S e (1/4) ∧ S e (1/4) ≤ 1 := by
  have k : ∀ θ, 0 ≤ ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best e θ ω t ∂(P e θ) ∧
      ∫ ω, ∑' t, (1/4 : ℝ) ^ t * best e θ ω t ∂(P e θ) ≤ 4/3 := by
    intro θ
    have h := speed_bounds e θ (δ := 1/4) (by norm_num) (by norm_num) 0
    simp only [Dsum, pow_zero, zero_add, one_mul] at h
    exact ⟨h.1, h.2.trans_eq (by norm_num)⟩
  unfold S
  rw [sum_states]
  obtain ⟨p1, p2, p3, p4⟩ := prior_th
  rw [p1, p2, p3, p4]
  have a := k (th true true)
  have b := k (th true false)
  have c := k (th false true)
  have d := k (th false false)
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- All (balance, speed) pairs of experiments that satisfy the paper's maintained assumptions. -/
def achievable : Set (ℝ × ℝ) :=
  {z | ∃ e : Experiment, (∀ s, e.l s = 0 → e.h s = 0) ∧ e.h ≠ e.l ∧ z = (V e, S e (1/4))}

/-- The (balance, speed) pairs of binary bad news `φ^p`, `0 < p ≤ 1`. -/
def badNews : Set (ℝ × ℝ) :=
  {z | ∃ p : ℝ, ∃ h : 0 < p ∧ p ≤ 1, z = (V (bbn p h.1.le h.2), S (bbn p h.1.le h.2) (1/4))}

/-- **The frontier is not traced out.** There is a point on the speed-balance frontier (a
Pareto-maximal point of the closure of all achievable pairs) that no binary bad-news experiment
attains, not even in the limit. -/
theorem frontier_not_traced : ∃ z ∈ closure achievable,
    (∀ z' ∈ closure achievable, z ≤ z' → z' = z) ∧ z ∉ closure badNews := by
  have box : closure achievable ⊆ Set.Icc (0, 0) (1, 1) := by
    refine closure_minimal ?_ isClosed_Icc
    rintro z ⟨e, _, _, rfl⟩
    exact ⟨⟨(V_mem e).1, (S_mem e).1⟩, ⟨(V_mem e).2, (S_mem e).2⟩⟩
  have cpt : IsCompact (closure achievable ∩ Set.Ici (V phi, S phi (1/4))) :=
    (isCompact_Icc.of_isClosed_subset isClosed_closure box).inter_right isClosed_Ici
  have mem : (V phi, S phi (1/4)) ∈ closure achievable :=
    subset_closure ⟨phi, standing.2.2, standing.2.1, rfl⟩
  obtain ⟨z, hz, mx⟩ := cpt.exists_isMaxOn ⟨_, mem, le_refl (V phi, S phi (1/4))⟩
    ((continuous_fst.add continuous_snd).continuousOn)
  refine ⟨z, hz.1, fun z' h' le => ?_, fun c => ?_⟩
  · have m : z'.1 + z'.2 ≤ z.1 + z.2 :=
      isMaxOn_iff.1 mx z' ⟨h', le_trans (a := (V phi, S phi (1/4))) hz.2 le⟩
    have a := le.1
    have b := le.2
    exact Prod.ext (by linarith) (by linarith)
  · have sub : closure badNews
        ⊆ {y : ℝ × ℝ | V phi - 1/100000 < y.1 ∧ S phi (1/4) - 1/100000 < y.2}ᶜ := by
      refine closure_minimal ?_ (IsOpen.isClosed_compl
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)))
      rintro y ⟨p, h, rfl⟩ ⟨a, b⟩
      exact no_binary_bad_news_reaches p h.1.le h.2 ⟨a.le, b.le⟩
    have a : V phi ≤ z.1 := hz.2.1
    have b : S phi (1/4) ≤ z.2 := hz.2.2
    exact sub c ⟨by linarith, by linarith⟩

end KohLi

#print axioms KohLi.no_binary_bad_news_reaches
#print axioms KohLi.footnote30_false
#print axioms KohLi.no_binary_bad_news_reaches_KL
#print axioms KohLi.path_balance
#print axioms KohLi.standing
#print axioms KohLi.law
#print axioms KohLi.bayes
#print axioms KohLi.measurable_Eff
#print axioms KohLi.frontier_not_traced
