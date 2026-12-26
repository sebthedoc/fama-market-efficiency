import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter Topology Real

namespace CascadeErrors

/-- Probability of the signal `x` when the state is `θ`: `l` if the signal is right, `m` if wrong.
In the paper `l = a/(a+b)` and `m = b/(a+b)`. -/
noncomputable def sig (l m : ℝ) (θ x : Bool) : ℝ := if x = θ then l else m

open Classical in
/-- The action of a Bayesian who holds the weights `w` on the two states (both states are equally
likely at the start, `w θ` is the probability of the history in state `θ`) and sees the signal `x`:
the state that is more likely a posteriori; in a tie the own signal. -/
noncomputable def dec (l m : ℝ) (w : Bool → ℝ) (x : Bool) : Bool :=
  if w (!x) * sig l m (!x) x > w x * sig l m x x then !x else x

/-- Probability of the action `z` in state `θ` after a history with weights `w`, for a player who
is a revealer (action = own signal) with probability `q` and a Bayesian otherwise. -/
noncomputable def act (l m : ℝ) (q : ℝ) (w : Bool → ℝ) (θ z : Bool) : ℝ :=
  q * sig l m θ z + (1 - q) * ∑ x : Bool, if dec l m w x = z then sig l m θ x else 0

/-- `lik l m p h θ`: probability of the history `h` of actions in state `θ`. The newest action
stands first in the list; `p n` is the revealing probability of the player who has `n`
predecessors (player `n+1` of the paper). -/
noncomputable def lik (l m : ℝ) (p : ℕ → ℝ) : List Bool → Bool → ℝ
  | [], _ => 1
  | z :: h, θ => lik l m p h θ * act l m (p h.length) (lik l m p h) θ z

/-- Probability that the player with `n` predecessors errs: average over the two states, sum over
all histories of `n` actions, probability of the wrong action. -/
noncomputable def errAt (l m : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ θ : Bool, (1 / 2) * ∑ v : Fin n → Bool,
    lik l m p (List.ofFn v) θ * act l m (p n) (lik l m p (List.ofFn v)) θ (!θ)

/-- Expected number of errors among the first `t` players. -/
noncomputable def errors (l m : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ := ∑ n ∈ Finset.range t, errAt l m p n

/-- `NE_t(a,b)`: the infimum over all revealing probabilities in `[0,1]`. -/
noncomputable def NE (a b : ℝ) (t : ℕ) : ℝ :=
  ⨅ p : ℕ → Set.Icc (0:ℝ) 1, errors (a/(a+b)) (b/(a+b)) (fun n => (p n : ℝ)) t

/-- The constant `κ⋆` of the paper. -/
noncomputable def kappaStar (a b : ℝ) : ℝ :=
  1 / (1 + ((a/b - 1) / log (a/b)) * (log ((a/b - 1) / log (a/b)) - 1))

/-- The constant found here. -/
noncomputable def cStar (a b : ℝ) : ℝ := (b/(a+b)) / log ((a+b) / (2 * √(a*b)))

/-- The policy: the first `⌈log t / log((a+b)/(2√(ab)))⌉` players all follow their own signal,
all later players are Bayesians. -/
noncomputable def policy (a b : ℝ) (t : ℕ) (n : ℕ) : ℝ :=
  if n < ⌈log t / log ((a+b) / (2 * √(a*b)))⌉₊ then 1 else 0

/-! ### Sums over histories -/

lemma sum_succ (n : ℕ) (F : List Bool → ℝ) :
    ∑ v : Fin (n+1) → Bool, F (List.ofFn v)
      = ∑ v : Fin n → Bool, ∑ z : Bool, F (z :: List.ofFn v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp [Fin.consEquiv, List.ofFn_succ]

section basic
variable {l m : ℝ}

lemma sig_sum (h1 : l + m = 1) (θ : Bool) : ∑ x : Bool, sig l m θ x = 1 := by
  cases θ <;> simp [sig] <;> linarith

lemma sig_nonneg (hm : 0 < m) (hl : m < l) (θ x : Bool) : 0 ≤ sig l m θ x := by
  unfold sig; split_ifs <;> linarith

lemma act_sum (h1 : l + m = 1) (q : ℝ) (w : Bool → ℝ) (θ : Bool) :
    ∑ z : Bool, act l m q w θ z = 1 := by
  have h := sig_sum h1 θ
  simp only [act, Fintype.sum_bool] at h ⊢
  cases h2 : dec l m w true <;> cases h3 : dec l m w false <;> simp <;>
    linear_combination h

lemma act_nonneg (hm : 0 < m) (hl : m < l) {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1) (w : Bool → ℝ)
    (θ z : Bool) : 0 ≤ act l m q w θ z := by
  unfold act
  have := sig_nonneg hm hl θ
  refine add_nonneg (mul_nonneg h0 (this z)) (mul_nonneg (by linarith) (Finset.sum_nonneg ?_))
  intro x _; split_ifs
  · exact this x
  · exact le_rfl

lemma lik_nonneg (hm : 0 < m) (hl : m < l) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (h : List Bool) (θ : Bool) : 0 ≤ lik l m p h θ := by
  induction h generalizing θ with
  | nil => simp [lik]
  | cons z h ih => exact mul_nonneg (ih θ) (act_nonneg hm hl (hp _).1 (hp _).2 _ _ _)

lemma lik_sum (h1 : l + m = 1) (p : ℕ → ℝ) (θ : Bool) (n : ℕ) :
    ∑ v : Fin n → Bool, lik l m p (List.ofFn v) θ = 1 := by
  induction n with
  | zero => simp [lik]
  | succ n ih =>
    rw [sum_succ n (fun h => lik l m p h θ), ← ih]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [lik]
    rw [← Finset.mul_sum, act_sum h1, mul_one]

end basic

/-! ### Upper bound -/

section upper
variable {l m : ℝ}

/-- Affinity of the two laws of the history. -/
noncomputable def aff (l m : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Bool, √(lik l m p (List.ofFn v) true * lik l m p (List.ofFn v) false)

lemma two_sqrt_cs {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x + y = 1) (h2 : u + v = 1) : √(x*u) + √(y*v) ≤ 1 := by
  have e1 : √(x*u) ≤ (x+u)/2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (x-u)]
  have e2 : √(y*v) ≤ (y+v)/2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (y-v)]
  linarith

lemma aff_succ (n : ℕ) (hm : 0 < m) (hl : m < l) {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) :
    aff l m p (n+1) = ∑ v : Fin n → Bool,
      √(lik l m p (List.ofFn v) true * lik l m p (List.ofFn v) false) *
      ∑ z : Bool, √(act l m (p n) (lik l m p (List.ofFn v)) true z *
        act l m (p n) (lik l m p (List.ofFn v)) false z) := by
  unfold aff
  rw [sum_succ n (fun h => √(lik l m p h true * lik l m p h false))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Real.sqrt_mul (mul_nonneg (lik_nonneg hm hl hp _ _) (lik_nonneg hm hl hp _ _))]
  simp only [lik, List.length_ofFn]
  congr 1; ring

lemma aff_le (n : ℕ) (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) : aff l m p (n+1) ≤ aff l m p n := by
  rw [aff_succ n hm hl hp]
  unfold aff
  refine Finset.sum_le_sum fun v _ => ?_
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  have a1 := act_sum h1 (p n) (lik l m p (List.ofFn v)) true
  have a2 := act_sum h1 (p n) (lik l m p (List.ofFn v)) false
  have nn := fun θ z => act_nonneg hm hl (hp n).1 (hp n).2 (lik l m p (List.ofFn v)) θ z
  simp only [Fintype.sum_bool] at a1 a2 ⊢
  exact two_sqrt_cs (nn _ _) (nn _ _) (nn _ _) (nn _ _) a1 a2

lemma aff_reveal (n : ℕ) (hm : 0 < m) (hl : m < l) {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (h : p n = 1) :
    aff l m p (n+1) = (2 * √(l*m)) * aff l m p n := by
  rw [aff_succ n hm hl hp]
  unfold aff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h]
  simp [act, sig]
  rw [mul_comm m l]; ring

lemma aff_nonneg (p : ℕ → ℝ) (n : ℕ) : 0 ≤ aff l m p n :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma aff_bound (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (k : ℕ) (hk : ∀ n < k, p n = 1) (n : ℕ) (hn : k ≤ n) :
    aff l m p n ≤ (2 * √(l*m)) ^ k := by
  have base : ∀ j ≤ k, aff l m p j = (2 * √(l*m)) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp [aff, lik]
    | succ j ih =>
      intro hj
      rw [aff_reveal j hm hl hp (hk j (by omega)), ih (by omega), pow_succ]; ring
  induction n, hn using Nat.le_induction with
  | base => exact (base k le_rfl).le
  | succ n _ ih => exact (aff_le n hm hl h1 hp).trans ih

lemma min_err {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ≤ B) : A ≤ √(A*B) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

/-- One Bayesian errs with at most the affinity. -/
lemma bayes_err (hm : 0 < m) (hl : m < l) (w : Bool → ℝ) (hw : ∀ θ, 0 ≤ w θ) :
    w true * act l m 0 w true false + w false * act l m 0 w false true
      ≤ 2 * √(l*m) * √(w true * w false) := by
  have hl0 : 0 < l := hm.trans hl
  have t := hw true
  have f := hw false
  have key : ∀ x : Bool, (if dec l m w x = false then w true * sig l m true x else 0)
      + (if dec l m w x = true then w false * sig l m false x else 0)
      ≤ √(l*m) * √(w true * w false) := by
    intro x
    rw [← Real.sqrt_mul (by positivity)]
    cases x
    · by_cases c : w true * m > w false * l
      · have : dec l m w false = true := by simp [dec, sig, c]
        simp only [this, sig]; simp
        refine (min_err (by positivity) (by positivity) c.le).trans (le_of_eq ?_)
        congr 1; ring
      · have : dec l m w false = false := by simp [dec, sig]; linarith
        simp only [this, sig]; simp
        refine (min_err (by positivity) (by positivity) (not_lt.mp c)).trans (le_of_eq ?_)
        congr 1; ring
    · by_cases c : w false * m > w true * l
      · have : dec l m w true = false := by simp [dec, sig, c]
        simp only [this, sig]; simp
        refine (min_err (by positivity) (by positivity) c.le).trans (le_of_eq ?_)
        congr 1; ring
      · have : dec l m w true = true := by simp [dec, sig]; linarith
        simp only [this, sig]; simp
        refine (min_err (by positivity) (by positivity) (not_lt.mp c)).trans (le_of_eq ?_)
        congr 1; ring
  have k1 := key true
  have k2 := key false
  simp only [act, Fintype.sum_bool]
  have e : ∀ (P : Prop) [Decidable P] (u v : ℝ), u * (if P then v else 0) = if P then u * v else 0 := by
    intro P _ u v; split_ifs <;> simp
  calc _ = ((if dec l m w true = false then w true * sig l m true true else 0)
      + (if dec l m w true = true then w false * sig l m false true else 0))
      + ((if dec l m w false = false then w true * sig l m true false else 0)
      + (if dec l m w false = true then w false * sig l m false false else 0)) := by
        simp only [← e]; ring
    _ ≤ _ := by linarith

lemma errAt_bayes (hm : 0 < m) (hl : m < l) {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (n : ℕ) (h : p n = 0) :
    errAt l m p n ≤ √(l*m) * aff l m p n := by
  unfold errAt aff
  simp only [Fintype.sum_bool, h]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have := bayes_err hm hl (lik l m p (List.ofFn v)) (lik_nonneg hm hl hp _)
  simp only [Bool.not_true, Bool.not_false]
  linarith

lemma errAt_reveal (h1 : l + m = 1) {p : ℕ → ℝ} (n : ℕ) (h : p n = 1) : errAt l m p n = m := by
  unfold errAt
  have : ∀ θ : Bool, ∀ v : Fin n → Bool,
      act l m (p n) (lik l m p (List.ofFn v)) θ (!θ) = m := by
    intro θ v; rw [h]; cases θ <;> simp [act, sig]
  simp only [this, ← Finset.sum_mul, lik_sum h1]
  simp

lemma sqrt_lt (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) : 2 * √(l*m) < 1 := by
  have : √(l*m) < 1/2 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 hl)]
  linarith

/-- First `k` players revealers, all others Bayesians. -/
lemma errors_upper (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) (k t : ℕ) :
    errors l m (fun n => if n < k then 1 else 0) t ≤ m * k + t * (2 * √(l*m)) ^ k := by
  set p : ℕ → ℝ := fun n => if n < k then 1 else 0 with hpdef
  have hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1 := by intro n; simp only [p]; split_ifs <;> norm_num
  have hs := sqrt_lt hm hl h1
  have h0 : 0 ≤ √(l*m) := Real.sqrt_nonneg _
  have each : ∀ n, errAt l m p n ≤ (if n < k then m else 0) + (2 * √(l*m)) ^ k := by
    intro n
    by_cases c : n < k
    · rw [errAt_reveal h1 n (by simp [p, c])]; simp only [c, ite_true]
      have : 0 ≤ (2 * √(l*m)) ^ k := by positivity
      linarith
    · have := errAt_bayes hm hl hp n (by simp [p, c])
      have b := aff_bound hm hl h1 hp k (fun n hn => by simp [p, hn]) n (not_lt.mp c)
      have c0 := aff_nonneg (l := l) (m := m) p n
      simp only [c, ite_false, zero_add]
      nlinarith
  unfold errors
  refine (Finset.sum_le_sum fun n _ => each n).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ n ∈ Finset.range t, (if n < k then m else 0) ≤ m * k := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    have : (Finset.filter (fun n => n < k) (Finset.range t)).card ≤ (Finset.range k).card :=
      Finset.card_le_card (by intro n; simp)
    simpa using this
  linarith

end upper

/-! ### Lower bound: the test function -/

section lower
variable {l m : ℝ}

/-- Rate of learning from one open signal. -/
noncomputable def rate (l m : ℝ) : ℝ := - log (2 * √(l*m))

lemma rate_pos (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) : 0 < rate l m := by
  have : 0 < √(l*m) := Real.sqrt_pos.2 (mul_pos (hm.trans hl) hm)
  exact neg_pos.2 (Real.log_neg (by positivity) (sqrt_lt hm hl h1))

/-- Step of the log likelihood ratio when the crowd's action is seen in a cascade. -/
noncomputable def up (l m p : ℝ) : ℝ := log ((1 - p*m) / (1 - p*l))

lemma pl_lt (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    m ≤ 1 - p*l := by nlinarith

lemma up_nonneg (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    0 ≤ up l m p := by
  have := pl_lt hm hl h1 hp0 hp
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (by linarith)]; nlinarith

lemma ratio_eq (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    (1 - p*m) / (1 - p*l) = 1 + p*(l-m)/(1-p*l) := by
  have := pl_lt hm hl h1 hp0 hp
  have h : 1 - p*l ≠ 0 := by linarith
  field_simp; ring

lemma up_le (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    up l m p ≤ p * ((l-m)/m) := by
  have h := pl_lt hm hl h1 hp0 hp
  have hpos : 0 < (1 - p*m) / (1 - p*l) := div_pos (by nlinarith) (by linarith)
  have := Real.log_le_sub_one_of_pos hpos
  rw [ratio_eq hm hl h1 hp0 hp] at this
  unfold up
  rw [ratio_eq hm hl h1 hp0 hp]
  have h2 : p*(l-m)/(1-p*l) ≤ p*(l-m)/m :=
    div_le_div_of_nonneg_left (mul_nonneg hp0 (by linarith)) hm h
  have : p*((l-m)/m) = p*(l-m)/m := by ring
  linarith

lemma exp_up (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1)
    (a : ℝ) : exp (a * up l m p) = ((1 - p*m) / (1 - p*l)) ^ a := by
  have h := pl_lt hm hl h1 hp0 hp
  have hpos : 0 < (1 - p*m) / (1 - p*l) := div_pos (by nlinarith) (by linarith)
  rw [Real.rpow_def_of_pos hpos, up, mul_comm]

/-- Slopes in `[0,1]` and above: the exponential moment loses at most `rate * p`. -/
lemma moment (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) :
    exp (- rate l m * p) ≤
      p*l*exp (-(a * log (l/m))) + (1 - p*l) * exp (a * up l m p) := by
  have hl0 : 0 < l := hm.trans hl
  have h := pl_lt hm hl h1 hp0 hp
  have hq : 0 < 1 - p*l := by linarith
  have hqm : 0 < 1 - p*m := by nlinarith
  have s0 : 0 < √(l*m) := Real.sqrt_pos.2 (mul_pos hl0 hm)
  by_cases ha1 : a ≤ 1
  · -- concavity
    set q := exp (a * log (l/m)) with hqdef
    have q0 : 0 < q := exp_pos _
    have hqr : q = (l/m) ^ a := by rw [Real.rpow_def_of_pos (div_pos hl0 hm), mul_comm]
    have conc := (Real.concaveOn_rpow ha ha1).2 (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 zero_le_one)
      (show l/m ∈ Set.Ici (0:ℝ) from (div_pos hl0 hm).le)
      (show 0 ≤ (1-p)/(1-p*l) from div_nonneg (by linarith) hq.le)
      (show 0 ≤ p*m/(1-p*l) from div_nonneg (by positivity) hq.le)
      (by rw [← add_div, div_eq_one_iff_eq hq.ne']; linear_combination p * h1)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at conc
    have e : (1-p)/(1-p*l) + p*m/(1-p*l) * (l/m) = (1 - p*m) / (1 - p*l) := by
      field_simp; linear_combination p * h1
    rw [e, ← hqr, ← exp_up hm hl h1 hp0 hp a] at conc
    have c2 : (1-p) + p*m*q ≤ (1 - p*l) * exp (a * up l m p) := by
      have := mul_le_mul_of_nonneg_left conc hq.le
      calc _ = (1 - p*l) * ((1-p)/(1-p*l) + p*m/(1-p*l) * q) := by field_simp
        _ ≤ _ := this
    have e3 : exp (-(a * log (l/m))) = 1/q := by rw [Real.exp_neg, one_div]
    have amgm : 2 * √(l*m) ≤ l*(1/q) + m*q := by
      have := sq_nonneg (√(l*(1/q)) - √(m*q))
      have x1 := Real.sq_sqrt (show 0 ≤ l*(1/q) by positivity)
      have x2 := Real.sq_sqrt (show 0 ≤ m*q by positivity)
      have x3 : √(l*(1/q)) * √(m*q) = √(l*m) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
      nlinarith
    have w := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1-p) (w₂ := p) (p₁ := 1)
      (p₂ := 2*√(l*m)) (by linarith) hp0 zero_le_one (by positivity) (by ring)
    have e4 : exp (- rate l m * p) = (2*√(l*m)) ^ p := by
      rw [Real.rpow_def_of_pos (by positivity), rate, neg_neg]
    rw [Real.one_rpow, one_mul, mul_one] at w
    rw [e4, e3]
    nlinarith [mul_le_mul_of_nonneg_left amgm hp0]
  · -- slope above one: at least 1
    push Not at ha1
    have r0 := rate_pos hm hl h1
    have : exp (- rate l m * p) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    refine this.trans ?_
    have x1 : p*l*exp (-(a * log (l/m))) = p*m*exp (-((a-1) * log (l/m))) := by
      have : -(a * log (l/m)) = -((a-1) * log (l/m)) + (-log (l/m)) := by ring
      rw [this, Real.exp_add, Real.exp_neg (log _), Real.exp_log (by positivity)]
      field_simp
    have x2 : (1 - p*l) * exp (a * up l m p) = (1 - p*m) * exp ((a-1) * up l m p) := by
      have : a * up l m p = (a-1) * up l m p + up l m p := by ring
      rw [this, Real.exp_add]
      nth_rewrite 2 [up]
      rw [Real.exp_log (by positivity)]; field_simp
    rw [x1, x2]
    have y1 := Real.add_one_le_exp (-((a-1) * log (l/m)))
    have y2 := Real.add_one_le_exp ((a-1) * up l m p)
    have kl : 0 ≤ (1-p*m) * up l m p - p*m*log (l/m) := by
      have z1 := Real.log_le_sub_one_of_pos (show 0 < l/m by positivity)
      have z2 := Real.log_le_sub_one_of_pos (show 0 < (1-p*l)/(1-p*m) by positivity)
      have z3 : up l m p = - log ((1-p*l)/(1-p*m)) := by
        rw [up, ← Real.log_inv, inv_div]
      have z4 : (1-p*m) * ((1-p*l)/(1-p*m)) = 1-p*l := by field_simp
      have z5 : p*m*(l/m) = p*l := by field_simp
      have z6 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ p*m by positivity)
      have z7 := mul_le_mul_of_nonneg_left z2 hqm.le
      rw [z3]; nlinarith
    have k2 := mul_nonneg (sub_nonneg.2 ha1.le) kl
    have y1' := mul_le_mul_of_nonneg_left y1 (show 0 ≤ p*m by positivity)
    have y2' := mul_le_mul_of_nonneg_left y2 hqm.le
    nlinarith

/-- For steep slopes the upward step alone is enough. -/
lemma steep (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1)
    {a : ℝ} (ha : l/(l-m) ≤ a) : 1 ≤ (1 - p*l) * exp (a * up l m p) := by
  have h := pl_lt hm hl h1 hp0 hp
  have hq : 0 < 1 - p*l := by linarith
  have hd : 0 < l - m := by linarith
  have a1 : 1 ≤ a := le_trans (by rw [le_div_iff₀ hd]; linarith) ha
  rw [exp_up hm hl h1 hp0 hp, ratio_eq hm hl h1 hp0 hp]
  have nn : 0 ≤ p*(l-m)/(1-p*l) := div_nonneg (by positivity) hq.le
  have b := one_add_mul_self_le_rpow_one_add (s := p*(l-m)/(1-p*l)) (by linarith) a1
  have := mul_le_mul_of_nonneg_left b hq.le
  have e : (1-p*l) * (1 + a*(p*(l-m)/(1-p*l))) = 1 - p*l + a*(p*(l-m)) := by field_simp
  rw [e] at this
  rw [div_le_iff₀ hd] at ha
  nlinarith

/-- Test function of the log likelihood ratio `x` in favour of the wrong state. -/
noncomputable def V (L κ W x : ℝ) : ℝ :=
  if x ≤ L then 0 else exp (-(κ/2) * (max (L + W - x) 0)^2)

lemma V_nonneg (L κ W x : ℝ) : 0 ≤ V L κ W x := by
  unfold V; split_ifs <;> positivity

lemma V_le_one {κ : ℝ} (hκ : 0 ≤ κ) (L W x : ℝ) : V L κ W x ≤ 1 := by
  unfold V; split_ifs
  · norm_num
  · rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hκ (sq_nonneg (max (L+W-x) 0))]

lemma one_sub_ge {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 1/2) : exp (-(2*y)) ≤ 1 - y := by
  have := Real.add_one_le_exp (2*y)
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
  refine le_trans ?_ this
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

/-- Constant in front of the curvature. -/
noncomputable def CC (l m : ℝ) : ℝ := ((l-m)/m)^2/2 + (log (l/m))^2/(2*√(l*m))

set_option maxHeartbeats 1600000 in
lemma V_step (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ2 : κ * (log (l/m))^2/2 ≤ √(l*m)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) {x : ℝ}
    (hx : log (l/m) < x) :
    let W := log (l/m) + (l/(l-m))/κ
    exp (-(rate l m + CC l m * κ) * p) * V (log (l/m)) κ W x ≤
      p*l*V (log (l/m)) κ W (x - log (l/m)) + (1-p*l)*V (log (l/m)) κ W (x + up l m p) := by
  intro W
  have hl0 : 0 < l := hm.trans hl
  set L := log (l/m) with hL
  have L0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hm]; linarith)
  set u := up l m p with hu
  have u0 : 0 ≤ u := up_nonneg hm hl h1 hp0 hp
  have ule : u ≤ p * ((l-m)/m) := up_le hm hl h1 hp0 hp
  have k0 : 0 ≤ (l-m)/m := div_nonneg (by linarith) hm.le
  have hq : 0 < 1 - p*l := by have := pl_lt hm hl h1 hp0 hp; linarith
  have s0 : 0 < √(l*m) := Real.sqrt_pos.2 (mul_pos hl0 hm)
  set D := max (L + W - x) 0 with hD
  have D0 : 0 ≤ D := le_max_right _ _
  have DD : L + W - x ≤ D := le_max_left _ _
  set a := κ * D with ha
  have a0 : 0 ≤ a := by positivity
  set v := exp (-(κ/2) * D^2) with hv
  have v0 : 0 < v := exp_pos _
  have Vx : V L κ W x = v := by simp [V, not_le.2 hx, hv, hD]
  have usq : κ*u^2/2 ≤ κ*(((l-m)/m)^2/2)*p := by
    have : u^2 ≤ (p*((l-m)/m))^2 := pow_le_pow_left₀ u0 ule 2
    have p2 : p^2 ≤ p := by nlinarith
    have : u^2 ≤ p * ((l-m)/m)^2 := by nlinarith [sq_nonneg ((l-m)/m)]
    nlinarith
  -- upward step
  have Vup : v * (exp (a*u) * exp (-(κ*u^2/2))) ≤ V L κ W (x+u) := by
    have : ¬ x + u ≤ L := by linarith
    simp only [V, this, ite_false, hv]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : (max (L + W - (x+u)) 0)^2 ≤ (D-u)^2 := by
      rcases le_total (L+W-(x+u)) 0 with c | c
      · rw [max_eq_right c]; nlinarith [sq_nonneg (D-u)]
      · rw [max_eq_left c]
        have : D = L + W - x := max_eq_left (by linarith)
        rw [this]; apply le_of_eq; ring
    nlinarith
  have eu : exp (-(κ*(((l-m)/m)^2/2)*p)) ≤ exp (-(κ*u^2/2)) := by
    rw [Real.exp_le_exp]; linarith
  have eu0 : 0 < exp (-(κ*(((l-m)/m)^2/2)*p)) := exp_pos _
  set U := exp (-(κ*(((l-m)/m)^2/2)*p)) with hU
  have U1 : U ≤ 1 := by
    rw [hU, Real.exp_le_one_iff]
    have : 0 ≤ κ*(((l-m)/m)^2/2)*p := by positivity
    linarith
  have r0 := rate_pos hm hl h1
  set ε := κ*L^2/2 with hε
  have ε0 : 0 ≤ ε := by positivity
  set y := ε*p/(2*√(l*m)) with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1/2 := by
    rw [hy, div_le_iff₀ (by positivity)]; nlinarith
  have target : exp (-(rate l m + CC l m * κ) * p) = exp (-rate l m*p) * (U * exp (-(2*y))) := by
    rw [hU, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [hy, hε, CC, ← hL]; field_simp; ring
  have g1 : exp (-rate l m*p) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have y3 : exp (-(2*y)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [Vx, target]
  have upterm : v * (U * ((1-p*l) * exp (a*u))) ≤ (1-p*l) * V L κ W (x+u) := by
    calc v * (U * ((1-p*l) * exp (a*u))) = (1-p*l) * (v * (exp (a*u) * U)) := by ring
      _ ≤ (1-p*l) * (v * (exp (a*u) * exp (-(κ*u^2/2)))) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left Vup hq.le
  by_cases c : x - L ≤ L
  · -- the downward step leaves the cascade
    have A : l/(l-m) ≤ a := by
      have : (l/(l-m))/κ ≤ D := by
        refine le_trans ?_ DD
        simp only [W]; linarith
      rw [div_le_iff₀ hκ] at this
      rw [ha]; linarith
    have st := steep hm hl h1 hp0 hp A
    have z : V L κ W (x-L) = 0 := by simp [V, c]
    rw [z, mul_zero, zero_add]
    refine le_trans ?_ upterm
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ v0.le
    calc exp (-rate l m*p) * (U * exp (-(2*y))) ≤ 1 * (U * 1) := by gcongr
      _ = U * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left st eu0.le
  · have Vdn : v * (exp (-(a*L)) * exp (-ε)) ≤ V L κ W (x-L) := by
      simp only [V, c, ite_false, hv]
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h3 : max (L + W - (x-L)) 0 ≤ D + L := max_le (by linarith) (by linarith)
      have h4 := pow_le_pow_left₀ (le_max_right _ _) h3 2
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ κ/2 by positivity)
      have h6 : κ/2*(D+L)^2 = κ/2*D^2 + a*L + ε := by rw [ha, hε]; ring
      linarith
    have mo := moment hm hl h1 hp0 hp a0
    rw [← hL, ← hu] at mo
    set E1 := p*l*exp (-(a*L)) with hE1
    set E2 := (1-p*l)*exp (a*u) with hE2
    have E1p : E1 ≤ p := by
      have : exp (-(a*L)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := mul_nonneg a0 L0.le; linarith
      have pl : p*l ≤ p := by nlinarith
      calc E1 ≤ p*l*1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ p := by linarith
    have E10 : 0 ≤ E1 := by positivity
    have eε : 1 - ε ≤ exp (-ε) := by have := Real.add_one_le_exp (-ε); linarith
    have dn : v * (U * (E1 * (1-ε))) ≤ p*l*V L κ W (x-L) := by
      have s1 : U * (E1*(1-ε)) ≤ E1 * exp (-ε) := by
        calc U * (E1*(1-ε)) ≤ U * (E1 * exp (-ε)) := by gcongr
          _ ≤ 1 * (E1 * exp (-ε)) := by gcongr
          _ = _ := one_mul _
      calc v * (U * (E1 * (1-ε))) ≤ v * (E1 * exp (-ε)) := by gcongr
        _ = p*l*(v * (exp (-(a*L)) * exp (-ε))) := by rw [hE1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left Vdn (by positivity)
    have g2 : 2*√(l*m) ≤ exp (-rate l m*p) := by
      have : 2*√(l*m) = exp (-rate l m) := by rw [rate, neg_neg, Real.exp_log (by positivity)]
      rw [this, Real.exp_le_exp]; nlinarith
    have main : exp (-rate l m*p) * exp (-(2*y)) ≤ E1*(1-ε) + E2 := by
      have o := one_sub_ge y0 y1
      have : ε*p ≤ exp (-rate l m*p) * y := by
        have : ε*p = 2*√(l*m) * y := by rw [hy]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_right g2 y0
      have h5 := mul_le_mul_of_nonneg_left o (exp_pos (-rate l m*p)).le
      have h6 := mul_le_mul_of_nonneg_left E1p ε0
      nlinarith
    calc exp (-rate l m*p) * (U * exp (-(2*y))) * v
        = v * (U * (exp (-rate l m*p) * exp (-(2*y)))) := by ring
      _ ≤ v * (U * (E1*(1-ε) + E2)) := by gcongr
      _ = v * (U * (E1 * (1-ε))) + v * (U * E2) := by ring
      _ ≤ _ := add_le_add dn upterm

/-! ### Wrong cascades in the model -/

/-- Log likelihood ratio in favour of the wrong state. -/
noncomputable def llr (w : Bool → ℝ) (θ : Bool) : ℝ := log (w (!θ) / w θ)

lemma cascade (hm : 0 < m) (hl : m < l) (w : Bool → ℝ) (θ : Bool) (hw : 0 < w θ)
    (hw' : 0 ≤ w (!θ)) (hx : log (l/m) < llr w θ) :
    0 < w (!θ) ∧ ∀ x, dec l m w x = !θ := by
  have hl0 : 0 < l := hm.trans hl
  have L0 : 0 < log (l/m) := Real.log_pos (by rw [lt_div_iff₀ hm]; linarith)
  have pos : 0 < w (!θ) := by
    rcases hw'.lt_or_eq with h | h
    · exact h
    · rw [llr, ← h] at hx; simp at hx; linarith
  have h := (Real.log_lt_log_iff (div_pos hl0 hm) (div_pos pos hw)).1 hx
  rw [div_lt_div_iff₀ hm hw] at h
  refine ⟨pos, fun x => ?_⟩
  have h' : w θ * m < w (!θ) * l := by nlinarith
  cases θ <;> cases x <;> simp [dec, sig] at * <;> nlinarith

lemma act_casc (h1 : l + m = 1) (q : ℝ) (w : Bool → ℝ) (θ : Bool)
    (h : ∀ x, dec l m w x = !θ) :
    act l m q w θ θ = q*l ∧ act l m q w θ (!θ) = 1 - q*l ∧
    act l m q w (!θ) θ = q*m ∧ act l m q w (!θ) (!θ) = 1 - q*m := by
  cases θ <;> simp [act, h, sig] <;> refine ⟨?_, ?_⟩ <;> linear_combination h1

/-- Mean of the test function over the histories of length `n`. -/
noncomputable def G (l m : ℝ) (p : ℕ → ℝ) (κ W : ℝ) (θ : Bool) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Bool, lik l m p (List.ofFn v) θ *
    V (log (l/m)) κ W (llr (lik l m p (List.ofFn v)) θ)

lemma G_step (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ2 : κ * (log (l/m))^2/2 ≤ √(l*m)) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (θ : Bool) (n : ℕ) :
    exp (-(rate l m + CC l m * κ) * p n) * G l m p κ (log (l/m) + (l/(l-m))/κ) θ n
      ≤ G l m p κ (log (l/m) + (l/(l-m))/κ) θ (n+1) := by
  have hl0 : 0 < l := hm.trans hl
  unfold G
  rw [sum_succ n (fun h => lik l m p h θ * V (log (l/m)) κ (log (l/m) + (l/(l-m))/κ)
    (llr (lik l m p h) θ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  set h := List.ofFn v with hh
  have hlen : h.length = n := by simp [hh]
  have rhs0 : 0 ≤ ∑ z : Bool, lik l m p (z :: h) θ * V (log (l/m)) κ
      (log (l/m) + (l/(l-m))/κ) (llr (lik l m p (z :: h)) θ) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (lik_nonneg hm hl hp _ _) (V_nonneg _ _ _ _)
  by_cases hx : log (l/m) < llr (lik l m p h) θ
  swap
  · have : V (log (l/m)) κ (log (l/m) + (l/(l-m))/κ) (llr (lik l m p h) θ) = 0 := by
      simp [V, not_lt.1 hx]
    rw [this]; simpa using rhs0
  rcases (lik_nonneg hm hl hp h θ).lt_or_eq with hw | hw
  swap
  · rw [← hw]; simpa using rhs0
  obtain ⟨pos, dc⟩ := cascade hm hl _ θ hw (lik_nonneg hm hl hp h (!θ)) hx
  obtain ⟨a1, a2, a3, a4⟩ := act_casc h1 (p n) _ θ dc
  obtain ⟨p0, p1⟩ := hp n
  have hq : 0 < 1 - p n*l := by have := pl_lt hm hl h1 p0 p1; linarith
  have hqm : 0 < 1 - p n*m := by nlinarith
  have step := V_step hm hl h1 hκ hκ2 p0 p1 hx
  simp only at step
  have expand : ∑ z : Bool, lik l m p (z :: h) θ * V (log (l/m)) κ
      (log (l/m) + (l/(l-m))/κ) (llr (lik l m p (z :: h)) θ)
      = lik l m p (θ :: h) θ * V (log (l/m)) κ
      (log (l/m) + (l/(l-m))/κ) (llr (lik l m p (θ :: h)) θ)
      + lik l m p ((!θ) :: h) θ * V (log (l/m)) κ
      (log (l/m) + (l/(l-m))/κ) (llr (lik l m p ((!θ) :: h)) θ) := by
    cases θ <;> simp [add_comm]
  rw [expand]
  have w1 : lik l m p (θ :: h) θ = lik l m p h θ * (p n * l) := by
    simp only [lik, hlen, a1]
  have w2 : lik l m p ((!θ) :: h) θ = lik l m p h θ * (1 - p n * l) := by
    simp only [lik, hlen, a2]
  have x2 : llr (lik l m p ((!θ) :: h)) θ = llr (lik l m p h) θ + up l m (p n) := by
    simp only [llr, lik, hlen, a2, a4, up]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  rw [w1, w2, x2]
  have first : lik l m p h θ * (p n * l) * V (log (l/m)) κ (log (l/m) + (l/(l-m))/κ)
      (llr (lik l m p (θ :: h)) θ) = lik l m p h θ * (p n * l) * V (log (l/m)) κ
      (log (l/m) + (l/(l-m))/κ) (llr (lik l m p h) θ - log (l/m)) := by
    rcases p0.lt_or_eq with pp | pp
    · have : llr (lik l m p (θ :: h)) θ = llr (lik l m p h) θ - log (l/m) := by
        simp only [llr, lik, hlen, a1, a3]
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      rw [this]
    · rw [← pp]; simp
  rw [first]
  have := mul_le_mul_of_nonneg_left step hw.le
  linarith

lemma act_follow (q : ℝ) (w : Bool → ℝ) (θ z : Bool) (d : ∀ x, dec l m w x = x) :
    act l m q w θ z = sig l m θ z := by
  unfold act
  simp only [d]
  cases z <;> simp <;> ring

lemma G_two (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (θ : Bool) :
    m^2 * exp (-(κ/2) * ((l/(l-m))/κ)^2) ≤ G l m p κ (log (l/m) + (l/(l-m))/κ) θ 2 := by
  have hl0 : 0 < l := hm.trans hl
  have hd : 0 < l - m := by linarith
  have L0 : 0 < log (l/m) := Real.log_pos (by rw [lt_div_iff₀ hm]; linarith)
  have s1 : ∀ θ' z, lik l m p [z] θ' = sig l m θ' z := by
    intro θ' z
    have d : ∀ x, dec l m (lik l m p []) x = x := by
      intro x; cases x <;> simp [dec, sig, lik] <;> linarith
    have := act_follow (p 0) _ θ' z d
    simp only [lik, List.length_nil, one_mul] at this ⊢
    exact this
  have s2 : ∀ θ' , lik l m p [!θ, !θ] θ' = sig l m θ' (!θ) * sig l m θ' (!θ) := by
    intro θ'
    have d : ∀ x, dec l m (lik l m p [!θ]) x = x := by
      intro x; cases x <;> cases θ <;> simp [dec, s1, sig] <;> nlinarith
    rw [lik, s1, act_follow _ _ _ _ d]
  have t1 : lik l m p [!θ, !θ] θ = m^2 := by rw [s2]; cases θ <;> simp [sig] <;> ring
  have t2 : lik l m p [!θ, !θ] (!θ) = l^2 := by rw [s2]; simp [sig]; ring
  have x : llr (lik l m p [!θ, !θ]) θ = 2 * log (l/m) := by
    rw [llr, t1, t2, ← div_pow, Real.log_pow]; norm_num
  have term := Finset.single_le_sum (f := fun v : Fin 2 → Bool => lik l m p (List.ofFn v) θ *
    V (log (l/m)) κ (log (l/m) + (l/(l-m))/κ) (llr (lik l m p (List.ofFn v)) θ))
    (fun v _ => mul_nonneg (lik_nonneg hm hl hp _ _) (V_nonneg _ _ _ _))
    (Finset.mem_univ (fun _ => !θ))
  refine le_trans (le_of_eq ?_) term
  have o : List.ofFn (fun _ : Fin 2 => !θ) = [!θ, !θ] := by simp [List.ofFn_succ]
  simp only [o]
  rw [t1, x, V, ite_eq_right (by linarith)]
  have : log (l/m) + (log (l/m) + (l/(l-m))/κ) - 2 * log (l/m) = (l/(l-m))/κ := by ring
  rw [this, max_eq_left (by positivity)]

/-- A wrong cascade lasts. -/
lemma G_lower (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ2 : κ * (log (l/m))^2/2 ≤ √(l*m)) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (θ : Bool) (n : ℕ) (hn : 2 ≤ n) :
    m^2 * exp (-(κ/2) * ((l/(l-m))/κ)^2) *
      exp (-(rate l m + CC l m * κ) * ∑ i ∈ Finset.range n, p i)
      ≤ G l m p κ (log (l/m) + (l/(l-m))/κ) θ n := by
  have J0 : 0 ≤ rate l m + CC l m * κ := by
    have := rate_pos hm hl h1
    have : 0 ≤ CC l m := by unfold CC; positivity
    positivity
  induction n, hn using Nat.le_induction with
  | base =>
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) (G_two hm hl h1 hκ hp θ)
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ i ∈ Finset.range 2, p i := Finset.sum_nonneg fun i _ => (hp i).1
    nlinarith
  | succ n _ ih =>
    refine le_trans ?_ (G_step hm hl h1 hκ hκ2 hp θ n)
    have := mul_le_mul_of_nonneg_left ih (exp_pos (-(rate l m + CC l m * κ) * p n)).le
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring

lemma errAt_lower (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ) (W g : ℝ)
    {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (n : ℕ) (hG : ∀ θ, g ≤ G l m p κ W θ n) :
    p n * m + (1 - p n) * g ≤ errAt l m p n := by
  have key : ∀ θ : Bool, p n * m + (1 - p n) * g ≤ ∑ v : Fin n → Bool,
      lik l m p (List.ofFn v) θ * act l m (p n) (lik l m p (List.ofFn v)) θ (!θ) := by
    intro θ
    have : p n * m + (1 - p n) * G l m p κ W θ n ≤ ∑ v : Fin n → Bool,
        lik l m p (List.ofFn v) θ * act l m (p n) (lik l m p (List.ofFn v)) θ (!θ) := by
      have e : p n * m = ∑ v : Fin n → Bool, lik l m p (List.ofFn v) θ * (p n * m) := by
        rw [← Finset.sum_mul, lik_sum h1, one_mul]
      rw [e, G, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      set w := lik l m p (List.ofFn v) with hw
      have w0 : 0 ≤ w θ := lik_nonneg hm hl hp _ _
      have q0 : 0 ≤ 1 - p n := by linarith [(hp n).2]
      have a0 : p n * m + (1 - p n) * V (log (l/m)) κ W (llr w θ) ≤ act l m (p n) w θ (!θ)
          ∨ w θ = 0 := by
        rcases w0.lt_or_eq with wp | wp
        swap
        · exact Or.inr wp.symm
        left
        have sm : sig l m θ (!θ) = m := by cases θ <;> simp [sig]
        unfold act
        rw [sm]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ q0)
        by_cases hx : log (l/m) < llr w θ
        · obtain ⟨_, dc⟩ := cascade hm hl w θ wp (lik_nonneg hm hl hp _ _) hx
          simp only [dc, ite_true]
          rw [sig_sum h1]; exact V_le_one hκ.le _ _ _
        · rw [V, ite_eq_left (not_lt.1 hx)]
          refine Finset.sum_nonneg fun x _ => ?_
          split_ifs
          · exact sig_nonneg hm hl _ _
          · exact le_rfl
      rcases a0 with a0 | a0
      · have := mul_le_mul_of_nonneg_left a0 w0
        linarith
      · simp [a0]
    have q0 : 0 ≤ 1 - p n := by linarith [(hp n).2]
    have := mul_le_mul_of_nonneg_left (hG θ) q0
    linarith
  unfold errAt
  have a := key true
  have b := key false
  simp only [Fintype.sum_bool]
  linarith

lemma errAt_nonneg (hm : 0 < m) (hl : m < l) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (n : ℕ) : 0 ≤ errAt l m p n :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
    mul_nonneg (lik_nonneg hm hl hp _ _) (act_nonneg hm hl (hp n).1 (hp n).2 _ _ _))

/-- Lower bound for every policy, `P` the sum of the revealing probabilities. -/
lemma errors_lower (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ2 : κ * (log (l/m))^2/2 ≤ √(l*m)) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (t : ℕ) :
    m * (∑ i ∈ Finset.range t, p i) - 2 * m + (m^2 * exp (-(κ/2) * ((l/(l-m))/κ)^2) *
      exp (-(rate l m + CC l m * κ) * ∑ i ∈ Finset.range t, p i)) *
      (t - 2 - ∑ i ∈ Finset.range t, p i) ≤ errors l m p t := by
  set J := rate l m + CC l m * κ with hJ
  have J0 : 0 ≤ J := by
    have := rate_pos hm hl h1
    have : 0 ≤ CC l m := by unfold CC; positivity
    positivity
  set c := m^2 * exp (-(κ/2) * ((l/(l-m))/κ)^2) with hc
  have c0 : 0 < c := by positivity
  set P := ∑ i ∈ Finset.range t, p i with hP
  set g := c * exp (-J * P) with hg
  have g0 : 0 < g := by positivity
  have each : ∀ n ∈ Finset.range t,
      p n * m + (1 - p n) * g - (if n < 2 then m + g else 0) ≤ errAt l m p n := by
    intro n hn
    by_cases c2 : n < 2
    · have := errAt_nonneg hm hl hp n
      rw [ite_eq_left c2]
      have := (hp n).1; have := (hp n).2
      nlinarith
    · rw [ite_eq_right c2, sub_zero]
      refine errAt_lower hm hl h1 hκ (log (l/m) + (l/(l-m))/κ) g hp n fun θ => ?_
      refine le_trans ?_ (G_lower hm hl h1 hκ hκ2 hp θ n (not_lt.1 c2))
      rw [hg]
      refine mul_le_mul_of_nonneg_left ?_ c0.le
      rw [Real.exp_le_exp]
      have : ∑ i ∈ Finset.range n, p i ≤ P :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Finset.mem_range.1 hn).le) fun i _ _ => (hp i).1
      nlinarith
  unfold errors
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib]
  have : ∑ n ∈ Finset.range t, (if n < 2 then m + g else 0) ≤ 2 * (m+g) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (Finset.filter (fun n => n < 2) (Finset.range t)).card ≤ (Finset.range 2).card :=
      Finset.card_le_card (by intro n; simp)
    exact_mod_cast (by simpa using this)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← hP]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- For every rate a little above `rate`, eventually in `t` and uniformly over policies. -/
lemma lower_eventually (hm : 0 < m) (hl : m < l) (h1 : l + m = 1) {κ : ℝ} (hκ : 0 < κ)
    (hκ2 : κ * (log (l/m))^2/2 ≤ √(l*m)) (hκ1 : κ < 1) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      m * (1-κ) / (rate l m + CC l m * κ) * log t - 2*m ≤ errors l m p t := by
  set J := rate l m + CC l m * κ with hJ
  have J0 : 0 < J := by
    have := rate_pos hm hl h1
    have : 0 ≤ CC l m := by unfold CC; positivity
    positivity
  set c := m^2 * exp (-(κ/2) * ((l/(l-m))/κ)^2) with hc
  have c0 : 0 < c := by positivity
  have o1 : ∀ᶠ t : ℕ in atTop, log t ≤ (c / 2 * (J/m)) * (t:ℝ)^κ := by
    have := (isLittleO_log_rpow_atTop hκ).bound (show 0 < c/2*(J/m) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with t h ht
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg t),
      Real.norm_of_nonneg (by positivity)] at h
    exact h
  have o2 : ∀ᶠ t : ℕ in atTop, log t ≤ (J/4) * (t:ℝ) := by
    have := Real.isLittleO_log_id_atTop.bound (show 0 < J/4 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with t h ht
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg t), id,
      Real.norm_of_nonneg (by positivity)] at h
    exact h
  filter_upwards [o1, o2, eventually_ge_atTop 8] with t h1' h2' h8 p hp
  have t8 : (8:ℝ) ≤ t := by exact_mod_cast h8
  have t0 : (0:ℝ) < t := by linarith
  have lt0 : 0 ≤ log (t:ℝ) := Real.log_natCast_nonneg t
  have low := errors_lower hm hl h1 hκ hκ2 hp t
  rw [← hJ, ← hc] at low
  set P := ∑ i ∈ Finset.range t, p i with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => (hp i).1
  have Pt : P ≤ t := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range t) => (hp i).2)
    simpa using this
  by_cases cs : (1-κ) * log t ≤ J * P
  · -- many revealers
    have a1 : m * (1-κ) / J * log t ≤ m * P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ J0]; nlinarith
    -- the second term may be slightly negative only through `t - 2 - P`
    by_cases cs2 : P ≤ t - 2
    · have : 0 ≤ c * exp (-J*P) * (t - 2 - P) := mul_nonneg (by positivity) (by linarith)
      linarith
    · -- nearly everybody reveals
      push Not at cs2
      have a2 : m * (1-κ)/J * log t ≤ m * (t/4) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ J0]
        have : (1-κ) * log t ≤ J/4*t := by nlinarith
        nlinarith
      have e1 : exp (-J*P) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      have c1 : c ≤ m^2 := by
        rw [hc]; refine mul_le_of_le_one_right (by positivity) ?_
        rw [Real.exp_le_one_iff]; have : 0 ≤ (κ/2) * ((l/(l-m))/κ)^2 := by positivity
        linarith
      have b1 : c * exp (-J*P) ≤ m^2 := by
        calc _ ≤ c * 1 := by gcongr
          _ ≤ _ := by linarith
      have b2 : 0 ≤ c * exp (-J*P) := by positivity
      have b3 : -(2*m^2) ≤ c * exp (-J*P) * (t - 2 - P) := by nlinarith
      have b4 : m^2 ≤ m := by nlinarith
      nlinarith
  · -- few revealers: a wrong cascade costs a power of `t`
    push Not at cs
    have e1 : (t:ℝ)^(κ-1) ≤ exp (-J*P) := by
      rw [Real.rpow_def_of_pos t0, Real.exp_le_exp]; nlinarith
    have P4 : P ≤ t/4 := by
      have : J*P ≤ J*(t/4) := by nlinarith
      exact le_of_mul_le_mul_left this J0
    have b1 : (t:ℝ)/2 ≤ t - 2 - P := by linarith
    have b2 : c/2 * (t:ℝ)^κ ≤ c * exp (-J*P) * (t-2-P) := by
      calc c/2 * (t:ℝ)^κ = c * (t:ℝ)^(κ-1) * (t/2) := by
            rw [Real.rpow_sub_one t0.ne']; field_simp
        _ ≤ _ := by gcongr
    have b3 : m * (1-κ)/J * log t ≤ c/2 * (t:ℝ)^κ := by
      have : m * (1-κ)/J * log t ≤ m/J * log t := by
        refine mul_le_mul_of_nonneg_right ?_ lt0
        exact div_le_div_of_nonneg_right (by nlinarith) J0.le
      refine this.trans ?_
      calc m/J * log t ≤ m/J * ((c / 2 * (J/m)) * (t:ℝ)^κ) := by gcongr
        _ = _ := by field_simp
    nlinarith

end lower

/-! ### The constants -/

lemma kappa_facts {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 < 1 + ((a/b - 1) / log (a/b)) * (log ((a/b - 1) / log (a/b)) - 1) ∧
    1 + ((a/b - 1) / log (a/b)) * (log ((a/b - 1) / log (a/b)) - 1)
      ≤ 1 + a/b - 2*√(a/b) := by
  set r := a/b with hr
  have r1 : 1 < r := by rw [hr, lt_div_iff₀ hb]; linarith
  have r0 : 0 < r := by linarith
  have L0 : 0 < log r := Real.log_pos r1
  have L1 : log r < r - 1 := Real.log_lt_sub_one_of_pos r0 r1.ne'
  set y := (r-1)/log r with hy
  have y1 : 1 < y := by rw [hy, lt_div_iff₀ L0]; linarith
  have y0 : 0 < y := by linarith
  have ylr : y * log r = r - 1 := by rw [hy]; field_simp
  constructor
  · have := Real.log_lt_sub_one_of_pos (inv_pos.2 y0) (by
      intro h; rw [inv_eq_one] at h; linarith)
    rw [Real.log_inv] at this
    have h2 := mul_lt_mul_of_pos_left this y0
    have h3 : y * (y⁻¹ - 1) = 1 - y := by field_simp
    rw [h3] at h2; nlinarith
  · have yr : y ≤ r := by
      rw [hy, div_le_iff₀ L0]
      have := Real.log_le_sub_one_of_pos (inv_pos.2 r0)
      rw [Real.log_inv] at this
      have h2 := mul_le_mul_of_nonneg_left this r0.le
      have h3 : r * (r⁻¹ - 1) = 1 - r := by field_simp
      rw [h3] at h2; linarith
    set s := log y / log r with hs
    have s1 : s ≤ 1 := by rw [hs, div_le_one L0]; exact Real.log_le_log y0 yr
    have s0 : 0 ≤ s := div_nonneg (Real.log_pos y1).le L0.le
    have b := rpow_one_add_le_one_add_mul_self (s := r-1) (p := 1-s) (by linarith)
      (by linarith) (by linarith)
    have e : (1 + (r-1))^(1-s) = r/y := by
      rw [add_sub_cancel, Real.rpow_sub r0, Real.rpow_one, Real.rpow_def_of_pos r0]
      rw [hs, mul_div_cancel₀ _ L0.ne', Real.exp_log y0]
    have e2 : s*(r-1) = y*log y := by rw [hs, ← ylr]; field_simp
    rw [e] at b
    have ag : 2*√r ≤ r/y + y := by
      have x1 := Real.sq_sqrt r0.le
      have : 0 ≤ (√r - y)^2/y := by positivity
      have h3 : (√r - y)^2/y = r/y + y - 2*√r := by
        field_simp; nlinarith
      linarith
    nlinarith

/-! ### The theorem -/

lemma params {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 < b/(a+b) ∧ b/(a+b) < a/(a+b) ∧ a/(a+b) + b/(a+b) = 1 ∧
    log ((a+b) / (2 * √(a*b))) = rate (a/(a+b)) (b/(a+b)) := by
  have ha : 0 < a := hb.trans hab
  have s : 0 < a+b := by linarith
  refine ⟨by positivity, by gcongr, by field_simp, ?_⟩
  have : √(a/(a+b) * (b/(a+b))) = √(a*b)/(a+b) := by
    rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self s.le]
  rw [rate, this, ← Real.log_inv]
  congr 1
  have : 0 < √(a*b) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem constant_bounds {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 < cStar a b ∧ cStar a b < kappaStar a b := by
  obtain ⟨hm, hl, h1, hI⟩ := params hb hab
  have ha : 0 < a := hb.trans hab
  have I0 := rate_pos hm hl h1
  obtain ⟨k0, k1⟩ := kappa_facts hb hab
  unfold cStar kappaStar
  rw [hI]
  refine ⟨div_pos hm I0, ?_⟩
  rw [div_lt_div_iff₀ I0 k0, one_mul]
  have s0 : 0 < √(a/(a+b)*(b/(a+b))) := Real.sqrt_pos.2 (by positivity)
  have h2 := sqrt_lt hm hl h1
  have h3 := Real.log_lt_sub_one_of_pos (show 0 < 2*√(a/(a+b)*(b/(a+b))) by positivity) h2.ne
  have h4 : 1 - 2*√(a/(a+b)*(b/(a+b))) < rate (a/(a+b)) (b/(a+b)) := by unfold rate; linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left k1 hm.le) (lt_of_le_of_lt (le_of_eq ?_) h4)
  have e1 : √(a/(a+b)*(b/(a+b))) = b/(a+b) * √(a/b) := by
    rw [show a/(a+b)*(b/(a+b)) = (b/(a+b))^2 * (a/b) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]
  rw [e1]; field_simp; ring

/-- Upper bound for the policy, in the form used below. -/
lemma policy_upper {a b : ℝ} (hb : 0 < b) (hab : b < a) (t : ℕ) (ht : 1 ≤ t) :
    errors (a/(a+b)) (b/(a+b)) (policy a b t) t ≤ cStar a b * log t + 2 := by
  obtain ⟨hm, hl, h1, hI⟩ := params hb hab
  have I0 := rate_pos hm hl h1
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have lt0 : 0 ≤ log (t:ℝ) := Real.log_natCast_nonneg t
  have up := errors_upper hm hl h1 ⌈log t / log ((a+b) / (2 * √(a*b)))⌉₊ t
  refine le_trans (le_of_eq rfl) (up.trans ?_)
  unfold cStar
  rw [hI]
  set l := a/(a+b); set m := b/(a+b); set I := rate l m with hIdef
  set k := ⌈log (t:ℝ) / I⌉₊ with hk
  have k1 : log t / I ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) < log t / I + 1 := Nat.ceil_lt_add_one (by positivity)
  have s0 : 0 < √(l*m) := Real.sqrt_pos.2 (mul_pos (hm.trans hl) hm)
  have e : (2*√(l*m))^k = exp (-(I*k)) := by
    have : 2*√(l*m) = exp (-I) := by rw [hIdef, rate, neg_neg, Real.exp_log (by positivity)]
    rw [this, ← Real.exp_nat_mul]; congr 1; ring
  have e2 : (t:ℝ) * (2*√(l*m))^k ≤ 1 := by
    rw [e]
    have : exp (-(I*k)) ≤ (t:ℝ)⁻¹ := by
      have ht' : (t:ℝ)⁻¹ = exp (-log t) := by rw [Real.exp_neg, Real.exp_log t0]
      rw [ht', Real.exp_le_exp]
      rw [div_le_iff₀ I0] at k1; linarith
    calc (t:ℝ) * exp (-(I*k)) ≤ t * (t:ℝ)⁻¹ := by gcongr
      _ = 1 := by field_simp
  have m1 : m < 1 := by linarith
  have : m * k ≤ m / I * log t + 1 := by
    have := mul_le_mul_of_nonneg_left k2.le hm.le
    have h3 : m * (log t / I + 1) = m / I * log t + m := by ring
    linarith
  linarith

lemma log_tendsto : Tendsto (fun t : ℕ => log (t:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma ratio_tendsto (A B C : ℝ) (hB : B ≠ 0) :
    Tendsto (fun κ : ℝ => A*(1-κ)/(B + C*κ)) (𝓝[>] 0) (𝓝 (A/B)) := by
  have c1 : Continuous (fun κ : ℝ => A*(1-κ)) := by fun_prop
  have c2 : Continuous (fun κ : ℝ => B + C*κ) := by fun_prop
  have h0 : (fun κ : ℝ => B + C*κ) 0 ≠ 0 := by simpa using hB
  have : ContinuousAt (fun κ : ℝ => A*(1-κ)/(B + C*κ)) 0 :=
    c1.continuousAt.div c2.continuousAt h0
  have h := this.tendsto
  simp only [sub_zero, mul_one, mul_zero, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Uniform lower bound in ratio form. -/
lemma lower_ratio {a b : ℝ} (hb : 0 < b) (hab : b < a) {d : ℝ} (hd : d < cStar a b) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      d * log t ≤ errors (a/(a+b)) (b/(a+b)) p t := by
  obtain ⟨hm, hl, h1, hI⟩ := params hb hab
  unfold cStar at hd
  rw [hI] at hd
  set l := a/(a+b); set m := b/(a+b)
  have I0 := rate_pos hm hl h1
  have s0 : 0 < √(l*m) := Real.sqrt_pos.2 (mul_pos (hm.trans hl) hm)
  obtain ⟨d', hd1, hd2⟩ := exists_between hd
  have c1 : Tendsto (fun κ : ℝ => m*(1-κ)/(rate l m + CC l m*κ)) (𝓝[>] 0) (𝓝 (m/rate l m)) := by
    exact ratio_tendsto m (rate l m) (CC l m) I0.ne'
  have c2 : Tendsto (fun κ : ℝ => κ*(log (l/m))^2/2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun κ : ℝ => κ*(log (l/m))^2/2) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have c3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨κ, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((c1.eventually (lt_mem_nhds hd2)).and
    (c2.eventually (gt_mem_nhds s0))).and c3 |>.and self_mem_nhdsWithin).exists
  have k4 : 0 < κ := k4
  filter_upwards [lower_eventually hm hl h1 k4 k2.le k3,
    log_tendsto.eventually_ge_atTop (2*m/(d'-d)), eventually_ge_atTop 1] with t ht hlog h1t p hp
  refine le_trans ?_ (ht p hp)
  have lt0 : 0 ≤ log (t:ℝ) := Real.log_natCast_nonneg t
  rw [div_le_iff₀ (by linarith)] at hlog
  nlinarith

/-- **Theorem.** Let `a > b > 0`. The smallest expected number of errors among the first `t`
players satisfies `NE_t(a,b) = (1+o(1)) c log t` with
`c = (b/(a+b)) / log((a+b)/(2√(ab)))`, and `0 < c < κ⋆`. The policy in which the first
`⌈log t / log((a+b)/(2√(ab)))⌉` players reveal and nobody else does reaches the same limit. -/
theorem expected_errors {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Tendsto (fun t : ℕ => NE a b t / log t) atTop (𝓝 (cStar a b)) ∧
    0 < cStar a b ∧ cStar a b < kappaStar a b ∧
    (∀ t n, 0 ≤ policy a b t n ∧ policy a b t n ≤ 1) ∧
    Tendsto (fun t : ℕ => errors (a/(a+b)) (b/(a+b)) (policy a b t) t / log t) atTop
      (𝓝 (cStar a b)) := by
  obtain ⟨hm, hl, h1, hI⟩ := params hb hab
  have pol : ∀ t n, 0 ≤ policy a b t n ∧ policy a b t n ≤ 1 := by
    intro t n; unfold policy; split_ifs <;> norm_num
  have ne_le : ∀ t, NE a b t ≤ errors (a/(a+b)) (b/(a+b)) (policy a b t) t := by
    intro t
    have bdd : BddBelow (Set.range fun p : ℕ → Set.Icc (0:ℝ) 1 =>
        errors (a/(a+b)) (b/(a+b)) (fun n => (p n : ℝ)) t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact Finset.sum_nonneg fun n _ => errAt_nonneg hm hl (fun n => (p n).2) n
    exact ciInf_le bdd (fun n => ⟨policy a b t n, pol t n⟩)
  have lowNE : ∀ d < cStar a b, ∀ᶠ t : ℕ in atTop, d ≤ NE a b t / log t := by
    intro d hd
    filter_upwards [lower_ratio hb hab hd, log_tendsto.eventually_gt_atTop 0] with t ht hlog
    rw [le_div_iff₀ hlog]
    have : Nonempty (ℕ → Set.Icc (0:ℝ) 1) := ⟨fun _ => ⟨0, by simp⟩⟩
    exact le_ciInf fun p => ht _ fun n => (p n).2
  have upP : ∀ d > cStar a b, ∀ᶠ t : ℕ in atTop,
      errors (a/(a+b)) (b/(a+b)) (policy a b t) t / log t < d := by
    intro d hd
    filter_upwards [log_tendsto.eventually_gt_atTop (2/(d - cStar a b)),
      log_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1] with t h h0 ht
    rw [div_lt_iff₀ h0]
    refine lt_of_le_of_lt (policy_upper hb hab t ht) ?_
    rw [div_lt_iff₀ (by linarith)] at h
    nlinarith
  obtain ⟨c0, c1⟩ := constant_bounds hb hab
  refine ⟨?_, c0, c1, pol, ?_⟩
  · refine tendsto_order.2 ⟨fun d hd => ?_, fun d hd => ?_⟩
    · obtain ⟨d', h1', h2'⟩ := exists_between hd
      filter_upwards [lowNE d' h2'] with t ht; linarith
    · filter_upwards [upP d hd, log_tendsto.eventually_gt_atTop 0] with t ht h0
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (ne_le t) h0.le) ht
  · refine tendsto_order.2 ⟨fun d hd => ?_, fun d hd => upP d hd⟩
    obtain ⟨d', h1', h2'⟩ := exists_between hd
    filter_upwards [lowNE d' h2', log_tendsto.eventually_gt_atTop 0] with t ht h0
    exact lt_of_lt_of_le h1' (ht.trans (div_le_div_of_nonneg_right (ne_le t) h0.le))

end CascadeErrors

#print axioms CascadeErrors.expected_errors
