import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries

/-!
Beker and Chattopadhyay, Journal of Economic Theory 145 (2010), footnote 14:
"we believe that on V0 an agent might have consumption that is arbitrarily close to zero
infinitely often or even zero eventually as in Theorem 1(ii)."

An explicit IDC equilibrium: two states (fair coin, both beliefs correct), a riskless real bond,
`u₁ = u₂ = log`, `β₁ = β₂ = β`, both endowments uniformly positive.
`V0` is the whole space and the consumption of agent 2 tends to zero almost surely.
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace BC

abbrev Ω := ℕ → Bool

/-- A process is adapted when its value at date `t` depends only on the first `t` states. -/
def Adapted (f : Ω → ℕ → ℝ) : Prop :=
  ∀ t ω ω', (∀ s < t, ω s = ω' s) → f ω t = f ω' t

/-- The objective probability, also the belief of both agents: independent fair coins. -/
noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

noncomputable def P : Measure Ω := Measure.infinitePi fun _ : ℕ => coin

instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The history `ω` with the state of the next date (index `t`) replaced by `b`. -/
def next (ω : Ω) (t : ℕ) (b : Bool) : Ω := Function.update ω t b

/-- One period ahead conditional expectation, at date `t`, of a date `t+1` variable. -/
noncomputable def condE (f : Ω → ℝ) (ω : Ω) (t : ℕ) : ℝ :=
  (f (next ω t true) + f (next ω t false)) / 2

noncomputable def condVar (f : Ω → ℝ) (ω : Ω) (t : ℕ) : ℝ :=
  condE (fun w => (f w - condE f ω t) ^ 2) ω t

/-- Value of the portfolio carried into date `t`; `θ_{-1} = 0`. -/
def prev (θ : Ω → ℕ → ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | t + 1 => θ ω t

/-- The IDC budget set of an agent with endowment `z`, at bond prices `q`, riskless return `1`. -/
structure Budget (q z c θ : Ω → ℕ → ℝ) : Prop where
  c_adapted : Adapted c
  c_nonneg : ∀ ω t, 0 ≤ c ω t
  c_bounded : ∃ B, ∀ ω t, c ω t ≤ B
  θ_adapted : Adapted θ
  debt_bounded : ∃ B, ∀ ω t, |q ω t * θ ω t| ≤ B
  constraint : ∀ ω t, c ω t + q ω t * θ ω t ≤ z ω t + prev θ ω t

/-- Discounted expected logarithmic utility up to date `T`. -/
noncomputable def U (β : ℝ) (c : Ω → ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), β ^ t * ∫ ω, Real.log (c ω t) ∂P

/-! ### Expectations of variables that depend on finitely many states -/

noncomputable def Ex : ℕ → (Ω → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n + 1, f => Ex n fun ω => (f (next ω n true) + f (next ω n false)) / 2

def Dep (n : ℕ) (f : Ω → ℝ) : Prop := ∀ ω ω', (∀ s < n, ω s = ω' s) → f ω = f ω'

lemma dep_next {n : ℕ} {f : Ω → ℝ} (hf : Dep (n + 1) f) (b : Bool) :
    Dep n fun ω => f (next ω n b) := by
  intro ω ω' h
  apply hf
  intro s hs
  unfold next
  by_cases e : s = n
  · subst e; simp
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    exact h s (by omega)

lemma dep_avg {n : ℕ} {f : Ω → ℝ} (hf : Dep (n + 1) f) :
    Dep n fun ω => (f (next ω n true) + f (next ω n false)) / 2 := by
  intro ω ω' h
  have h1 := dep_next hf true ω ω' h
  have h2 := dep_next hf false ω ω' h
  simp only at h1 h2 ⊢
  rw [h1, h2]

lemma Ex_mono : ∀ n (f g : Ω → ℝ), (∀ ω, f ω ≤ g ω) → Ex n f ≤ Ex n g := by
  intro n
  induction n with
  | zero => intro f g h; exact h _
  | succ n ih =>
    intro f g h
    apply ih
    intro ω
    have := h (next ω n true)
    have := h (next ω n false)
    linarith

lemma Ex_const : ∀ n (c : ℝ), Ex n (fun _ => c) = c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have : (fun _ : Ω => (c + c) / 2) = fun _ => c := by funext _; ring
    simp only [Ex]; rw [this, ih]

lemma Ex_add : ∀ n (f g : Ω → ℝ), Ex n (fun ω => f ω + g ω) = Ex n f + Ex n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    simp only [Ex]
    rw [← ih]
    congr 1; funext ω; ring

lemma Ex_smul : ∀ n (a : ℝ) (f : Ω → ℝ), Ex n (fun ω => a * f ω) = a * Ex n f := by
  intro n
  induction n with
  | zero => intro a f; rfl
  | succ n ih =>
    intro a f
    simp only [Ex]
    rw [← ih]
    congr 1; funext ω; ring

lemma Ex_succ_of_dep {n : ℕ} {f : Ω → ℝ} (hf : Dep n f) : Ex (n + 1) f = Ex n f := by
  simp only [Ex]
  congr 1; funext ω
  have h : ∀ b, f (next ω n b) = f ω := by
    intro b
    apply hf
    intro s hs
    unfold next
    rw [Function.update_of_ne (by omega)]
  rw [h, h]; ring

/-! ### The link with the product measure -/

def ext (n : ℕ) (x : Fin n → Bool) : Ω := fun s => if h : s < n then x ⟨s, h⟩ else false

def res (n : ℕ) (ω : Ω) : Fin n → Bool := fun i => ω i

lemma dep_factor {n : ℕ} {f : Ω → ℝ} (hf : Dep n f) : f = fun ω => f (ext n (res n ω)) := by
  funext ω
  apply hf
  intro s hs
  simp [ext, res, hs]

lemma meas_res (n : ℕ) : Measurable (res n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma map_res (n : ℕ) : P.map (res n) = Measure.pi fun _ : Fin n => coin := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (meas_res n) (MeasurableSet.univ_pi hs)]
  have h : res n ⁻¹' (Set.univ.pi s) =
      Set.pi (range n) (fun i => if h : i < n then s ⟨i, h⟩ else Set.univ) := by
    ext ω
    rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_pi]
    simp only [coe_range, Set.mem_Iio, res]
    constructor
    · intro H i hi; rw [dif_pos hi]; exact H ⟨i, hi⟩
    · intro H i; have := H i i.2; rwa [dif_pos i.2] at this
  rw [h, P, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [dif_pos i.2]
  · intro i hi
    rw [dif_pos (mem_range.1 hi)]
    exact hs _

lemma integral_dep_pi {n : ℕ} {f : Ω → ℝ} (hf : Dep n f) :
    ∫ ω, f ω ∂P = ∫ x, f (ext n x) ∂(Measure.pi fun _ : Fin n => coin) := by
  conv_lhs => rw [dep_factor hf]
  rw [← map_res n, integral_map (meas_res n).aemeasurable]
  exact (measurable_of_finite _).aestronglyMeasurable

lemma coin_singleton (b : Bool) : coin.real {b} = 1 / 2 := by
  unfold coin Measure.real
  cases b <;> simp

lemma integral_pi_coin (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂(Measure.pi fun _ : Fin n => coin) = (∑ x, g x) * (1 / 2) ^ n := by
  rw [integral_fintype .of_finite, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have : (Measure.pi fun _ : Fin n => coin).real {x} = (1 / 2) ^ n := by
    unfold Measure.real
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    have : ∀ i, (coin {x i}).toReal = 1 / 2 := fun i => coin_singleton (x i)
    rw [prod_congr rfl fun i _ => this i]
    simp
  rw [this, smul_eq_mul, mul_comm]

lemma ext_snoc (n : ℕ) (x : Fin n → Bool) (b : Bool) :
    ext (n + 1) (Fin.snoc x b) = next (ext n x) n b := by
  funext s
  unfold next
  by_cases e : s = n
  · subst e
    rw [Function.update_self]
    unfold ext
    rw [dif_pos (Nat.lt_succ_self _)]
    exact Fin.snoc_last (α := fun _ => Bool) b x
  · rw [Function.update_of_ne e]
    unfold ext
    by_cases h : s < n
    · rw [dif_pos h, dif_pos (Nat.lt_succ_of_lt h)]
      exact Fin.snoc_castSucc (α := fun _ => Bool) b x ⟨s, h⟩
    · rw [dif_neg h, dif_neg (by omega)]

lemma sum_eq_Ex : ∀ n (f : Ω → ℝ), Dep n f →
    (∑ x : Fin n → Bool, f (ext n x)) * (1 / 2) ^ n = Ex n f := by
  intro n
  induction n with
  | zero =>
    intro f _
    have h0 : ∀ x : Fin 0 → Bool, ext 0 x = fun _ => false := by
      intro x; funext s; simp [ext]
    simp [Ex, h0]
  | succ n ih =>
    intro f hf
    simp only [Ex]
    rw [← ih _ (dep_avg hf)]
    have h : (∑ x : Fin (n + 1) → Bool, f (ext (n + 1) x))
        = ∑ x : Fin n → Bool, (f (next (ext n x) n true) + f (next (ext n x) n false)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← ext_snoc, ← ext_snoc]
      rfl
    rw [h, ← sum_div, pow_succ]
    ring

lemma integral_dep {n : ℕ} {f : Ω → ℝ} (hf : Dep n f) : ∫ ω, f ω ∂P = Ex n f := by
  rw [integral_dep_pi hf, integral_pi_coin, sum_eq_Ex n f hf]

/-! ### The economy -/

section
variable (β : ℝ)

noncomputable def a : ℝ := (1 - β) / 4

noncomputable def η (t : ℕ) : ℝ := a β / Real.sqrt (t + 1)

def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The ratio of the consumption of agent 2 to that of agent 1. -/
noncomputable def R (ω : Ω) : ℕ → ℝ
  | 0 => 1
  | t + 1 => R ω t * (1 + sg (ω t) * η β t)

noncomputable def c1 (ω : Ω) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 => 1 / ((1 + R β ω t) * (1 + sg (ω t) * η β t))

noncomputable def c2 (ω : Ω) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 => R β ω t / (1 + R β ω t)

noncomputable def q (ω : Ω) (t : ℕ) : ℝ := β * c2 β ω t * (1 + R β ω t) / R β ω t

noncomputable def s (x : ℝ) : ℝ := if x < 1 / 2 then 1 else if 2 < x then -1 else 0

noncomputable def θ1 (ω : Ω) (t : ℕ) : ℝ := s (R β ω t) / 10
noncomputable def θ2 (ω : Ω) (t : ℕ) : ℝ := -(s (R β ω t) / 10)

noncomputable def z1 (ω : Ω) (t : ℕ) : ℝ := c1 β ω t + q β ω t * θ1 β ω t - prev (θ1 β) ω t
noncomputable def z2 (ω : Ω) (t : ℕ) : ℝ := c2 β ω t + q β ω t * θ2 β ω t - prev (θ2 β) ω t

variable {β} (h0 : 0 < β) (h1 : β < 1)
include h0 h1

lemma a_pos : 0 < a β := by unfold a; linarith
omit h0 in lemma a_pos' : 0 < a β := by unfold a; linarith
lemma a_le : a β ≤ 1 / 4 := by unfold a; linarith

lemma η_pos (t : ℕ) : 0 < η β t :=
  div_pos (a_pos h0 h1) (Real.sqrt_pos.2 (by positivity))

lemma η_le (t : ℕ) : η β t ≤ a β := by
  unfold η
  refine div_le_self (a_pos h0 h1).le ?_
  rw [Real.one_le_sqrt]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

lemma fac (b : Bool) (t : ℕ) :
    1 - a β ≤ 1 + sg b * η β t ∧ 1 + sg b * η β t ≤ 1 + a β := by
  have h := η_le h0 h1 t
  have h' := η_pos h0 h1 t
  cases b <;> simp [sg] <;> constructor <;> linarith

lemma fac' (b : Bool) (t : ℕ) :
    3 / 4 ≤ 1 + sg b * η β t ∧ 1 + sg b * η β t ≤ 5 / 4 := by
  have := fac h0 h1 b t
  have := a_le h0 h1
  constructor <;> linarith

lemma fac_pos (b : Bool) (t : ℕ) : 0 < 1 + sg b * η β t := by
  have := (fac' h0 h1 b t).1; linarith

lemma R_pos (ω : Ω) (t : ℕ) : 0 < R β ω t := by
  induction t with
  | zero => simp [R]
  | succ t ih => exact mul_pos ih (fac_pos h0 h1 _ _)

lemma R_lower (ω : Ω) (t : ℕ) : (3 / 4 : ℝ) ^ t ≤ R β ω t := by
  induction t with
  | zero => simp [R]
  | succ t ih =>
    rw [pow_succ]
    exact mul_le_mul ih (fac' h0 h1 _ _).1 (by norm_num) (R_pos h0 h1 _ _).le

lemma R_upper (ω : Ω) (t : ℕ) : R β ω t ≤ (5 / 4 : ℝ) ^ t := by
  induction t with
  | zero => simp [R]
  | succ t ih =>
    rw [pow_succ]
    exact mul_le_mul ih (fac' h0 h1 _ _).2 (fac_pos h0 h1 _ _).le (by positivity)

lemma c1_pos (ω : Ω) (t : ℕ) : 0 < c1 β ω t := by
  cases t with
  | zero => norm_num [c1]
  | succ t =>
    have := R_pos h0 h1 ω t
    have := fac_pos h0 h1 (ω t) t
    simp only [c1]; positivity

lemma c2_pos (ω : Ω) (t : ℕ) : 0 < c2 β ω t := by
  cases t with
  | zero => norm_num [c2]
  | succ t =>
    have := R_pos h0 h1 ω t
    simp only [c2]; positivity

lemma ratio (ω : Ω) (t : ℕ) : c2 β ω t = R β ω t * c1 β ω t := by
  cases t with
  | zero => simp [c1, c2, R]
  | succ t =>
    have := R_pos h0 h1 ω t
    have := fac_pos h0 h1 (ω t) t
    have e : 1 + R β ω t ≠ 0 := by positivity
    simp only [c1, c2, R]
    field_simp

/-! ### Adaptedness -/

omit h0 h1 in
lemma R_adapted : Adapted (R β) := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro ω ω' h
    simp only [R]
    rw [ih ω ω' fun s hs => h s (by omega), h t (by omega)]

omit h0 h1 in
lemma c1_adapted : Adapted (c1 β) := by
  intro t ω ω' h
  cases t with
  | zero => rfl
  | succ t =>
    simp only [c1]
    rw [R_adapted t ω ω' fun s hs => h s (by omega), h t (by omega)]

omit h0 h1 in
lemma c2_adapted : Adapted (c2 β) := by
  intro t ω ω' h
  cases t with
  | zero => rfl
  | succ t =>
    simp only [c2]
    rw [R_adapted t ω ω' fun s hs => h s (by omega)]

omit h0 h1 in
lemma R_next (ω : Ω) (t : ℕ) (b : Bool) : R β (next ω t b) t = R β ω t :=
  R_adapted t _ _ fun s hs => by
    unfold next; rw [Function.update_of_ne (by omega)]

omit h0 h1 in
lemma next_self (ω : Ω) (t : ℕ) (b : Bool) : next ω t b t = b := by
  unfold next; rw [Function.update_self]

/-! ### Euler equations -/

lemma euler2 (ω : Ω) (t : ℕ) :
    q β ω t = β * c2 β ω t * condE (fun w => 1 / c2 β w (t + 1)) ω t := by
  have hR := R_pos h0 h1 ω t
  have e : 1 + R β ω t ≠ 0 := by positivity
  simp only [condE, c2, R_next, q]
  field_simp
  ring

lemma euler1 (ω : Ω) (t : ℕ) :
    q β ω t = β * c1 β ω t * condE (fun w => 1 / c1 β w (t + 1)) ω t := by
  have hR := R_pos h0 h1 ω t
  have h : condE (fun w => 1 / c1 β w (t + 1)) ω t = 1 + R β ω t := by
    simp only [condE, c1, R_next, next_self, one_div_one_div, sg]
    simp
    ring
  rw [h]
  unfold q
  rw [ratio h0 h1 ω t]
  field_simp

/-! ### Prices and endowments -/

lemma q_succ (ω : Ω) (t : ℕ) :
    q β ω (t + 1) = β * (1 + R β ω (t + 1)) / ((1 + R β ω t) * (1 + sg (ω t) * η β t)) := by
  have hR := R_pos h0 h1 ω t
  have := fac_pos h0 h1 (ω t) t
  have e : 1 + R β ω t ≠ 0 := by positivity
  unfold q
  simp only [c2, R]
  field_simp

omit h0 h1 in
lemma q_zero (ω : Ω) : q β ω 0 = β := by
  simp [q, c2, R]; ring

lemma q_bounds (ω : Ω) (t : ℕ) :
    β * (1 - a β) / (1 + a β) ≤ q β ω t ∧ q β ω t ≤ (1 + β) / 2 := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  have key : β * (1 + a β) / (1 - a β) ≤ (1 + β) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    unfold a
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h1.le), h0, h1]
  cases t with
  | zero =>
    rw [q_zero]
    constructor
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · linarith
  | succ t =>
    have hR := R_pos h0 h1 ω t
    have hf := fac h0 h1 (ω t) t
    have hfp := fac_pos h0 h1 (ω t) t
    have hRs : R β ω (t + 1) = R β ω t * (1 + sg (ω t) * η β t) := rfl
    have l : (1 - a β) * (1 + R β ω t) ≤ 1 + R β ω (t + 1) := by
      rw [hRs]; nlinarith [mul_le_mul_of_nonneg_left hf.1 hR.le]
    have u : 1 + R β ω (t + 1) ≤ (1 + a β) * (1 + R β ω t) := by
      rw [hRs]; nlinarith [mul_le_mul_of_nonneg_left hf.2 hR.le]
    have hD : 0 < (1 + R β ω t) * (1 + sg (ω t) * η β t) := by positivity
    rw [q_succ h0 h1]
    constructor
    · rw [div_le_div_iff₀ (by linarith) hD]
      have h2 : (1 - a β) * (1 + R β ω t) * (1 + sg (ω t) * η β t)
          ≤ (1 + R β ω (t + 1)) * (1 + a β) :=
        mul_le_mul l hf.2 hfp.le (R_pos h0 h1 ω (t + 1) |> fun h => by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]
    · refine le_trans ?_ key
      rw [div_le_div_iff₀ hD (by linarith)]
      have h2 : (1 + R β ω (t + 1)) * (1 - a β)
          ≤ (1 + a β) * (1 + R β ω t) * (1 + sg (ω t) * η β t) :=
        mul_le_mul u hf.1 (by linarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

lemma q_pos (ω : Ω) (t : ℕ) : 0 < q β ω t := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  refine lt_of_lt_of_le ?_ (q_bounds h0 h1 ω t).1
  exact div_pos (mul_pos h0 (by linarith)) (by linarith)

omit h0 h1 in
lemma s_abs (x : ℝ) : |s x| ≤ 1 := by
  unfold s; split_ifs <;> simp

lemma endow (ω : Ω) (t : ℕ) : (1 - β) / 20 ≤ z1 β ω t ∧ (1 - β) / 20 ≤ z2 β ω t := by
  cases t with
  | zero =>
    have : s 1 = 0 := by norm_num [s]
    constructor <;> simp [z1, z2, θ1, θ2, prev, R, this, c1, c2] <;> linarith
  | succ t =>
    have hR := R_pos h0 h1 ω t
    have hf := fac' h0 h1 (ω t) t
    have hfp := fac_pos h0 h1 (ω t) t
    have hRs : R β ω (t + 1) = R β ω t * (1 + sg (ω t) * η β t) := rfl
    have hl : R β ω t * (3 / 4) ≤ R β ω (t + 1) := by
      rw [hRs]; exact mul_le_mul_of_nonneg_left hf.1 hR.le
    have hu : R β ω (t + 1) ≤ R β ω t * (5 / 4) := by
      rw [hRs]; exact mul_le_mul_of_nonneg_left hf.2 hR.le
    have hq := (q_bounds h0 h1 ω (t + 1)).2
    have hqp := q_pos h0 h1 ω (t + 1)
    have hD : 0 < (1 + R β ω t) * (1 + sg (ω t) * η β t) := by positivity
    have c1low : ∀ M : ℝ, R β ω t ≤ M → 1 / ((1 + M) * (5 / 4)) ≤ c1 β ω (t + 1) := by
      intro M hM
      simp only [c1]
      exact one_div_le_one_div_of_le hD
        (mul_le_mul (by linarith) hf.2 hfp.le (by linarith))
    have c2low : ∀ m : ℝ, 0 ≤ m → m ≤ R β ω t → m / (1 + m) ≤ c2 β ω (t + 1) := by
      intro m hm hmR
      simp only [c2]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have e1 : z1 β ω (t + 1)
        = c1 β ω (t + 1) + (q β ω (t + 1) * s (R β ω (t + 1)) - s (R β ω t)) / 10 := by
      simp only [z1, θ1, prev]; ring
    have e2 : z2 β ω (t + 1)
        = c2 β ω (t + 1) - (q β ω (t + 1) * s (R β ω (t + 1)) - s (R β ω t)) / 10 := by
      simp only [z2, θ2, prev]; ring
    rw [e1, e2]
    have hc1 := c1_pos h0 h1 ω (t + 1)
    have hc2 := c2_pos h0 h1 ω (t + 1)
    by_cases A : R β ω t < 1 / 2
    · have sA : s (R β ω t) = 1 := by unfold s; rw [if_pos A]
      have k1 := c1low (1 / 2) A.le
      norm_num at k1
      have nB : ¬ 2 < R β ω (t + 1) := by push Not; linarith
      by_cases B : R β ω (t + 1) < 1 / 2
      · have sB : s (R β ω (t + 1)) = 1 := by unfold s; rw [if_pos B]
        rw [sA, sB]
        constructor <;> linarith
      · have sB : s (R β ω (t + 1)) = 0 := by unfold s; rw [if_neg B, if_neg nB]
        rw [sA, sB]
        constructor <;> linarith
    · by_cases A' : 2 < R β ω t
      · have sA : s (R β ω t) = -1 := by unfold s; rw [if_neg A, if_pos A']
        have k2 := c2low 2 (by norm_num) A'.le
        norm_num at k2
        have nB : ¬ R β ω (t + 1) < 1 / 2 := by push Not; linarith
        by_cases B : 2 < R β ω (t + 1)
        · have sB : s (R β ω (t + 1)) = -1 := by unfold s; rw [if_neg nB, if_pos B]
          rw [sA, sB]
          constructor <;> linarith
        · have sB : s (R β ω (t + 1)) = 0 := by unfold s; rw [if_neg nB, if_neg B]
          rw [sA, sB]
          constructor <;> linarith
      · have sA : s (R β ω t) = 0 := by unfold s; rw [if_neg A, if_neg A']
        push Not at A A'
        have k1 := c1low 2 A'
        norm_num at k1
        have k2 := c2low (1 / 2) (by norm_num) A
        norm_num at k2
        by_cases B : R β ω (t + 1) < 1 / 2
        · have sB : s (R β ω (t + 1)) = 1 := by unfold s; rw [if_pos B]
          rw [sA, sB]
          constructor <;> linarith
        · by_cases B' : 2 < R β ω (t + 1)
          · have sB : s (R β ω (t + 1)) = -1 := by unfold s; rw [if_neg B, if_pos B']
            rw [sA, sB]
            constructor <;> linarith
          · have sB : s (R β ω (t + 1)) = 0 := by unfold s; rw [if_neg B, if_neg B']
            rw [sA, sB]
            constructor <;> linarith

lemma Z_bounds (ω : Ω) (t : ℕ) :
    4 / 5 ≤ c1 β ω t + c2 β ω t ∧ c1 β ω t + c2 β ω t ≤ 4 / 3 := by
  cases t with
  | zero => norm_num [c1, c2]
  | succ t =>
    have hR := R_pos h0 h1 ω t
    have hf := fac' h0 h1 (ω t) t
    have hfp := fac_pos h0 h1 (ω t) t
    have e : c1 β ω (t + 1) + c2 β ω (t + 1)
        = (1 / (1 + sg (ω t) * η β t) + R β ω t) / (1 + R β ω t) := by
      have : 1 + R β ω t ≠ 0 := by positivity
      simp only [c1, c2]
      field_simp
    have l : 4 / 5 ≤ 1 / (1 + sg (ω t) * η β t) := by
      rw [le_div_iff₀ hfp]; linarith
    have u : 1 / (1 + sg (ω t) * η β t) ≤ 4 / 3 := by
      rw [div_le_iff₀ hfp]; linarith
    rw [e, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith

/-! ### Optimality -/

lemma dep_c1 (t : ℕ) : Dep t fun ω => c1 β ω t := fun ω ω' h => c1_adapted t ω ω' h
lemma dep_c2 (t : ℕ) : Dep t fun ω => c2 β ω t := fun ω ω' h => c2_adapted t ω ω' h

/-- Expected value of the martingale `R`. -/
lemma Ex_R (t : ℕ) : Ex t (fun ω => R β ω t) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Ex]
    rw [← ih]
    congr 1; funext ω
    simp only [R, R_next, next_self, sg, if_true]
    simp; ring

lemma Ex_inv_R (t : ℕ) : Ex t (fun ω => 1 / R β ω t) ≤ (1 / (1 - a β ^ 2)) ^ t := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  have hb : 0 < 1 - a β ^ 2 := by nlinarith
  induction t with
  | zero => simp [Ex, R]
  | succ t ih =>
    have hstep : Ex (t + 1) (fun ω => 1 / R β ω (t + 1))
        ≤ Ex t (fun ω => (1 / (1 - a β ^ 2)) * (1 / R β ω t)) := by
      simp only [Ex]
      apply Ex_mono
      intro ω
      have hR := R_pos h0 h1 ω t
      have hη := η_pos h0 h1 t
      have hη' := η_le h0 h1 t
      have p1 : 0 < 1 + η β t := by linarith
      have p2 : 0 < 1 - η β t := by linarith
      have e : (1 / R β (next ω t true) (t + 1) + 1 / R β (next ω t false) (t + 1)) / 2
          = (1 / (1 - η β t ^ 2)) * (1 / R β ω t) := by
        have p3 : 1 - η β t ^ 2 ≠ 0 := by
          have : 0 < (1 - η β t) * (1 + η β t) := mul_pos p2 p1
          nlinarith
        simp only [R, R_next, next_self, sg, if_true, Bool.false_eq_true, if_false]
        have : 1 + -1 * η β t = 1 - η β t := by ring
        rw [this, one_mul]
        field_simp
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply one_div_le_one_div_of_le hb
      have : η β t ^ 2 ≤ a β ^ 2 := pow_le_pow_left₀ hη.le hη' 2
      linarith
    rw [Ex_smul] at hstep
    rw [pow_succ']
    exact le_trans hstep (mul_le_mul_of_nonneg_left ih (by positivity))

lemma discount : β / (1 - a β ^ 2) < 1 := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  have hb : 0 < 1 - a β ^ 2 := by nlinarith
  rw [div_lt_one hb]
  unfold a
  nlinarith [sq_nonneg (1 - β)]

lemma Ex_inv_c1 (t : ℕ) : Ex t (fun ω => 1 / c1 β ω t) = 2 := by
  cases t with
  | zero => norm_num [Ex, c1]
  | succ t =>
    have h : Ex (t + 1) (fun ω => 1 / c1 β ω (t + 1)) = Ex t (fun ω => 1 + R β ω t) := by
      simp only [Ex]
      congr 1; funext ω
      simp only [c1, R_next, next_self, one_div_one_div, sg]
      simp; ring
    rw [h, Ex_add, Ex_const, Ex_R h0 h1]; norm_num

lemma Ex_inv_c2 (t : ℕ) : Ex t (fun ω => 1 / c2 β ω t) ≤ 2 * (1 / (1 - a β ^ 2)) ^ t := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  have hb : 0 < 1 - a β ^ 2 := by nlinarith
  have hg : 1 ≤ 1 / (1 - a β ^ 2) := by
    rw [le_div_iff₀ hb]; nlinarith
  cases t with
  | zero => norm_num [Ex, c2]
  | succ t =>
    have d : Dep t (fun ω => 1 / c2 β ω (t + 1)) := by
      intro ω ω' h
      simp only [c2]
      rw [R_adapted t ω ω' h]
    have e : (fun ω => 1 / c2 β ω (t + 1)) = fun ω => 1 + 1 / R β ω t := by
      funext ω
      have := R_pos h0 h1 ω t
      simp only [c2]
      rw [one_div_div]
      field_simp
      ring
    rw [Ex_succ_of_dep d, e, Ex_add, Ex_const]
    have h2 := Ex_inv_R h0 h1 t
    have h3 : (1 / (1 - a β ^ 2)) ^ t ≤ (1 / (1 - a β ^ 2)) ^ (t + 1) :=
      pow_le_pow_right₀ hg (Nat.le_succ t)
    have h4 : 1 ≤ (1 / (1 - a β ^ 2)) ^ (t + 1) := one_le_pow₀ hg
    linarith

/-- No budget feasible, strictly positive consumption plan does better than `c`,
for any adapted `c` that satisfies the Euler equation and whose support is `θ`. -/
lemma optimal (z c θ : Ω → ℕ → ℝ)
    (hc : ∀ ω t, 0 < c ω t) (hca : Adapted c) (hθa : Adapted θ)
    (hz : ∀ ω t, z ω t = c ω t + q β ω t * θ ω t - prev θ ω t)
    (heu : ∀ ω t, q β ω t = β * c ω t * condE (fun w => 1 / c w (t + 1)) ω t)
    (hθ : ∀ ω t, |q β ω t * θ ω t| ≤ 1)
    (htv : Tendsto (fun T => β ^ T * Ex T (fun ω => 1 / c ω T)) atTop (𝓝 0))
    (c' θ' : Ω → ℕ → ℝ) (hb : Budget (q β) z c' θ') (hpos : ∀ ω t, 0 < c' ω t) :
    ∀ ε > 0, ∀ᶠ T in atTop, U β c' T ≤ U β c T + ε := by
  intro ε hε
  have hqa : Adapted (q β) := by
    intro t ω ω' h
    unfold q
    rw [c2_adapted t ω ω' h, R_adapted t ω ω' h]
  set D : Ω → ℕ → ℝ := fun ω t => θ' ω t - θ ω t with hD
  have hDa : Adapted D := fun t ω ω' h => by
    simp only [hD]; rw [hb.θ_adapted t ω ω' h, hθa t ω ω' h]
  -- the gain at each date
  have hgain : ∀ ω t, Real.log (c' ω t) - Real.log (c ω t)
      ≤ (prev D ω t - q β ω t * D ω t) / c ω t := by
    intro ω t
    have h := Real.log_le_sub_one_of_pos (div_pos (hpos ω t) (hc ω t))
    rw [Real.log_div (hpos ω t).ne' (hc ω t).ne'] at h
    refine le_trans h ?_
    rw [div_sub_one (hc ω t).ne']
    apply div_le_div_of_nonneg_right _ (hc ω t).le
    have hbc := hb.constraint ω t
    rw [hz ω t] at hbc
    have hp : prev D ω t = prev θ' ω t - prev θ ω t := by
      cases t <;> simp [prev, hD]
    have hm : q β ω t * D ω t = q β ω t * θ' ω t - q β ω t * θ ω t := by
      simp only [hD]; ring
    linarith
  -- telescoping
  have htel : ∀ T, ∑ t ∈ range (T + 1),
      β ^ t * Ex t (fun ω => (prev D ω t - q β ω t * D ω t) / c ω t)
      = -(β ^ T * Ex T (fun ω => q β ω T * D ω T / c ω T)) := by
    intro T
    induction T with
    | zero =>
      rw [sum_range_one]
      simp only [Ex, prev]
      ring
    | succ T ih =>
      rw [sum_range_succ, ih]
      have key : β * Ex (T + 1) (fun ω => D ω T / c ω (T + 1))
          = Ex T (fun ω => q β ω T * D ω T / c ω T) := by
        simp only [Ex]
        rw [← Ex_smul]
        congr 1; funext ω
        have hDn : ∀ b, D (next ω T b) T = D ω T := fun b =>
          hDa T _ _ fun s hs => by unfold next; rw [Function.update_of_ne (by omega)]
        have he := heu ω T
        have hcT := (hc ω T).ne'
        rw [hDn, hDn, he]
        simp only [condE]
        field_simp
      have split : Ex (T + 1) (fun ω => (prev D ω (T + 1) - q β ω (T + 1) * D ω (T + 1)) / c ω (T + 1))
          = Ex (T + 1) (fun ω => D ω T / c ω (T + 1))
            - Ex (T + 1) (fun ω => q β ω (T + 1) * D ω (T + 1) / c ω (T + 1)) := by
        rw [eq_sub_iff_add_eq, ← Ex_add]
        congr 1; funext ω
        simp only [prev]; ring
      rw [split, ← key, pow_succ]
      ring
  obtain ⟨B, hB⟩ := hb.debt_bounded
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => false) 0)
  have hsmall : ∀ᶠ T in atTop, β ^ T * Ex T (fun ω => 1 / c ω T) * (B + 1) ≤ ε := by
    have h := htv.mul_const (B + 1)
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  filter_upwards [hsmall] with T hT
  have dlog : ∀ (e : Ω → ℕ → ℝ), Adapted e → ∀ t, Dep t fun ω => Real.log (e ω t) :=
    fun e he t ω ω' h => by simp only; rw [he t ω ω' h]
  have hU : U β c' T - U β c T ≤ ∑ t ∈ range (T + 1),
      β ^ t * Ex t (fun ω => (prev D ω t - q β ω t * D ω t) / c ω t) := by
    unfold U
    rw [← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sub, integral_dep (dlog c' hb.c_adapted t), integral_dep (dlog c hca t)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0.le _)
    rw [sub_le_iff_le_add, ← Ex_add]
    apply Ex_mono
    intro ω
    have := hgain ω t
    linarith
  rw [htel] at hU
  have hlast : -Ex T (fun ω => q β ω T * D ω T / c ω T)
      ≤ (B + 1) * Ex T (fun ω => 1 / c ω T) := by
    rw [show -Ex T (fun ω => q β ω T * D ω T / c ω T)
        = Ex T (fun ω => (-1) * (q β ω T * D ω T / c ω T)) by rw [Ex_smul]; ring, ← Ex_smul]
    apply Ex_mono
    intro ω
    rw [mul_one_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hc ω T).le
    have x := (abs_le.1 (hB ω T)).1
    have y := (abs_le.1 (hθ ω T)).2
    have : q β ω T * D ω T = q β ω T * θ' ω T - q β ω T * θ ω T := by
      simp only [hD]; ring
    linarith
  have := mul_le_mul_of_nonneg_left hlast (pow_nonneg h0.le T)
  nlinarith

/-! ### Agent 2 vanishes almost surely -/

/-- `R`, frozen once it has reached `δ` at some date from `N` on. -/
noncomputable def Y (N : ℕ) (δ : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => 1
  | n + 1 => if N ≤ n ∧ δ ≤ Y N δ ω n then Y N δ ω n else Y N δ ω n * (1 + sg (ω n) * η β n)

omit h0 h1 in
lemma Y_adapted (N : ℕ) (δ : ℝ) : Adapted (Y (β := β) N δ) := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro ω ω' h
    simp only [Y]
    rw [ih ω ω' fun s hs => h s (by omega), h t (by omega)]

lemma Y_pos (N : ℕ) (δ : ℝ) (ω : Ω) (t : ℕ) : 0 < Y (β := β) N δ ω t := by
  induction t with
  | zero => simp [Y]
  | succ t ih =>
    simp only [Y]
    split_ifs
    · exact ih
    · exact mul_pos ih (fac_pos h0 h1 _ _)

omit h0 h1 in
lemma Y_spec (N : ℕ) (δ : ℝ) (ω : Ω) (n : ℕ) :
    ((∃ j, N ≤ j ∧ j ≤ n ∧ δ ≤ R β ω j) → δ ≤ Y (β := β) N δ ω n) ∧
    ((∀ j, N ≤ j → j ≤ n → R β ω j < δ) → Y (β := β) N δ ω n = R β ω n) := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨j, _, hj, h⟩
      obtain rfl : j = 0 := by omega
      exact h
    · intro _; rfl
  | succ n ih =>
    by_cases E : ∃ j, N ≤ j ∧ j ≤ n ∧ δ ≤ R β ω j
    · have hY := ih.1 E
      have hN : N ≤ n := by
        obtain ⟨j, a1, a2, _⟩ := E; omega
      have e : Y (β := β) N δ ω (n + 1) = Y (β := β) N δ ω n := by
        simp only [Y, if_pos (And.intro hN hY)]
      constructor
      · intro _; rw [e]; exact hY
      · intro H
        obtain ⟨j, a1, a2, a3⟩ := E
        exact absurd a3 (not_le.2 (H j a1 (by omega)))
    · have H : ∀ j, N ≤ j → j ≤ n → R β ω j < δ := by
        intro j a1 a2
        by_contra c
        exact E ⟨j, a1, a2, not_lt.1 c⟩
      have hY := ih.2 H
      have nf : ¬ (N ≤ n ∧ δ ≤ Y (β := β) N δ ω n) := by
        rintro ⟨a1, a2⟩
        rw [hY] at a2
        exact absurd a2 (not_le.2 (H n a1 le_rfl))
      have e : Y (β := β) N δ ω (n + 1) = R β ω (n + 1) := by
        simp only [Y, if_neg nf]
        rw [hY]; rfl
      constructor
      · rintro ⟨j, a1, a2, a3⟩
        rcases Nat.lt_or_ge j (n + 1) with h | h
        · exact absurd ⟨j, a1, by omega, a3⟩ E
        · obtain rfl : j = n + 1 := by omega
          rwa [e]
      · intro _; exact e

omit h0 h1 in
lemma sqrt_avg (x : ℝ) (hx : 0 ≤ x) (h : ℝ) (hh : |h| ≤ 1) :
    (Real.sqrt (x * (1 + h)) + Real.sqrt (x * (1 - h))) / 2 ≤ (1 - h ^ 2 / 8) * Real.sqrt x := by
  obtain ⟨l, u⟩ := abs_le.1 hh
  rw [Real.sqrt_mul hx, Real.sqrt_mul hx]
  have key : (Real.sqrt (1 + h) + Real.sqrt (1 - h)) / 2 ≤ 1 - h ^ 2 / 8 := by
    have p := Real.sq_sqrt (show 0 ≤ 1 + h by linarith)
    have m := Real.sq_sqrt (show 0 ≤ 1 - h by linarith)
    have t := Real.sq_sqrt (show 0 ≤ 1 - h ^ 2 by nlinarith)
    have prod : Real.sqrt (1 + h) * Real.sqrt (1 - h) = Real.sqrt (1 - h ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    have tb : Real.sqrt (1 - h ^ 2) ≤ 1 - h ^ 2 / 2 := by
      rw [Real.sqrt_le_left (by nlinarith)]
      nlinarith [sq_nonneg (h ^ 2)]
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    have sq : (Real.sqrt (1 + h) + Real.sqrt (1 - h)) ^ 2 ≤ (2 * (1 - h ^ 2 / 8)) ^ 2 := by
      rw [add_sq, p, m, mul_assoc, prod]
      nlinarith [sq_nonneg (h ^ 2)]
    have := (sq_le_sq₀ (by positivity) (by nlinarith)).1 sq
    linarith
  have := mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg x)
  linarith

lemma Y_before (N : ℕ) (δ : ℝ) (ω : Ω) : ∀ m ≤ N, Y (β := β) N δ ω m = R β ω m := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro hm
    have nf : ¬ (N ≤ m ∧ δ ≤ Y (β := β) N δ ω m) := by rintro ⟨a1, _⟩; omega
    simp only [Y, R, if_neg nf]
    rw [ih (by omega)]

/-- `√R` and `√Y` are supermartingales, and `E √R_N` is bounded by the product. -/
lemma Ex_sqrtR (N : ℕ) : Ex N (fun ω => Real.sqrt (R β ω N))
    ≤ ∏ t ∈ range N, (1 - η β t ^ 2 / 8) := by
  have hb : ∀ t, |η β t| ≤ 1 := fun t => by
    rw [abs_of_pos (η_pos h0 h1 t)]
    linarith [η_le h0 h1 t, a_le h0 h1]
  have hf : ∀ t, 0 ≤ 1 - η β t ^ 2 / 8 := fun t => by
    have := (sq_le_one_iff_abs_le_one _).2 (hb t)
    linarith
  induction N with
  | zero => simp [Ex, R]
  | succ N ih =>
    have step : Ex (N + 1) (fun ω => Real.sqrt (R β ω (N + 1)))
        ≤ Ex N (fun ω => (1 - η β N ^ 2 / 8) * Real.sqrt (R β ω N)) := by
      simp only [Ex]
      apply Ex_mono
      intro ω
      have := sqrt_avg (R β ω N) (R_pos h0 h1 ω N).le (η β N) (hb N)
      simpa [R, R_next, next_self, sg, ← sub_eq_add_neg] using this
    rw [Ex_smul] at step
    rw [prod_range_succ, mul_comm]
    exact le_trans step (mul_le_mul_of_nonneg_left ih (hf N))

lemma Ex_sqrtY (N : ℕ) (δ : ℝ) (k : ℕ) :
    Ex (N + k) (fun ω => Real.sqrt (Y (β := β) N δ ω (N + k)))
      ≤ Ex N (fun ω => Real.sqrt (R β ω N)) := by
  induction k with
  | zero =>
    apply Ex_mono
    intro ω
    have : Y (β := β) N δ ω N = R β ω N := Y_before h0 h1 N δ ω N le_rfl
    simp only [Nat.add_zero, this, le_refl]
  | succ k ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc]
    simp only [Ex]
    apply Ex_mono
    intro ω
    set n := N + k
    have hY := (Y_pos h0 h1 N δ ω n).le
    have hn : ∀ b, Y (β := β) N δ (next ω n b) n = Y (β := β) N δ ω n := fun b =>
      Y_adapted N δ n _ _ fun s hs => by unfold next; rw [Function.update_of_ne (by omega)]
    simp only [Y, hn, next_self]
    split_ifs with h
    · linarith
    · have hb : |η β n| ≤ 1 := by
        rw [abs_of_pos (η_pos h0 h1 n)]
        linarith [η_le h0 h1 n, a_le h0 h1]
      have := sqrt_avg _ hY (η β n) hb
      have q : 0 ≤ η β n ^ 2 / 8 * Real.sqrt (Y (β := β) N δ ω n) := by positivity
      simp only [sg, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, ← sub_eq_add_neg]
      linarith

lemma prob_window {δ : ℝ} (hδ : 0 < δ) (N k : ℕ) :
    P.real {ω | ∃ j, N ≤ j ∧ j ≤ N + k ∧ δ ≤ R β ω j}
      ≤ (∏ t ∈ range N, (1 - η β t ^ 2 / 8)) / Real.sqrt δ := by
  set n := N + k with hn
  set S := {ω : Ω | ∃ j, N ≤ j ∧ j ≤ n ∧ δ ≤ R β ω j}
  have hdS : ∀ ω ω', (∀ s < n, ω s = ω' s) → (ω ∈ S ↔ ω' ∈ S) := by
    intro ω ω' h
    have : ∀ j ≤ n, R β ω j = R β ω' j := fun j hj =>
      R_adapted j ω ω' fun s hs => h s (by omega)
    constructor <;> rintro ⟨j, a1, a2, a3⟩ <;> refine ⟨j, a1, a2, ?_⟩
    · rwa [← this j a2]
    · rwa [this j a2]
  have hm : MeasurableSet S := by
    have e : S = res n ⁻¹' {x | ext n x ∈ S} := by
      ext ω
      exact hdS _ _ fun s hs => by simp [ext, res, hs]
    rw [e]
    exact meas_res n (Set.toFinite _).measurableSet
  classical
  have hdi : Dep n (S.indicator fun _ => (1 : ℝ)) := by
    intro ω ω' h
    simp only [Set.indicator_apply, hdS ω ω' h]
  have e : P.real S = Ex n (S.indicator fun _ => (1 : ℝ)) := by
    rw [← integral_dep hdi]
    exact (integral_indicator_one hm).symm
  have le : Ex n (S.indicator fun _ => (1 : ℝ))
      ≤ Ex n (fun ω => (1 / Real.sqrt δ) * Real.sqrt (Y (β := β) N δ ω n)) := by
    apply Ex_mono
    intro ω
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, one_div_mul_eq_div, one_le_div hs]
      exact Real.sqrt_le_sqrt ((Y_spec N δ ω n).1 h)
    · rw [Set.indicator_of_notMem h]; positivity
  rw [e]
  refine le_trans le ?_
  rw [Ex_smul, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (le_trans (Ex_sqrtY h0 h1 N δ k) (Ex_sqrtR h0 h1 N))
    (Real.sqrt_nonneg δ)

lemma prod_tendsto : Tendsto (fun N => ∏ t ∈ range N, (1 - η β t ^ 2 / 8)) atTop (𝓝 0) := by
  have ha := a_pos h0 h1
  have hf : ∀ t, 0 ≤ 1 - η β t ^ 2 / 8 := fun t => by
    have : η β t ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (η_pos h0 h1 t).le
        (le_trans (η_le h0 h1 t) (le_trans (a_le h0 h1) (by norm_num : (1:ℝ)/4 ≤ 1))) 2
      simpa using h
    linarith
  have sq : ∀ t : ℕ, η β t ^ 2 = a β ^ 2 * (1 / ((t : ℝ) + 1)) := fun t => by
    unfold η
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have le : ∀ N, ∏ t ∈ range N, (1 - η β t ^ 2 / 8)
      ≤ Real.exp (-(a β ^ 2 / 8 * ∑ t ∈ range N, 1 / ((t : ℝ) + 1))) := by
    intro N
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun t _ => hf t) fun t _ => ?_
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    rw [sq]; ring
  have lim : Tendsto (fun N => Real.exp (-(a β ^ 2 / 8 * ∑ t ∈ range N, 1 / ((t : ℝ) + 1))))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity)
  exact squeeze_zero (fun N => prod_nonneg fun t _ => hf t) le lim

lemma R_tendsto : ∀ᵐ ω ∂P, Tendsto (fun t => R β ω t) atTop (𝓝 0) := by
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ N, ∀ j, N ≤ j → R β ω j < 1 / ((m : ℝ) + 1) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ'
    have hδ : 0 < δ := by positivity
    have bound : ∀ N, P.real (⋂ M, {ω | ∃ j, M ≤ j ∧ δ ≤ R β ω j})
        ≤ (∏ t ∈ range N, (1 - η β t ^ 2 / 8)) / Real.sqrt δ := by
      intro N
      have mono : Monotone fun k => {ω | ∃ j, N ≤ j ∧ j ≤ N + k ∧ δ ≤ R β ω j} := by
        intro k l kl ω
        rintro ⟨j, a1, a2, a3⟩
        exact ⟨j, a1, by omega, a3⟩
      have union : (⋃ k, {ω | ∃ j, N ≤ j ∧ j ≤ N + k ∧ δ ≤ R β ω j})
          = {ω | ∃ j, N ≤ j ∧ δ ≤ R β ω j} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        constructor
        · rintro ⟨_, j, a1, _, a3⟩; exact ⟨j, a1, a3⟩
        · rintro ⟨j, a1, a3⟩; exact ⟨j, j, a1, by omega, a3⟩
      have lim : Tendsto (fun k => P.real {ω | ∃ j, N ≤ j ∧ j ≤ N + k ∧ δ ≤ R β ω j}) atTop
          (𝓝 (P.real {ω | ∃ j, N ≤ j ∧ δ ≤ R β ω j})) := by
        rw [← union]
        exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
          (tendsto_measure_iUnion_atTop mono)
      refine le_trans (measureReal_mono (Set.iInter_subset _ N)) ?_
      exact le_of_tendsto' lim fun k => prob_window h0 h1 hδ N k
    have z : P.real (⋂ M, {ω | ∃ j, M ≤ j ∧ δ ≤ R β ω j}) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have lim := (prod_tendsto h0 h1).div_const (Real.sqrt δ)
      rw [zero_div] at lim
      exact ge_of_tendsto' lim bound
    rw [measureReal_eq_zero_iff] at z
    refine (measure_eq_zero_iff_ae_notMem.1 z).mono fun ω h => ?_
    simp only [Set.mem_iInter, Set.mem_setOf_eq, not_forall, not_exists, not_and, not_le] at h
    exact h
  rw [← ae_all_iff] at key
  refine key.mono fun ω h => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h m
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (R_pos h0 h1 ω n)]
  exact lt_trans (hN n hn) hm

/-! ### The theorem -/

lemma c_lower (ω : Ω) (t : ℕ) :
    (1 / 2 : ℝ) ^ (t + 1) ≤ c1 β ω t ∧ (1 / 2 : ℝ) ^ (t + 1) ≤ c2 β ω t := by
  cases t with
  | zero => norm_num [c1, c2]
  | succ t =>
    have hR := R_pos h0 h1 ω t
    have hu := R_upper h0 h1 ω t
    have hl := R_lower h0 h1 ω t
    have hf := fac' h0 h1 (ω t) t
    have hfp := fac_pos h0 h1 (ω t) t
    have g : (1 : ℝ) ≤ (5 / 4) ^ t := one_le_pow₀ (by norm_num)
    have half : (1 / 2 : ℝ) ^ (t + 2) = (1 / 2) ^ t * (1 / 4) := by rw [pow_add]; norm_num
    constructor
    · simp only [c1]
      have d : (1 + R β ω t) * (1 + sg (ω t) * η β t) ≤ (2 * (5 / 4) ^ t) * (5 / 4) :=
        mul_le_mul (by linarith) hf.2 hfp.le (by positivity)
      refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) d)
      have m : (1 / 2 : ℝ) ^ t * (5 / 4) ^ t ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [half, le_div_iff₀ (by positivity)]
      nlinarith
    · simp only [c2]
      rw [half, le_div_iff₀ (by linarith)]
      have m : (1 / 2 : ℝ) ^ t * (5 / 4) ^ t ≤ (3 / 4) ^ t := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have k : (1 / 2 : ℝ) ^ t * R β ω t ≤ (1 / 2) ^ t * (5 / 4) ^ t :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      have one : (1 / 2 : ℝ) ^ t ≤ (3 / 4) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
      nlinarith

lemma finite_utility (c : Ω → ℕ → ℝ) (hca : Adapted c)
    (hl : ∀ ω t, (1 / 2 : ℝ) ^ (t + 1) ≤ c ω t) (hu : ∀ ω t, c ω t ≤ 4 / 3) :
    Summable fun t => β ^ t * ∫ ω, Real.log (c ω t) ∂P := by
  have s1 : Summable fun t : ℕ => (t : ℝ) * β ^ t := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := β)
      (by rwa [Real.norm_of_nonneg h0.le])
    simpa using this
  have s2 := summable_geometric_of_lt_one h0.le h1
  refine Summable.of_norm_bounded ((s1.mul_right (Real.log 2)).add (s2.mul_right (Real.log 2 + 1)))
    fun t => ?_
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have bnd : ∀ ω, ‖Real.log (c ω t)‖ ≤ (t + 1) * Real.log 2 + 1 := by
    intro ω
    have p : 0 < c ω t := lt_of_lt_of_le (by positivity) (hl ω t)
    have lo := Real.log_le_log (by positivity) (hl ω t)
    rw [Real.log_pow, one_div, Real.log_inv] at lo
    have hi := Real.log_le_sub_one_of_pos p
    have := hu ω t
    push_cast at lo
    rw [Real.norm_eq_abs, abs_le]
    have : 0 ≤ ((t : ℝ) + 1) * Real.log 2 := by positivity
    constructor <;> linarith
  have i := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall bnd)
  rw [probReal_univ, mul_one] at i
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h0.le]
  refine le_trans (mul_le_mul_of_nonneg_left i (pow_nonneg h0.le _)) (le_of_eq ?_)
  ring

end

/-- `c` with portfolio `θ` is an IDC maximiser at prices `q`: budget feasible, finite lifetime
utility, and no budget feasible plan does better. A plan with zero consumption at some date and
history has utility `-∞` (every history has positive probability), so only positive plans are compared
(`Real.log 0 = 0` in Lean is not the utility of zero consumption). -/
def IDCMax (β : ℝ) (q z c θ : Ω → ℕ → ℝ) : Prop :=
  Budget q z c θ ∧ (Summable fun t => β ^ t * ∫ ω, Real.log (c ω t) ∂P) ∧
    ∀ c' θ', Budget q z c' θ' → (∀ ω t, 0 < c' ω t) →
      ∀ ε > 0, ∀ᶠ T in atTop, U β c' T ≤ U β c T + ε

/-- Beker and Chattopadhyay (2010), footnote 14: on `V0` an agent's consumption can tend to zero. -/
theorem footnote14 (β : ℝ) (h0 : 0 < β) (h1 : β < 1) :
    ∃ q z₁ z₂ c₁ c₂ θ₁ θ₂ : Ω → ℕ → ℝ,
      -- bond prices and endowments are processes; endowments are uniformly positive
      Adapted q ∧ Adapted z₁ ∧ Adapted z₂ ∧
      (∀ ω t, (1 - β) / 20 ≤ z₁ ω t ∧ (1 - β) / 20 ≤ z₂ ω t) ∧
      (∀ ω t, 4 / 5 ≤ z₁ ω t + z₂ ω t ∧ z₁ ω t + z₂ ω t ≤ 4 / 3) ∧
      -- market clearing
      (∀ ω t, c₁ ω t + c₂ ω t = z₁ ω t + z₂ ω t) ∧ (∀ ω t, θ₁ ω t + θ₂ ω t = 0) ∧
      (∀ ω t, 0 < c₁ ω t ∧ 0 < c₂ ω t) ∧
      -- both agents maximise on the implicit debt constraint budget set
      IDCMax β q z₁ c₁ θ₁ ∧ IDCMax β q z₂ c₂ θ₂ ∧
      -- markets are effectively incomplete at every date, and every path is in `V0`
      (∀ ω t, 0 < condVar (fun w => ((1 / c₂ w (t + 1)) / (1 / c₁ w (t + 1)))
          / ((1 / c₂ w t) / (1 / c₁ w t))) ω t) ∧
      (∀ ω, Tendsto (fun t => condVar (fun w => ((1 / c₂ w (t + 1)) / (1 / c₁ w (t + 1)))
          / ((1 / c₂ w t) / (1 / c₁ w t))) ω t) atTop (𝓝 0)) ∧
      -- agent 2 vanishes
      (∀ᵐ ω ∂P, Tendsto (fun t => c₂ ω t) atTop (𝓝 0) ∧ Tendsto (fun t => c₁ ω t) atTop (𝓝 1)) := by
  have ha := a_pos h0 h1
  have ha' := a_le h0 h1
  have qa : Adapted (q β) := fun t ω ω' h => by
    unfold q; rw [c2_adapted t ω ω' h, R_adapted t ω ω' h]
  have θ1a : Adapted (θ1 β) := fun t ω ω' h => by unfold θ1; rw [R_adapted t ω ω' h]
  have θ2a : Adapted (θ2 β) := fun t ω ω' h => by unfold θ2; rw [R_adapted t ω ω' h]
  have prev_eq : ∀ θ : Ω → ℕ → ℝ, Adapted θ → ∀ t ω ω', (∀ s < t, ω s = ω' s) →
      prev θ ω t = prev θ ω' t := by
    intro θ hθ t ω ω' h
    cases t with
    | zero => rfl
    | succ t => exact hθ t ω ω' fun s hs => h s (by omega)
  have z1a : Adapted (z1 β) := fun t ω ω' h => by
    unfold z1
    rw [c1_adapted t ω ω' h, qa t ω ω' h, θ1a t ω ω' h, prev_eq _ θ1a t ω ω' h]
  have z2a : Adapted (z2 β) := fun t ω ω' h => by
    unfold z2
    rw [c2_adapted t ω ω' h, qa t ω ω' h, θ2a t ω ω' h, prev_eq _ θ2a t ω ω' h]
  have sum : ∀ ω t, c1 β ω t + c2 β ω t = z1 β ω t + z2 β ω t := by
    intro ω t
    have : prev (θ2 β) ω t = -prev (θ1 β) ω t := by
      cases t <;> simp [prev, θ1, θ2]
    unfold z1 z2
    rw [this]; simp only [θ1, θ2]; ring
  have debt : ∀ (θ : Ω → ℕ → ℝ), (∀ ω t, |θ ω t| ≤ 1 / 10) → ∀ ω t, |q β ω t * θ ω t| ≤ 1 := by
    intro θ hθ ω t
    have qp := q_pos h0 h1 ω t
    have qu := (q_bounds h0 h1 ω t).2
    rw [abs_mul, abs_of_pos qp]
    exact le_trans (mul_le_mul (by linarith : q β ω t ≤ 1) (hθ ω t) (abs_nonneg _) zero_le_one)
      (by norm_num)
  have θ1b : ∀ ω t, |θ1 β ω t| ≤ 1 / 10 := fun ω t => by
    unfold θ1; rw [abs_div]; norm_num; linarith [s_abs (R β ω t)]
  have θ2b : ∀ ω t, |θ2 β ω t| ≤ 1 / 10 := fun ω t => by
    unfold θ2; rw [abs_neg, abs_div]; norm_num; linarith [s_abs (R β ω t)]
  have cu : ∀ ω t, c1 β ω t ≤ 4 / 3 ∧ c2 β ω t ≤ 4 / 3 := fun ω t => by
    have := (Z_bounds h0 h1 ω t).2
    have := c1_pos h0 h1 ω t
    have := c2_pos h0 h1 ω t
    constructor <;> linarith
  have bud1 : Budget (q β) (z1 β) (c1 β) (θ1 β) :=
    ⟨c1_adapted, fun ω t => (c1_pos h0 h1 ω t).le, ⟨4 / 3, fun ω t => (cu ω t).1⟩, θ1a,
      ⟨1, debt _ θ1b⟩, fun ω t => le_of_eq (by unfold z1; ring)⟩
  have bud2 : Budget (q β) (z2 β) (c2 β) (θ2 β) :=
    ⟨c2_adapted, fun ω t => (c2_pos h0 h1 ω t).le, ⟨4 / 3, fun ω t => (cu ω t).2⟩, θ2a,
      ⟨1, debt _ θ2b⟩, fun ω t => le_of_eq (by unfold z2; ring)⟩
  have tv1 : Tendsto (fun T => β ^ T * Ex T (fun ω => 1 / c1 β ω T)) atTop (𝓝 0) := by
    simp only [Ex_inv_c1 h0 h1]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const 2
    rwa [zero_mul] at this
  have tv2 : Tendsto (fun T => β ^ T * Ex T (fun ω => 1 / c2 β ω T)) atTop (𝓝 0) := by
    have hb : 0 < 1 - a β ^ 2 := by nlinarith
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h0 hb).le
      (discount h0 h1)).const_mul 2
    rw [mul_zero] at lim
    refine squeeze_zero (fun T => ?_) (fun T => ?_) lim
    · refine mul_nonneg (pow_nonneg h0.le _) ?_
      have := Ex_mono T (fun _ => 0) (fun ω => 1 / c2 β ω T)
        (fun ω => (one_div_pos.2 (c2_pos h0 h1 ω T)).le)
      rwa [Ex_const] at this
    · refine le_trans (mul_le_mul_of_nonneg_left (Ex_inv_c2 h0 h1 T) (pow_nonneg h0.le _))
        (le_of_eq ?_)
      rw [div_eq_mul_one_div β, mul_pow]; ring
  have max1 : IDCMax β (q β) (z1 β) (c1 β) (θ1 β) :=
    ⟨bud1, finite_utility h0 h1 _ c1_adapted (fun ω t => (c_lower h0 h1 ω t).1)
        (fun ω t => (cu ω t).1),
      fun c' θ' hb hp => optimal h0 h1 (z1 β) (c1 β) (θ1 β) (c1_pos h0 h1) c1_adapted θ1a
        (fun _ _ => rfl) (euler1 h0 h1) (debt _ θ1b) tv1 c' θ' hb hp⟩
  have max2 : IDCMax β (q β) (z2 β) (c2 β) (θ2 β) :=
    ⟨bud2, finite_utility h0 h1 _ c2_adapted (fun ω t => (c_lower h0 h1 ω t).2)
        (fun ω t => (cu ω t).2),
      fun c' θ' hb hp => optimal h0 h1 (z2 β) (c2 β) (θ2 β) (c2_pos h0 h1) c2_adapted θ2a
        (fun _ _ => rfl) (euler2 h0 h1) (debt _ θ2b) tv2 c' θ' hb hp⟩
  have y : ∀ ω t, (1 / c2 β ω t) / (1 / c1 β ω t) = 1 / R β ω t := by
    intro ω t
    have := (c1_pos h0 h1 ω t).ne'
    have := (R_pos h0 h1 ω t).ne'
    rw [ratio h0 h1 ω t]; field_simp
  have var : ∀ ω t, condVar (fun w => ((1 / c2 β w (t + 1)) / (1 / c1 β w (t + 1)))
      / ((1 / c2 β w t) / (1 / c1 β w t))) ω t = (η β t / (1 - η β t ^ 2)) ^ 2 := by
    intro ω t
    have hη := η_pos h0 h1 t
    have hη' := η_le h0 h1 t
    have p1 : 1 + η β t ≠ 0 := by positivity
    have p2 : 1 - η β t ≠ 0 := by
      have : 0 < 1 - η β t := by linarith
      positivity
    have p3 : 1 - η β t ^ 2 ≠ 0 := by
      have e : 1 - η β t ^ 2 = (1 - η β t) * (1 + η β t) := by ring
      rw [e]; exact mul_ne_zero p2 p1
    have r : ∀ b, ((1 / c2 β (next ω t b) (t + 1)) / (1 / c1 β (next ω t b) (t + 1)))
        / ((1 / c2 β (next ω t b) t) / (1 / c1 β (next ω t b) t)) = 1 / (1 + sg b * η β t) := by
      intro b
      have := (R_pos h0 h1 ω t).ne'
      have := (fac_pos h0 h1 b t).ne'
      rw [y, y]
      simp only [R, R_next, next_self]
      field_simp
    have m : 1 + -η β t ≠ 0 := by rwa [← sub_eq_add_neg]
    simp only [condVar, condE, r]
    simp only [sg, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
    rw [← sub_eq_add_neg]
    field_simp
    ring
  have eta0 : Tendsto (fun t => η β t) atTop (𝓝 0) := by
    have s : Tendsto (fun t : ℕ => Real.sqrt ((t : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact s.const_div_atTop (a β)
  refine ⟨q β, z1 β, z2 β, c1 β, c2 β, θ1 β, θ2 β, qa, z1a, z2a, endow h0 h1,
    fun ω t => by rw [← sum ω t]; exact Z_bounds h0 h1 ω t, sum,
    fun ω t => by unfold θ1 θ2; ring,
    fun ω t => ⟨c1_pos h0 h1 ω t, c2_pos h0 h1 ω t⟩, max1, max2, ?_, ?_, ?_⟩
  · intro ω t
    rw [var]
    have hη := η_pos h0 h1 t
    have hη' := η_le h0 h1 t
    have : 0 < 1 - η β t ^ 2 := by nlinarith
    positivity
  · intro ω
    simp only [var]
    have lim := (eta0.div (tendsto_const_nhds.sub (eta0.pow 2))
      (show (1 : ℝ) - 0 ^ 2 ≠ 0 by norm_num)).pow 2
    simpa using lim
  · refine (R_tendsto h0 h1).mono fun ω h => ?_
    have h2 : Tendsto (fun t => c2 β ω t) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have lim := h.div (tendsto_const_nhds.add h) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
      rw [zero_div] at lim
      exact lim
    refine ⟨h2, ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    have l1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add h
    -- `c1 = 1 / ((1 + R) (1 + ξ η))` and both factors tend to one
    have fx : Tendsto (fun t => 1 + sg (ω t) * η β t) atTop (𝓝 1) := by
      have : Tendsto (fun t => sg (ω t) * η β t) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun t => le_of_eq ?_) eta0
        rw [norm_mul, Real.norm_of_nonneg (η_pos h0 h1 t).le]
        have : ‖sg (ω t)‖ = 1 := by cases ω t <;> simp [sg]
        rw [this, one_mul]
      simpa using this.const_add 1
    have lim := (tendsto_const_nhds (x := (1 : ℝ))).div (l1.mul fx)
      (show ((1 : ℝ) + 0) * 1 ≠ 0 by norm_num)
    rw [show (1 : ℝ) / ((1 + 0) * 1) = 1 by norm_num] at lim
    exact lim

end BC

#print axioms BC.footnote14
