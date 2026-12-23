import Mathlib

/-!
# Joint budget bound from a finite probability space

`JointBudgetCore.joint_bound` assumes `0 ≤ m ≤ c` (revenue cap) and `m² / (2TG) ≤ S`
(information bound), and `superadditive_floor` proves neither floor.
Here both are derived from random variables on a finite probability space:

* `insider_bound`  : `mᵢ² ≤ Xᵢ (V - s)`, from the information partitions;
* `revenue_cap`    : `m² (1 - 2ah) ≤ (σ² + hX)(Σ - 2aV)`, from the order flow
  `y = h x + noise`, the state recursion `μ' = φ μ + w` and `V ≤ V'`;
* `flow_power`     : solvency forces `X ≤ 4 (V - s) T²`;
* `joint_floor`    : `F + χR ≤ c (1 - √(2k/G))` and `s + 2k/(1-(F+χR)/c)² ≤ V`.

One period of length `h`. No Gaussian assumption, no linear strategies.
-/

namespace JointBudgetProcess

open Finset

/-! ## Finite probability spaces and conditional expectation -/

section Prob

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

/-- A probability vector on a finite set. -/
structure IsProb (p : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- Expectation. -/
def E (p g : Ω → ℝ) : ℝ := ∑ ω, p ω * g ω

/-- Mass of the atom `{f = a}`. -/
def mass (p : Ω → ℝ) (f : Ω → α) (a : α) : ℝ := ∑ ω, if f ω = a then p ω else 0

/-- Conditional expectation of `g` on the atom `{f = a}`. -/
noncomputable def ce (p : Ω → ℝ) (f : Ω → α) (g : Ω → ℝ) (a : α) : ℝ :=
  (∑ ω, if f ω = a then p ω * g ω else 0) / mass p f a

lemma E_add (p g k : Ω → ℝ) : E p (fun ω => g ω + k ω) = E p g + E p k := by
  simp [E, mul_add, sum_add_distrib]

lemma E_sub (p g k : Ω → ℝ) : E p (fun ω => g ω - k ω) = E p g - E p k := by
  simp [E, mul_sub, sum_sub_distrib]

lemma E_const_mul (p g : Ω → ℝ) (c : ℝ) : E p (fun ω => c * g ω) = c * E p g := by
  simp only [E, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma E_nonneg {p g : Ω → ℝ} (hp : IsProb p) (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ E p g :=
  sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω) (hg ω)

/-- Defining property of conditional expectation: the residual is orthogonal to every
function of the information. -/
lemma orth {p : Ω → ℝ} (hp : IsProb p) (f : Ω → α) (g : Ω → ℝ) (k : α → ℝ) :
    E p (fun ω => k (f ω) * (g ω - ce p f g (f ω))) = 0 := by
  have key : ∑ ω, p ω * (k (f ω) * ce p f g (f ω)) = ∑ ω, p ω * (k (f ω) * g ω) := by
    have h1 : ∀ ω, p ω * (k (f ω) * ce p f g (f ω))
        = ∑ ω', if f ω' = f ω then p ω * k (f ω) * (p ω' * g ω') / mass p f (f ω) else 0 := by
      intro ω
      unfold ce
      rw [mul_div_assoc', mul_div_assoc', mul_sum, mul_sum, sum_div]
      refine sum_congr rfl fun ω' _ => ?_
      split <;> ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun ω' _ => ?_
    have h2 : ∀ ω, (if f ω' = f ω then p ω * k (f ω) * (p ω' * g ω') / mass p f (f ω) else 0)
        = (if f ω = f ω' then p ω else 0) * (k (f ω') * (p ω' * g ω') / mass p f (f ω')) := by
      intro ω
      by_cases h : f ω = f ω'
      · simp only [h, ite_true]; ring
      · simp [h, Ne.symm h]
    simp_rw [h2]
    rw [← sum_mul]
    change mass p f (f ω') * _ = _
    by_cases hm : mass p f (f ω') = 0
    · have : p ω' = 0 := by
        have := (sum_eq_zero_iff_of_nonneg (fun ω _ => by
          split
          exacts [hp.nonneg ω, le_rfl])).1 hm ω' (mem_univ _)
        simpa using this
      simp [hm, this]
    · field_simp
  unfold E
  have : ∀ ω, p ω * (k (f ω) * (g ω - ce p f g (f ω)))
      = p ω * (k (f ω) * g ω) - p ω * (k (f ω) * ce p f g (f ω)) := fun ω => by ring
  simp_rw [this]
  rw [sum_sub_distrib, key, sub_self]

/-- Pythagoras for the projection on the information `f`. -/
lemma pythagoras {p : Ω → ℝ} (hp : IsProb p) (f : Ω → α) (g : Ω → ℝ) (k : α → ℝ) :
    E p (fun ω => (g ω - k (f ω)) ^ 2)
      = E p (fun ω => (g ω - ce p f g (f ω)) ^ 2)
        + E p (fun ω => (ce p f g (f ω) - k (f ω)) ^ 2) := by
  have h := orth hp f g (fun a => ce p f g a - k a)
  have e : (fun ω => (g ω - k (f ω)) ^ 2)
      = fun ω => ((g ω - ce p f g (f ω)) ^ 2 + (ce p f g (f ω) - k (f ω)) ^ 2)
          + 2 * ((ce p f g (f ω) - k (f ω)) * (g ω - ce p f g (f ω))) := by
    funext ω; ring
  rw [e, E_add, E_add, E_const_mul, h, mul_zero, add_zero]

/-- Conditional expectation is the best predictor. -/
lemma best_predictor {p : Ω → ℝ} (hp : IsProb p) (f : Ω → α) (g : Ω → ℝ) (k : α → ℝ) :
    E p (fun ω => (g ω - ce p f g (f ω)) ^ 2) ≤ E p (fun ω => (g ω - k (f ω)) ^ 2) := by
  rw [pythagoras hp f g k]
  exact le_add_of_nonneg_right (E_nonneg hp fun _ => sq_nonneg _)

lemma cauchy_schwarz {p : Ω → ℝ} (hp : IsProb p) (g k : Ω → ℝ) :
    (E p (fun ω => g ω * k ω)) ^ 2 ≤ E p (fun ω => g ω ^ 2) * E p (fun ω => k ω ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun ω _ => mul_nonneg (hp.nonneg ω) (sq_nonneg _))
    (fun ω _ => mul_nonneg (hp.nonneg ω) (sq_nonneg _)) (fun ω _ => ?_)
  exact le_of_eq (by ring)

end Prob

/-! ## Product spaces (independent noise) -/

section Product

variable {Ω Z : Type*} [Fintype Ω] [Fintype Z]

/-- Product measure. -/
def prodP (p : Ω → ℝ) (q : Z → ℝ) : Ω × Z → ℝ := fun ω => p ω.1 * q ω.2

lemma isProb_prod {p : Ω → ℝ} {q : Z → ℝ} (hp : IsProb p) (hq : IsProb q) :
    IsProb (prodP p q) := by
  refine ⟨fun ω => mul_nonneg (hp.nonneg _) (hq.nonneg _), ?_⟩
  simp only [prodP, Fintype.sum_prod_type, ← mul_sum, hq.sum_one, mul_one, hp.sum_one]

/-- Expectation of `a + b n + c n²` with independent mean-zero noise `n`. -/
lemma E_prod_noise {p : Ω → ℝ} {q : Z → ℝ} (hp : IsProb p) (hq : IsProb q) (n : Z → ℝ)
    {v : ℝ} (h0 : E q n = 0) (h2 : E q (fun z => n z ^ 2) = v) (A B : Ω → ℝ) (c : ℝ) :
    E (prodP p q) (fun ω => A ω.1 + B ω.1 * n ω.2 + c * n ω.2 ^ 2) = E p A + c * v := by
  unfold E at *
  simp only [prodP, Fintype.sum_prod_type]
  have h : ∀ x, ∑ z, p x * q z * (A x + B x * n z + c * n z ^ 2)
      = p x * A x + p x * (c * v) := by
    intro x
    have e : ∀ z, p x * q z * (A x + B x * n z + c * n z ^ 2)
        = p x * A x * q z + p x * B x * (q z * n z) + p x * c * (q z * n z ^ 2) :=
      fun z => by ring
    simp_rw [e]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hq.sum_one,
      h0, h2]
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, hp.sum_one, one_mul]

/-- Adding an independent mean-zero shock does not change the conditional mean. -/
lemma ce_shock {α : Type*} [DecidableEq α] {p : Ω → ℝ} {q : Z → ℝ} (hq : IsProb q)
    (w : Z → ℝ) (h0 : E q w = 0) (f : Ω → α) (g : Ω → ℝ) (φ : ℝ) (a : α) :
    ce (prodP p q) (fun ω => f ω.1) (fun ω => φ * g ω.1 + w ω.2) a = φ * ce p f g a := by
  have hm : mass (prodP p q) (fun ω => f ω.1) a = mass p f a := by
    simp only [mass, prodP, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    split
    · rw [← mul_sum, hq.sum_one, mul_one]
    · simp
  have hn : (∑ ω : Ω × Z, if f ω.1 = a then prodP p q ω * (φ * g ω.1 + w ω.2) else 0)
      = φ * ∑ x, if f x = a then p x * g x else 0 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = a
    · simp only [h, ite_true, prodP]
      have e : ∀ z, p x * q z * (φ * g x + w z)
          = φ * (p x * g x) * q z + p x * (q z * w z) := fun z => by ring
      unfold E at h0
      simp_rw [e]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq.sum_one, h0]
      ring
    · simp [h]
  unfold ce
  rw [hm, hn, mul_div_assoc]

end Product

/-! ## The one-period economy -/

/-- One period. `Ω` carries the fundamental and everything known before trading;
`Z` is noise trading, `W` the shock to the fundamental, both independent by construction.
`pub` is public information, `res` pooled research, `info i` insider `i`'s information. -/
structure Economy (Ω Z W ι α β γ : Type*) [Fintype Ω] [Fintype Z] [Fintype W] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] where
  p : Ω → ℝ
  q : Z → ℝ
  qw : W → ℝ
  hp : IsProb p
  hq : IsProb q
  hqw : IsProb qw
  μ : Ω → ℝ
  pub : Ω → α
  res : Ω → β
  info : ι → Ω → γ
  /-- each insider knows no more than pooled research -/
  coarse : ι → β → γ
  info_res : ∀ i ω, info i ω = coarse i (res ω)
  /-- each insider knows at least the public information -/
  reveal : ι → γ → α
  pub_info : ∀ i ω, pub ω = reveal i (info i ω)
  /-- order rates -/
  ξ : ι → γ → ℝ
  h : ℝ
  σ2 : ℝ
  Sg : ℝ
  a : ℝ
  φ : ℝ
  n : Z → ℝ
  w : W → ℝ
  h_pos : 0 < h
  σ2_pos : 0 < σ2
  n_mean : E q n = 0
  n_var : E q (fun z => n z ^ 2) = σ2 * h
  w_mean : E qw w = 0
  w_var : E qw (fun z => w z ^ 2) = Sg * h
  φ_sq : φ ^ 2 = 1 - 2 * a * h
  φ_pos : 0 < 1 - 2 * a * h

namespace Economy

variable {Ω Z W ι α β γ : Type*} [Fintype Ω] [Fintype Z] [Fintype W] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] (M : Economy Ω Z W ι α β γ)

def x (i : ι) (ω : Ω) : ℝ := M.ξ i (M.info i ω)
def xsum (ω : Ω) : ℝ := ∑ i, M.x i ω
/-- pricing error -/
noncomputable def err (ω : Ω) : ℝ := M.μ ω - ce M.p M.pub M.μ (M.pub ω)
noncomputable def V : ℝ := E M.p (fun ω => M.err ω ^ 2)
/-- error left after pooled research -/
noncomputable def s : ℝ := E M.p (fun ω => (M.μ ω - ce M.p M.res M.μ (M.res ω)) ^ 2)
noncomputable def mi (i : ι) : ℝ := E M.p (fun ω => M.x i ω * M.err ω)
def Xi (i : ι) : ℝ := E M.p (fun ω => M.x i ω ^ 2)
noncomputable def m : ℝ := ∑ i, M.mi i
def X : ℝ := E M.p (fun ω => M.xsum ω ^ 2)
/-- order flow -/
def y (ω : Ω × Z) : ℝ := M.h * M.xsum ω.1 + M.n ω.2
/-- public information after the flow -/
def post (ω : Ω × Z) : α × ℝ := (M.pub ω.1, M.y ω)
noncomputable def Vpost : ℝ :=
  E (prodP M.p M.q) (fun ω =>
    (M.μ ω.1 - ce (prodP M.p M.q) M.post (fun ω => M.μ ω.1) (M.post ω)) ^ 2)
/-- next period's fundamental -/
def μ' (ω : (Ω × Z) × W) : ℝ := M.φ * M.μ ω.1.1 + M.w ω.2
noncomputable def V' : ℝ :=
  E (prodP (prodP M.p M.q) M.qw) (fun ω =>
    (M.μ' ω - ce (prodP (prodP M.p M.q) M.qw) (fun ω => M.post ω.1) M.μ' (M.post ω.1)) ^ 2)

lemma m_eq : M.m = E M.p (fun ω => M.xsum ω * M.err ω) := by
  unfold m mi E xsum
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  show ∑ i, M.p ω * (M.x i ω * M.err ω) = M.p ω * ((∑ i, M.x i ω) * M.err ω)
  rw [sum_mul, mul_sum]

/-- **Information bound**: an insider's revenue is limited by what research knows
beyond the public. -/
theorem insider_bound (i : ι) : M.mi i ^ 2 ≤ M.Xi i * (M.V - M.s) := by
  set g := M.info i with hg
  have hpub : M.pub = fun ω => M.reveal i (g ω) := funext (M.pub_info i)
  have h1 : M.mi i = E M.p (fun ω => M.x i ω *
      (ce M.p g M.μ (g ω) - ce M.p M.pub M.μ (M.pub ω))) := by
    have h0 := orth M.hp g M.μ (M.ξ i)
    have e : (fun ω => M.x i ω * M.err ω)
        = fun ω => M.ξ i (g ω) * (M.μ ω - ce M.p g M.μ (g ω))
          + M.x i ω * (ce M.p g M.μ (g ω) - ce M.p M.pub M.μ (M.pub ω)) := by
      funext ω; unfold err x; rw [← hg]; ring
    unfold mi
    rw [e, E_add, h0, zero_add]
  have h2 : M.V = E M.p (fun ω => (M.μ ω - ce M.p g M.μ (g ω)) ^ 2)
      + E M.p (fun ω => (ce M.p g M.μ (g ω) - ce M.p M.pub M.μ (M.pub ω)) ^ 2) := by
    have := pythagoras M.hp g M.μ (fun c => ce M.p M.pub M.μ (M.reveal i c))
    have hr : ∀ ω, M.reveal i (g ω) = M.pub ω := fun ω => (M.pub_info i ω).symm
    simp only [hr] at this
    exact this
  have h3 : M.s ≤ E M.p (fun ω => (M.μ ω - ce M.p g M.μ (g ω)) ^ 2) := by
    have := best_predictor M.hp M.res M.μ (fun b => ce M.p g M.μ (M.coarse i b))
    have hr : ∀ ω, M.coarse i (M.res ω) = g ω := fun ω => (M.info_res i ω).symm
    simp only [hr] at this
    exact this
  rw [h1]
  refine (cauchy_schwarz M.hp _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (E_nonneg M.hp fun _ => sq_nonneg _)

/-- One observation of the flow removes at least `h m² / (σ² + h X)` of error variance. -/
theorem variance_removed : M.h * M.m ^ 2 ≤ (M.σ2 + M.h * M.X) * (M.V - M.Vpost) := by
  set cx := ce M.p M.pub M.xsum with hcx
  set xt : Ω → ℝ := fun ω => M.xsum ω - cx (M.pub ω) with hxt
  have horth : E M.p (fun ω => cx (M.pub ω) * M.err ω) = 0 :=
    orth M.hp M.pub M.μ cx
  have hm : E M.p (fun ω => xt ω * M.err ω) = M.m := by
    have e : (fun ω => xt ω * M.err ω)
        = fun ω => M.xsum ω * M.err ω - cx (M.pub ω) * M.err ω := by
      funext ω; simp only [hxt]; ring
    rw [e, E_sub, horth, sub_zero, M.m_eq]
  set Xt := E M.p (fun ω => xt ω ^ 2) with hXt
  have hXt0 : 0 ≤ Xt := E_nonneg M.hp fun _ => sq_nonneg _
  have hXle : Xt ≤ M.X := by
    have := best_predictor M.hp M.pub M.xsum (fun _ => 0)
    simpa [hXt, hxt, hcx, X] using this
  have key : ∀ b : ℝ, M.Vpost ≤ M.V - 2 * b * M.h * M.m
      + b ^ 2 * (M.h ^ 2 * Xt + M.σ2 * M.h) := by
    intro b
    have hb := best_predictor (isProb_prod M.hp M.hq) M.post (fun ω => M.μ ω.1)
      (fun z => ce M.p M.pub M.μ z.1 + b * (z.2 - M.h * cx z.1))
    refine hb.trans (le_of_eq ?_)
    have e : (fun ω : Ω × Z => (M.μ ω.1 - (ce M.p M.pub M.μ (M.post ω).1
          + b * ((M.post ω).2 - M.h * cx (M.post ω).1))) ^ 2)
        = fun ω => (M.err ω.1 - b * M.h * xt ω.1) ^ 2
          + (-(2 * b * (M.err ω.1 - b * M.h * xt ω.1))) * M.n ω.2
          + b ^ 2 * M.n ω.2 ^ 2 := by
      funext ω
      simp only [post, y, err, hxt]
      ring
    rw [e, E_prod_noise M.hp M.hq M.n M.n_mean M.n_var
      (fun x => (M.err x - b * M.h * xt x) ^ 2)
      (fun x => -(2 * b * (M.err x - b * M.h * xt x)))]
    have e2 : (fun x => (M.err x - b * M.h * xt x) ^ 2)
        = fun x => M.err x ^ 2 - (2 * b * M.h) * (xt x * M.err x)
          + (b * M.h) ^ 2 * xt x ^ 2 := by
      funext x; ring
    rw [e2, E_add, E_sub, E_const_mul, E_const_mul, hm, ← hXt]
    unfold V
    ring
  have hD : 0 < M.h * Xt + M.σ2 := by
    have := mul_nonneg M.h_pos.le hXt0
    linarith [M.σ2_pos]
  have h1 := key (M.m / (M.h * Xt + M.σ2))
  have e : M.V - 2 * (M.m / (M.h * Xt + M.σ2)) * M.h * M.m
        + (M.m / (M.h * Xt + M.σ2)) ^ 2 * (M.h ^ 2 * Xt + M.σ2 * M.h)
      = M.V - M.h * M.m ^ 2 / (M.h * Xt + M.σ2) := by
    have := hD.ne'
    field_simp
    ring
  rw [e] at h1
  have h2 : M.h * M.m ^ 2 / (M.h * Xt + M.σ2) ≤ M.V - M.Vpost := by linarith
  rw [div_le_iff₀ hD] at h2
  have hrem : 0 ≤ M.V - M.Vpost :=
    le_trans (div_nonneg (mul_nonneg M.h_pos.le (sq_nonneg _)) hD.le) (by linarith)
  refine h2.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hrem
  have := mul_le_mul_of_nonneg_left hXle M.h_pos.le
  linarith

/-- The state recursion for the error variance, derived on the product space. -/
theorem V'_eq : M.V' = M.φ ^ 2 * M.Vpost + M.Sg * M.h := by
  have hc : ∀ z, ce (prodP (prodP M.p M.q) M.qw) (fun ω => M.post ω.1) M.μ' z
      = M.φ * ce (prodP M.p M.q) M.post (fun ω => M.μ ω.1) z := by
    intro z
    exact ce_shock (p := prodP M.p M.q) M.hqw M.w M.w_mean M.post (fun ω => M.μ ω.1) M.φ z
  set e1 : Ω × Z → ℝ := fun ω =>
    M.μ ω.1 - ce (prodP M.p M.q) M.post (fun ω => M.μ ω.1) (M.post ω) with he1
  unfold V'
  have e : (fun ω : (Ω × Z) × W => (M.μ' ω -
        ce (prodP (prodP M.p M.q) M.qw) (fun ω => M.post ω.1) M.μ' (M.post ω.1)) ^ 2)
      = fun ω => M.φ ^ 2 * e1 ω.1 ^ 2 + (2 * M.φ * e1 ω.1) * M.w ω.2 + 1 * M.w ω.2 ^ 2 := by
    funext ω
    rw [hc]
    simp only [μ', he1]
    ring
  rw [e, E_prod_noise (isProb_prod M.hp M.hq) M.hqw M.w M.w_mean M.w_var
    (fun x => M.φ ^ 2 * e1 x ^ 2) (fun x => 2 * M.φ * e1 x), E_const_mul, one_mul]
  rfl

/-- **Revenue cap** (discrete noise floor): if the error does not fall over the period,
aggregate revenue is limited by the innovation that noise trading can hide. -/
theorem revenue_cap (hstat : M.V ≤ M.V') :
    M.m ^ 2 * (1 - 2 * M.a * M.h) ≤ (M.σ2 + M.h * M.X) * (M.Sg - 2 * M.a * M.V) := by
  have h1 := M.variance_removed
  rw [M.V'_eq, M.φ_sq] at hstat
  have h2 : (1 - 2 * M.a * M.h) * (M.V - M.Vpost) ≤ M.h * (M.Sg - 2 * M.a * M.V) := by
    nlinarith
  have hA : 0 ≤ M.σ2 + M.h * M.X := by
    have : 0 ≤ M.X := E_nonneg M.hp fun _ => sq_nonneg _
    have := mul_nonneg M.h_pos.le this
    linarith [M.σ2_pos]
  have h3 := mul_le_mul_of_nonneg_left h1 M.φ_pos.le
  have h4 := mul_le_mul_of_nonneg_left h2 hA
  refine le_of_mul_le_mul_left ?_ M.h_pos
  nlinarith

/-! ### Capacity and solvency -/

/-- Aggregate net surplus with capacities `T`, rental rate `k`, fixed charges `F`,
research bill `CR`. -/
noncomputable def surplus (T : ι → ℝ) (k F CR : ℝ) : ℝ :=
  ∑ i, (M.mi i - M.Xi i / (2 * T i) - k * T i) - F - CR

/-- Pooling: `m² ≤ T G Σ (mᵢ-terms)`, and aggregate flow power is at most `T Σ Xᵢ/Tᵢ`. -/
lemma pooling (T : ι → ℝ) (hT : ∀ i, 0 < T i) :
    M.m ^ 2 ≤ (∑ i, T i) * ((M.V - M.s) * ∑ i, M.Xi i / T i) ∧
    M.X ≤ (∑ i, T i) * ∑ i, M.Xi i / T i := by
  have hXi : ∀ i, 0 ≤ M.Xi i := fun i => E_nonneg M.hp fun _ => sq_nonneg _
  constructor
  · rw [mul_sum]
    unfold m
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => (hT i).le)
      (fun i _ => ?_) (fun i _ => ?_)
    · have : 0 ≤ (M.V - M.s) * (M.Xi i / T i) := by
        rcases (hXi i).lt_or_eq with h | h
        · have h1 := M.insider_bound i
          have : 0 ≤ M.V - M.s := by
            by_contra hc
            have := mul_neg_of_pos_of_neg h (not_le.1 hc)
            linarith [sq_nonneg (M.mi i)]
          exact mul_nonneg this (div_nonneg h.le (hT i).le)
        · rw [← h]; simp
      exact this
    · have := M.insider_bound i
      have e : T i * ((M.V - M.s) * (M.Xi i / T i)) = M.Xi i * (M.V - M.s) := by
        have := (hT i).ne'
        field_simp
      rw [e]; exact this
  · have hpt : ∀ ω, M.xsum ω ^ 2 ≤ (∑ i, T i) * ∑ i, M.x i ω ^ 2 / T i := by
      intro ω
      unfold xsum
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => (hT i).le)
        (fun i _ => div_nonneg (sq_nonneg _) (hT i).le) (fun i _ => ?_)
      have := (hT i).ne'
      rw [show T i * (M.x i ω ^ 2 / T i) = M.x i ω ^ 2 by field_simp]
    have hE : M.X ≤ E M.p (fun ω => (∑ i, T i) * ∑ i, M.x i ω ^ 2 / T i) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (M.hp.nonneg ω)
    refine hE.trans (le_of_eq ?_)
    rw [E_const_mul]
    congr 1
    unfold E Xi E
    simp_rw [mul_sum, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
    ring

/-- **Solvency bounds flow power**, so the discreteness correction `h X` vanishes with `h`. -/
theorem flow_power (T : ι → ℝ) (hT : ∀ i, 0 < T i) (k F CR : ℝ) (hk : 0 ≤ k)
    (hfix : 0 ≤ F + CR) (hG : 0 ≤ M.V - M.s) (hsolv : 0 ≤ M.surplus T k F CR) :
    M.X ≤ 4 * (M.V - M.s) * (∑ i, T i) ^ 2 := by
  obtain ⟨hm, hX⟩ := M.pooling T hT
  set Y := ∑ i, M.Xi i / T i with hY
  set TT := ∑ i, T i with hTT
  have hTT0 : 0 ≤ TT := sum_nonneg fun i _ => (hT i).le
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ =>
    div_nonneg (E_nonneg M.hp fun _ => sq_nonneg _) (hT i).le
  have hS : M.surplus T k F CR = M.m - Y / 2 - k * TT - F - CR := by
    unfold surplus m
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hY, sum_div]
    congr 3
    congr 1
    exact sum_congr rfl fun i _ => by rw [div_div, mul_comm]
  have hmY : Y / 2 ≤ M.m := by
    have := mul_nonneg hk hTT0
    linarith
  have hYle : Y ≤ 4 * TT * (M.V - M.s) := by
    rcases hY0.lt_or_eq with h | h
    · have h1 : (Y / 2) ^ 2 ≤ M.m ^ 2 := pow_le_pow_left₀ (by linarith) hmY 2
      have h2 : Y * Y ≤ (4 * TT * (M.V - M.s)) * Y := by nlinarith
      exact le_of_mul_le_mul_right h2 h
    · rw [← h]; exact mul_nonneg (mul_nonneg (by norm_num) hTT0) hG
  calc M.X ≤ TT * Y := hX
    _ ≤ TT * (4 * TT * (M.V - M.s)) := mul_le_mul_of_nonneg_left hYle hTT0
    _ = _ := by ring

/-- The revenue cap with the discreteness correction, `c → σ √(Σ - 2aV)` as `h → 0`. -/
noncomputable def cap (TT : ℝ) : ℝ :=
  √((M.σ2 + M.h * (4 * (M.V - M.s) * TT ^ 2)) * (M.Sg - 2 * M.a * M.V)
      / (1 - 2 * M.a * M.h))

/-- **Joint floor**: the information bound, the revenue cap, capacity rent, fixed charges and
research cost, all from the finite probability space. -/
theorem joint_floor (T : ι → ℝ) (hT : ∀ i, 0 < T i) (k F chiR CR : ℝ) (hk : 0 < k)
    (hCR : chiR ≤ CR) (hfix : 0 < F + chiR) (hstat : M.V ≤ M.V')
    (hsolv : 0 ≤ M.surplus T k F CR) :
    2 * k < M.V - M.s ∧
    F + chiR ≤ M.cap (∑ i, T i) * (1 - √(2 * k / (M.V - M.s))) ∧
    M.s + 2 * k / (1 - (F + chiR) / M.cap (∑ i, T i)) ^ 2 ≤ M.V := by
  set TT := ∑ i, T i with hTT
  set G := M.V - M.s with hGdef
  have hfix' : 0 < F + CR := by linarith
  have hne : (univ : Finset ι).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    unfold surplus at hsolv
    rw [he, sum_empty] at hsolv
    linarith
  have hTT0 : 0 < TT := sum_pos (fun i _ => hT i) hne
  obtain ⟨hpool, _⟩ := M.pooling T hT
  set Y := ∑ i, M.Xi i / T i with hY
  rw [← hTT, ← hGdef] at hpool
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ =>
    div_nonneg (E_nonneg M.hp fun _ => sq_nonneg _) (hT i).le
  have hS : M.surplus T k F CR = M.m - Y / 2 - k * TT - F - CR := by
    unfold surplus m
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hY, sum_div]
    congr 3
    congr 1
    exact sum_congr rfl fun i _ => by rw [div_div, mul_comm]
  have hkT : 0 < k * TT := mul_pos hk hTT0
  have hm0 : 0 < M.m := by linarith
  have hG : 0 < G := by
    by_contra hc
    have h1 : TT * (G * Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hTT0.le
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hY0)
    have := pow_pos hm0 2
    linarith
  set r := √(2 * k / G) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * k / G := Real.sq_sqrt (div_nonneg (by linarith) hG.le)
  have hrk : k = r ^ 2 * G / 2 := by rw [hr2]; field_simp
  have hcost : M.m ^ 2 / (2 * TT * G) ≤ Y / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hamgm : M.m * r ≤ M.m ^ 2 / (2 * TT * G) + k * TT := by
    have e : M.m ^ 2 / (2 * TT * G) + k * TT - M.m * r
        = (M.m - r * G * TT) ^ 2 / (2 * TT * G) := by
      rw [hrk]; field_simp; ring
    have : 0 ≤ (M.m - r * G * TT) ^ 2 / (2 * TT * G) := by positivity
    linarith
  have hmain : F + chiR ≤ M.m * (1 - r) := by
    have : M.m * (1 - r) = M.m - M.m * r := by ring
    linarith
  have hr1 : r < 1 := by
    by_contra hc
    have : M.m * (1 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm0.le (by linarith [not_lt.1 hc])
    linarith
  have h2k : 2 * k < G := by
    have h1 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
    rw [hr2, div_lt_one hG] at h1
    exact h1
  have hflow := M.flow_power T hT k F CR hk.le hfix'.le hG.le hsolv
  rw [← hTT, ← hGdef] at hflow
  have hrev := M.revenue_cap hstat
  have hmcap : M.m ≤ M.cap TT := by
    unfold cap
    rw [← hGdef]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ M.φ_pos]
    refine hrev.trans ?_
    have hA : 0 < M.σ2 + M.h * M.X := by
      have : 0 ≤ M.X := E_nonneg M.hp fun _ => sq_nonneg _
      have := mul_nonneg M.h_pos.le this
      linarith [M.σ2_pos]
    have hSg : 0 ≤ M.Sg - 2 * M.a * M.V := by
      by_contra hc
      have h1 := mul_neg_of_pos_of_neg hA (not_le.1 hc)
      have h2 := mul_pos (pow_pos hm0 2) M.φ_pos
      linarith
    refine mul_le_mul_of_nonneg_right ?_ hSg
    have := mul_le_mul_of_nonneg_left hflow M.h_pos.le
    linarith
  have hc0 : 0 < M.cap TT := lt_of_lt_of_le hm0 hmcap
  have hfin : F + chiR ≤ M.cap TT * (1 - r) :=
    hmain.trans (mul_le_mul_of_nonneg_right hmcap (by linarith))
  refine ⟨h2k, hfin, ?_⟩
  have hrle : r ≤ 1 - (F + chiR) / M.cap TT := by
    have : (F + chiR) / M.cap TT ≤ 1 - r := by
      rw [div_le_iff₀ hc0]; linarith
    linarith
  have hrpos : 0 < r := Real.sqrt_pos.2 (div_pos (by linarith) hG)
  have hsq : r ^ 2 ≤ (1 - (F + chiR) / M.cap TT) ^ 2 := pow_le_pow_left₀ hr0 hrle 2
  rw [hr2, div_le_iff₀ hG] at hsq
  have hpos : 0 < (1 - (F + chiR) / M.cap TT) ^ 2 := pow_pos (lt_of_lt_of_le hrpos hrle) 2
  have : 2 * k / (1 - (F + chiR) / M.cap TT) ^ 2 ≤ G := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

end Economy

/-- Continuous-time limit of the cap: `m² ≤ σ² (Σ - 2aV)`. -/
theorem revenue_cap_limit {κ : Type*} {l : Filter κ} [l.NeBot] {m h V G : κ → ℝ}
    {σ2 Sg a TT mL VL Gl : ℝ}
    (hcap : ∀ᶠ i in l, m i ^ 2 * (1 - 2 * a * h i)
      ≤ (σ2 + h i * (4 * G i * TT ^ 2)) * (Sg - 2 * a * V i))
    (hh : Filter.Tendsto h l (nhds 0)) (hm : Filter.Tendsto m l (nhds mL))
    (hV : Filter.Tendsto V l (nhds VL)) (hG : Filter.Tendsto G l (nhds Gl)) :
    mL ^ 2 ≤ σ2 * (Sg - 2 * a * VL) := by
  have h1 : Filter.Tendsto (fun i => m i ^ 2 * (1 - 2 * a * h i)) l
      (nhds (mL ^ 2 * (1 - 2 * a * 0))) :=
    (hm.pow 2).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hh))
  have h2 : Filter.Tendsto
      (fun i => (σ2 + h i * (4 * G i * TT ^ 2)) * (Sg - 2 * a * V i)) l
      (nhds ((σ2 + 0 * (4 * Gl * TT ^ 2)) * (Sg - 2 * a * VL))) :=
    (tendsto_const_nhds.add (hh.mul ((tendsto_const_nhds.mul hG).mul tendsto_const_nhds))).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hV))
  have := le_of_tendsto_of_tendsto h1 h2 hcap
  simpa using this

/-! ## Non-vacuity: a concrete economy satisfying every hypothesis

Fundamental `±1`, one informed insider ordering `10 μ`, noise in `{-2, 0, 2}`,
`h = 1/10`, `a = 1/2`, `Σ = 4`. The flow reveals the fundamental with probability `1/3`,
and the error variance is exactly stationary. -/

namespace Example

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def M : Economy Bool (Fin 3) Bool Unit Unit Bool Bool where
  p := fun _ => 1 / 2
  q := fun _ => 1 / 3
  qw := fun _ => 1 / 2
  hp := ⟨fun _ => by norm_num, by simp⟩
  hq := ⟨fun _ => by norm_num, by simp⟩
  hqw := ⟨fun _ => by norm_num, by simp⟩
  μ := sign
  pub := fun _ => ()
  res := id
  info := fun _ => id
  coarse := fun _ => id
  info_res := fun _ _ => rfl
  reveal := fun _ _ => ()
  pub_info := fun _ _ => rfl
  ξ := fun _ b => 10 * sign b
  h := 1 / 10
  σ2 := 80 / 3
  Sg := 4
  a := 1 / 2
  φ := √(9 / 10)
  n := ![-2, 0, 2]
  w := fun b => √(2 / 5) * sign b
  h_pos := by norm_num
  σ2_pos := by norm_num
  n_mean := by simp [E, Fin.sum_univ_three]
  n_var := by simp [E, Fin.sum_univ_three]; norm_num
  w_mean := by simp [E, sign]
  w_var := by
    have h : √(2 / 5 : ℝ) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
    have e : ∀ b : Bool, (√(2 / 5) * sign b) ^ 2 = 2 / 5 := fun b => by
      rw [mul_pow, h]; cases b <;> simp [sign]
    simp only [E, e]
    norm_num
  φ_sq := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  φ_pos := by norm_num

lemma V_eq : M.V = 1 := by
  norm_num [Economy.V, Economy.err, M, E, ce, mass, sign]

lemma s_eq : M.s = 0 := by
  norm_num [Economy.s, M, E, ce, mass, sign]

lemma mi_eq : M.mi () = 10 := by
  norm_num [Economy.mi, Economy.x, Economy.err, M, E, ce, mass, sign]

lemma Xi_eq : M.Xi () = 100 := by
  norm_num [Economy.Xi, Economy.x, M, E, sign]

lemma Vpost_eq : M.Vpost = 2 / 3 := by
  norm_num [Economy.Vpost, Economy.post, Economy.y, Economy.xsum, Economy.x, M, E, ce, mass,
    sign, prodP, Fintype.sum_prod_type, Fin.sum_univ_three]

lemma V'_eq : M.V' = 1 := by
  rw [Economy.V'_eq, Vpost_eq, M.φ_sq]
  norm_num [M]

/-- All hypotheses of `joint_floor` hold simultaneously. -/
theorem nonvacuous :
    M.V ≤ M.V' ∧ 0 ≤ M.surplus (fun _ => 10) (1 / 10) 1 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 + 1 := by
  refine ⟨by rw [V_eq, V'_eq], ?_, le_rfl, by norm_num⟩
  simp [Economy.surplus, mi_eq, Xi_eq]
  norm_num

end Example

end JointBudgetProcess

#print axioms JointBudgetProcess.Economy.insider_bound
#print axioms JointBudgetProcess.Economy.variance_removed
#print axioms JointBudgetProcess.Economy.V'_eq
#print axioms JointBudgetProcess.Economy.revenue_cap
#print axioms JointBudgetProcess.Economy.flow_power
#print axioms JointBudgetProcess.Economy.joint_floor
#print axioms JointBudgetProcess.revenue_cap_limit
#print axioms JointBudgetProcess.Example.nonvacuous
