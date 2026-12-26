import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Vives (1995), Remark 3.2: three equilibria strictly inside the range of the article's own simulations

The definitions and general lemmas are those of Main.lean. The example has five periods, `ρ = 2`, var v = 1, var ε = 0.11 and
var u = 0.64 per period. Footnote 14 (p. 142) gives the simulated range: `ρ` in [1, 4], var u in [0.05, 2], var ε in [0.1, 2],
var v = 1, up to 25 periods.
-/

open scoped RealInnerProductSpace
open Finset

namespace V95
attribute [-simp] real_inner_self_eq_norm_sq inner_self_eq_norm_sq_to_K

/-! ### The system of Proposition 3.1 -/

/-- Precision of the price of period `n`: `τ_v + τ_u Σ_{t ≤ n} (a_t - a_{t-1})²`. -/
def Tau (τv τu : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := τv + τu * ∑ t ∈ Icc 1 n, (a t - a (t - 1)) ^ 2

/-- The system of Proposition 3.1 for the trading intensities `a 1, ..., a N` (`a 0 = 0`). `s n` is the total precision of the
signals received up to period `n`. -/
structure Solves (N : ℕ) (ρ τv τu : ℝ) (s a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  inner : ∀ n, 1 ≤ n → n < N → a n = 1 / (ρ * ((s n)⁻¹ + (Tau τv τu a (n + 1))⁻¹))
  last : a N = s N / ρ

/-! ### The market -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Primitives. Normal variables with mean zero are vectors, covariance is the inner product. `v` is the liquidation value,
`v + e` the signal of a representative informed trader, received before period 1 (other traders have errors of their own, of the
same variance, which average out in the total order), `u t` the noise trade of period `t`. `ρ` is risk aversion, `τv`, `τe`, `τu`
are precisions. -/
structure Market (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ τv τe τu : ℝ) where
  v : H
  e : H
  u : ℕ → H
  vv : ⟪v, v⟫ = 1 / τv
  ee : ⟪e, e⟫ = 1 / τe
  uu : ∀ t, ⟪u t, u t⟫ = 1 / τu
  ve : ⟪v, e⟫ = 0
  vu : ∀ t, ⟪v, u t⟫ = 0
  eu : ∀ t, ⟪e, u t⟫ = 0
  uu' : ∀ t r, t ≠ r → ⟪u t, u r⟫ = 0

variable {ρ τv τe τu : ℝ} (G : Market H ρ τv τe τu)

/-- What the limit order book of period `t` tells the market makers. Informed traders hold `α t (v + e) + (a function of prices)`
after period `t`; the change of the total position plus noise is `(α t - α (t-1)) v + u t` plus a known function of prices. -/
def book (α : ℕ → ℝ) (t : ℕ) : H := (α t - α (t - 1)) • G.v + G.u t

/-- **Linear equilibrium** with `N` trading periods and short horizons. In period `n` an informed trader takes the position
`α n (v + e) + Σ_{t ≤ n} φ n t p_t`, and sells it at the next price (`p_{N+1} = v`).
(i) Market makers are risk neutral and compete: `p n` is the best forecast of `v` from the order books of periods `1..n`.
(ii) The position is the best one for constant absolute risk aversion `ρ`: with `m` and `V` the conditional mean and variance of
`p_{n+1} - p_n` given the signal and the prices of periods `1..n`, it is `m / (ρ V)`; see `cara_demand`. -/
def IsEq (N : ℕ) (α : ℕ → ℝ) (φ : ℕ → ℕ → ℝ) : Prop :=
  α 0 = 0 ∧ ∃ p : ℕ → H, p (N + 1) = G.v ∧ ∀ n, 1 ≤ n → n ≤ N →
    (p n ∈ Submodule.span ℝ (book G α '' Set.Icc 1 n) ∧ ∀ t, 1 ≤ t → t ≤ n → ⟪G.v - p n, book G α t⟫ = 0) ∧
    ∃ m ∈ Submodule.span ℝ (insert (G.v + G.e) (p '' Set.Icc 1 n)),
      ⟪p (n + 1) - p n - m, G.v + G.e⟫ = 0 ∧ (∀ t, 1 ≤ t → t ≤ n → ⟪p (n + 1) - p n - m, p t⟫ = 0) ∧
      0 < ⟪p (n + 1) - p n - m, p (n + 1) - p n - m⟫ ∧
      (ρ * ⟪p (n + 1) - p n - m, p (n + 1) - p n - m⟫) • (α n • (G.v + G.e) + ∑ t ∈ Icc 1 n, φ n t • p t) = m

/-- Why `ρ V x = m`: for a normal return with mean `m` and variance `V` the position `x` maximizes `E[-exp(-ρ x return)]`
exactly when `ρ V x = m`. -/
theorem cara_demand {ρ m : ℝ} {V : NNReal} (hρ : 0 < ρ) (hV : 0 < V) (x : ℝ) :
    (∀ y : ℝ, ∫ r, -Real.exp (-(ρ * y) * r) ∂(ProbabilityTheory.gaussianReal m V)
      ≤ ∫ r, -Real.exp (-(ρ * x) * r) ∂(ProbabilityTheory.gaussianReal m V)) ↔ ρ * V * x = m := by
  have key : ∀ y : ℝ, ∫ r, -Real.exp (-(ρ * y) * r) ∂(ProbabilityTheory.gaussianReal m V)
      = -Real.exp (m * (-(ρ * y)) + V * (-(ρ * y)) ^ 2 / 2) := by
    intro y
    rw [MeasureTheory.integral_neg]
    have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := m) (v := V)) (-(ρ * y))
    simp only [ProbabilityTheory.mgf, id] at this
    rw [this]
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  simp_rw [key, neg_le_neg_iff, Real.exp_le_exp]
  constructor
  · intro h
    have h1 := h (m / (ρ * V))
    have e : m * (-(ρ * (m / (ρ * V)))) + V * (-(ρ * (m / (ρ * V)))) ^ 2 / 2 = -(m ^ 2 / (2 * V)) := by
      field_simp; ring
    rw [e] at h1
    have h2 : (ρ * V * x - m) ^ 2 / (2 * V) ≤ 0 := by
      have : (ρ * V * x - m) ^ 2 / (2 * V) = (m * (-(ρ * x)) + V * (-(ρ * x)) ^ 2 / 2) + m ^ 2 / (2 * V) := by
        field_simp; ring
      rw [this]; linarith
    have h3 : (ρ * V * x - m) ^ 2 ≤ 0 := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  · intro h y
    rw [← h]
    nlinarith [mul_nonneg hV'.le (sq_nonneg (ρ * y - ρ * x))]

/-! ### Solutions of the system are equilibria -/

variable {G}

/-- The price: forecast of `v` from the order books. -/
noncomputable def pr (G : Market H ρ τv τe τu) (a : ℕ → ℝ) (n : ℕ) : H :=
  (τu / Tau τv τu a n) • ∑ t ∈ Icc 1 n, (a t - a (t - 1)) • book G a t

lemma tau_pos (hv : 0 < τv) (hu : 0 < τu) (a : ℕ → ℝ) (n : ℕ) : 0 < Tau τv τu a n := by
  unfold Tau; have : 0 ≤ ∑ t ∈ Icc 1 n, (a t - a (t - 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

lemma tau_succ (a : ℕ → ℝ) (n : ℕ) : Tau τv τu a (n + 1) = Tau τv τu a n + τu * (a (n + 1) - a n) ^ 2 := by
  unfold Tau; rw [Finset.sum_Icc_succ_top (by omega)]; simp; ring

lemma v_book (a : ℕ → ℝ) (t : ℕ) : ⟪G.v, book G a t⟫ = (a t - a (t - 1)) / τv := by
  unfold book; rw [inner_add_right, inner_smul_right, G.vv, G.vu]; ring

lemma e_book (a : ℕ → ℝ) (t : ℕ) : ⟪G.e, book G a t⟫ = 0 := by
  unfold book; rw [inner_add_right, inner_smul_right, G.eu, real_inner_comm, G.ve]; ring

lemma u_book (a : ℕ → ℝ) {t r : ℕ} (h : t ≠ r) : ⟪G.u r, book G a t⟫ = 0 := by
  unfold book; rw [inner_add_right, inner_smul_right, real_inner_comm, G.vu, G.uu' r t h.symm]; ring

lemma book_book (a : ℕ → ℝ) (t r : ℕ) : ⟪book G a t, book G a r⟫
    = (a t - a (t - 1)) * (a r - a (r - 1)) / τv + if t = r then 1 / τu else 0 := by
  conv_lhs => rw [book]
  rw [inner_add_left, real_inner_smul_left, v_book]
  split_ifs with h
  · subst h
    have : ⟪G.u t, book G a t⟫ = 1 / τu := by
      unfold book; rw [inner_add_right, inner_smul_right, real_inner_comm, G.vu, G.uu]; ring
    rw [this]; ring
  · rw [u_book a (Ne.symm h)]; ring

lemma pr_mem (a : ℕ → ℝ) {t n : ℕ} (h : t ≤ n) : pr G a t ∈ Submodule.span ℝ (book G a '' Set.Icc 1 n) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨r, ⟨(mem_Icc.1 hr).1, (mem_Icc.1 hr).2.trans h⟩, rfl⟩))

lemma forecast (hv : 0 < τv) (hu : 0 < τu) (a : ℕ → ℝ) {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) :
    ⟪G.v - pr G a n, book G a t⟫ = 0 := by
  have hT := tau_pos hv hu a n
  unfold pr
  rw [inner_sub_left, v_book, real_inner_smul_left, sum_inner]
  have : ∀ r ∈ Icc 1 n, ⟪(a r - a (r - 1)) • book G a r, book G a t⟫
      = (a r - a (r - 1)) ^ 2 * ((a t - a (t - 1)) / τv) + if r = t then (a t - a (t - 1)) / τu else 0 := by
    intro r _
    rw [real_inner_smul_left, book_book]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' (Icc 1 n) t,
    if_pos (mem_Icc.2 ⟨h1, h2⟩)]
  have hQ : ∑ r ∈ Icc 1 n, (a r - a (r - 1)) ^ 2 = (Tau τv τu a n - τv) / τu := by unfold Tau; field_simp; ring
  rw [hQ]; field_simp; ring

lemma perp_span (hv : 0 < τv) (hu : 0 < τu) (a : ℕ → ℝ) (n : ℕ) :
    ∀ y ∈ Submodule.span ℝ (book G a '' Set.Icc 1 n), ⟪G.v - pr G a n, y⟫ = 0 ∧ ⟪G.e, y⟫ = 0 ∧ ⟪G.u (n + 1), y⟫ = 0 := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨forecast hv hu a ht.1 ht.2, e_book a t, u_book a (by have := ht.2; omega)⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_right, hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2, add_zero, and_self]
  | smul c x _ hx => simp only [inner_smul_right, hx.1, hx.2.1, hx.2.2, mul_zero, and_self]

lemma err_v (hv : 0 < τv) (hu : 0 < τu) (a : ℕ → ℝ) (n : ℕ) : ⟪G.v - pr G a n, G.v⟫ = 1 / Tau τv τu a n := by
  have hT := tau_pos hv hu a n
  unfold pr
  rw [inner_sub_left, G.vv, real_inner_smul_left, sum_inner]
  have : ∀ r ∈ Icc 1 n, ⟪(a r - a (r - 1)) • book G a r, G.v⟫ = (a r - a (r - 1)) ^ 2 * (1 / τv) := by
    intro r _; rw [real_inner_smul_left, real_inner_comm, v_book]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  have hQ : ∑ r ∈ Icc 1 n, (a r - a (r - 1)) ^ 2 = (Tau τv τu a n - τv) / τu := by unfold Tau; field_simp; ring
  rw [hQ]; field_simp; ring

lemma pr_succ (hv : 0 < τv) (hu : 0 < τu) (a : ℕ → ℝ) (n : ℕ) : pr G a (n + 1) - pr G a n
    = (τu * (a (n + 1) - a n) / Tau τv τu a (n + 1)) • ((a (n + 1) - a n) • (G.v - pr G a n) + G.u (n + 1)) := by
  have hT := tau_pos hv hu a n
  have hT' := tau_pos hv hu a (n + 1)
  have hS : ∑ t ∈ Icc 1 n, (a t - a (t - 1)) • book G a t = (Tau τv τu a n / τu) • pr G a n := by
    unfold pr; rw [smul_smul]
    rw [show Tau τv τu a n / τu * (τu / Tau τv τu a n) = 1 by field_simp, one_smul]
  have h1 : pr G a (n + 1) = (τu / Tau τv τu a (n + 1)) • ((Tau τv τu a n / τu) • pr G a n
      + (a (n + 1) - a n) • ((a (n + 1) - a n) • G.v + G.u (n + 1))) := by
    conv_lhs => rw [pr, Finset.sum_Icc_succ_top (by omega), hS]
    rfl
  rw [h1]
  have h2 := tau_succ (τv := τv) (τu := τu) a n
  generalize Tau τv τu a (n + 1) = T' at *
  generalize Tau τv τu a n = T at *
  subst h2
  match_scalars <;> field_simp <;> ring

/-- A solution of the system, with trade in every period, is a linear equilibrium. -/
theorem eq_of_solves (hρ : 0 < ρ) (hv : 0 < τv) (he : 0 < τe) (hu : 0 < τu) {N : ℕ} {a : ℕ → ℝ}
    (h : Solves N ρ τv τu (fun _ => τe) a) (hne : ∀ n, 1 ≤ n → n < N → a (n + 1) ≠ a n) :
    IsEq G N a (fun n t => if t = n then -a n else 0) := by
  classical
  refine ⟨h.zero, fun n => if n ≤ N then pr G a n else G.v, by simp, fun n h1 h2 => ?_⟩
  have hT := tau_pos hv hu a n
  have hpn : (if n ≤ N then pr G a n else G.v) = pr G a n := if_pos h2
  have hpt : ∀ t, t ≤ n → (if t ≤ N then pr G a t else G.v) = pr G a t := fun t ht => if_pos (ht.trans h2)
  have hord : a n • (G.v + G.e) + ∑ t ∈ Icc 1 n, (if t = n then -a n else 0) • (if t ≤ N then pr G a t else G.v)
      = a n • (G.v + G.e - pr G a n) := by
    rw [Finset.sum_eq_single n]
    · rw [if_pos rfl, hpn, neg_smul, smul_sub, sub_eq_add_neg]
    · intro t _ ht; rw [if_neg ht, zero_smul]
    · intro h'; exact absurd (mem_Icc.2 ⟨h1, le_rfl⟩) h'
  simp only [hpn, hord]
  refine ⟨⟨pr_mem a le_rfl, fun t ht ht' => forecast hv hu a ht ht'⟩, ?_⟩
  -- the forecast error given signal and prices
  set T := Tau τv τu a n with hTd
  obtain ⟨k, hk⟩ : ∃ k, k = τe / (τe + T) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = G.v - pr G a n - k • (G.v + G.e - pr G a n) := ⟨_, rfl⟩
  have P := perp_span (G := G) hv hu a n
  have hpp := P _ (pr_mem a le_rfl)
  have hev : ⟪G.v - pr G a n, G.v⟫ = 1 / T := err_v hv hu a n
  have hee : ⟪G.v - pr G a n, G.e⟫ = 0 := by
    rw [inner_sub_left, G.ve, real_inner_comm, hpp.2.1, sub_zero]
  have hgp : ∀ t, t ≤ n → ⟪g, pr G a t⟫ = 0 := by
    intro t ht
    have q := P _ (pr_mem a ht)
    have e1 : g = (1 - k) • (G.v - pr G a n) - k • G.e := by rw [hg]; module
    rw [e1, inner_sub_left, real_inner_smul_left, real_inner_smul_left, q.1, q.2.1]; ring
  have hgs : ⟪g, G.v + G.e⟫ = 0 := by
    have e1 : g = (1 - k) • (G.v - pr G a n) - k • G.e := by rw [hg]; module
    rw [e1, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_add_right, inner_add_right, hev, hee,
      real_inner_comm G.v G.e, G.ve, G.ee, hk]
    field_simp; ring
  have hgg : ⟪g, g⟫ = 1 / (τe + T) := by
    have e1 : g = (1 - k) • (G.v - pr G a n) - k • G.e := by rw [hg]; module
    have e2 : ⟪g, G.v - pr G a n⟫ = (1 - k) / T := by
      rw [e1, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm _ G.e, hee, inner_sub_right, hev,
        hpp.1]; ring
    have e3 : ⟪g, G.v + G.e - pr G a n⟫ = 0 := by rw [inner_sub_right, hgs, hgp n le_rfl, sub_zero]
    nth_rewrite 2 [hg]
    rw [inner_sub_right, inner_smul_right, e2, e3, hk]
    field_simp; ring
  have hmem : G.v + G.e - pr G a n ∈
      Submodule.span ℝ (insert (G.v + G.e) ((fun n => if n ≤ N then pr G a n else G.v) '' Set.Icc 1 n)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨n, ⟨h1, le_rfl⟩, hpn⟩))
  rcases h2.lt_or_eq with hlt | heq
  · -- a period before the last: the position is sold at the next price
    have hp1 : (if n + 1 ≤ N then pr G a (n + 1) else G.v) = pr G a (n + 1) := if_pos hlt
    have hΔ : a (n + 1) - a n ≠ 0 := sub_ne_zero.2 (hne n h1 hlt)
    have hT' := tau_pos hv hu a (n + 1)
    have hs := tau_succ (τv := τv) (τu := τu) a n
    have hsys := h.inner n h1 hlt
    rw [← hTd] at hs
    set T' := Tau τv τu a (n + 1) with hTd'
    obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = a (n + 1) - a n := ⟨_, rfl⟩
    rw [← hΔd] at hΔ hs
    obtain ⟨l, hl⟩ : ∃ l, l = τu * Δ / T' := ⟨_, rfl⟩
    have hl0 : l ≠ 0 := by rw [hl]; positivity
    have hr : pr G a (n + 1) - pr G a n - (l * Δ * k) • (G.v + G.e - pr G a n) = l • (Δ • g + G.u (n + 1)) := by
      rw [pr_succ hv hu, ← hTd', ← hΔd, ← hl, hg]; module
    have hus : ⟪G.u (n + 1), G.v + G.e⟫ = 0 := by
      rw [inner_add_right, real_inner_comm, G.vu, real_inner_comm, G.eu, add_zero]
    have hug : ⟪G.u (n + 1), g⟫ = 0 := by
      have e1 : g = (1 - k) • (G.v + G.e) - G.e - (1 - k) • pr G a n := by rw [hg]; module
      rw [e1, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hus, hpp.2.2, real_inner_comm, G.eu]; ring
    have hV : ⟪l • (Δ • g + G.u (n + 1)), l • (Δ • g + G.u (n + 1))⟫ = l ^ 2 * (Δ ^ 2 / (τe + T) + 1 / τu) := by
      simp only [real_inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hgg, hug, G.uu,
        real_inner_comm (G.u (n + 1)) g]
      ring
    simp only [hp1]
    refine ⟨(l * Δ * k) • (G.v + G.e - pr G a n), Submodule.smul_mem _ _ hmem, ?_, fun t _ ht' => ?_, ?_, ?_⟩
    · rw [hr, real_inner_smul_left, inner_add_left, real_inner_smul_left, hgs, hus]; ring
    · rw [hr, hpt t ht', real_inner_smul_left, inner_add_left, real_inner_smul_left, hgp t ht', (P _ (pr_mem a ht')).2.2]; ring
    · rw [hr, hV]; positivity
    · rw [hr, hV, smul_smul]
      congr 1
      rw [hsys, hk, hl]
      have : τe + T' ≠ 0 := by positivity
      have h3 : Δ ^ 2 / (τe + T) + 1 / τu = (τe + T') / (τu * (τe + T)) := by rw [hs]; field_simp; ring
      rw [h3]; field_simp; ring
  · -- the last period: the asset is liquidated
    subst heq
    have hp1 : (if n + 1 ≤ n then pr G a (n + 1) else G.v) = G.v := if_neg (by omega)
    simp only [hp1]
    refine ⟨k • (G.v + G.e - pr G a n), Submodule.smul_mem _ _ hmem, ?_, fun t _ ht' => ?_, ?_, ?_⟩
    · rw [← hg]; exact hgs
    · rw [← hg, hpt t ht']; exact hgp t ht'
    · rw [← hg, hgg]; positivity
    · rw [← hg, hgg, smul_smul, h.last, hk]; congr 1; field_simp

/-! ### Five periods: three solutions -/

/-- Intensity of a period whose next price has precision `t`, with `ρ = 2`, `τ_e = 100/11`. -/
noncomputable def ff (t : ℝ) : ℝ := 50 * t / (100 + 11 * t)
/-- The unknowns from the last period backwards, as functions of `x = a 4`. Also `τ_v = 1`, `τ_u = 25/16`. -/
noncomputable def t5 (x : ℝ) : ℝ := 100 * x / (50 - 11 * x)
noncomputable def t4 (x : ℝ) : ℝ := t5 x - 25 / 16 * (50 / 11 - x) ^ 2
noncomputable def a3 (x : ℝ) : ℝ := ff (t4 x)
noncomputable def t3 (x : ℝ) : ℝ := t4 x - 25 / 16 * (x - a3 x) ^ 2
noncomputable def a2 (x : ℝ) : ℝ := ff (t3 x)
noncomputable def t2 (x : ℝ) : ℝ := t3 x - 25 / 16 * (a3 x - a2 x) ^ 2
noncomputable def a1 (x : ℝ) : ℝ := ff (t2 x)
noncomputable def gap (x : ℝ) : ℝ := 1 + 25 / 16 * (a1 x ^ 2 + (a2 x - a1 x) ^ 2) - t2 x

lemma ff_lt {s t : ℝ} (h : 0 < 100 + 11 * s) (hst : s < t) : ff s < ff t := by
  unfold ff; rw [div_lt_div_iff₀ h (by linarith)]; nlinarith

lemma bounds {x : ℝ} (h1 : 6227 / 2500 ≤ x) (h2 : x ≤ 27739 / 10000) :
    0 < 50 - 11 * x ∧ 4 < t4 x ∧ 1 < t3 x ∧ 0 < 100 + 11 * t2 x := by
  have b0 : 0 < 50 - 11 * x := by linarith
  have b1 : 11 ≤ t5 x := by unfold t5; rw [le_div_iff₀ b0]; linarith
  have b2 : t5 x ≤ 15 := by unfold t5; rw [div_le_iff₀ b0]; linarith
  have b3 : 22 / 5 < t4 x := by unfold t4; nlinarith
  have b4 : t4 x ≤ 15 := by unfold t4; nlinarith [sq_nonneg (50 / 11 - x)]
  have b5 : 138 / 100 < a3 x := by unfold a3 ff; rw [lt_div_iff₀ (by linarith)]; linarith
  have b6 : a3 x < 29 / 10 := by unfold a3 ff; rw [div_lt_iff₀ (by linarith)]; linarith
  have b7 : 1 < t3 x := by
    have : (x - a3 x) ^ 2 ≤ (7 / 5) * (7 / 5) := by nlinarith
    unfold t3; linarith
  have b8 : 9 / 20 < a2 x := by unfold a2 ff; rw [lt_div_iff₀ (by linarith)]; linarith
  have b9 : a2 x < a3 x + 1 := by
    have : t3 x ≤ t4 x := by unfold t3; nlinarith [sq_nonneg (x - a3 x)]
    have := (ff_lt (by linarith) (by linarith : t3 x < t4 x + 1)).trans_le
      (show ff (t4 x + 1) ≤ ff (t4 x) + 1 by
        unfold ff; rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    exact this
  refine ⟨b0, by linarith, b7, ?_⟩
  unfold t2
  have : (a3 x - a2 x) ^ 2 ≤ (49 / 20) * (49 / 20) := by nlinarith
  linarith

lemma gap_cont : ContinuousOn gap (Set.Icc (6227 / 2500) (27739 / 10000)) := by
  have cf : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (6227 / 2500) (27739 / 10000)) →
      (∀ x ∈ Set.Icc (6227 / 2500 : ℝ) (27739 / 10000), 0 < 100 + 11 * f x) →
      ContinuousOn (fun x => ff (f x)) (Set.Icc (6227 / 2500) (27739 / 10000)) := fun hf h =>
    (continuousOn_const.mul hf).div (continuousOn_const.add (continuousOn_const.mul hf)) fun x hx => (h x hx).ne'
  have c5 : ContinuousOn t5 (Set.Icc (6227 / 2500) (27739 / 10000)) :=
    (continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun x hx => (bounds hx.1 hx.2).1.ne'
  have c4 : ContinuousOn t4 (Set.Icc (6227 / 2500) (27739 / 10000)) :=
    c5.sub (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
  have d3 := cf c4 fun x hx => by have := (bounds hx.1 hx.2).2.1; linarith
  have c3 : ContinuousOn t3 (Set.Icc (6227 / 2500) (27739 / 10000)) :=
    c4.sub (continuousOn_const.mul ((continuousOn_id.sub d3).pow 2))
  have d2 := cf c3 fun x hx => by have := (bounds hx.1 hx.2).2.2.1; linarith
  have c2 : ContinuousOn t2 (Set.Icc (6227 / 2500) (27739 / 10000)) :=
    c3.sub (continuousOn_const.mul ((d3.sub d2).pow 2))
  have d1 := cf c2 fun x hx => (bounds hx.1 hx.2).2.2.2
  exact (continuousOn_const.add (continuousOn_const.mul ((d1.pow 2).add ((d2.sub d1).pow 2)))).sub c2

/-- The intensities of five periods. -/
noncomputable def sol (x : ℝ) : ℕ → ℝ := fun n => match n with
  | 1 => a1 x | 2 => a2 x | 3 => a3 x | 4 => x | 5 => 50 / 11 | _ => 0

lemma sol_solves {x : ℝ} (h1 : 6227 / 2500 ≤ x) (h2 : x ≤ 27739 / 10000) (h : gap x = 0) :
    Solves 5 2 1 (25 / 16) (fun _ => 100 / 11) (sol x) ∧ (∀ n, 1 ≤ n → n < 5 → sol x (n + 1) ≠ sol x n) := by
  obtain ⟨b1, b4, b3, b2⟩ := bounds h1 h2
  have T2 : Tau 1 (25 / 16) (sol x) 2 = t2 x := by
    simp only [gap] at h
    simp [Tau, Finset.sum_Icc_succ_top, sol]; linarith
  have T3 : Tau 1 (25 / 16) (sol x) 3 = t3 x := by rw [tau_succ, T2]; simp only [sol, t2]; ring
  have T4 : Tau 1 (25 / 16) (sol x) 4 = t4 x := by rw [tau_succ, T3]; simp only [sol, t3]; ring
  have T5 : Tau 1 (25 / 16) (sol x) 5 = t5 x := by rw [tau_succ, T4]; simp only [sol, t4]; ring
  have p2 : 0 < t2 x := by rw [← T2]; exact tau_pos (by norm_num) (by norm_num) _ _
  have hx : 0 < x := by linarith
  have p5 : 0 < t5 x := by unfold t5; positivity
  have hx5 : ff (t5 x) = x := by
    have e : 100 + 11 * (100 * x / (50 - 11 * x)) = 5000 / (50 - 11 * x) := by
      rw [eq_div_iff b1.ne', add_mul, mul_assoc, div_mul_cancel₀ _ b1.ne']; ring
    unfold ff t5
    rw [e, div_eq_iff (div_pos (by norm_num) b1).ne']; ring
  have hinv : ∀ t : ℝ, 0 < t → ff t = 1 / (2 * ((100 / 11 : ℝ)⁻¹ + t⁻¹)) := fun t ht => by unfold ff; field_simp; ring
  refine ⟨⟨rfl, fun n hn hn' => ?_, by simp [sol]; norm_num⟩, fun n hn hn' => ?_⟩
  · interval_cases n
    · rw [T2, ← hinv _ p2]; rfl
    · rw [T3, ← hinv _ (by linarith)]; rfl
    · rw [T4, ← hinv _ (by linarith)]; rfl
    · rw [T5, ← hinv _ p5, hx5]; rfl
  · have q4 : a3 x < x := by
      have : t4 x < t5 x := by
        unfold t4; have : 0 < (50 / 11 - x) ^ 2 := pow_pos (by linarith) 2
        linarith
      calc a3 x < ff (t5 x) := ff_lt (by linarith) this
        _ = x := hx5
    have q3 : a2 x < a3 x := by
      refine ff_lt (by linarith) ?_
      unfold t3; have : 0 < (x - a3 x) ^ 2 := pow_pos (by linarith) 2
      linarith
    have q2 : a1 x < a2 x := by
      refine ff_lt b2 ?_
      unfold t2; have : 0 < (a3 x - a2 x) ^ 2 := pow_pos (by linarith) 2
      linarith
    interval_cases n
    · exact q2.ne'
    · exact q3.ne'
    · exact q4.ne'
    · simp only [sol]; intro h'; linarith

lemma three_roots : ∃ x y z : ℝ, x < y ∧ y < z ∧ (6227 / 2500 ≤ x ∧ gap x = 0) ∧ (gap y = 0) ∧
    (z ≤ 27739 / 10000 ∧ gap z = 0) := by
  have g1 : 0 < gap (6227 / 2500) := by norm_num [gap, a1, a2, a3, t2, t3, t4, t5, ff]
  have g2 : gap (12557 / 5000) < 0 := by norm_num [gap, a1, a2, a3, t2, t3, t4, t5, ff]
  have g3 : 0 < gap (6623 / 2500) := by norm_num [gap, a1, a2, a3, t2, t3, t4, t5, ff]
  have g4 : gap (27739 / 10000) < 0 := by norm_num [gap, a1, a2, a3, t2, t3, t4, t5, ff]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num) (gap_cont.mono (Set.Icc_subset_Icc (le_refl _)
    (by norm_num : (12557 / 5000 : ℝ) ≤ 27739 / 10000))) (⟨g2.le, g1.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by norm_num) (gap_cont.mono (Set.Icc_subset_Icc
    (by norm_num : (6227 / 2500 : ℝ) ≤ 12557 / 5000) (by norm_num : (6623 / 2500 : ℝ) ≤ 27739 / 10000)))
    (⟨g2.le, g3.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (by norm_num) (gap_cont.mono (Set.Icc_subset_Icc
    (by norm_num : (6227 / 2500 : ℝ) ≤ 6623 / 2500) (le_refl _))) (⟨g4.le, g3.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have n1 : x ≠ y := by
    rintro rfl
    have : x = 12557 / 5000 := le_antisymm hx.2 hy.1
    rw [this] at hx0; linarith
  have n2 : y ≠ z := by
    rintro rfl
    have : y = 6623 / 2500 := le_antisymm hy.2 hz.1
    rw [this] at hy0; linarith
  exact ⟨x, y, z, lt_of_le_of_ne (hx.2.trans hy.1) n1, lt_of_le_of_ne (hy.2.trans hz.1) n2, ⟨hx.1, hx0⟩, hy0, ⟨hz.2, hz0⟩⟩

/-- **The linear equilibrium is not unique inside the simulated range.** In every market with risk aversion 2, value of variance 1,
one signal at the start with error variance 11/100, noise trade of variance 16/25 per period, and five trading periods, there are
three linear equilibria, with different trading intensities in period 4. -/
theorem not_unique_inside (G : Market H 2 1 (100 / 11) (25 / 16)) : ∃ (α β γ : ℕ → ℝ) (φ χ ψ : ℕ → ℕ → ℝ),
    IsEq G 5 α φ ∧ IsEq G 5 β χ ∧ IsEq G 5 γ ψ ∧ α 4 < β 4 ∧ β 4 < γ 4 := by
  obtain ⟨x, y, z, h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩ := three_roots
  have s1 := sol_solves h3 (by linarith) h4
  have s2 := sol_solves (by linarith) (by linarith) h5
  have s3 := sol_solves (by linarith) h6 h7
  exact ⟨sol x, sol y, sol z, _, _, _,
    eq_of_solves two_pos one_pos (by norm_num) (by norm_num) s1.1 s1.2,
    eq_of_solves two_pos one_pos (by norm_num) (by norm_num) s2.1 s2.2,
    eq_of_solves two_pos one_pos (by norm_num) (by norm_num) s3.1 s3.2, h1, h2⟩

/-- Such markets exist, for all positive parameters. -/
theorem market_exists {ρ τv τe τu : ℝ} (hv : 0 < τv) (he : 0 < τe) (hu : 0 < τu) :
    Nonempty (Market (lp (fun _ : ℕ => ℝ) 2) ρ τv τe τu) := by
  let b : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun i => lp.single 2 i (1 : ℝ)
  have hb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := by
    intro i j
    simp only [b, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have sq : ∀ τ : ℝ, 0 < τ → √(1 / τ) * √(1 / τ) = 1 / τ := fun τ h => Real.mul_self_sqrt (by positivity)
  exact ⟨{
    v := √(1 / τv) • b 0
    e := √(1 / τe) • b 1
    u := fun t => √(1 / τu) • b (t + 2)
    vv := by rw [real_inner_smul_left, inner_smul_right, hb, if_pos rfl, mul_one, sq _ hv]
    ee := by rw [real_inner_smul_left, inner_smul_right, hb, if_pos rfl, mul_one, sq _ he]
    uu := fun t => by rw [real_inner_smul_left, inner_smul_right, hb, if_pos rfl, mul_one, sq _ hu]
    ve := by rw [real_inner_smul_left, inner_smul_right, hb]; simp
    vu := fun t => by rw [real_inner_smul_left, inner_smul_right, hb]; simp
    eu := fun t => by rw [real_inner_smul_left, inner_smul_right, hb]; simp
    uu' := fun t r h => by rw [real_inner_smul_left, inner_smul_right, hb]; simp [h] }⟩

end V95

#print axioms V95.not_unique_inside
#print axioms V95.market_exists
