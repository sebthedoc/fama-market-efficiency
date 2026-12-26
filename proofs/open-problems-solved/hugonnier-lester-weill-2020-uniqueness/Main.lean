/-
Hugonnier, Lester, Weill, "Frictional intermediation in over-the-counter markets",
Review of Economic Studies 87(3), 2020. Page 1444: "a natural question is whether the
steady-state equilibrium is unique". This file gives parameter values satisfying the
assumptions of the paper and TWO steady-state equilibria with different allocations.

Parameters: r = 1/20, γ = 1/10, ρ = 1, λ = 1, θ = 1/2, θ₁ = θ₀ = 1/2, π_h = 1/10,
π_ℓ = 9/10, m = 1/2, s = 146/265, y_ℓ = 0, y_h = 1, F uniform on [3/5, 31/50].
-/
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open MeasureTheory Set Filter Topology BoundedContinuousFunction

noncomputable section

namespace HLW

/-! ## The model, as printed -/

structure Params where
  r : ℝ
  γ : ℝ
  ρ : ℝ
  lam : ℝ
  θ : ℝ
  θ₁ : ℝ
  πh : ℝ
  m : ℝ
  s : ℝ
  yl : ℝ
  yh : ℝ
  xl : ℝ
  xh : ℝ

/-- The restrictions of Section 2 of the paper. -/
def Admissible (p : Params) (F : Measure ℝ) : Prop :=
  0 < p.r ∧ 0 < p.γ ∧ 0 < p.ρ ∧ 0 < p.lam ∧ 0 < p.θ ∧ p.θ < 1 ∧ 0 < p.θ₁ ∧ p.θ₁ < 1 ∧
  0 < p.πh ∧ p.πh < 1 ∧ 0 < p.m ∧ p.m < 1 ∧ p.m < p.s ∧ p.s < 1 ∧ p.yl < p.yh ∧
  p.xl < p.xh ∧ IsProbabilityMeasure F ∧ F (Icc p.xl p.xh)ᶜ = 0 ∧
  Continuous (fun x => F.real (Iic x))

/-- Positive part. -/
def pos (t : ℝ) : ℝ := max t 0

/-- A steady-state equilibrium: customer masses `l0 l1 h0 h1` (type, asset holding), dealer
measures `P0` (non-owners) and `P1` (owners), dealer reservation values `V`, customer
reservation values `Wl Wh`. The equations are (3.5)-(3.7), (3.9)-(3.13) of the paper. -/
structure IsEquilibrium (p : Params) (F : Measure ℝ) (l0 l1 h0 h1 : ℝ) (P0 P1 : Measure ℝ)
    (V : ℝ → ℝ) (Wl Wh : ℝ) : Prop where
  nonneg : 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ h0 ∧ 0 ≤ h1
  low : l0 + l1 = 1 - p.πh                                   -- (3.5)
  high : h0 + h1 = p.πh                                      -- (3.5)
  dealers : P0 + P1 = ENNReal.ofReal p.m • F                 -- (3.6)
  clearing : p.s = l1 + h1 + P1.real univ                    -- (3.7)
  mono : StrictMonoOn V (Icc p.xl p.xh)                      -- Proposition 1
  customerMono : Wl < Wh                                     -- Proposition 1
  dealerValue : ∀ x ∈ Icc p.xl p.xh,                         -- (3.9)
    p.r * V x = x
      + p.ρ * p.θ * (h0 * pos (Wh - V x) + l0 * pos (Wl - V x))
      - p.ρ * p.θ * (l1 * pos (V x - Wl) + h1 * pos (V x - Wh))
      + p.lam * p.θ₁ * (∫ y, pos (V y - V x) ∂P0) / p.m
      - p.lam * (1 - p.θ₁) * (∫ y, pos (V x - V y) ∂P1) / p.m
  lowValue : p.r * Wl = p.yl + p.γ * p.πh * (Wh - Wl)        -- (3.10), j = ℓ
      + p.ρ * p.m * (1 - p.θ) * (∫ x, pos (V x - Wl) ∂P0) / p.m
      - p.ρ * p.m * (1 - p.θ) * (∫ x, pos (Wl - V x) ∂P1) / p.m
  highValue : p.r * Wh = p.yh + p.γ * (1 - p.πh) * (Wl - Wh) -- (3.10), j = h
      + p.ρ * p.m * (1 - p.θ) * (∫ x, pos (V x - Wh) ∂P0) / p.m
      - p.ρ * p.m * (1 - p.θ) * (∫ x, pos (Wh - V x) ∂P1) / p.m
  flowLow : p.γ * ((1 - p.πh) * h1 - p.πh * l1)              -- (3.11)
      = p.ρ * l1 * P0.real {x | Wl < V x} - p.ρ * l0 * P1.real {x | V x ≤ Wl}
  flowHigh : p.γ * (p.πh * l0 - (1 - p.πh) * h0)             -- (3.12)
      = p.ρ * h0 * P1.real {x | V x ≤ Wh} - p.ρ * h1 * P0.real {x | Wh < V x}
  flowDealers : ∀ x : ℝ,                                     -- (3.13)
    p.lam / p.m * P1.real (Iic x) * (P0.real univ - P0.real (Iic x))
      = p.ρ * l1 * P0.real (Iic x ∩ {y | Wl < V y}) + p.ρ * h1 * P0.real (Iic x ∩ {y | Wh < V y})
        - (p.ρ * l0 * P1.real (Iic x ∩ {y | V y ≤ Wl}) + p.ρ * h0 * P1.real (Iic x ∩ {y | V y ≤ Wh}))

/-! ## The numbers -/

def P : Params :=
  { r := 1/20, γ := 1/10, ρ := 1, lam := 1, θ := 1/2, θ₁ := 1/2, πh := 1/10,
    m := 1/2, s := 146/265, yl := 0, yh := 1, xl := 3/5, xh := 31/50 }

/-! ## Reservation values: existence by contraction, with bounds -/

section Values

variable (l0 l1 h0 h1 : ℝ) (P0 P1 : Measure ℝ) [IsFiniteMeasure P0] [IsFiniteMeasure P1]

/-- Flow value of a dealer, constant outside the support. -/
def clamp (x : ℝ) : ℝ := max (3/5) (min x (31/50))

lemma clamp_mem (x : ℝ) : 3/5 ≤ clamp x ∧ clamp x ≤ 31/50 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma clamp_of_mem {x : ℝ} (hx : x ∈ Icc (3/5 : ℝ) (31/50)) : clamp x = x := by
  unfold clamp; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma clamp_cont : Continuous clamp := by unfold clamp; fun_prop

def buy (V : ℝ →ᵇ ℝ) (t : ℝ) : ℝ := ∫ y, pos (V y - t) ∂P0
def sell (V : ℝ →ᵇ ℝ) (t : ℝ) : ℝ := ∫ y, pos (t - V y) ∂P1

lemma int_pos (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ) :
    Integrable (fun y => pos (f y)) μ := by
  refine Integrable.of_bound (C := ‖f‖) ?_ ?_
  · exact (f.continuous.max continuous_const).aestronglyMeasurable
  · refine Eventually.of_forall (fun y => ?_)
    have := f.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at this ⊢
    have h1 := abs_le.1 this
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le h1.2 (norm_nonneg _)

lemma int_buy (V : ℝ →ᵇ ℝ) (t : ℝ) : Integrable (fun y => pos (V y - t)) P0 :=
  int_pos P0 (V - BoundedContinuousFunction.const ℝ t)
lemma int_sell (V : ℝ →ᵇ ℝ) (t : ℝ) : Integrable (fun y => pos (t - V y)) P1 :=
  int_pos P1 (BoundedContinuousFunction.const ℝ t - V)

lemma pos_mono {a b : ℝ} (h : a ≤ b) : pos a ≤ pos b := max_le_max h le_rfl
lemma pos_lip (a b : ℝ) (h : a ≤ b) : pos b - pos a ≤ b - a := by
  unfold pos
  rcases max_cases a 0 with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
    rcases max_cases b 0 with ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> rw [e1, e2] <;> linarith

lemma buy_mono {V V' : ℝ →ᵇ ℝ} (hV : ∀ y, V y ≤ V' y) {t t' : ℝ} (ht : t' ≤ t) :
    buy P0 V t ≤ buy P0 V' t' :=
  integral_mono (int_buy P0 V t) (int_buy P0 V' t') (fun y => pos_mono (by linarith [hV y]))
lemma sell_anti {V V' : ℝ →ᵇ ℝ} (hV : ∀ y, V y ≤ V' y) {t t' : ℝ} (ht : t' ≤ t) :
    sell P1 V' t' ≤ sell P1 V t :=
  integral_mono (int_sell P1 V' t') (int_sell P1 V t) (fun y => pos_mono (by linarith [hV y]))

lemma buy_lip (V : ℝ →ᵇ ℝ) {t t' : ℝ} (ht : t ≤ t') :
    buy P0 V t - buy P0 V t' ≤ P0.real univ * (t' - t) := by
  unfold buy
  rw [← integral_sub (int_buy P0 V t) (int_buy P0 V t')]
  calc ∫ y, (pos (V y - t) - pos (V y - t')) ∂P0 ≤ ∫ _, (t' - t) ∂P0 := by
        refine integral_mono ((int_buy P0 V t).sub (int_buy P0 V t')) (integrable_const _) (fun y => ?_)
        have := pos_lip (V y - t') (V y - t) (by linarith)
        simp only; linarith
    _ = P0.real univ * (t' - t) := by rw [integral_const, smul_eq_mul]

lemma sell_lip (V : ℝ →ᵇ ℝ) {t t' : ℝ} (ht : t ≤ t') :
    sell P1 V t' - sell P1 V t ≤ P1.real univ * (t' - t) := by
  unfold sell
  rw [← integral_sub (int_sell P1 V t') (int_sell P1 V t)]
  calc ∫ y, (pos (t' - V y) - pos (t - V y)) ∂P1 ≤ ∫ _, (t' - t) ∂P1 := by
        refine integral_mono ((int_sell P1 V t').sub (int_sell P1 V t)) (integrable_const _) (fun y => ?_)
        have := pos_lip (t - V y) (t' - V y) (by linarith)
        simp only; linarith
    _ = P1.real univ * (t' - t) := by rw [integral_const, smul_eq_mul]

lemma buy_cont (V : ℝ →ᵇ ℝ) : Continuous (buy P0 V) := by
  refine (LipschitzWith.of_dist_le_mul (K := (P0.real univ).toNNReal) (fun t t' => ?_)).continuous
  rw [Real.coe_toNNReal _ measureReal_nonneg, Real.dist_eq, Real.dist_eq]
  rcases le_total t t' with h | h
  · have h1 := buy_lip P0 V h
    have h2 := buy_mono P0 (V := V) (V' := V) (fun _ => le_rfl) h
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith : t - t' ≤ 0)]; linarith
  · have h1 := buy_lip P0 V h
    have h2 := buy_mono P0 (V := V) (V' := V) (fun _ => le_rfl) h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith : 0 ≤ t - t')]; linarith

lemma sell_cont (V : ℝ →ᵇ ℝ) : Continuous (sell P1 V) := by
  refine (LipschitzWith.of_dist_le_mul (K := (P1.real univ).toNNReal) (fun t t' => ?_)).continuous
  rw [Real.coe_toNNReal _ measureReal_nonneg, Real.dist_eq, Real.dist_eq]
  rcases le_total t t' with h | h
  · have h1 := sell_lip P1 V h
    have h2 := sell_anti P1 (V := V) (V' := V) (fun _ => le_rfl) h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : t - t' ≤ 0)]; linarith
  · have h1 := sell_lip P1 V h
    have h2 := sell_anti P1 (V := V) (V' := V) (fun _ => le_rfl) h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ t - t')]; linarith

/-- The dealer's net gain from search at own value `t` (right side of (3.9) without `x`), with
the numbers of `P` (ρθ = 1/2, λθ₁/m = λθ₀/m = 1). -/
def H (V : ℝ →ᵇ ℝ) (Wl Wh t : ℝ) : ℝ :=
  1/2 * (h0 * pos (Wh - t) + l0 * pos (Wl - t)) - 1/2 * (l1 * pos (t - Wl) + h1 * pos (t - Wh))
  + buy P0 V t - sell P1 V t

/-- One step: `t ↦ t + (flow - r t + gains)/10`. -/
def stepV (V : ℝ →ᵇ ℝ) (Wl Wh c t : ℝ) : ℝ := t + (c - 1/20 * t + H l0 l1 h0 h1 P0 P1 V Wl Wh t) / 10
def stepL (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ) : ℝ :=
  Wl + (0 - 1/20 * Wl + 1/100 * (Wh - Wl) + 1/2 * buy P0 V Wl - 1/2 * sell P1 V Wl) / 10
def stepH (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ) : ℝ :=
  Wh + (1 - 1/20 * Wh + 9/100 * (Wl - Wh) + 1/2 * buy P0 V Wh - 1/2 * sell P1 V Wh) / 10

structure Masses : Prop where
  h0n : 0 ≤ h0
  h1n : 0 ≤ h1
  l0n : 0 ≤ l0
  l1n : 0 ≤ l1
  cust : l0 + l1 + h0 + h1 = 1
  deal : P0.real univ + P1.real univ = 1/2

variable {l0 l1 h0 h1 P0 P1}

lemma stepV_mono (hm : Masses l0 l1 h0 h1 P0 P1) {V V' : ℝ →ᵇ ℝ} {Wl Wl' Wh Wh' c c' t t' : ℝ}
    (hV : ∀ y, V y ≤ V' y) (hl : Wl ≤ Wl') (hh : Wh ≤ Wh') (hc : c ≤ c') (ht : t ≤ t') :
    stepV l0 l1 h0 h1 P0 P1 V Wl Wh c t ≤ stepV l0 l1 h0 h1 P0 P1 V' Wl' Wh' c' t' := by
  obtain ⟨n0, n1, n2, n3, hc1, hd⟩ := hm
  -- first raise the other arguments at the old own value
  have s1 : stepV l0 l1 h0 h1 P0 P1 V Wl Wh c t ≤ stepV l0 l1 h0 h1 P0 P1 V' Wl' Wh' c' t := by
    unfold stepV H
    have a := mul_le_mul_of_nonneg_left (pos_mono (show Wh - t ≤ Wh' - t by linarith)) n0
    have b := mul_le_mul_of_nonneg_left (pos_mono (show Wl - t ≤ Wl' - t by linarith)) n2
    have d := mul_le_mul_of_nonneg_left (pos_mono (show t - Wl' ≤ t - Wl by linarith)) n3
    have e := mul_le_mul_of_nonneg_left (pos_mono (show t - Wh' ≤ t - Wh by linarith)) n1
    have f := buy_mono P0 hV (le_refl t)
    have g := sell_anti P1 hV (le_refl t)
    linarith
  -- then raise the own value
  have s2 : stepV l0 l1 h0 h1 P0 P1 V' Wl' Wh' c' t ≤ stepV l0 l1 h0 h1 P0 P1 V' Wl' Wh' c' t' := by
    unfold stepV H
    have q : ∀ u v : ℝ, u ≤ v → pos v - pos u ≤ v - u := pos_lip
    have a := mul_le_mul_of_nonneg_left (q (Wh' - t') (Wh' - t) (by linarith)) n0
    have b := mul_le_mul_of_nonneg_left (q (Wl' - t') (Wl' - t) (by linarith)) n2
    have d := mul_le_mul_of_nonneg_left (q (t - Wl') (t' - Wl') (by linarith)) n3
    have e := mul_le_mul_of_nonneg_left (q (t - Wh') (t' - Wh') (by linarith)) n1
    have f := buy_lip P0 V' ht
    have g := sell_lip P1 V' ht
    have tot : (l0 + l1 + h0 + h1) * (t' - t) = t' - t := by rw [hc1, one_mul]
    have tot2 : (P0.real univ + P1.real univ) * (t' - t) = 1/2 * (t' - t) := by rw [hd]
    nlinarith [a, b, d, e, f, g, tot, tot2]
  exact le_trans s1 s2

lemma stepW_mono (hm : Masses l0 l1 h0 h1 P0 P1) {V V' : ℝ →ᵇ ℝ} {Wl Wl' Wh Wh' : ℝ}
    (hV : ∀ y, V y ≤ V' y) (hl : Wl ≤ Wl') (hh : Wh ≤ Wh') :
    stepL P0 P1 V Wl Wh ≤ stepL P0 P1 V' Wl' Wh' ∧ stepH P0 P1 V Wl Wh ≤ stepH P0 P1 V' Wl' Wh' := by
  have hd := hm.deal
  have key : ∀ (u u' : ℝ), u ≤ u' → (1/2 * buy P0 V u - 1/2 * sell P1 V u) - 1/4 * (u' - u)
      ≤ 1/2 * buy P0 V' u' - 1/2 * sell P1 V' u' := by
    intro u u' hu
    have a := buy_lip P0 V hu
    have b := sell_lip P1 V hu
    have c := buy_mono P0 hV (le_refl u')
    have d := sell_anti P1 hV (le_refl u')
    have tot : (P0.real univ + P1.real univ) * (u' - u) = 1/2 * (u' - u) := by rw [hd]
    nlinarith
  have k1 := key Wl Wl' hl
  have k2 := key Wh Wh' hh
  constructor
  · unfold stepL; linarith
  · unfold stepH; linarith

lemma step_shift (V : ℝ →ᵇ ℝ) (Wl Wh c t d : ℝ) :
    stepV l0 l1 h0 h1 P0 P1 (V + BoundedContinuousFunction.const ℝ d) (Wl + d) (Wh + d) c (t + d)
      = stepV l0 l1 h0 h1 P0 P1 V Wl Wh c t + 199/200 * d ∧
    stepL P0 P1 (V + BoundedContinuousFunction.const ℝ d) (Wl + d) (Wh + d)
      = stepL P0 P1 V Wl Wh + 199/200 * d ∧
    stepH P0 P1 (V + BoundedContinuousFunction.const ℝ d) (Wl + d) (Wh + d)
      = stepH P0 P1 V Wl Wh + 199/200 * d := by
  have hb : ∀ u, buy P0 (V + BoundedContinuousFunction.const ℝ d) (u + d) = buy P0 V u := by
    intro u; unfold buy; congr 1; funext y; simp
  have hs : ∀ u, sell P1 (V + BoundedContinuousFunction.const ℝ d) (u + d) = sell P1 V u := by
    intro u; unfold sell; congr 1; funext y
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply]
    ring_nf
  have e : ∀ u v : ℝ, (u + d) - (v + d) = u - v := fun u v => by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold stepV H; rw [hb, hs, e, e, e, e]; ring
  · unfold stepL; rw [hb, hs]; ring
  · unfold stepH; rw [hb, hs]; ring

lemma H_cont (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ) : Continuous (H l0 l1 h0 h1 P0 P1 V Wl Wh) := by
  have := buy_cont P0 V
  have := sell_cont P1 V
  unfold H pos; fun_prop

lemma stepV_cont (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ) :
    Continuous (fun x => stepV l0 l1 h0 h1 P0 P1 V Wl Wh (clamp x) (V x)) := by
  have := (H_cont (l0 := l0) (l1 := l1) (h0 := h0) (h1 := h1) (P0 := P0) (P1 := P1) V Wl Wh).comp V.continuous
  have := clamp_cont
  unfold Function.comp at *
  unfold stepV; fun_prop

lemma stepV_bdd (hm : Masses l0 l1 h0 h1 P0 P1) (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ) :
    ∃ C, ∀ x, ‖stepV l0 l1 h0 h1 P0 P1 V Wl Wh (clamp x) (V x)‖ ≤ C := by
  set n := ‖V‖
  have hn : ∀ y, -n ≤ V y ∧ V y ≤ n := fun y => abs_le.1 (V.norm_coe_le_norm y)
  refine ⟨max |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (3/5) (-n)| |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (31/50) n|,
    fun x => ?_⟩
  have lo := stepV_mono hm (V := V) (V' := V) (fun _ => le_rfl) (le_refl Wl) (le_refl Wh)
    (clamp_mem x).1 (hn x).1
  have hi := stepV_mono hm (V := V) (V' := V) (fun _ => le_rfl) (le_refl Wl) (le_refl Wh)
    (clamp_mem x).2 (hn x).2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := (abs_le.1 (le_max_left |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (3/5) (-n)|
      |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (31/50) n|)).1
    linarith
  · have := (abs_le.1 (le_max_right |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (3/5) (-n)|
      |stepV l0 l1 h0 h1 P0 P1 V Wl Wh (31/50) n|)).2
    linarith

abbrev E := (ℝ →ᵇ ℝ) × ℝ × ℝ

def T (hm : Masses l0 l1 h0 h1 P0 P1) (U : E) : E :=
  (BoundedContinuousFunction.ofNormedAddCommGroup _ (stepV_cont (l0 := l0) (l1 := l1) (h0 := h0)
      (h1 := h1) (P0 := P0) (P1 := P1) U.1 U.2.1 U.2.2)
      (Classical.choose (stepV_bdd hm U.1 U.2.1 U.2.2))
      (Classical.choose_spec (stepV_bdd hm U.1 U.2.1 U.2.2)),
   stepL P0 P1 U.1 U.2.1 U.2.2, stepH P0 P1 U.1 U.2.1 U.2.2)

lemma T_apply (hm : Masses l0 l1 h0 h1 P0 P1) (U : E) (x : ℝ) :
    (T hm U).1 x = stepV l0 l1 h0 h1 P0 P1 U.1 U.2.1 U.2.2 (clamp x) (U.1 x) := rfl

lemma T_contr (hm : Masses l0 l1 h0 h1 P0 P1) : ContractingWith (199/200 : NNReal) (T hm) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul (fun U U' => ?_)⟩
  set d := dist U U' with hd
  have d0 : 0 ≤ d := dist_nonneg
  have h1' : dist U.1 U'.1 ≤ d := le_max_left _ _
  have h2' : dist U.2.1 U'.2.1 ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3' : dist U.2.2 U'.2.2 ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hv : ∀ x, U.1 x - U'.1 x ≤ d ∧ U'.1 x - U.1 x ≤ d := by
    intro x
    have := le_trans (BoundedContinuousFunction.dist_coe_le_dist x) h1'
    rw [Real.dist_eq, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  rw [Real.dist_eq, abs_le] at h2' h3'
  have one : ∀ A B : E, (∀ x, A.1 x ≤ B.1 x + d) → A.2.1 ≤ B.2.1 + d → A.2.2 ≤ B.2.2 + d →
      (∀ x, (T hm A).1 x ≤ (T hm B).1 x + 199/200 * d) ∧
      (T hm A).2.1 ≤ (T hm B).2.1 + 199/200 * d ∧ (T hm A).2.2 ≤ (T hm B).2.2 + 199/200 * d := by
    intro A B a1 a2 a3
    have hV : ∀ y, A.1 y ≤ (B.1 + BoundedContinuousFunction.const ℝ d) y := fun y => by simpa using a1 y
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [T_apply, T_apply]
      refine le_trans (stepV_mono hm hV a2 a3 le_rfl (a1 x)) (le_of_eq ?_)
      exact (step_shift B.1 B.2.1 B.2.2 (clamp x) (B.1 x) d).1
    · exact le_trans (stepW_mono hm hV a2 a3).1 (le_of_eq (step_shift (l0 := l0) (l1 := l1) (h0 := h0) (h1 := h1) B.1 B.2.1 B.2.2 0 0 d).2.1)
    · exact le_trans (stepW_mono hm hV a2 a3).2 (le_of_eq (step_shift (l0 := l0) (l1 := l1) (h0 := h0) (h1 := h1) B.1 B.2.1 B.2.2 0 0 d).2.2)
  have A := one U U' (fun x => by linarith [(hv x).1]) (by linarith [h2'.2]) (by linarith [h3'.2])
  have B := one U' U (fun x => by linarith [(hv x).2]) (by linarith [h2'.1]) (by linarith [h3'.1])
  have c : ((199/200 : NNReal) : ℝ) = 199/200 := by norm_num
  rw [c, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x; rw [Real.dist_eq, abs_le]
    constructor <;> linarith [A.1 x, B.1 x]
  · rw [Real.dist_eq, abs_le]; constructor <;> linarith [A.2.1, B.2.1]
  · rw [Real.dist_eq, abs_le]; constructor <;> linarith [A.2.2, B.2.2]

/-- A dealer value and customer values that solve the problem of a market with ONE dealer
type `c` (no gains between dealers). -/
def OneType (l0 l1 h0 h1 P0m P1m c v wl wh : ℝ) : Prop :=
  c - 1/20 * v + 1/2 * (h0 * pos (wh - v) + l0 * pos (wl - v))
      - 1/2 * (l1 * pos (v - wl) + h1 * pos (v - wh)) = 0 ∧
  0 - 1/20 * wl + 1/100 * (wh - wl) + 1/2 * (P0m * pos (v - wl)) - 1/2 * (P1m * pos (wl - v)) = 0 ∧
  1 - 1/20 * wh + 9/100 * (wl - wh) + 1/2 * (P0m * pos (v - wh)) - 1/2 * (P1m * pos (wh - v)) = 0

lemma const_fixed (c v wl wh : ℝ)
    (h : OneType l0 l1 h0 h1 (P0.real univ) (P1.real univ) c v wl wh) :
    stepV l0 l1 h0 h1 P0 P1 (BoundedContinuousFunction.const ℝ v) wl wh c v = v ∧
    stepL P0 P1 (BoundedContinuousFunction.const ℝ v) wl wh = wl ∧
    stepH P0 P1 (BoundedContinuousFunction.const ℝ v) wl wh = wh := by
  have hb : ∀ u, buy P0 (BoundedContinuousFunction.const ℝ v) u = P0.real univ * pos (v - u) := by
    intro u; simp [buy, integral_const]
  have hs : ∀ u, sell P1 (BoundedContinuousFunction.const ℝ v) u = P1.real univ * pos (u - v) := by
    intro u; simp [sell, integral_const]
  have z : pos (v - v) = 0 := by simp [pos]
  obtain ⟨a, b, d⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold stepV H; rw [hb, hs, z]; linear_combination a / 10
  · unfold stepL; rw [hb, hs]; linear_combination b / 10
  · unfold stepH; rw [hb, hs]; linear_combination d / 10

/-- Solution of (3.9)-(3.10) for the given distributions, lying between the one-type values at
the lowest and at the highest dealer type. -/
theorem values_exist (hm : Masses l0 l1 h0 h1 P0 P1) (va wla wha vb wlb whb : ℝ)
    (ha : OneType l0 l1 h0 h1 (P0.real univ) (P1.real univ) (3/5) va wla wha)
    (hb : OneType l0 l1 h0 h1 (P0.real univ) (P1.real univ) (31/50) vb wlb whb)
    (hab : va ≤ vb ∧ wla ≤ wlb ∧ wha ≤ whb) :
    ∃ U : E, (∀ x, va ≤ U.1 x ∧ U.1 x ≤ vb) ∧ (wla ≤ U.2.1 ∧ U.2.1 ≤ wlb) ∧
      (wha ≤ U.2.2 ∧ U.2.2 ≤ whb) ∧
      (∀ x, clamp x - 1/20 * U.1 x + H l0 l1 h0 h1 P0 P1 U.1 U.2.1 U.2.2 (U.1 x) = 0) ∧
      0 - 1/20 * U.2.1 + 1/100 * (U.2.2 - U.2.1) + 1/2 * buy P0 U.1 U.2.1 - 1/2 * sell P1 U.1 U.2.1 = 0 ∧
      1 - 1/20 * U.2.2 + 9/100 * (U.2.1 - U.2.2) + 1/2 * buy P0 U.1 U.2.2 - 1/2 * sell P1 U.1 U.2.2 = 0 := by
  have hc := T_contr hm
  let box : Set E := {U | (∀ x, va ≤ U.1 x ∧ U.1 x ≤ vb) ∧ (wla ≤ U.2.1 ∧ U.2.1 ≤ wlb) ∧
      (wha ≤ U.2.2 ∧ U.2.2 ≤ whb)}
  have closed : IsClosed box := by
    have e1 : IsClosed {U : E | ∀ x, va ≤ U.1 x ∧ U.1 x ≤ vb} := by
      rw [setOf_forall]
      refine isClosed_iInter (fun x => ?_)
      have c0 : Continuous (fun f : ℝ →ᵇ ℝ => f x) :=
        (LipschitzWith.of_dist_le_mul (K := 1) (fun f g => by
          simpa using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x)).continuous
      have c : Continuous (fun U : E => U.1 x) := c0.comp continuous_fst
      exact (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)
    have c2 : Continuous (fun U : E => U.2.1) := by fun_prop
    have c3 : Continuous (fun U : E => U.2.2) := by fun_prop
    exact e1.inter (((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const)).inter
      ((isClosed_le continuous_const c3).inter (isClosed_le c3 continuous_const)))
  have maps : MapsTo (T hm) box box := by
    intro U ⟨u1, u2, u3⟩
    have ca := const_fixed (P0 := P0) (P1 := P1) _ _ _ _ ha
    have cb := const_fixed (P0 := P0) (P1 := P1) _ _ _ _ hb
    have lo : ∀ y, (BoundedContinuousFunction.const ℝ va) y ≤ U.1 y := fun y => (u1 y).1
    have hi : ∀ y, U.1 y ≤ (BoundedContinuousFunction.const ℝ vb) y := fun y => (u1 y).2
    refine ⟨fun x => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [T_apply]
      exact le_of_eq_of_le ca.1.symm (stepV_mono hm lo u2.1 u3.1 (clamp_mem x).1 (u1 x).1)
    · rw [T_apply]
      exact le_of_le_of_eq (stepV_mono hm hi u2.2 u3.2 (clamp_mem x).2 (u1 x).2) cb.1
    · exact le_of_eq_of_le ca.2.1.symm (stepW_mono hm lo u2.1 u3.1).1
    · exact le_of_le_of_eq (stepW_mono hm hi u2.2 u3.2).1 cb.2.1
    · exact le_of_eq_of_le ca.2.2.symm (stepW_mono hm lo u2.1 u3.1).2
    · exact le_of_le_of_eq (stepW_mono hm hi u2.2 u3.2).2 cb.2.2
  let U0 : E := (BoundedContinuousFunction.const ℝ va, wla, wha)
  have h0box : U0 ∈ box :=
    ⟨fun _ => ⟨le_rfl, hab.1⟩, ⟨le_rfl, hab.2.1⟩, ⟨le_rfl, hab.2.2⟩⟩
  have mem : hc.fixedPoint (T hm) ∈ box :=
    closed.mem_of_tendsto (hc.tendsto_iterate_fixedPoint U0)
      (Eventually.of_forall (fun n => maps.iterate n h0box))
  have fp : T hm (hc.fixedPoint (T hm)) = hc.fixedPoint (T hm) := hc.fixedPoint_isFixedPt
  set U := hc.fixedPoint (T hm) with hU
  refine ⟨U, mem.1, mem.2.1, mem.2.2, fun x => ?_, ?_, ?_⟩
  · have := congrArg (fun W : E => W.1 x) fp
    simp only [T_apply, stepV] at this
    have e := clamp_cont
    linarith
  · have := congrArg (fun W : E => W.2.1) fp
    simp only [T, stepL] at this
    linarith
  · have := congrArg (fun W : E => W.2.2) fp
    simp only [T, stepH] at this
    linarith

/-- The value is strictly increasing in the flow value. -/
lemma value_strict (hm : Masses l0 l1 h0 h1 P0 P1) (V : ℝ →ᵇ ℝ) (Wl Wh : ℝ)
    (eq : ∀ x, clamp x - 1/20 * V x + H l0 l1 h0 h1 P0 P1 V Wl Wh (V x) = 0) :
    StrictMonoOn V (Icc (3/5 : ℝ) (31/50)) := by
  intro x hx y hy hxy
  by_contra h
  push Not at h
  have a1 : buy P0 V (V x) ≤ buy P0 V (V y) := buy_mono P0 (fun _ => le_rfl) h
  have a2 : sell P1 V (V y) ≤ sell P1 V (V x) := sell_anti P1 (fun _ => le_rfl) h
  have b1 := mul_le_mul_of_nonneg_left (pos_mono (show Wh - V x ≤ Wh - V y by linarith)) hm.h0n
  have b2 := mul_le_mul_of_nonneg_left (pos_mono (show Wl - V x ≤ Wl - V y by linarith)) hm.l0n
  have b3 := mul_le_mul_of_nonneg_left (pos_mono (show V y - Wl ≤ V x - Wl by linarith)) hm.l1n
  have b4 := mul_le_mul_of_nonneg_left (pos_mono (show V y - Wh ≤ V x - Wh by linarith)) hm.h1n
  have a := eq x
  have b := eq y
  rw [clamp_of_mem hx] at a
  rw [clamp_of_mem hy] at b
  unfold H at a b
  linarith

end Values

/-! ## Dealer distributions -/

/-- Mass of dealers with flow value below `x` (m times the uniform distribution). -/
def z (x : ℝ) : ℝ := 25 * (clamp x - 3/5)

lemma z_cont : Continuous z := by unfold z; have := clamp_cont; fun_prop
lemma z_mono : Monotone z := fun a b h => by
  unfold z clamp
  have := max_le_max (le_refl (3/5 : ℝ)) (min_le_min h (le_refl (31/50 : ℝ)))
  linarith
lemma z_range (x : ℝ) : 0 ≤ z x ∧ z x ≤ 1/2 := by
  unfold z; constructor <;> linarith [(clamp_mem x).1, (clamp_mem x).2]
lemma z_low {x : ℝ} (h : x ≤ 3/5) : z x = 0 := by
  have : clamp x = 3/5 := by
    unfold clamp; rw [max_eq_left]; exact le_trans (min_le_left _ _) h
  unfold z; rw [this]; ring
lemma z_high {x : ℝ} (h : 31/50 ≤ x) : z x = 1/2 := by
  have : clamp x = 31/50 := by
    unfold clamp; rw [min_eq_right h, max_eq_right (by norm_num)]
  unfold z; rw [this]; norm_num

/-- The measure whose distribution function is `g`. -/
def S (g : ℝ → ℝ) (hm : Monotone g) (hc : Continuous g) : StieltjesFunction ℝ :=
  { toFun := g, mono' := hm, right_continuous' := fun _ => hc.continuousWithinAt }

lemma S_Iic (g : ℝ → ℝ) (hm : Monotone g) (hc : Continuous g) (low : ∀ x ≤ (3/5 : ℝ), g x = 0)
    (x : ℝ) : (S g hm hc).measure (Iic x) = ENNReal.ofReal (g x) := by
  have t : Tendsto (S g hm hc) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (3/5 : ℝ)] with y hy
      exact (low y hy).symm)
  rw [(S g hm hc).measure_Iic t x, sub_zero]; rfl

lemma S_univ (g : ℝ → ℝ) (hm : Monotone g) (hc : Continuous g) (low : ∀ x ≤ (3/5 : ℝ), g x = 0)
    (M : ℝ) (high : ∀ x, (31/50 : ℝ) ≤ x → g x = M) :
    (S g hm hc).measure univ = ENNReal.ofReal M := by
  have t : Tendsto (S g hm hc) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (3/5 : ℝ)] with y hy
      exact (low y hy).symm)
  have u : Tendsto (S g hm hc) atTop (𝓝 M) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (31/50 : ℝ)] with y hy
      exact (high y hy).symm)
  rw [(S g hm hc).measure_univ t u, sub_zero]

def mF : Measure ℝ := (S z z_mono z_cont).measure
def F : Measure ℝ := (2 : ENNReal) • mF

lemma mF_Iic (x : ℝ) : mF (Iic x) = ENNReal.ofReal (z x) := S_Iic _ _ _ (fun _ => z_low) x
lemma mF_univ : mF univ = ENNReal.ofReal (1/2) := S_univ _ _ _ (fun _ => z_low) _ (fun _ => z_high)
instance : IsFiniteMeasure mF := ⟨by rw [mF_univ]; exact ENNReal.ofReal_lt_top⟩

lemma half_F : ENNReal.ofReal P.m • F = mF := by
  have : ENNReal.ofReal P.m * 2 = 1 := by
    have e : P.m = (2 : ℝ)⁻¹ := by norm_num [P]
    rw [e, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  unfold F; rw [smul_smul, this, one_smul]

lemma admissible : Admissible P F := by
  have hu : F univ = 1 := by
    unfold F
    rw [Measure.smul_apply, mF_univ, smul_eq_mul, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hP : IsProbabilityMeasure F := ⟨hu⟩
  have hI : ∀ x, F.real (Iic x) = 2 * z x := by
    intro x
    unfold F Measure.real
    rw [Measure.smul_apply, mF_Iic, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (z_range x).1]
    norm_num
  have hsupp : F (Icc P.xl P.xh)ᶜ = 0 := by
    have h1 : mF (Iic (31/50 : ℝ)) = ENNReal.ofReal (1/2) := by rw [mF_Iic, z_high le_rfl]
    have a : mF (Iic (3/5 : ℝ)) = 0 := by rw [mF_Iic, z_low le_rfl, ENNReal.ofReal_zero]
    have b : mF (Iic (31/50 : ℝ))ᶜ = 0 := by
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _), mF_univ, h1, tsub_self]
    have : mF (Icc (3/5 : ℝ) (31/50))ᶜ = 0 := by
      refine measure_mono_null (t := Iic (3/5) ∪ (Iic (31/50 : ℝ))ᶜ) ?_ (measure_union_null a b)
      intro y hy
      by_cases c : y ≤ 3/5
      · exact Or.inl c
      · refine Or.inr (fun d => hy ⟨le_of_lt (not_le.1 c), d⟩)
    have e : Icc P.xl P.xh = Icc (3/5 : ℝ) (31/50) := rfl
    unfold F; rw [Measure.smul_apply, e, this, smul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, hsupp, ?_⟩
  all_goals try (norm_num [P]; done)
  have : (fun x => F.real (Iic x)) = fun x => 2 * z x := funext hI
  rw [this]; have := z_cont; fun_prop

/-! ## Equilibrium 1: no dealer is dormant -/

/-- Right side of the quadratic (3.16c) of the paper: mass of dealer owners below `x`,
as a function of the mass `w` of all dealers below `x`; here σ = 1/2, m₀ = 1/10. -/
def G (w : ℝ) : ℝ :=
  (-(1/10 - w + 9/212) + Real.sqrt ((1/10 - w + 9/212)^2 + 4 * (9/265) * w)) / 2

lemma G_quad (w : ℝ) (hw : 0 ≤ w) : G w ^ 2 + (1/10 - w + 9/212) * G w - 9/265 * w = 0 := by
  have := Real.sq_sqrt (show 0 ≤ (1/10 - w + 9/212 : ℝ)^2 + 4 * (9/265) * w by positivity)
  unfold G; linear_combination this / 4

lemma G_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ G w := by
  have : |1/10 - w + 9/212| ≤ Real.sqrt ((1/10 - w + 9/212)^2 + 4 * (9/265) * w) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  unfold G; linarith [le_abs_self (1/10 - w + 9/212 : ℝ)]

lemma G_le (w : ℝ) (hw : 0 ≤ w) : G w ≤ w := by
  have q := G_quad w hw
  have n := G_nonneg w hw
  by_contra h
  push Not at h
  nlinarith

lemma G_zero : G 0 = 0 := le_antisymm (G_le 0 le_rfl) (G_nonneg 0 le_rfl)

lemma G_half : G (1/2) = 2/5 := by
  have : Real.sqrt ((1/10 - 1/2 + 9/212 : ℝ)^2 + 4 * (9/265) * (1/2)) = 2/5 + (2/5 + (1/10 - 1/2 + 9/212)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  unfold G; rw [this]; norm_num

/-- Owners and non-owners below `x` both increase with `x`. -/
lemma G_step (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : G u ≤ G v ∧ G v - G u ≤ v - u := by
  have hv : 0 ≤ v := le_trans hu huv
  have a := G_quad u hu
  have b := G_quad v hv
  have na := G_nonneg u hu
  have nb := G_nonneg v hv
  have la := G_le u hu
  have lb := G_le v hv
  set p := G u
  set q := G v
  -- q is the only nonnegative root of t ↦ t² + (c - v)t - (9/265)v
  have root : ∀ t, 0 ≤ t → t^2 + (1/10 - v + 9/212) * t - 9/265 * v ≤ 0 → t ≤ q := by
    intro t ht h
    by_contra c
    push Not at c
    have pr : (t - q) * (t + q + (1/10 - v + 9/212)) ≤ 0 := by nlinarith
    have s : t + q + (1/10 - v + 9/212) ≤ 0 := by
      by_contra s
      push Not at s
      nlinarith [mul_pos (sub_pos.2 c) s]
    have : q * (q + (1/10 - v + 9/212)) = 9/265 * v := by linear_combination b
    have hq : q + (1/10 - v + 9/212) ≤ 0 := by linarith
    have : v = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos nb hq]
    subst this; linarith
  have up : ∀ t, 0 ≤ t + (1/10 - v + 9/212) → 0 ≤ t → 0 ≤ t^2 + (1/10 - v + 9/212) * t - 9/265 * v →
      q ≤ t := by
    intro t hs ht h
    by_contra c
    push Not at c
    have pr : 0 ≤ (t - q) * (t + q + (1/10 - v + 9/212)) := by nlinarith
    have : 0 < (q - t) * (t + q + (1/10 - v + 9/212)) :=
      mul_pos (sub_pos.2 c) (by linarith)
    nlinarith
  constructor
  · exact root p na (by nlinarith [mul_nonneg na (sub_nonneg.2 huv)])
  · -- shift the root by v - u
    have key : (1/10 - u + 9/212) + p - 9/265 ≥ 0 := by
      rcases eq_or_lt_of_le na with h | h
      · have : u = 0 := by rw [← h] at a; linarith
        rw [this]; linarith
      · have e : p * (p + (1/10 - u + 9/212)) = 9/265 * u := by linear_combination a
        have : p * (9/265) ≤ p * (p + (1/10 - u + 9/212)) := by rw [e]; nlinarith
        have := le_of_mul_le_mul_left this h
        linarith
    have := up (p + (v - u)) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg (sub_nonneg.2 huv) key])
    linarith

lemma G_cont : Continuous G := by unfold G; fun_prop

def g1 (x : ℝ) : ℝ := G (z x)
def g0 (x : ℝ) : ℝ := z x - G (z x)
lemma g1_mono : Monotone g1 := fun a b h => (G_step _ _ (z_range a).1 (z_mono h)).1
lemma g0_mono : Monotone g0 := fun a b h => by
  have := (G_step _ _ (z_range a).1 (z_mono h)).2
  unfold g0; linarith
lemma g1_cont : Continuous g1 := G_cont.comp z_cont
lemma g0_cont : Continuous g0 := z_cont.sub g1_cont
lemma g1_low (x : ℝ) (h : x ≤ 3/5) : g1 x = 0 := by unfold g1; rw [z_low h, G_zero]
lemma g0_low (x : ℝ) (h : x ≤ 3/5) : g0 x = 0 := by unfold g0; rw [z_low h, G_zero, sub_zero]

def Q1 : Measure ℝ := (S g1 g1_mono g1_cont).measure
def Q0 : Measure ℝ := (S g0 g0_mono g0_cont).measure

lemma Q1_univ : Q1 univ = ENNReal.ofReal (2/5) :=
  S_univ _ _ _ g1_low _ (fun x h => by unfold g1; rw [z_high h, G_half])
lemma Q0_univ : Q0 univ = ENNReal.ofReal (1/10) :=
  S_univ _ _ _ g0_low _ (fun x h => by unfold g0; rw [z_high h, G_half]; norm_num)
instance : IsFiniteMeasure Q1 := ⟨by rw [Q1_univ]; exact ENNReal.ofReal_lt_top⟩
instance : IsFiniteMeasure Q0 := ⟨by rw [Q0_univ]; exact ENNReal.ofReal_lt_top⟩

lemma Q1_real_univ : Q1.real univ = 2/5 := by
  rw [Measure.real, Q1_univ, ENNReal.toReal_ofReal (by norm_num)]
lemma Q0_real_univ : Q0.real univ = 1/10 := by
  rw [Measure.real, Q0_univ, ENNReal.toReal_ofReal (by norm_num)]
lemma Q1_real (x : ℝ) : Q1.real (Iic x) = g1 x := by
  have : 0 ≤ g1 x := G_nonneg _ (z_range x).1
  rw [Measure.real, Q1, S_Iic _ _ _ g1_low, ENNReal.toReal_ofReal this]
lemma Q0_real (x : ℝ) : Q0.real (Iic x) = g0 x := by
  have : 0 ≤ g0 x := sub_nonneg.2 (G_le _ (z_range x).1)
  rw [Measure.real, Q0, S_Iic _ _ _ g0_low, ENNReal.toReal_ofReal this]

lemma Q_sum : Q0 + Q1 = mF := by
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  have h0 : 0 ≤ g0 a := sub_nonneg.2 (G_le _ (z_range a).1)
  have h1 : 0 ≤ g1 a := G_nonneg _ (z_range a).1
  rw [Measure.add_apply, Q0, Q1, S_Iic _ _ _ g0_low, S_Iic _ _ _ g1_low, mF_Iic,
    ← ENNReal.ofReal_add h0 h1]
  congr 1; unfold g0 g1; ring

/-- All dealers active: every dealer's value lies strictly between the two customer values. -/
theorem equilibrium_active :
    ∃ (V : ℝ → ℝ) (Wl Wh : ℝ), (∀ x, Wl < V x ∧ V x < Wh) ∧
      IsEquilibrium P F (441/530) (18/265) (9/530) (22/265) Q0 Q1 V Wl Wh := by
  have hm : Masses (441/530) (18/265) (9/530) (22/265) Q0 Q1 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by rw [Q0_real_univ, Q1_real_univ]; norm_num⟩
  have one : ∀ c v wl wh : ℝ, wl ≤ v → v ≤ wh →
      c - 1/20 * v + 1/2 * (9/530 * (wh - v)) - 1/2 * (18/265 * (v - wl)) = 0 →
      0 - 1/20 * wl + 1/100 * (wh - wl) + 1/2 * (1/10 * (v - wl)) = 0 →
      1 - 1/20 * wh + 9/100 * (wl - wh) - 1/2 * (2/5 * (wh - v)) = 0 →
      OneType (441/530) (18/265) (9/530) (22/265) (Q0.real univ) (Q1.real univ) c v wl wh := by
    intro c v wl wh a b e1 e2 e3
    have p1 : pos (wh - v) = wh - v := max_eq_left (by linarith)
    have p2 : pos (wl - v) = 0 := max_eq_right (by linarith)
    have p3 : pos (v - wl) = v - wl := max_eq_left (by linarith)
    have p4 : pos (v - wh) = 0 := max_eq_right (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [p1, p2, p3, p4, Q0_real_univ, Q1_real_univ] <;> linarith
  have ha := one (3/5) (49128/5309) (27028/5309) (51668/5309) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := one (31/50) (253378/26545) (139168/26545) (263958/26545) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U, uV, uL, uH, eV, eL, eH⟩ :=
    values_exist hm _ _ _ _ _ _ ha hb ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨V, Wl, Wh⟩ := U
  simp only at uV uL uH eV eL eH
  have low : ∀ x, Wl < V x := fun x => lt_of_le_of_lt uL.2 (lt_of_lt_of_le (by norm_num) (uV x).1)
  have high : ∀ x, V x < Wh := fun x => lt_of_le_of_lt (uV x).2 (lt_of_lt_of_le (by norm_num) uH.1)
  have WW : Wl < Wh := lt_trans (low 0) (high 0)
  have s1 : {x | Wl < V x} = univ := eq_univ_of_forall low
  have s2 : {x | V x ≤ Wl} = ∅ := eq_empty_of_forall_notMem (fun x => not_le.2 (low x))
  have s3 : {x | V x ≤ Wh} = univ := eq_univ_of_forall (fun x => (high x).le)
  have s4 : {x | Wh < V x} = ∅ := eq_empty_of_forall_notMem (fun x => not_lt.2 (high x).le)
  refine ⟨V, Wl, Wh, fun x => ⟨low x, high x⟩, ?_⟩
  refine
    { nonneg := by norm_num
      low := by norm_num [P]
      high := by norm_num [P]
      dealers := by rw [half_F, Q_sum]
      clearing := by rw [Q1_real_univ]; norm_num [P]
      mono := value_strict hm V Wl Wh eV
      customerMono := WW
      dealerValue := ?_
      lowValue := ?_
      highValue := ?_
      flowLow := by rw [s1, s2, Q0_real_univ, measureReal_empty]; norm_num [P]
      flowHigh := by rw [s3, s4, Q1_real_univ, measureReal_empty]; norm_num [P]
      flowDealers := ?_ }
  · intro x hx
    have e := eV x
    rw [clamp_of_mem hx] at e
    unfold H buy sell at e
    simp only [P]
    linear_combination -e
  · have e := eL
    unfold buy sell at e
    simp only [P]
    linear_combination -e
  · have e := eH
    unfold buy sell at e
    simp only [P]
    linear_combination -e
  · intro x
    simp only [s1, s2, s3, s4, inter_univ, inter_empty, measureReal_empty]
    rw [Q0_real_univ, Q0_real, Q1_real]
    have q := G_quad (z x) (z_range x).1
    simp only [P, g0, g1]
    linear_combination 2 * q

/-! ## Equilibrium 2: every dealer holds the asset and nobody sells -/

theorem equilibrium_dormant :
    ∃ (V : ℝ → ℝ) (Wl Wh : ℝ), (∀ x, Wh < V x) ∧
      IsEquilibrium P F (4527/5300) (243/5300) (503/5300) (27/5300) 0 mF V Wl Wh := by
  have mFr : mF.real univ = 1/2 := by
    rw [Measure.real, mF_univ, ENNReal.toReal_ofReal (by norm_num)]
  have hm : Masses (4527/5300) (243/5300) (503/5300) (27/5300) 0 mF :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by rw [mFr]; simp⟩
  have one : ∀ c v : ℝ, 8 ≤ v →
      c - 1/20 * v - 1/2 * (243/5300 * (v - 4/3) + 27/5300 * (v - 8)) = 0 →
      OneType (4527/5300) (243/5300) (503/5300) (27/5300) ((0 : Measure ℝ).real univ)
        (mF.real univ) c v (4/3) 8 := by
    intro c v a e
    have p1 : pos (8 - v) = 0 := max_eq_right (by linarith)
    have p2 : pos (4/3 - v) = 0 := max_eq_right (by linarith)
    have p3 : pos (v - 4/3) = v - 4/3 := max_eq_left (by linarith)
    have p4 : pos (v - 8) = v - 8 := max_eq_left (by linarith)
    have z0 : (0 : Measure ℝ).real univ = 0 := by simp
    refine ⟨?_, ?_, ?_⟩
    · simp only [p1, p2, p3, p4]; linarith
    · simp only [p2, z0]; norm_num
    · simp only [p1, z0]; norm_num
  have ha := one (3/5) (((3/5) + 27/530) / (1/20 + 27/1060))
    (by norm_num) (by norm_num)
  have hb := one (31/50) (((31/50) + 27/530) / (1/20 + 27/1060))
    (by norm_num) (by norm_num)
  obtain ⟨U, uV, uL, uH, eV, eL, eH⟩ :=
    values_exist hm _ _ _ _ _ _ ha hb ⟨by norm_num, le_rfl, le_rfl⟩
  obtain ⟨V, Wl, Wh⟩ := U
  simp only at uV uL uH eV eL eH
  have eWl : Wl = 4/3 := le_antisymm uL.2 uL.1
  have eWh : Wh = 8 := le_antisymm uH.2 uH.1
  have high : ∀ x, Wh < V x := fun x => by
    rw [eWh]; exact lt_of_lt_of_le (by norm_num) (uV x).1
  have low : ∀ x, Wl < V x := fun x => lt_trans (by rw [eWl, eWh]; norm_num) (high x)
  have WW : Wl < Wh := by rw [eWl, eWh]; norm_num
  have s2 : {x | V x ≤ Wl} = ∅ := eq_empty_of_forall_notMem (fun x => not_le.2 (low x))
  have s3 : {x | V x ≤ Wh} = ∅ := eq_empty_of_forall_notMem (fun x => not_le.2 (high x))
  refine ⟨V, Wl, Wh, high, ?_⟩
  refine
    { nonneg := by norm_num
      low := by norm_num [P]
      high := by norm_num [P]
      dealers := by rw [half_F, zero_add]
      clearing := by rw [mFr]; norm_num [P]
      mono := value_strict hm V Wl Wh eV
      customerMono := WW
      dealerValue := ?_
      lowValue := ?_
      highValue := ?_
      flowLow := by rw [s2, measureReal_empty]; simp [P]; norm_num
      flowHigh := by rw [s3, measureReal_empty]; simp [P]; norm_num
      flowDealers := by
        intro x
        rw [s2, s3, inter_empty, measureReal_empty]
        simp }
  · intro x hx
    have e := eV x
    rw [clamp_of_mem hx] at e
    unfold H buy sell at e
    simp only [P]
    linear_combination -e
  · have e := eL
    unfold buy sell at e
    simp only [P]
    linear_combination -e
  · have e := eH
    unfold buy sell at e
    simp only [P]
    linear_combination -e

/-! ## The answer -/

/-- The steady-state equilibrium of Hugonnier, Lester and Weill is NOT unique in general:
there are admissible parameters with two equilibria in which dealers hold different amounts
of the asset (2/5 against 1/2). -/
theorem not_unique :
    ∃ (p : Params) (F : Measure ℝ), Admissible p F ∧
      ∃ (l0 l1 h0 h1 : ℝ) (P0 P1 : Measure ℝ) (V : ℝ → ℝ) (Wl Wh : ℝ)
        (l0' l1' h0' h1' : ℝ) (P0' P1' : Measure ℝ) (V' : ℝ → ℝ) (Wl' Wh' : ℝ),
        IsEquilibrium p F l0 l1 h0 h1 P0 P1 V Wl Wh ∧
        IsEquilibrium p F l0' l1' h0' h1' P0' P1' V' Wl' Wh' ∧
        P1.real univ ≠ P1'.real univ := by
  obtain ⟨V, Wl, Wh, _, e⟩ := equilibrium_active
  obtain ⟨V', Wl', Wh', _, e'⟩ := equilibrium_dormant
  refine ⟨P, F, admissible, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, e', ?_⟩
  have mFr : mF.real univ = 1/2 := by
    rw [Measure.real, mF_univ, ENNReal.toReal_ofReal (by norm_num)]
  rw [Q1_real_univ, mFr]; norm_num

end HLW

#print axioms HLW.not_unique
#print axioms HLW.equilibrium_active
#print axioms HLW.equilibrium_dormant
