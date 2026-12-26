/-
TWO EQUILIBRIA WHICH BOTH HAVE TRADE between dealers and customers.

Hugonnier, Lester, Weill, "Frictional intermediation in over-the-counter markets", Review of
Economic Studies 87(3), 2020, p. 1444: is the steady-state equilibrium unique?

Parameters: r = 1/20, γ = 1/10, ρ = 1, λ = 1, θ = 1/2, θ₁ = θ₀ = 1/2, π_h = 1/10,
π_ℓ = 9/10, m = 1/2, s = 146/265, y_ℓ = 0, y_h = 1, as in ../Main.lean.

F is NOT the uniform law of ../Main.lean. It is a continuous distribution chosen for the purpose,
with full support on a narrow interval [X 0, X (1/2)] inside [3/5, 31/50]; it is built before
"The distribution of dealer types" below. For the uniform F on [3/5, 31/50] a second equilibrium
with trade is computed numerically only and is not proved here.

The model and the existence of reservation values are copied from ../Main.lean.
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


/-! ## Distribution functions on the dealer's rank

A dealer of rank `w ∈ [0, 1/2]` is the one below whom lies the mass `w` of dealers (m = 1/2).
Measures on ranks are given by their distribution functions. -/

def cl (w : ℝ) : ℝ := max 0 (min w (1/2))
lemma cl_cont : Continuous cl := by unfold cl; fun_prop
lemma cl_mono : Monotone cl := fun a b h => max_le_max le_rfl (min_le_min h le_rfl)
lemma cl_range (w : ℝ) : 0 ≤ cl w ∧ cl w ≤ 1/2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
lemma cl_of {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1/2) : cl w = w := by
  unfold cl; rw [min_eq_left h1, max_eq_right h0]
lemma cl_low {w : ℝ} (h : w ≤ 0) : cl w = 0 := max_eq_left (le_trans (min_le_left _ _) h)
lemma cl_high {w : ℝ} (h : 1/2 ≤ w) : cl w = 1/2 := by
  unfold cl; rw [min_eq_right h, max_eq_right (by norm_num)]

/-- A distribution function on ranks. -/
structure Dist where
  g : ℝ → ℝ
  mono : Monotone g
  cont : Continuous g
  zero : g 0 = 0

def Dist.st (d : Dist) : StieltjesFunction ℝ :=
  { toFun := fun w => d.g (cl w), mono' := fun _ _ h => d.mono (cl_mono h),
    right_continuous' := fun _ => (d.cont.comp cl_cont).continuousWithinAt }

def Dist.μ (d : Dist) : Measure ℝ := d.st.measure

lemma Dist.nonneg (d : Dist) (w : ℝ) : 0 ≤ d.g (cl w) := by
  have := d.mono (cl_range w).1; rwa [d.zero] at this

lemma Dist.bot (d : Dist) : Tendsto d.st atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with w hw
    show (0 : ℝ) = d.g (cl w)
    rw [cl_low hw, d.zero])
lemma Dist.top (d : Dist) : Tendsto d.st atTop (𝓝 (d.g (1/2))) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1/2 : ℝ)] with w hw
    show d.g (1/2) = d.g (cl w)
    rw [cl_high hw])

lemma Dist.Iic (d : Dist) (w : ℝ) : d.μ (Set.Iic w) = ENNReal.ofReal (d.g (cl w)) := by
  unfold Dist.μ; rw [d.st.measure_Iic d.bot w, sub_zero]; rfl
lemma Dist.univ (d : Dist) : d.μ Set.univ = ENNReal.ofReal (d.g (1/2)) := by
  unfold Dist.μ; rw [d.st.measure_univ d.bot d.top, sub_zero]
instance (d : Dist) : IsFiniteMeasure d.μ := ⟨by rw [d.univ]; exact ENNReal.ofReal_lt_top⟩

lemma Dist.total_nonneg (d : Dist) : 0 ≤ d.g (1/2) := by
  have := d.nonneg (1/2); rwa [cl_high le_rfl] at this
lemma Dist.real_univ (d : Dist) : d.μ.real Set.univ = d.g (1/2) := by
  rw [Measure.real, d.univ, ENNReal.toReal_ofReal d.total_nonneg]
lemma Dist.real_Iic (d : Dist) (w : ℝ) : d.μ.real (Set.Iic w) = d.g (cl w) := by
  rw [Measure.real, d.Iic, ENNReal.toReal_ofReal (d.nonneg w)]

lemma Dist.ae_supp (d : Dist) : ∀ᵐ w ∂d.μ, 0 < w ∧ w ≤ 1/2 := by
  have a : d.μ (Set.Iic 0) = 0 := by rw [d.Iic, cl_low le_rfl, d.zero, ENNReal.ofReal_zero]
  have b : d.μ (Set.Iic (1/2))ᶜ = 0 := by
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), d.univ, d.Iic, cl_high le_rfl, tsub_self]
  rw [ae_iff]
  refine measure_mono_null (t := Set.Iic 0 ∪ (Set.Iic (1/2 : ℝ))ᶜ) ?_ (measure_union_null a b)
  intro w hw
  by_cases c : w ≤ 0
  · exact Or.inl c
  · exact Or.inr (fun h => hw ⟨not_le.1 c, h⟩)

/-! ## The quadratic (3.16c) -/

/-- Root of p² + (c - w) p - d w = 0: mass of owners among the mass `w` of lowest dealers, with
c = m₀ + σ(μ_ℓ1 + μ_h0), d = σ μ_ℓ1, σ = 1/2. -/
def G (c d w : ℝ) : ℝ := (-(c - w) + Real.sqrt ((c - w)^2 + 4 * d * w)) / 2

lemma G_quad (c d w : ℝ) (hd : 0 < d) (hw : 0 ≤ w) : G c d w ^ 2 + (c - w) * G c d w - d * w = 0 := by
  have := Real.sq_sqrt (show 0 ≤ (c - w)^2 + 4 * d * w by positivity)
  unfold G; linear_combination this / 4

lemma G_nonneg (c d w : ℝ) (hd : 0 < d) (hw : 0 ≤ w) : 0 ≤ G c d w := by
  have : |c - w| ≤ Real.sqrt ((c - w)^2 + 4 * d * w) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hd.le hw])
  unfold G; linarith [le_abs_self (c - w)]

lemma G_le (c d w : ℝ) (hd : 0 < d) (hdc : d ≤ c) (hw : 0 ≤ w) : G c d w ≤ w := by
  have q := G_quad c d w hd hw
  have n := G_nonneg c d w hd hw
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_right hdc hw, mul_nonneg hw (sub_nonneg.2 h.le)]

lemma G_zero (c d : ℝ) (hd : 0 < d) (hdc : d ≤ c) : G c d 0 = 0 :=
  le_antisymm (G_le c d 0 hd hdc le_rfl) (G_nonneg c d 0 hd le_rfl)

lemma G_step (c d u v : ℝ) (hd : 0 < d) (hdc : d ≤ c) (hu : 0 ≤ u) (huv : u ≤ v) :
    G c d u ≤ G c d v ∧ G c d v - G c d u ≤ v - u := by
  have hv : 0 ≤ v := le_trans hu huv
  have a := G_quad c d u hd hu
  have b := G_quad c d v hd hv
  have na := G_nonneg c d u hd hu
  have nb := G_nonneg c d v hd hv
  have la := G_le c d u hd hdc hu
  have lb := G_le c d v hd hdc hv
  set p := G c d u
  set q := G c d v
  have root : ∀ t, 0 ≤ t → t^2 + (c - v) * t - d * v ≤ 0 → t ≤ q := by
    intro t ht h
    by_contra k
    push Not at k
    have pr : (t - q) * (t + q + (c - v)) ≤ 0 := by nlinarith
    have s : t + q + (c - v) ≤ 0 := by
      by_contra s
      push Not at s
      nlinarith [mul_pos (sub_pos.2 k) s]
    have e : q * (q + (c - v)) = d * v := by linear_combination b
    have hq : q + (c - v) ≤ 0 := by linarith
    have : v = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos nb hq]
    subst this; linarith
  have up : ∀ t, 0 ≤ t + (c - v) → 0 ≤ t → 0 ≤ t^2 + (c - v) * t - d * v → q ≤ t := by
    intro t hs ht h
    by_contra k
    push Not at k
    have : 0 < (q - t) * (t + q + (c - v)) := mul_pos (sub_pos.2 k) (by linarith)
    nlinarith
  constructor
  · exact root p na (by nlinarith [mul_nonneg na (sub_nonneg.2 huv)])
  · have key : (c - u) + p - d ≥ 0 := by
      rcases eq_or_lt_of_le na with h | h
      · have : u = 0 := by
          rw [← h] at a
          have : d * u = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left hd.ne'
        rw [this]; linarith
      · have e : p * (p + (c - u)) = d * u := by linear_combination a
        have : p * d ≤ p * (p + (c - u)) := by
          rw [e, mul_comm p d]; exact mul_le_mul_of_nonneg_left la hd.le
        have := le_of_mul_le_mul_left this h
        linarith
    have := up (p + (v - u)) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg (sub_nonneg.2 huv) key])
    linarith

lemma G_cont (c d : ℝ) : Continuous (G c d) := by unfold G; fun_prop

/-! ## The four distributions on ranks -/

/-- All ranks (the dealers as a whole, mass 1/2). -/
def dAll : Dist := ⟨fun w => w, fun _ _ h => h, continuous_id, rfl⟩

lemma hdA : (0:ℝ) < 9/265 ∧ (9/265 : ℝ) ≤ 151/1060 := by norm_num
lemma hdC : (0:ℝ) < 141/5300 ∧ (141/5300 : ℝ) ≤ 93/1060 := by norm_num

/-- Equilibrium A (nobody dormant): owners and non-owners. -/
def A1 : Dist :=
  { g := fun w => G (151/1060) (9/265) (max w 0)
    mono := fun a b h => (G_step _ _ _ _ hdA.1 hdA.2 (le_max_right _ _) (max_le_max h le_rfl)).1
    cont := (G_cont _ _).comp (continuous_id.max continuous_const)
    zero := by rw [max_self]; exact G_zero _ _ hdA.1 hdA.2 }
def A0 : Dist :=
  { g := fun w => max w 0 - G (151/1060) (9/265) (max w 0)
    mono := fun a b h => by
      have := (G_step _ _ _ _ hdA.1 hdA.2 (le_max_right a 0) (max_le_max h le_rfl)).2
      linarith
    cont := (continuous_id.max continuous_const).sub ((G_cont _ _).comp (continuous_id.max continuous_const))
    zero := by rw [max_self, G_zero _ _ hdA.1 hdA.2, sub_zero] }

/-- Rank of the last dealer who sells, in equilibrium C (m₀ + m₁). -/
def M : ℝ := 359/10900

def part (w : ℝ) : ℝ := max (min w M) 0
lemma part_mono : Monotone part := fun _ _ h => max_le_max (min_le_min h le_rfl) le_rfl
lemma part_cont : Continuous part := (continuous_id.min continuous_const).max continuous_const
lemma part_nonneg (w : ℝ) : 0 ≤ part w := le_max_right _ _
lemma part_zero : part 0 = 0 := by norm_num [part, M]

/-- Equilibrium C: dealers above rank `M` hold the asset and never sell. -/
def C1 : Dist :=
  { g := fun w => G (93/1060) (141/5300) (part w) + max (w - M) 0
    mono := fun a b h => add_le_add
      (G_step _ _ _ _ hdC.1 hdC.2 (part_nonneg _) (part_mono h)).1
      (max_le_max (by linarith) le_rfl)
    cont := ((G_cont _ _).comp part_cont).add ((continuous_id.sub continuous_const).max continuous_const)
    zero := by rw [part_zero, G_zero _ _ hdC.1 hdC.2]; norm_num [M] }
def C0 : Dist :=
  { g := fun w => part w - G (93/1060) (141/5300) (part w)
    mono := fun a b h => by
      have := (G_step _ _ _ _ hdC.1 hdC.2 (part_nonneg a) (part_mono h)).2
      linarith
    cont := part_cont.sub ((G_cont _ _).comp part_cont)
    zero := by rw [part_zero, G_zero _ _ hdC.1 hdC.2, sub_zero] }

lemma G_A : G (151/1060) (9/265) (1/2) = 2/5 := by
  have : Real.sqrt ((151/1060 - 1/2 : ℝ)^2 + 4 * (9/265) * (1/2)) = 2 * (2/5) + (151/1060 - 1/2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  unfold G; rw [this]; norm_num

lemma G_C : G (93/1060) (141/5300) M = 141/10900 := by
  have : Real.sqrt ((93/1060 - M)^2 + 4 * (141/5300) * M) = 2 * (141/10900) + (93/1060 - M) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num [M]) (by norm_num [M])]; norm_num [M]
  unfold G; rw [this]; ring

lemma A1_total : A1.g (1/2) = 2/5 := by
  show G _ _ (max (1/2 : ℝ) 0) = _
  rw [max_eq_left (by norm_num), G_A]
lemma A0_total : A0.g (1/2) = 1/10 := by
  show max (1/2 : ℝ) 0 - G _ _ (max (1/2 : ℝ) 0) = _
  rw [max_eq_left (by norm_num), G_A]; norm_num
lemma part_high {w : ℝ} (h : M ≤ w) : part w = M := by
  unfold part; rw [min_eq_right h, max_eq_left (by norm_num [M])]
lemma C0_total : C0.g (1/2) = 1/50 := by
  show part (1/2) - G _ _ (part (1/2)) = _
  rw [part_high (by norm_num [M]), G_C]; norm_num [M]
lemma C1_total : C1.g (1/2) = 12/25 := by
  show G _ _ (part (1/2)) + max ((1/2 : ℝ) - M) 0 = _
  rw [part_high (by norm_num [M]), G_C, max_eq_left (by norm_num [M])]; norm_num [M]

/-! ## The distribution of dealer types

In equilibrium C the value of the dealer of rank `w` is chosen to be `v0 + w/100`, with
`v0 = Wh - M/100`: it passes `Wh` exactly at rank `M`. The customer values `Wl`, `Wh` then solve
two linear equations, and equation (3.9) says which flow value `X w` the dealer of rank `w` has.
`X` is strictly increasing, and `F` is the law of `X` of a uniform rank. -/

def E0 : ℝ := ∫ w, (M - w) ∂C0.μ
def E1 : ℝ := ∫ w, pos (M - w) ∂C1.μ
def Δ : ℝ := (1 + (E0 - E1) / 200) * (25/4)
def Wh : ℝ := 20 * (1 - 9/100 * Δ - E1 / 200)
def Wl : ℝ := Wh - Δ
def v0 : ℝ := Wh - M / 100

def Vr : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w => v0 + cl w / 100)
    (by have := cl_cont; fun_prop) (|v0| + 1) (fun w => by
      rw [Real.norm_eq_abs]
      refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (by have := (cl_range w).1; positivity)]
      linarith [(cl_range w).2])
lemma Vr_apply (w : ℝ) : Vr w = v0 + cl w / 100 := rfl

def Hc (t : ℝ) : ℝ := H (1122/1325) (141/2650) (109/1325) (47/2650) C0.μ C1.μ Vr Wl Wh t

lemma C0_real : C0.μ.real Set.univ = 1/50 := by rw [C0.real_univ, C0_total]
lemma C1_real : C1.μ.real Set.univ = 12/25 := by rw [C1.real_univ, C1_total]

lemma massC : Masses (1122/1325) (141/2650) (109/1325) (47/2650) C0.μ C1.μ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [C0_real, C1_real]; norm_num⟩

lemma Hc_anti : Antitone Hc := by
  intro a b h
  have a1 : buy C0.μ Vr b ≤ buy C0.μ Vr a := buy_mono C0.μ (fun _ => le_rfl) h
  have a2 : sell C1.μ Vr a ≤ sell C1.μ Vr b := sell_anti C1.μ (fun _ => le_rfl) h
  have b1 := mul_le_mul_of_nonneg_left (pos_mono (show Wh - b ≤ Wh - a by linarith)) massC.h0n
  have b2 := mul_le_mul_of_nonneg_left (pos_mono (show Wl - b ≤ Wl - a by linarith)) massC.l0n
  have b3 := mul_le_mul_of_nonneg_left (pos_mono (show a - Wl ≤ b - Wl by linarith)) massC.l1n
  have b4 := mul_le_mul_of_nonneg_left (pos_mono (show a - Wh ≤ b - Wh by linarith)) massC.h1n
  unfold Hc H
  linarith

def X (w : ℝ) : ℝ := Vr w / 20 - Hc (Vr w)

lemma X_cont : Continuous X := by
  have h : Continuous Hc := H_cont (P0 := C0.μ) (P1 := C1.μ) Vr Wl Wh
  unfold X
  exact (Vr.continuous.div_const _).sub (h.comp Vr.continuous)

lemma X_step {a b : ℝ} (h : a ≤ b) : (cl b - cl a) / 2000 ≤ X b - X a := by
  have hc := cl_mono h
  have : Vr a ≤ Vr b := by rw [Vr_apply, Vr_apply]; linarith
  have := Hc_anti this
  unfold X
  rw [Vr_apply, Vr_apply] at *
  linarith

lemma X_mono : Monotone X := fun a b h => by
  have := X_step h
  have := cl_mono h
  linarith
lemma X_cl (w : ℝ) : X (cl w) = X w := by
  have : cl (cl w) = cl w := cl_of (cl_range w).1 (cl_range w).2
  unfold X; rw [Vr_apply, Vr_apply, this]

/-! ### Bounds -/

lemma E0_bd : 0 ≤ E0 ∧ E0 ≤ 1/1000 := by
  have s : ∀ᵐ w ∂C0.μ, 0 < w ∧ w ≤ M := by
    have z : C0.μ (Set.Iic M)ᶜ = 0 := by
      have a : cl M = M := cl_of (by norm_num [M]) (by norm_num [M])
      have b : C0.g M = C0.g (1/2) := by
        show part M - G _ _ (part M) = part (1/2) - G _ _ (part (1/2))
        rw [part_high le_rfl, part_high (by norm_num [M])]
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _), C0.univ, C0.Iic, a, b, tsub_self]
    have z' : ∀ᵐ w ∂C0.μ, w ≤ M := by rw [ae_iff]; simpa [Set.compl_def] using z
    filter_upwards [C0.ae_supp, z'] with w h1 h2 using ⟨h1.1, h2⟩
  have i : Integrable (fun w => M - w) C0.μ := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [s] with w h
    rw [Real.norm_eq_abs, abs_le]
    have : M ≤ 1 := by norm_num [M]
    constructor <;> linarith [h.1, h.2]
  refine ⟨integral_nonneg_of_ae (by filter_upwards [s] with w h using sub_nonneg.2 h.2), ?_⟩
  have : E0 ≤ ∫ _, M ∂C0.μ :=
    integral_mono_ae i (integrable_const _) (by filter_upwards [s] with w h; linarith [h.1])
  rw [integral_const, smul_eq_mul, C0_real] at this
  exact le_trans this (by norm_num [M])

lemma E1_bd : 0 ≤ E1 ∧ E1 ≤ 1/50 := by
  have s : ∀ᵐ w ∂C1.μ, pos (M - w) ≤ M := by
    filter_upwards [C1.ae_supp] with w h
    exact max_le (by linarith [h.1]) (by norm_num [M])
  have i : Integrable (fun w => pos (M - w)) C1.μ := by
    refine Integrable.of_bound (C := M) (by unfold pos; fun_prop) ?_
    filter_upwards [s] with w h
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ pos (M - w) from le_max_right _ _)]; exact h
  refine ⟨integral_nonneg (fun w => le_max_right _ _), ?_⟩
  have : E1 ≤ ∫ _, M ∂C1.μ := integral_mono_ae i (integrable_const _) s
  rw [integral_const, smul_eq_mul, C1_real] at this
  exact le_trans this (by norm_num [M])

lemma val_bd : 62493/10000 ≤ Δ ∧ Δ ≤ 62501/10000 ∧ 8747/1000 ≤ Wh ∧ Wh ≤ 8752/1000 := by
  have a := E0_bd
  have b := E1_bd
  unfold Wh Δ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [a.1, a.2, b.1, b.2]

lemma X_ends : 3/5 ≤ X 0 ∧ X (1/2) ≤ 31/50 ∧ X 0 < X (1/2) := by
  obtain ⟨d1, d2, w1, w2⟩ := val_bd
  have hM : M = 359/10900 := rfl
  have V0 : Vr 0 = v0 := by rw [Vr_apply, cl_low le_rfl]; ring
  have V1 : Vr (1/2) = v0 + 1/200 := by rw [Vr_apply, cl_high le_rfl]; ring
  have hv : ∀ y, v0 ≤ Vr y ∧ Vr y ≤ v0 + 1/200 := fun y => by
    rw [Vr_apply]; constructor <;> linarith [(cl_range y).1, (cl_range y).2]
  have s0 : sell C1.μ Vr v0 = 0 := by
    unfold sell
    rw [show (fun y => pos (v0 - Vr y)) = fun _ => (0:ℝ) from
      funext (fun y => max_eq_right (by linarith [(hv y).1])), integral_zero]
  have b1 : buy C0.μ Vr (v0 + 1/200) = 0 := by
    unfold buy
    rw [show (fun y => pos (Vr y - (v0 + 1/200))) = fun _ => (0:ℝ) from
      funext (fun y => max_eq_right (by linarith [(hv y).2])), integral_zero]
  have b0 : 0 ≤ buy C0.μ Vr v0 ∧ buy C0.μ Vr v0 ≤ 1/10000 := by
    refine ⟨integral_nonneg (fun _ => le_max_right _ _), ?_⟩
    have : buy C0.μ Vr v0 ≤ ∫ _, (1/200 : ℝ) ∂C0.μ := by
      refine integral_mono (int_buy _ _ _) (integrable_const _) (fun y => ?_)
      exact max_le (by linarith [(hv y).2]) (by norm_num)
    rw [integral_const, smul_eq_mul, C0_real] at this
    linarith
  have s1 : 0 ≤ sell C1.μ Vr (v0 + 1/200) ∧ sell C1.μ Vr (v0 + 1/200) ≤ 1/400 := by
    refine ⟨integral_nonneg (fun _ => le_max_right _ _), ?_⟩
    have : sell C1.μ Vr (v0 + 1/200) ≤ ∫ _, (1/200 : ℝ) ∂C1.μ := by
      refine integral_mono (int_sell _ _ _) (integrable_const _) (fun y => ?_)
      exact max_le (by linarith [(hv y).1]) (by norm_num)
    rw [integral_const, smul_eq_mul, C1_real] at this
    linarith
  have vv : v0 ≤ Wh ∧ Wh ≤ v0 + 1/200 ∧ Wl ≤ v0 := by
    unfold v0 Wl; rw [hM]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have p1 : pos (Wh - v0) = Wh - v0 := max_eq_left (by linarith [vv.1])
  have p2 : pos (Wl - v0) = 0 := max_eq_right (by linarith [vv.2.2])
  have p3 : pos (v0 - Wl) = v0 - Wl := max_eq_left (by linarith [vv.2.2])
  have p4 : pos (v0 - Wh) = 0 := max_eq_right (by linarith [vv.1])
  have q1 : pos (Wh - (v0 + 1/200)) = 0 := max_eq_right (by linarith [vv.2.1])
  have q2 : pos (Wl - (v0 + 1/200)) = 0 := max_eq_right (by linarith [vv.2.2])
  have q3 : pos (v0 + 1/200 - Wl) = v0 + 1/200 - Wl := max_eq_left (by linarith [vv.2.2])
  have q4 : pos (v0 + 1/200 - Wh) = v0 + 1/200 - Wh := max_eq_left (by linarith [vv.2.1])
  have e0 : v0 - Wl = Δ - M/100 := by unfold v0 Wl; ring
  have e1 : Wh - v0 = M/100 := by unfold v0; ring
  have X0 : X 0 = v0/20 - (1/2 * (109/1325 * (M/100)) - 1/2 * (141/2650 * (Δ - M/100))
      + buy C0.μ Vr v0) := by
    unfold X Hc H; rw [V0, p1, p2, p3, p4, s0, e0, e1]; ring
  have X1 : X (1/2) = (v0 + 1/200)/20 - ( - 1/2 * (141/2650 * (Δ - M/100 + 1/200)
      + 47/2650 * (1/200 - M/100)) - sell C1.μ Vr (v0 + 1/200)) := by
    unfold X Hc H
    rw [V1, q1, q2, q3, q4, b1, show v0 + 1/200 - Wl = Δ - M/100 + 1/200 by linarith,
      show v0 + 1/200 - Wh = 1/200 - M/100 by linarith]; ring
  have hv0 : v0 = Wh - M/100 := rfl
  have l : 3/5 ≤ X 0 := by rw [X0]; linarith [b0.1, b0.2, hv0, hM]
  have u : X (1/2) ≤ 31/50 := by rw [X1]; linarith [s1.1, s1.2, hv0, hM]
  refine ⟨l, u, ?_⟩
  have := X_step (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [cl_low le_rfl, cl_high le_rfl] at this
  linarith

/-! ### The inverse of X -/

lemma Z_ex (y : ℝ) : ∃ w ∈ Icc (0:ℝ) (1/2), X w = max (X 0) (min y (X (1/2))) := by
  have h := X_ends.2.2
  have : max (X 0) (min y (X (1/2))) ∈ Icc (X 0) (X (1/2)) :=
    ⟨le_max_left _ _, max_le h.le (min_le_right _ _)⟩
  exact intermediate_value_Icc (by norm_num) X_cont.continuousOn this

/-- The rank of the dealer type `y`. -/
def Z (y : ℝ) : ℝ := Classical.choose (Z_ex y)
lemma Z_mem (y : ℝ) : 0 ≤ Z y ∧ Z y ≤ 1/2 := (Classical.choose_spec (Z_ex y)).1
lemma X_Z (y : ℝ) : X (Z y) = max (X 0) (min y (X (1/2))) := (Classical.choose_spec (Z_ex y)).2

lemma X_strict {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2) (h : a < b) : X a < X b := by
  have := X_step h.le
  rw [cl_of ha (by linarith), cl_of (by linarith) hb] at this
  linarith

lemma Z_X {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1/2) : Z (X w) = w := by
  have e : X (Z (X w)) = X w := by
    rw [X_Z, min_eq_left (X_mono h1), max_eq_right (X_mono h0)]
  rcases lt_trichotomy (Z (X w)) w with h | h | h
  · exact absurd e (X_strict (Z_mem _).1 h1 h).ne
  · exact h
  · exact absurd e (X_strict h0 (Z_mem _).2 h).ne'

lemma X_le_iff {w y : ℝ} (h0 : 0 < w) (h1 : w ≤ 1/2) : X w ≤ y ↔ w ≤ Z y := by
  have e := X_Z y
  have z := Z_mem y
  have l1 : X 0 < X w := X_strict le_rfl h1 h0
  have l2 : X w ≤ X (1/2) := X_mono h1
  constructor
  · intro h
    by_contra c
    push Not at c
    have s := X_strict z.1 h1 c
    rw [e] at s
    have : X w ≤ max (X 0) (min y (X (1/2))) := le_trans (le_min h l2) (le_max_right _ _)
    linarith
  · intro h
    have s := X_mono h
    rw [e] at s
    rcases le_max_iff.1 s with s | s
    · linarith
    · exact le_trans s (min_le_left _ _)

lemma Z_cont : Continuous Z := by
  refine (LipschitzWith.of_dist_le_mul (K := 2000) (fun a b => ?_)).continuous
  have key : ∀ a b : ℝ, a ≤ b → 0 ≤ Z b - Z a ∧ Z b - Z a ≤ 2000 * (b - a) := by
    intro a b hab
    have h := X_ends.2.2
    have m : max (X 0) (min a (X (1/2))) ≤ max (X 0) (min b (X (1/2))) :=
      max_le_max le_rfl (min_le_min hab le_rfl)
    have l : max (X 0) (min b (X (1/2))) - max (X 0) (min a (X (1/2))) ≤ b - a := by
      rcases max_cases (X 0) (min b (X (1/2))) with ⟨p, _⟩ | ⟨p, _⟩ <;>
        rcases min_cases a (X (1/2)) with ⟨q, _⟩ | ⟨q, _⟩ <;>
        rcases min_cases b (X (1/2)) with ⟨s, _⟩ | ⟨s, _⟩ <;>
        linarith [le_max_left (X 0) (min a (X (1/2))), le_max_right (X 0) (min a (X (1/2)))]
    rw [← X_Z a, ← X_Z b] at m l
    have mono : Z a ≤ Z b := by
      by_contra c
      push Not at c
      have s := X_strict (Z_mem b).1 (Z_mem a).2 c
      have : X (Z a) = X (Z b) := le_antisymm m s.le
      linarith
    have st := X_step mono
    rw [cl_of (Z_mem a).1 (Z_mem a).2, cl_of (Z_mem b).1 (Z_mem b).2] at st
    exact ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, Real.dist_eq]
  have c : ((2000 : NNReal) : ℝ) = 2000 := by norm_num
  rw [c]
  rcases le_total a b with h | h
  · obtain ⟨p, q⟩ := key a b h
    rw [abs_sub_comm, abs_of_nonneg p, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ b - a)]; exact q
  · obtain ⟨p, q⟩ := key b a h
    rw [abs_of_nonneg p, abs_of_nonneg (by linarith : 0 ≤ a - b)]; exact q

/-! ## The economy -/

/-- The measure on dealer types coming from a distribution on ranks. -/
def Φ (d : Dist) : Measure ℝ := d.μ.map X
instance (d : Dist) : IsFiniteMeasure (Φ d) := by unfold Φ; infer_instance

lemma Φ_apply (d : Dist) {s : Set ℝ} (hs : MeasurableSet s) : Φ d s = d.μ (X ⁻¹' s) :=
  Measure.map_apply X_cont.measurable hs
lemma Φ_real_univ (d : Dist) : (Φ d).real Set.univ = d.g (1/2) := by
  unfold Measure.real
  rw [Φ_apply d MeasurableSet.univ, Set.preimage_univ, ← d.real_univ]; rfl

lemma preimage_Iic (d : Dist) (y : ℝ) : X ⁻¹' Set.Iic y =ᵐ[d.μ] Set.Iic (Z y) := by
  refine ae_eq_set.2 ?_
  have s := d.ae_supp
  rw [ae_iff] at s
  constructor <;> refine measure_mono_null (fun w hw => ?_) s <;> intro ⟨h0, h1⟩
  · exact hw.2 ((X_le_iff h0 h1).1 hw.1)
  · exact hw.2 ((X_le_iff h0 h1).2 hw.1)

lemma Φ_Iic (d : Dist) (y : ℝ) : (Φ d).real (Set.Iic y) = d.g (Z y) := by
  unfold Measure.real
  rw [Φ_apply d measurableSet_Iic, measure_congr (preimage_Iic d y), ← Measure.real, d.real_Iic,
    cl_of (Z_mem y).1 (Z_mem y).2]

def F : Measure ℝ := (2 : ENNReal) • Φ dAll

lemma half_F : ENNReal.ofReal P.m • F = Φ dAll := by
  have : ENNReal.ofReal P.m * 2 = 1 := by
    have e : P.m = (2 : ℝ)⁻¹ := by norm_num [P]
    rw [e, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  unfold F; rw [smul_smul, this, one_smul]

lemma sum_dist (a b : Dist) (h : ∀ w, 0 ≤ w → a.g w + b.g w = w) : Φ a + Φ b = Φ dAll := by
  unfold Φ
  rw [← Measure.map_add _ _ X_cont.measurable]
  congr 1
  refine Measure.ext_of_Iic _ _ (fun w => ?_)
  rw [Measure.add_apply, a.Iic, b.Iic, dAll.Iic, ← ENNReal.ofReal_add (a.nonneg w) (b.nonneg w),
    h _ (cl_range w).1]
  rfl

lemma sumA : Φ A0 + Φ A1 = Φ dAll := sum_dist _ _ (fun w hw => by
  show max w 0 - G _ _ (max w 0) + G _ _ (max w 0) = w
  rw [max_eq_left hw]; ring)
lemma sumC : Φ C0 + Φ C1 = Φ dAll := sum_dist _ _ (fun w hw => by
  show part w - G _ _ (part w) + (G _ _ (part w) + max (w - M) 0) = w
  have : part w = min w M := max_eq_left (le_min hw (by norm_num [M]))
  rw [this]
  rcases le_total w M with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring)

/-- The parameters of `P`, with the ends of the support of F. -/
def Q : Params := { P with xl := X 0, xh := X (1/2) }

lemma admissible : Admissible Q F := by
  have hu : F Set.univ = 1 := by
    unfold F
    rw [Measure.smul_apply, Φ_apply _ MeasurableSet.univ, Set.preimage_univ, dAll.univ, smul_eq_mul,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    show ENNReal.ofReal (2 * (1/2)) = 1
    norm_num
  have hP : IsProbabilityMeasure F := ⟨hu⟩
  have hI : ∀ y, F.real (Set.Iic y) = 2 * Z y := by
    intro y
    have := Φ_Iic dAll y
    unfold F Measure.real at *
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, this]
    rfl
  have hsupp : F (Set.Icc Q.xl Q.xh)ᶜ = 0 := by
    have : Φ dAll (Set.Icc (X 0) (X (1/2)))ᶜ = 0 := by
      rw [Φ_apply _ measurableSet_Icc.compl]
      have s := dAll.ae_supp
      rw [ae_iff] at s
      refine measure_mono_null (fun w hw => ?_) s
      intro ⟨h0, h1⟩
      exact hw ⟨X_mono h0.le, X_mono h1⟩
    show ((2 : ENNReal) • Φ dAll) (Set.Icc (X 0) (X (1/2)))ᶜ = 0
    rw [Measure.smul_apply, this, smul_zero]
  have cont : Continuous (fun x => F.real (Set.Iic x)) := by
    rw [show (fun x => F.real (Set.Iic x)) = fun x => 2 * Z x from funext hI]
    have := Z_cont; fun_prop
  have lt : Q.xl < Q.xh := X_ends.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lt, hP, hsupp, cont⟩
  all_goals norm_num [Q, P]

lemma sub_box : Set.Icc (X 0) (X (1/2)) ⊆ Set.Icc (3/5 : ℝ) (31/50) :=
  Set.Icc_subset_Icc X_ends.1 X_ends.2.1

lemma A0_real : (Φ A0).real Set.univ = 1/10 := by rw [Φ_real_univ, A0_total]
lemma A1_real : (Φ A1).real Set.univ = 2/5 := by rw [Φ_real_univ, A1_total]

/-! ## Equilibrium A: no dealer is dormant -/

theorem equilibrium_A :
    ∃ (V : ℝ → ℝ) (Wl Wh : ℝ), (∀ x, Wl < V x ∧ V x < Wh) ∧
      IsEquilibrium Q F (441/530) (18/265) (9/530) (22/265) (Φ A0) (Φ A1) V Wl Wh := by
  have hm : Masses (441/530) (18/265) (9/530) (22/265) (Φ A0) (Φ A1) :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by rw [A0_real, A1_real]; norm_num⟩
  have one : ∀ c v wl wh : ℝ, wl ≤ v → v ≤ wh →
      c - 1/20 * v + 1/2 * (9/530 * (wh - v)) - 1/2 * (18/265 * (v - wl)) = 0 →
      0 - 1/20 * wl + 1/100 * (wh - wl) + 1/2 * (1/10 * (v - wl)) = 0 →
      1 - 1/20 * wh + 9/100 * (wl - wh) - 1/2 * (2/5 * (wh - v)) = 0 →
      OneType (441/530) (18/265) (9/530) (22/265) ((Φ A0).real Set.univ) ((Φ A1).real Set.univ)
        c v wl wh := by
    intro c v wl wh a b e1 e2 e3
    have p1 : pos (wh - v) = wh - v := max_eq_left (by linarith)
    have p2 : pos (wl - v) = 0 := max_eq_right (by linarith)
    have p3 : pos (v - wl) = v - wl := max_eq_left (by linarith)
    have p4 : pos (v - wh) = 0 := max_eq_right (by linarith)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [p1, p2, p3, p4, A0_real, A1_real] <;> linarith
  have ha := one (3/5) (49128/5309) (27028/5309) (51668/5309) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := one (31/50) (253378/26545) (139168/26545) (263958/26545) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U, uV, uL, uH, eV, eL, eH⟩ :=
    values_exist hm _ _ _ _ _ _ ha hb ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨V, wl, wh⟩ := U
  simp only at uV uL uH eV eL eH
  have low : ∀ x, wl < V x := fun x => lt_of_le_of_lt uL.2 (lt_of_lt_of_le (by norm_num) (uV x).1)
  have high : ∀ x, V x < wh := fun x => lt_of_le_of_lt (uV x).2 (lt_of_lt_of_le (by norm_num) uH.1)
  have WW : wl < wh := lt_trans (low 0) (high 0)
  have s1 : {x | wl < V x} = Set.univ := Set.eq_univ_of_forall low
  have s2 : {x | V x ≤ wl} = ∅ := Set.eq_empty_of_forall_notMem (fun x => not_le.2 (low x))
  have s3 : {x | V x ≤ wh} = Set.univ := Set.eq_univ_of_forall (fun x => (high x).le)
  have s4 : {x | wh < V x} = ∅ := Set.eq_empty_of_forall_notMem (fun x => not_lt.2 (high x).le)
  refine ⟨V, wl, wh, fun x => ⟨low x, high x⟩, ?_⟩
  refine
    { nonneg := by norm_num
      low := by norm_num [Q, P]
      high := by norm_num [Q, P]
      dealers := by
        rw [sumA]; exact half_F.symm
      clearing := by rw [A1_real]; norm_num [Q, P]
      mono := (value_strict hm V wl wh eV).mono sub_box
      customerMono := WW
      dealerValue := ?_
      lowValue := ?_
      highValue := ?_
      flowLow := by rw [s1, s2, A0_real, measureReal_empty]; norm_num [Q, P]
      flowHigh := by rw [s3, s4, A1_real, measureReal_empty]; norm_num [Q, P]
      flowDealers := ?_ }
  · intro x hx
    have e := eV x
    rw [clamp_of_mem (sub_box hx)] at e
    unfold H buy sell at e
    simp only [Q, P]
    linear_combination -e
  · have e := eL
    unfold buy sell at e
    simp only [Q, P]
    linear_combination -e
  · have e := eH
    unfold buy sell at e
    simp only [Q, P]
    linear_combination -e
  · intro x
    simp only [s1, s2, s3, s4, Set.inter_univ, Set.inter_empty, measureReal_empty]
    rw [A0_real, Φ_Iic, Φ_Iic]
    have z := Z_mem x
    have q := G_quad (151/1060) (9/265) (Z x) hdA.1 z.1
    have g1 : A1.g (Z x) = G (151/1060) (9/265) (Z x) := by
      show G _ _ (max (Z x) 0) = _
      rw [max_eq_left z.1]
    have g0 : A0.g (Z x) = Z x - G (151/1060) (9/265) (Z x) := by
      show max (Z x) 0 - G _ _ (max (Z x) 0) = _
      rw [max_eq_left z.1]
    rw [g0, g1]
    simp only [Q, P]
    linear_combination 2 * q

/-! ## Equilibrium C: some dealers hold the asset and never sell, the others trade -/

def Vc (y : ℝ) : ℝ := v0 + Z y / 100

lemma Vc_cont : Continuous Vc := by have := Z_cont; unfold Vc; fun_prop

lemma Vc_X {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1/2) : Vc (X w) = v0 + w / 100 := by
  unfold Vc; rw [Z_X h0.le h1]

lemma int_Φ (d : Dist) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ y, f (Vc y) ∂(Φ d) = ∫ w, f (Vr w) ∂d.μ := by
  unfold Φ
  rw [integral_map (f := fun y => f (Vc y)) X_cont.measurable.aemeasurable
    (show AEStronglyMeasurable (fun y => f (Vc y)) _ from (hf.comp Vc_cont).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [d.ae_supp] with w h
  rw [Vc_X h.1 h.2, Vr_apply, cl_of h.1.le h.2]

lemma X_Vc {x : ℝ} (hx : x ∈ Set.Icc (X 0) (X (1/2))) : Vr (Z x) = Vc x ∧ X (Z x) = x := by
  constructor
  · rw [Vr_apply, cl_of (Z_mem x).1 (Z_mem x).2]; rfl
  · rw [X_Z, min_eq_left hx.2, max_eq_right hx.1]

lemma C_low (y : ℝ) : Wl < Vc y := by
  obtain ⟨d1, _, _, _⟩ := val_bd
  have : M = 359/10900 := rfl
  unfold Vc v0 Wl; linarith [(Z_mem y).1]

lemma Vc_le_iff (y : ℝ) : Vc y ≤ Wh ↔ Z y ≤ M := by
  unfold Vc v0; constructor <;> intro h <;> linarith

lemma preimage_high (d : Dist) : X ⁻¹' {y | Vc y ≤ Wh} =ᵐ[d.μ] Set.Iic M := by
  refine ae_eq_set.2 ?_
  have s := d.ae_supp
  rw [ae_iff] at s
  constructor <;> refine measure_mono_null (fun w hw => ?_) s <;> intro ⟨h0, h1⟩
  · have a : Vc (X w) ≤ Wh := hw.1
    rw [Vc_le_iff, Z_X h0.le h1] at a
    exact hw.2 a
  · refine hw.2 ?_
    show Vc (X w) ≤ Wh
    rw [Vc_le_iff, Z_X h0.le h1]; exact hw.1

lemma meas_high : MeasurableSet {y | Vc y ≤ Wh} := (isClosed_le Vc_cont continuous_const).measurableSet

lemma Φ_Iic_high (d : Dist) (x : ℝ) :
    (Φ d).real (Set.Iic x ∩ {y | Vc y ≤ Wh}) = d.g (min (Z x) M) := by
  unfold Measure.real
  have e : X ⁻¹' (Set.Iic x ∩ {y | Vc y ≤ Wh}) =ᵐ[d.μ] Set.Iic (min (Z x) M) := by
    rw [Set.preimage_inter, ← Set.Iic_inter_Iic]
    exact (preimage_Iic d x).inter (preimage_high d)
  rw [Φ_apply d (measurableSet_Iic.inter meas_high), measure_congr e, ← Measure.real, d.real_Iic,
    cl_of (le_min (Z_mem x).1 (by norm_num [M])) (le_trans (min_le_left _ _) (Z_mem x).2)]

lemma C0_M : C0.g M = 1/50 := by
  show part M - G _ _ (part M) = _
  rw [part_high le_rfl, G_C]; norm_num [M]
lemma C1_M : C1.g M = 141/10900 := by
  show G _ _ (part M) + max (M - M) 0 = _
  rw [part_high le_rfl, G_C, sub_self, max_self, add_zero]

lemma high_univ (d : Dist) : (Φ d).real {y | Vc y ≤ Wh} = d.g M := by
  unfold Measure.real
  rw [Φ_apply d meas_high, measure_congr (preimage_high d), ← Measure.real, d.real_Iic,
    cl_of (by norm_num [M]) (by norm_num [M])]

lemma high_compl (d : Dist) : (Φ d).real {y | Wh < Vc y} = d.g (1/2) - d.g M := by
  have : {y | Wh < Vc y} = {y | Vc y ≤ Wh}ᶜ := by ext y; simp
  rw [this, measureReal_compl meas_high, Φ_real_univ, high_univ]

lemma Φ_Iic_over (x : ℝ) : (Φ C0).real (Set.Iic x ∩ {y | Wh < Vc y}) = 0 := by
  have z : (Φ C0).real {y | Wh < Vc y} = 0 := by rw [high_compl, C0_total, C0_M, sub_self]
  exact le_antisymm (le_trans (measureReal_mono Set.inter_subset_right) z.le) measureReal_nonneg

theorem equilibrium_C :
    IsEquilibrium Q F (1122/1325) (141/2650) (109/1325) (47/2650) (Φ C0) (Φ C1) Vc Wl Wh := by
  obtain ⟨d1, d2, w1, w2⟩ := val_bd
  have r0 : (Φ C0).real Set.univ = 1/50 := by rw [Φ_real_univ, C0_total]
  have r1 : (Φ C1).real Set.univ = 12/25 := by rw [Φ_real_univ, C1_total]
  have s1 : {x | Wl < Vc x} = Set.univ := Set.eq_univ_of_forall C_low
  have s2 : {x | Vc x ≤ Wl} = ∅ := Set.eq_empty_of_forall_notMem (fun x => not_le.2 (C_low x))
  refine
    { nonneg := by norm_num
      low := by norm_num [Q, P]
      high := by norm_num [Q, P]
      dealers := by rw [sumC]; exact half_F.symm
      clearing := by rw [r1]; norm_num [Q, P]
      mono := ?_
      customerMono := by unfold Wl; linarith
      dealerValue := ?_
      lowValue := ?_
      highValue := ?_
      flowLow := by rw [s1, s2, r0, measureReal_empty]; norm_num [Q, P]
      flowHigh := by rw [high_univ, high_compl, C0_total, C0_M, C1_M]; norm_num [Q, P]
      flowDealers := ?_ }
  · intro a ha b hb hab
    have ea := (X_Vc ha).2
    have eb := (X_Vc hb).2
    have : Z a < Z b := by
      by_contra c
      push Not at c
      have := X_mono c
      rw [ea, eb] at this
      exact absurd hab (not_lt.2 this)
    unfold Vc; linarith
  · intro x hx
    obtain ⟨eV, eX⟩ := X_Vc hx
    have e : x = Vc x / 20 - Hc (Vc x) := by
      conv_lhs => rw [← eX]
      unfold X; rw [eV]
    have i0 : ∫ y, pos (Vc y - Vc x) ∂(Φ C0) = buy C0.μ Vr (Vc x) :=
      int_Φ C0 (fun t => pos (t - Vc x)) (by unfold pos; fun_prop)
    have i1 : ∫ y, pos (Vc x - Vc y) ∂(Φ C1) = sell C1.μ Vr (Vc x) :=
      int_Φ C1 (fun t => pos (Vc x - t)) (by unfold pos; fun_prop)
    rw [i0, i1]
    unfold Hc H at e
    simp only [Q, P]
    linear_combination -e
  · have i0 : ∫ y, pos (Vc y - Wl) ∂(Φ C0) = Δ / 50 - E0 / 100 := by
      rw [int_Φ C0 (fun t => pos (t - Wl)) (by unfold pos; fun_prop)]
      have e : (fun w => pos (Vr w - Wl)) =ᵐ[C0.μ] fun w => Δ - (M - w) / 100 := by
        have z : C0.μ (Set.Iic M)ᶜ = 0 := by
          have a : cl M = M := cl_of (by norm_num [M]) (by norm_num [M])
          rw [measure_compl measurableSet_Iic (measure_ne_top _ _), C0.univ, C0.Iic, a, C0_M,
            C0_total, tsub_self]
        have z' : ∀ᵐ w ∂C0.μ, w ≤ M := by rw [ae_iff]; simpa [Set.compl_def] using z
        filter_upwards [C0.ae_supp, z'] with w h hM
        have m : M = 359/10900 := rfl
        have v : Vr w - Wl = Δ - (M - w) / 100 := by
          rw [Vr_apply, cl_of h.1.le h.2]; unfold v0 Wl; ring
        rw [v]; exact max_eq_left (by linarith [h.1])
      have i : Integrable (fun w => (M - w) / 100) C0.μ := by
        refine Integrable.of_bound (C := 1) (by fun_prop) ?_
        filter_upwards [C0.ae_supp] with w h
        rw [Real.norm_eq_abs, abs_le]
        have m : M = 359/10900 := rfl
        constructor <;> linarith [h.1, h.2]
      rw [integral_congr_ae e, integral_sub (integrable_const _) i, integral_const, smul_eq_mul,
        C0_real, integral_div]
      unfold E0; ring
    have i1 : ∫ y, pos (Wl - Vc y) ∂(Φ C1) = 0 := by
      rw [show (fun y => pos (Wl - Vc y)) = fun _ => (0:ℝ) from
        funext (fun y => max_eq_right (by linarith [C_low y])), integral_zero]
    rw [i0, i1]
    have m : Wl = Wh - Δ := rfl
    have h : Wh = 20 * (1 - 9/100 * Δ - E1 / 200) := rfl
    have dd : Δ = (1 + (E0 - E1) / 200) * (25/4) := rfl
    simp only [Q, P]
    linear_combination (3/50 : ℝ) * m + (1/20) * h - (4/25 : ℝ) * dd
  · have i0 : ∫ y, pos (Vc y - Wh) ∂(Φ C0) = 0 := by
      rw [int_Φ C0 (fun t => pos (t - Wh)) (by unfold pos; fun_prop)]
      have z : C0.μ (Set.Iic M)ᶜ = 0 := by
        have a : cl M = M := cl_of (by norm_num [M]) (by norm_num [M])
        rw [measure_compl measurableSet_Iic (measure_ne_top _ _), C0.univ, C0.Iic, a, C0_M,
          C0_total, tsub_self]
      have z' : ∀ᵐ w ∂C0.μ, w ≤ M := by rw [ae_iff]; simpa [Set.compl_def] using z
      refine integral_eq_zero_of_ae ?_
      filter_upwards [C0.ae_supp, z'] with w h hM
      have v : Vr w - Wh = (w - M) / 100 := by rw [Vr_apply, cl_of h.1.le h.2]; unfold v0; ring
      show pos (Vr w - Wh) = 0
      rw [v]; exact max_eq_right (by linarith)
    have i1 : ∫ y, pos (Wh - Vc y) ∂(Φ C1) = E1 / 100 := by
      rw [int_Φ C1 (fun t => pos (Wh - t)) (by unfold pos; fun_prop)]
      unfold E1
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [C1.ae_supp] with w h
      have v : Wh - Vr w = (M - w) / 100 := by rw [Vr_apply, cl_of h.1.le h.2]; unfold v0; ring
      rw [v]; unfold pos
      have d := max_div_div_right (show (0:ℝ) ≤ 100 by norm_num) (M - w) 0
      rwa [zero_div] at d
    rw [i0, i1]
    have m : Wl - Wh = -Δ := by unfold Wl; ring
    have h : Wh = 20 * (1 - 9/100 * Δ - E1 / 200) := rfl
    simp only [Q, P]
    rw [m]; linear_combination (1/20 : ℝ) * h
  · intro x
    simp only [s1, s2, Set.inter_univ, Set.inter_empty, measureReal_empty]
    rw [Φ_Iic_over, Φ_Iic_high C1, r0, Φ_Iic C0, Φ_Iic C1]
    have z := Z_mem x
    have hM0 : (0:ℝ) ≤ M := by norm_num [M]
    have pm : part (min (Z x) M) = min (Z x) M := by
      unfold part; rw [min_assoc, min_self, max_eq_left (le_min z.1 hM0)]
    have pz : part (Z x) = min (Z x) M := max_eq_left (le_min z.1 hM0)
    have c1min : C1.g (min (Z x) M) = G (93/1060) (141/5300) (min (Z x) M) := by
      show G _ _ (part (min (Z x) M)) + max (min (Z x) M - M) 0 = _
      rw [pm, max_eq_right (by linarith [min_le_right (Z x) M]), add_zero]
    have c0z : C0.g (Z x) = min (Z x) M - G (93/1060) (141/5300) (min (Z x) M) := by
      show part (Z x) - G _ _ (part (Z x)) = _
      rw [pz]
    have c1z : C1.g (Z x) = G (93/1060) (141/5300) (min (Z x) M) + max (Z x - M) 0 := by
      show G _ _ (part (Z x)) + max (Z x - M) 0 = _
      rw [pz]
    rw [c1min, c0z, c1z]
    have q := G_quad (93/1060) (141/5300) (min (Z x) M) hdC.1 (le_min z.1 hM0)
    simp only [Q, P]
    rcases le_total (Z x) M with h | h
    · rw [min_eq_left h] at q ⊢
      rw [max_eq_right (by linarith : Z x - M ≤ 0)]
      linear_combination 2 * q
    · rw [min_eq_right h] at q ⊢
      rw [G_C]
      norm_num [M]

/-! ## The answer -/

/-- Two steady-state equilibria for one admissible economy, BOTH with trade between dealers and
customers (dealers buy from low owners and sell to high non-owners in each), with different
allocations; in the second a positive mass of dealers never sells. -/
theorem not_unique_with_trade :
    ∃ (p : Params) (F : Measure ℝ), Admissible p F ∧
      ∃ (l0 l1 h0 h1 : ℝ) (P0 P1 : Measure ℝ) (V : ℝ → ℝ) (Wl Wh : ℝ)
        (l0' l1' h0' h1' : ℝ) (P0' P1' : Measure ℝ) (V' : ℝ → ℝ) (Wl' Wh' : ℝ),
        IsEquilibrium p F l0 l1 h0 h1 P0 P1 V Wl Wh ∧
        IsEquilibrium p F l0' l1' h0' h1' P0' P1' V' Wl' Wh' ∧
        (0 < l1 * P0.real {x | Wl < V x} ∧ 0 < h0 * P1.real {x | V x ≤ Wh}) ∧
        (0 < l1' * P0'.real {x | Wl' < V' x} ∧ 0 < h0' * P1'.real {x | V' x ≤ Wh'}) ∧
        0 < P1'.real {x | Wh' < V' x} ∧
        P1.real Set.univ ≠ P1'.real Set.univ := by
  obtain ⟨V, wl, wh, hs, e⟩ := equilibrium_A
  have s1 : {x | wl < V x} = Set.univ := Set.eq_univ_of_forall (fun x => (hs x).1)
  have s3 : {x | V x ≤ wh} = Set.univ := Set.eq_univ_of_forall (fun x => (hs x).2.le)
  have s1' : {x | Wl < Vc x} = Set.univ := Set.eq_univ_of_forall C_low
  refine ⟨Q, F, admissible, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, equilibrium_C,
    ?_, ?_, ?_, ?_⟩
  · rw [s1, s3, A0_real, A1_real]; norm_num
  · rw [s1', high_univ, Φ_real_univ, C0_total, C1_M]; norm_num
  · rw [high_compl, C1_total, C1_M]; norm_num
  · rw [A1_real, Φ_real_univ, C1_total]; norm_num

end HLW

#print axioms HLW.not_unique_with_trade
