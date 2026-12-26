/-
Payoffs are competitive in every decentralized market equilibrium of a market for lemons that is
open for ever. D. Moreno and J. Wooders, Theoretical Economics 11 (2016), 601-639, p. 617,
footnote 8: "we conjecture that payoffs are competitive in all DME".
Dates 1, 2, ... of the print are 0, 1, ... here.
Definitions to compare with the print: `Market`, `F1`, `F2`, `sellerPay`, `buyerPay`, `DME`.
Results: `payoffs_competitive`; `F2_needed` (an equilibrium with other payoffs without (F.2)).
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory Set Filter Topology

namespace Lemons

/-- The market of section 2: values, costs, measures of sellers, matching probability, discount
factor; the lemons problem is severe (u(q^H) < c^H, written with masses). -/
structure Market where
  (α δ uH uL cH cL mH mL : ℝ)
  α_pos : 0 < α
  α_le : α ≤ 1
  δ_pos : 0 < δ
  δ_lt : δ < 1
  cL_nn : 0 ≤ cL
  cL_lt : cL < uL
  uL_lt : uL < cH
  cH_lt : cH < uH
  mH_pos : 0 < mH
  mL_pos : 0 < mL
  severe : mH / (mH + mL) * uH + (1 - mH / (mH + mL)) * uL < cH

namespace Market
variable (M : Market)
/-- fraction of high quality sellers at the first date -/
noncomputable def q : ℝ := M.mH / (M.mH + M.mL)
/-- ρ̄ -/
noncomputable def rbar : ℝ := (M.uL - M.cL) / (M.cH - M.cL)
/-- q̂ -/
noncomputable def qhat : ℝ := (M.cH - M.cL) / (M.uH - M.cL)
/-- inequality (F.1) -/
def F1 : Prop := M.rbar / (M.α * M.δ) <
  min ((M.cH - M.uL) / ((1 + M.α * M.δ) * (1 - M.δ) * (M.cH - M.cL))) 1
/-- inequality (F.2) -/
def F2 : Prop := M.qhat < (1 - M.rbar / M.δ) * M.q /
  ((1 - M.rbar / M.δ) * M.q + (1 - M.α) * (1 - M.q))
end Market

/-- Payoff of a seller with cost `c` and reservation price `x`, facing offers `lam`, when the
value at the next date is `V'`. -/
noncomputable def sellerPay (M : Market) (c : ℝ) (lam : Measure ℝ) (V' x : ℝ) : ℝ :=
  M.α * (∫ p in Ici x, (p - c) ∂lam) + (1 - M.α * lam.real (Ici x)) * (M.δ * V')

/-- the indicator I(x, y) of the print -/
noncomputable def I (x y : ℝ) : ℝ := if y ≤ x then 1 else 0

/-- Payoff of a buyer who offers `x` when a fraction `q` of sellers has high quality, reservation
prices are `rH`, `rL` and the value at the next date is `V'`. -/
noncomputable def buyerPay (M : Market) (q rH rL V' x : ℝ) : ℝ :=
  M.α * (q * I x rH * (M.uH - x) + (1 - q) * I x rL * (M.uL - x)) +
    (1 - M.α * (q * I x rH + (1 - q) * I x rL)) * (M.δ * V')

/-- Decentralized market equilibrium with infinite horizon. `lam t` is the distribution of offers
at date t. The value functions solve the Bellman equations of the traders' problems and
`δ^n V (t+n) → 0`, which singles out the values of the infinite-horizon problems. -/
structure DME (M : Market) where
  lam : ℕ → Measure ℝ
  prob : ∀ t, IsProbabilityMeasure (lam t)
  supp : ∀ t, ∀ᵐ p ∂(lam t), 0 ≤ p
  mean : ∀ t, Integrable (fun p => p) (lam t)
  (rH rL VH VL VB mH mL q : ℕ → ℝ)
  VH_val : ∀ t, IsGreatest (sellerPay M M.cH (lam t) (VH (t + 1)) '' Ici 0) (VH t)
  VL_val : ∀ t, IsGreatest (sellerPay M M.cL (lam t) (VL (t + 1)) '' Ici 0) (VL t)
  VB_val : ∀ t, IsGreatest (buyerPay M (q t) (rH t) (rL t) (VB (t + 1)) '' Ici 0) (VB t)
  VH_lim : ∀ t, Tendsto (fun n => M.δ ^ n * VH (t + n)) atTop (𝓝 0)
  VL_lim : ∀ t, Tendsto (fun n => M.δ ^ n * VL (t + n)) atTop (𝓝 0)
  VB_lim : ∀ t, Tendsto (fun n => M.δ ^ n * VB (t + n)) atTop (𝓝 0)
  mH_zero : mH 0 = M.mH
  mL_zero : mL 0 = M.mL
  mH_succ : ∀ t, mH (t + 1) = (1 - M.α * (lam t).real (Ici (rH t))) * mH t
  mL_succ : ∀ t, mL (t + 1) = (1 - M.α * (lam t).real (Ici (rL t))) * mL t
  q_eq : ∀ t, 0 < mH t + mL t → q t = mH t / (mH t + mL t)
  q_mem : ∀ t, 0 ≤ q t ∧ q t ≤ 1
  /-- (DME.H) and (DME.L) -/
  resH : ∀ t, rH t - M.cH = M.δ * VH (t + 1)
  resL : ∀ t, rL t - M.cL = M.δ * VL (t + 1)
  /-- (DME.B) -/
  optB : ∀ t, ∀ᵐ p ∂(lam t), buyerPay M (q t) (rH t) (rL t) (VB (t + 1)) p = VB t

/-! ## Tools -/

/-- a sequence that grows at least like δ^{-n} contradicts the limit condition -/
lemma growth {δ : ℝ} (hδ : 0 < δ) {f : ℕ → ℝ} {t : ℕ}
    (hlim : Tendsto (fun n => δ ^ n * f (t + n)) atTop (𝓝 0)) (h0 : 0 < f t)
    (h : ∀ n, 0 < f (t + n) → f (t + n) ≤ δ * f (t + n + 1)) : False := by
  have key : ∀ n, f t ≤ δ ^ n * f (t + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < f (t + n) := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hδ n).le hc; linarith
      calc f t ≤ δ ^ n * f (t + n) := ih
        _ ≤ δ ^ n * (δ * f (t + n + 1)) := by have := h n hp; gcongr
        _ = δ ^ (n + 1) * f (t + (n + 1)) := by rw [pow_succ, ← add_assoc]; ring
  have := ge_of_tendsto' hlim key
  linarith

section seller
variable {M : Market} {lam : Measure ℝ} [IsProbabilityMeasure lam]

lemma sellerPay_eq (hm : Integrable (fun p => p) lam) (c V' x : ℝ) :
    sellerPay M c lam V' x = M.δ * V' + M.α * ∫ p in Ici x, (p - (c + M.δ * V')) ∂lam := by
  unfold sellerPay
  have h1 : IntegrableOn (fun p : ℝ => p) (Ici x) lam := hm.integrableOn
  have e : ∀ k : ℝ, ∫ p in Ici x, (p - k) ∂lam = (∫ p in Ici x, p ∂lam) - lam.real (Ici x) * k := by
    intro k
    rw [integral_sub h1 (integrable_const k), setIntegral_const, smul_eq_mul]
  rw [e, e]; ring

/-- the value of a seller in terms of offers above the reservation price -/
lemma seller_val (hm : Integrable (fun p => p) lam) {c V V' : ℝ} (hr : 0 ≤ c + M.δ * V')
    (h : IsGreatest (sellerPay M c lam V' '' Ici 0) V) :
    V = M.δ * V' + M.α * ∫ p, max (p - (c + M.δ * V')) 0 ∂lam := by
  set r := c + M.δ * V'
  have hi : Integrable (fun p => p - r) lam := hm.sub (integrable_const r)
  have hi' : Integrable (fun p => max (p - r) 0) lam := hi.pos_part
  have h1 : ∀ x, ∫ p in Ici x, (p - r) ∂lam ≤ ∫ p, max (p - r) 0 ∂lam := fun x =>
    (setIntegral_mono hi.integrableOn hi'.integrableOn fun p => le_max_left _ _).trans
      (setIntegral_le_integral hi' (ae_of_all _ fun p => le_max_right _ _))
  have h2 : ∫ p in Ici r, (p - r) ∂lam = ∫ p, max (p - r) 0 ∂lam := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1; ext p
    by_cases hp : r ≤ p
    · rw [indicator_of_mem (mem_Ici.2 hp), max_eq_left (by linarith)]
    · rw [indicator_of_notMem (by simpa using hp), max_eq_right (by linarith [not_le.1 hp])]
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := h.1
    rw [← hx, sellerPay_eq hm]
    have := mul_le_mul_of_nonneg_left (h1 x) M.α_pos.le
    linarith
  · have := h.2 ⟨r, hr, rfl⟩
    rw [sellerPay_eq hm, h2] at this
    exact this

end seller

section eq
variable {M : Market} (E : DME M)

lemma prob_le (t : ℕ) (s : Set ℝ) : (E.lam t).real s ≤ 1 := by
  have := E.prob t; exact measureReal_le_one
lemma prob_nn (t : ℕ) (s : Set ℝ) : 0 ≤ (E.lam t).real s := measureReal_nonneg

/-- if almost no offer is in `s`, its probability is zero -/
lemma prob_zero {t : ℕ} {s : Set ℝ} (h : ∀ᵐ p ∂(E.lam t), p ∉ s) : (E.lam t).real s = 0 := by
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 h]; rfl
lemma prob_one {t : ℕ} {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ᵐ p ∂(E.lam t), p ∈ s) :
    (E.lam t).real s = 1 := by
  have := E.prob t
  have h0 : (E.lam t).real sᶜ = 0 := prob_zero E (h.mono fun p hp => by simpa using hp)
  have := probReal_add_probReal_compl (μ := E.lam t) hs
  linarith
/-- an event of positive probability has a point where an almost sure property holds -/
lemma exists_of_pos {t : ℕ} {s : Set ℝ} (hs : 0 < (E.lam t).real s) {P : ℝ → Prop}
    (h : ∀ᵐ p ∂(E.lam t), P p) : ∃ p ∈ s, P p := by
  by_contra hc; push Not at hc
  have := prob_zero E (t := t) (s := s) (h.mono fun p hp hps => hc p hps hp)
  linarith

/-! ### Sellers -/

lemma V_nonneg {c : ℝ} (hc : 0 ≤ c) {V : ℕ → ℝ}
    (hV : ∀ t, IsGreatest (sellerPay M c (E.lam t) (V (t + 1)) '' Ici 0) (V t))
    (hl : ∀ t, Tendsto (fun n => M.δ ^ n * V (t + n)) atTop (𝓝 0)) (t : ℕ) : 0 ≤ V t := by
  by_contra hneg; push Not at hneg
  have hl' : Tendsto (fun n => M.δ ^ n * (fun t => - V t) (t + n)) atTop (𝓝 0) := by
    simpa using (hl t).neg
  refine growth (f := fun t => - V t) M.δ_pos hl' (neg_pos.2 hneg) fun n hn => ?_
  have hn : V (t + n) < 0 := neg_pos.1 hn
  have := E.prob (t + n)
  have h1 := (hV (t + n)).2 ⟨c, hc, rfl⟩
  unfold sellerPay at h1
  have h2 : 0 ≤ ∫ p in Ici c, (p - c) ∂(E.lam (t + n)) :=
    setIntegral_nonneg measurableSet_Ici fun p hp => sub_nonneg.2 hp
  have h3 := prob_le E (t + n) (Ici c)
  have h4 := prob_nn E (t + n) (Ici c)
  have h5 : 0 ≤ M.α * (E.lam (t + n)).real (Ici c) := mul_nonneg M.α_pos.le h4
  have h6 : M.α * (E.lam (t + n)).real (Ici c) ≤ 1 := by nlinarith [M.α_le, M.α_pos]
  have h7 := mul_nonneg M.α_pos.le h2
  have hV' : V (t + n + 1) < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonneg (sub_nonneg.2 h6) (mul_nonneg M.δ_pos.le hc); linarith
  have : M.δ * V (t + n + 1) ≤ (1 - M.α * (E.lam (t + n)).real (Ici c)) * (M.δ * V (t + n + 1)) := by
    have := mul_nonneg h5 (mul_nonneg M.δ_pos.le (neg_nonneg.2 hV'.le)); nlinarith
  show - V (t + n) ≤ M.δ * - V (t + n + 1)
  linarith

lemma VH_nn (t : ℕ) : 0 ≤ E.VH t :=
  V_nonneg E (M.cL_nn.trans (M.cL_lt.trans M.uL_lt).le) E.VH_val E.VH_lim t
lemma VL_nn (t : ℕ) : 0 ≤ E.VL t := V_nonneg E M.cL_nn E.VL_val E.VL_lim t

lemma rH_eq (t : ℕ) : E.rH t = M.cH + M.δ * E.VH (t + 1) := by linarith [E.resH t]
lemma rL_eq (t : ℕ) : E.rL t = M.cL + M.δ * E.VL (t + 1) := by linarith [E.resL t]
lemma cH_pos : 0 < M.cH := M.cL_nn.trans_lt (M.cL_lt.trans M.uL_lt)
lemma rL_ge (t : ℕ) : M.cL ≤ E.rL t := by
  rw [rL_eq]; linarith [mul_nonneg M.δ_pos.le (VL_nn E (t + 1))]
lemma rH_ge (t : ℕ) : M.cH ≤ E.rH t := by
  rw [rH_eq]; linarith [mul_nonneg M.δ_pos.le (VH_nn E (t + 1))]

lemma VH_eq (t : ℕ) : E.VH t = M.δ * E.VH (t + 1) + M.α * ∫ p, max (p - E.rH t) 0 ∂(E.lam t) := by
  have := E.prob t
  have h := seller_val (M := M) (E.mean t) (c := M.cH) (V' := E.VH (t + 1))
    (by rw [← rH_eq]; linarith [rH_ge E t, cH_pos (M := M)]) (E.VH_val t)
  rwa [← rH_eq] at h
lemma VL_eq (t : ℕ) : E.VL t = M.δ * E.VL (t + 1) + M.α * ∫ p, max (p - E.rL t) 0 ∂(E.lam t) := by
  have := E.prob t
  have h := seller_val (M := M) (E.mean t) (c := M.cL) (V' := E.VL (t + 1))
    (by rw [← rL_eq]; linarith [rL_ge E t, M.cL_nn]) (E.VL_val t)
  rwa [← rL_eq] at h

lemma pos_int (t : ℕ) (r : ℝ) : Integrable (fun p => max (p - r) 0) (E.lam t) := by
  have := E.prob t
  exact ((E.mean t).sub (integrable_const r)).pos_part

lemma arith_diff {α Δ x IL IH D : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hD : D = x + α * (IL - IH))
    (hb : IL ≤ IH + max (Δ - x) 0) (h : Δ < D) : D ≤ x := by
  rcases le_total (Δ - x) 0 with h' | h'
  · rw [max_eq_right h'] at hb
    have : α * (IL - IH) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    linarith
  · rw [max_eq_left h'] at hb
    have h1 : α * (IL - IH) ≤ α * (Δ - x) := mul_le_mul_of_nonneg_left (by linarith) hα.le
    have h2 : α * (Δ - x) ≤ 1 * (Δ - x) := mul_le_mul_of_nonneg_right hα1 h'
    linarith

lemma int_shift (s : ℕ) (a b : ℝ) : ∫ p, max (p - a) 0 ∂(E.lam s) ≤
    (∫ p, max (p - b) 0 ∂(E.lam s)) + max (b - a) 0 := by
  have := E.prob s
  have e : ∫ p, (max (p - b) 0 + max (b - a) 0) ∂(E.lam s) =
      (∫ p, max (p - b) 0 ∂(E.lam s)) + max (b - a) 0 := by
    rw [integral_add (pos_int E s _) (integrable_const _)]; simp
  rw [← e]
  refine integral_mono (pos_int E s _) ((pos_int E s _).add (integrable_const _)) fun p => ?_
  have h1 := le_max_left (p - b) 0
  have h2 := le_max_right (p - b) 0
  have h3 := le_max_left (b - a) 0
  have h4 := le_max_right (b - a) 0
  exact max_le (by linarith) (by linarith)

lemma diff_step (s : ℕ) (hs : M.cH - M.cL < E.VL s - E.VH s) :
    E.VL s - E.VH s ≤ M.δ * (E.VL (s + 1) - E.VH (s + 1)) := by
  refine arith_diff (IL := ∫ p, max (p - E.rL s) 0 ∂(E.lam s))
    (IH := ∫ p, max (p - E.rH s) 0 ∂(E.lam s)) M.α_pos M.α_le ?_ ?_ hs
  · have e1 := VL_eq E s
    have e2 := VH_eq E s
    linarith
  · have h := int_shift E s (E.rL s) (E.rH s)
    have e : E.rH s - E.rL s = (M.cH - M.cL) - M.δ * (E.VL (s + 1) - E.VH (s + 1)) := by
      rw [rH_eq, rL_eq]; ring
    rwa [e] at h

/-- V^L - V^H ≤ c^H - c^L -/
lemma VL_sub_VH (t : ℕ) : E.VL t - E.VH t ≤ M.cH - M.cL := by
  by_contra hc; push Not at hc
  have hΔ : 0 < M.cH - M.cL := by linarith [M.cL_lt, M.uL_lt]
  have hD : Tendsto (fun n => M.δ ^ n * (fun s => E.VL s - E.VH s) (t + n)) atTop (𝓝 0) := by
    have := (E.VL_lim t).sub (E.VH_lim t)
    simpa [mul_sub] using this
  have stay : ∀ n, M.cH - M.cL < E.VL (t + n) - E.VH (t + n) := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih =>
      have h1 := diff_step E _ ih
      have h2 : 0 < E.VL (t + n + 1) - E.VH (t + n + 1) := by
        by_contra hh; push Not at hh
        have := mul_nonpos_of_nonneg_of_nonpos M.δ_pos.le hh; linarith
      have h3 : M.δ * (E.VL (t + n + 1) - E.VH (t + n + 1)) ≤
          1 * (E.VL (t + n + 1) - E.VH (t + n + 1)) :=
        mul_le_mul_of_nonneg_right M.δ_lt.le h2.le
      rw [← add_assoc]; linarith
  exact growth (f := fun s => E.VL s - E.VH s) M.δ_pos hD (hΔ.trans hc)
    fun n _ => diff_step E _ (stay n)

lemma rL_lt_rH (t : ℕ) : E.rL t < E.rH t := by
  rw [rH_eq, rL_eq]
  have h := mul_le_mul_of_nonneg_left (VL_sub_VH E (t + 1)) M.δ_pos.le
  have : M.δ * (M.cH - M.cL) < M.cH - M.cL := by
    nlinarith [M.δ_lt, M.cL_lt, M.uL_lt]
  linarith

/-! ### Buyers -/

/-- payoff of an offer that both types accept -/
lemma pay_high {t : ℕ} {x : ℝ} (hx : E.rH t ≤ x) :
    buyerPay M (E.q t) (E.rH t) (E.rL t) (E.VB (t + 1)) x =
      M.α * (E.q t * M.uH + (1 - E.q t) * M.uL - x) + (1 - M.α) * (M.δ * E.VB (t + 1)) := by
  have h2 : E.rL t ≤ x := (rL_lt_rH E t).le.trans hx
  simp only [buyerPay, I, hx, h2, ite_true]; ring
lemma pay_low {t : ℕ} {x : ℝ} (hx : E.rL t ≤ x) (hx' : x < E.rH t) :
    buyerPay M (E.q t) (E.rH t) (E.rL t) (E.VB (t + 1)) x =
      M.δ * E.VB (t + 1) + M.α * (1 - E.q t) * (M.uL - x - M.δ * E.VB (t + 1)) := by
  simp only [buyerPay, I, hx, not_le.2 hx', ite_true, ite_false]; ring
lemma pay_none {t : ℕ} {x : ℝ} (hx : x < E.rL t) :
    buyerPay M (E.q t) (E.rH t) (E.rL t) (E.VB (t + 1)) x = M.δ * E.VB (t + 1) := by
  have h2 : ¬ E.rH t ≤ x := not_le.2 (hx.trans (rL_lt_rH E t))
  simp only [buyerPay, I, not_le.2 hx, h2, ite_false]; ring

lemma VB_ge (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    buyerPay M (E.q t) (E.rH t) (E.rL t) (E.VB (t + 1)) x ≤ E.VB t := (E.VB_val t).2 ⟨x, hx, rfl⟩
/-- the case r^L = 0 (possible when c^L = 0): later offers are all 0, and a buyer's value above u^L
would grow without bound -/
lemma no_growth {s : ℕ} (h0 : E.VL s = 0) (hc : M.cL = 0) (hv : M.uL < E.VB s) : False := by
  have hu : 0 < M.uL := by linarith [M.cL_lt]
  have z : ∀ n, E.VL (s + n) = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have h := VL_eq E (s + n)
      have h1 : 0 ≤ ∫ p, max (p - E.rL (s + n)) 0 ∂(E.lam (s + n)) :=
        integral_nonneg fun p => le_max_right _ _
      have h2 := mul_nonneg M.α_pos.le h1
      have h3 := VL_nn E (s + n + 1)
      rw [ih] at h
      by_contra hne
      have := mul_pos M.δ_pos (lt_of_le_of_ne h3 (Ne.symm hne))
      linarith
  have step : ∀ n, M.uL < E.VB (s + n) → E.VB (s + n) ≤ M.δ * E.VB (s + n + 1) := by
    intro n hn
    have hr : E.rL (s + n) = 0 := by rw [rL_eq, hc, add_assoc, z]; ring
    have hi : ∫ p, max (p - E.rL (s + n)) 0 ∂(E.lam (s + n)) = 0 := by
      have h := VL_eq E (s + n)
      rw [add_assoc, z, z, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h.symm).resolve_left M.α_pos.ne'
    have hae := (integral_eq_zero_iff_of_nonneg (fun p => le_max_right _ _) (pos_int E _ _)).1 hi
    have hall : ∀ᵐ p ∂(E.lam (s + n)), p = 0 := by
      filter_upwards [hae, E.supp (s + n)] with p h1 h2
      have h1 : max (p - E.rL (s + n)) 0 = 0 := h1
      have := le_max_left (p - E.rL (s + n)) 0
      rw [h1, hr] at this
      linarith
    have hP := E.prob (s + n)
    obtain ⟨p, hp0, hp⟩ := (hall.and (E.optB (s + n))).exists
    rw [hp0, pay_low E hr.le (by linarith [rH_ge E (s + n), cH_pos (M := M)])] at hp
    obtain ⟨q0, q1⟩ := E.q_mem (s + n)
    set k := M.α * (1 - E.q (s + n)) with hk
    have k0 : 0 ≤ k := mul_nonneg M.α_pos.le (by linarith)
    have k1 : k ≤ 1 := by
      have := mul_le_mul M.α_le (show 1 - E.q (s + n) ≤ 1 by linarith) (by linarith) zero_le_one
      linarith
    by_contra hlt; push Not at hlt
    have h3 : M.δ * E.VB (s + n + 1) < M.uL := by
      by_contra hh; push Not at hh
      have := mul_nonneg k0 (sub_nonneg.2 hh); linarith
    have := mul_le_mul_of_nonneg_right k1 (sub_pos.2 h3).le
    linarith
  have stay : ∀ n, M.uL < E.VB (s + n) := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      have h1 := step n ih
      have h2 : 0 < E.VB (s + n + 1) := by
        by_contra hh; push Not at hh
        have := mul_nonpos_of_nonneg_of_nonpos M.δ_pos.le hh; linarith
      have := mul_le_mul_of_nonneg_right M.δ_lt.le h2.le
      rw [← add_assoc]; linarith
  exact growth M.δ_pos (E.VB_lim s) (hu.trans hv) fun n _ => step n (stay n)

lemma VB_disc (t : ℕ) : M.δ * E.VB (t + 1) ≤ E.VB t := by
  have h := VB_ge E t le_rfl
  rcases (M.cL_nn.trans (rL_ge E t)).lt_or_eq with hr | hr
  · rwa [pay_none E hr] at h
  · have hr' := rL_eq E t
    have h1 := mul_nonneg M.δ_pos.le (VL_nn E (t + 1))
    have hc : M.cL = 0 := le_antisymm (by linarith) M.cL_nn
    have hV : E.VL (t + 1) = 0 :=
      (mul_eq_zero.1 (show M.δ * E.VL (t + 1) = 0 by linarith)).resolve_left M.δ_pos.ne'
    rw [pay_low E hr.symm.le (by linarith [rH_ge E t, cH_pos (M := M)])] at h
    by_contra hlt; push Not at hlt
    obtain ⟨q0, q1⟩ := E.q_mem t
    have k0 : 0 ≤ M.α * (1 - E.q t) := mul_nonneg M.α_pos.le (by linarith)
    have h3 : M.uL < M.δ * E.VB (t + 1) := by
      by_contra hh; push Not at hh
      have := mul_nonneg k0 (sub_nonneg.2 hh); linarith
    have h4 : 0 < E.VB (t + 1) := by
      by_contra hh; push Not at hh
      have := mul_nonpos_of_nonneg_of_nonpos M.δ_pos.le hh; linarith [M.cL_lt]
    have h5 := mul_le_mul_of_nonneg_right M.δ_lt.le h4.le
    exact no_growth E hV hc (by linarith)

lemma VB_nn (t : ℕ) : 0 ≤ E.VB t := by
  by_contra hneg; push Not at hneg
  have hl' : Tendsto (fun n => M.δ ^ n * (fun t => - E.VB t) (t + n)) atTop (𝓝 0) := by
    simpa using (E.VB_lim t).neg
  exact growth (f := fun t => - E.VB t) M.δ_pos hl' (neg_pos.2 hneg) fun n _ => by
    have := VB_disc E (t + n)
    show - E.VB (t + n) ≤ M.δ * - E.VB (t + n + 1)
    linarith

/-- no offer above the reservation price of high quality -/
lemma offers_le (t : ℕ) : ∀ᵐ p ∂(E.lam t), p ≤ E.rH t := by
  filter_upwards [E.optB t] with p hp
  by_contra hc; push Not at hc
  have h1 := VB_ge E t (x := E.rH t) (by linarith [rH_ge E t, cH_pos (M := M)])
  rw [pay_high E le_rfl] at h1
  rw [pay_high E hc.le] at hp
  nlinarith [mul_pos M.α_pos (sub_pos.2 hc)]

lemma VH_zero (t : ℕ) : E.VH t = 0 := by
  have step : ∀ s, E.VH s = M.δ * E.VH (s + 1) := fun s => by
    have h := VH_eq E s
    have h0 : ∫ p, max (p - E.rH s) 0 ∂(E.lam s) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [offers_le E s] with p hp
      simp [hp]
    rw [h0, mul_zero, add_zero] at h; exact h
  by_contra hne
  exact growth M.δ_pos (E.VH_lim t) (lt_of_le_of_ne (VH_nn E t) (Ne.symm hne)) fun n _ => (step _).le

lemma rH_cH (t : ℕ) : E.rH t = M.cH := by rw [rH_eq, VH_zero]; ring

/-- probability that a matched seller of high, low quality trades -/
noncomputable def ρ (t : ℕ) : ℝ := (E.lam t).real (Ici M.cH)
noncomputable def ℓ (t : ℕ) : ℝ := (E.lam t).real (Ici (E.rL t))
/-- expected value of a unit less the high price -/
noncomputable def Wt (t : ℕ) : ℝ := E.q t * M.uH + (1 - E.q t) * M.uL - M.cH

lemma ρ_le_ℓ (t : ℕ) : ρ E t ≤ ℓ E t := by
  have := E.prob t
  refine measureReal_mono (Ici_subset_Ici.2 ?_)
  have := rL_lt_rH E t; rw [rH_cH] at this; exact this.le

lemma mH_step (t : ℕ) : E.mH (t + 1) = (1 - M.α * ρ E t) * E.mH t := by
  rw [E.mH_succ, rH_cH]; rfl
lemma mL_step (t : ℕ) : E.mL (t + 1) = (1 - M.α * ℓ E t) * E.mL t := E.mL_succ t

lemma αp_le (t : ℕ) (s : Set ℝ) : M.α * (E.lam t).real s ≤ 1 := by
  nlinarith [M.α_le, M.α_pos, prob_le E t s, prob_nn E t s]

lemma mH_nn (t : ℕ) : 0 ≤ E.mH t := by
  induction t with
  | zero => rw [E.mH_zero]; exact M.mH_pos.le
  | succ t ih => rw [mH_step]; exact mul_nonneg (sub_nonneg.2 (αp_le E t _)) ih
lemma mL_nn (t : ℕ) : 0 ≤ E.mL t := by
  induction t with
  | zero => rw [E.mL_zero]; exact M.mL_pos.le
  | succ t ih => rw [mL_step]; exact mul_nonneg (sub_nonneg.2 (αp_le E t _)) ih

/-- the share of high quality never falls -/
lemma ratio (t : ℕ) : E.mL t * M.mH ≤ M.mL * E.mH t := by
  induction t with
  | zero => rw [E.mH_zero, E.mL_zero]
  | succ t ih =>
    rw [mH_step, mL_step]
    have h1 : M.α * ρ E t ≤ M.α * ℓ E t := mul_le_mul_of_nonneg_left (ρ_le_ℓ E t) M.α_pos.le
    have h2 := αp_le E t (Ici (E.rL t))
    have h3 : 0 ≤ 1 - M.α * ℓ E t := sub_nonneg.2 h2
    have h4 := mul_nonneg M.mL_pos.le (mH_nn E t)
    calc _ = (1 - M.α * ℓ E t) * (E.mL t * M.mH) := by ring
      _ ≤ (1 - M.α * ℓ E t) * (M.mL * E.mH t) := by gcongr
      _ ≤ (1 - M.α * ρ E t) * (M.mL * E.mH t) := by gcongr
      _ = _ := by ring

/-- W in terms of the masses -/
lemma W_mass (t : ℕ) (h : 0 < E.mH t) :
    Wt E t * (E.mH t + E.mL t) = E.mH t * (M.uH - M.cH) - E.mL t * (M.cH - M.uL) := by
  have hs : 0 < E.mH t + E.mL t := by linarith [mL_nn E t]
  unfold Wt; rw [E.q_eq t hs]; field_simp; ring

lemma severe' (M : Market) : M.mH * (M.uH - M.cH) < M.mL * (M.cH - M.uL) := by
  have hs : 0 < M.mH + M.mL := by linarith [M.mH_pos, M.mL_pos]
  have h := M.severe
  have e : M.mH / (M.mH + M.mL) * M.uH + (1 - M.mH / (M.mH + M.mL)) * M.uL =
      (M.mH * M.uH + M.mL * M.uL) / (M.mH + M.mL) := by field_simp; ring
  rw [e, div_lt_iff₀ hs] at h; linarith

lemma W0_neg : Wt E 0 < 0 := by
  have h := W_mass E 0 (by rw [E.mH_zero]; exact M.mH_pos)
  rw [E.mH_zero, E.mL_zero] at h
  have hs : 0 < M.mH + M.mL := by linarith [M.mH_pos, M.mL_pos]
  by_contra hc; push Not at hc
  have := mul_nonneg hc hs.le
  linarith [severe' M]

/-- payoff of the offer c^H -/
lemma VB_ge_high (t : ℕ) : M.α * Wt E t + (1 - M.α) * (M.δ * E.VB (t + 1)) ≤ E.VB t := by
  have h := VB_ge E t (x := M.cH) (cH_pos (M := M)).le
  rwa [pay_high E (by rw [rH_cH])] at h
/-- if c^H is offered with positive probability it is optimal -/
lemma high_opt {t : ℕ} (h : 0 < ρ E t) :
    E.VB t = M.α * Wt E t + (1 - M.α) * (M.δ * E.VB (t + 1)) := by
  obtain ⟨p, hp, h1, h2⟩ := exists_of_pos E h ((offers_le E t).and (E.optB t))
  rw [rH_cH] at h1
  have : p = M.cH := le_antisymm h1 hp
  rw [this, pay_high E (by rw [rH_cH])] at h2
  exact h2.symm

lemma ρ0 : ρ E 0 = 0 := by
  by_contra hne
  have h := high_opt E (lt_of_le_of_ne (prob_nn E 0 _) (Ne.symm hne))
  have h1 := VB_disc E 0
  have h2 := mul_nonneg M.δ_pos.le (VB_nn E (0 + 1))
  have h3 := W0_neg E
  nlinarith [M.α_pos, mul_nonneg M.α_pos.le h2]

/-! ### No date at which c^H is offered often -/

lemma mul_δ_nn (t : ℕ) : 0 ≤ M.δ * E.VB t := mul_nonneg M.δ_pos.le (VB_nn E t)

lemma low_no {t : ℕ} (hr : M.uL < E.rL t) (hq : E.q t < 1) (hv : 0 < E.VB (t + 1) ∨ 0 ≤ E.VB t) :
    ℓ E t = ρ E t := by
  have hs : ∀ᵐ p ∂(E.lam t), p ∈ Ici (E.rL t) ↔ p ∈ Ici M.cH := by
    filter_upwards [E.optB t] with p hp
    constructor
    · intro h1
      by_contra h2
      have h2 : p < E.rH t := by rw [rH_cH]; simpa using h2
      rw [pay_low E h1 h2] at hp
      have h1 : E.rL t ≤ p := h1
      have h3 := VB_disc E t
      have h4 := mul_δ_nn E (t + 1)
      have h5 : 0 < M.α * (1 - E.q t) * -(M.uL - p - M.δ * E.VB (t + 1)) :=
        mul_pos (mul_pos M.α_pos (by linarith)) (by linarith)
      linarith
    · intro h1
      have := rL_lt_rH E t; rw [rH_cH] at this
      exact this.le.trans h1
  unfold ℓ ρ
  rw [measureReal_def, measureReal_def]
  congr 1
  exact measure_congr (by filter_upwards [hs] with p hp using hp)

lemma VL_ge (t : ℕ) : M.α * ρ E t * (M.cH - M.cL) ≤ E.VL t := by
  have := E.prob t
  have h := VL_eq E t
  have h1 : ρ E t * (M.cH - E.rL t) ≤ ∫ p, max (p - E.rL t) 0 ∂(E.lam t) := by
    have e : ρ E t * (M.cH - E.rL t) = ∫ _p in Ici M.cH, (M.cH - E.rL t) ∂(E.lam t) := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    rw [e]
    refine (setIntegral_mono_on (integrable_const _).integrableOn (pos_int E t _).integrableOn
      measurableSet_Ici fun p hp => ?_).trans
      (setIntegral_le_integral (pos_int E t _) (ae_of_all _ fun p => le_max_right _ _))
    have hp : M.cH ≤ p := hp
    exact le_max_of_le_left (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 M.α_pos.le
  have h3 := rL_eq E t
  have h4 : 0 ≤ M.δ * E.VL (t + 1) := mul_nonneg M.δ_pos.le (VL_nn E _)
  have h5 : 0 ≤ (1 - M.α * ρ E t) * (M.δ * E.VL (t + 1)) :=
    mul_nonneg (sub_nonneg.2 (αp_le E t _)) h4
  rw [h3] at h2 h
  rw [h]
  nlinarith

lemma q_lt {t : ℕ} (h : 0 < E.mL t) : E.q t < 1 := by
  have hs : 0 < E.mH t + E.mL t := by linarith [mH_nn E t]
  rw [E.q_eq t hs, div_lt_one hs]; linarith

lemma W_ge {t : ℕ} (h : 0 < ρ E t) : E.VB t ≤ Wt E t := by
  have h1 := high_opt E h
  have h2 := mul_le_mul_of_nonneg_left (VB_disc E t) (sub_nonneg.2 M.α_le)
  have h3 : M.α * E.VB t ≤ M.α * Wt E t := by linarith
  exact le_of_mul_le_mul_left h3 M.α_pos

/-- Step 3 of the proof on paper. It replaces backward induction from a last date. -/
lemma not_often (hF : M.uL - M.cL < M.α * M.δ * (M.cH - M.cL)) (t : ℕ) : 0 < E.VB t →
    0 < E.mH t → ¬ (M.uL - M.cL < M.δ * (M.α * ρ E t * (M.cH - M.cL))) := by
  induction t with
  | zero => intro _ _ h; rw [ρ0] at h; simp at h; linarith [M.cL_lt]
  | succ t ih =>
    intro hv hm h
    have hρ : 0 < ρ E (t + 1) := by
      refine lt_of_le_of_ne (prob_nn E _ _) fun h0 => ?_
      rw [← h0] at h; simp at h; linarith [M.cL_lt]
    have hr : M.uL < E.rL t := by
      have := mul_le_mul_of_nonneg_left (VL_ge E (t + 1)) M.δ_pos.le
      rw [rL_eq]; linarith
    have hstepH := mH_step E t
    have hf0 : 0 ≤ 1 - M.α * ρ E t := sub_nonneg.2 (αp_le E t _)
    have hmt : 0 < E.mH t := by
      refine lt_of_le_of_ne (mH_nn E t) fun h0 => ?_
      rw [hstepH, ← h0, mul_zero] at hm; exact lt_irrefl _ hm
    have hf : 0 < 1 - M.α * ρ E t := by
      refine lt_of_le_of_ne hf0 fun h0 => ?_
      rw [hstepH, ← h0, zero_mul] at hm; exact lt_irrefl _ hm
    have hL : E.mL (t + 1) = (1 - M.α * ρ E t) * E.mL t := by
      rcases (mL_nn E t).lt_or_eq with h0 | h0
      · rw [mL_step, low_no E hr (q_lt E h0) (Or.inl hv)]
      · rw [mL_step, ← h0]; ring
    have hq : E.q (t + 1) = E.q t := by
      have hs : 0 < E.mH t + E.mL t := by linarith [mL_nn E t]
      have hs' : 0 < E.mH (t + 1) + E.mL (t + 1) := by linarith [mL_nn E (t + 1)]
      rw [E.q_eq _ hs, E.q_eq _ hs', hstepH, hL, ← mul_add, mul_div_mul_left _ _ hf.ne']
    have hW : Wt E t = Wt E (t + 1) := by unfold Wt; rw [hq]
    have hW1 := W_ge E hρ
    have hδv : M.δ * E.VB (t + 1) < E.VB (t + 1) := by nlinarith [M.δ_lt]
    have hall : ∀ᵐ p ∂(E.lam t), p ∈ Ici M.cH := by
      filter_upwards [E.optB t] with p hp
      by_contra h2
      have h2 : p < E.rH t := by rw [rH_cH]; simpa using h2
      have h3 := VB_ge_high E t
      have h4 : 0 < M.α * (Wt E t - M.δ * E.VB (t + 1)) := mul_pos M.α_pos (by linarith)
      rcases lt_or_ge p (E.rL t) with h1 | h1
      · rw [pay_none E h1] at hp; linarith
      · rw [pay_low E h1 h2] at hp
        have h5 : 0 ≤ M.α * (1 - E.q t) * -(M.uL - p - M.δ * E.VB (t + 1)) :=
          mul_nonneg (mul_nonneg M.α_pos.le (by linarith [(E.q_mem t).2]))
            (by linarith [mul_δ_nn E (t + 1)])
        linarith
    have hρ1 : ρ E t = 1 := prob_one E measurableSet_Ici hall
    refine ih ?_ hmt ?_
    · exact lt_of_lt_of_le (mul_pos M.δ_pos hv) (VB_disc E t)
    · rw [hρ1]; linarith

/-! ### Buyers get nothing -/

/-- 1 - ρ̄/δ -/
noncomputable def κ (M : Market) : ℝ := 1 - (M.uL - M.cL) / (M.δ * (M.cH - M.cL))

lemma Δ_pos : 0 < M.cH - M.cL := by linarith [M.cL_lt, M.uL_lt]

lemma κ_gt (hF : M.uL - M.cL < M.α * M.δ * (M.cH - M.cL)) : 1 - M.α < κ M := by
  have hd : 0 < M.δ * (M.cH - M.cL) := mul_pos M.δ_pos Δ_pos
  have : (M.uL - M.cL) / (M.δ * (M.cH - M.cL)) < M.α := by rw [div_lt_iff₀ hd]; linarith
  unfold κ; linarith
lemma κ_pos (hF : M.uL - M.cL < M.α * M.δ * (M.cH - M.cL)) : 0 < κ M := by
  linarith [κ_gt hF, M.α_le]

section buyers
variable (hF : M.uL - M.cL < M.α * M.δ * (M.cH - M.cL))
include hF

lemma mH_ge {t : ℕ} (hv : 0 < E.VB t) (hm : 0 < E.mH t) : κ M * E.mH t ≤ E.mH (t + 1) := by
  have h := not_lt.1 (not_often E hF t hv hm)
  have hd : 0 < M.δ * (M.cH - M.cL) := mul_pos M.δ_pos Δ_pos
  have : M.α * ρ E t ≤ (M.uL - M.cL) / (M.δ * (M.cH - M.cL)) := by
    rw [le_div_iff₀ hd]; linarith
  rw [mH_step]
  exact mul_le_mul_of_nonneg_right (by unfold κ; linarith) hm.le

omit hF in
lemma all_trade {t : ℕ} (h : M.δ * E.VB (t + 1) < E.VB t) : ℓ E t = 1 := by
  refine prob_one E measurableSet_Ici ?_
  filter_upwards [E.optB t] with p hp
  by_contra h2
  rw [pay_none E (by simpa using h2)] at hp
  linarith

variable (hG : (1 - M.α) * (M.mL * (M.cH - M.uL)) < κ M * (M.mH * (M.uH - M.cH)))
include hG

lemma alive (h0 : 0 < E.VB 0) (t : ℕ) : 0 < E.VB t ∧ 0 < E.mH t := by
  induction t with
  | zero => exact ⟨h0, by rw [E.mH_zero]; exact M.mH_pos⟩
  | succ t ih =>
    obtain ⟨hv, hm⟩ := ih
    have h1 := mH_ge E hF hv hm
    have hm' : 0 < E.mH (t + 1) := lt_of_lt_of_le (mul_pos (κ_pos hF) hm) h1
    refine ⟨lt_of_le_of_ne (VB_nn E _) fun hz => ?_, hm'⟩
    have hl := all_trade E (t := t) (by rw [← hz, mul_zero]; exact hv)
    have hW : Wt E (t + 1) ≤ 0 := by
      have h2 := VB_ge_high E (t + 1)
      have h3 := mul_nonneg (sub_nonneg.2 M.α_le) (mul_δ_nn E (t + 1 + 1))
      rw [← hz] at h2
      by_contra hc; push Not at hc
      have := mul_pos M.α_pos hc
      linarith
    have h4 := W_mass E (t + 1) hm'
    have h5 : Wt E (t + 1) * (E.mH (t + 1) + E.mL (t + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hW (by linarith [mL_nn E (t + 1)])
    have h6 : E.mL (t + 1) = (1 - M.α) * E.mL t := by rw [mL_step, hl, mul_one]
    have hh : 0 < M.uH - M.cH := sub_pos.2 M.cH_lt
    have hc : 0 < M.cH - M.uL := sub_pos.2 M.uL_lt
    have h7 : κ M * E.mH t * (M.uH - M.cH) ≤ (1 - M.α) * E.mL t * (M.cH - M.uL) := by
      have := mul_le_mul_of_nonneg_right h1 hh.le
      rw [h6] at h4 h5; linarith
    have h8 := mul_le_mul_of_nonneg_right h7 M.mH_pos.le
    have h9 : (1 - M.α) * (M.cH - M.uL) * (E.mL t * M.mH) ≤
        (1 - M.α) * (M.cH - M.uL) * (M.mL * E.mH t) :=
      mul_le_mul_of_nonneg_left (ratio E t) (mul_nonneg (sub_nonneg.2 M.α_le) hc.le)
    have h10 := mul_lt_mul_of_pos_right hG hm
    linarith

/-- the ratio of low to high quality -/
noncomputable def x (t : ℕ) : ℝ := E.mL t / E.mH t

omit hF hG in
lemma x_nn (t : ℕ) : 0 ≤ x E t := div_nonneg (mL_nn E t) (mH_nn E t)

lemma x_anti (h0 : 0 < E.VB 0) (t : ℕ) : x E (t + 1) ≤ x E t := by
  have a1 := (alive E hF hG h0 t).2
  have a2 := (alive E hF hG h0 (t + 1)).2
  unfold x
  rw [div_le_div_iff₀ a2 a1, mL_step, mH_step]
  have h1 : M.α * ρ E t ≤ M.α * ℓ E t := mul_le_mul_of_nonneg_left (ρ_le_ℓ E t) M.α_pos.le
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mL_nn E t) a1.le)
  linarith

lemma x_fall (h0 : 0 < E.VB 0) {t : ℕ} (h : M.δ * E.VB (t + 1) < E.VB t) :
    x E (t + 1) ≤ (1 - M.α) / κ M * x E t := by
  obtain ⟨hv, a1⟩ := alive E hF hG h0 t
  have a2 := (alive E hF hG h0 (t + 1)).2
  have hk := κ_pos hF
  unfold x
  rw [div_mul_div_comm, mL_step, all_trade E h, mul_one]
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.2 M.α_le) (mL_nn E t))
    (mul_pos hk a1) (mH_ge E hF hv a1)

omit hG hF in
lemma trade_again {T : ℕ} (hv : 0 < E.VB T) :
    ∃ t, T ≤ t ∧ M.δ * E.VB (t + 1) < E.VB t := by
  by_contra hc; push Not at hc
  exact growth M.δ_pos (E.VB_lim T) hv fun n _ => hc _ (Nat.le_add_right _ _)

lemma x_small (h0 : 0 < E.VB 0) (k : ℕ) :
    ∃ N, ∀ t, N ≤ t → x E t ≤ ((1 - M.α) / κ M) ^ k * x E 0 := by
  have mono := antitone_nat_of_succ_le (x_anti E hF hG h0)
  induction k with
  | zero => exact ⟨0, fun t _ => by simpa using mono (Nat.zero_le t)⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨s, hs, h⟩ := trade_again E (alive E hF hG h0 N).1
    refine ⟨s + 1, fun t ht => (mono ht).trans ((x_fall E hF hG h0 h).trans ?_)⟩
    have : 0 ≤ (1 - M.α) / κ M := div_nonneg (sub_nonneg.2 M.α_le) (κ_pos hF).le
    calc _ ≤ (1 - M.α) / κ M * (((1 - M.α) / κ M) ^ k * x E 0) := by gcongr; exact hN s hs
      _ = _ := by ring

lemma low_share (h0 : 0 < E.VB 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ t, N ≤ t → 1 - E.q t ≤ ε := by
  have hk := κ_pos hF
  have hθ0 : 0 ≤ (1 - M.α) / κ M := div_nonneg (sub_nonneg.2 M.α_le) hk.le
  have hθ1 : (1 - M.α) / κ M < 1 := by rw [div_lt_one hk]; exact κ_gt hF
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (x E 0)
  rw [zero_mul] at hl
  obtain ⟨k, hk'⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := x_small E hF hG h0 k
  refine ⟨N, fun t ht => le_trans ?_ ((hN t ht).trans hk'.le)⟩
  have a1 := (alive E hF hG h0 t).2
  have hs : 0 < E.mH t + E.mL t := by linarith [mL_nn E t]
  have e : 1 - E.q t = E.mL t / (E.mH t + E.mL t) := by rw [E.q_eq t hs]; field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left (mL_nn E t) a1 (by linarith [mL_nn E t])

omit hF hG in
/-- late in time a buyer's value is at most u^H - c^H and a little more -/
lemma VB_bound {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : ∀ t, N ≤ t → 1 - E.q t ≤ ε) (t : ℕ) (ht : N ≤ t) :
    E.VB t ≤ M.uH - M.cH + ε * (M.uL - M.cL) / (1 - M.δ) := by
  set B := M.uH - M.cH + ε * (M.uL - M.cL) / (1 - M.δ) with hB
  have hd : 0 < 1 - M.δ := sub_pos.2 M.δ_lt
  have ha : 0 < M.uL - M.cL := sub_pos.2 M.cL_lt
  have hh : 0 < M.uH - M.cH := sub_pos.2 M.cH_lt
  have hεa : 0 ≤ ε * (M.uL - M.cL) := mul_nonneg hε ha.le
  have hBh : M.uH - M.cH ≤ B := by rw [hB]; linarith [div_nonneg hεa hd.le]
  have hBε : ε * (M.uL - M.cL) ≤ (1 - M.δ) * B := by
    rw [hB, mul_add, mul_div_cancel₀ _ hd.ne']; linarith [mul_pos hd hh]
  have hB0 : 0 < B := hh.trans_le hBh
  by_contra hc; push Not at hc
  have hl : Tendsto (fun n => M.δ ^ n * (fun s => E.VB s - B) (t + n)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one M.δ_pos.le M.δ_lt).mul_const B
    have := (E.VB_lim t).sub h1
    simpa [mul_sub] using this
  refine growth (f := fun s => E.VB s - B) M.δ_pos hl (sub_pos.2 hc) fun n hn => ?_
  have hn : 0 < E.VB (t + n) - B := hn
  show E.VB (t + n) - B ≤ M.δ * (E.VB (t + n + 1) - B)
  have hq := hN (t + n) (by omega)
  have hq1 := (E.q_mem (t + n)).2
  obtain ⟨y, _, hy⟩ := (E.VB_val (t + n)).1
  have hv := mul_δ_nn E (t + n + 1)
  rcases le_or_gt (E.rH (t + n)) y with h1 | h1
  · rw [pay_high E h1] at hy
    rw [rH_cH] at h1
    have hW : E.q (t + n) * M.uH + (1 - E.q (t + n)) * M.uL - y ≤ B := by
      have := mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 (M.uL_lt.trans M.cH_lt).le)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hW M.α_pos.le
    -- if δ v' < B then v ≤ B
    have h3 : B < M.δ * E.VB (t + n + 1) := by
      by_contra hh2; push Not at hh2
      have := mul_le_mul_of_nonneg_left hh2 (sub_nonneg.2 M.α_le)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3.le M.α_pos.le
    have h5 := mul_pos hd hB0
    -- v ≤ αB + (1-α)δv'
    have h6 : 0 ≤ (1 - M.α) * (M.δ * B) :=
      mul_nonneg (sub_nonneg.2 M.α_le) (mul_nonneg M.δ_pos.le hB0.le)
    have h7 : E.VB (t + n) ≤ M.δ * E.VB (t + n + 1) := by linarith
    have h8 : B < E.VB (t + n + 1) := by
      by_contra hh2; push Not at hh2
      have := mul_le_mul_of_nonneg_left hh2 M.δ_pos.le
      linarith
    have h9 : E.VB (t + n) ≤ M.α * B + (1 - M.α) * (M.δ * E.VB (t + n + 1)) := by linarith
    have h10 : 0 ≤ M.α * (M.δ * (E.VB (t + n + 1) - B)) :=
      mul_nonneg M.α_pos.le (mul_nonneg M.δ_pos.le (by linarith))
    have h11 : 0 ≤ (1 - M.α) * ((1 - M.δ) * B) := mul_nonneg (sub_nonneg.2 M.α_le) h5.le
    linarith
  · rcases le_or_gt (E.rL (t + n)) y with h2 | h2
    · rw [pay_low E h2 h1] at hy
      have h3 := rL_ge E (t + n)
      have h4 : M.α * (1 - E.q (t + n)) * (M.uL - y - M.δ * E.VB (t + n + 1)) ≤
          M.α * (1 - E.q (t + n)) * (M.uL - M.cL) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg M.α_pos.le (by linarith))
      have h5 : M.α * (1 - E.q (t + n)) ≤ ε := by
        have := mul_le_mul_of_nonneg_right M.α_le (sub_nonneg.2 hq1); linarith
      have h6 := mul_le_mul_of_nonneg_right h5 ha.le
      linarith
    · rw [pay_none E h2] at hy
      have := mul_pos hd hB0
      linarith

theorem VB_zero_first : E.VB 0 = 0 := by
  by_contra hne
  have h0 : 0 < E.VB 0 := lt_of_le_of_ne (VB_nn E 0) (Ne.symm hne)
  have hd : 0 < 1 - M.δ := sub_pos.2 M.δ_lt
  have ha : 0 < M.uL - M.cL := sub_pos.2 M.cL_lt
  have hh : 0 < M.uH - M.cH := sub_pos.2 M.cH_lt
  have hu : 0 < M.uH - M.uL := sub_pos.2 (M.uL_lt.trans M.cH_lt)
  set C := (M.uL - M.cL) / (1 - M.δ) + (M.uL - M.cL) + (M.uH - M.uL) with hC
  have hCp : 0 < C := by have := div_pos ha hd; linarith
  set ε := (1 - M.δ) * (M.uH - M.cH) / (2 * C) with hε
  have hεp : 0 < ε := div_pos (mul_pos hd hh) (by linarith)
  have hεC : ε * C = (1 - M.δ) * (M.uH - M.cH) / 2 := by rw [hε]; field_simp
  obtain ⟨N, hN⟩ := low_share E hF hG h0 hεp
  obtain ⟨t, ht, hv⟩ := trade_again E (alive E hF hG h0 N).1
  obtain ⟨v0, m0⟩ := alive E hF hG h0 t
  have hq := hN t ht
  have hq1 := (E.q_mem t).2
  -- the low offer is made with positive probability
  have hρ : ρ E t < 1 := by
    have h1 := not_lt.1 (not_often E hF t v0 m0)
    have hP : 0 < M.α * M.δ * (M.cH - M.cL) := mul_pos (mul_pos M.α_pos M.δ_pos) Δ_pos
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hP.le
    linarith
  have hlow : ∃ p, E.rL t ≤ p ∧ p < E.rH t ∧
      buyerPay M (E.q t) (E.rH t) (E.rL t) (E.VB (t + 1)) p = E.VB t := by
    by_contra hc; push Not at hc
    have hl := all_trade E hv
    have := E.prob t
    have hae : ∀ᵐ p ∂(E.lam t), E.rL t ≤ p := by
      have h0 : (E.lam t).real (Ici (E.rL t))ᶜ = 0 := by
        have h1 := probReal_add_probReal_compl (μ := E.lam t) (measurableSet_Ici (a := E.rL t))
        have h2 : (E.lam t).real (Ici (E.rL t)) = 1 := hl
        linarith
      rw [measureReal_eq_zero_iff] at h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
      simpa using hp
    have : ρ E t = 1 := by
      refine prob_one E measurableSet_Ici ?_
      filter_upwards [hae, E.optB t] with p h1 h2
      by_contra h3
      exact hc p h1 (by rw [rH_cH]; simpa using h3) h2
    linarith
  obtain ⟨p, p1, p2, p3⟩ := hlow
  rw [pay_low E p1 p2] at p3
  have hv' := mul_δ_nn E (t + 1)
  have hr := rL_ge E t
  have b1 : (1 - E.q t) * (M.uL - p - M.δ * E.VB (t + 1)) ≤ ε * (M.uL - M.cL) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hq ha.le)
  have b2 := mul_le_mul_of_nonneg_left b1 M.α_pos.le
  have b3 := VB_ge_high E t
  have b4 : Wt E t ≤ M.δ * E.VB (t + 1) + ε * (M.uL - M.cL) := by
    have : M.α * Wt E t ≤ M.α * (M.δ * E.VB (t + 1) + ε * (M.uL - M.cL)) := by linarith
    exact le_of_mul_le_mul_left this M.α_pos
  have b5 : M.uH - M.cH - ε * (M.uH - M.uL) ≤ Wt E t := by
    have := mul_le_mul_of_nonneg_right hq hu.le
    unfold Wt; linarith
  have b6 := VB_bound E hεp.le hN (t + 1) (by omega)
  have b7 := mul_le_mul_of_nonneg_left b6 M.δ_pos.le
  have b8 : M.δ * (ε * (M.uL - M.cL) / (1 - M.δ)) ≤ ε * ((M.uL - M.cL) / (1 - M.δ)) := by
    rw [mul_div_assoc]
    have := mul_le_mul_of_nonneg_right M.δ_lt.le (mul_nonneg hεp.le (div_pos ha hd).le)
    linarith
  have b9 : ε * C = ε * ((M.uL - M.cL) / (1 - M.δ)) + ε * (M.uL - M.cL) + ε * (M.uH - M.uL) := by
    rw [hC]; ring
  have := mul_pos hd hh
  linarith

end buyers

/-! ### Low quality sellers get u^L - c^L -/

section low
variable (h0 : E.VB 0 = 0)
include h0

lemma VB_all (t : ℕ) : E.VB t = 0 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h1 := VB_disc E t
    rw [ih] at h1
    have h2 := VB_nn E (t + 1)
    by_contra hc
    have := mul_pos M.δ_pos (lt_of_le_of_ne h2 (Ne.symm hc)); linarith

/-- a date at which high quality is not worth c^H -/
lemma cold {t : ℕ} (hW : Wt E t < 0) (hL : 0 < E.mL t) :
    M.uL ≤ E.rL t ∧ E.VL t = M.δ * E.VL (t + 1) ∧ (M.uL < E.rL t → ℓ E t = 0) := by
  have hq : 0 < M.α * (1 - E.q t) := mul_pos M.α_pos (by linarith [q_lt E hL])
  have v0 := VB_all E h0 t
  have v1 := VB_all E h0 (t + 1)
  have hr : M.uL ≤ E.rL t := by
    have h1 := VB_ge E t (x := E.rL t) (M.cL_nn.trans (rL_ge E t))
    rw [pay_low E le_rfl (rL_lt_rH E t), v0, v1] at h1
    by_contra hc; push Not at hc
    have := mul_pos hq (sub_pos.2 hc); linarith
  have hle : ∀ᵐ p ∂(E.lam t), p < E.rL t ∨ p ≤ M.uL := by
    filter_upwards [E.optB t] with p hp
    by_contra hc; push Not at hc
    rcases le_or_gt (E.rH t) p with h1 | h1
    · have h2 := h1; rw [rH_cH] at h2
      rw [pay_high E h1, v0, v1] at hp
      unfold Wt at hW
      have := mul_neg_of_pos_of_neg M.α_pos
        (show E.q t * M.uH + (1 - E.q t) * M.uL - p < 0 by linarith)
      linarith
    · rw [pay_low E hc.1 h1, v0, v1] at hp
      have := mul_pos hq (sub_pos.2 hc.2); linarith
  refine ⟨hr, ?_, fun hlt => ?_⟩
  · have h := VL_eq E t
    have h0 : ∫ p, max (p - E.rL t) 0 ∂(E.lam t) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hle] with p hp
      rcases hp with hp | hp
      · exact max_eq_right (by linarith)
      · exact max_eq_right (by linarith)
    rw [h0, mul_zero, add_zero] at h; exact h
  · refine prob_zero E ?_
    filter_upwards [hle] with p hp hc
    have hc : E.rL t ≤ p := hc
    rcases hp with hp | hp <;> linarith

theorem VL_first : E.VL 0 = M.uL - M.cL := by
  have hL0 : 0 < E.mL 0 := by rw [E.mL_zero]; exact M.mL_pos
  obtain ⟨h1, h2, _⟩ := cold E h0 (W0_neg E) hL0
  have h3 := rL_eq E 0
  refine le_antisymm ?_ (by linarith)
  by_contra hc; push Not at hc
  have st : ∀ n, M.uL - M.cL < E.VL n ∧ E.mH n = M.mH ∧ E.mL n = M.mL := by
    intro n
    induction n with
    | zero => exact ⟨hc, E.mH_zero, E.mL_zero⟩
    | succ n ih =>
      have W : Wt E n < 0 := by
        have e := W_mass E n (by rw [ih.2.1]; exact M.mH_pos)
        rw [ih.2.1, ih.2.2] at e
        by_contra hcc; push Not at hcc
        have := mul_nonneg hcc (add_pos M.mH_pos M.mL_pos).le
        linarith [severe' M]
      obtain ⟨-, b2, b3⟩ := cold E h0 W (by rw [ih.2.2]; exact M.mL_pos)
      have b4 := rL_eq E n
      have hl := b3 (by linarith [ih.1])
      have hρ : ρ E n = 0 := le_antisymm ((ρ_le_ℓ E n).trans hl.le) (prob_nn E n _)
      refine ⟨?_, ?_, ?_⟩
      · have h5 := VL_nn E (n + 1)
        have := mul_le_mul_of_nonneg_right M.δ_lt.le h5
        linarith [ih.1]
      · rw [mH_step, hρ, ih.2.1]; ring
      · rw [mL_step, hl, ih.2.2]; ring
  refine growth M.δ_pos (E.VL_lim 0) (by linarith [M.cL_lt]) fun n _ => ?_
  obtain ⟨-, a, b⟩ := st (0 + n)
  have W : Wt E (0 + n) < 0 := by
    have e := W_mass E (0 + n) (by rw [a]; exact M.mH_pos)
    rw [a, b] at e
    by_contra hcc; push Not at hcc
    have := mul_nonneg hcc (add_pos M.mH_pos M.mL_pos).le
    linarith [severe' M]
  exact (cold E h0 W (by rw [b]; exact M.mL_pos)).2.1.le

end low

end eq

/-! ## The theorem -/

lemma F1_use {M : Market} (h : M.F1) : M.uL - M.cL < M.α * M.δ * (M.cH - M.cL) := by
  have h1 := lt_of_lt_of_le h (min_le_right _ _)
  have hd : 0 < M.cH - M.cL := Δ_pos
  rw [div_lt_one (mul_pos M.α_pos M.δ_pos), Market.rbar, div_lt_iff₀ hd] at h1
  exact h1

lemma F2_use {M : Market} (h1 : M.F1) (h : M.F2) :
    (1 - M.α) * (M.mL * (M.cH - M.uL)) < κ M * (M.mH * (M.uH - M.cH)) := by
  have hk := κ_pos (F1_use h1)
  have hd : 0 < M.cH - M.cL := Δ_pos
  have ek : 1 - M.rbar / M.δ = κ M := by
    unfold κ Market.rbar; rw [div_div, mul_comm (M.cH - M.cL)]
  have hs : 0 < M.mH + M.mL := add_pos M.mH_pos M.mL_pos
  have eq1 : (1 - M.rbar / M.δ) * M.q /
      ((1 - M.rbar / M.δ) * M.q + (1 - M.α) * (1 - M.q)) =
      κ M * M.mH / (κ M * M.mH + (1 - M.α) * M.mL) := by
    have e2 : 1 - M.q = M.mL / (M.mH + M.mL) := by unfold Market.q; field_simp; ring
    rw [ek, e2, Market.q, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_div_div_cancel_right₀ hs.ne']
  unfold Market.F2 at h
  have hα : 0 ≤ 1 - M.α := sub_nonneg.2 M.α_le
  have hden : 0 < κ M * M.mH + (1 - M.α) * M.mL :=
    add_pos_of_pos_of_nonneg (mul_pos hk M.mH_pos) (mul_nonneg hα M.mL_pos.le)
  have hu : 0 < M.uH - M.cL := by linarith [M.cH_lt]
  rw [eq1, Market.qhat, div_lt_div_iff₀ hu hden] at h
  have : 0 ≤ (1 - M.α) * M.mL * (M.uL - M.cL) :=
    mul_nonneg (mul_nonneg hα M.mL_pos.le) (sub_pos.2 M.cL_lt).le
  linarith

/-- The conjecture of footnote 8: with an infinite horizon, under (F.1) and (F.2), the payoffs of
every decentralized market equilibrium are the competitive ones. -/
theorem payoffs_competitive (M : Market) (h1 : M.F1) (h2 : M.F2) (E : DME M) :
    E.VB 0 = 0 ∧ E.VH 0 = 0 ∧ E.VL 0 = M.uL - M.cL := by
  have h := VB_zero_first E (F1_use h1) (F2_use h1 h2)
  exact ⟨h, VH_zero E 0, VL_first E h⟩

/-! ## Without (F.2) -/

/-- offers `a` with probability `w` and `0` otherwise -/
noncomputable def two (w a : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac a + ENNReal.ofReal (1 - w) • Measure.dirac 0

section two
variable {w a : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)

lemma two_int (f : ℝ → ℝ) : Integrable f (two w a) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

include h0 h1

lemma two_prob : IsProbabilityMeasure (two w a) := by
  constructor
  simp only [two, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

lemma two_val (f : ℝ → ℝ) : ∫ p, f p ∂(two w a) = w * f a + (1 - w) * f 0 := by
  unfold two
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma two_set (f : ℝ → ℝ) (x : ℝ) : ∫ p in Ici x, f p ∂(two w a) =
    w * (if x ≤ a then f a else 0) + (1 - w) * (if x ≤ 0 then f 0 else 0) := by
  rw [← integral_indicator measurableSet_Ici, two_val h0 h1]
  simp [indicator_apply]

lemma two_real (x : ℝ) : (two w a).real (Ici x) =
    w * (if x ≤ a then 1 else 0) + (1 - w) * (if x ≤ 0 then 1 else 0) := by
  have := two_prob (a := a) h0 h1
  have h := two_set (a := a) h0 h1 (fun _ => 1) x
  rw [setIntegral_const] at h; simpa using h

lemma sellerPay_two (M : Market) (c V' x : ℝ) : sellerPay M c (two w a) V' x =
    M.α * (w * (if x ≤ a then a - c else 0) + (1 - w) * (if x ≤ 0 then 0 - c else 0)) +
    (1 - M.α * (w * (if x ≤ a then 1 else 0) + (1 - w) * (if x ≤ 0 then 1 else 0))) *
      (M.δ * V') := by
  unfold sellerPay; rw [two_set h0 h1, two_real h0 h1]
end two

lemma two_ae {w a : ℝ} {P : ℝ → Prop} (ha : P a) (h0 : P 0) : ∀ᵐ p ∂(two w a), P p := by
  unfold two
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact ha) _
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h0) _

lemma two_ae_one {a : ℝ} {P : ℝ → Prop} (ha : P a) : ∀ᵐ p ∂(two 1 a), P p := by
  have : two 1 a = Measure.dirac a := by simp [two]
  rw [this, ae_dirac_eq]; exact ha

/-- α = δ = 1/2, c^L = 1, u^L = 2, c^H = 6, u^H = 10, one high to three low -/
noncomputable def M₀ : Market where
  α := 1/2
  δ := 1/2
  uH := 10
  uL := 2
  cH := 6
  cL := 1
  mH := 1
  mL := 3
  α_pos := by norm_num
  α_le := by norm_num
  δ_pos := by norm_num
  δ_lt := by norm_num
  cL_nn := by norm_num
  cL_lt := by norm_num
  uL_lt := by norm_num
  cH_lt := by norm_num
  mH_pos := by norm_num
  mL_pos := by norm_num
  severe := by norm_num

/-- `x` at date 0, `y` at date 1, `z` later -/
def sq (x y z : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | _ + 2 => z

lemma sq_lim {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (t : ℕ) :
    Tendsto (fun n => M₀.δ ^ n * sq x y z (t + n)) atTop (𝓝 0) := by
  have hb : ∀ n, 0 ≤ sq x y z n ∧ sq x y z n ≤ x + y + z := by
    intro n; rcases n with _ | _ | n <;> simp only [sq] <;> constructor <;> linarith
  have hd : (0:ℝ) ≤ M₀.δ := by norm_num [M₀]
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hd n) (hb _).1)
    (fun n => mul_le_mul_of_nonneg_left (hb _).2 (pow_nonneg hd n)) ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hd (by norm_num [M₀])).mul_const (x + y + z)
  simpa using this

/-- probability of the serious offer, and the offer -/
noncomputable def w₀ : ℕ → ℝ := sq 1 (2/3) (1/2)
noncomputable def a₀ : ℕ → ℝ := sq (3/2) 2 6
lemma w₀_nn (t : ℕ) : 0 ≤ w₀ t := by rcases t with _ | _ | t <;> norm_num [w₀, sq]
lemma w₀_le (t : ℕ) : w₀ t ≤ 1 := by rcases t with _ | _ | t <;> norm_num [w₀, sq]

noncomputable def mass (x y : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | n + 2 => (3/4) ^ n

/-- The equilibrium: date 0 all offer 3/2; date 1 two thirds offer 2; later half offer 6; the
others make an offer that nobody takes. -/
noncomputable def E₀ : DME M₀ where
  lam t := two (w₀ t) (a₀ t)
  prob t := two_prob (w₀_nn t) (w₀_le t)
  supp t := two_ae (by rcases t with _ | _ | t <;> norm_num [a₀, sq]) le_rfl
  mean t := two_int _
  rH _ := 6
  rL := sq (3/2) 2 2
  VH := sq 0 0 0
  VL := sq (1/2) 1 2
  VB := sq (3/16) 0 0
  mH := mass 1 1
  mL := mass 3 (3/2)
  q := sq (1/4) (2/5) (1/2)
  VH_val t := by
    rcases t with _ | _ | t
    · refine ⟨⟨7, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (3/2 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨7, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (2 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨7, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (6 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
  VL_val t := by
    rcases t with _ | _ | t
    · refine ⟨⟨3/2, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (3/2 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨2, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (2 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨2, by norm_num, ?_⟩, ?_⟩
      · rw [sellerPay_two (w₀_nn _) (w₀_le _)]; norm_num [w₀, a₀, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        rw [sellerPay_two (w₀_nn _) (w₀_le _)]
        simp only [w₀, a₀, sq, M₀]
        by_cases h1 : x ≤ (6 : ℝ) <;> by_cases h2 : x ≤ 0 <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
  VB_val t := by
    rcases t with _ | _ | t
    · refine ⟨⟨3/2, by norm_num, ?_⟩, ?_⟩
      · norm_num [buyerPay, I, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        simp only [buyerPay, I, sq, M₀]
        by_cases h1 : 6 ≤ x <;> by_cases h2 : (3/2 : ℝ) ≤ x <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨0, by norm_num, ?_⟩, ?_⟩
      · norm_num [buyerPay, I, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        simp only [buyerPay, I, sq, M₀]
        by_cases h1 : 6 ≤ x <;> by_cases h2 : (2 : ℝ) ≤ x <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
    · refine ⟨⟨0, by norm_num, ?_⟩, ?_⟩
      · norm_num [buyerPay, I, sq, M₀]
      · rintro _ ⟨x, hx, rfl⟩
        simp only [buyerPay, I, sq, M₀]
        by_cases h1 : 6 ≤ x <;> by_cases h2 : (2 : ℝ) ≤ x <;>
          simp only [h1, h2, if_true, if_false] <;> linarith
  VH_lim := sq_lim le_rfl le_rfl le_rfl
  VL_lim := sq_lim (by norm_num) (by norm_num) (by norm_num)
  VB_lim := sq_lim (by norm_num) le_rfl le_rfl
  mH_zero := rfl
  mL_zero := rfl
  mH_succ t := by
    rw [two_real (w₀_nn _) (w₀_le _)]
    rcases t with _ | _ | t
    · norm_num [w₀, a₀, sq, mass, M₀]
    · norm_num [w₀, a₀, sq, mass, M₀]
    · simp only [w₀, a₀, sq, mass, M₀]; rw [pow_succ]; norm_num; ring
  mL_succ t := by
    rw [two_real (w₀_nn _) (w₀_le _)]
    rcases t with _ | _ | t
    · norm_num [w₀, a₀, sq, mass, M₀]
    · norm_num [w₀, a₀, sq, mass, M₀]
    · simp only [w₀, a₀, sq, mass, M₀]; rw [pow_succ]; norm_num; ring
  q_eq t _ := by
    rcases t with _ | _ | t
    · norm_num [sq, mass]
    · norm_num [sq, mass]
    · simp only [sq, mass]
      have : (0:ℝ) < (3/4) ^ t := by positivity
      field_simp; norm_num
  q_mem t := by rcases t with _ | _ | t <;> norm_num [sq]
  resH t := by rcases t with _ | _ | t <;> norm_num [sq, M₀]
  resL t := by rcases t with _ | _ | t <;> norm_num [sq, M₀]
  optB t := by
    rcases t with _ | _ | t
    · exact two_ae_one (by norm_num [buyerPay, I, sq, M₀, a₀])
    · exact two_ae (by norm_num [buyerPay, I, sq, M₀, a₀]) (by norm_num [buyerPay, I, sq, M₀])
    · exact two_ae (by norm_num [buyerPay, I, sq, M₀, a₀]) (by norm_num [buyerPay, I, sq, M₀])

/-- Under (F.1) alone the payoffs need not be competitive. -/
theorem F2_needed : ∃ M : Market, M.F1 ∧ ¬ M.F2 ∧ ∃ E : DME M,
    E.VB 0 = 3/16 ∧ E.VL 0 = 1/2 ∧ M.uL - M.cL = 1 := by
  refine ⟨M₀, ?_, ?_, E₀, rfl, rfl, by norm_num [M₀]⟩
  · norm_num [Market.F1, Market.rbar, M₀]
  · norm_num [Market.F2, Market.rbar, Market.qhat, Market.q, M₀]

/-- (F.1) and (F.2) hold together for some market -/
theorem F1_F2_together : ∃ M : Market, M.F1 ∧ M.F2 := by
  let M : Market :=
    { α := 9/10
      δ := 9/10
      uH := 20
      uL := 2
      cH := 11
      cL := 1
      mH := 9
      mL := 11
      α_pos := by norm_num
      α_le := by norm_num
      δ_pos := by norm_num
      δ_lt := by norm_num
      cL_nn := by norm_num
      cL_lt := by norm_num
      uL_lt := by norm_num
      cH_lt := by norm_num
      mH_pos := by norm_num
      mL_pos := by norm_num
      severe := by norm_num }
  refine ⟨M, ?_, ?_⟩
  · norm_num [Market.F1, Market.rbar, M]
  · norm_num [Market.F2, Market.rbar, Market.qhat, Market.q, M]

end Lemons

#print axioms Lemons.payoffs_competitive
#print axioms Lemons.F2_needed
#print axioms Lemons.F1_F2_together
