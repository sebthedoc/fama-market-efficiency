/-
Law IV: the game link.

Static / stationary algebra of the symmetric `N`-insider linear game.

What is formalized here is algebra and elementary real analysis. The continuous-time
inputs are taken as *definitions*:
* the stationary error variance after a deviation to slope `z`,
  `U = D / (2 (d + λ z))`, with `D = S + λ² σ²`, `d = a + λ (rivals' total slope)`;
* Bayesian consistency of the price rule, `λ = c(V)/σ²` and `λ Σ bᵢ = q(V)`;
* average profit `z U - z² U / (2T) - k T` of an insider with slope `z`, capacity `T`.
The filtering / innovations theorem behind them is NOT formalized.

Notation: `S` is the paper's `Σ`; `A V = S - 2aV`; `V0 = S/(2a)`; `V∞ = 2k`.
-/
import Mathlib

namespace LawIV

set_option linter.unusedSectionVars false

open Real Set
open _root_.Finset hiding Icc Ioo Ico Ioc

noncomputable section

variable {S a k σ V d D l z : ℝ}

/-! ## 0. Primitives -/

/-- `A(V) = S - 2 a V`. -/
def A (S a V : ℝ) : ℝ := S - 2 * a * V
/-- Revenue function `c(V) = σ √A(V)`. -/
def cc (S a σ V : ℝ) : ℝ := σ * √(A S a V)
/-- `q(V) = A(V)/V`. -/
def q (S a V : ℝ) : ℝ := A S a V / V
/-- Price impact `λ = c(V)/σ²`. -/
def lam (S a σ V : ℝ) : ℝ := cc S a σ V / σ ^ 2
/-- The envelope `Φ(V) = c(V) (1 - √(2k/V))`. -/
def Phi (S a k σ V : ℝ) : ℝ := cc S a σ V * (1 - √(2 * k / V))
/-- Prior (no-trade) variance, used for `a > 0`. -/
def V0 (S a : ℝ) : ℝ := S / (2 * a)
/-- Monopoly / peak variance `V₁ = (V₀² · 2k)^{1/3}`. -/
def V1 (S a k : ℝ) : ℝ := (V0 S a ^ 2 * (2 * k)) ^ ((3 : ℝ)⁻¹)
/-- Collapse threshold `F_c = Φ(V₁)`. -/
def Fc (S a k σ : ℝ) : ℝ := Phi S a k σ (V1 S a k)

lemma lam_pos (hσ : 0 < σ) (hA : 0 < A S a V) : 0 < lam S a σ V :=
  div_pos (mul_pos hσ (sqrt_pos.2 hA)) (pow_pos hσ 2)

/-- Noise-plus-signal variance on the equilibrium price rule. -/
lemma D_eq (hσ : 0 < σ) (hA : 0 ≤ A S a V) :
    S + lam S a σ V ^ 2 * σ ^ 2 = S + A S a V := by
  have h : √(A S a V) ^ 2 = A S a V := sq_sqrt hA
  have : σ ≠ 0 := hσ.ne'
  unfold lam cc
  field_simp
  rw [h]

/-- Bayesian consistency: on path the error variance is `V` itself. -/
lemma onpath_variance (hσ : 0 < σ) (hV : 0 < V) (ha : 0 ≤ a) (hA : 0 < A S a V) :
    (S + lam S a σ V ^ 2 * σ ^ 2) / (2 * (a + q S a V)) = V := by
  have hq : 0 < q S a V := div_pos hA hV
  have h2 : 2 * (a + q S a V) ≠ 0 := by positivity
  rw [D_eq hσ hA.le, div_eq_iff h2]
  unfold q A; field_simp; ring

/-! ## 1. Optimal capacity (intensity) -/

/-- Average profit at slope `z`, capacity `T`, error variance `U`. -/
def payT (k z T U : ℝ) : ℝ := z * U - z ^ 2 * U / (2 * T) - k * T
/-- Profit after optimizing capacity. -/
def payRed (k z U : ℝ) : ℝ := z * (U - √(2 * k * U))
/-- Optimal capacity `T = z √(U/(2k))`. -/
def Topt (k z U : ℝ) : ℝ := z * √(U / (2 * k))

/-- Exact loss from a non-optimal capacity. -/
lemma payRed_sub_payT {T U : ℝ} (hk : 0 < k) (hU : 0 ≤ U) (hT : 0 < T) :
    payRed k z U - payT k z T U = (z * √U - √(2 * k) * T) ^ 2 / (2 * T) := by
  have h1 : √U ^ 2 = U := sq_sqrt hU
  have h2 : √(2 * k) ^ 2 = 2 * k := sq_sqrt (by positivity)
  unfold payRed payT
  rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * k)]
  field_simp
  linear_combination (-(z ^ 2)) * h1 - T ^ 2 * h2

lemma payT_le_payRed {T U : ℝ} (hk : 0 < k) (hU : 0 ≤ U) (hT : 0 < T) :
    payT k z T U ≤ payRed k z U := by
  have h := payRed_sub_payT (z := z) hk hU hT
  have : 0 ≤ (z * √U - √(2 * k) * T) ^ 2 / (2 * T) := by positivity
  linarith

/-- The optimal intensity attains the reduced payoff. -/
lemma payT_Topt {U : ℝ} (hk : 0 < k) (hU : 0 < U) (hz : 0 < z) :
    payT k z (Topt k z U) U = payRed k z U := by
  have hT : 0 < Topt k z U := mul_pos hz (sqrt_pos.2 (by positivity))
  have h := payRed_sub_payT (z := z) hk hU.le hT
  have h0 : z * √U - √(2 * k) * Topt k z U = 0 := by
    have h2 : √(2 * k) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    unfold Topt
    rw [sqrt_div hU.le]
    field_simp
    ring
  rw [h0] at h
  simp at h
  linarith

/-! ## 2. Best response against a frozen price rule -/

/-- Deviation variance `U(z) = D / (2 (d + l z))`. -/
def Udev (d D l z : ℝ) : ℝ := D / (2 * (d + l * z))
/-- Deviation payoff, capacity already optimized. -/
def pay (d D l k z : ℝ) : ℝ := payRed k z (Udev d D l z)
/-- `z` is a best response among all nonnegative, stable slopes. -/
def IsBR (d D l k z : ℝ) : Prop :=
  0 ≤ z ∧ 0 < d + l * z ∧ ∀ y, 0 ≤ y → 0 < d + l * y → pay d D l k y ≤ pay d D l k z

/-- `s(z) = √(U(z)/(2k))`. -/
def sd (d D l k z : ℝ) : ℝ := √(Udev d D l z / (2 * k))

lemma sd_pos (hk : 0 < k) (hD : 0 < D) (hw : 0 < d + l * z) : 0 < sd d D l k z := by
  unfold sd Udev; apply sqrt_pos.2; positivity

lemma sd_sq (hk : 0 < k) (hD : 0 < D) (hw : 0 < d + l * z) :
    4 * k * sd d D l k z ^ 2 * (d + l * z) = D := by
  have h : 0 ≤ Udev d D l z / (2 * k) := by unfold Udev; positivity
  unfold sd
  rw [sq_sqrt h]
  have := hw.ne'
  unfold Udev
  field_simp
  ring

/-- The deviation payoff is concave in `s`. -/
lemma l_mul_pay (hk : 0 < k) (hD : 0 < D) (hw : 0 < d + l * z) :
    l * pay d D l k z =
      D / 2 - D / (2 * sd d D l k z) - 2 * k * d * sd d D l k z ^ 2
        + 2 * k * d * sd d D l k z := by
  set s := sd d D l k z with hs
  have hs0 : 0 < s := sd_pos hk hD hw
  have h4 : 4 * k * s ^ 2 * (d + l * z) = D := sd_sq hk hD hw
  have hU : Udev d D l z = 2 * k * s ^ 2 := by
    have hw' := hw.ne'
    unfold Udev
    rw [← h4]
    field_simp
    ring
  have hr : √(2 * k * Udev d D l z) = 2 * k * s := by
    rw [hU, show 2 * k * (2 * k * s ^ 2) = (2 * k * s) ^ 2 by ring,
      sqrt_sq (by positivity)]
  unfold pay payRed
  rw [hr, hU, ← h4]
  field_simp
  ring

/-- **Optimality identity.** If `D = 4kd s*²(2s* - 1)`, the slope `z* = 2d(s* - 1)/l`
beats every stable slope `y` by an explicit square. -/
theorem br_identity (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) (hd : 0 < d) {st y : ℝ}
    (hst : 1 / 2 < st) (hFOC : D = 4 * k * d * st ^ 2 * (2 * st - 1))
    (hy : 0 < d + l * y) :
    l * (pay d D l k (2 * d * (st - 1) / l) - pay d D l k y) =
      2 * k * d * (sd d D l k y - st) ^ 2 * (sd d D l k y + 2 * st - 1) / sd d D l k y := by
  have hst0 : 0 < st := by linarith
  have h2 : 0 < 2 * st - 1 := by linarith
  have hw : d + l * (2 * d * (st - 1) / l) = d * (2 * st - 1) := by
    have := hl.ne'; field_simp; ring
  have hw0 : 0 < d + l * (2 * d * (st - 1) / l) := by rw [hw]; positivity
  have hs : sd d D l k (2 * d * (st - 1) / l) = st := by
    have hU : Udev d D l (2 * d * (st - 1) / l) / (2 * k) = st ^ 2 := by
      unfold Udev
      rw [hw, hFOC, div_div, div_eq_iff (by positivity)]
      ring
    unfold sd
    rw [hU, sqrt_sq hst0.le]
  have hsy := sd_pos (z := y) hk hD hy
  rw [mul_sub, l_mul_pay hk hD hw0, l_mul_pay hk hD hy, hs]
  generalize sd d D l k y = s at hsy ⊢
  have := hsy.ne'
  have := hst0.ne'
  rw [hFOC]
  field_simp
  ring

/-- The first-order root exists and is larger than `1/2`. -/
lemma exists_foc_root (hk : 0 < k) (hD : 0 < D) (hd : 0 < d) :
    ∃ st : ℝ, 1 / 2 < st ∧ D = 4 * k * d * st ^ 2 * (2 * st - 1) := by
  set K := D / (4 * k * d) with hK
  have hK0 : 0 < K := by positivity
  have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * (2 * s - 1)) (Icc (1 / 2) (K + 1)) := by
    fun_prop
  have hmem : K ∈ Icc ((1 / 2 : ℝ) ^ 2 * (2 * (1 / 2) - 1))
      ((K + 1) ^ 2 * (2 * (K + 1) - 1)) := by
    constructor
    · norm_num; exact hK0.le
    · have h1 : (1 : ℝ) ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
      have h2 : K ≤ 2 * (K + 1) - 1 := by linarith
      calc K ≤ 1 * (2 * (K + 1) - 1) := by linarith
        _ ≤ (K + 1) ^ 2 * (2 * (K + 1) - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by linarith : (1 / 2 : ℝ) ≤ K + 1) hcont hmem
  simp only at hfs
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, ?_⟩
  · rintro rfl; norm_num at hfs; linarith
  · have : K * (4 * k * d) = D := by rw [hK]; field_simp
    rw [← this, ← hfs]; ring

/-- With `d > 0`, a slope satisfying `s(z) - 1 = l z/(2d)` is the unique best response. -/
theorem br_of_foc (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) (hd : 0 < d) (hz : 0 ≤ z)
    (hFOC : 2 * d * (sd d D l k z - 1) = l * z) :
    IsBR d D l k z ∧ ∀ y, IsBR d D l k y → y = z := by
  have hw : 0 < d + l * z := by have := mul_nonneg hl.le hz; linarith
  have hs0 := sd_pos (z := z) hk hD hw
  have h4 := sd_sq (z := z) hk hD hw
  set st := sd d D l k z with hst
  have hst1 : 1 ≤ st := by
    have := mul_nonneg hl.le hz
    by_contra h
    have h' : st - 1 < 0 := by linarith [not_le.1 h]
    nlinarith [mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 2 * d) h']
  have hD' : D = 4 * k * d * st ^ 2 * (2 * st - 1) := by
    rw [← h4, ← hFOC]; ring
  have hzst : 2 * d * (st - 1) / l = z := by
    rw [hFOC]; field_simp
  have key : ∀ y, 0 < d + l * y →
      l * (pay d D l k z - pay d D l k y) =
        2 * k * d * (sd d D l k y - st) ^ 2 * (sd d D l k y + 2 * st - 1) / sd d D l k y := by
    intro y hy
    have := br_identity hk hD hl hd (by linarith : 1 / 2 < st) hD' hy
    rwa [hzst] at this
  have hmax : ∀ y, 0 ≤ y → 0 < d + l * y → pay d D l k y ≤ pay d D l k z := by
    intro y _ hy
    have hsy := sd_pos (z := y) hk hD hy
    have h1 : 0 ≤ sd d D l k y + 2 * st - 1 := by linarith
    have h2 : 0 ≤ l * (pay d D l k z - pay d D l k y) := by
      rw [key y hy]; positivity
    have := nonneg_of_mul_nonneg_right h2 hl
    linarith
  refine ⟨⟨hz, hw, hmax⟩, ?_⟩
  rintro y ⟨hy0, hy, hymax⟩
  have h1 := hymax z hz hw
  have h2 := hmax y hy0 hy
  have heq : pay d D l k z - pay d D l k y = 0 := by linarith
  have h3 := key y hy
  rw [heq, mul_zero] at h3
  have hsy := sd_pos (z := y) hk hD hy
  have hp : 0 < sd d D l k y + 2 * st - 1 := by linarith
  have hss : sd d D l k y = st := by
    by_contra hne
    have : 0 < (sd d D l k y - st) ^ 2 := by
      have : sd d D l k y - st ≠ 0 := sub_ne_zero.2 hne
      positivity
    have : 0 < 2 * k * d * (sd d D l k y - st) ^ 2 * (sd d D l k y + 2 * st - 1)
        / sd d D l k y := by positivity
    linarith
  have h5 := sd_sq (z := y) hk hD hy
  rw [hss] at h5
  have h6 : (4 * k * st ^ 2) * (d + l * y) = (4 * k * st ^ 2) * (d + l * z) := by
    rw [h5, h4]
  have h7 := mul_left_cancel₀ (by positivity : (4 : ℝ) * k * st ^ 2 ≠ 0) h6
  exact mul_left_cancel₀ hl.ne' (by linarith)

/-- Without persistence or rivals (`d = 0`) there is no stable maximizer. -/
theorem no_br_d_zero (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) : ¬ IsBR 0 D l k z := by
  rintro ⟨hz, hw, hmax⟩
  have hz0 : 0 < z := by
    rcases hz.lt_or_eq with h | h
    · exact h
    · rw [← h] at hw; simp at hw
  have hy : 0 < (0 : ℝ) + l * (z / 2) := by
    rw [zero_add]; exact mul_pos hl (by positivity)
  have h1 := hmax (z / 2) (by positivity) hy
  have a1 := l_mul_pay (z := z) hk hD hw
  have a2 := l_mul_pay (z := z / 2) hk hD hy
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at a1 a2
  have s1 := sd_pos (z := z) hk hD hw
  have s2 := sd_pos (z := z / 2) hk hD hy
  have q1 := sd_sq (z := z) hk hD hw
  have q2 := sd_sq (z := z / 2) hk hD hy
  have hlt : sd 0 D l k z < sd 0 D l k (z / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 s2.le ?_
    have hc : (0 : ℝ) < 4 * k * l * (z / 2) := by positivity
    have e : (4 * k * l * (z / 2)) * sd 0 D l k (z / 2) ^ 2
        = (4 * k * l * (z / 2)) * (2 * sd 0 D l k z ^ 2) := by
      have : 4 * k * sd 0 D l k (z / 2) ^ 2 * (0 + l * (z / 2))
          = 4 * k * sd 0 D l k z ^ 2 * (0 + l * z) := by rw [q1, q2]
      linear_combination this
    have := mul_left_cancel₀ hc.ne' e
    have : 0 < sd 0 D l k z ^ 2 := by positivity
    linarith
  have : D / (2 * sd 0 D l k (z / 2)) < D / (2 * sd 0 D l k z) :=
    div_lt_div_of_pos_left hD (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h1 hl.le
  linarith

/-! ## 3. The `N`-insider equilibrium -/

/-- Stable linear equilibrium: Bayesian price rule at variance `V`, and each slope
a best response to the frozen rule and the rivals. -/
def IsEquil (S a k σ : ℝ) {N : ℕ} (b : Fin N → ℝ) (V : ℝ) : Prop :=
  0 < V ∧ 0 < A S a V ∧ lam S a σ V * ∑ i, b i = q S a V ∧
    ∀ i, IsBR (a + lam S a σ V * (∑ j, b j - b i)) (S + lam S a σ V ^ 2 * σ ^ 2)
      (lam S a σ V) k (b i)

/-- The scalar equilibrium equation
`√(V/2k) - 1 = q / (2 (N a + (N-1) q))`, cleared of denominators. -/
def FOC (S a k : ℝ) (N : ℕ) (V : ℝ) : Prop :=
  (√(V / (2 * k)) - 1) * (2 * (N * a + (N - 1) * q S a V)) = q S a V

lemma one_lt_s (hk : 0 < k) (h : 2 * k < V) : 1 < √(V / (2 * k)) := by
  rw [lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]; exact h

/-- In equilibrium `V > 2k`, and every insider satisfies the same first-order condition. -/
theorem equil_necessary (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ}
    {b : Fin N → ℝ} (h : IsEquil S a k σ b V) :
    2 * k < V ∧ ∀ i, 0 < a + lam S a σ V * (∑ j, b j - b i) ∧
      2 * (a + lam S a σ V * (∑ j, b j - b i)) * (√(V / (2 * k)) - 1)
        = lam S a σ V * b i := by
  obtain ⟨hV, hA, hsum, hbr⟩ := h
  set l := lam S a σ V with hl_def
  have hl : 0 < l := lam_pos hσ hA
  set D := S + l ^ 2 * σ ^ 2 with hD_def
  have hD2 : D = 2 * V * (a + q S a V) := by
    rw [hD_def, hl_def, D_eq hσ hA.le]; unfold q A; field_simp; ring
  have hq : 0 < q S a V := div_pos hA hV
  have haq : 0 < a + q S a V := by linarith
  have hD : 0 < D := by rw [hD2]; positivity
  set B := ∑ j, b j with hB
  have hw : ∀ i, (a + l * (B - b i)) + l * b i = a + q S a V := by
    intro i; rw [← hsum]; ring
  have hsd : ∀ i, sd (a + l * (B - b i)) D l k (b i) = √(V / (2 * k)) := by
    intro i
    have : Udev (a + l * (B - b i)) D l (b i) = V := by
      unfold Udev; rw [hw i, hD2]; field_simp
    unfold sd; rw [this]
  have hd : ∀ i, 0 < a + l * (B - b i) := by
    intro i
    have hle : b i ≤ B := single_le_sum (fun j _ => (hbr j).1) (mem_univ i)
    have h0 : 0 ≤ a + l * (B - b i) := by
      have := mul_nonneg hl.le (sub_nonneg.2 hle); linarith
    rcases h0.lt_or_eq with h | h
    · exact h
    · have := hbr i
      rw [← h] at this
      exact absurd this (no_br_d_zero hk hD hl)
  -- someone is active
  have hact : ∃ j, 0 < b j := by
    by_contra hc
    push Not at hc
    have : B ≤ 0 := sum_nonpos fun j _ => hc j
    have := mul_nonpos_of_nonneg_of_nonpos hl.le this
    linarith
  obtain ⟨j, hj⟩ := hact
  -- best response of any insider equals the clipped critical slope
  have best : ∀ i, ∃ st : ℝ, 1 / 2 < st ∧
      D = 4 * k * (a + l * (B - b i)) * st ^ 2 * (2 * st - 1) ∧
      (1 ≤ st → b i = 2 * (a + l * (B - b i)) * (st - 1) / l) := by
    intro i
    obtain ⟨st, hst, hF⟩ := exists_foc_root hk hD (hd i)
    refine ⟨st, hst, hF, fun h1 => ?_⟩
    set d := a + l * (B - b i) with hdd
    have hz : 0 ≤ 2 * d * (st - 1) / l := by
      have := hd i
      have : 0 ≤ st - 1 := by linarith
      positivity
    have hsz : sd d D l k (2 * d * (st - 1) / l) = st := by
      have h2 : (2 * st - 1) ≠ 0 := by
        have : 0 < 2 * st - 1 := by linarith
        exact this.ne'
      have hdne : d ≠ 0 := (hd i).ne'
      have hwz : d + l * (2 * d * (st - 1) / l) = d * (2 * st - 1) := by
        have := hl.ne'; field_simp; ring
      have hU : Udev d D l (2 * d * (st - 1) / l) / (2 * k) = st ^ 2 := by
        unfold Udev; rw [hwz, hF, div_div, div_eq_iff (by positivity)]; ring
      unfold sd; rw [hU, sqrt_sq (by linarith)]
    have := br_of_foc (z := 2 * d * (st - 1) / l) hk hD hl (hd i) hz (by
      rw [hsz]; have := hl.ne'; field_simp; simp only [← hdd]; ring)
    exact this.2 _ (hbr i)
  have hV2 : 2 * k < V := by
    -- the active insider earns at least the zero payoff, and `b j ≠ 0`
    have h0 := (hbr j).2.2 0 le_rfl (by simpa using hd j)
    have hpj : pay (a + l * (B - b j)) D l k (b j) = b j * (V - √(2 * k * V)) := by
      have : Udev (a + l * (B - b j)) D l (b j) = V := by
        unfold Udev; rw [hw j, hD2]; field_simp
      unfold pay payRed; rw [this]
    have hp0 : pay (a + l * (B - b j)) D l k 0 = 0 := by simp [pay, payRed]
    rw [hpj, hp0] at h0
    have h1 : √(2 * k * V) ≤ V := by
      have := nonneg_of_mul_nonneg_right h0 hj
      linarith
    have h2 : 2 * k ≤ V := by
      have := (sqrt_le_left hV.le).1 h1
      nlinarith
    refine lt_of_le_of_ne h2 fun heq => ?_
    obtain ⟨st, hst, hF, hb⟩ := best j
    have hs1 : st = 1 := by
      have hwj : 0 < (a + l * (B - b j)) + l * b j := by rw [hw j]; exact haq
      set d := a + l * (B - b j) with hdd
      have h4 := sd_sq (z := b j) hk hD hwj
      rw [hsd j, ← heq, div_self (by positivity : (2 : ℝ) * k ≠ 0), sqrt_one] at h4
      have hle : d ≤ d + l * b j := by have := mul_pos hl hj; linarith
      have hdpos : 0 < d := hd j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hD1 : D < 4 * k * d := by
          have : st ^ 2 * (2 * st - 1) < 1 := by
            nlinarith [mul_pos (sub_pos.2 hlt) (by nlinarith : 0 < 2 * st ^ 2 + st + 1)]
          calc D = (4 * k * d) * (st ^ 2 * (2 * st - 1)) := by rw [hF]; ring
            _ < (4 * k * d) * 1 := mul_lt_mul_of_pos_left this (by positivity)
            _ = 4 * k * d := by ring
        have : 4 * k * d ≤ D := by
          rw [← h4, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        linarith
      · have hz := hb hgt.le
        have h5 : l * b j = 2 * d * (st - 1) := by
          rw [hz]; have := hl.ne'; field_simp
        have h6 : D = 4 * k * (d * (2 * st - 1)) := by
          rw [← h4, h5]; ring
        have h7 : (4 * k * d * (2 * st - 1)) * (st ^ 2 - 1) = 0 := by
          linear_combination h6 - hF
        have : 0 < (4 * k * d * (2 * st - 1)) * (st ^ 2 - 1) := by
          have : 0 < 2 * st - 1 := by linarith
          have : 0 < st ^ 2 - 1 := by nlinarith
          positivity
        linarith
    have := hb hs1.ge
    rw [hs1] at this
    simp at this
    linarith
  refine ⟨hV2, fun i => ⟨hd i, ?_⟩⟩
  -- every insider is interior
  have hs := one_lt_s hk hV2
  obtain ⟨st, hst, hF, hb⟩ := best i
  have hwi : 0 < (a + l * (B - b i)) + l * b i := by rw [hw i]; exact haq
  set d := a + l * (B - b i) with hdd
  have h4 := sd_sq (z := b i) hk hD hwi
  rw [hsd i] at h4
  have hdpos : 0 < d := hd i
  have hst1 : 1 ≤ st := by
    by_contra hlt
    rw [not_le] at hlt
    have hD1 : D < 4 * k * d := by
      have : st ^ 2 * (2 * st - 1) < 1 := by
        nlinarith [mul_pos (sub_pos.2 hlt) (by nlinarith : 0 < 2 * st ^ 2 + st + 1)]
      calc D = (4 * k * d) * (st ^ 2 * (2 * st - 1)) := by rw [hF]; ring
        _ < (4 * k * d) * 1 := mul_lt_mul_of_pos_left this (by positivity)
        _ = 4 * k * d := by ring
    have : 4 * k * d ≤ D := by
      have h1 : 1 ≤ √(V / (2 * k)) ^ 2 := one_le_pow₀ hs.le
      have hle : d ≤ d + l * b i := by
        have := mul_nonneg hl.le (hbr i).1; linarith
      calc 4 * k * d = 4 * k * 1 * d := by ring
        _ ≤ 4 * k * √(V / (2 * k)) ^ 2 * (d + l * b i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hle hdpos.le (by positivity)
        _ = D := h4
    linarith
  have hbi := hb hst1
  have h5 : l * b i = 2 * d * (st - 1) := by
    rw [hbi]; have := hl.ne'; field_simp
  have hsz : √(V / (2 * k)) = st := by
    have h6 : (4 * k * d * (2 * st - 1)) * √(V / (2 * k)) ^ 2
        = (4 * k * d * (2 * st - 1)) * st ^ 2 := by
      have : d + l * b i = d * (2 * st - 1) := by rw [h5]; ring
      rw [this] at h4
      linear_combination h4 + hF
    have h2 : 0 < 2 * st - 1 := by linarith
    have := mul_left_cancel₀ (by positivity : 4 * k * d * (2 * st - 1) ≠ 0) h6
    exact (pow_left_inj₀ (sqrt_nonneg _) (by linarith) two_ne_zero).1 this
  rw [hsz, h5]

/-- **Characterization.** Equilibria are exactly: `V > 2k` solving the scalar equation,
with the symmetric slopes `bᵢ = c(V)/(N V)`. -/
theorem equil_iff (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) :
    IsEquil S a k σ b V ↔
      0 < A S a V ∧ 2 * k < V ∧ FOC S a k N V ∧ ∀ i, b i = cc S a σ V / (N * V) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h
    obtain ⟨hV2, hfoc⟩ := equil_necessary ha hk hσ h
    obtain ⟨hV, hA, hsum, -⟩ := h
    set l := lam S a σ V with hl_def
    have hl : 0 < l := lam_pos hσ hA
    set s := √(V / (2 * k)) with hs_def
    have hs : 1 < s := one_lt_s hk hV2
    set B := ∑ j, b j with hB
    have hsym : ∀ i, l * b i * (1 + 2 * (s - 1)) = 2 * (s - 1) * (a + q S a V) := by
      intro i
      have h1 := (hfoc i).2
      rw [← hsum]
      linear_combination -h1
    have hpos : (0 : ℝ) < 1 + 2 * (s - 1) := by linarith
    have heq : ∀ i j, b i = b j := by
      intro i j
      have := mul_right_cancel₀ hpos.ne' ((hsym i).trans (hsym j).symm)
      exact mul_left_cancel₀ hl.ne' this
    have hNb : ∀ i, B = N * b i := by
      intro i
      rw [hB, sum_congr rfl fun j _ => heq j i]
      simp
    have hlb : ∀ i, l * b i = q S a V / N := by
      intro i
      rw [← hsum, hNb i]; field_simp
    refine ⟨hA, hV2, ?_, fun i => ?_⟩
    · have h1 := hsym ⟨0, hN⟩
      rw [hlb ⟨0, hN⟩] at h1
      field_simp at h1
      unfold FOC
      rw [← hs_def]
      linear_combination -h1
    · have h1 := hlb i
      have hbi : b i = q S a V / N / l := by
        rw [← h1]; field_simp
      have hsA : √(A S a V) ^ 2 = A S a V := sq_sqrt hA.le
      have hsA0 : √(A S a V) ≠ 0 := (sqrt_pos.2 hA).ne'
      have := hσ.ne'
      rw [hbi, hl_def]
      unfold q lam cc
      field_simp
      rw [hsA]
  · rintro ⟨hA, hV2, hF, hb⟩
    have hV : 0 < V := by linarith
    set l := lam S a σ V with hl_def
    have hl : 0 < l := lam_pos hσ hA
    have hq : 0 < q S a V := div_pos hA hV
    have hlb : ∀ i, l * b i = q S a V / N := by
      intro i
      have hsA : √(A S a V) ^ 2 = A S a V := sq_sqrt hA.le
      have := hσ.ne'
      rw [hb i, hl_def]
      unfold q lam cc
      field_simp
      rw [hsA]
    have hsum : l * ∑ i, b i = q S a V := by
      rw [mul_sum, sum_congr rfl fun i _ => hlb i]
      simp
      field_simp
    refine ⟨hV, hA, hsum, fun i => ?_⟩
    set D := S + l ^ 2 * σ ^ 2 with hD_def
    have hD2 : D = 2 * V * (a + q S a V) := by
      rw [hD_def, hl_def, D_eq hσ hA.le]; unfold q A; field_simp; ring
    have hD : 0 < D := by rw [hD2]; have : 0 < a + q S a V := by linarith
                          positivity
    set d := a + l * (∑ j, b j - b i) with hd_def
    have hdv : d = a + q S a V - q S a V / N := by
      rw [hd_def, mul_sub, hsum, hlb i]; ring
    have hs : 1 < √(V / (2 * k)) := one_lt_s hk hV2
    have hd : 0 < d := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : q S a V / N ≤ q S a V := div_le_self hq.le hN1
      have h0 : 0 ≤ d := by rw [hdv]; linarith
      refine h0.lt_of_ne fun h => ?_
      have h2 : a = 0 := by linarith
      have h3 : d * N = N * a + (N - 1) * q S a V := by rw [hdv]; field_simp; ring
      unfold FOC at hF
      rw [← h3, ← h] at hF
      simp at hF
      linarith
    have hb0 : 0 ≤ b i := by
      rw [hb i]
      exact div_nonneg (mul_nonneg hσ.le (sqrt_nonneg _)) (by positivity)
    have hsd : sd d D l k (b i) = √(V / (2 * k)) := by
      have hw : d + l * b i = a + q S a V := by rw [hdv, hlb i]; ring
      have : Udev d D l (b i) = V := by
        have : a + q S a V ≠ 0 := by
          have : 0 < a + q S a V := by linarith
          exact this.ne'
        unfold Udev; rw [hw, hD2]; field_simp
      unfold sd; rw [this]
    refine (br_of_foc hk hD hl hd hb0 ?_).1
    rw [hsd, hlb i, hdv]
    unfold FOC at hF
    field_simp
    linear_combination hF

/-! ### Existence, uniqueness, monotonicity in `N` -/

lemma q_strictAnti (hS : 0 < S) {u v : ℝ} (hu : 0 < u) (huv : u < v) : q S a v < q S a u := by
  have h : ∀ w : ℝ, 0 < w → q S a w = S / w - 2 * a := by
    intro w hw; unfold q A; field_simp
  rw [h u hu, h v (hu.trans huv)]
  have := div_lt_div_of_pos_left hS hu huv
  linarith

/-- At most one variance solves the equilibrium equation (across `N`, it is antitone). -/
lemma foc_lt (ha : 0 ≤ a) (hk : 0 < k) (hS : 0 < S) {M N : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {u v : ℝ} (hu : 2 * k < u) (huA : 0 < A S a u) (hFu : FOC S a k N u)
    (hvA : 0 < A S a v) (hFv : FOC S a k M v) (huv : u < v) : False := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hqu : 0 < q S a u := div_pos huA hu0
  have hqv : 0 < q S a v := div_pos hvA hv0
  have hq := q_strictAnti (a := a) hS hu0 huv
  have hsu := one_lt_s hk hu
  have hs : √(u / (2 * k)) ≤ √(v / (2 * k)) :=
    sqrt_le_sqrt (div_le_div_of_nonneg_right huv.le (by positivity))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  unfold FOC at hFu hFv
  set su := √(u / (2 * k))
  set sv := √(v / (2 * k))
  set x := q S a u
  set y := q S a v
  have h1 : (N : ℝ) * a + (N - 1) * y ≤ M * a + (M - 1) * y := by
    have := mul_le_mul_of_nonneg_right hNM' (by linarith : 0 ≤ a + y)
    linarith
  have h2 : (su - 1) * (2 * (N * a + (N - 1) * y)) ≤ y := by
    calc (su - 1) * (2 * (N * a + (N - 1) * y))
        ≤ (sv - 1) * (2 * (M * a + (M - 1) * y)) := by
          have h0 : 0 ≤ (N : ℝ) * a + (N - 1) * y := by
            have h3 : 0 ≤ (N : ℝ) - 1 := by linarith
            positivity
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = y := hFv
  have h3 : (su - 1) * (2 * (N * a + (N - 1) * y)) * x
      ≤ y * x := mul_le_mul_of_nonneg_right h2 hqu.le
  have h4 : y * x = y * ((su - 1) * (2 * (N * a + (N - 1) * x))) := by rw [hFu]
  have h5 : (su - 1) * (2 * N * a) * (x - y) ≤ 0 := by nlinarith
  have h6 : 0 < su - 1 := by linarith
  rcases ha.lt_or_eq with ha' | ha'
  · have : 0 < (su - 1) * (2 * N * a) * (x - y) := by
      have : 0 < x - y := by linarith
      have : (0 : ℝ) < N := by linarith
      positivity
    linarith
  · -- `a = 0`: compare the two equations directly
    subst ha'
    have e1 : (su - 1) * (2 * ((N : ℝ) - 1)) = 1 := by
      have : (su - 1) * (2 * ((N : ℝ) - 1)) * x = 1 * x := by linear_combination hFu
      exact mul_right_cancel₀ hqu.ne' this
    have e2 : (sv - 1) * (2 * ((M : ℝ) - 1)) = 1 := by
      have : (sv - 1) * (2 * ((M : ℝ) - 1)) * y = 1 * y := by linear_combination hFv
      exact mul_right_cancel₀ hqv.ne' this
    have hlt : su < sv :=
      sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right huv (by positivity))
    have hN0 : 0 < (N : ℝ) - 1 := by
      have h0 : 0 ≤ (N : ℝ) - 1 := by linarith
      refine h0.lt_of_ne fun h => ?_
      rw [← h] at e1; simp at e1
    have : (su - 1) * (2 * ((N : ℝ) - 1)) < (sv - 1) * (2 * ((M : ℝ) - 1)) :=
      mul_lt_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- Existence and uniqueness of the equilibrium variance `V_N`. -/
theorem existsUnique_VN (ha : 0 ≤ a) (hk : 0 < k) (hS : 4 * a * k < S) {N : ℕ} (hN : 0 < N)
    (hmono : a = 0 → 2 ≤ N) :
    ∃! V : ℝ, 2 * k < V ∧ 0 < A S a V ∧ FOC S a k N V := by
  have hS0 : 0 < S := lt_of_le_of_lt (by positivity) hS
  have hr : 0 < 2 * k := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- cleared equation `G`
  set G : ℝ → ℝ := fun V =>
    (√(V / (2 * k)) - 1) * (2 * (N * a * V + (N - 1) * A S a V)) - A S a V with hG
  have hcont : ∀ hi : ℝ, ContinuousOn G (Icc (2 * k) hi) := by
    intro hi; rw [hG]; unfold A; fun_prop
  have hGr : G (2 * k) < 0 := by
    have : 0 < A S a (2 * k) := by unfold A; linarith
    simp only [hG, div_self hr.ne', sqrt_one, sub_self, zero_mul]
    linarith
  obtain ⟨hi, hri, hGhi, hAlt⟩ : ∃ hi, 2 * k < hi ∧ 0 < G hi ∧
      ∀ V, V < hi → 0 ≤ A S a V := by
    rcases ha.lt_or_eq with ha' | ha'
    · have hri : 2 * k < V0 S a := by
        unfold V0; rw [lt_div_iff₀ (by positivity)]; linarith
      have hA0 : A S a (V0 S a) = 0 := by unfold A V0; field_simp; ring
      refine ⟨V0 S a, hri, ?_, fun V hV => ?_⟩
      · have h1 := one_lt_s hk hri
        have : 0 < V0 S a := hr.trans hri
        have : 0 < (N : ℝ) := by linarith
        have h2 : 0 < √(V0 S a / (2 * k)) - 1 := by linarith
        simp only [hG, hA0, mul_zero, add_zero, sub_zero]
        positivity
      · have := mul_le_mul_of_nonneg_left hV.le (by positivity : (0 : ℝ) ≤ 2 * a)
        unfold A at hA0 ⊢; linarith
    · have hA : ∀ V, A S a V = S := by intro V; unfold A; rw [← ha']; ring
      refine ⟨2 * k * 2 ^ 2, by linarith, ?_, fun V _ => by rw [hA]; exact hS0.le⟩
      have h1 : √(2 * k * 2 ^ 2 / (2 * k)) = 2 := by
        rw [mul_div_cancel_left₀ _ hr.ne', sqrt_sq zero_le_two]
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hmono ha'.symm
      have h3 := mul_le_mul_of_nonneg_right h2 hS0.le
      simp only [hG, hA, h1]
      rw [← ha']
      ring_nf
      ring_nf at h3
      linarith
  obtain ⟨V, hV, hGV⟩ := intermediate_value_Ioo hri.le (hcont hi) ⟨hGr, hGhi⟩
  have hV0 : 0 < V := hr.trans hV.1
  have hAV : 0 < A S a V := by
    refine (hAlt V hV.2).lt_of_ne fun h => ?_
    simp only [hG, ← h, mul_zero, add_zero, sub_zero] at hGV
    have h1 := one_lt_s hk hV.1
    have h2 : 0 < √(V / (2 * k)) - 1 := by linarith
    have ha' : 0 < a := by
      refine ha.lt_of_ne fun h0 => ?_
      unfold A at h; rw [← h0] at h; linarith
    have : 0 < (N : ℝ) := by linarith
    have : 0 < (√(V / (2 * k)) - 1) * (2 * (N * a * V)) := by positivity
    linarith
  have hF : FOC S a k N V := by
    have hq : q S a V * V = A S a V := by unfold q; field_simp
    have h1 : ((√(V / (2 * k)) - 1) * (2 * (N * a + (N - 1) * q S a V))) * V
        = q S a V * V := by
      simp only [hG] at hGV
      rw [← hq] at hGV
      linear_combination hGV
    exact mul_right_cancel₀ hV0.ne' h1
  refine ⟨V, ⟨hV.1, hAV, hF⟩, fun W ⟨hW, hAW, hFW⟩ => ?_⟩
  rcases lt_trichotomy W V with h | h | h
  · exact (foc_lt ha hk hS0 hN le_rfl hW hAW hFW hAV hF h).elim
  · exact h
  · exact (foc_lt ha hk hS0 hN le_rfl hV.1 hAV hF hAW hFW h).elim

/-- `V_{M} < V_N` for `N < M`. -/
theorem VN_strictAnti (ha : 0 ≤ a) (hk : 0 < k) (hS : 0 < S) {M N : ℕ} (hN : 0 < N)
    (hNM : N < M) {u v : ℝ} (hu : 2 * k < u) (huA : 0 < A S a u) (hFu : FOC S a k N u)
    (hv : 2 * k < v) (hvA : 0 < A S a v) (hFv : FOC S a k M v) : v < u := by
  rcases lt_trichotomy v u with h | h | h
  · exact h
  · exfalso
    subst h
    unfold FOC at hFu hFv
    have hq : 0 < q S a v := div_pos hvA (by linarith)
    have hs := one_lt_s hk hv
    have h1 : (N : ℝ) < M := by exact_mod_cast hNM
    have h2 := mul_lt_mul_of_pos_right h1 (by linarith : 0 < a + q S a v)
    have h3 : (√(v / (2 * k)) - 1) * (2 * (N * a + (N - 1) * q S a v))
        < (√(v / (2 * k)) - 1) * (2 * (M * a + (M - 1) * q S a v)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  · exact (foc_lt ha hk hS hN hNM.le hu huA hFu hvA hFv h).elim

/-- Squeeze `2k < V_N ≤ 2k (1 + 1/(2N-2))²`, hence `V_N → 2k`. -/
theorem VN_bounds (ha : 0 ≤ a) (hk : 0 < k) {N : ℕ} (hN : 2 ≤ N) (hV : 2 * k < V)
    (hA : 0 < A S a V) (hF : FOC S a k N V) :
    V ≤ 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 := by
  have hq : 0 < q S a V := div_pos hA (by linarith)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs := one_lt_s hk hV
  unfold FOC at hF
  set s := √(V / (2 * k)) with hs_def
  have hle : (s - 1) * (2 * N - 2) ≤ 1 := by
    have h1 : (s - 1) * (2 * N - 2) * q S a V ≤ 1 * q S a V := by
      have : 0 ≤ (s - 1) * (2 * ((N : ℝ) * a)) := by
        have : 0 ≤ s - 1 := by linarith
        positivity
      linear_combination this + hF
    exact le_of_mul_le_mul_right h1 hq
  have h2 : s ≤ 1 + 1 / (2 * N - 2) := by
    have h3 : (0 : ℝ) < 2 * N - 2 := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ h3]; exact hle
  have h4 : s ^ 2 = V / (2 * k) := sq_sqrt (div_nonneg (by linarith) (by positivity))
  have h5 := pow_le_pow_left₀ (by linarith) h2 2
  rw [h4, div_le_iff₀ (by positivity)] at h5
  linarith

theorem VN_tendsto (ha : 0 ≤ a) (hk : 0 < k) (Vs : ℕ → ℝ)
    (h : ∀ N, 2 ≤ N → 2 * k < Vs N ∧ 0 < A S a (Vs N) ∧ FOC S a k N (Vs N)) :
    Filter.Tendsto Vs Filter.atTop (nhds (2 * k)) := by
  have hu : Filter.Tendsto (fun N : ℕ => 2 * k * (1 + 1 / (2 * (N : ℝ) - 2)) ^ 2)
      Filter.atTop (nhds (2 * k)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) - 2) Filter.atTop Filter.atTop := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (zero_lt_two (α := ℝ))
      simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right _ (-2) this
    have h2 := (h1.inv_tendsto_atTop.const_add 1).pow 2 |>.const_mul (2 * k)
    simpa [one_div] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN using (h N hN).1.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact VN_bounds ha hk hN (h N hN).1 (h N hN).2.1 (h N hN).2.2

/-! ## 4. Profit, envelope and zero-profit identities -/

lemma sqrt_two_k_V (hk : 0 < k) (hV : 0 < V) : √(2 * k * V) = V * √(2 * k / V) := by
  have h : 2 * k * V = V ^ 2 * (2 * k / V) := by field_simp
  rw [h, sqrt_mul (sq_nonneg V), sqrt_sq hV.le]

/-- **`π_N = Φ(V_N)/N`**: operating profit of each insider in equilibrium,
at capacity `Tᵢ = bᵢ √(V/2k)`. -/
theorem profit_eq (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {b : Fin N → ℝ} (h : IsEquil S a k σ b V) (i : Fin N) :
    Topt k (b i) V = b i * √(V / (2 * k)) ∧
    payT k (b i) (Topt k (b i) V) V = Phi S a k σ V / N ∧
    pay (a + lam S a σ V * (∑ j, b j - b i)) (S + lam S a σ V ^ 2 * σ ^ 2)
      (lam S a σ V) k (b i) = Phi S a k σ V / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hA, hV2, -, hb⟩ := (equil_iff ha hk hσ hN b).1 h
  have hV : 0 < V := by linarith
  have hb0 : 0 < b i := by
    rw [hb i]
    exact div_pos (mul_pos hσ (sqrt_pos.2 hA)) (by positivity)
  have hred : payRed k (b i) V = Phi S a k σ V / N := by
    unfold payRed Phi
    rw [sqrt_two_k_V hk hV, hb i]
    field_simp
  refine ⟨rfl, ?_, ?_⟩
  · rw [payT_Topt hk hV hb0, hred]
  · have hU : Udev (a + lam S a σ V * (∑ j, b j - b i)) (S + lam S a σ V ^ 2 * σ ^ 2)
        (lam S a σ V) (b i) = V := by
      have hw : a + lam S a σ V * (∑ j, b j - b i) + lam S a σ V * b i = a + q S a V := by
        rw [← h.2.2.1]; ring
      unfold Udev; rw [hw]; exact onpath_variance hσ hV ha hA
    unfold pay; rw [hU, hred]

/-- Aggregate envelope: total operating profit is `Φ(V_N)`. -/
theorem total_profit (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {b : Fin N → ℝ} (h : IsEquil S a k σ b V) :
    ∑ i, payT k (b i) (Topt k (b i) V) V = Phi S a k σ V := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_congr rfl fun i _ => (profit_eq ha hk hσ hN h i).2.1]
  simp; field_simp

/-- Zero net profit at a participation charge `f` iff `Φ(V_N) = N f`. -/
theorem zero_profit_iff (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {b : Fin N → ℝ} (h : IsEquil S a k σ b V) (i : Fin N) (f : ℝ) :
    payT k (b i) (Topt k (b i) V) V - f = 0 ↔ Phi S a k σ V = N * f := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [(profit_eq ha hk hσ hN h i).2.1, sub_eq_zero, div_eq_iff hNr.ne', mul_comm]

/-- Brownian case `a = 0`: `π_N = σ√S / (N (2N - 1))`. -/
theorem brownian_profit (hk : 0 < k) {N : ℕ} (hN : 2 ≤ N) (hS : 0 < S)
    (hV : 2 * k < V) (hF : FOC S 0 k N V) :
    V = 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 ∧
    Phi S 0 k σ V / N = σ * √S / (N * (2 * N - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < 2 * N - 2 := by linarith
  have h1 : (0 : ℝ) < 2 * N - 1 := by linarith
  have hV0 : 0 < V := by linarith
  have hq : 0 < q S 0 V := by unfold q A; simpa using div_pos hS hV0
  unfold FOC at hF
  set s := √(V / (2 * k)) with hs_def
  have e : (s - 1) * (2 * N - 2) = 1 := by
    have : (s - 1) * (2 * N - 2) * q S 0 V = 1 * q S 0 V := by linear_combination hF
    exact mul_right_cancel₀ hq.ne' this
  have hs : s = 1 + 1 / (2 * N - 2) := by
    have : 1 / (2 * (N : ℝ) - 2) = s - 1 := by rw [div_eq_iff h0.ne', e]
    linarith
  have h4 : s ^ 2 = V / (2 * k) := sq_sqrt (by positivity)
  have hVs : V = 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 := by
    rw [← hs, h4]; field_simp
  refine ⟨hVs, ?_⟩
  have hsv : s = (2 * N - 1) / (2 * N - 2) := by
    rw [hs, eq_div_iff h0.ne', add_mul, one_mul, div_mul_cancel₀ _ h0.ne']; ring
  have hinv : √(2 * k / V) = s⁻¹ := by
    rw [hs_def, ← sqrt_inv, inv_div]
  unfold Phi cc A
  rw [hinv, hsv]
  simp only [mul_zero, zero_mul, sub_zero]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have := h0.ne'
  have := h1.ne'
  field_simp
  ring

/-! ## 5. Stationary envelope for arbitrary rented capacities -/

/-- Any stationary linear profile `xᵢ = bᵢ e` with capacities `Tᵢ > 0`: aggregate
surplus is at most `Φ(V)`. Here `(∑ b) V = c(V)` is the filtering identity. -/
theorem rented_envelope (hk : 0 < k) {N : ℕ} [NeZero N] (hV : 2 * k ≤ V)
    (b T : Fin N → ℝ) (hT : ∀ i, 0 < T i) (hfil : (∑ i, b i) * V = cc S a σ V)
    (hσ : 0 ≤ σ) :
    cc S a σ V - (∑ i, b i ^ 2 * V / (2 * T i)) - k * ∑ i, T i ≤ Phi S a k σ V := by
  have hV0 : 0 < V := by linarith
  have hm : 0 ≤ cc S a σ V := mul_nonneg hσ (sqrt_nonneg _)
  set t := √(2 * k / V) with ht
  have ht2 : t ^ 2 = 2 * k / V := sq_sqrt (by positivity)
  have htV : t ^ 2 * V = 2 * k := by rw [ht2]; field_simp
  have key : ∀ i, b i * V * t ≤ b i ^ 2 * V / (2 * T i) + k * T i := by
    intro i
    have h1 : b i ^ 2 * V / (2 * T i) + k * T i - b i * V * t
        = V * (b i - t * T i) ^ 2 / (2 * T i) := by
      have := (hT i).ne'
      field_simp
      linear_combination (-(T i ^ 2)) * htV
    have : 0 ≤ V * (b i - t * T i) ^ 2 / (2 * T i) := by
      have := hT i; positivity
    linarith
  have h := sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_mul, hfil] at h
  unfold Phi
  rw [← ht]
  linarith

/-- The envelope is attained with total capacity `c(V)/√(2kV)`. -/
theorem envelope_attained (hk : 0 < k) (hV : 0 < V) (hA : 0 < A S a V) (hσ : 0 < σ) :
    payT k (cc S a σ V / V) (Topt k (cc S a σ V / V) V) V = Phi S a k σ V := by
  have hc : 0 < cc S a σ V := mul_pos hσ (sqrt_pos.2 hA)
  rw [payT_Topt hk hV (div_pos hc hV)]
  unfold payRed Phi
  rw [sqrt_two_k_V hk hV]
  field_simp

/-! ## 6. Cubic scaling and the collapse threshold (`a > 0`, `S > 4ak`) -/

section Threshold

variable (ha : 0 < a) (hk : 0 < k) (hS : 4 * a * k < S)
include ha hk hS

lemma S_pos : 0 < S := lt_trans (by positivity) hS

lemma two_k_lt_V0 : 2 * k < V0 S a := by
  unfold V0; rw [lt_div_iff₀ (by positivity)]; linarith

/-- **Cubic scaling** `V₁³ = V₀² · V∞`. -/
theorem V1_cubed : V1 S a k ^ 3 = V0 S a ^ 2 * (2 * k) := by
  have h : 0 ≤ V0 S a ^ 2 * (2 * k) := by positivity
  unfold V1
  exact_mod_cast rpow_inv_natCast_pow h (n := 3) (by norm_num)

lemma V1_pos : 0 < V1 S a k := by
  have h0 : 0 < V0 S a := lt_trans (by positivity) (two_k_lt_V0 ha hk hS)
  unfold V1; exact rpow_pos_of_pos (by positivity) _

lemma two_k_lt_V1 : 2 * k < V1 S a k := by
  have h := two_k_lt_V0 ha hk hS
  refine lt_of_pow_lt_pow_left₀ 3 (V1_pos ha hk hS).le ?_
  rw [V1_cubed ha hk hS, pow_succ (2 * k) 2]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (by positivity) two_ne_zero) (by positivity)

lemma V1_lt_V0 : V1 S a k < V0 S a := by
  have h := two_k_lt_V0 ha hk hS
  have h0 : 0 < V0 S a := lt_trans (by positivity) h
  refine lt_of_pow_lt_pow_left₀ 3 h0.le ?_
  rw [V1_cubed ha hk hS, pow_succ (V0 S a) 2]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- The monopoly equilibrium variance is exactly the cube root. -/
theorem monopoly_iff_V1 (hV : 2 * k < V) :
    FOC S a k 1 V ↔ V = V1 S a k := by
  have hV0 : 0 < V := lt_trans (by positivity) hV
  have h0 : 0 < V0 S a := lt_trans (by positivity) (two_k_lt_V0 ha hk hS)
  have hq : q S a V / (2 * a) = V0 S a / V - 1 := by unfold q A V0; field_simp
  have hFOC : FOC S a k 1 V ↔ √(V / (2 * k)) = V0 S a / V := by
    unfold FOC
    have e : (√(V / (2 * k)) - 1) * (2 * (((1 : ℕ) : ℝ) * a + (((1 : ℕ) : ℝ) - 1) * q S a V))
        = (√(V / (2 * k)) - 1) * (2 * a) := by push_cast; ring
    rw [e, ← eq_div_iff (by positivity : (2 : ℝ) * a ≠ 0), hq]
    constructor <;> intro h <;> linarith
  have hsq : √(V / (2 * k)) = V0 S a / V ↔ V ^ 3 = V0 S a ^ 2 * (2 * k) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      div_eq_div_iff (by positivity) (pow_ne_zero 2 hV0.ne'), ← pow_succ']
  rw [hFOC, hsq, ← V1_cubed ha hk hS]
  exact pow_left_inj₀ hV0.le (V1_pos ha hk hS).le three_ne_zero

end Threshold

/-! ### Shape of `Φ` via `t = √(2k/V)` -/

/-- `Φ² / (σ² S)` as a function of `t`, where `τ = V₁/V₀`. -/
def g (τ t : ℝ) : ℝ := (1 - τ ^ 3 / t ^ 2) * (1 - t) ^ 2

lemma g_deriv {τ t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (g τ) (2 * (1 - t) * (τ ^ 3 - t ^ 3) / t ^ 3) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - τ ^ 3 / x ^ 2)
      (-((0 * t ^ 2 - τ ^ 3 * ((2 : ℕ) * t ^ (2 - 1))) / (t ^ 2) ^ 2)) t :=
    ((hasDerivAt_const t (τ ^ 3)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) ((2 : ℕ) * (1 - t) ^ (2 - 1) * (-1)) t :=
    ((hasDerivAt_id t).const_sub 1).pow 2
  refine (h1.mul h2).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- Exact gap to the peak: a double root at `t = τ`. -/
lemma g_gap {τ t : ℝ} (ht : t ≠ 0) :
    g τ τ - g τ t = (t - τ) ^ 2 * (τ + 2 * (1 - τ) * t - t ^ 2) / t ^ 2 := by
  rcases eq_or_ne τ 0 with h | h
  · subst h; unfold g; field_simp; ring
  · unfold g; field_simp; ring

section Threshold2

variable (ha : 0 < a) (hk : 0 < k) (hS : 4 * a * k < S) (hσ : 0 < σ)
include ha hk hS

lemma t_mem (hV : 2 * k ≤ V) : 0 < √(2 * k / V) ∧ √(2 * k / V) ≤ 1 := by
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  refine ⟨sqrt_pos.2 (by positivity), ?_⟩
  rw [sqrt_le_one, div_le_one hV0]; exact hV

omit ha hk hS in
lemma t_strictAnti (hk : 0 < k) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    √(2 * k / v) < √(2 * k / u) :=
  sqrt_lt_sqrt (div_nonneg (by positivity) (hu.trans huv).le)
    (div_lt_div_of_pos_left (by positivity) hu huv)

/-- `t₁ = V₁/V₀`, and `√(2k/V₁) = t₁`. -/
lemma t1_eq : √(2 * k / V1 S a k) = V1 S a k / V0 S a := by
  have h0 : 0 < V0 S a := lt_trans (by positivity) (two_k_lt_V0 ha hk hS)
  have h1 := V1_pos ha hk hS
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
    div_eq_div_iff h1.ne' (pow_ne_zero 2 h0.ne'), ← pow_succ, V1_cubed ha hk hS, mul_comm]

lemma Phi_eq_g (hV : 2 * k ≤ V) (hV' : V ≤ V0 S a) :
    0 ≤ g (V1 S a k / V0 S a) (√(2 * k / V)) ∧
    Phi S a k σ V = σ * √S * √(g (V1 S a k / V0 S a) (√(2 * k / V))) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have h0 : 0 < V0 S a := lt_trans (by positivity) (two_k_lt_V0 ha hk hS)
  have hS0 := S_pos ha hk hS
  set τ := V1 S a k / V0 S a with hτ
  set t := √(2 * k / V) with ht
  have htm := t_mem ha hk hS hV
  have ht2 : t ^ 2 = 2 * k / V := sq_sqrt (by positivity)
  have hτ3 : τ ^ 3 = 2 * k / V0 S a := by
    rw [hτ, div_pow, V1_cubed ha hk hS]; field_simp
  have hτt : τ ^ 3 / t ^ 2 = V / V0 S a := by
    rw [hτ3, ht2]; field_simp
  have hle : V / V0 S a ≤ 1 := (div_le_one h0).2 hV'
  have hg : g τ t = (1 - V / V0 S a) * (1 - t) ^ 2 := by unfold g; rw [hτt]
  have hA : A S a V = S * (1 - V / V0 S a) := by
    unfold A V0; field_simp
  refine ⟨?_, ?_⟩
  · rw [hg]; exact mul_nonneg (by linarith) (sq_nonneg _)
  · unfold Phi cc
    rw [← ht, hg, hA, sqrt_mul hS0.le, sqrt_mul (by linarith : 0 ≤ 1 - V / V0 S a),
      sqrt_sq (by rw [ht]; linarith [htm.2])]
    ring

include hσ

/-- **Strict peak**: `Φ(V) < F_c` for every other variance in `[2k, V₀]`. -/
theorem Phi_lt_Fc (hV : 2 * k ≤ V) (hV' : V ≤ V0 S a) (hne : V ≠ V1 S a k) :
    Phi S a k σ V < Fc S a k σ := by
  have h1 := two_k_lt_V1 ha hk hS
  have h1' := V1_lt_V0 ha hk hS
  have hS0 := S_pos ha hk hS
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have e1 := Phi_eq_g (σ := σ) ha hk hS h1.le h1'.le
  have e := Phi_eq_g (σ := σ) ha hk hS hV hV'
  rw [t1_eq ha hk hS] at e1
  unfold Fc
  rw [e.2, e1.2]
  refine mul_lt_mul_of_pos_left (sqrt_lt_sqrt e.1 ?_) (mul_pos hσ (sqrt_pos.2 hS0))
  set τ := V1 S a k / V0 S a with hτ
  set t := √(2 * k / V) with ht
  have htm := t_mem ha hk hS hV
  have hτ0 : 0 < τ := div_pos (V1_pos ha hk hS) (h1'.trans_le' (V1_pos ha hk hS).le)
  have hτ1 : τ < 1 := (div_lt_one ((V1_pos ha hk hS).trans h1')).2 h1'
  have htτ : t ≠ τ := by
    rw [← t1_eq ha hk hS] at hτ
    rw [ht, hτ]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (t_strictAnti hk hV0 h).ne'
    · exact (t_strictAnti hk (V1_pos ha hk hS) h).ne
  have hpos : 0 < τ + 2 * (1 - τ) * t - t ^ 2 := by
    have h1 := mul_nonneg htm.1.le (sub_nonneg.2 htm.2)
    have h2 := mul_pos (sub_pos.2 hτ1) htm.1
    have h3 := mul_nonneg hτ0.le (sub_nonneg.2 htm.2)
    nlinarith
  have := g_gap (τ := τ) htm.1.ne'
  have : 0 < (t - τ) ^ 2 * (τ + 2 * (1 - τ) * t - t ^ 2) / t ^ 2 := by
    have : t - τ ≠ 0 := sub_ne_zero.2 htτ
    have := htm.1
    positivity
  linarith

theorem Phi_le_Fc (hV : 2 * k ≤ V) (hV' : V ≤ V0 S a) : Phi S a k σ V ≤ Fc S a k σ := by
  rcases eq_or_ne V (V1 S a k) with h | h
  · rw [h, Fc]
  · exact (Phi_lt_Fc ha hk hS hσ hV hV' h).le

/-- `Φ` increases strictly on `[2k, V₁]`. -/
theorem Phi_strictMonoOn : StrictMonoOn (Phi S a k σ) (Icc (2 * k) (V1 S a k)) := by
  intro u hu v hv huv
  have h1' := V1_lt_V0 ha hk hS
  have hS0 := S_pos ha hk hS
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have eu := Phi_eq_g (σ := σ) ha hk hS hu.1 (hu.2.trans h1'.le)
  have ev := Phi_eq_g (σ := σ) ha hk hS hv.1 (hv.2.trans h1'.le)
  rw [eu.2, ev.2]
  refine mul_lt_mul_of_pos_left (sqrt_lt_sqrt eu.1 ?_) (mul_pos hσ (sqrt_pos.2 hS0))
  set τ := V1 S a k / V0 S a with hτ
  have hτ0 : 0 < τ := div_pos (V1_pos ha hk hS) ((V1_pos ha hk hS).trans h1')
  have htτ : ∀ w ∈ Icc (2 * k) (V1 S a k), √(2 * k / w) ∈ Icc τ 1 := by
    intro w hw
    refine ⟨?_, (t_mem ha hk hS hw.1).2⟩
    rw [hτ, ← t1_eq ha hk hS]
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw.1
    rcases hw.2.lt_or_eq with h | h
    · exact (t_strictAnti hk hw0 h).le
    · rw [h]
  have hanti : StrictAntiOn (g τ) (Icc τ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      exact (g_deriv (hτ0.trans_le hx.1).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hτ0.trans hx.1
      rw [(g_deriv hx0.ne').deriv]
      have h1 : τ ^ 3 - x ^ 3 < 0 := sub_neg.2 (pow_lt_pow_left₀ hx.1 hτ0.le three_ne_zero)
      have h2 : 0 < 1 - x := by linarith [hx.2]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) h1) (pow_pos hx0 3)
  exact hanti (htτ v hv) (htτ u hu) (t_strictAnti hk hu0 huv)

/-- `Φ` decreases strictly on `[V₁, V₀]`. -/
theorem Phi_strictAntiOn : StrictAntiOn (Phi S a k σ) (Icc (V1 S a k) (V0 S a)) := by
  intro u hu v hv huv
  have h1 := two_k_lt_V1 ha hk hS
  have h1' := V1_lt_V0 ha hk hS
  have h0 : 0 < V0 S a := (V1_pos ha hk hS).trans h1'
  have hS0 := S_pos ha hk hS
  have hu0 : 0 < u := (V1_pos ha hk hS).trans_le hu.1
  have eu := Phi_eq_g (σ := σ) ha hk hS (h1.le.trans hu.1) hu.2
  have ev := Phi_eq_g (σ := σ) ha hk hS (h1.le.trans hv.1) hv.2
  rw [eu.2, ev.2]
  refine mul_lt_mul_of_pos_left (sqrt_lt_sqrt ev.1 ?_) (mul_pos hσ (sqrt_pos.2 hS0))
  set τ := V1 S a k / V0 S a with hτ
  set t0 := √(2 * k / V0 S a) with ht0
  have ht00 : 0 < t0 := sqrt_pos.2 (by positivity)
  have hτ0 : 0 < τ := div_pos (V1_pos ha hk hS) h0
  have htτ : ∀ w ∈ Icc (V1 S a k) (V0 S a), √(2 * k / w) ∈ Icc t0 τ := by
    intro w hw
    have hw0 : 0 < w := (V1_pos ha hk hS).trans_le hw.1
    constructor
    · rcases hw.2.lt_or_eq with h | h
      · exact (t_strictAnti hk hw0 h).le
      · rw [ht0, h]
    · rw [hτ, ← t1_eq ha hk hS]
      rcases hw.1.lt_or_eq with h | h
      · exact (t_strictAnti hk (V1_pos ha hk hS) h).le
      · rw [h]
  have hmono : StrictMonoOn (g τ) (Icc t0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (g_deriv (ht00.trans_le hx.1).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := ht00.trans hx.1
      rw [(g_deriv hx0.ne').deriv]
      have h2 : 0 < τ ^ 3 - x ^ 3 := sub_pos.2 (pow_lt_pow_left₀ hx.2 hx0.le three_ne_zero)
      have hτ1 : τ < 1 := (div_lt_one h0).2 h1'
      have h3 : 0 < 1 - x := by linarith [hx.2]
      exact div_pos (mul_pos (by linarith) h2) (pow_pos hx0 3)
  exact hmono (htτ v hv) (htτ u hu) (t_strictAnti hk hu0 huv)

omit ha hk hS hσ in
/-- Solvent active variances at aggregate charge `F`. -/
def Solvent (S a k σ F : ℝ) : Set ℝ := {V | 2 * k ≤ V ∧ V < V0 S a ∧ F ≤ Phi S a k σ V}

/-- Above the threshold nothing is solvent. -/
theorem solvent_empty {F : ℝ} (hF : Fc S a k σ < F) : Solvent S a k σ F = ∅ := by
  ext V
  simp only [Solvent, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h3⟩
  exact absurd (Phi_le_Fc ha hk hS hσ h1 h2.le) (by linarith)

/-- At the threshold only `V₁` survives. -/
theorem solvent_at_Fc : Solvent S a k σ (Fc S a k σ) = {V1 S a k} := by
  ext V
  simp only [Solvent, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra h
    exact absurd (Phi_lt_Fc ha hk hS hσ h1 h2.le h) (not_lt.2 h3)
  · rintro rfl
    exact ⟨(two_k_lt_V1 ha hk hS).le, V1_lt_V0 ha hk hS, le_rfl⟩

omit ha hk hS hσ in
lemma continuousOn_Phi {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (Phi S a k σ) (Icc lo hi) := by
  have h : ∀ x ∈ Icc lo hi, x ≠ 0 := fun x hx => (hlo.trans_le hx.1).ne'
  unfold Phi cc A
  have hc : Continuous fun V : ℝ => σ * √(S - 2 * a * V) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)).sqrt
  refine hc.continuousOn.mul (continuousOn_const.sub ?_)
  exact (continuousOn_const.div continuousOn_id h).sqrt

/-- Below the threshold the solvent set is a nondegenerate closed interval around `V₁`. -/
theorem solvent_interval {F : ℝ} (hF0 : 0 < F) (hF : F < Fc S a k σ) :
    ∃ Vm Vp, Vm ∈ Ioo (2 * k) (V1 S a k) ∧ Vp ∈ Ioo (V1 S a k) (V0 S a) ∧
      Phi S a k σ Vm = F ∧ Phi S a k σ Vp = F ∧ Solvent S a k σ F = Icc Vm Vp := by
  have h1 := two_k_lt_V1 ha hk hS
  have h1' := V1_lt_V0 ha hk hS
  have hr : 0 < 2 * k := by positivity
  have hPr : Phi S a k σ (2 * k) = 0 := by
    unfold Phi; rw [div_self hr.ne', sqrt_one, sub_self, mul_zero]
  have hP0 : Phi S a k σ (V0 S a) = 0 := by
    have : A S a (V0 S a) = 0 := by unfold A V0; field_simp; ring
    unfold Phi cc; rw [this]; simp
  obtain ⟨Vm, hm, hPm⟩ := intermediate_value_Ioo h1.le (continuousOn_Phi hr)
    (show F ∈ Ioo (Phi S a k σ (2 * k)) (Phi S a k σ (V1 S a k)) from
      ⟨by rw [hPr]; exact hF0, hF⟩)
  obtain ⟨Vp, hp, hPp⟩ := intermediate_value_Ioo' h1'.le (continuousOn_Phi (hr.trans h1))
    (show F ∈ Ioo (Phi S a k σ (V0 S a)) (Phi S a k σ (V1 S a k)) from
      ⟨by rw [hP0]; exact hF0, hF⟩)
  refine ⟨Vm, Vp, hm, hp, hPm, hPp, ?_⟩
  have mono := Phi_strictMonoOn (σ := σ) ha hk hS hσ
  have anti := Phi_strictAntiOn (σ := σ) ha hk hS hσ
  ext V
  simp only [Solvent, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hV, hV', hle⟩
    constructor
    · by_contra h
      rw [not_le] at h
      have := mono ⟨hV, h.le.trans hm.2.le⟩ ⟨hm.1.le, hm.2.le⟩ h
      linarith
    · by_contra h
      rw [not_le] at h
      have := anti ⟨hp.1.le, hp.2.le⟩ ⟨hp.1.le.trans h.le, hV'.le⟩ h
      linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨hm.1.le.trans hlo, hhi.trans_lt hp.2, ?_⟩
    rcases le_total V (V1 S a k) with h | h
    · have := mono.monotoneOn ⟨hm.1.le, hm.2.le⟩ ⟨hm.1.le.trans hlo, h⟩ hlo
      linarith
    · have := anti.antitoneOn ⟨h, hhi.trans hp.2.le⟩ ⟨hp.1.le, hp.2.le⟩ hhi
      linarith

/-- **Collapse.** For `0 < F ≤ F_c` the least solvent variance is at most `V₁`, which is
strictly below the no-trade variance `V₀`; for `F > F_c` nothing is solvent. So the
minimum solvent variance jumps by `V₀ - V₁ > 0` at `F_c`. -/
theorem collapse :
    (∀ F, 0 < F → F ≤ Fc S a k σ → ∃ v, IsLeast (Solvent S a k σ F) v ∧ v ≤ V1 S a k) ∧
    (∀ F, Fc S a k σ < F → Solvent S a k σ F = ∅) ∧
    IsLeast (Solvent S a k σ (Fc S a k σ)) (V1 S a k) ∧ 0 < V0 S a - V1 S a k := by
  have hFc : IsLeast (Solvent S a k σ (Fc S a k σ)) (V1 S a k) := by
    rw [solvent_at_Fc ha hk hS hσ]; exact isLeast_singleton
  refine ⟨fun F h0 h => ?_, fun F h => solvent_empty ha hk hS hσ h, hFc,
    sub_pos.2 (V1_lt_V0 ha hk hS)⟩
  rcases h.lt_or_eq with h | h
  · obtain ⟨Vm, Vp, hm, hp, -, -, he⟩ := solvent_interval ha hk hS hσ h0 h
    exact ⟨Vm, by rw [he]; exact isLeast_Icc (hm.2.trans hp.1).le, hm.2.le⟩
  · exact ⟨_, h ▸ hFc, le_rfl⟩

/-- No rented profile is solvent above `F_c` (envelope + strict peak). -/
theorem no_solvent_profile {N : ℕ} [NeZero N] (hV : 2 * k ≤ V) (hV' : V ≤ V0 S a)
    (b T : Fin N → ℝ) (hT : ∀ i, 0 < T i) (hfil : (∑ i, b i) * V = cc S a σ V)
    {F : ℝ} (hF : Fc S a k σ < F) :
    cc S a σ V - (∑ i, b i ^ 2 * V / (2 * T i)) - k * ∑ i, T i < F :=
  lt_of_le_of_lt ((rented_envelope hk hV b T hT hfil hσ.le).trans
    (Phi_le_Fc ha hk hS hσ hV hV')) hF

omit hσ in
/-- Closed form `F_c = σ √S (1 - V₁/V₀)^{3/2}`. -/
theorem Fc_closed : Fc S a k σ = σ * √S * √(1 - V1 S a k / V0 S a) ^ 3 := by
  have h1 := two_k_lt_V1 ha hk hS
  have h1' := V1_lt_V0 ha hk hS
  have h0 : 0 < V0 S a := (V1_pos ha hk hS).trans h1'
  have hτ1 : V1 S a k / V0 S a ≤ 1 := (div_le_one h0).2 h1'.le
  have hA : A S a (V1 S a k) = S * (1 - V1 S a k / V0 S a) := by
    unfold A V0
    have := (S_pos ha hk hS).ne'
    field_simp
  unfold Fc Phi cc
  rw [t1_eq ha hk hS, hA, sqrt_mul (S_pos ha hk hS).le, pow_succ,
    sq_sqrt (by linarith : 0 ≤ 1 - V1 S a k / V0 S a)]
  ring

/-- Entry staircase: `π_N` is strictly decreasing in `N`, and `π₁ = F_c`. -/
theorem staircase {M N : ℕ} (hN : 0 < N) (hNM : N < M) {u v : ℝ}
    (hu : 2 * k < u) (huA : 0 < A S a u) (hFu : FOC S a k N u)
    (hv : 2 * k < v) (hvA : 0 < A S a v) (hFv : FOC S a k M v) :
    Phi S a k σ v / M < Phi S a k σ u / N ∧ Phi S a k σ u / N ≤ Fc S a k σ := by
  have hS0 := S_pos ha hk hS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hvu := VN_strictAnti ha.le hk hS0 hN hNM hu huA hFu hv hvA hFv
  have huV1 : u ≤ V1 S a k := by
    have h1 := two_k_lt_V1 ha hk hS
    have h1A : 0 < A S a (V1 S a k) := by
      have h := V1_lt_V0 ha hk hS
      unfold V0 at h
      rw [lt_div_iff₀ (by positivity)] at h
      unfold A; linarith
    have hF1 := (monopoly_iff_V1 ha hk hS h1).2 rfl
    rcases hN.nat_succ_le.lt_or_eq with h | h
    · exact (VN_strictAnti ha.le hk hS0 one_pos h h1 h1A hF1 hu huA hFu).le
    · have : N = 1 := h.symm
      subst this
      exact ((monopoly_iff_V1 ha hk hS hu).1 hFu).le
  have mono := Phi_strictMonoOn (σ := σ) ha hk hS hσ
  have hΦ : Phi S a k σ v < Phi S a k σ u :=
    mono ⟨hv.le, hvu.le.trans huV1⟩ ⟨hu.le, huV1⟩ hvu
  have hΦv : 0 ≤ Phi S a k σ v := by
    have h := (t_mem ha hk hS hv.le).2
    exact mul_nonneg (mul_nonneg hσ.le (sqrt_nonneg _)) (by linarith)
  have hΦu : Phi S a k σ u ≤ Fc S a k σ :=
    Phi_le_Fc ha hk hS hσ hu.le (huV1.trans (V1_lt_V0 ha hk hS).le)
  refine ⟨?_, ?_⟩
  · have hMr : (N : ℝ) ≤ M := by exact_mod_cast hNM.le
    calc Phi S a k σ v / M ≤ Phi S a k σ v / N := div_le_div_of_nonneg_left hΦv hNr hMr
      _ < Phi S a k σ u / N := div_lt_div_of_pos_right hΦ hNr
  · exact (div_le_self (hΦv.trans hΦ.le) hN1).trans hΦu

end Threshold2

/-- For `S ≤ 4ak` there is no equilibrium at all. -/
theorem no_equil_small_S (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) (hS : S ≤ 4 * a * k)
    {N : ℕ} (b : Fin N → ℝ) (V : ℝ) : ¬ IsEquil S a k σ b V := by
  intro h
  have h1 := (equil_necessary ha hk hσ h).1
  have h2 := h.2.1
  have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * a)
  unfold A at h2
  linarith

/-! ## 7. Assembled statements -/

/-- The linear game has exactly one stable equilibrium `(b, V)`, and it is symmetric. -/
theorem existsUnique_equil (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) (hS : 4 * a * k < S)
    {N : ℕ} (hN : 0 < N) (hmono : a = 0 → 2 ≤ N) :
    ∃! p : (Fin N → ℝ) × ℝ, IsEquil S a k σ p.1 p.2 := by
  obtain ⟨V, ⟨h1, h2, h3⟩, huniq⟩ := existsUnique_VN ha hk hS hN hmono
  refine ⟨(fun _ => cc S a σ V / (N * V), V),
    (equil_iff ha hk hσ hN _).2 ⟨h2, h1, h3, fun _ => rfl⟩, ?_⟩
  rintro ⟨b, W⟩ h
  obtain ⟨hA, hW, hF, hb⟩ := (equil_iff ha hk hσ hN b).1 h
  obtain rfl : W = V := huniq W ⟨hW, hA, hF⟩
  exact Prod.ext (funext hb) rfl

/-- Brownian monopoly (`a = 0`, `N = 1`) has no stable linear equilibrium. -/
theorem no_equil_brownian_monopoly (hk : 0 < k) (hσ : 0 < σ) (b : Fin 1 → ℝ) (V : ℝ) :
    ¬ IsEquil S 0 k σ b V := by
  intro h
  obtain ⟨hA, -, hF, -⟩ := (equil_iff le_rfl hk hσ one_pos b).1 h
  unfold FOC at hF
  simp at hF
  have hq : 0 < q S 0 V := div_pos hA h.1
  linarith

/-- The monopolist earns exactly the collapse threshold: `π₁ = F_c`, at `V = V₁`. -/
theorem monopoly_profit (ha : 0 < a) (hk : 0 < k) (hσ : 0 < σ) (hS : 4 * a * k < S)
    {b : Fin 1 → ℝ} (h : IsEquil S a k σ b V) :
    V = V1 S a k ∧ payT k (b 0) (Topt k (b 0) V) V = Fc S a k σ := by
  obtain ⟨-, hV, hF, -⟩ := (equil_iff ha.le hk hσ one_pos b).1 h
  have e := (monopoly_iff_V1 ha hk hS hV).1 hF
  refine ⟨e, ?_⟩
  rw [(profit_eq ha.le hk hσ one_pos h 0).2.1, e]
  simp [Fc]

end

end LawIV
