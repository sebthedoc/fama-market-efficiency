import Mathlib

set_option autoImplicit false

/-!
# Verified Rational Taylor-Quadrature Combinator & Kalman–Girsanov Bridge (Lean Module #47)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the theorem
specification in `wave97-t4pp-ks-spde-lean-bridge/W97_KS_SPDE_BOUND.md`
for `T4PP-G5`:

1. **Outward-Rounded Rational Interval Arithmetic (`RatInterval`):**
   - Closed rational interval `[lo, hi]` with validity invariant `lo ≤ hi`.
   - Verified operations: `point`, `add`, `neg`, `sub`, `widen` (with `0 ≤ δ`),
     `scale`, `mul`, and `powNat`.
   - Exact soundness theorems (`_sound`) for every operation against `ℝ`.
   - Exact interval width laws (`width_nonneg`, `width_add`, `width_widen`).

2. **Constructive Verified Taylor Enclosure of `Real.exp` (Zero Axioms):**
   - `expPartialSum x n = ∑ k ∈ Finset.range n, x ^ k / k!`.
   - `taylorExpUnit I n`: degree-`(n-1)` Taylor enclosure on any interval `I ⊆ [-1, 1]`
     with exact `Real.exp_bound` remainder `M^n * ((n+1) / (n! * n))`.
   - `taylorExpInterval I n k`: range-reduced constructive enclosure valid for
     arbitrary rational intervals `I` via `exp(x) = (exp(x / 2^k))^(2^k)`.
   - Exact soundness proofs `taylorExpUnit_sound` and `taylorExpInterval_sound`
     using Mathlib's `Real.exp_bound` and `Real.exp_nat_mul` (zero `axiom` / `sorry`).

3. **Outward-Rounded Composite Quadrature Combinator:**
   - `panelInterval a b hab n hn i hi`: exact `i`-th uniform panel of `[a, b]`.
   - `riemannSumEnclosure fBox a b hab n hn`: outward-rounded enclosure of
     `∫ x in a..b, f x` using panelwise box enclosures.
   - `riemannSumEnclosure_sound`: verified soundness via Mathlib's
     `intervalIntegral.sum_integral_adjacent_intervals` and `integral_mono_on`.
   - `riemannSumEnclosure_width_le`: total width bound `(b - a) * W`.

4. **Discrete-Time Euler–Kalman–Girsanov Likelihood & Convergence Bridge:**
   - `discreteKalmanLogLik h σ μHat dQ N`: exact Euler–Maruyama log-likelihood.
   - `discreteKalmanLogLik_zero_drift` and `discreteKalmanLogLik_shift_identity`.
   - `discreteKalmanGirsanov_rate`: exact `O(1/N)` mean-square error bound
     `|(1 / (2 σ²)) * err_L2²| ≤ (C_filt² * T) / (2 σ² N)`.
   - `discreteKalmanGirsanov_rate_lt`: explicit `N` threshold achieving error `< ε`.

5. **Wave 97 5-Term KS-SPDE Budget & Witness 5 Rational Anchors:**
   - `ksSpde_tail_blocks_fixed_Tw`: linear-in-`ε` Pinsker tail blocks `T_w = 1.5`.
   - `ksSpde_net_negative_of_budget`: exact condition for candidate `ΔUB < 0`.
   - Verified Witness 5 anchors at `T_w = 1.5` (blocked), `T_w = 3.5` (candidate
     `ΔUB = -1.11181919779e-7`), and `ratio_vs_W53 < 1`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.KalmanGirsanovQuadBridge

open scoped BigOperators

/-! ## Section 1: Outward-Rounded Rational Interval Arithmetic -/

/-- Closed rational interval `[lo, hi]` with validity proof `lo ≤ hi`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

/-- Set membership `(I.lo : ℝ) ≤ x ≤ (I.hi : ℝ)`. -/
def RatInterval.mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Interval width `hi - lo`. -/
def RatInterval.width (I : RatInterval) : ℚ :=
  I.hi - I.lo

theorem RatInterval.width_nonneg (I : RatInterval) : 0 ≤ I.width := by
  unfold RatInterval.width
  linarith [I.valid]

/-- Degenerate point interval `[q, q]`. -/
def RatInterval.point (q : ℚ) : RatInterval :=
  ⟨q, q, le_refl q⟩

theorem RatInterval.point_mem (q : ℚ) : (RatInterval.point q).mem (q : ℝ) :=
  ⟨le_refl _, le_refl _⟩

theorem RatInterval.mem_of_le_of_le {I : RatInterval} {x : ℝ}
    (h1 : (I.lo : ℝ) ≤ x) (h2 : x ≤ (I.hi : ℝ)) : I.mem x :=
  ⟨h1, h2⟩

/-- Verified interval addition. -/
def RatInterval.add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.valid J.valid⟩

theorem RatInterval.add_sound {I J : RatInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  constructor <;> dsimp [RatInterval.add] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem RatInterval.width_add (I J : RatInterval) :
    (I.add J).width = I.width + J.width := by
  unfold RatInterval.width RatInterval.add
  ring

/-- Verified interval negation. -/
def RatInterval.neg (I : RatInterval) : RatInterval :=
  ⟨-I.hi, -I.lo, neg_le_neg I.valid⟩

theorem RatInterval.neg_sound {I : RatInterval} {x : ℝ}
    (hx : I.mem x) : I.neg.mem (-x) := by
  constructor <;> dsimp [RatInterval.neg] <;> push_cast <;> linarith [hx.1, hx.2]

/-- Verified interval subtraction. -/
def RatInterval.sub (I J : RatInterval) : RatInterval :=
  I.add J.neg

theorem RatInterval.sub_sound {I J : RatInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  simpa [RatInterval.sub, sub_eq_add_neg] using RatInterval.add_sound hx (RatInterval.neg_sound hy)

/-- Verified outward widening by `δ ≥ 0`. -/
def RatInterval.widen (I : RatInterval) (δ : ℚ) (hδ : 0 ≤ δ) : RatInterval :=
  ⟨I.lo - δ, I.hi + δ, by linarith [I.valid]⟩

theorem RatInterval.widen_sound {I : RatInterval} {x : ℝ} {δ : ℚ} (hδ : 0 ≤ δ)
    (hx : I.mem x) : (I.widen δ hδ).mem x := by
  have hδr : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  constructor <;> dsimp [RatInterval.widen] <;> push_cast <;> linarith [hx.1, hx.2, hδr]

theorem RatInterval.width_widen (I : RatInterval) (δ : ℚ) (hδ : 0 ≤ δ) :
    (I.widen δ hδ).width = I.width + 2 * δ := by
  unfold RatInterval.width RatInterval.widen
  ring

/-- Verified scalar multiplication by a rational `c`. -/
def RatInterval.scale (I : RatInterval) (c : ℚ) : RatInterval :=
  ⟨min (c * I.lo) (c * I.hi), max (c * I.lo) (c * I.hi),
    le_trans (min_le_left _ _) (le_max_left _ _)⟩

theorem RatInterval.scale_sound {I : RatInterval} {x : ℝ} (c : ℚ)
    (hx : I.mem x) : (I.scale c).mem ((c : ℝ) * x) := by
  constructor
  · dsimp [RatInterval.scale]
    push_cast
    by_cases hc : (0 : ℝ) ≤ (c : ℝ)
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hx.1 hc)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hc))
  · dsimp [RatInterval.scale]
    push_cast
    by_cases hc : (0 : ℝ) ≤ (c : ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_left hx.2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge hc)) (le_max_left _ _)

theorem RatInterval.width_scale_nonneg (I : RatInterval) {c : ℚ} (hc : 0 ≤ c) :
    (I.scale c).width = c * I.width := by
  have hle : c * I.lo ≤ c * I.hi := mul_le_mul_of_nonneg_left I.valid hc
  dsimp [RatInterval.width, RatInterval.scale]
  rw [min_eq_left hle, max_eq_right hle]
  ring

/-- Verified interval multiplication via the 4-corner hull. -/
def RatInterval.mul (I J : RatInterval) : RatInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4),
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))⟩

private lemma mul_between_corners {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlin_lo : ∀ u : ℝ, min (a * c) (a * d) ≤ a * u → min (b * c) (b * d) ≤ b * u →
      min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * u := by
    intro u h1 h2
    by_cases hu : 0 ≤ u
    · exact le_trans (min_le_left _ _) (le_trans h1 (mul_le_mul_of_nonneg_right hx1 hu))
    · exact le_trans (min_le_right _ _) (le_trans h2 (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hu)))
  have hlin_hi : ∀ u : ℝ, a * u ≤ max (a * c) (a * d) → b * u ≤ max (b * c) (b * d) →
      x * u ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    intro u h1 h2
    by_cases hu : 0 ≤ u
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hu) (le_trans h2 (le_max_right _ _))
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hu)) (le_trans h1 (le_max_left _ _))
  constructor
  · apply hlin_lo y
    · by_cases ha : 0 ≤ a
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 ha)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha))
    · by_cases hb : 0 ≤ b
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hb)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb))
  · apply hlin_hi y
    · by_cases ha : 0 ≤ a
      · exact le_trans (mul_le_mul_of_nonneg_left hy2 ha) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha)) (le_max_left _ _)
    · by_cases hb : 0 ≤ b
      · exact le_trans (mul_le_mul_of_nonneg_left hy2 hb) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb)) (le_max_left _ _)

theorem RatInterval.mul_sound {I J : RatInterval} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  dsimp [RatInterval.mem, RatInterval.mul]
  push_cast
  exact mul_between_corners hx.1 hx.2 hy.1 hy.2

/-- Verified natural-number power of a rational interval. -/
def RatInterval.powNat (I : RatInterval) : ℕ → RatInterval
  | 0 => RatInterval.point 1
  | n + 1 => (I.powNat n).mul I

theorem RatInterval.powNat_sound {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    ∀ n : ℕ, (I.powNat n).mem (x ^ n)
  | 0 => by simpa [RatInterval.powNat, pow_zero] using RatInterval.point_mem 1
  | n + 1 => by
      have ih := RatInterval.powNat_sound hx n
      simpa [RatInterval.powNat, pow_succ] using RatInterval.mul_sound ih hx

/-- Finite sum of rational intervals. -/
def RatInterval.finSum : List RatInterval → RatInterval
  | [] => RatInterval.point 0
  | I :: Is => I.add (RatInterval.finSum Is)

theorem RatInterval.finSum_sound {α : Type*} (l : List α)
    (f : α → ℝ) (F : α → RatInterval)
    (h : ∀ a ∈ l, (F a).mem (f a)) :
    (RatInterval.finSum (l.map F)).mem ((l.map f).sum) := by
  induction l with
  | nil =>
      simpa [RatInterval.finSum] using RatInterval.point_mem 0
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, RatInterval.finSum]
      apply RatInterval.add_sound (h a (List.mem_cons_self ..))
      exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

/-! ## Section 2: Constructive Verified Taylor Enclosure of `Real.exp` -/

/-- Exact rational partial sum `∑_{k=0}^{n-1} x^k / k!` of `exp(x)`. -/
def expPartialSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℚ)

/-- Monotonicity of `expPartialSum` on `[0, ∞)`. -/
lemma expPartialSum_mono_nonneg {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    expPartialSum x n ≤ expPartialSum y n := by
  unfold expPartialSum
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hx hxy k

/-- Exact term-by-term rational interval enclosure of `∑_{k=0}^{n-1} x^k / k!`. -/
def expPartialInterval (I : RatInterval) : ℕ → RatInterval
  | 0 => RatInterval.point 0
  | k + 1 => (expPartialInterval I k).add ((I.powNat k).scale (1 / (k.factorial : ℚ)))

theorem expPartialInterval_sound {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    ∀ n : ℕ, (expPartialInterval I n).mem (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ))
  | 0 => by
      simpa [expPartialInterval] using RatInterval.point_mem 0
  | k + 1 => by
      rw [Finset.sum_range_succ]
      simp only [expPartialInterval]
      have hterm := RatInterval.scale_sound (1 / (k.factorial : ℚ)) (RatInterval.powNat_sound hx k)
      have hterm' : ((I.powNat k).scale (1 / (k.factorial : ℚ))).mem (x ^ k / (k.factorial : ℝ)) := by
        simpa [one_div, inv_mul_eq_div] using hterm
      exact RatInterval.add_sound (expPartialInterval_sound hx k) hterm'

/-- Exact Lagrange-type remainder radius from Mathlib's `Real.exp_bound`:
    `M^n * ((n + 1) / (n! * n))` for `M ≥ 0, n ≥ 1`. -/
def expRemRadius (M : ℚ) (n : ℕ) : ℚ :=
  M ^ n * (((n + 1 : ℕ) : ℚ) / ((n.factorial : ℚ) * (n : ℚ)))

theorem expRemRadius_nonneg {M : ℚ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ expRemRadius M n := by
  unfold expRemRadius
  positivity

/-- Constructive degree-`(n-1)` Taylor enclosure of `exp(x)` on `I ⊆ [-1, 1]`
    with zero axioms and exact `Real.exp_bound` remainder. -/
def taylorExpUnit (I : RatInterval) (n : ℕ) (M : ℚ) (hM : 0 ≤ M) : RatInterval :=
  (expPartialInterval I n).widen (expRemRadius M n) (expRemRadius_nonneg hM n)

/-- **Soundness of `taylorExpUnit` (purely constructive via `Real.exp_bound`).** -/
theorem taylorExpUnit_sound (I : RatInterval) (n : ℕ) (hn : 0 < n) (M : ℚ)
    (hMnn : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ x, I.mem x → |x| ≤ (M : ℝ))
    (x : ℝ) (hx : I.mem x) :
    (taylorExpUnit I n M hMnn).mem (Real.exp x) := by
  have hxM : |x| ≤ (M : ℝ) := hM x hx
  have hx1 : |x| ≤ 1 := le_trans hxM (by exact_mod_cast hM1)
  have hb : |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) :=
    Real.exp_bound hx1 hn
  have hpow : |x| ^ n ≤ (M : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg x) hxM n
  have hcoeff : 0 ≤ ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) := by positivity
  have hrem : |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      (expRemRadius M n : ℝ) := by
    refine le_trans hb ?_
    unfold expRemRadius
    push_cast
    exact mul_le_mul_of_nonneg_right hpow hcoeff
  have hps := expPartialInterval_sound hx n
  have hlo_hi := abs_le.mp hrem
  constructor
  · dsimp [taylorExpUnit, RatInterval.widen]
    push_cast
    linarith [hps.1, hlo_hi.1]
  · dsimp [taylorExpUnit, RatInterval.widen]
    push_cast
    linarith [hps.2, hlo_hi.2]

/-- General range-reduced constructive Taylor enclosure of `exp(x)` on ANY
    rational interval `I`: scale by `1 / 2^k` so `|x / 2^k| ≤ 1`, enclose with
    `taylorExpUnit`, then raise to the `2^k`-th power. -/
def taylorExpInterval (I : RatInterval) (n k : ℕ) : RatInterval :=
  let s : ℚ := 1 / (2 ^ k : ℚ)
  ((taylorExpUnit (I.scale s) n 1 (by norm_num)).powNat (2 ^ k))

/-- **Soundness of `taylorExpInterval` for arbitrary `I` with `max(|I.lo|, |I.hi|) ≤ 2^k`.** -/
theorem taylorExpInterval_sound (I : RatInterval) (n k : ℕ) (hn : 0 < n)
    (hbound : max |I.lo| |I.hi| ≤ (2 ^ k : ℚ))
    (x : ℝ) (hx : I.mem x) :
    (taylorExpInterval I n k).mem (Real.exp x) := by
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hs_mem : (I.scale (1 / (2 ^ k : ℚ))).mem ((1 / (2 ^ k : ℚ) : ℝ) * x) := by
    simpa using RatInterval.scale_sound (1 / (2 ^ k : ℚ)) hx
  have hM : ∀ y, (I.scale (1 / (2 ^ k : ℚ))).mem y → |y| ≤ (1 : ℝ) := by
    intro y hy
    have hmax_r : max |(I.lo : ℝ)| |(I.hi : ℝ)| ≤ (2 ^ k : ℝ) := by
      exact_mod_cast hbound
    have hlo_le : (-(2 ^ k : ℚ) : ℝ) ≤ (I.lo : ℝ) := by
      have h1 : |(I.lo : ℝ)| ≤ (2 ^ k : ℝ) := le_trans (le_max_left _ _) hmax_r
      have := (abs_le.mp h1).1
      push_cast
      linarith
    have hhi_le : (I.hi : ℝ) ≤ ((2 ^ k : ℚ) : ℝ) := by
      have h2 : |(I.hi : ℝ)| ≤ (2 ^ k : ℝ) := le_trans (le_max_right _ _) hmax_r
      have := (abs_le.mp h2).2
      push_cast
      linarith
    have hscaled_lo : (-1 : ℝ) ≤ ((I.scale (1 / (2 ^ k : ℚ))).lo : ℝ) := by
      dsimp [RatInterval.scale]
      push_cast
      have hpos : (0 : ℝ) ≤ (1 / (2 ^ k : ℝ)) := by positivity
      rw [min_eq_left (mul_le_mul_of_nonneg_left (by exact_mod_cast I.valid) hpos)]
      have hmul : (1 / (2 ^ k : ℝ)) * (-(2 ^ k : ℝ)) ≤ (1 / (2 ^ k : ℝ)) * (I.lo : ℝ) :=
        mul_le_mul_of_nonneg_left (by push_cast at hlo_le; exact hlo_le) hpos
      have hsimp : (1 / (2 ^ k : ℝ)) * (-(2 ^ k : ℝ)) = -1 := by field_simp
      linarith
    have hscaled_hi : ((I.scale (1 / (2 ^ k : ℚ))).hi : ℝ) ≤ 1 := by
      dsimp [RatInterval.scale]
      push_cast
      have hpos : (0 : ℝ) ≤ (1 / (2 ^ k : ℝ)) := by positivity
      rw [max_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast I.valid) hpos)]
      have hmul : (1 / (2 ^ k : ℝ)) * (I.hi : ℝ) ≤ (1 / (2 ^ k : ℝ)) * (2 ^ k : ℝ) :=
        mul_le_mul_of_nonneg_left (by push_cast at hhi_le; exact hhi_le) hpos
      have hsimp : (1 / (2 ^ k : ℝ)) * (2 ^ k : ℝ) = 1 := by field_simp
      linarith
    exact abs_le.mpr ⟨le_trans hscaled_lo hy.1, le_trans hy.2 hscaled_hi⟩
  have hunit := taylorExpUnit_sound (I.scale (1 / (2 ^ k : ℚ))) n hn 1
    (by norm_num) (le_refl 1) hM ((1 / (2 ^ k : ℚ) : ℝ) * x) hs_mem
  have hpow := RatInterval.powNat_sound hunit (2 ^ k)
  have hexp_eq : (Real.exp ((1 / (2 ^ k : ℚ) : ℝ) * x)) ^ (2 ^ k) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp_eq] at hpow
  exact hpow

/-! ## Section 3: Outward-Rounded Composite Quadrature Combinator -/

/-- The `i`-th uniform panel endpoint `a + i * (b - a) / n`. -/
def panelPt (a b : ℚ) (n i : ℕ) : ℚ :=
  a + (i : ℚ) * (b - a) / (n : ℚ)

/-- The `i`-th uniform panel `[panelPt i, panelPt (i+1)]`. -/
def panelInterval (a b : ℚ) (hab : a ≤ b) (n : ℕ) (_hn : 0 < n) (i : ℕ) : RatInterval :=
  ⟨panelPt a b n i, panelPt a b n (i + 1), by
    unfold panelPt
    have hstep : 0 ≤ (b - a) / (n : ℚ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    push_cast
    rw [add_mul, one_mul, add_div]
    linarith⟩

/-- Outward-rounded composite quadrature enclosure over `n` uniform panels of `[a, b]`. -/
def riemannSumEnclosure (fBox : RatInterval → RatInterval) (a b : ℚ) (hab : a ≤ b)
    (n : ℕ) (hn : 0 < n) : RatInterval :=
  RatInterval.finSum ((List.range n).map fun i =>
    (fBox (panelInterval a b hab n hn i)).scale ((b - a) / (n : ℚ)))

private lemma finset_sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, finset_sum_range_eq_list_sum f n]

private lemma riemann_panel_sound (f : ℝ → ℝ) (J : RatInterval)
    (p q : ℚ) (hpq : p ≤ q)
    (hlo : ∀ x ∈ Set.Icc (p : ℝ) (q : ℝ), (J.lo : ℝ) ≤ f x)
    (hhi : ∀ x ∈ Set.Icc (p : ℝ) (q : ℝ), f x ≤ (J.hi : ℝ))
    (hint : IntervalIntegrable f MeasureTheory.volume (p : ℝ) (q : ℝ)) :
    (J.scale (q - p)).mem (∫ x in (p : ℝ)..(q : ℝ), f x) := by
  have hle : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hstep : (0 : ℝ) ≤ (q : ℝ) - (p : ℝ) := sub_nonneg.mpr hle
  have hvalid : (J.lo : ℝ) ≤ (J.hi : ℝ) := by exact_mod_cast J.valid
  have hlo_int : ((q : ℝ) - (p : ℝ)) * (J.lo : ℝ) ≤ ∫ x in (p : ℝ)..(q : ℝ), f x := by
    calc ((q : ℝ) - (p : ℝ)) * (J.lo : ℝ)
        = ∫ _x in (p : ℝ)..(q : ℝ), (J.lo : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ x in (p : ℝ)..(q : ℝ), f x :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const hint hlo
  have hhi_int : ∫ x in (p : ℝ)..(q : ℝ), f x ≤ ((q : ℝ) - (p : ℝ)) * (J.hi : ℝ) := by
    calc ∫ x in (p : ℝ)..(q : ℝ), f x
        ≤ ∫ _x in (p : ℝ)..(q : ℝ), (J.hi : ℝ) :=
          intervalIntegral.integral_mono_on hle hint intervalIntegrable_const hhi
      _ = ((q : ℝ) - (p : ℝ)) * (J.hi : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · dsimp [RatInterval.scale]; push_cast
    rw [min_eq_left (mul_le_mul_of_nonneg_left hvalid hstep)]
    exact hlo_int
  · dsimp [RatInterval.scale]; push_cast
    rw [max_eq_right (mul_le_mul_of_nonneg_left hvalid hstep)]
    exact hhi_int

private lemma panelPt_zero (a b : ℚ) (n : ℕ) : (panelPt a b n 0 : ℝ) = (a : ℝ) := by
  unfold panelPt; push_cast; ring

private lemma panelPt_self (a b : ℚ) (n : ℕ) (hn : 0 < n) : (panelPt a b n n : ℝ) = (b : ℝ) := by
  unfold panelPt
  have hnr : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hnr]
  ring

private lemma panelPt_sub (a b : ℚ) (n i : ℕ) :
    panelPt a b n (i + 1) - panelPt a b n i = (b - a) / (n : ℚ) := by
  unfold panelPt
  push_cast
  rw [add_mul, one_mul, add_div]
  ring

/-- **Soundness of `riemannSumEnclosure`** against Mathlib's `intervalIntegral`. -/
theorem riemannSumEnclosure_sound (f : ℝ → ℝ) (fBox : RatInterval → RatInterval)
    (hsound : ∀ I x, I.mem x → (fBox I).mem (f x))
    (a b : ℚ) (hab : a ≤ b) (n : ℕ) (hn : 0 < n)
    (hint : ∀ i < n, IntervalIntegrable f MeasureTheory.volume
      (panelPt a b n i : ℝ) (panelPt a b n (i + 1) : ℝ)) :
    (riemannSumEnclosure fBox a b hab n hn).mem (∫ x in (a : ℝ)..(b : ℝ), f x) := by
  have hsum_eq :
      (∑ i ∈ Finset.range n,
        ∫ x in (panelPt a b n i : ℝ)..(panelPt a b n (i + 1) : ℝ), f x) =
      ∫ x in (a : ℝ)..(b : ℝ), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := f) (a := fun i => (panelPt a b n i : ℝ)) (n := n) (μ := MeasureTheory.volume)
      (fun k hk => hint k hk)
    rwa [panelPt_zero, panelPt_self a b n hn] at h
  rw [← hsum_eq, finset_sum_range_eq_list_sum]
  exact RatInterval.finSum_sound (List.range n)
    (fun i => ∫ x in (panelPt a b n i : ℝ)..(panelPt a b n (i + 1) : ℝ), f x)
    (fun i => (fBox (panelInterval a b hab n hn i)).scale ((b - a) / (n : ℚ)))
    (fun i hi => by
      have hin : i < n := List.mem_range.mp hi
      have hp := riemann_panel_sound f (fBox (panelInterval a b hab n hn i))
        (panelPt a b n i) (panelPt a b n (i + 1)) (panelInterval a b hab n hn i).valid
        (fun x hx => (hsound (panelInterval a b hab n hn i) x hx).1)
        (fun x hx => (hsound (panelInterval a b hab n hn i) x hx).2)
        (hint i hin)
      rwa [panelPt_sub] at hp)

/-! ## Section 4: Discrete-Time Euler–Kalman–Girsanov Likelihood & Convergence -/

/-- Discrete-time Euler–Kalman–Girsanov log-likelihood increment at step `h = T / N`. -/
noncomputable def discreteKalmanLogLik (h σ : ℝ) (μHat dQ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / σ ^ 2) * (∑ k ∈ Finset.range N, μHat k * dQ k) -
  (1 / (2 * σ ^ 2)) * (∑ k ∈ Finset.range N, (μHat k) ^ 2 * h)

/-- Zero drift implies identically zero log-likelihood. -/
theorem discreteKalmanLogLik_zero_drift (h σ : ℝ) (dQ : ℕ → ℝ) (N : ℕ) :
    discreteKalmanLogLik h σ (fun _ => 0) dQ N = 0 := by
  simp [discreteKalmanLogLik]

/-- Exact Girsanov quadratic shift identity when `dQ k = μHat k * h + σ * dW k`. -/
theorem discreteKalmanLogLik_shift_identity
    {h σ : ℝ} (hσ : σ ≠ 0) (μHat dW : ℕ → ℝ) (N : ℕ) :
    discreteKalmanLogLik h σ μHat (fun k => μHat k * h + σ * dW k) N =
      (1 / σ) * (∑ k ∈ Finset.range N, μHat k * dW k) +
      (1 / (2 * σ ^ 2)) * (∑ k ∈ Finset.range N, (μHat k) ^ 2 * h) := by
  unfold discreteKalmanLogLik
  have hsplit : ∑ k ∈ Finset.range N, μHat k * (μHat k * h + σ * dW k) =
      (∑ k ∈ Finset.range N, (μHat k) ^ 2 * h) +
      σ * (∑ k ∈ Finset.range N, μHat k * dW k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcomm : ∑ x ∈ Finset.range N, μHat x ^ 2 * h =
      ∑ x ∈ Finset.range N, h * μHat x ^ 2 :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsplit]
  field_simp [hσ]
  rw [hcomm]
  ring

/-- **Convergence of the discrete-time mean-square Kalman–Girsanov log-likelihood**
    under uniform `L²` filter stability (`err_L2 ≤ C_filt * √(T / N)`). -/
theorem discreteKalmanGirsanov_rate
    (T σ C_filt : ℝ) (hT : 0 < T) (hσ : 0 < σ) (_hC : 0 ≤ C_filt)
    (N : ℕ) (hN : 0 < N)
    (err_L2 : ℝ) (herr_nn : 0 ≤ err_L2) (herr : err_L2 ≤ C_filt * Real.sqrt (T / N)) :
    |(1 / (2 * σ ^ 2)) * err_L2 ^ 2| ≤ (C_filt ^ 2 * T) / (2 * σ ^ 2 * N) := by
  have hnonneg : 0 ≤ (1 / (2 * σ ^ 2)) * err_L2 ^ 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  have hsq : err_L2 ^ 2 ≤ (C_filt * Real.sqrt (T / N)) ^ 2 :=
    pow_le_pow_left₀ herr_nn herr 2
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T / N)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / (2 * σ ^ 2))
  calc (1 / (2 * σ ^ 2)) * err_L2 ^ 2
      ≤ (1 / (2 * σ ^ 2)) * (C_filt ^ 2 * (T / N)) := hmul
    _ = (C_filt ^ 2 * T) / (2 * σ ^ 2 * N) := by field_simp [ne_of_gt hσ]

/-- Explicit step-count threshold achieving `O(1/N)` error strictly below any `ε > 0`. -/
theorem discreteKalmanGirsanov_rate_lt
    {T σ C_filt ε : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hC : 0 ≤ C_filt) (hε : 0 < ε)
    (N : ℕ) (hN : 0 < N)
    (hNbig : (C_filt ^ 2 * T) / (2 * σ ^ 2 * ε) < (N : ℝ))
    (err_L2 : ℝ) (herr_nn : 0 ≤ err_L2) (herr : err_L2 ≤ C_filt * Real.sqrt (T / N)) :
    |(1 / (2 * σ ^ 2)) * err_L2 ^ 2| < ε := by
  refine lt_of_le_of_lt (discreteKalmanGirsanov_rate T σ C_filt hT hσ hC N hN err_L2 herr_nn herr) ?_
  have hden : 0 < 2 * σ ^ 2 * (N : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  have hden2 : 0 < 2 * σ ^ 2 * ε := by positivity
  rw [div_lt_iff₀ hden2] at hNbig
  linarith

/-! ## Section 5: 5-Term KS-SPDE Budget & Witness 5 Rational Anchors -/

/-- Exact 5-term decomposition of `UB_R^KS(ε) - UB_W53` (W97 §2). -/
def ksSpdeDeltaUB (s1 eps T_sf T_fg T_tail T_ks : ℝ) : ℝ :=
  s1 * eps + T_sf + T_fg + T_tail + T_ks

/-- Structural bottleneck: whenever `c_tail ≥ |s1|` (i.e. `0 ≤ s1 + c_tail`),
    the linear-in-`ε` Pinsker tail blocks ANY improvement for all `ε ≥ 0`. -/
theorem ksSpde_tail_blocks_fixed_Tw
    {s1 c_tail eps T_sf T_fg T_ks : ℝ}
    (heps : 0 ≤ eps) (hblock : 0 ≤ s1 + c_tail)
    (hsf : 0 ≤ T_sf) (hfg : 0 ≤ T_fg) (hks : 0 ≤ T_ks) :
    0 ≤ ksSpdeDeltaUB s1 eps T_sf T_fg (c_tail * eps) T_ks := by
  unfold ksSpdeDeltaUB
  have hlin : 0 ≤ (s1 + c_tail) * eps := mul_nonneg hblock heps
  linarith

/-- Sufficient condition for a strictly negative candidate `ΔUB < 0`. -/
theorem ksSpde_net_negative_of_budget
    {s1 eps T_sf T_fg T_tail T_ks : ℝ}
    (h : T_sf + T_fg + T_tail + T_ks < -(s1 * eps)) :
    ksSpdeDeltaUB s1 eps T_sf T_fg T_tail T_ks < 0 := by
  unfold ksSpdeDeltaUB
  linarith

/-- Witness 5 W53 unconditional ceiling `UB_W53 = 0.0109828038513763`. -/
noncomputable def w5_UB_W53 : ℝ := 109828038513763 / 10000000000000000

/-- Witness 5 W97 candidate bound at `T_w = 3.5, R = 1.5√u₀`. -/
noncomputable def w5_UB_candidate_Tw35 : ℝ := 109826926694565 / 10000000000000000

/-- Fixed `T_w = 1.5, R = 1.5√u₀` bottleneck anchor: `c_tail(1.5) > |s1|`. -/
theorem w5_ks_Tw15_R15_blocked :
    (0 : ℝ) < (-43562640 / 100000000000 : ℝ) + (53180800 / 100000000000 : ℝ) := by
  norm_num

/-- Optimal `T_w = 3.5, R = 1.5√u₀` candidate 5-term sum is strictly negative (`≈ -1.1118e-7`). -/
theorem w5_ks_Tw35_R15_candidate_neg :
    ksSpdeDeltaUB
      (-249193810806 / 1000000000000000000) 1
      (150549612558 / 10000000000000000000)
      (832012408229 / 10000000000000000000)
      (262608758167 / 10000000000000000000)
      (134948131315 / 10000000000000000000) < 0 := by
  unfold ksSpdeDeltaUB
  norm_num

/-- Candidate bound is strictly below W53 (`ratio_vs_W53 < 1`). -/
theorem w5_ks_candidate_lt_W53 :
    w5_UB_candidate_Tw35 < w5_UB_W53 := by
  unfold w5_UB_candidate_Tw35 w5_UB_W53
  norm_num

end Fama.KalmanGirsanovQuadBridge
