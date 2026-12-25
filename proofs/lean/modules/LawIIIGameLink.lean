/-
  LawIIIGameLink.lean

  Law III, Theorem U (equilibrium of one lot): the discrete-time, one-lot,
  symmetric linear Markov equilibrium algebra, derived from the game
  equations rather than assumed.

  Notation (as in the proof of Theorem U):
    n        number of insiders (a real number, `0 < n`)
    s        noise s.d. per auction, `s = σ √Δ`
    Sig      prior variance `Σ_{t-1}` of the gap `w = v - p_{t-1}`
    β        insider intensity, order `x = β w`
    lam      price impact `λ_t`
    r        variance ratio `r_t = Σ_t / Σ_{t-1}`
    b        `b_t = λ_t β_t`
    d        `d_t = r_t + b_t` (gap multiplier left after the rivals' orders)
    α        continuation curvature `α_t = q H_{t+1}`
    A        `A_t = λ_t α_t`
    H, C     value function `H_t w² + C_t`
    q        survival probability per auction

  Contents
    §1  Projection update: `r = 1 - n λ β`, posterior variance `r Σ`,
        impact identity `s² λ² = r (1 - r) Σ`.
    §2  One-shot deviation objective `J`, its exact quadratic expansion,
        the unique optimal linear response, existence of a best response
        forces `A < 1`, and the symmetric fixed point
        `b = (1 - 2A) r = (1 - r)/n`, `A = ((n+1) r - 1)/(2 n r)`.
    §3  Bellman evaluation: `H = β r + α r²`, `λ H = r² (1 - A)`,
        `C = A λ s² + q C'`.
    §4  Recursion `F(r_t) = q B(r_{t+1})` from the game equations, and the
        root equation `(n+1) r - 1 = q r^{3/2} (1 + (n-1) r)` at a
        stationary ratio.  Headline theorems take only primitives
        (projection formulas, optimality of the linear order, Bellman
        evaluation) as hypotheses.
    §5  Profit: per-period aggregate gain `n β r Σ = s √(r (1-r) Σ)`,
        the geometric sum giving `π_n`, and consistency of the value
        function `q (H₁ Σ₀ + C₁) = π_n` at the root.

  No `sorry`, no custom axioms.
-/
import Mathlib

noncomputable section

namespace LawIIIGameLink

open Real

/-! ## §1  Projection update -/

/-- Variance ratio from the projection coefficient:
`r = 1 - n λ β = s² / (n² β² Σ + s²)`. -/
theorem proj_ratio {n β Sig s lam : ℝ} (hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0)
    (hlam : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2)) :
    1 - n * lam * β = s ^ 2 / (n ^ 2 * β ^ 2 * Sig + s ^ 2) := by
  rw [hlam]; field_simp; ring

/-- Posterior variance of the gap after the price update
`p_t = p_{t-1} + λ (n β w + u)`:
`Var(w - λ(nβ w + u)) = (1 - nλβ)² Σ + λ² s² = (1 - nλβ) Σ`. -/
theorem proj_posterior_var {n β Sig s lam : ℝ} (hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0)
    (hlam : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2)) :
    (1 - n * lam * β) ^ 2 * Sig + lam ^ 2 * s ^ 2 = (1 - n * lam * β) * Sig := by
  rw [hlam]; field_simp; ring

/-- Impact identity `s² λ² = r (1 - r) Σ` with `r = 1 - n λ β`. -/
theorem proj_impact {n β Sig s lam : ℝ} (hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0)
    (hlam : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2)) :
    s ^ 2 * lam ^ 2 = (1 - n * lam * β) * (1 - (1 - n * lam * β)) * Sig := by
  rw [hlam]; field_simp; ring

/-- With positive impact and nondegenerate noise the ratio lies in `(0,1)`. -/
theorem proj_ratio_mem {n β Sig s lam : ℝ} (hSig : 0 < Sig) (hs : 0 < s)
    (hlam : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2)) (hpos : 0 < lam) :
    0 < 1 - n * lam * β ∧ 1 - n * lam * β < 1 := by
  have hD : 0 < n ^ 2 * β ^ 2 * Sig + s ^ 2 := by positivity
  have hr := proj_ratio hD.ne' hlam
  have himp := proj_impact hD.ne' hlam
  constructor
  · rw [hr]; positivity
  · -- r (1 - r) Σ = s² λ² > 0 and r > 0 give 1 - r > 0
    have hr0 : 0 < 1 - n * lam * β := by rw [hr]; positivity
    have h1 : 0 < s ^ 2 * lam ^ 2 := by positivity
    rw [himp] at h1
    by_contra hcon
    push Not at hcon
    have h2 : (1 - (1 - n * lam * β)) ≤ 0 := by linarith
    have h3 : (1 - n * lam * β) * (1 - (1 - n * lam * β)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0.le h2
    have h4 : (1 - n * lam * β) * (1 - (1 - n * lam * β)) * Sig ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3 hSig.le
    linarith

/-! ## §2  One-shot deviation and the optimal linear response -/

/-- Expected payoff of the current order `y` at gap `w`, followed by the
profile:  `y (d w - λ y) + α [(d w - λ y)² + λ² s²] + c`, with `c = q C_{t+1}`. -/
def J (lam α d s c w y : ℝ) : ℝ :=
  y * (d * w - lam * y) + α * ((d * w - lam * y) ^ 2 + lam ^ 2 * s ^ 2) + c

/-- The candidate optimal order `y* = d w (1 - 2A) / (2 λ (1 - A))`, `A = λ α`. -/
def yStar (lam α d w : ℝ) : ℝ :=
  d * w * (1 - 2 * (lam * α)) / (2 * lam * (1 - lam * α))

/-- Exact second-order expansion of `J` around any order `y₀`. -/
theorem J_expand (lam α d s c w y₀ t : ℝ) :
    J lam α d s c w (y₀ + t) - J lam α d s c w y₀
      = t * (d * w * (1 - 2 * (lam * α)) - 2 * lam * (1 - lam * α) * y₀)
        - lam * (1 - lam * α) * t ^ 2 := by
  unfold J; ring

/-- Completing the square: `J y = J y* - λ (1 - A) (y - y*)²`. -/
theorem J_eq_sub_sq {lam α : ℝ} (d s c w y : ℝ) (hlam : lam ≠ 0) (hA : lam * α ≠ 1) :
    J lam α d s c w y
      = J lam α d s c w (yStar lam α d w)
        - lam * (1 - lam * α) * (y - yStar lam α d w) ^ 2 := by
  have h1 : (1 - lam * α) ≠ 0 := fun h => hA (by linarith)
  have hfoc : 2 * lam * (1 - lam * α) * yStar lam α d w
      = d * w * (1 - 2 * (lam * α)) := by
    unfold yStar; field_simp
  have h := J_expand lam α d s c w (yStar lam α d w) (y - yStar lam α d w)
  rw [show yStar lam α d w + (y - yStar lam α d w) = y by ring, hfoc] at h
  linarith

/-- `y*` is optimal when `λ > 0` and `A = λ α < 1`. -/
theorem J_le_yStar {lam α : ℝ} (d s c w y : ℝ) (hlam : 0 < lam) (hA : lam * α < 1) :
    J lam α d s c w y ≤ J lam α d s c w (yStar lam α d w) := by
  rw [J_eq_sub_sq d s c w y hlam.ne' hA.ne]
  have : 0 ≤ lam * (1 - lam * α) * (y - yStar lam α d w) ^ 2 := by
    have : 0 < 1 - lam * α := by linarith
    positivity
  linarith

/-- The optimal order is unique. -/
theorem best_response_unique {lam α d s c w y₀ : ℝ} (hlam : 0 < lam) (hA : lam * α < 1)
    (hopt : ∀ y, J lam α d s c w y ≤ J lam α d s c w y₀) :
    y₀ = yStar lam α d w := by
  have h := hopt (yStar lam α d w)
  rw [J_eq_sub_sq d s c w y₀ hlam.ne' hA.ne] at h
  have hpos : 0 < lam * (1 - lam * α) := mul_pos hlam (by linarith)
  have hsq : (y₀ - yStar lam α d w) ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hpos hc
    linarith
  have : y₀ - yStar lam α d w = 0 := by
    have := sq_nonneg (y₀ - yStar lam α d w)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hsq this)
  linarith

/-- Finiteness: if a best response exists at a gap with `d w ≠ 0`, then
`A = λ α < 1`.  (At `A = 1` the objective is linear with nonzero slope, and
for `A > 1` it is strictly convex.) -/
theorem A_lt_one_of_best_response {lam α d s c w y₀ : ℝ} (hlam : 0 < lam) (hdw : d * w ≠ 0)
    (hopt : ∀ y, J lam α d s c w y ≤ J lam α d s c w y₀) :
    lam * α < 1 := by
  by_contra hcon
  push Not at hcon
  have hp := J_expand lam α d s c w y₀ 1
  have hm := J_expand lam α d s c w y₀ (-1)
  have h1 := hopt (y₀ + 1)
  have h2 := hopt (y₀ + -1)
  have hk : lam * (1 - lam * α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith)
  -- adding the two deviations: -2 λ (1 - A) ≤ 0, hence λ (1 - A) = 0
  have hk0 : lam * (1 - lam * α) = 0 := by linarith
  have hA1 : lam * α = 1 := by
    rcases mul_eq_zero.mp hk0 with h | h
    · exact absurd h hlam.ne'
    · linarith
  -- then the slope must vanish too
  rw [hA1] at hp hm
  apply hdw
  linarith

/-- Symmetric fixed point of the optimal linear response.
If the equilibrium order `β w` is the optimal order (`β = y*` at `w = 1`)
and `d = r + λ β`, then `b = λ β = (1 - 2A) r`. -/
theorem symmetric_response {lam α β r : ℝ} (hlam : 0 < lam) (hA : lam * α < 1)
    (hβ : β = yStar lam α (r + lam * β) 1) :
    lam * β = (1 - 2 * (lam * α)) * r := by
  have h1 : (1 - lam * α) ≠ 0 := by intro h; linarith
  unfold yStar at hβ
  rw [eq_div_iff (by positivity)] at hβ
  linarith

/-- Market clearing of the ratio: `r = 1 - n b` gives `b = (1 - r)/n`. -/
theorem b_eq_of_ratio {n b r : ℝ} (hn : n ≠ 0) (hr : r = 1 - n * b) :
    b = (1 - r) / n := by
  rw [hr]; field_simp; ring

/-- The equilibrium curvature `A(r) = ((n+1) r - 1) / (2 n r)`. -/
def Acurv (n r : ℝ) : ℝ := ((n + 1) * r - 1) / (2 * n * r)

/-- `(1 - 2A) r = (1 - r)/n` pins down `A = A(r)`. -/
theorem A_eq_Acurv {n r A : ℝ} (hn : n ≠ 0) (hr : r ≠ 0)
    (h : (1 - 2 * A) * r = (1 - r) / n) : A = Acurv n r := by
  unfold Acurv
  rw [eq_div_iff (by positivity)] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- Conversely `A(r)` solves the response equation. -/
theorem Acurv_response {n r : ℝ} (hn : n ≠ 0) (hr : r ≠ 0) :
    (1 - 2 * Acurv n r) * r = (1 - r) / n := by
  unfold Acurv; field_simp; ring

/-- `1 - A(r) = (1 + (n-1) r) / (2 n r)`. -/
theorem one_sub_Acurv {n r : ℝ} (hn : n ≠ 0) (hr : r ≠ 0) :
    1 - Acurv n r = (1 + (n - 1) * r) / (2 * n * r) := by
  unfold Acurv; field_simp; ring

/-- `A(r) < 1/2` for `0 < r < 1`. -/
theorem Acurv_lt_half {n r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    Acurv n r < 1 / 2 := by
  unfold Acurv
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- `0 < A(r)` exactly when `r > 1/(n+1)`. -/
theorem Acurv_pos_iff {n r : ℝ} (hn : 0 < n) (hr0 : 0 < r) :
    0 < Acurv n r ↔ 1 / (n + 1) < r := by
  unfold Acurv
  rw [div_pos_iff_of_pos_right (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Optimal linear response in one statement:
from optimality of the order `β` at gap `w = 1` against the profile, with
`d = r + λβ` and `r = 1 - nλβ`:
`A < 1`, `b = (1 - 2A) r = (1 - r)/n`, `A = A(r)`. -/
theorem optimal_linear_response {n lam α β r s c : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r = 1 - n * (lam * β)) (hb : 0 < lam * β)
    (hopt : ∀ y, J lam α (r + lam * β) s c 1 y ≤ J lam α (r + lam * β) s c 1 β) :
    lam * α < 1 ∧ lam * β = (1 - 2 * (lam * α)) * r ∧ lam * β = (1 - r) / n
      ∧ lam * α = Acurv n r := by
  have hd : (r + lam * β) * 1 ≠ 0 := by
    have : 0 < r + lam * β := by linarith
    simpa using this.ne'
  have hA := A_lt_one_of_best_response hlam hd hopt
  have hβ := best_response_unique hlam hA hopt
  have h1 := symmetric_response hlam hA hβ
  have h2 := b_eq_of_ratio hn.ne' hr
  exact ⟨hA, h1, h2, A_eq_Acurv hn.ne' hr0.ne' (h1 ▸ h2)⟩

/-! ## §3  Bellman evaluation -/

/-- On the equilibrium path (`y = β w`, `d = r + λ β`) the objective is
`(β r + α r²) w² + α λ² s² + c`. -/
theorem J_on_path (lam α β r s c w : ℝ) :
    J lam α (r + lam * β) s c w (β * w)
      = (β * r + α * r ^ 2) * w ^ 2 + (lam * α) * lam * s ^ 2 + c := by
  unfold J; ring

/-- Continuation curvature: `H = β r + α r²` and `b = (1 - 2A) r` give
`λ H = r² (1 - A)`. -/
theorem lam_H {lam α β r H : ℝ}
    (hH : H = β * r + α * r ^ 2) (hb : lam * β = (1 - 2 * (lam * α)) * r) :
    lam * H = r ^ 2 * (1 - lam * α) := by
  rw [hH]
  have : lam * (β * r + α * r ^ 2) = (lam * β) * r + (lam * α) * r ^ 2 := by ring
  rw [this, hb]; ring

/-- Bellman equation for the value `H w² + C`: matching coefficients of the
on-path objective gives `H = β r + α r²` and `C = A λ s² + q C'`. -/
theorem bellman_coefficients {lam α β r s q H C C' : ℝ}
    (hV : ∀ w, H * w ^ 2 + C = J lam α (r + lam * β) s (q * C') w (β * w)) :
    H = β * r + α * r ^ 2 ∧ C = (lam * α) * lam * s ^ 2 + q * C' := by
  have h0 := hV 0
  have h1 := hV 1
  rw [J_on_path] at h0 h1
  constructor <;> nlinarith

/-! ## §4  The recursion `F(r_t) = q B(r_{t+1})` and the root equation -/

/-- `F(r) = A(r) / √(1 - r)`. -/
def F (n r : ℝ) : ℝ := Acurv n r / √(1 - r)

/-- `B(r) = √r (1 + (n-1) r) / (2 n √(1 - r))`. -/
def B (n r : ℝ) : ℝ := √r * (1 + (n - 1) * r) / (2 * n * √(1 - r))

/-- Positive solution of `s² λ² = X`: `λ = √X / s`. -/
theorem lam_eq_sqrt {s lam X : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (h : s ^ 2 * lam ^ 2 = X) : lam = √X / s := by
  have : √X = s * lam := by
    rw [← h, ← mul_pow]
    exact Real.sqrt_sq (by positivity)
  rw [this]; field_simp

/-- Algebraic core of the elimination, with the square roots named
(`a = √r`, `c = √(1-r)`, `a' = √r'`, `c' = √(1-r')`, `g = √Σ`). -/
theorem recursion_aux {n q r a c a' c' g s lam lam' H' : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (ha' : 0 < a') (hc' : 0 < c') (hg : 0 < g)
    (hs : 0 < s) (hlam' : 0 < lam')
    (e1 : lam = a * c * g / s) (e2 : lam' = a' * c' * (a * g) / s)
    (hA : lam * (q * H') = Acurv n r)
    (hH' : lam' * H' = (a' ^ 2) ^ 2 * (1 - Acurv n (a' ^ 2))) :
    Acurv n r / c = q * (a' * (1 + (n - 1) * a' ^ 2) / (2 * n * c')) := by
  have hHval : H' = (a' ^ 2) ^ 2 * (1 - Acurv n (a' ^ 2)) / lam' := by
    rw [eq_div_iff hlam'.ne']; linarith
  rw [← hA, hHval, one_sub_Acurv hn.ne' (by positivity), e1, e2]
  field_simp

/-- **Elimination of impacts.**  Two consecutive auctions with ratios `r`, `r'`,
impacts obeying the impact identity (with `Σ_t = r Σ_{t-1}`), curvature link
`A_t = λ_t q H_{t+1}` and `λ_{t+1} H_{t+1} = r'² (1 - A_{t+1})`:
`F(r) = q B(r')`. -/
theorem recursion_F_B {n q r r' Sig s lam lam' H' : ℝ}
    (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) (hr0' : 0 < r') (hr1' : r' < 1)
    (hSig : 0 < Sig) (hs : 0 < s) (hlam : 0 < lam) (hlam' : 0 < lam')
    (himp : s ^ 2 * lam ^ 2 = r * (1 - r) * Sig)
    (himp' : s ^ 2 * lam' ^ 2 = r' * (1 - r') * (r * Sig))
    (hA : lam * (q * H') = Acurv n r)
    (hH' : lam' * H' = r' ^ 2 * (1 - Acurv n r')) :
    F n r = q * B n r' := by
  have e1 := lam_eq_sqrt hs hlam himp
  have e2 := lam_eq_sqrt hs hlam' himp'
  have hc : (0 : ℝ) ≤ 1 - r := by linarith
  have hc' : (0 : ℝ) ≤ 1 - r' := by linarith
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hr0.le] at e1
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hr0'.le, Real.sqrt_mul hr0.le] at e2
  have ha : 0 < √r := Real.sqrt_pos.mpr hr0
  have hcp : 0 < √(1 - r) := Real.sqrt_pos.mpr (by linarith)
  have ha' : 0 < √r' := Real.sqrt_pos.mpr hr0'
  have hcp' : 0 < √(1 - r') := Real.sqrt_pos.mpr (by linarith)
  have hg : 0 < √Sig := Real.sqrt_pos.mpr hSig
  have hsq' : √r' ^ 2 = r' := Real.sq_sqrt hr0'.le
  have hH2 : lam' * H' = (√r' ^ 2) ^ 2 * (1 - Acurv n (√r' ^ 2)) := by
    rw [hsq']; exact hH'
  have h := recursion_aux hn ha hcp ha' hcp' hg hs hlam' e1 e2 hA hH2
  rw [hsq'] at h
  unfold F B
  exact h

/-- `r^{3/2} = r √r` for `r ≥ 0`. -/
theorem rpow_three_halves {r : ℝ} (hr : 0 ≤ r) : r ^ ((3 : ℝ) / 2) = r * √r := by
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num)]; simp
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add h, Real.rpow_one]

/-- **Root equation from the stationary recursion.**
`F(r) = q B(r)` is equivalent to `(n+1) r - 1 = q r √r (1 + (n-1) r)`. -/
theorem root_of_stationary {n q r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    F n r = q * B n r ↔ (n + 1) * r - 1 = q * (r * √r) * (1 + (n - 1) * r) := by
  have ha : 0 < √r := Real.sqrt_pos.mpr hr0
  have hcp : 0 < √(1 - r) := Real.sqrt_pos.mpr (by linarith)
  unfold F B Acurv
  rw [div_div, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h2 : ((n + 1) * r - 1 - q * (r * √r) * (1 + (n - 1) * r)) * (2 * n * √(1 - r)) = 0 := by
      linarith
    have h3 : (2 * n * √(1 - r)) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h2).resolve_right h3
    linarith
  · intro h
    have : ((n + 1) * r - 1) * (2 * n * √(1 - r))
        = q * (r * √r) * (1 + (n - 1) * r) * (2 * n * √(1 - r)) := by rw [h]
    linarith

/-- The same in `rpow` form: `(n+1) r - 1 = q r^{3/2} (1 + (n-1) r)`. -/
theorem root_of_stationary_rpow {n q r : ℝ} (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    F n r = q * B n r ↔ (n + 1) * r - 1 = q * r ^ ((3 : ℝ) / 2) * (1 + (n - 1) * r) := by
  rw [rpow_three_halves hr0.le]
  exact root_of_stationary hn hr0 hr1

/-- **Headline (two consecutive auctions, primitives only).**

Hypotheses are the game equations of Theorem U at auctions `t` and `t+1`:
* projection: `λ = nβΣ/(n²β²Σ + s²)`, `λ' = nβ'Σ'/(n²β'²Σ' + s²)`, with
  `r = 1 - nλβ`, `Σ' = rΣ`, `r' = 1 - nλ'β'`;
* positive impacts;
* optimality: the linear order `β` (resp. `β'`) maximizes the one-shot
  deviation objective at gap `w = 1`, with continuation curvature
  `α = q H'` (resp. an arbitrary `α'`);
* Bellman evaluation at `t+1`: `H' = β' r' + α' r'²`.

Conclusion: `b = (1 - 2A) r = (1 - r)/n`, `A = A(r)`, `λ' H' = r'²(1 - A')`
and the recursion `F(r) = q B(r')`. -/
theorem game_recursion {n q s Sig β β' lam lam' α' H' c c' r r' : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hSig : 0 < Sig)
    (hlamdef : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2))
    (hr : r = 1 - n * lam * β)
    (hlamdef' : lam' = n * β' * (r * Sig) / (n ^ 2 * β' ^ 2 * (r * Sig) + s ^ 2))
    (hr' : r' = 1 - n * lam' * β')
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (hopt : ∀ y, J lam (q * H') (r + lam * β) s c 1 y
        ≤ J lam (q * H') (r + lam * β) s c 1 β)
    (hopt' : ∀ y, J lam' α' (r' + lam' * β') s c' 1 y
        ≤ J lam' α' (r' + lam' * β') s c' 1 β')
    (hH' : H' = β' * r' + α' * r' ^ 2) :
    (0 < r ∧ r < 1) ∧ (0 < r' ∧ r' < 1)
      ∧ lam * β = (1 - 2 * Acurv n r) * r ∧ lam * β = (1 - r) / n
      ∧ lam * (q * H') = Acurv n r
      ∧ lam' * H' = r' ^ 2 * (1 - Acurv n r')
      ∧ F n r = q * B n r' := by
  -- ratios in (0,1)
  have hrm := proj_ratio_mem hSig hs hlamdef hlam
  rw [← hr] at hrm
  obtain ⟨hr0, hr1⟩ := hrm
  have hSig' : 0 < r * Sig := mul_pos hr0 hSig
  have hrm' := proj_ratio_mem hSig' hs hlamdef' hlam'
  rw [← hr'] at hrm'
  obtain ⟨hr0', hr1'⟩ := hrm'
  -- impact identities
  have hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0 := by positivity
  have hD' : n ^ 2 * β' ^ 2 * (r * Sig) + s ^ 2 ≠ 0 := by positivity
  have himp := proj_impact hD hlamdef
  rw [← hr] at himp
  have himp' := proj_impact hD' hlamdef'
  rw [← hr'] at himp'
  -- optimal responses
  have hrb : r = 1 - n * (lam * β) := by rw [hr]; ring
  have hrb' : r' = 1 - n * (lam' * β') := by rw [hr']; ring
  have hb : 0 < lam * β := by
    have : 0 < n * (lam * β) := by linarith
    nlinarith
  have hb' : 0 < lam' * β' := by
    have : 0 < n * (lam' * β') := by linarith
    nlinarith
  obtain ⟨-, h1, h2, h3⟩ := optimal_linear_response hn hlam hr0 hrb hb hopt
  obtain ⟨-, h1', -, h3'⟩ := optimal_linear_response hn hlam' hr0' hrb' hb' hopt'
  have hLH := lam_H hH' h1'
  rw [h3'] at hLH
  rw [h3] at h1
  exact ⟨⟨hr0, hr1⟩, ⟨hr0', hr1'⟩, h1, h2, h3, hLH,
    recursion_F_B hn hr0 hr1 hr0' hr1' hSig hs hlam hlam' himp himp' h3 hLH⟩

/-- **Headline (stationary ratio ⇒ root equation), primitives only.**
In the setting of `game_recursion`, if the variance ratio is the same at two
consecutive auctions, it solves
`(n+1) r - 1 = q r^{3/2} (1 + (n-1) r)`. -/
theorem game_root_equation {n q s Sig β β' lam lam' α' H' c c' r : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hSig : 0 < Sig)
    (hlamdef : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2))
    (hr : r = 1 - n * lam * β)
    (hlamdef' : lam' = n * β' * (r * Sig) / (n ^ 2 * β' ^ 2 * (r * Sig) + s ^ 2))
    (hr' : r = 1 - n * lam' * β')
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (hopt : ∀ y, J lam (q * H') (r + lam * β) s c 1 y
        ≤ J lam (q * H') (r + lam * β) s c 1 β)
    (hopt' : ∀ y, J lam' α' (r + lam' * β') s c' 1 y
        ≤ J lam' α' (r + lam' * β') s c' 1 β')
    (hH' : H' = β' * r + α' * r ^ 2) :
    (n + 1) * r - 1 = q * r ^ ((3 : ℝ) / 2) * (1 + (n - 1) * r) := by
  obtain ⟨⟨hr0, hr1⟩, -, -, -, -, -, hFB⟩ :=
    game_recursion hn hs hSig hlamdef hr hlamdef' hr' hlam hlam' hopt hopt' hH'
  exact (root_of_stationary_rpow hn hr0 hr1).mp hFB

/-! ## §5  Profit -/

/-- `Θ(r,q) = q √(r (1 - r)) / (1 - q √r)`. -/
def Theta (r q : ℝ) : ℝ := q * √(r * (1 - r)) / (1 - q * √r)

/-- Per-insider profit `π_n = s √Σ₀ Θ(r,q) / n`, with `s = σ √Δ`. -/
def piN (n s Sig0 r q : ℝ) : ℝ := s * √Sig0 * Theta r q / n

/-- Aggregate expected gain at one auction:
`n β r Σ = s √(r (1 - r) Σ)`. -/
theorem aggregate_gain {n β lam r Sig s : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (hr : r = 1 - n * lam * β) (himp : s ^ 2 * lam ^ 2 = r * (1 - r) * Sig) :
    n * β * r * Sig = s * √(r * (1 - r) * Sig) := by
  have e := lam_eq_sqrt hs hlam himp
  have hX : 0 ≤ r * (1 - r) * Sig := by rw [← himp]; positivity
  have hsq : √(r * (1 - r) * Sig) ^ 2 = r * (1 - r) * Sig := Real.sq_sqrt hX
  have hroot : √(r * (1 - r) * Sig) = s * lam := by rw [e]; field_simp
  rw [hroot]
  have h1 : n * lam * β = 1 - r := by linarith
  -- multiply by λ > 0
  have : lam * (n * β * r * Sig) = lam * (s * (s * lam)) := by
    calc lam * (n * β * r * Sig) = (n * lam * β) * r * Sig := by ring
      _ = r * (1 - r) * Sig := by rw [h1]; ring
      _ = s ^ 2 * lam ^ 2 := himp.symm
      _ = lam * (s * (s * lam)) := by ring
  exact mul_left_cancel₀ hlam.ne' this

/-- `√(r^t) = (√r)^t`. -/
theorem sqrt_pow_nat {r : ℝ} (hr : 0 ≤ r) (t : ℕ) : √(r ^ t) = √r ^ t := by
  have : r ^ t = (√r ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr]
  rw [this, Real.sqrt_sq (by positivity)]

/-- **Geometric profit sum.**  With `Σ_t = Σ₀ r^t`, the gain of each of the `n`
insiders at auction `t+1` (reached with probability `q^{t+1}`) is
`s √(r (1 - r) Σ_t) / n`; the series sums to `π_n`. -/
theorem profit_hasSum {n s Sig0 r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hSig : 0 ≤ Sig0) :
    HasSum (fun t : ℕ => q ^ (t + 1) * (s * √(r * (1 - r) * (Sig0 * r ^ t))) / n)
      (piN n s Sig0 r q) := by
  have hρ0 : 0 ≤ √r := Real.sqrt_nonneg r
  have hρ1 : √r ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hx0 : 0 ≤ q * √r := mul_nonneg hq0 hρ0
  have hx1 : q * √r < 1 := by nlinarith
  have hgeo := hasSum_geometric_of_lt_one hx0 hx1
  have h := hgeo.mul_left (q * (s * (√(r * (1 - r)) * √Sig0)) / n)
  have hne : (1 - q * √r) ≠ 0 := by linarith
  convert h using 1
  · funext t
    have hrr : 0 ≤ r * (1 - r) := mul_nonneg hr0 (by linarith)
    rw [Real.sqrt_mul hrr, Real.sqrt_mul hSig, sqrt_pow_nat hr0, mul_pow]
    ring
  · unfold piN Theta
    field_simp

/-- The profit series as a `tsum`. -/
theorem profit_tsum {n s Sig0 r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hSig : 0 ≤ Sig0) :
    ∑' t : ℕ, q ^ (t + 1) * (s * √(r * (1 - r) * (Sig0 * r ^ t))) / n
      = piN n s Sig0 r q :=
  (profit_hasSum hr0 hr1 hq0 hq1 hSig).tsum_eq

/-- At the root, `A = q r^{3/2} (1 - A)` (written with `r √r`). -/
theorem Acurv_at_root {n q r : ℝ} (hn : 0 < n) (hr0 : 0 < r)
    (hroot : (n + 1) * r - 1 = q * (r * √r) * (1 + (n - 1) * r)) :
    Acurv n r = q * (r * √r) * (1 - Acurv n r) := by
  rw [one_sub_Acurv hn.ne' hr0.ne']
  unfold Acurv
  rw [hroot]; field_simp

/-- Algebraic core of the value-function consistency, with the square roots
named (`ρ = √r`, `c = √(1-r)`, `g = √Σ₀`). -/
theorem value_aux {n q ρ c g s lam H C A D : ℝ}
    (hn : 0 < n) (hρ : 0 < ρ) (hc : 0 < c) (hg : 0 < g) (hs : 0 < s) (hlam : 0 < lam)
    (hne : D ≠ 0)
    (e : lam = ρ * c * g / s)
    (hH : lam * H = (ρ ^ 2) ^ 2 * (1 - A))
    (hC : C = A * lam * s ^ 2 / D)
    (key : ρ ^ 2 * (1 - A) * D + A * c ^ 2 = c ^ 2 / n) :
    q * (H * g ^ 2 + C) = s * g * (q * (ρ * c) / D) / n := by
  have hHval : H = (ρ ^ 2) ^ 2 * (1 - A) / lam := by
    rw [eq_div_iff hlam.ne']; linarith
  have hmain : H * g ^ 2 + C
      = s * g * ρ / (c * D) * (ρ ^ 2 * (1 - A) * D + A * c ^ 2) := by
    rw [hHval, hC, e]
    field_simp
  rw [hmain, key]
  field_simp

/-- **Value-function consistency.**  At the stationary root, with the first
impact `λ₁ = √(r (1-r) Σ₀)/s`, curvature `λ₁ H₁ = r² (1 - A)` and constant
`C₁ = A λ₁ s² / (1 - q √r)` (the solution of `C_t = A λ_t s² + q C_{t+1}` with
`λ_{t+1} = √r λ_t`), the ex-ante value of one insider equals the profit sum:
`q (H₁ Σ₀ + C₁) = π_n`. -/
theorem value_eq_piN {n q r s Sig0 lam H C : ℝ}
    (hn : 0 < n) (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : 0 < s) (hSig : 0 < Sig0) (hlam : 0 < lam)
    (himp : s ^ 2 * lam ^ 2 = r * (1 - r) * Sig0)
    (hroot : (n + 1) * r - 1 = q * (r * √r) * (1 + (n - 1) * r))
    (hH : lam * H = r ^ 2 * (1 - Acurv n r))
    (hC : C = Acurv n r * lam * s ^ 2 / (1 - q * √r)) :
    q * (H * Sig0 + C) = piN n s Sig0 r q := by
  have ha : 0 < √r := Real.sqrt_pos.mpr hr0
  have ha1 : √r < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt hr0.le hr1
  have hcp : 0 < √(1 - r) := Real.sqrt_pos.mpr (by linarith)
  have hg : 0 < √Sig0 := Real.sqrt_pos.mpr hSig
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hcsq : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hgsq : √Sig0 ^ 2 = Sig0 := Real.sq_sqrt hSig.le
  have hne : (1 - q * √r) ≠ 0 := by nlinarith
  have e := lam_eq_sqrt hs hlam himp
  rw [Real.sqrt_mul (by nlinarith), Real.sqrt_mul hr0.le] at e
  have kA := Acurv_at_root hn hr0 hroot
  have kb := Acurv_response (n := n) (r := r) hn.ne' hr0.ne'
  -- the scalar identity behind the claim
  have key : r * (1 - Acurv n r) * (1 - q * √r) + Acurv n r * (1 - r) = (1 - r) / n := by
    rw [← kb]; linear_combination kA
  have hH2 : lam * H = (√r ^ 2) ^ 2 * (1 - Acurv n r) := by rw [hsq]; exact hH
  have key2 : √r ^ 2 * (1 - Acurv n r) * (1 - q * √r) + Acurv n r * √(1 - r) ^ 2
      = √(1 - r) ^ 2 / n := by rw [hsq, hcsq]; exact key
  have h := value_aux (q := q) hn ha hcp hg hs hlam hne e hH2 hC key2
  rw [hgsq] at h
  unfold piN Theta
  rw [Real.sqrt_mul hr0.le]
  exact h

end LawIIIGameLink

end

#print axioms LawIIIGameLink.game_recursion
#print axioms LawIIIGameLink.game_root_equation
#print axioms LawIIIGameLink.optimal_linear_response
#print axioms LawIIIGameLink.bellman_coefficients
#print axioms LawIIIGameLink.profit_tsum
#print axioms LawIIIGameLink.value_eq_piN
#print axioms LawIIIGameLink.aggregate_gain
#print axioms LawIIIGameLink.proj_posterior_var
