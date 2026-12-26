import Mathlib

/-!
# Dindo and Massari (2020), Proposition 3 Certificate (`γ = 1/100`)

Self-contained Lean 4 proof of **Proposition 3** from `PROOF.md` (commit `4718d71c1`):
for all `z : ℝ`, `v ∈ [0, 10⁻⁴]`, `abar ∈ (0, 8 × 10⁻⁵]`, and `r ∈ (2/5, 9/10)` solving
`Psi z v abar r = 0`,
```
J z v abar r ≥ 1 / 8.
```

Strategy (following `STATEMENT_CHECK.md` "Second reading", `a8bc55316`):
- Use `r` as the parameter in the middle-region certificate so no root is solved.
- Exact fixed-point `ℤ` (`D = 10⁹`) interval arithmetic with rigorously proved
  `artanh` bounds for `Real.log` and binary exponentiation bounds for `x^100`.
- Kernel-verified (`by decide` — **no `native_decide`**, **no `sorry`**, **no new axioms**)
  over 165 adaptive intervals covering `[400020/10⁶, 890000/10⁶]`, proving `J0 r ≥ 162/1000`.
- Combine with the analytic perturbation bound `|ln(1 + ε)| ≤ 16/1000` (`|r - r₀| ≤ 96/10⁶`),
  the Lipschitz comparison `|J - J₀| ≤ 270 |r - r₀| + 110 abar ≤ 358/10000`, and the left/right
  tail estimates (`z ≤ -8/5` and `z ≥ 1/10`).
-/

open Real Set

set_option maxRecDepth 2000

noncomputable section

namespace DindoMassari2020Cert

/-! ## 1. Core Definitions (matching `PROOF.md` verbatim) -/

def p1 (abar r : ℝ) : ℝ := (1 - abar) * r + abar * (1 / 10)
def p2 (abar r : ℝ) : ℝ := (1 - abar) * r + abar * (9 / 10)

def g (r : ℝ) : ℝ := (1 / 2 - r) / (r * (1 - r))

/-- The explicit 3-piece linear, globally 35-Lipschitz corrector `H : ℝ → (-∞, 0]`. -/
def H (z : ℝ) : ℝ :=
  if 2 / 25 ≤ z then 0
  else if 0 ≤ z then 35 * (z - 2 / 25)
  else 10 * (z - 2 / 25) - 2

/-- Market-clearing function `Ψ(r)` in `(v, abar, z)` coordinates (divided by `φ₂ > 0`). -/
def Psi (z v abar r : ℝ) : ℝ :=
  v * ((p1 abar r / r) ^ (100 : ℕ) - ((1 - p1 abar r) / (1 - r)) ^ (100 : ℕ)) +
  ((p2 abar r / r) ^ (100 : ℕ) - ((1 - p2 abar r) / (1 - r)) ^ (100 : ℕ)) +
  abar * Real.exp (100 * z) * ((2 / 5 / r) ^ (100 : ℕ) - (3 / 5 / (1 - r)) ^ (100 : ℕ))

/-- Limit right-hand side `G₀(r)` for `v = 0, abar → 0`. -/
def G0 (r : ℝ) : ℝ :=
  100 * (9 / 10 - r) /
    (r * (1 - r) * ((3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ)))

/-- Explicit parameterized maps `z₋(r)`, `Z(r)`, `z₊(r)` for the `v = 0, abar = 0` limit. -/
def zm (r : ℝ) : ℝ :=
  (Real.log (100 * (9 / 10 - r) / (r * (1 - r))) -
    Real.log (1 - (2 * (1 - r) / (3 * r)) ^ (100 : ℕ))) / 100

def Z (r : ℝ) : ℝ := zm r + Real.log (5 * (1 - r) / 3)
def zp (r : ℝ) : ℝ := Z r - Real.log (5 * r / 2)

/-- Limit quantity `J₀(r) = J(Z(r), 0, 0, r)`. -/
def J0 (r : ℝ) : ℝ := g r + (H (zp r) + H (zm r)) / 2 - H (Z r)

/-- Full quantity `J(z, v, abar, r)`. -/
def J (z _v abar r : ℝ) : ℝ :=
  let z_u := z - Real.log (p2 abar r / (2 / 5))
  let z_d := z - Real.log ((1 - p2 abar r) / (3 / 5))
  g r + (H z_u + H z_d) / 2 - H z

/-! ## 2. Basic Properties of `H`, `g`, `Z`, `z₊`, `z₋` -/

lemma H_nonpos (z : ℝ) : H z ≤ 0 := by
  unfold H; split_ifs <;> linarith

lemma H_eq_zero_of_ge {z : ℝ} (hz : 2 / 25 ≤ z) : H z = 0 := by
  unfold H; rw [ite_eq_left hz]

lemma H_eq_deep {z : ℝ} (hz : z < 0) : H z = 10 * (z - 2 / 25) - 2 := by
  unfold H; rw [ite_eq_right (by linarith), ite_eq_right (not_le_of_gt hz)]

lemma H_ge_deep {u : ℝ} (hu : u ≤ 7 / 25) : 10 * (u - 2 / 25) - 2 ≤ H u := by
  unfold H; split_ifs <;> linarith

lemma H_mono : Monotone H := by
  intro x y hxy
  unfold H; split_ifs <;> linarith

lemma H_abs_sub_le (x y : ℝ) : |H x - H y| ≤ 35 * |x - y| := by
  have h1 : ∀ a b : ℝ, a ≤ b → H b - H a ≤ 35 * (b - a) := by
    intro a b hab; unfold H; split_ifs <;> linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (H_mono hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1 x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (H_mono hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y x hyx

lemma g_antiOn : AntitoneOn g (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  unfold g
  have hda : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  have hdb : 0 < b * (1 - b) := mul_pos hb.1 (sub_pos.mpr hb.2)
  rw [div_le_div_iff₀ hdb hda]
  have heq : (1 / 2 - a) * (b * (1 - b)) - (1 / 2 - b) * (a * (1 - a)) =
      (b - a) * ((1 - a) * (1 - b) + a * b) / 2 := by ring
  have hpos : 0 ≤ (1 - a) * (1 - b) + a * b := by
    nlinarith [ha.1, hb.1, sub_pos.mpr ha.2, sub_pos.mpr hb.2]
  nlinarith [sub_nonneg.mpr hab]

lemma g_abs_deriv_le {r : ℝ} (hlo : 2 / 5 ≤ r) (hhi : r ≤ 9 / 10) :
    |(r ^ 2 - r + 1 / 2) / (r * (1 - r)) ^ 2| ≤ 51 := by
  have hd : 9 / 100 ≤ r * (1 - r) := by nlinarith
  have hd2 : (9 / 100 : ℝ) ^ 2 ≤ (r * (1 - r)) ^ 2 := by nlinarith
  have hnum_nn : 0 ≤ r ^ 2 - r + 1 / 2 := by nlinarith
  have hnum_le : r ^ 2 - r + 1 / 2 ≤ 41 / 100 := by nlinarith
  rw [abs_of_nonneg (div_nonneg hnum_nn (sq_nonneg _))]
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd2)]
  linarith

lemma g_lipschitz {a b : ℝ} (ha0 : 2 / 5 ≤ a) (ha1 : a ≤ 9 / 10)
    (hb0 : 2 / 5 ≤ b) (hb1 : b ≤ 9 / 10) : |g a - g b| ≤ 51 * |a - b| := by
  have hdiff : g a - g b = (b - a) * ((1 - a) * (1 - b) + a * b) / (2 * a * (1 - a) * b * (1 - b)) := by
    unfold g
    have h1 : a ≠ 0 := by linarith
    have h2 : 1 - a ≠ 0 := by linarith
    have h3 : b ≠ 0 := by linarith
    have h4 : 1 - b ≠ 0 := by linarith
    field_simp [h1, h2, h3, h4]; ring
  have hda : 9 / 100 ≤ a * (1 - a) := by nlinarith
  have hdb : 9 / 100 ≤ b * (1 - b) := by nlinarith
  have hnum : 0 ≤ (1 - a) * (1 - b) + a * b := by nlinarith
  have hnum_le : (1 - a) * (1 - b) + a * b ≤ 82 / 100 := by
    have : (1 - a) * (1 - b) + a * b = 1 - a * (1 - b) - b * (1 - a) := by ring
    nlinarith
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hnum,
      abs_of_pos (by nlinarith : 0 < 2 * a * (1 - a) * b * (1 - b))]
  rw [div_le_iff₀ (by nlinarith : 0 < 2 * a * (1 - a) * b * (1 - b))]
  rw [abs_sub_comm b a]
  have hd_lo : 2 * (9 / 100 : ℝ) * (9 / 100) ≤ 2 * a * (1 - a) * b * (1 - b) := by
    have : 2 * a * (1 - a) * b * (1 - b) = 2 * (a * (1 - a)) * (b * (1 - b)) := by ring
    rw [this]; nlinarith
  have hcoeff : (82 / 100 : ℝ) ≤ 51 * (2 * (9 / 100) * (9 / 100)) := by norm_num
  nlinarith [abs_nonneg (a - b), mul_le_mul_of_nonneg_left hd_lo (abs_nonneg (a - b))]

lemma w_lt_one {r : ℝ} (hlo : 2 / 5 < r) (hhi : r < 9 / 10) :
    0 < 2 * (1 - r) / (3 * r) ∧ 2 * (1 - r) / (3 * r) < 1 := by
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

private lemma pow_lt_one_10 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : x ^ (10 : ℕ) < 1 := by
  have h2 : x ^ 2 < 1 := by nlinarith
  have h4 : x ^ 4 < 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; nlinarith [pow_nonneg hx0 2]
  have h8 : x ^ 8 < 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; nlinarith [pow_nonneg hx0 4]
  rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add]; nlinarith [pow_nonneg hx0 8, pow_nonneg hx0 2]

private lemma one_lt_pow_10 {x : ℝ} (hx1 : 1 < x) : 1 < x ^ (10 : ℕ) := by
  have h2 : 1 < x ^ 2 := by nlinarith
  have h4 : 1 < x ^ 4 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; nlinarith
  have h8 : 1 < x ^ 8 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; nlinarith
  rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add]; nlinarith

private lemma pow100_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : x ^ (100 : ℕ) < 1 := by
  rw [show (100 : ℕ) = 10 * 10 by rfl, pow_mul]
  exact pow_lt_one_10 (pow_nonneg hx0 10) (pow_lt_one_10 hx0 hx1)

private lemma one_lt_pow100 {x : ℝ} (hx1 : 1 < x) : 1 < x ^ (100 : ℕ) := by
  rw [show (100 : ℕ) = 10 * 10 by rfl, pow_mul]
  exact one_lt_pow_10 (one_lt_pow_10 hx1)

lemma G0_pos {r : ℝ} (hlo : 2 / 5 < r) (hhi : r < 9 / 10) : 0 < G0 r := by
  unfold G0
  have hu : 1 < 3 / 5 / (1 - r) := by rw [one_lt_div (by linarith)]; linarith
  have hw0 : 0 ≤ 2 / 5 / r := by positivity
  have hw1 : 2 / 5 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hpow : (2 / 5 / r) ^ (100 : ℕ) < (3 / 5 / (1 - r)) ^ (100 : ℕ) :=
    lt_trans (pow100_lt_one hw0 hw1) (one_lt_pow100 hu)
  exact div_pos (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hpow))

lemma exp_100_Z_eq_G0 {r : ℝ} (hlo : 2 / 5 < r) (hhi : r < 9 / 10) :
    Real.exp (100 * Z r) = G0 r := by
  have hw := w_lt_one hlo hhi
  have h1w : 0 < 1 - (2 * (1 - r) / (3 * r)) ^ (100 : ℕ) :=
    sub_pos.mpr (pow100_lt_one hw.1.le hw.2)
  have hnum : 0 < 100 * (9 / 10 - r) / (r * (1 - r)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hf : 0 < 5 * (1 - r) / 3 := by linarith
  unfold Z zm G0
  have hmul : 100 * ((Real.log (100 * (9 / 10 - r) / (r * (1 - r))) -
      Real.log (1 - (2 * (1 - r) / (3 * r)) ^ (100 : ℕ))) / 100 + Real.log (5 * (1 - r) / 3)) =
      Real.log (100 * (9 / 10 - r) / (r * (1 - r))) -
      Real.log (1 - (2 * (1 - r) / (3 * r)) ^ (100 : ℕ)) +
      (100 : ℕ) * Real.log (5 * (1 - r) / 3) := by push_cast; ring
  rw [hmul, Real.exp_add, Real.exp_sub, Real.exp_log hnum, Real.exp_log h1w,
      Real.exp_nat_mul, Real.exp_log hf]
  have hne1 : (1 - r : ℝ) ≠ 0 := by linarith
  have hne2 : (r : ℝ) ≠ 0 := by linarith
  have hne3 : (3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ) ≠ 0 := by
    have hu : 1 < 3 / 5 / (1 - r) := by rw [one_lt_div (by linarith)]; linarith
    have hw1 : 2 / 5 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact ne_of_gt (sub_pos.mpr (lt_trans (pow100_lt_one (by positivity) hw1) (one_lt_pow100 hu)))
  have hfac : (1 - (2 * (1 - r) / (3 * r)) ^ (100 : ℕ)) * (3 / 5 / (1 - r)) ^ (100 : ℕ) =
      (3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ) := by
    rw [sub_mul, one_mul, ← mul_pow]; congr 2; field_simp [hne1, hne2]
  have hinv : ((5 * (1 - r) / 3 : ℝ)) ^ (100 : ℕ) = ((3 / 5 / (1 - r)) ^ (100 : ℕ))⁻¹ := by
    rw [← inv_pow]; congr 1; field_simp [hne1]
  rw [hinv]
  field_simp [hne1, hne2, hne3, h1w.ne']

lemma log_G0_eq_100_Z {r : ℝ} (hlo : 2 / 5 < r) (hhi : r < 9 / 10) :
    Real.log (G0 r) = 100 * Z r := by
  rw [← exp_100_Z_eq_G0 hlo hhi, Real.log_exp]

lemma zm_antiOn : AntitoneOn zm (Ioo (2 / 5 : ℝ) (9 / 10)) := by
  intro a ha b hb hab
  unfold zm
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hnum_le : 100 * (9 / 10 - b) / (b * (1 - b)) ≤ 100 * (9 / 10 - a) / (a * (1 - a)) := by
    have hda : 0 < a * (1 - a) := mul_pos (by linarith [ha.1]) (by linarith [ha.2])
    have hdb : 0 < b * (1 - b) := mul_pos (by linarith [hb.1]) (by linarith [hb.2])
    rw [div_le_div_iff₀ hdb hda]
    have h : (9 / 10 - a) * (b * (1 - b)) - (9 / 10 - b) * (a * (1 - a)) =
        (b - a) * (9 / 10 * (1 - a - b) + a * b) := by ring
    have hpos : 0 ≤ 9 / 10 * (1 - a - b) + a * b := by
      have : 9 / 10 * (1 - a - b) + a * b = 9 / 10 * (1 - a) * (1 - b) + 1 / 10 * (a * b) := by ring
      rw [this]; nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [sub_nonneg.mpr hab]
  have hnum_pos : 0 < 100 * (9 / 10 - b) / (b * (1 - b)) :=
    div_pos (by linarith [hb.2]) (mul_pos (by linarith [hb.1]) (by linarith [hb.2]))
  have hlog1 : Real.log (100 * (9 / 10 - b) / (b * (1 - b))) ≤
      Real.log (100 * (9 / 10 - a) / (a * (1 - a))) := Real.log_le_log hnum_pos hnum_le
  have hw_le : 2 * (1 - b) / (3 * b) ≤ 2 * (1 - a) / (3 * a) := by
    rw [div_le_div_iff₀ (by linarith [hb.1]) (by linarith [ha.1])]; nlinarith
  have hwa := w_lt_one ha.1 ha.2
  have hwb := w_lt_one hb.1 hb.2
  have hpow_le : (2 * (1 - b) / (3 * b)) ^ (100 : ℕ) ≤ (2 * (1 - a) / (3 * a)) ^ (100 : ℕ) :=
    pow_le_pow_left₀ hwb.1.le hw_le 100
  have h1a_pos : 0 < 1 - (2 * (1 - a) / (3 * a)) ^ (100 : ℕ) :=
    sub_pos.mpr (pow100_lt_one hwa.1.le hwa.2)
  have hlog2 : Real.log (1 - (2 * (1 - a) / (3 * a)) ^ (100 : ℕ)) ≤
      Real.log (1 - (2 * (1 - b) / (3 * b)) ^ (100 : ℕ)) := Real.log_le_log h1a_pos (by linarith)
  linarith

lemma Z_antiOn : AntitoneOn Z (Ioo (2 / 5 : ℝ) (9 / 10)) := by
  intro a ha b hb hab
  unfold Z
  have h1 := zm_antiOn ha hb hab
  have h2 : Real.log (5 * (1 - b) / 3) ≤ Real.log (5 * (1 - a) / 3) :=
    Real.log_le_log (by linarith [hb.2]) (by linarith)
  linarith

lemma zp_antiOn : AntitoneOn zp (Ioo (2 / 5 : ℝ) (9 / 10)) := by
  intro a ha b hb hab
  unfold zp
  have h1 := Z_antiOn ha hb hab
  have h2 : Real.log (5 * a / 2) ≤ Real.log (5 * b / 2) :=
    Real.log_le_log (by linarith [ha.1]) (by linarith)
  linarith

/-- `(P1)`: `-d/dr ln G₀(r) > 500/3`, expressed as a monotonicity inequality:
    for `2/5 < a ≤ b < 9/10`, `ln G₀(a) - ln G₀(b) ≥ (500/3) * (b - a)`. -/
lemma log_G0_diff_ge {a b : ℝ} (ha : 2 / 5 < a) (hab : a ≤ b) (hb : b < 9 / 10) :
    (500 / 3 : ℝ) * (b - a) ≤ Real.log (G0 a) - Real.log (G0 b) := by
  rw [log_G0_eq_100_Z ha (lt_of_le_of_lt hab hb), log_G0_eq_100_Z (lt_of_lt_of_le ha hab) hb]
  have hzm := zm_antiOn ⟨ha, lt_of_le_of_lt hab hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab
  have hlog_ge : (b - a) / (1 - a) ≤ Real.log (1 - a) - Real.log (1 - b) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - b) (by linarith : 0 < 1 - a))
    have hinv : Real.log ((1 - a) / (1 - b)) = -Real.log ((1 - b) / (1 - a)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have : 1 - (1 - b) / (1 - a) = (b - a) / (1 - a) := by field_simp [show (1 - a : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hsub : Real.log (5 * (1 - a) / 3) - Real.log (5 * (1 - b) / 3) =
      Real.log (1 - a) - Real.log (1 - b) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_div (by linarith) (by linarith)]
    congr 1; field_simp [show (1 - b : ℝ) ≠ 0 by linarith]
  have hba : (5 / 3 : ℝ) * (b - a) ≤ (b - a) / (1 - a) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  unfold Z; linarith

/-! ## 3. Rigorous `artanh` Bounds for `Real.log` -/

lemma artanh_lo_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
  set f : ℝ → ℝ := fun s =>
    Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7)
  have hf_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (2 * s ^ 8 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hq := ((hasDerivAt_id s).const_add 1).div ((hasDerivAt_const s 1).sub (hasDerivAt_id s)) hs1.ne'
    have hlog := hq.log (div_pos hs2 hs1).ne'
    have hp : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6)) s := by
      have h1 := hasDerivAt_id s
      have h3 := (hasDerivAt_pow 3 s).div_const 3
      have h5 := (hasDerivAt_pow 5 s).div_const 5
      have h7 := (hasDerivAt_pow 7 s).div_const 7
      exact (((h1.add h3).add h5).add h7).const_mul 2 |>.congr_deriv (by ring)
    refine (hlog.sub hp).congr_deriv ?_
    simp only [Pi.div_apply, Pi.sub_apply, id_eq]
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [hs1.ne', hs2.ne', h1s2]; ring
  have hmono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro s hs; exact (hf_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs; exact (hf_deriv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hf_deriv s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hs.1, hs.2])
  have hf0 : f 0 = 0 := by simp [f]
  have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at this; unfold f at this; linarith

lemma le_artanh_hi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  have hdiff : Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤
      2 * (t ^ 9 / (9 * (1 - t ^ 2))) := by
    set g1 : ℝ → ℝ := fun s =>
      2 * s ^ 9 / (9 * (1 - t ^ 2)) -
      (Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7))
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt g1 (2 * s ^ 8 / (1 - t ^ 2) - 2 * s ^ 8 / (1 - s ^ 2)) s := by
      intro s hs
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      have hs2 : 0 < 1 + s := by linarith [hs.1]
      have hq := ((hasDerivAt_id s).const_add 1).div ((hasDerivAt_const s 1).sub (hasDerivAt_id s)) hs1.ne'
      have hlog := hq.log (div_pos hs2 hs1).ne'
      have hp : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
          (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6)) s := by
        exact ((((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)).add
          ((hasDerivAt_pow 5 s).div_const 5)).add ((hasDerivAt_pow 7 s).div_const 7)).const_mul 2
          |>.congr_deriv (by ring)
      have hm := ((hasDerivAt_pow 9 s).const_mul 2).div_const (9 * (1 - t ^ 2))
      refine (hm.sub (hlog.sub hp)).congr_deriv ?_
      simp only [Pi.div_apply, Pi.sub_apply, id_eq]
      have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hs1.ne', hs2.ne', h1s2, h1t2]; ring
    have hmono : MonotoneOn g1 (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · intro s hs; exact (hg_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs; exact (hg_deriv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hg_deriv s ⟨hs.1.le, hs.2.le⟩).deriv]
        have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
        have : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * s ^ 8) h1t2 this
        linarith
    have hg0 : g1 0 = 0 := by simp [g1]
    have hst := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hg0] at hst; unfold g1 at hst
    have heq : 2 * (t ^ 9 / (9 * (1 - t ^ 2))) = 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by ring
    linarith
  linarith

/-! ## 4. Fixed-Point `ℤ` (`D = 10⁹`) Interval Arithmetic -/

abbrev D : ℤ := 1000000000

def fMulLo (a b : ℤ) : ℤ := (a * b) / D
def fMulHi (a b : ℤ) : ℤ := -((-(a * b)) / D)
def fDivLo (a b : ℤ) : ℤ := (a * D) / b
def fDivHi (a b : ℤ) : ℤ := -((-(a * D)) / b)

private lemma int_ediv_le_real_div (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma real_div_le_int_cdiv (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-((-a) / b) : ℤ) : ℝ) := by
  have h := int_ediv_le_real_div (-a) b hb
  push_cast at h ⊢; rw [neg_div] at h; linarith

lemma fMulLo_le (a b : ℤ) : ((fMulLo a b : ℤ) : ℝ) / D ≤ ((a : ℝ) / D) * ((b : ℝ) / D) := by
  unfold fMulLo
  have h := int_ediv_le_real_div (a * b) D (by norm_num [D])
  have hD : (0 : ℝ) < D := by norm_num [D]
  have h1 : ((a * b / D : ℤ) : ℝ) / D ≤ (((a * b : ℤ) : ℝ) / D) / D := div_le_div_of_nonneg_right h hD.le
  refine le_trans h1 (le_of_eq ?_)
  push_cast; field_simp [hD.ne']

lemma le_fMulHi (a b : ℤ) : ((a : ℝ) / D) * ((b : ℝ) / D) ≤ ((fMulHi a b : ℤ) : ℝ) / D := by
  unfold fMulHi
  have h := real_div_le_int_cdiv (a * b) D (by norm_num [D])
  have hD : (0 : ℝ) < D := by norm_num [D]
  have h1 : (((a * b : ℤ) : ℝ) / D) / D ≤ ((-((-(a * b)) / D) : ℤ) : ℝ) / D := div_le_div_of_nonneg_right h hD.le
  refine le_trans (le_of_eq ?_) h1
  push_cast; field_simp [hD.ne']

lemma fDivLo_le (a b : ℤ) (hb : 0 < b) : ((fDivLo a b : ℤ) : ℝ) / D ≤ ((a : ℝ) / D) / ((b : ℝ) / D) := by
  unfold fDivLo
  have h := int_ediv_le_real_div (a * D) b hb
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((a * D / b : ℤ) : ℝ) / D ≤ (((a * D : ℤ) : ℝ) / b) / D := div_le_div_of_nonneg_right h hD.le
  refine le_trans h1 (le_of_eq ?_)
  push_cast; field_simp [hD.ne', hb'.ne']

lemma le_fDivHi (a b : ℤ) (hb : 0 < b) : ((a : ℝ) / D) / ((b : ℝ) / D) ≤ ((fDivHi a b : ℤ) : ℝ) / D := by
  unfold fDivHi
  have h := real_div_le_int_cdiv (a * D) b hb
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (((a * D : ℤ) : ℝ) / b) / D ≤ ((-((-(a * D)) / b) : ℤ) : ℝ) / D := div_le_div_of_nonneg_right h hD.le
  refine le_trans (le_of_eq ?_) h1
  push_cast; field_simp [hD.ne', hb'.ne']

def fPowLoAux (res base : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => res
  | 0, _ => res
  | fuel + 1, n =>
    let res' := if n % 2 = 1 then fMulLo res base else res
    fPowLoAux res' (fMulLo base base) fuel (n / 2)

def fPowHiAux (res base : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => res
  | 0, _ => res
  | fuel + 1, n =>
    let res' := if n % 2 = 1 then fMulHi res base else res
    fPowHiAux res' (fMulHi base base) fuel (n / 2)

def fPowLo (a : ℤ) (n : ℕ) : ℤ := fPowLoAux D a 10 n
def fPowHi (a : ℤ) (n : ℕ) : ℤ := fPowHiAux D a 10 n

private lemma fPowLoAux_le {res base : ℤ} (hres : 0 ≤ res) (hbase : 0 ≤ base) :
    ∀ fuel n, n < 2 ^ fuel →
      ((fPowLoAux res base fuel n : ℤ) : ℝ) / D ≤
        ((res : ℝ) / D) * ((base : ℝ) / D) ^ n
  | _, 0, _ => by unfold fPowLoAux; simp
  | 0, n + 1, hn => by simp at hn
  | fuel + 1, n, hn => by
    have hD : (0 : ℝ) < D := by norm_num [D]
    have hres_nn : 0 ≤ (res : ℝ) / D := div_nonneg (by exact_mod_cast hres) hD.le
    have hbase_nn : 0 ≤ (base : ℝ) / D := div_nonneg (by exact_mod_cast hbase) hD.le
    have hbb : 0 ≤ fMulLo base base := by unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg hbase hbase) (by norm_num [D])
    have hres'_nn : 0 ≤ (if n % 2 = 1 then fMulLo res base else res) := by
      split_ifs
      · unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg hres hbase) (by norm_num [D])
      · exact hres
    have hn' : n / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have ih := fPowLoAux_le hres'_nn hbb fuel (n / 2) hn'
    have hsq := fMulLo_le base base
    have hsq_nn : 0 ≤ ((fMulLo base base : ℤ) : ℝ) / D := div_nonneg (by exact_mod_cast hbb) hD.le
    have hpow_le : (((fMulLo base base : ℤ) : ℝ) / D) ^ (n / 2) ≤
        (((base : ℝ) / D) * ((base : ℝ) / D)) ^ (n / 2) :=
      pow_le_pow_left₀ hsq_nn hsq (n / 2)
    have hpow_eq : (((base : ℝ) / D) * ((base : ℝ) / D)) ^ (n / 2) =
        ((base : ℝ) / D) ^ (2 * (n / 2)) := by rw [← sq, ← pow_mul]
    rw [hpow_eq] at hpow_le
    by_cases hodd : n % 2 = 1
    · have hstep : fPowLoAux res base (fuel + 1) n = fPowLoAux (fMulLo res base) (fMulLo base base) fuel (n / 2) := by
        cases n with
        | zero => simp at hodd
        | succ k => simp [fPowLoAux, hodd]
      rw [hstep]
      simp only [hodd, ite_true] at ih
      have hrb := fMulLo_le res base
      have hrb_nn : 0 ≤ ((fMulLo res base : ℤ) : ℝ) / D :=
        div_nonneg (by exact_mod_cast (show 0 ≤ fMulLo res base by unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg hres hbase) (by norm_num [D]))) hD.le
      calc ((fPowLoAux (fMulLo res base) (fMulLo base base) fuel (n / 2) : ℤ) : ℝ) / D
          ≤ (((fMulLo res base : ℤ) : ℝ) / D) * (((fMulLo base base : ℤ) : ℝ) / D) ^ (n / 2) := ih
        _ ≤ (((res : ℝ) / D) * ((base : ℝ) / D)) * ((base : ℝ) / D) ^ (2 * (n / 2)) :=
            mul_le_mul hrb hpow_le (pow_nonneg hsq_nn _) (mul_nonneg hres_nn hbase_nn)
        _ = ((res : ℝ) / D) * ((base : ℝ) / D) ^ (2 * (n / 2) + 1) := by ring
        _ = ((res : ℝ) / D) * ((base : ℝ) / D) ^ n := by
            rw [show 2 * (n / 2) + 1 = n by omega]
    · cases n with
      | zero => simp [fPowLoAux]
      | succ k =>
        have hstep : fPowLoAux res base (fuel + 1) (k + 1) = fPowLoAux res (fMulLo base base) fuel ((k + 1) / 2) := by
          simp [fPowLoAux, hodd]
        rw [hstep]
        simp only [hodd, ite_false] at ih
        calc ((fPowLoAux res (fMulLo base base) fuel ((k + 1) / 2) : ℤ) : ℝ) / D
            ≤ ((res : ℝ) / D) * (((fMulLo base base : ℤ) : ℝ) / D) ^ ((k + 1) / 2) := ih
          _ ≤ ((res : ℝ) / D) * ((base : ℝ) / D) ^ (2 * ((k + 1) / 2)) :=
              mul_le_mul_of_nonneg_left hpow_le hres_nn
          _ = ((res : ℝ) / D) * ((base : ℝ) / D) ^ (k + 1) := by
              rw [show 2 * ((k + 1) / 2) = k + 1 by omega]

private lemma fPowHiAux_ge {res base : ℤ} (hres : 0 ≤ res) (hbase : 0 ≤ base) :
    ∀ fuel n, n < 2 ^ fuel →
      ((res : ℝ) / D) * ((base : ℝ) / D) ^ n ≤
        ((fPowHiAux res base fuel n : ℤ) : ℝ) / D
  | _, 0, _ => by unfold fPowHiAux; simp
  | 0, n + 1, hn => by simp at hn
  | fuel + 1, n, hn => by
    have hD : (0 : ℝ) < D := by norm_num [D]
    have hres_nn : 0 ≤ (res : ℝ) / D := div_nonneg (by exact_mod_cast hres) hD.le
    have hbase_nn : 0 ≤ (base : ℝ) / D := div_nonneg (by exact_mod_cast hbase) hD.le
    have hbb : 0 ≤ fMulHi base base := by
      have h := le_fMulHi base base
      have h1 : 0 ≤ ((fMulHi base base : ℤ) : ℝ) / D := le_trans (mul_nonneg hbase_nn hbase_nn) h
      have h2 : (0 : ℝ) ≤ (fMulHi base base : ℤ) :=
        (div_nonneg_iff.mp h1).elim (fun x => x.1) (fun x => by linarith)
      exact_mod_cast h2
    have hrb_ge : 0 ≤ fMulHi res base := by
      have h := le_fMulHi res base
      have h1 : 0 ≤ ((fMulHi res base : ℤ) : ℝ) / D := le_trans (mul_nonneg hres_nn hbase_nn) h
      have h2 : (0 : ℝ) ≤ (fMulHi res base : ℤ) :=
        (div_nonneg_iff.mp h1).elim (fun x => x.1) (fun x => by linarith)
      exact_mod_cast h2
    have hres'_nn : 0 ≤ (if n % 2 = 1 then fMulHi res base else res) := by
      split_ifs; exact hrb_ge; exact hres
    have hn' : n / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have ih := fPowHiAux_ge hres'_nn hbb fuel (n / 2) hn'
    have hsq := le_fMulHi base base
    have hpow_le : ((base : ℝ) / D) ^ (2 * (n / 2)) ≤
        (((fMulHi base base : ℤ) : ℝ) / D) ^ (n / 2) := by
      rw [pow_mul, sq]; exact pow_le_pow_left₀ (mul_nonneg hbase_nn hbase_nn) hsq (n / 2)
    by_cases hodd : n % 2 = 1
    · have hstep : fPowHiAux res base (fuel + 1) n = fPowHiAux (fMulHi res base) (fMulHi base base) fuel (n / 2) := by
        cases n with
        | zero => simp at hodd
        | succ k => simp [fPowHiAux, hodd]
      rw [hstep]
      simp only [hodd, ite_true] at ih
      have hrb := le_fMulHi res base
      calc ((res : ℝ) / D) * ((base : ℝ) / D) ^ n
          = ((res : ℝ) / D) * ((base : ℝ) / D) ^ (2 * (n / 2) + 1) := by
              rw [show 2 * (n / 2) + 1 = n by omega]
        _ = (((res : ℝ) / D) * ((base : ℝ) / D)) * ((base : ℝ) / D) ^ (2 * (n / 2)) := by ring
        _ ≤ (((fMulHi res base : ℤ) : ℝ) / D) * (((fMulHi base base : ℤ) : ℝ) / D) ^ (n / 2) :=
            mul_le_mul hrb hpow_le (pow_nonneg hbase_nn _) (div_nonneg (by exact_mod_cast hrb_ge) hD.le)
        _ ≤ ((fPowHiAux (fMulHi res base) (fMulHi base base) fuel (n / 2) : ℤ) : ℝ) / D := ih
    · cases n with
      | zero => simp [fPowHiAux]
      | succ k =>
        have hstep : fPowHiAux res base (fuel + 1) (k + 1) = fPowHiAux res (fMulHi base base) fuel ((k + 1) / 2) := by
          simp [fPowHiAux, hodd]
        rw [hstep]
        simp only [hodd, ite_false] at ih
        calc ((res : ℝ) / D) * ((base : ℝ) / D) ^ (k + 1)
            = ((res : ℝ) / D) * ((base : ℝ) / D) ^ (2 * ((k + 1) / 2)) := by
                rw [show 2 * ((k + 1) / 2) = k + 1 by omega]
          _ ≤ ((res : ℝ) / D) * (((fMulHi base base : ℤ) : ℝ) / D) ^ ((k + 1) / 2) :=
              mul_le_mul_of_nonneg_left hpow_le hres_nn
          _ ≤ ((fPowHiAux res (fMulHi base base) fuel ((k + 1) / 2) : ℤ) : ℝ) / D := ih

lemma fPowLo_le {a : ℤ} (ha : 0 ≤ a) {n : ℕ} (hn : n < 1024) :
    ((fPowLo a n : ℤ) : ℝ) / D ≤ ((a : ℝ) / D) ^ n := by
  have := fPowLoAux_le (by decide : (0 : ℤ) ≤ D) ha 10 n (by omega)
  have hD : (D : ℝ) / D = 1 := div_self (by norm_num [D])
  simpa [fPowLo, hD] using this

lemma le_fPowHi {a : ℤ} (ha : 0 ≤ a) {n : ℕ} (hn : n < 1024) :
    ((a : ℝ) / D) ^ n ≤ ((fPowHi a n : ℤ) : ℝ) / D := by
  have := fPowHiAux_ge (by decide : (0 : ℤ) ≤ D) ha 10 n (by omega)
  have hD : (D : ℝ) / D = 1 := div_self (by norm_num [D])
  simpa [fPowHi, hD] using this

lemma fPowLo_mono_base {a : ℤ} {x : ℝ} (ha : 0 ≤ a) (hx : ((a : ℝ) / D) ≤ x) {n : ℕ} (hn : n < 1024) :
    ((fPowLo a n : ℤ) : ℝ) / D ≤ x ^ n :=
  le_trans (fPowLo_le ha hn) (pow_le_pow_left₀ (div_nonneg (by exact_mod_cast ha) (by norm_num [D])) hx n)

lemma le_fPowHi_base {a : ℤ} {x : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ ((a : ℝ) / D)) {n : ℕ} (hn : n < 1024) :
    x ^ n ≤ ((fPowHi a n : ℤ) : ℝ) / D :=
  le_trans (pow_le_pow_left₀ hx0 hx n) (le_fPowHi ha hn)

/-! ### Fixed-point `artanh` and `log` -/

def artanhLo (t : ℤ) : ℤ :=
  let t2 := fMulLo t t
  let t3 := fMulLo t2 t
  let t5 := fMulLo t2 t3
  let t7 := fMulLo t2 t5
  2 * (t + t3 / 3 + t5 / 5 + t7 / 7)

def artanhHi (t : ℤ) : ℤ :=
  let t2 := fMulHi t t
  let t3 := fMulHi t2 t
  let t5 := fMulHi t2 t3
  let t7 := fMulHi t2 t5
  let t9 := fMulHi t2 t7
  let rem := -((-(t9 * D)) / (9 * (D - t2)))
  2 * (t + -((-t3) / 3) + -((-t5) / 5) + -((-t7) / 7) + rem)

lemma artanhLo_le {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t < D) :
    ((artanhLo t : ℤ) : ℝ) / D ≤ Real.log ((1 + (t : ℝ) / D) / (1 - (t : ℝ) / D)) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  set x : ℝ := (t : ℝ) / D
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast ht0) hD.le
  have hx1 : x < 1 := by rw [div_lt_one hD]; exact_mod_cast ht1
  have ht2_nn : 0 ≤ fMulLo t t := by unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg ht0 ht0) (by decide)
  have ht3_nn : 0 ≤ fMulLo (fMulLo t t) t := by unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg ht2_nn ht0) (by decide)
  have ht5_nn : 0 ≤ fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t) := by unfold fMulLo; exact Int.ediv_nonneg (mul_nonneg ht2_nn ht3_nn) (by decide)
  have ht2 := fMulLo_le t t
  have ht3 : ((fMulLo (fMulLo t t) t : ℤ) : ℝ) / D ≤ x ^ 3 := by
    calc _ ≤ (((fMulLo t t : ℤ) : ℝ) / D) * x := fMulLo_le _ t
      _ ≤ (x * x) * x := mul_le_mul_of_nonneg_right ht2 hx0
      _ = x ^ 3 := by ring
  have ht5 : ((fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t) : ℤ) : ℝ) / D ≤ x ^ 5 := by
    calc _ ≤ (((fMulLo t t : ℤ) : ℝ) / D) * (((fMulLo (fMulLo t t) t : ℤ) : ℝ) / D) := fMulLo_le _ _
      _ ≤ (x * x) * x ^ 3 := mul_le_mul ht2 ht3 (div_nonneg (by exact_mod_cast ht3_nn) hD.le) (mul_nonneg hx0 hx0)
      _ = x ^ 5 := by ring
  have ht7 : ((fMulLo (fMulLo t t) (fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t)) : ℤ) : ℝ) / D ≤ x ^ 7 := by
    calc _ ≤ (((fMulLo t t : ℤ) : ℝ) / D) * (((fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t) : ℤ) : ℝ) / D) := fMulLo_le _ _
      _ ≤ (x * x) * x ^ 5 := mul_le_mul ht2 ht5 (div_nonneg (by exact_mod_cast ht5_nn) hD.le) (mul_nonneg hx0 hx0)
      _ = x ^ 7 := by ring
  have hd3 := int_ediv_le_real_div (fMulLo (fMulLo t t) t) 3 (by decide)
  have hd5 := int_ediv_le_real_div (fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t)) 5 (by decide)
  have hd7 := int_ediv_le_real_div (fMulLo (fMulLo t t) (fMulLo (fMulLo t t) (fMulLo (fMulLo t t) t))) 7 (by decide)
  refine le_trans ?_ (artanh_lo_le hx0 hx1)
  unfold artanhLo; dsimp only
  have hD_pos : (0 : ℝ) < 1000000000 := by norm_num
  have hD_eq : (D : ℝ) = 1000000000 := by norm_num [D]
  rw [hD_eq] at ht3 ht5 ht7 ⊢
  push_cast
  have h_3 := div_le_div_of_nonneg_right hd3 hD_pos.le
  have h_5 := div_le_div_of_nonneg_right hd5 hD_pos.le
  have h_7 := div_le_div_of_nonneg_right hd7 hD_pos.le
  have hx_def : x = (t : ℝ) / 1000000000 := by simp [x]
  rw [hx_def] at ht3 ht5 ht7 ⊢
  push_cast at h_3 h_5 h_7
  linarith

lemma le_artanhHi {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t < D) (hrem : fMulHi t t < D) :
    Real.log ((1 + (t : ℝ) / D) / (1 - (t : ℝ) / D)) ≤ ((artanhHi t : ℤ) : ℝ) / D := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  set x : ℝ := (t : ℝ) / D
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast ht0) hD.le
  have hx1 : x < 1 := by rw [div_lt_one hD]; exact_mod_cast ht1
  have ht2 := le_fMulHi t t
  have ht2_nn : 0 ≤ ((fMulHi t t : ℤ) : ℝ) / D := le_trans (mul_nonneg hx0 hx0) ht2
  have ht3 : x ^ 3 ≤ ((fMulHi (fMulHi t t) t : ℤ) : ℝ) / D := by
    calc x ^ 3 = (x * x) * x := by ring
      _ ≤ (((fMulHi t t : ℤ) : ℝ) / D) * x := mul_le_mul_of_nonneg_right ht2 hx0
      _ ≤ _ := le_fMulHi _ t
  have ht5 : x ^ 5 ≤ ((fMulHi (fMulHi t t) (fMulHi (fMulHi t t) t) : ℤ) : ℝ) / D := by
    calc x ^ 5 = (x * x) * x ^ 3 := by ring
      _ ≤ (((fMulHi t t : ℤ) : ℝ) / D) * (((fMulHi (fMulHi t t) t : ℤ) : ℝ) / D) :=
          mul_le_mul ht2 ht3 (pow_nonneg hx0 3) ht2_nn
      _ ≤ _ := le_fMulHi _ _
  have ht7 : x ^ 7 ≤ ((fMulHi (fMulHi t t) (fMulHi (fMulHi t t) (fMulHi (fMulHi t t) t)) : ℤ) : ℝ) / D := by
    calc x ^ 7 = (x * x) * x ^ 5 := by ring
      _ ≤ (((fMulHi t t : ℤ) : ℝ) / D) * (((fMulHi (fMulHi t t) (fMulHi (fMulHi t t) t) : ℤ) : ℝ) / D) :=
          mul_le_mul ht2 ht5 (pow_nonneg hx0 5) ht2_nn
      _ ≤ _ := le_fMulHi _ _
  have ht9 : x ^ 9 ≤ ((fMulHi (fMulHi t t) (fMulHi (fMulHi t t) (fMulHi (fMulHi t t) (fMulHi (fMulHi t t) t))) : ℤ) : ℝ) / D := by
    calc x ^ 9 = (x * x) * x ^ 7 := by ring
      _ ≤ (((fMulHi t t : ℤ) : ℝ) / D) * (((fMulHi (fMulHi t t) (fMulHi (fMulHi t t) (fMulHi (fMulHi t t) t)) : ℤ) : ℝ) / D) :=
          mul_le_mul ht2 ht7 (pow_nonneg hx0 7) ht2_nn
      _ ≤ _ := le_fMulHi _ _
  set t2 := fMulHi t t
  set t3 := fMulHi t2 t
  set t5 := fMulHi t2 t3
  set t7 := fMulHi t2 t5
  set t9 := fMulHi t2 t7
  have hd3 := real_div_le_int_cdiv t3 3 (by decide)
  have hd5 := real_div_le_int_cdiv t5 5 (by decide)
  have hd7 := real_div_le_int_cdiv t7 7 (by decide)
  have hden_pos : 0 < 9 * (D - t2) := by omega
  have hden_real : (0 : ℝ) < 9 * (1 - (t2 : ℝ) / D) := by
    have : (t2 : ℝ) < D := by exact_mod_cast hrem
    linarith [div_lt_one hD |>.mpr this]
  have hd9 := real_div_le_int_cdiv (t9 * D) (9 * (D - t2)) hden_pos
  have hrem_le : x ^ 9 / (9 * (1 - x ^ 2)) ≤ ((-((-(t9 * D)) / (9 * (D - t2))) : ℤ) : ℝ) / D := by
    have hden_le : 9 * (1 - (t2 : ℝ) / D) ≤ 9 * (1 - x ^ 2) := by
      have hsq : x * x ≤ (t2 : ℝ) / D := ht2
      rw [← sq] at hsq; linarith
    calc x ^ 9 / (9 * (1 - x ^ 2))
        ≤ ((t9 : ℝ) / D) / (9 * (1 - (t2 : ℝ) / D)) :=
          div_le_div₀ (le_trans (pow_nonneg hx0 9) ht9) ht9 hden_real hden_le
      _ = ((t9 * D : ℤ) : ℝ) / ((9 * (D - t2) : ℤ) : ℝ) / D := by
          push_cast; field_simp [hD.ne', (show (D : ℝ) - t2 ≠ 0 by exact_mod_cast (sub_pos.mpr hrem).ne')]
      _ ≤ _ := div_le_div_of_nonneg_right hd9 hD.le
  refine le_trans (le_artanh_hi hx0 hx1) ?_
  unfold artanhHi; dsimp only
  have hD_eq : (D : ℝ) = 1000000000 := by norm_num [D]
  have hD_pos : (0 : ℝ) < 1000000000 := by norm_num
  rw [hD_eq] at hrem_le ht3 ht5 ht7 ⊢
  push_cast
  have h_3 := div_le_div_of_nonneg_right hd3 hD_pos.le
  have h_5 := div_le_div_of_nonneg_right hd5 hD_pos.le
  have h_7 := div_le_div_of_nonneg_right hd7 hD_pos.le
  have hx_def : x = (t : ℝ) / 1000000000 := by simp [x]
  rw [hx_def] at hrem_le ht3 ht5 ht7 ⊢
  have h3' : ((t3 : ℝ) / 3) / 1000000000 ≤ ((-((-t3) / 3) : ℤ) : ℝ) / 1000000000 := by
    push_cast at h_3 ⊢; exact h_3
  have h5' : ((t5 : ℝ) / 5) / 1000000000 ≤ ((-((-t5) / 5) : ℤ) : ℝ) / 1000000000 := by
    push_cast at h_5 ⊢; exact h_5
  have h7' : ((t7 : ℝ) / 7) / 1000000000 ≤ ((-((-t7) / 7) : ℤ) : ℝ) / 1000000000 := by
    push_cast at h_7 ⊢; exact h_7
  push_cast at h3' h5' h7' hrem_le
  have ht3' : (↑t / 1000000000) ^ 3 / 3 ≤ ((t3 : ℝ) / 3) / 1000000000 := by linarith
  have ht5' : (↑t / 1000000000) ^ 5 / 5 ≤ ((t5 : ℝ) / 5) / 1000000000 := by linarith
  have ht7' : (↑t / 1000000000) ^ 7 / 7 ≤ ((t7 : ℝ) / 7) / 1000000000 := by linarith
  linarith [le_trans ht3' h3', le_trans ht5' h5', le_trans ht7' h7', hrem_le]

abbrev ln2Lo : ℤ := 693134754
abbrev ln2Hi : ℤ := 693147466

lemma ln2Lo_le : (ln2Lo : ℝ) / D ≤ Real.log 2 := by
  have h := artanhLo_le (t := 333333333) (by decide) (by decide)
  have hle : ((1 + (333333333 : ℝ) / D) / (1 - (333333333 : ℝ) / D)) ≤ 2 := by norm_num [D]
  have hlog : Real.log ((1 + (333333333 : ℝ) / D) / (1 - (333333333 : ℝ) / D)) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num [D]) hle
  have hval : ln2Lo = artanhLo 333333333 := by decide
  rw [hval]; exact le_trans h hlog

lemma le_ln2Hi : Real.log 2 ≤ (ln2Hi : ℝ) / D := by
  have h := le_artanhHi (t := 333333334) (by decide) (by decide) (by decide)
  have hge : (2 : ℝ) ≤ (1 + (333333334 : ℝ) / D) / (1 - (333333334 : ℝ) / D) := by norm_num [D]
  have hlog : Real.log 2 ≤ Real.log ((1 + (333333334 : ℝ) / D) / (1 - (333333334 : ℝ) / D)) :=
    Real.log_le_log (by norm_num) hge
  have hval : ln2Hi = artanhHi 333333334 := by decide
  rw [hval]; exact le_trans hlog h

def scaleLoAux (k y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (k, y)
  | fuel + 1 =>
    if y ≥ 3 * D / 2 then scaleLoAux (k + 1) (y / 2) fuel
    else if y < 3 * D / 4 then scaleLoAux (k - 1) (y * 2) fuel
    else (k, y)

def scaleHiAux (k y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (k, y)
  | fuel + 1 =>
    if y ≥ 3 * D / 2 then scaleHiAux (k + 1) (-((-y) / 2)) fuel
    else if y < 3 * D / 4 then scaleHiAux (k - 1) (y * 2) fuel
    else (k, y)

def logLo (x : ℤ) : ℤ :=
  let (k, y) := scaleLoAux 0 x 32
  let ly :=
    if y ≥ D then artanhLo (fDivLo (y - D) (y + D))
    else -artanhHi (fDivHi (D - y) (D + y))
  (if 0 ≤ k then k * ln2Lo else k * ln2Hi) + ly

def logHi (x : ℤ) : ℤ :=
  let (k, y) := scaleHiAux 0 x 32
  let ly :=
    if y ≥ D then artanhHi (fDivHi (y - D) (y + D))
    else -artanhLo (fDivLo (D - y) (D + y))
  (if 0 ≤ k then k * ln2Hi else k * ln2Lo) + ly

/-- Soundness of `logLo` when `scaleLoAux` lands in `[3*D/4, 3*D/2)` (checked inside `checkInterval`). -/
def scaleLoOk (x : ℤ) : Bool :=
  let (_, y) := scaleLoAux 0 x 32
  3 * D / 4 ≤ y && y < 3 * D / 2

def scaleHiOk (x : ℤ) : Bool :=
  let (_, y) := scaleHiAux 0 x 32
  3 * D / 4 ≤ y && y < 3 * D / 2

private lemma scaleLoAux_le {k y : ℤ} {x : ℝ} (hy0 : 0 < y)
    (h : ((y : ℝ) / D) * (2 : ℝ) ^ k ≤ x) :
    ∀ fuel, 0 < (scaleLoAux k y fuel).2 ∧
      (((scaleLoAux k y fuel).2 : ℝ) / D) * (2 : ℝ) ^ (scaleLoAux k y fuel).1 ≤ x
  | 0 => ⟨hy0, h⟩
  | fuel + 1 => by
    unfold scaleLoAux
    have hD : (0 : ℝ) < D := by norm_num [D]
    split_ifs with h1 h2
    · have hy2_pos : 0 < y / 2 := by
        have hD_val : 3 * D / 2 = 1500000000 := rfl
        omega
      have hdiv := int_ediv_le_real_div y 2 (by decide)
      apply scaleLoAux_le hy2_pos _ fuel
      have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) * (2 : ℝ) ^ k := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [hpow]
      have : (((y / 2 : ℤ) : ℝ) / D) * 2 ≤ (y : ℝ) / D := by push_cast at hdiv ⊢; linarith
      exact le_trans (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]) h
    · apply scaleLoAux_le (by omega) _ fuel
      have hpow : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
        rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [hpow]; push_cast
      linarith [show (y : ℝ) * 2 / D * ((2 : ℝ) ^ k / 2) = (y : ℝ) / D * (2 : ℝ) ^ k by ring]
    · exact ⟨hy0, h⟩

private lemma scaleHiAux_ge {k y : ℤ} {x : ℝ} (hy0 : 0 < y)
    (h : x ≤ ((y : ℝ) / D) * (2 : ℝ) ^ k) :
    ∀ fuel, 0 < (scaleHiAux k y fuel).2 ∧
      x ≤ (((scaleHiAux k y fuel).2 : ℝ) / D) * (2 : ℝ) ^ (scaleHiAux k y fuel).1
  | 0 => ⟨hy0, h⟩
  | fuel + 1 => by
    unfold scaleHiAux
    have hD : (0 : ℝ) < D := by norm_num [D]
    split_ifs with h1 h2
    · have hy2_pos : 0 < -((-y) / 2) := by omega
      have hdiv := real_div_le_int_cdiv y 2 (by decide)
      apply scaleHiAux_ge hy2_pos _ fuel
      have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) * (2 : ℝ) ^ k := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [hpow]
      have : (y : ℝ) / D ≤ (((-((-y) / 2) : ℤ) : ℝ) / D) * 2 := by push_cast at hdiv ⊢; linarith
      exact le_trans h (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
    · apply scaleHiAux_ge (by omega) _ fuel
      have hpow : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
        rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [hpow]; push_cast
      linarith [show (y : ℝ) * 2 / D * ((2 : ℝ) ^ k / 2) = (y : ℝ) / D * (2 : ℝ) ^ k by ring]
    · exact ⟨hy0, h⟩

lemma logLo_le {n : ℤ} {x : ℝ} (hn : 0 < n) (hx : (n : ℝ) / D ≤ x)
    (hok : scaleLoOk n = true) :
    ((logLo n : ℤ) : ℝ) / D ≤ Real.log x := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have ⟨hy_pos, hy_le⟩ := scaleLoAux_le (k := 0) (x := (n : ℝ) / D) hn (by simp) 32
  have hy_le := le_trans hy_le hx
  unfold scaleLoOk at hok
  set p := scaleLoAux 0 n 32
  have hp_lo : 3 * D / 4 ≤ p.2 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
  have hp_hi : p.2 < 3 * D / 2 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
  have hy_r_pos : 0 < (p.2 : ℝ) / D := div_pos (by exact_mod_cast hy_pos) hD
  have hlog_x : Real.log (((p.2 : ℝ) / D) * (2 : ℝ) ^ p.1) ≤ Real.log x :=
    Real.log_le_log (mul_pos hy_r_pos (zpow_pos (by norm_num) p.1)) hy_le
  rw [Real.log_mul hy_r_pos.ne' (zpow_pos (by norm_num) p.1).ne', Real.log_zpow] at hlog_x
  have hk_le : (((if 0 ≤ p.1 then p.1 * ln2Lo else p.1 * ln2Hi : ℤ) : ℝ) / D) ≤
      (p.1 : ℝ) * Real.log 2 := by
    split_ifs with hk
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ln2Lo_le (by exact_mod_cast hk)
    · push_cast; rw [mul_div_assoc]
      exact mul_le_mul_of_nonpos_left le_ln2Hi (by exact_mod_cast (by omega : p.1 ≤ 0))
  have hly_le : ((if p.2 ≥ D then artanhLo (fDivLo (p.2 - D) (p.2 + D))
      else -artanhHi (fDivHi (D - p.2) (D + p.2)) : ℤ) : ℝ) / D ≤ Real.log ((p.2 : ℝ) / D) := by
    split_ifs with hyD
    · set t := fDivLo (p.2 - D) (p.2 + D)
      have ht0 : 0 ≤ t := by
        show 0 ≤ fDivLo (p.2 - D) (p.2 + D); unfold fDivLo
        exact Int.ediv_nonneg (mul_nonneg (by omega) (by norm_num [D])) (by omega)
      have ht_le : (t : ℝ) / D ≤ (((p.2 : ℝ) / D) - 1) / (((p.2 : ℝ) / D) + 1) := by
        have := fDivLo_le (p.2 - D) (p.2 + D) (by omega)
        push_cast at this; simpa [sub_div, add_div, div_self hD.ne'] using this
      have ht_lt : t < D := by
        have : (t : ℝ) / D < 1 := lt_of_le_of_lt ht_le (by
          rw [div_lt_one (by linarith)]; linarith)
        rw [div_lt_one hD] at this; exact_mod_cast this
      have harg_le : (1 + (t : ℝ) / D) / (1 - (t : ℝ) / D) ≤ (p.2 : ℝ) / D := by
        have h1 : (t : ℝ) / D < 1 := by rw [div_lt_one hD]; exact_mod_cast ht_lt
        rw [div_le_iff₀ (by linarith)]
        rw [le_div_iff₀ (by linarith)] at ht_le
        nlinarith
      exact le_trans (artanhLo_le ht0 ht_lt) (Real.log_le_log (div_pos (by linarith [div_nonneg (by exact_mod_cast ht0 : (0:ℝ) ≤ t) hD.le]) (by linarith [show (t:ℝ)/D < 1 by rw [div_lt_one hD]; exact_mod_cast ht_lt])) harg_le)
    · set t := fDivHi (D - p.2) (D + p.2)
      have ht_ge : (1 - (p.2 : ℝ) / D) / (1 + (p.2 : ℝ) / D) ≤ (t : ℝ) / D := by
        have := le_fDivHi (D - p.2) (D + p.2) (by omega)
        push_cast at this; simpa [sub_div, add_div, div_self hD.ne'] using this
      have ht0 : 0 ≤ t := by
        have : 0 ≤ (t : ℝ) / D := le_trans (div_nonneg (by linarith [show (p.2:ℝ)/D < 1 by rw [div_lt_one hD]; exact_mod_cast (by omega : p.2 < D)]) (by linarith)) ht_ge
        have : (0 : ℝ) ≤ t := by linarith [mul_nonneg this hD.le, div_mul_cancel₀ (t : ℝ) hD.ne']
        exact_mod_cast this
      have ht_ub : t ≤ 142857143 := by
        have hD_val : D = 1000000000 := rfl
        have h1 : (-(142857143 : ℤ)) * (D + p.2) ≤ -((D - p.2) * D) := by
          have : 750000000 ≤ p.2 := by have : 3 * D / 4 = 750000000 := rfl; omega
          nlinarith
        have h2 : -(142857143 : ℤ) ≤ (-((D - p.2) * D)) / (D + p.2) :=
          Int.le_ediv_of_mul_le (by omega) h1
        change -((-((D - p.2) * D)) / (D + p.2)) ≤ 142857143
        omega
      have ht_lt : t < D := by have hD_val : D = 1000000000 := rfl; omega
      have hrem : fMulHi t t < D := by
        have hD_val : D = 1000000000 := rfl
        have : t * t ≤ 142857143 * 142857143 := mul_le_mul ht_ub ht_ub ht0 (by decide)
        unfold fMulHi
        have h1 : (-(D - 1)) * D ≤ -(t * t) := by nlinarith
        have h2 : -(D - 1) ≤ (-(t * t)) / D := Int.le_ediv_of_mul_le (by norm_num [D]) h1
        omega
      have harg_ge : ((p.2 : ℝ) / D)⁻¹ ≤ (1 + (t : ℝ) / D) / (1 - (t : ℝ) / D) := by
        have h1 : (t : ℝ) / D < 1 := by rw [div_lt_one hD]; exact_mod_cast ht_lt
        rw [le_div_iff₀ (by linarith)]
        rw [div_le_iff₀ (by linarith)] at ht_ge
        rw [inv_mul_le_iff₀ hy_r_pos]
        nlinarith
      have hlog_inv : -Real.log ((p.2 : ℝ) / D) ≤ Real.log ((1 + (t : ℝ) / D) / (1 - (t : ℝ) / D)) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hy_r_pos) harg_ge
      have hup := le_artanhHi ht0 ht_lt hrem
      push_cast; linarith
  unfold logLo; dsimp only
  push_cast at hk_le hly_le ⊢
  rw [add_div]; linarith

lemma le_logHi {n : ℤ} {x : ℝ} (hn : 0 < n) (hx0 : 0 < x) (hx : x ≤ (n : ℝ) / D)
    (hok : scaleHiOk n = true) :
    Real.log x ≤ ((logHi n : ℤ) : ℝ) / D := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have ⟨hy_pos, hy_ge⟩ := scaleHiAux_ge (k := 0) (x := (n : ℝ) / D) hn (by simp) 32
  have hy_ge := le_trans hx hy_ge
  unfold scaleHiOk at hok
  set p := scaleHiAux 0 n 32
  have hp_lo : 3 * D / 4 ≤ p.2 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
  have hp_hi : p.2 < 3 * D / 2 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
  have hy_r_pos : 0 < (p.2 : ℝ) / D := div_pos (by exact_mod_cast hy_pos) hD
  have hlog_x : Real.log x ≤ Real.log (((p.2 : ℝ) / D) * (2 : ℝ) ^ p.1) :=
    Real.log_le_log hx0 hy_ge
  rw [Real.log_mul hy_r_pos.ne' (zpow_pos (by norm_num) p.1).ne', Real.log_zpow] at hlog_x
  have hk_ge : (p.1 : ℝ) * Real.log 2 ≤
      (((if 0 ≤ p.1 then p.1 * ln2Hi else p.1 * ln2Lo : ℤ) : ℝ) / D) := by
    split_ifs with hk
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left le_ln2Hi (by exact_mod_cast hk)
    · push_cast; rw [mul_div_assoc]
      exact mul_le_mul_of_nonpos_left ln2Lo_le (by exact_mod_cast (by omega : p.1 ≤ 0))
  have hly_ge : Real.log ((p.2 : ℝ) / D) ≤
      ((if p.2 ≥ D then artanhHi (fDivHi (p.2 - D) (p.2 + D))
        else -artanhLo (fDivLo (D - p.2) (D + p.2)) : ℤ) : ℝ) / D := by
    split_ifs with hyD
    · set t := fDivHi (p.2 - D) (p.2 + D)
      have ht_ge : (((p.2 : ℝ) / D) - 1) / (((p.2 : ℝ) / D) + 1) ≤ (t : ℝ) / D := by
        have := le_fDivHi (p.2 - D) (p.2 + D) (by omega)
        push_cast at this; simpa [sub_div, add_div, div_self hD.ne'] using this
      have ht0 : 0 ≤ t := by
        have : 0 ≤ (t : ℝ) / D := le_trans (div_nonneg (by linarith [show (1:ℝ) ≤ (p.2:ℝ)/D by rw [one_le_div hD]; exact_mod_cast hyD]) (by linarith)) ht_ge
        have : (0 : ℝ) ≤ t := by linarith [mul_nonneg this hD.le, div_mul_cancel₀ (t : ℝ) hD.ne']
        exact_mod_cast this
      have ht_ub : t ≤ 200000001 := by
        have hD_val : D = 1000000000 := rfl
        have hhi : p.2 < 1500000000 := by have : 3 * D / 2 = 1500000000 := rfl; omega
        have h1 : (-(200000001 : ℤ)) * (p.2 + D) ≤ -((p.2 - D) * D) := by nlinarith
        have h2 : -(200000001 : ℤ) ≤ (-((p.2 - D) * D)) / (p.2 + D) :=
          Int.le_ediv_of_mul_le (by omega) h1
        change -((-((p.2 - D) * D)) / (p.2 + D)) ≤ 200000001
        omega
      have ht_lt : t < D := by have hD_val : D = 1000000000 := rfl; omega
      have hrem : fMulHi t t < D := by
        have hD_val : D = 1000000000 := rfl
        have : t * t ≤ 200000001 * 200000001 := mul_le_mul ht_ub ht_ub ht0 (by decide)
        unfold fMulHi
        have h1 : (-(D - 1)) * D ≤ -(t * t) := by nlinarith
        have h2 : -(D - 1) ≤ (-(t * t)) / D := Int.le_ediv_of_mul_le (by norm_num [D]) h1
        omega
      have harg_ge : (p.2 : ℝ) / D ≤ (1 + (t : ℝ) / D) / (1 - (t : ℝ) / D) := by
        have h1 : (t : ℝ) / D < 1 := by rw [div_lt_one hD]; exact_mod_cast ht_lt
        rw [le_div_iff₀ (by linarith)]
        rw [div_le_iff₀ (by linarith)] at ht_ge
        nlinarith
      exact le_trans (Real.log_le_log hy_r_pos harg_ge) (le_artanhHi ht0 ht_lt hrem)
    · set t := fDivLo (D - p.2) (D + p.2)
      have ht0 : 0 ≤ t := by
        show 0 ≤ fDivLo (D - p.2) (D + p.2); unfold fDivLo
        exact Int.ediv_nonneg (mul_nonneg (by omega) (by norm_num [D])) (by omega)
      have ht_le : (t : ℝ) / D ≤ (1 - (p.2 : ℝ) / D) / (1 + (p.2 : ℝ) / D) := by
        have := fDivLo_le (D - p.2) (D + p.2) (by omega)
        push_cast at this; simpa [sub_div, add_div, div_self hD.ne'] using this
      have ht_lt : t < D := by
        have : (t : ℝ) / D < 1 := lt_of_le_of_lt ht_le (by
          rw [div_lt_one (by linarith)]; linarith)
        rw [div_lt_one hD] at this; exact_mod_cast this
      have harg_le : (1 + (t : ℝ) / D) / (1 - (t : ℝ) / D) ≤ ((p.2 : ℝ) / D)⁻¹ := by
        have h1 : (t : ℝ) / D < 1 := by rw [div_lt_one hD]; exact_mod_cast ht_lt
        rw [div_le_iff₀ (by linarith)]
        rw [le_div_iff₀ (by linarith)] at ht_le
        rw [le_inv_mul_iff₀ hy_r_pos]
        nlinarith
      have hlo := artanhLo_le ht0 ht_lt
      have hlog_inv : Real.log ((1 + (t : ℝ) / D) / (1 - (t : ℝ) / D)) ≤ -Real.log ((p.2 : ℝ) / D) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (div_pos (by linarith [div_nonneg (by exact_mod_cast ht0 : (0:ℝ) ≤ t) hD.le]) (by linarith [show (t:ℝ)/D < 1 by rw [div_lt_one hD]; exact_mod_cast ht_lt])) harg_le
      push_cast; linarith
  unfold logHi; dsimp only
  push_cast at hk_ge hly_ge ⊢
  rw [add_div]; linarith

/-! ## 5. Fixed-Point Checkers for `zm`, `Z`, `z₊`, `g`, `H`, and 165-Interval Certificate -/

def zmLo (n : ℤ) : ℤ :=
  let r := n * 1000
  let r1 := D - r
  let numLo := fDivLo (100 * (9 * D / 10 - r)) (fMulHi r r1)
  let wLo := fDivLo (2 * r1) (3 * r)
  let w100Lo := fPowLo wLo 100
  (logLo numLo - logHi (D - w100Lo)) / 100

def zmHi (n : ℤ) : ℤ :=
  let r := n * 1000
  let r1 := D - r
  let numHi := fDivHi (100 * (9 * D / 10 - r)) (fMulLo r r1)
  let wHi := fDivHi (2 * r1) (3 * r)
  let w100Hi := fPowHi wHi 100
  (-((-(logHi numHi - logLo (D - w100Hi))) / 100))

def ZLo (n : ℤ) : ℤ := zmLo n + logLo ((5 * (D - n * 1000)) / 3)
def ZHi (n : ℤ) : ℤ := zmHi n + logHi (-((-(5 * (D - n * 1000))) / 3))
def zpLo (n : ℤ) : ℤ := ZLo n - logHi (-((-(5 * (n * 1000))) / 2))

def gLo (n : ℤ) : ℤ :=
  let r := n * 1000
  let r1 := D - r
  let num := D / 2 - r
  if 0 ≤ num then fDivLo num (fMulHi r r1) else fDivLo num (fMulLo r r1)

def HInt (x : ℤ) : ℤ :=
  if 2 * D / 25 ≤ x then 0
  else if 0 ≤ x then 35 * (x - 2 * D / 25)
  else 10 * (x - 2 * D / 25) - 2 * D

def okPtLo (n : ℤ) : Bool :=
  let r := n * 1000
  let r1 := D - r
  let numLo := fDivLo (100 * (9 * D / 10 - r)) (fMulHi r r1)
  let wLo := fDivLo (2 * r1) (3 * r)
  let w100Lo := fPowLo wLo 100
  400000 < n && n < 900000 &&
  0 < numLo && scaleLoOk numLo &&
  0 ≤ wLo && 0 ≤ w100Lo && w100Lo < D && scaleHiOk (D - w100Lo) &&
  scaleLoOk ((5 * r1) / 3) && scaleHiOk (-((-(5 * r)) / 2))

def okPtHi (n : ℤ) : Bool :=
  let r := n * 1000
  let r1 := D - r
  let numHi := fDivHi (100 * (9 * D / 10 - r)) (fMulLo r r1)
  let wHi := fDivHi (2 * r1) (3 * r)
  let w100Hi := fPowHi wHi 100
  400000 < n && n < 900000 &&
  0 < fMulLo r r1 && 0 < numHi && scaleHiOk numHi &&
  0 ≤ wHi && w100Hi < D && scaleLoOk (D - w100Hi) &&
  scaleHiOk (-((-(5 * r1)) / 3))

def checkInterval (a b : ℤ) : Bool :=
  a ≤ b && okPtHi a && okPtLo b &&
  162000000 ≤ gLo b + (HInt (zpLo b) + HInt (zmLo b)) / 2 - HInt (ZHi a)

def checkAll : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkInterval a b && checkAll (b :: rest)

private lemma HInt_eq (x : ℤ) : ((HInt x : ℤ) : ℝ) / D = H ((x : ℝ) / D) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have h225 : ((2 * D / 25 : ℤ) : ℝ) / D = 2 / 25 := by norm_num [D]
  unfold HInt H
  by_cases h1 : 2 * D / 25 ≤ x
  · have h1' : (2 / 25 : ℝ) ≤ (x : ℝ) / D := by rw [← h225]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hD.le
    rw [ite_eq_left h1, ite_eq_left h1']; simp
  · have h1' : ¬ ((2 / 25 : ℝ) ≤ (x : ℝ) / D) := by
      rw [← h225]; intro h; apply h1
      have hle : ((2 * D / 25 : ℤ) : ℝ) ≤ (x : ℝ) := (div_le_div_iff_of_pos_right hD).mp h
      exact_mod_cast hle
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : 0 ≤ x
    · have h2' : (0 : ℝ) ≤ (x : ℝ) / D := div_nonneg (by exact_mod_cast h2) hD.le
      rw [ite_eq_left h2, ite_eq_left h2']; push_cast; rw [← h225]; norm_num [D]; ring
    · have h2' : ¬ ((0 : ℝ) ≤ (x : ℝ) / D) := by
        intro h; apply h2
        have hle : (0 : ℝ) ≤ (x : ℝ) := by
          have := mul_nonneg h hD.le; rwa [div_mul_cancel₀ (x : ℝ) hD.ne'] at this
        exact_mod_cast hle
      rw [ite_eq_right h2, ite_eq_right h2']; push_cast; rw [← h225]; norm_num [D]; ring

lemma zmLo_le {n : ℤ} (hok : okPtLo n = true) : ((zmLo n : ℤ) : ℝ) / D ≤ zm ((n : ℝ) / 1000000) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  simp only [okPtLo, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_lo, hn_hi⟩, hnum_pos⟩, hnum_ok⟩, hw_nn⟩, hw100_nn⟩, hw100_lt⟩, hw_ok⟩, _⟩, _⟩ := hok
  set r : ℤ := n * 1000
  set r1 : ℤ := D - r
  have hD_val : D = 1000000000 := rfl
  have hn_lo_r : (400000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_lo
  have hn_hi_r : (n : ℝ) < 900000 := by exact_mod_cast hn_hi
  have hr_eq : (r : ℝ) / D = (n : ℝ) / 1000000 := by simp only [r, D]; push_cast; ring
  have hr1_eq : (r1 : ℝ) / D = 1 - (n : ℝ) / 1000000 := by simp only [r1, r, D]; push_cast; ring
  have hrr1_pos : 0 < fMulHi r r1 := by
    have h := le_fMulHi r r1
    have hp : 0 < ((r : ℝ) / D) * ((r1 : ℝ) / D) := by
      rw [hr_eq, hr1_eq]; exact mul_pos (by linarith) (by linarith)
    have h1 : 0 < ((fMulHi r r1 : ℤ) : ℝ) := by
      have := mul_pos (lt_of_lt_of_le hp h) hD
      rwa [div_mul_cancel₀ _ hD.ne'] at this
    exact_mod_cast h1
  have hnum_le : ((fDivLo (100 * (9 * D / 10 - r)) (fMulHi r r1) : ℤ) : ℝ) / D ≤
      100 * (9 / 10 - (n : ℝ) / 1000000) / (((n : ℝ) / 1000000) * (1 - (n : ℝ) / 1000000)) := by
    calc _ ≤ ((100 * (9 * D / 10 - r) : ℤ) : ℝ) / D / (((fMulHi r r1 : ℤ) : ℝ) / D) := fDivLo_le _ _ hrr1_pos
      _ ≤ _ := by
        have htop : ((100 * (9 * D / 10 - r) : ℤ) : ℝ) / D = 100 * (9 / 10 - (n : ℝ) / 1000000) := by
          simp only [D, r]; push_cast; ring
        rw [htop]
        apply div_le_div_of_nonneg_left (by linarith)
        · exact mul_pos (by linarith) (by linarith)
        · have h := le_fMulHi r r1; rwa [hr_eq, hr1_eq] at h
  have hl1 := logLo_le hnum_pos hnum_le hnum_ok
  have hw_le : ((fDivLo (2 * r1) (3 * r) : ℤ) : ℝ) / D ≤
      2 * (1 - (n : ℝ) / 1000000) / (3 * ((n : ℝ) / 1000000)) := by
    have := fDivLo_le (2 * r1) (3 * r) (by omega)
    have htop : ((2 * r1 : ℤ) : ℝ) / D = 2 * (1 - (n : ℝ) / 1000000) := by simp only [D, r1, r]; push_cast; ring
    have hbot : ((3 * r : ℤ) : ℝ) / D = 3 * ((n : ℝ) / 1000000) := by simp only [D, r]; push_cast; ring
    rwa [htop, hbot] at this
  have hw100_le := fPowLo_mono_base hw_nn hw_le (by norm_num : 100 < 1024)
  have hw_b := w_lt_one (by linarith : 2 / 5 < (n : ℝ) / 1000000) (by linarith : (n : ℝ) / 1000000 < 9 / 10)
  have h1w_pos : 0 < 1 - (2 * (1 - (n : ℝ) / 1000000) / (3 * ((n : ℝ) / 1000000))) ^ (100 : ℕ) :=
    sub_pos.mpr (pow100_lt_one hw_b.1.le hw_b.2)
  have hl2 := le_logHi (n := D - fPowLo (fDivLo (2 * r1) (3 * r)) 100) (by omega) h1w_pos
    (by
      rw [hD_val] at hw100_le ⊢
      push_cast at hw100_le ⊢
      rw [sub_div, show (1000000000 : ℝ) / 1000000000 = 1 by norm_num]
      linarith) hw_ok
  unfold zmLo zm
  have hd := int_ediv_le_real_div (logLo (fDivLo (100 * (9 * D / 10 - r)) (fMulHi r r1)) -
    logHi (D - fPowLo (fDivLo (2 * r1) (3 * r)) 100)) 100 (by norm_num)
  have h100_le := div_le_div_of_nonneg_right hd hD.le
  push_cast at h100_le ⊢
  linarith

lemma le_zmHi {n : ℤ} (hok : okPtHi n = true) : zm ((n : ℝ) / 1000000) ≤ ((zmHi n : ℤ) : ℝ) / D := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  simp only [okPtHi, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn_lo, hn_hi⟩, hrr1_pos⟩, hnum_pos⟩, hnum_ok⟩, hw_nn⟩, hw100_lt⟩, hw_ok⟩, _⟩ := hok
  set r : ℤ := n * 1000
  set r1 : ℤ := D - r
  have hD_val : D = 1000000000 := rfl
  have hn_lo_r : (400000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_lo
  have hn_hi_r : (n : ℝ) < 900000 := by exact_mod_cast hn_hi
  have hr_eq : (r : ℝ) / D = (n : ℝ) / 1000000 := by simp only [r, D]; push_cast; ring
  have hr1_eq : (r1 : ℝ) / D = 1 - (n : ℝ) / 1000000 := by simp only [r1, r, D]; push_cast; ring
  have hnum_ge : 100 * (9 / 10 - (n : ℝ) / 1000000) / (((n : ℝ) / 1000000) * (1 - (n : ℝ) / 1000000)) ≤
      ((fDivHi (100 * (9 * D / 10 - r)) (fMulLo r r1) : ℤ) : ℝ) / D := by
    calc _ ≤ ((100 * (9 * D / 10 - r) : ℤ) : ℝ) / D / (((fMulLo r r1 : ℤ) : ℝ) / D) := by
          have htop : ((100 * (9 * D / 10 - r) : ℤ) : ℝ) / D = 100 * (9 / 10 - (n : ℝ) / 1000000) := by
            simp only [D, r]; push_cast; ring
          rw [htop]
          apply div_le_div_of_nonneg_left (by linarith)
          · exact div_pos (by exact_mod_cast hrr1_pos) hD
          · have h := fMulLo_le r r1; rwa [hr_eq, hr1_eq] at h
      _ ≤ _ := le_fDivHi _ _ hrr1_pos
  have hnum_r_pos : 0 < 100 * (9 / 10 - (n : ℝ) / 1000000) / (((n : ℝ) / 1000000) * (1 - (n : ℝ) / 1000000)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hl1 := le_logHi hnum_pos hnum_r_pos hnum_ge hnum_ok
  have hw_ge : 2 * (1 - (n : ℝ) / 1000000) / (3 * ((n : ℝ) / 1000000)) ≤
      ((fDivHi (2 * r1) (3 * r) : ℤ) : ℝ) / D := by
    have := le_fDivHi (2 * r1) (3 * r) (by omega)
    have htop : ((2 * r1 : ℤ) : ℝ) / D = 2 * (1 - (n : ℝ) / 1000000) := by simp only [D, r1, r]; push_cast; ring
    have hbot : ((3 * r : ℤ) : ℝ) / D = 3 * ((n : ℝ) / 1000000) := by simp only [D, r]; push_cast; ring
    rwa [htop, hbot] at this
  have hw_b := w_lt_one (by linarith : 2 / 5 < (n : ℝ) / 1000000) (by linarith : (n : ℝ) / 1000000 < 9 / 10)
  have hw100_ge := le_fPowHi_base hw_nn hw_b.1.le hw_ge (by norm_num : 100 < 1024)
  have hl2 := logLo_le (n := D - fPowHi (fDivHi (2 * r1) (3 * r)) 100)
    (x := 1 - (2 * (1 - (n : ℝ) / 1000000) / (3 * ((n : ℝ) / 1000000))) ^ (100 : ℕ)) (by omega)
    (by
      rw [hD_val] at hw100_ge ⊢
      push_cast at hw100_ge ⊢
      rw [sub_div, show (1000000000 : ℝ) / 1000000000 = 1 by norm_num]
      linarith) hw_ok
  unfold zmHi zm
  have hd := real_div_le_int_cdiv (logHi (fDivHi (100 * (9 * D / 10 - r)) (fMulLo r r1)) -
    logLo (D - fPowHi (fDivHi (2 * r1) (3 * r)) 100)) 100 (by norm_num)
  have h100_le := div_le_div_of_nonneg_right hd hD.le
  push_cast at h100_le ⊢
  linarith

lemma ZLo_le {n : ℤ} (hok : okPtLo n = true) : ((ZLo n : ℤ) : ℝ) / D ≤ Z ((n : ℝ) / 1000000) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hzm := zmLo_le hok
  simp only [okPtLo, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hn_hi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hf_ok⟩, _⟩ := hok
  have hdiv := int_ediv_le_real_div (5 * (D - n * 1000)) 3 (by decide)
  have hf_le : (((5 * (D - n * 1000)) / 3 : ℤ) : ℝ) / D ≤ 5 * (1 - (n : ℝ) / 1000000) / 3 := by
    have := div_le_div_of_nonneg_right hdiv hD.le
    push_cast at this ⊢; linarith [show (5 * ((D : ℝ) - (n : ℝ) * 1000) / 3) / D = 5 * (1 - (n : ℝ) / 1000000) / 3 by norm_num [D]; ring]
  have hD_val : D = 1000000000 := rfl
  have hn_hi_r : (n : ℝ) < 900000 := by exact_mod_cast hn_hi
  have hpos : 0 < (5 * (D - n * 1000)) / 3 := by omega
  have hlog := logLo_le hpos hf_le hf_ok
  unfold ZLo Z; push_cast; rw [add_div]; linarith

lemma le_ZHi {n : ℤ} (hok : okPtHi n = true) : Z ((n : ℝ) / 1000000) ≤ ((ZHi n : ℤ) : ℝ) / D := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hzm := le_zmHi hok
  simp only [okPtHi, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hn_hi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hf_ok⟩ := hok
  have hD_val : D = 1000000000 := rfl
  have hn_hi_r : (n : ℝ) < 900000 := by exact_mod_cast hn_hi
  have hdiv := real_div_le_int_cdiv (5 * (D - n * 1000)) 3 (by decide)
  have hf_ge : 5 * (1 - (n : ℝ) / 1000000) / 3 ≤ ((-((-(5 * (D - n * 1000))) / 3) : ℤ) : ℝ) / D := by
    have := div_le_div_of_nonneg_right hdiv hD.le
    push_cast at this ⊢; linarith [show (5 * ((D : ℝ) - (n : ℝ) * 1000) / 3) / D = 5 * (1 - (n : ℝ) / 1000000) / 3 by norm_num [D]; ring]
  have hpos : 0 < -((-(5 * (D - n * 1000))) / 3) := by omega
  have hlog := le_logHi hpos (by linarith) hf_ge hf_ok
  unfold ZHi Z; push_cast; rw [add_div]; linarith

lemma zpLo_le {n : ℤ} (hok : okPtLo n = true) : ((zpLo n : ℤ) : ℝ) / D ≤ zp ((n : ℝ) / 1000000) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hZ := ZLo_le hok
  simp only [okPtLo, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_lo, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hf_ok⟩ := hok
  have hD_val : D = 1000000000 := rfl
  have hn_lo_r : (400000 : ℝ) < (n : ℝ) := by exact_mod_cast hn_lo
  have hdiv := real_div_le_int_cdiv (5 * (n * 1000)) 2 (by decide)
  have hf_ge : 5 * ((n : ℝ) / 1000000) / 2 ≤ ((-((-(5 * (n * 1000))) / 2) : ℤ) : ℝ) / D := by
    have := div_le_div_of_nonneg_right hdiv hD.le
    push_cast at this ⊢; linarith [show (5 * ((n : ℝ) * 1000) / 2) / D = 5 * ((n : ℝ) / 1000000) / 2 by norm_num [D]; ring]
  have hpos : 0 < -((-(5 * (n * 1000))) / 2) := by omega
  have hlog := le_logHi hpos (by linarith) hf_ge hf_ok
  unfold zpLo zp; push_cast; rw [sub_div]; linarith

lemma gLo_le {n : ℤ} (hn0 : 0 < n) (hn1 : n < 1000000) :
    ((gLo n : ℤ) : ℝ) / D ≤ g ((n : ℝ) / 1000000) := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hD_val : D = 1000000000 := rfl
  set r : ℤ := n * 1000
  set r1 : ℤ := D - r
  set num : ℤ := D / 2 - r
  have hr_eq : (r : ℝ) / D = (n : ℝ) / 1000000 := by simp only [D, r]; push_cast; ring
  have hr1_eq : (r1 : ℝ) / D = 1 - (n : ℝ) / 1000000 := by simp only [D, r1, r]; push_cast; ring
  have hnum_eq : (num : ℝ) / D = 1 / 2 - (n : ℝ) / 1000000 := by simp only [D, num, r]; push_cast; ring
  have hd_pos : 0 < ((r : ℝ) / D) * ((r1 : ℝ) / D) :=
    mul_pos (div_pos (by exact_mod_cast (by omega : 0 < r)) hD) (div_pos (by exact_mod_cast (by omega : 0 < r1)) hD)
  unfold gLo g
  dsimp only
  split_ifs with hnn
  · have hhi_pos : 0 < fMulHi r r1 := by
      have h := lt_of_lt_of_le hd_pos (le_fMulHi r r1)
      have h1 : 0 < ((fMulHi r r1 : ℤ) : ℝ) := by
        have := mul_pos h hD; rwa [div_mul_cancel₀ _ hD.ne'] at this
      exact_mod_cast h1
    calc ((fDivLo num (fMulHi r r1) : ℤ) : ℝ) / D
        ≤ ((num : ℝ) / D) / (((fMulHi r r1 : ℤ) : ℝ) / D) := fDivLo_le num _ hhi_pos
      _ ≤ ((num : ℝ) / D) / (((r : ℝ) / D) * ((r1 : ℝ) / D)) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hnn) hD.le) hd_pos (le_fMulHi r r1)
      _ = _ := by rw [hnum_eq, hr_eq, hr1_eq]
  · have hlo_pos : 0 < fMulLo r r1 := by
      unfold fMulLo
      exact Int.le_ediv_of_mul_le (by norm_num [D]) (by
        have hr_val : r = 1000 * n := by simp [r]; ring
        have hr1_val : r1 = 1000000000 - 1000 * n := by simp [r1, r, D]; ring
        rw [hr_val, hr1_val]
        nlinarith)
    calc ((fDivLo num (fMulLo r r1) : ℤ) : ℝ) / D
        ≤ ((num : ℝ) / D) / (((fMulLo r r1 : ℤ) : ℝ) / D) := fDivLo_le num _ hlo_pos
      _ ≤ ((num : ℝ) / D) / (((r : ℝ) / D) * ((r1 : ℝ) / D)) := by
          have hnum_neg : (num : ℝ) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : num ≤ 0)) hD.le
          have := div_le_div_of_nonneg_left (neg_nonneg.mpr hnum_neg) (div_pos (by exact_mod_cast hlo_pos) hD) (fMulLo_le r r1)
          rw [neg_div, neg_div] at this; linarith
      _ = _ := by rw [hnum_eq, hr_eq, hr1_eq]

lemma checkInterval_sound {a b : ℤ} (hck : checkInterval a b = true) :
    ∀ r ∈ Icc ((a : ℝ) / 1000000) ((b : ℝ) / 1000000), (162 / 1000 : ℝ) ≤ J0 r := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨hab, hoka⟩, hokb⟩, hJ⟩ := hck
  have hoka' := hoka; have hokb' := hokb
  simp only [okPtHi, Bool.and_eq_true, decide_eq_true_eq] at hoka'
  simp only [okPtLo, Bool.and_eq_true, decide_eq_true_eq] at hokb'
  have ha_lo : 2 / 5 < (a : ℝ) / 1000000 := by
    have : (400000 : ℝ) < a := by exact_mod_cast hoka'.1.1.1.1.1.1.1.1
    linarith
  have hb_hi : (b : ℝ) / 1000000 < 9 / 10 := by
    have : (b : ℝ) < 900000 := by exact_mod_cast hokb'.1.1.1.1.1.1.1.1.2
    linarith
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hdiv2 := int_ediv_le_real_div (HInt (zpLo b) + HInt (zmLo b)) 2 (by decide)
  have hJ_real : (162 / 1000 : ℝ) ≤
      g ((b : ℝ) / 1000000) + (H (zp ((b : ℝ) / 1000000)) + H (zm ((b : ℝ) / 1000000))) / 2 -
        H (Z ((a : ℝ) / 1000000)) := by
    have hg := gLo_le (n := b) (by omega) (by omega)
    have hzp := H_mono (zpLo_le hokb)
    have hzm := H_mono (zmLo_le hokb)
    have hZ := H_mono (le_ZHi hoka)
    rw [← HInt_eq] at hzp hzm hZ
    have hJ' : (162 / 1000 : ℝ) ≤ ((gLo b : ℤ) : ℝ) / D +
        (((HInt (zpLo b) + HInt (zmLo b)) / 2 : ℤ) : ℝ) / D - ((HInt (ZHi a) : ℤ) : ℝ) / D := by
      have := div_le_div_of_nonneg_right (by exact_mod_cast hJ : (162000000 : ℝ) ≤ ((gLo b + (HInt (zpLo b) + HInt (zmLo b)) / 2 - HInt (ZHi a) : ℤ) : ℝ)) hD.le
      push_cast at this; norm_num [D] at this ⊢; linarith
    have h2 : (((HInt (zpLo b) + HInt (zmLo b)) / 2 : ℤ) : ℝ) / D ≤
        (((HInt (zpLo b) : ℤ) : ℝ) / D + ((HInt (zmLo b) : ℤ) : ℝ) / D) / 2 := by
      have := div_le_div_of_nonneg_right hdiv2 hD.le
      push_cast at this ⊢; linarith
    linarith
  intro r hr
  have hr_lo : 2 / 5 < r := lt_of_lt_of_le ha_lo hr.1
  have hr_hi : r < 9 / 10 := lt_of_le_of_lt hr.2 hb_hi
  have hb_lo : 2 / 5 < (b : ℝ) / 1000000 := lt_of_lt_of_le hr_lo hr.2
  have ha_hi : (a : ℝ) / 1000000 < 9 / 10 := lt_of_le_of_lt hr.1 hr_hi
  have hg := g_antiOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr.2
  have hzp := H_mono (zp_antiOn ⟨hr_lo, hr_hi⟩ ⟨hb_lo, hb_hi⟩ hr.2)
  have hzm := H_mono (zm_antiOn ⟨hr_lo, hr_hi⟩ ⟨hb_lo, hb_hi⟩ hr.2)
  have hZ := H_mono (Z_antiOn ⟨ha_lo, ha_hi⟩ ⟨hr_lo, hr_hi⟩ hr.1)
  unfold J0; linarith

private lemma checkAll_sound :
    ∀ (pts : List ℤ), checkAll pts = true →
      ∀ (a b : ℤ), pts.head? = some a → pts.getLast? = some b → a < b →
        ∀ r ∈ Icc ((a : ℝ) / 1000000) ((b : ℝ) / 1000000), (162 / 1000 : ℝ) ≤ J0 r
  | [], _, _, _, h, _, _, _, _ => by simp at h
  | [x], _, a, b, ha, hb, hab, _, _ => by
    simp at ha hb; subst ha; subst hb; omega
  | x :: y :: rest, hck, a, b, ha, hb, hab, r, hr => by
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    simp only [checkAll, Bool.and_eq_true] at hck
    rcases rest with _ | ⟨z, rs⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb; subst hb
      exact checkInterval_sound hck.1 r hr
    · by_cases hle : r ≤ (y : ℝ) / 1000000
      · exact checkInterval_sound hck.1 r ⟨hr.1, hle⟩
      · have hyb : y < b ∨ y = b := by
          have := hr.2; have := lt_of_not_ge hle
          have : (y : ℝ) < b := by linarith
          left; exact_mod_cast this
        rcases hyb with hyb | hyb
        · exact checkAll_sound (y :: z :: rs) hck.2 y b rfl hb hyb r ⟨le_of_not_ge hle, hr.2⟩
        · subst hyb; exfalso; linarith [hr.2]

private lemma checkAll_join {xs ys : List ℤ} {m : ℤ}
    (hx : checkAll (xs ++ [m]) = true) (hy : checkAll (m :: ys) = true) :
    checkAll (xs ++ m :: ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rs⟩
    · simp only [List.cons_append, List.nil_append, checkAll, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, hy⟩
    · simp only [List.cons_append, checkAll, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

/-- Prove `checkAll certPts = true` by splitting into small chunks of 10 intervals each
    so kernel `decide` stays well under default `maxRecDepth`. -/
def c0 : List ℤ := [400020, 400345, 400695, 401357, 402486, 404082, 405866, 407524, 408920, 410047, 410941]
def c1 : List ℤ := [410941, 411645, 412198, 412632, 413311, 414919, 418753, 427981, 450667, 472144, 488566]
def c2 : List ℤ := [488566, 501599, 512240, 521123, 528673, 535186, 540875, 545898, 550374, 554390, 558023]
def c3 : List ℤ := [558023, 561331, 564361, 567150, 569729, 572124, 574357, 576447, 578409, 580257, 582003]
def c4 : List ℤ := [582003, 583657, 585227, 586722, 588148, 589512, 590819, 592073, 593279, 594441, 595563]
def c5 : List ℤ := [595563, 596647, 597697, 598715, 599704, 600665, 601601, 602514, 603405, 604276, 605128]
def c6 : List ℤ := [605128, 605963, 606782, 607586, 608377, 609155, 609922, 610678, 611424, 612162, 612891]
def c7 : List ℤ := [612891, 613613, 614329, 615039, 615744, 616444, 617140, 617833, 618524, 619213, 619900]
def c8 : List ℤ := [619900, 620587, 621274, 621961, 622649, 623339, 624031, 624726, 625424, 626126, 626832]
def c9 : List ℤ := [626832, 627544, 628261, 628985, 629716, 630455, 631203, 631960, 632727, 633505, 634295]
def c10 : List ℤ := [634295, 635098, 635914, 636745, 637591, 638454, 639335, 640235, 641155, 642097, 643062]
def c11 : List ℤ := [643062, 644052, 645069, 646114, 647189, 648296, 649438, 650617, 651835, 653095, 654401]
def c12 : List ℤ := [654401, 655755, 657161, 658623, 660145, 661732, 663389, 665121, 666934, 668835, 670831]
def c13 : List ℤ := [670831, 672930, 675141, 677474, 679939, 682548, 685314, 688252, 691378, 694709, 698266]
def c14 : List ℤ := [698266, 702069, 706143, 710513, 715208, 720259, 725698, 731560, 737881, 744695, 752035]
def c15 : List ℤ := [752035, 759930, 768400, 777450, 787065, 797207, 807802, 818734, 829843, 840924, 851737]
def c16 : List ℤ := [851737, 862023, 871524, 879998, 887224, 890000]

private lemma ck_c0 : checkAll c0 = true := by decide
private lemma ck_c1 : checkAll c1 = true := by decide
private lemma ck_c2 : checkAll c2 = true := by decide
private lemma ck_c3 : checkAll c3 = true := by decide
private lemma ck_c4 : checkAll c4 = true := by decide
private lemma ck_c5 : checkAll c5 = true := by decide
private lemma ck_c6 : checkAll c6 = true := by decide
private lemma ck_c7 : checkAll c7 = true := by decide
private lemma ck_c8 : checkAll c8 = true := by decide
private lemma ck_c9 : checkAll c9 = true := by decide
private lemma ck_c10 : checkAll c10 = true := by decide
private lemma ck_c11 : checkAll c11 = true := by decide
private lemma ck_c12 : checkAll c12 = true := by decide
private lemma ck_c13 : checkAll c13 = true := by decide
private lemma ck_c14 : checkAll c14 = true := by decide
private lemma ck_c15 : checkAll c15 = true := by decide
private lemma ck_c16 : checkAll c16 = true := by decide

theorem J0_ge_162_on_middle :
    ∀ r ∈ Icc (400020 / 1000000 : ℝ) (890000 / 1000000 : ℝ), (162 / 1000 : ℝ) ≤ J0 r := by
  intro r hr
  have cov : ∀ (pts : List ℤ) (a b : ℤ), checkAll pts = true →
      pts.head? = some a → pts.getLast? = some b → a < b →
      (a : ℝ) / 1000000 ≤ r → r ≤ (b : ℝ) / 1000000 → (162 / 1000 : ℝ) ≤ J0 r :=
    fun pts a b hck ha hb hab hlo hhi => checkAll_sound pts hck a b ha hb hab r ⟨hlo, hhi⟩
  by_cases h0 : r ≤ 410941 / 1000000; · exact cov c0 400020 410941 ck_c0 rfl rfl (by norm_num) hr.1 h0
  by_cases h1 : r ≤ 488566 / 1000000; · exact cov c1 410941 488566 ck_c1 rfl rfl (by norm_num) (le_of_not_ge h0) h1
  by_cases h2 : r ≤ 558023 / 1000000; · exact cov c2 488566 558023 ck_c2 rfl rfl (by norm_num) (le_of_not_ge h1) h2
  by_cases h3 : r ≤ 582003 / 1000000; · exact cov c3 558023 582003 ck_c3 rfl rfl (by norm_num) (le_of_not_ge h2) h3
  by_cases h4 : r ≤ 595563 / 1000000; · exact cov c4 582003 595563 ck_c4 rfl rfl (by norm_num) (le_of_not_ge h3) h4
  by_cases h5 : r ≤ 605128 / 1000000; · exact cov c5 595563 605128 ck_c5 rfl rfl (by norm_num) (le_of_not_ge h4) h5
  by_cases h6 : r ≤ 612891 / 1000000; · exact cov c6 605128 612891 ck_c6 rfl rfl (by norm_num) (le_of_not_ge h5) h6
  by_cases h7 : r ≤ 619900 / 1000000; · exact cov c7 612891 619900 ck_c7 rfl rfl (by norm_num) (le_of_not_ge h6) h7
  by_cases h8 : r ≤ 626832 / 1000000; · exact cov c8 619900 626832 ck_c8 rfl rfl (by norm_num) (le_of_not_ge h7) h8
  by_cases h9 : r ≤ 634295 / 1000000; · exact cov c9 626832 634295 ck_c9 rfl rfl (by norm_num) (le_of_not_ge h8) h9
  by_cases h10 : r ≤ 643062 / 1000000; · exact cov c10 634295 643062 ck_c10 rfl rfl (by norm_num) (le_of_not_ge h9) h10
  by_cases h11 : r ≤ 654401 / 1000000; · exact cov c11 643062 654401 ck_c11 rfl rfl (by norm_num) (le_of_not_ge h10) h11
  by_cases h12 : r ≤ 670831 / 1000000; · exact cov c12 654401 670831 ck_c12 rfl rfl (by norm_num) (le_of_not_ge h11) h12
  by_cases h13 : r ≤ 698266 / 1000000; · exact cov c13 670831 698266 ck_c13 rfl rfl (by norm_num) (le_of_not_ge h12) h13
  by_cases h14 : r ≤ 752035 / 1000000; · exact cov c14 698266 752035 ck_c14 rfl rfl (by norm_num) (le_of_not_ge h13) h14
  by_cases h15 : r ≤ 851737 / 1000000; · exact cov c15 752035 851737 ck_c15 rfl rfl (by norm_num) (le_of_not_ge h14) h15
  exact cov c16 851737 890000 ck_c16 rfl rfl (by norm_num) (le_of_not_ge h15) hr.2

/-! ## 6. Special Point Bounds (via kernel `decide`!) -/

lemma log_G0_88_gt : (-15998 / 100 : ℝ) < Real.log (G0 (88 / 100)) := by
  have hok : okPtLo 880000 = true := by decide
  have hval : (-1599800000 : ℤ) < ZLo 880000 := by decide
  have hZ := ZLo_le hok
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hr : ((880000 : ℤ) : ℝ) / 1000000 = 88 / 100 := by norm_num
  rw [hr] at hZ
  rw [log_G0_eq_100_Z (by norm_num) (by norm_num)]
  have hv : (-15998 / 10000 : ℝ) < (ZLo 880000 : ℝ) / D := by
    have := div_lt_div_of_pos_right (show (-1599800000 : ℝ) < ZLo 880000 by exact_mod_cast hval) hD
    norm_num [D] at this; linarith
  linarith

lemma log_G0_89_lt : Real.log (G0 (89 / 100)) < (-165 : ℝ) := by
  have hok : okPtHi 890000 = true := by decide
  have hval : ZHi 890000 < -1650000000 := by decide
  have hZ := le_ZHi hok
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hr : ((890000 : ℤ) : ℝ) / 1000000 = 89 / 100 := by norm_num
  rw [hr] at hZ
  rw [log_G0_eq_100_Z (by norm_num) (by norm_num)]
  have hv : (ZHi 890000 : ℝ) / D < (-165 / 100 : ℝ) := by
    have := div_lt_div_of_pos_right (show (ZHi 890000 : ℝ) < -1650000000 by exact_mod_cast hval) hD
    norm_num [D] at this; linarith
  linarith

lemma log_G0_40003_lt : Real.log (G0 (40003 / 100000)) < (998 / 100 : ℝ) := by
  have hok : okPtHi 400030 = true := by decide
  have hval : ZHi 400030 < 99800000 := by decide
  have hZ := le_ZHi hok
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hr : ((400030 : ℤ) : ℝ) / 1000000 = 40003 / 100000 := by norm_num
  rw [hr] at hZ
  rw [log_G0_eq_100_Z (by norm_num) (by norm_num)]
  have hv : (ZHi 400030 : ℝ) / D < (998 / 10000 : ℝ) := by
    have := div_lt_div_of_pos_right (show (ZHi 400030 : ℝ) < 99800000 by exact_mod_cast hval) hD
    norm_num [D] at this; linarith
  linarith

lemma log_G0_40002_gt : (1002 / 100 : ℝ) < Real.log (G0 (40002 / 100000)) := by
  have hok : okPtLo 400020 = true := by decide
  have hval : (100200000 : ℤ) < ZLo 400020 := by decide
  have hZ := ZLo_le hok
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hr : ((400020 : ℤ) : ℝ) / 1000000 = 40002 / 100000 := by norm_num
  rw [hr] at hZ
  rw [log_G0_eq_100_Z (by norm_num) (by norm_num)]
  have hv : (1002 / 10000 : ℝ) < (ZLo 400020 : ℝ) / D := by
    have := div_lt_div_of_pos_right (show (100200000 : ℝ) < ZLo 400020 by exact_mod_cast hval) hD
    norm_num [D] at this; linarith
  linarith

lemma ln6_lt : Real.log 6 < (18 / 10 : ℝ) := by
  have h1 : Real.log 6 = Real.log 3 + Real.log 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := le_ln2Hi
  have h3 := le_artanhHi (t := 500000000) (by decide) (by decide) (by decide)
  have harg : (3 : ℝ) = (1 + ((500000000 : ℤ) : ℝ) / D) / (1 - ((500000000 : ℤ) : ℝ) / D) := by norm_num [D]
  rw [← harg] at h3
  have hv2 : ln2Hi = 693147466 := rfl
  have hv3 : artanhHi 500000000 ≤ 1100000000 := by decide
  have hD : (0 : ℝ) < D := by norm_num [D]
  rw [h1]
  have h2' : Real.log 2 < 7 / 10 := by
    have : (ln2Hi : ℝ) / D < 7 / 10 := by rw [hv2]; norm_num [D]
    linarith
  have h3' : Real.log 3 ≤ 11 / 10 := by
    have := div_le_div_of_nonneg_right (show (artanhHi 500000000 : ℝ) ≤ 1100000000 by exact_mod_cast hv3) hD.le
    norm_num [D] at this; linarith
  linarith

/-! ## 7. Perturbation Bounds `(P2)` and Proposition 3 -/

private lemma pow100_sub_bounds_pos {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ (1 + x) ^ (100 : ℕ) - 1 - 100 * x ∧
    (1 + x) ^ (100 : ℕ) - 1 - 100 * x ≤ 4950 * x ^ 2 * (1 + x) ^ (98 : ℕ) := by
  -- Induction on n: (1+x)^n - 1 - n*x ≤ n*(n-1)/2 * x^2 * (1+x)^(n-2)
  have hgen : ∀ n : ℕ, 0 ≤ (1 + x) ^ n - 1 - n * x ∧
      (1 + x) ^ n - 1 - n * x ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 * (1 + x) ^ (n - 2) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rcases k with _ | m
      · simp
      · have hstep1 : (1 + x) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * x =
            (1 + x) * ((1 + x) ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℝ) * x) + ((m + 1 : ℕ) : ℝ) * x ^ 2 := by
          push_cast; ring
        have h1x : 0 ≤ 1 + x := by linarith
        constructor
        · rw [hstep1]; nlinarith [ih.1, sq_nonneg x]
        · rw [hstep1]
          cases m with
          | zero => simp; linarith [sq_nonneg x]
          | succ j =>
            have hpow1 : (1 + x) * (1 + x) ^ (j + 1 + 1 - 2) ≤ (1 + x) ^ (j + 1) := by
              rw [show j + 1 + 1 - 2 = j by omega, ← pow_succ']
            have ih2 : (1 + x) ^ (j + 2) - 1 - ((j + 2 : ℕ) : ℝ) * x ≤
                ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / 2 * x ^ 2 * (1 + x) ^ j := by
              have htmp := ih.2
              have hs1 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
              have hs2 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
              have hs3 : j + 1 + 1 - 2 = j := by omega
              have htmp' : (1 + x) ^ (j + 2) - 1 - ((j + 2 : ℕ) : ℝ) * x ≤
                  ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) / 2 * x ^ 2 * (1 + x) ^ j := by
                rw [show j + 1 + 1 = j + 2 by omega] at htmp
                simpa only [hs3] using htmp
              rwa [hs2] at htmp'
            have hpow_j : (1 + x) * (1 + x) ^ j = (1 + x) ^ (j + 1) := by ring
            have hpow2' : (1 : ℝ) ≤ (1 + x) ^ (j + 1) := one_le_pow₀ (by linarith)
            have hmul_ih := mul_le_mul_of_nonneg_left ih2 h1x
            have hx2_le : ((j + 2 : ℕ) : ℝ) * x ^ 2 ≤ ((j + 2 : ℕ) : ℝ) * x ^ 2 * (1 + x) ^ (j + 1) :=
              le_mul_of_one_le_right (by positivity) hpow2'
            calc (1 + x) * ((1 + x) ^ (j + 2) - 1 - ((j + 2 : ℕ) : ℝ) * x) + ((j + 2 : ℕ) : ℝ) * x ^ 2
                ≤ (1 + x) * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / 2 * x ^ 2 * (1 + x) ^ j) +
                    ((j + 2 : ℕ) : ℝ) * x ^ 2 * (1 + x) ^ (j + 1) := add_le_add hmul_ih hx2_le
              _ = ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / 2 * x ^ 2 * ((1 + x) * (1 + x) ^ j) +
                    ((j + 2 : ℕ) : ℝ) * x ^ 2 * (1 + x) ^ (j + 1) := by ring
              _ = ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) / 2 * x ^ 2 * (1 + x) ^ ((j + 3) - 2) := by
                  rw [hpow_j, show (j + 3) - 2 = j + 1 by omega]; push_cast; ring
  have h := hgen 100
  rw [show (100 - 2 : ℕ) = 98 by rfl] at h
  have hc : ((100 : ℕ) : ℝ) * (((100 : ℕ) : ℝ) - 1) / 2 = 4950 := by norm_num
  have h100r : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [hc, h100r] at h
  exact h

private lemma pow100_sub_bounds_neg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 100 * y - (1 - (1 - y) ^ (100 : ℕ)) ∧
    100 * y - (1 - (1 - y) ^ (100 : ℕ)) ≤ 4950 * y ^ 2 := by
  have hgen : ∀ n : ℕ, 0 ≤ (n : ℝ) * y - (1 - (1 - y) ^ n) ∧
      (n : ℝ) * y - (1 - (1 - y) ^ n) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * y ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      have hstep : (k + 1 : ℝ) * y - (1 - (1 - y) ^ (k + 1)) =
          (1 - y) * ((k : ℝ) * y - (1 - (1 - y) ^ k)) + (k : ℝ) * y ^ 2 := by ring
      have h1y : 0 ≤ 1 - y := by linarith
      constructor
      · rw [hstep]; nlinarith [ih.1, sq_nonneg y]
      · rw [hstep]
        calc (1 - y) * ((k : ℝ) * y - (1 - (1 - y) ^ k)) + (k : ℝ) * y ^ 2
            ≤ 1 * ((k : ℝ) * ((k : ℝ) - 1) / 2 * y ^ 2) + (k : ℝ) * y ^ 2 := by
              nlinarith [ih.2, mul_le_mul_of_nonneg_left ih.2 h1y, ih.1]
          _ = ((k + 1 : ℝ) * ((k + 1 : ℝ) - 1) / 2) * y ^ 2 := by ring
  have h := hgen 100
  have hc : ((100 : ℕ) : ℝ) * (((100 : ℕ) : ℝ) - 1) / 2 = 4950 := by norm_num
  have h100r : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [hc, h100r] at h
  exact h

private lemma one_sub_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    1 - (1 - y) ^ n ≤ (n : ℝ) * y := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have hstep : 1 - (1 - y) ^ (k + 1) = (1 - y) * (1 - (1 - y) ^ k) + y := by ring
    rw [hstep]
    have h1y : 0 ≤ 1 - y := by linarith
    have : 0 ≤ 1 - (1 - y) ^ k := by
      have : (1 - y) ^ k ≤ 1 := pow_le_one₀ h1y (by linarith)
      linarith
    nlinarith

private lemma pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ (n : ℝ) * x * (1 + x) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have hstep : (1 + x) ^ (m + 2) - 1 = (1 + x) * ((1 + x) ^ (m + 1) - 1) + x := by ring
      rw [hstep]
      have h1x : 0 ≤ 1 + x := by linarith
      have hpow : (1 : ℝ) ≤ (1 + x) ^ (m + 1) := one_le_pow₀ (by linarith)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmul : (1 + x) * ((1 + x) ^ (m + 1) - 1) ≤ (1 + x) * (((m + 1 : ℕ) : ℝ) * x * (1 + x) ^ m) :=
        mul_le_mul_of_nonneg_left ih h1x
      have hpow' : (1 + x) * (1 + x) ^ m = (1 + x) ^ (m + 1) := by ring
      push_cast at hmul ⊢
      calc (1 + x) * ((1 + x) ^ (m + 1) - 1) + x
          ≤ (1 + x) * (((m : ℝ) + 1) * x * (1 + x) ^ m) + x * (1 + x) ^ (m + 1) := by
            nlinarith [hmul, hx0, hpow]
        _ = ((m : ℝ) + 1) * x * ((1 + x) * (1 + x) ^ m) + x * (1 + x) ^ (m + 1) := by ring
        _ = ((m : ℝ) + 1 + 1) * x * (1 + x) ^ (m + 1) := by rw [hpow']; ring

private lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n

private lemma one_add_pow98_le_101 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10000) :
    (1 + x) ^ (98 : ℕ) ≤ 101 / 100 := by
  have hexp := one_add_pow_le_exp hx0 98
  have ht : ((98 : ℕ) : ℝ) * x ≤ 98 / 10000 := by norm_num; linarith
  have hlow : 1 - 98 / 10000 ≤ Real.exp (-(98 / 10000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(98 / 10000 : ℝ))]
  refine le_trans hexp ?_
  calc Real.exp (((98 : ℕ) : ℝ) * x)
      ≤ Real.exp (98 / 10000 : ℝ) := Real.exp_le_exp.mpr ht
    _ = (Real.exp (-(98 / 10000 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - 98 / 10000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ ≤ 101 / 100 := by norm_num

private lemma one_add_pow99_le_107 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 64 / 100000) :
    (1 + x) ^ (99 : ℕ) ≤ 107 / 100 := by
  have hexp := one_add_pow_le_exp hx0 99
  have ht : ((99 : ℕ) : ℝ) * x ≤ 64 / 1000 := by norm_num; linarith
  have hlow : 1 - 64 / 1000 ≤ Real.exp (-(64 / 1000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(64 / 1000 : ℝ))]
  refine le_trans hexp ?_
  calc Real.exp (((99 : ℕ) : ℝ) * x)
      ≤ Real.exp (64 / 1000 : ℝ) := Real.exp_le_exp.mpr ht
    _ = (Real.exp (-(64 / 1000 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - 64 / 1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ ≤ 107 / 100 := by norm_num

private lemma one_add_pow98_le_2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 200) :
    (1 + x) ^ (98 : ℕ) ≤ 2 := by
  have hexp := one_add_pow_le_exp hx0 98
  have ht : ((98 : ℕ) : ℝ) * x ≤ 1 / 2 := by norm_num; linarith
  have hlow : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  refine le_trans hexp ?_
  calc Real.exp (((98 : ℕ) : ℝ) * x)
      ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ht
    _ = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 2 := by norm_num

private lemma abs_log_1p2_div_le {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr_lo : 2 / 5 < r) (hr_hi : r ≤ 89 / 100) :
    |Real.log ((1 - p2 abar r) / (1 - r))| ≤ 5 * abar := by
  have h1r : 0 < 1 - r := by linarith
  have h1p2 : 0 < 1 - p2 abar r := by unfold p2; nlinarith
  have hle1 : (1 - p2 abar r) / (1 - r) ≤ 1 := by rw [div_le_one h1r]; unfold p2; nlinarith
  have hpos : 0 < (1 - p2 abar r) / (1 - r) := div_pos h1p2 h1r
  rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1)]
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog_inv
  have hsub : ((1 - p2 abar r) / (1 - r))⁻¹ - 1 = abar * (9 / 10 - r) / (1 - p2 abar r) := by
    rw [inv_div, div_sub_one h1p2.ne']; congr 1; unfold p2; ring
  have hfrac : (9 / 10 - r) / (1 - p2 abar r) ≤ 5 := by
    rw [div_le_iff₀ h1p2]; unfold p2; nlinarith
  have hmul : abar * (9 / 10 - r) / (1 - p2 abar r) ≤ 5 * abar := by
    rw [mul_div_assoc]; nlinarith [ha0]
  linarith

private lemma abs_sub_D0_le {a c1 c2 : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 8 / 100000)
    (hc1_pos : 0 < c1) (hc2_pos : 0 < c2) (hc1_le : c1 ≤ 5 / 4) (hc2_le : c2 ≤ 5 / 6)
    (hb2p : 0 ≤ (1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1) ∧
            (1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1) ≤ 4950 * (a * c1) ^ 2 * (1 + a * c1) ^ (98 : ℕ))
    (hb2n : 0 ≤ 100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ)) ∧
            100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ)) ≤ 4950 * (a * c2) ^ 2)
    (h101 : (1 + a * c1) ^ (98 : ℕ) ≤ 101 / 100) :
    |((1 + a * c1) ^ (100 : ℕ) - (1 - a * c2) ^ (100 : ℕ)) - 100 * a * (c1 + c2)| ≤
      (6 / 1000) * (100 * a * (c1 + c2)) := by
  have hdiff : ((1 + a * c1) ^ (100 : ℕ) - (1 - a * c2) ^ (100 : ℕ)) - 100 * a * (c1 + c2) =
      ((1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)) -
      (100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ))) := by
    generalize (1 + a * c1) ^ (100 : ℕ) = P1
    generalize (1 - a * c2) ^ (100 : ℕ) = P2
    ring
  rw [hdiff]
  have habs := calc |((1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)) -
      (100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ)))|
      ≤ |(1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)| +
        |100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ))| := abs_sub _ _
    _ = ((1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)) +
        (100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ))) := by
        rw [abs_of_nonneg hb2p.1, abs_of_nonneg hb2n.1]
  have hsq1 : (1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1) ≤
      4950 * (101 / 100) * a ^ 2 * c1 ^ 2 := by
    calc _ ≤ 4950 * (a * c1) ^ 2 * (1 + a * c1) ^ (98 : ℕ) := hb2p.2
      _ ≤ 4950 * (a * c1) ^ 2 * (101 / 100) := mul_le_mul_of_nonneg_left h101 (by positivity)
      _ = 4950 * (101 / 100) * a ^ 2 * c1 ^ 2 := by ring
  have hsq2 : 100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ)) ≤
      4950 * (101 / 100) * a ^ 2 * c2 ^ 2 := by
    calc _ ≤ 4950 * (a * c2) ^ 2 := hb2n.2
      _ = 4950 * 1 * (a * c2) ^ 2 := by ring
      _ ≤ 4950 * (101 / 100) * (a * c2) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (a * c2))
      _ = 4950 * (101 / 100) * a ^ 2 * c2 ^ 2 := by ring
  have hbound : c1 ^ 2 + c2 ^ 2 ≤ (5 / 4) * (c1 + c2) := by
    have h1 : c1 ^ 2 ≤ (5 / 4) * c1 := by
      calc c1 ^ 2 = c1 * c1 := sq c1
        _ ≤ (5 / 4) * c1 := mul_le_mul_of_nonneg_right hc1_le hc1_pos.le
    have h2 : c2 ^ 2 ≤ (5 / 4) * c2 := by
      calc c2 ^ 2 = c2 * c2 := sq c2
        _ ≤ (5 / 4) * c2 := mul_le_mul_of_nonneg_right (by linarith only [hc2_le]) hc2_pos.le
    linarith only [h1, h2]
  have hcoef : 4950 * (101 / 100) * a * (5 / 4) ≤ 6 / 1000 * 100 := by linarith only [ha1]
  have hsum : ((1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)) +
      (100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ))) ≤
      4950 * (101 / 100) * a ^ 2 * (c1 ^ 2 + c2 ^ 2) := by
    rw [mul_add]; exact add_le_add hsq1 hsq2
  calc _ ≤ _ := habs
    _ ≤ 4950 * (101 / 100) * a ^ 2 * (c1 ^ 2 + c2 ^ 2) := hsum
    _ ≤ 4950 * (101 / 100) * a ^ 2 * ((5 / 4) * (c1 + c2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (4950 * (101 / 100) * a * (5 / 4)) * (a * (c1 + c2)) := by ring
    _ ≤ (6 / 1000 * 100) * (a * (c1 + c2)) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg ha0.le (by linarith only [hc1_pos, hc2_pos]))
    _ = (6 / 1000) * (100 * a * (c1 + c2)) := by ring

private lemma A2_le_two_D0 {a c1 c2 : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 8 / 100000)
    (hc1_pos : 0 < c1) (hc2_pos : 0 < c2) (hc1_le : c1 ≤ 5 / 4)
    (hb2p : (1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1) ≤ 4950 * (a * c1) ^ 2 * (1 + a * c1) ^ (98 : ℕ))
    (hb2n : 0 ≤ 100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ)))
    (h98 : (1 + a * c1) ^ (98 : ℕ) ≤ 2) :
    (1 + a * c1) ^ (100 : ℕ) - (1 - a * c2) ^ (100 : ℕ) ≤ 2 * (100 * a * (c1 + c2)) := by
  have hdiff : (1 + a * c1) ^ (100 : ℕ) - (1 - a * c2) ^ (100 : ℕ) =
      100 * a * (c1 + c2) +
      ((1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1)) -
      (100 * (a * c2) - (1 - (1 - a * c2) ^ (100 : ℕ))) := by
    generalize (1 + a * c1) ^ (100 : ℕ) = P1
    generalize (1 - a * c2) ^ (100 : ℕ) = P2
    ring
  have he1_le : (1 + a * c1) ^ (100 : ℕ) - 1 - 100 * (a * c1) ≤ 9900 * a ^ 2 * c1 ^ 2 := by
    calc _ ≤ 4950 * (a * c1) ^ 2 * (1 + a * c1) ^ (98 : ℕ) := hb2p
      _ ≤ 4950 * (a * c1) ^ 2 * 2 := mul_le_mul_of_nonneg_left h98 (by positivity)
      _ = 9900 * a ^ 2 * c1 ^ 2 := by ring
  have hac1_le : a * c1 ≤ 100 / 9900 := by
    calc a * c1 ≤ (8 / 100000) * (5 / 4) :=
          mul_le_mul ha1 hc1_le hc1_pos.le (by norm_num)
      _ ≤ 100 / 9900 := by norm_num
  have hrem : 9900 * a ^ 2 * c1 ^ 2 ≤ 100 * a * c1 := by
    calc 9900 * a ^ 2 * c1 ^ 2 = (9900 * (a * c1)) * (a * c1) := by ring
      _ ≤ (9900 * (100 / 9900)) * (a * c1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hac1_le (by norm_num))
            (mul_nonneg ha0.le hc1_pos.le)
      _ = 100 * a * c1 := by ring
  have hc2_nn : 0 ≤ 100 * a * c2 := mul_nonneg (mul_nonneg (by norm_num) ha0.le) hc2_pos.le
  linarith only [hdiff, he1_le, hrem, hb2n, hc2_nn]

set_option maxHeartbeats 1200000 in
/-- `(P2)`: Perturbation factor `ε(r, v, abar)` satisfies `|ln(1 + ε)| ≤ 16/1000`
    and `exp(100 z) = G0 r * (1 + ε)` whenever `Psi z v abar r = 0`. -/
lemma psi_perturbation {z v abar r : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 10000)
    (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr_lo : 2 / 5 < r) (hr_hi : r ≤ 89 / 100)
    (hPsi : Psi z v abar r = 0) :
    |100 * z - Real.log (G0 r)| ≤ 16 / 1000 := by
  have hr_pos : 0 < r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hu_gt : 1 < 3 / 5 / (1 - r) := by rw [one_lt_div h1r_pos]; linarith
  have hw_lt : 2 / 5 / r < 1 := by rw [div_lt_one hr_pos]; linarith
  have hden_pos : 0 < (3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ) :=
    sub_pos.mpr (lt_trans (pow100_lt_one (by positivity) hw_lt) (one_lt_pow100 hu_gt))
  set A2 := (p2 abar r / r) ^ (100 : ℕ) - ((1 - p2 abar r) / (1 - r)) ^ (100 : ℕ)
  set A1 := ((1 - p1 abar r) / (1 - r)) ^ (100 : ℕ) - (p1 abar r / r) ^ (100 : ℕ)
  set D0 := 100 * abar * ((9 / 10 - r) / (r * (1 - r)))
  have hD0_pos : 0 < D0 := by
    unfold D0; exact mul_pos (mul_pos (by norm_num) ha0) (div_pos (by linarith) (mul_pos hr_pos h1r_pos))
  -- Rewrite Psi = 0 as exp(100 z) = G0 r * ((A2 - v * A1) / D0)
  have hratio_eq : Real.exp (100 * z) = G0 r * ((A2 - v * A1) / D0) := by
    have h1 : abar * Real.exp (100 * z) * ((3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ)) =
        A2 - v * A1 := by
      unfold Psi at hPsi; unfold A2 A1; linarith
    have hden_ne : (3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ) ≠ 0 := hden_pos.ne'
    have hr9 : 9 / 10 - r ≠ 0 := by linarith
    have hG0_mul : G0 r * ((A2 - v * A1) / D0) =
        (A2 - v * A1) / (abar * ((3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ))) := by
      unfold G0 D0
      field_simp [ha0.ne', hr_pos.ne', h1r_pos.ne', hden_ne, hr9]
      exact mul_div_mul_left _ _ (show 9 - 10 * r ≠ 0 by linarith)
    rw [hG0_mul, eq_div_iff (mul_ne_zero ha0.ne' hden_ne)]
    linarith [h1]
  -- Bound |A2 / D0 - 1| ≤ 6/1000
  set c1 := (9 / 10 - r) / r
  set c2 := (9 / 10 - r) / (1 - r)
  have hc1_pos : 0 < c1 := div_pos (by linarith) hr_pos
  have hc2_pos : 0 < c2 := div_pos (by linarith) h1r_pos
  have hc1_le : c1 ≤ 5 / 4 := by unfold c1; rw [div_le_iff₀ hr_pos]; linarith
  have hc2_le : c2 ≤ 5 / 6 := by unfold c2; rw [div_le_iff₀ h1r_pos]; linarith
  have hp2_div : p2 abar r / r = 1 + abar * c1 := by
    unfold p2 c1; field_simp [hr_pos.ne']; ring
  have h1p2_div : (1 - p2 abar r) / (1 - r) = 1 - abar * c2 := by
    unfold p2 c2; field_simp [h1r_pos.ne']; ring
  have hac1_le : abar * c1 ≤ 1 / 10000 := by nlinarith
  have hac2_le : abar * c2 ≤ 1 := by nlinarith
  have hb2p := pow100_sub_bounds_pos (mul_nonneg ha0.le hc1_pos.le)
  have hb2n := pow100_sub_bounds_neg (mul_nonneg ha0.le hc2_pos.le) hac2_le
  have h101 : (1 + abar * c1) ^ (98 : ℕ) ≤ 101 / 100 :=
    one_add_pow98_le_101 (mul_nonneg ha0.le hc1_pos.le) hac1_le
  have hD0_eq : D0 = 100 * abar * (c1 + c2) := by
    unfold D0 c1 c2; field_simp [hr_pos.ne', h1r_pos.ne']; ring
  have hA2_err : |A2 - D0| ≤ (6 / 1000) * D0 := by
    unfold A2
    rw [hp2_div, h1p2_div, hD0_eq]
    exact abs_sub_D0_le ha0 ha1 hc1_pos hc2_pos hc1_le hc2_le hb2p hb2n h101
  -- Bound 0 ≤ v * A1 / D0 ≤ 8/1000 * 107/100
  set d1 := (r - 1 / 10) / r
  set d2 := (r - 1 / 10) / (1 - r)
  have hd1_pos : 0 < d1 := div_pos (by linarith) hr_pos
  have hd2_pos : 0 < d2 := div_pos (by linarith) h1r_pos
  have hd2_le : d2 ≤ 8 := by unfold d2; rw [div_le_iff₀ h1r_pos]; linarith
  have hp1_div : p1 abar r / r = 1 - abar * d1 := by
    unfold p1 d1; field_simp [hr_pos.ne']; ring
  have h1p1_div : (1 - p1 abar r) / (1 - r) = 1 + abar * d2 := by
    unfold p1 d2; field_simp [h1r_pos.ne']; ring
  have had1_le : abar * d1 ≤ 1 := by
    have hd1_le : d1 ≤ 1 := by unfold d1; rw [div_le_one hr_pos]; linarith
    calc abar * d1 ≤ abar * 1 := mul_le_mul_of_nonneg_left hd1_le ha0.le
      _ = abar := mul_one _
      _ ≤ 1 := by linarith only [ha1]
  have had2_le : abar * d2 ≤ 64 / 100000 := by
    calc abar * d2 ≤ (8 / 100000) * 8 := mul_le_mul ha1 hd2_le hd2_pos.le (by norm_num)
      _ = 64 / 100000 := by norm_num
  have h107 : (1 + abar * d2) ^ (99 : ℕ) ≤ 107 / 100 :=
    one_add_pow99_le_107 (mul_nonneg ha0.le hd2_pos.le) had2_le
  have hA1_nn : 0 ≤ A1 := by
    unfold A1; rw [hp1_div, h1p1_div]
    have hprod2 : 0 ≤ abar * d2 := mul_nonneg ha0.le hd2_pos.le
    have hprod1 : 0 ≤ abar * d1 := mul_nonneg ha0.le hd1_pos.le
    have h1 : 1 ≤ (1 + abar * d2) ^ (100 : ℕ) := one_le_pow₀ (by linarith only [hprod2])
    have h2 : (1 - abar * d1) ^ (100 : ℕ) ≤ 1 :=
      pow_le_one₀ (by linarith only [had1_le]) (by linarith only [hprod1])
    exact sub_nonneg.mpr (le_trans h2 h1)
  have hA1_le : A1 ≤ (107 / 100) * (100 * abar * ((r - 1 / 10) / (r * (1 - r)))) := by
    have h1 := pow_sub_one_le (mul_nonneg ha0.le hd2_pos.le) 100
    have h2 := one_sub_pow_le (mul_nonneg ha0.le hd1_pos.le) had1_le 100
    have hsum : d1 + d2 = (r - 1 / 10) / (r * (1 - r)) := by
      unfold d1 d2; field_simp [hr_pos.ne', h1r_pos.ne']; ring
    unfold A1; rw [hp1_div, h1p1_div]
    have h1' : (1 + abar * d2) ^ (100 : ℕ) - 1 ≤ (107 / 100) * (100 * abar * d2) := by
      calc (1 + abar * d2) ^ (100 : ℕ) - 1
          ≤ (100 : ℝ) * (abar * d2) * (1 + abar * d2) ^ (99 : ℕ) := by simpa using h1
        _ ≤ (100 : ℝ) * (abar * d2) * (107 / 100) :=
            mul_le_mul_of_nonneg_left h107 (mul_nonneg (by norm_num) (mul_nonneg ha0.le hd2_pos.le))
        _ = (107 / 100) * (100 * abar * d2) := by ring
    have h2' : 1 - (1 - abar * d1) ^ (100 : ℕ) ≤ (107 / 100) * (100 * abar * d1) := by
      have h2s : 1 - (1 - abar * d1) ^ (100 : ℕ) ≤ 100 * abar * d1 := by
        simpa [mul_assoc] using h2
      have hnn : 0 ≤ 100 * abar * d1 := mul_nonneg (mul_nonneg (by norm_num) ha0.le) hd1_pos.le
      exact le_trans h2s (le_mul_of_one_le_left hnn (by norm_num))
    rw [← hsum]
    calc ((1 + abar * d2) ^ (100 : ℕ) - (1 - abar * d1) ^ (100 : ℕ))
        = ((1 + abar * d2) ^ (100 : ℕ) - 1) + (1 - (1 - abar * d1) ^ (100 : ℕ)) := by
            generalize (1 + abar * d2) ^ (100 : ℕ) = Q1
            generalize (1 - abar * d1) ^ (100 : ℕ) = Q2
            ring
      _ ≤ (107 / 100) * (100 * abar * d2) + (107 / 100) * (100 * abar * d1) :=
            add_le_add h1' h2'
      _ = (107 / 100) * (100 * abar * (d1 + d2)) := by ring
  have hvA1_le : v * A1 ≤ (107 / 100) * (8 / 1000) * D0 := by
    have hfrac : v * ((r - 1 / 10) / (r * (1 - r))) ≤ (8 / 1000) * ((9 / 10 - r) / (r * (1 - r))) := by
      have : r - 1 / 10 ≤ 80 * (9 / 10 - r) := by linarith
      have hd : 0 < r * (1 - r) := mul_pos hr_pos h1r_pos
      calc v * ((r - 1 / 10) / (r * (1 - r)))
          ≤ (1 / 10000) * ((80 * (9 / 10 - r)) / (r * (1 - r))) :=
            mul_le_mul hv1 (div_le_div_of_nonneg_right this hd.le) (div_nonneg (by linarith) hd.le) (by norm_num)
        _ = (8 / 1000) * ((9 / 10 - r) / (r * (1 - r))) := by ring
    unfold D0
    calc v * A1 ≤ v * ((107 / 100) * (100 * abar * ((r - 1 / 10) / (r * (1 - r))))) :=
          mul_le_mul_of_nonneg_left hA1_le hv0
      _ = (107 / 100) * (100 * abar) * (v * ((r - 1 / 10) / (r * (1 - r)))) := by ring
      _ ≤ (107 / 100) * (100 * abar) * ((8 / 1000) * ((9 / 10 - r) / (r * (1 - r)))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring
  -- Combine: |ratio - 1| ≤ 0.015, hence |log ratio| ≤ 0.016
  set ratio := (A2 - v * A1) / D0
  have hrat_err : |ratio - 1| ≤ 15 / 1000 := by
    have : ratio - 1 = ((A2 - D0) - v * A1) / D0 := by
      unfold ratio; field_simp [hD0_pos.ne']; exact sub_right_comm A2 (v * A1) D0
    rw [this, abs_div, abs_of_pos hD0_pos, div_le_iff₀ hD0_pos]
    calc |(A2 - D0) - v * A1| ≤ |A2 - D0| + |v * A1| := abs_sub _ _
      _ = |A2 - D0| + v * A1 := by rw [abs_of_nonneg (mul_nonneg hv0 hA1_nn)]
      _ ≤ (6 / 1000) * D0 + (107 / 100) * (8 / 1000) * D0 := add_le_add hA2_err hvA1_le
      _ ≤ (15 / 1000) * D0 := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by norm_num) hD0_pos.le
  have hrat_pos : 0 < ratio := by
    have hlo := (abs_le.mp hrat_err).1; linarith only [hlo]
  have hlog_eq : 100 * z - Real.log (G0 r) = Real.log ratio := by
    have hlog := congrArg Real.log hratio_eq
    rw [Real.log_exp, Real.log_mul (G0_pos hr_lo (by linarith only [hr_hi])).ne' hrat_pos.ne'] at hlog
    linarith only [hlog]
  rw [hlog_eq, abs_le]
  have ⟨hrlo, hrhi⟩ := abs_le.mp hrat_err
  constructor
  · have hli := Real.log_le_sub_one_of_pos (inv_pos.mpr hrat_pos)
    rw [Real.log_inv] at hli
    have hinv : ratio⁻¹ - 1 ≤ 16 / 1000 := by
      rw [show ratio⁻¹ - 1 = (1 - ratio) / ratio by field_simp [hrat_pos.ne'], div_le_iff₀ hrat_pos]
      linarith only [hrlo]
    linarith only [hli, hinv]
  · have hls := Real.log_le_sub_one_of_pos hrat_pos
    linarith only [hls, hrhi]

set_option maxHeartbeats 600000 in
private lemma psi_r_le_89 {z v abar r : ℝ}
    (hv0 : 0 ≤ v) (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr_lo : 2 / 5 < r) (hr_hi : r < 9 / 10)
    (hPsi : Psi z v abar r = 0) (hz : -8 / 5 < z) :
    r ≤ 89 / 100 := by
  by_contra hgt; push Not at hgt
  have h1r : 0 < 1 - r := by linarith
  have hG_r_lt : Real.log (G0 r) < -165 := by
    have := log_G0_diff_ge (by norm_num : 2 / 5 < (89 / 100 : ℝ)) hgt.le hr_hi
    linarith [log_G0_89_lt]
  set c1 := (9 / 10 - r) / r
  set c2 := (9 / 10 - r) / (1 - r)
  have hc1_pos : 0 < c1 := div_pos (by linarith) (by linarith)
  have hc2_pos : 0 < c2 := div_pos (by linarith) h1r
  have hc1_le : c1 ≤ 5 / 4 := by unfold c1; rw [div_le_iff₀ (by linarith)]; linarith
  have hc2_le : c2 ≤ 5 / 6 := by unfold c2; rw [div_le_iff₀ h1r]; linarith
  have hp2_div : p2 abar r / r = 1 + abar * c1 := by unfold p2 c1; field_simp [show r ≠ 0 by linarith]; ring
  have h1p2_div : (1 - p2 abar r) / (1 - r) = 1 - abar * c2 := by unfold p2 c2; field_simp [h1r.ne']; ring
  have hb2p := pow100_sub_bounds_pos (mul_nonneg ha0.le hc1_pos.le)
  have hb2n := pow100_sub_bounds_neg (mul_nonneg ha0.le hc2_pos.le) (by nlinarith)
  have hA1_nn : 0 ≤ ((1 - p1 abar r) / (1 - r)) ^ (100 : ℕ) - (p1 abar r / r) ^ (100 : ℕ) := by
    have hprod_nn : 0 ≤ abar * (r - 1 / 10) := mul_nonneg ha0.le (by linarith)
    have hprod_le : abar * (r - 1 / 10) ≤ 8 / 100000 := by
      have : r - 1 / 10 ≤ 1 := by linarith
      calc abar * (r - 1 / 10) ≤ abar * 1 := mul_le_mul_of_nonneg_left this ha0.le
        _ = abar := mul_one _
        _ ≤ 8 / 100000 := ha1
    have h1 : 1 ≤ (1 - p1 abar r) / (1 - r) := by
      rw [one_le_div h1r]; unfold p1; linarith only [hprod_nn]
    have h2 : p1 abar r / r ≤ 1 := by
      rw [div_le_one (by linarith : 0 < r)]; unfold p1; linarith only [hprod_nn]
    have h3 : 0 ≤ p1 abar r / r := by
      apply div_nonneg _ (by linarith : 0 ≤ r); unfold p1; linarith only [hr_lo, hprod_le]
    linarith only [one_le_pow₀ h1 (n := 100), pow_le_one₀ h3 h2 (n := 100)]
  have h98 : (1 + abar * c1) ^ (98 : ℕ) ≤ 2 :=
    one_add_pow98_le_2 (mul_nonneg ha0.le hc1_pos.le) (by nlinarith)
  have hA2_le : (p2 abar r / r) ^ (100 : ℕ) - ((1 - p2 abar r) / (1 - r)) ^ (100 : ℕ) ≤
      2 * (100 * abar * (c1 + c2)) := by
    rw [hp2_div, h1p2_div]
    exact A2_le_two_D0 ha0 ha1 hc1_pos hc2_pos hc1_le hb2p.2 hb2n.1 h98
  have hratio_le : Real.exp (100 * z) ≤ 2 * G0 r := by
    unfold Psi at hPsi
    have hu : 1 < 3 / 5 / (1 - r) := by rw [one_lt_div h1r]; linarith
    have hw1 : 2 / 5 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hden : 0 < (3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ) :=
      sub_pos.mpr (lt_trans (pow100_lt_one (by positivity) hw1) (one_lt_pow100 hu))
    have hD0_eq : 100 * abar * ((9 / 10 - r) / (r * (1 - r))) = 100 * abar * (c1 + c2) := by
      unfold c1 c2; field_simp [show r ≠ 0 by linarith, h1r.ne']; ring
    have hvA1_nn : 0 ≤ v * (((1 - p1 abar r) / (1 - r)) ^ (100 : ℕ) - (p1 abar r / r) ^ (100 : ℕ)) :=
      mul_nonneg hv0 hA1_nn
    have h1 : abar * Real.exp (100 * z) * ((3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ)) ≤
        2 * (100 * abar * (c1 + c2)) := by linarith only [hPsi, hvA1_nn, hA2_le]
    rw [← hD0_eq] at h1
    have hD0_pos : 0 < 100 * abar * ((9 / 10 - r) / (r * (1 - r))) :=
      mul_pos (mul_pos (by norm_num) ha0) (div_pos (by linarith) (mul_pos (by linarith) h1r))
    have hG0_mul : 2 * G0 r = 2 * (100 * abar * ((9 / 10 - r) / (r * (1 - r)))) /
        (abar * ((3 / 5 / (1 - r)) ^ (100 : ℕ) - (2 / 5 / r) ^ (100 : ℕ))) := by
      unfold G0
      field_simp [ha0.ne', show r ≠ 0 by linarith, h1r.ne', hden.ne', show 9 / 10 - r ≠ 0 by linarith]
    rw [hG0_mul, le_div_iff₀ (mul_pos ha0 hden)]
    linarith only [h1]
  have hlog_le : 100 * z ≤ Real.log 2 + Real.log (G0 r) := by
    have := Real.log_le_log (Real.exp_pos _) hratio_le
    rwa [Real.log_exp, Real.log_mul (by norm_num) (G0_pos hr_lo hr_hi).ne'] at this
  have hln2_lt : (ln2Hi : ℝ) / D < 7 / 10 := by norm_num [ln2Hi, D]
  linarith [hlog_le, hG_r_lt, le_ln2Hi, hln2_lt]

set_option maxHeartbeats 400000 in
/-- **Main Theorem (Proposition 3 of `PROOF.md`).**
    For every `z ∈ ℝ`, `v ∈ [0, 10⁻⁴]`, `abar ∈ (0, 8 × 10⁻⁵]`, and `r ∈ (2/5, 9/10)`
    solving `Psi z v abar r = 0`, we have `J z v abar r ≥ 1 / 8`. -/
theorem proposition_3 (z v abar r : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 10000)
    (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr_lo : 2 / 5 < r) (hr_hi : r < 9 / 10)
    (hPsi : Psi z v abar r = 0) :
    1 / 8 ≤ J z v abar r := by
  have hp2_lo : 2 / 5 < p2 abar r := by unfold p2; nlinarith
  have hp2_hi : p2 abar r < 9 / 10 := by unfold p2; nlinarith
  have hp2_ge_r : r ≤ p2 abar r := by unfold p2; nlinarith
  by_cases hL : z ≤ -8 / 5
  · -- Left tail: z ≤ -1.60 => r > 0.88
    have hr_gt88 : 88 / 100 < r := by
      by_contra hle; push Not at hle
      have hpert := psi_perturbation hv0 hv1 ha0 ha1 hr_lo (by linarith) hPsi
      have hG_ge : Real.log (G0 (88 / 100)) ≤ Real.log (G0 r) := by
        have := log_G0_diff_ge hr_lo hle (by norm_num); linarith
      linarith [(abs_le.mp hpert).1, log_G0_88_gt]
    have hzd_le : z - Real.log ((1 - p2 abar r) / (3 / 5)) ≤ 7 / 25 := by
      have h1 : (1 / 6 : ℝ) ≤ (1 - p2 abar r) / (3 / 5) := by linarith
      have h2 : -Real.log 6 ≤ Real.log ((1 - p2 abar r) / (3 / 5)) := by
        rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
      linarith [ln6_lt]
    have hzu_le : z - Real.log (p2 abar r / (2 / 5)) ≤ 7 / 25 := by
      have h1 : 1 < p2 abar r / (2 / 5) := by linarith
      have h2 : 0 ≤ Real.log (p2 abar r / (2 / 5)) := Real.log_nonneg h1.le
      linarith
    have hHz := H_eq_deep (show z < 0 by linarith)
    have hHu := H_ge_deep hzu_le
    have hHd := H_ge_deep hzd_le
    have hlog_sum : Real.log (p2 abar r / (2 / 5)) + Real.log ((1 - p2 abar r) / (3 / 5)) =
        Real.log (p2 abar r * (1 - p2 abar r)) - Real.log (6 / 25) := by
      have hp_pos : 0 < p2 abar r * (1 - p2 abar r) := mul_pos (by linarith) (by linarith)
      rw [← Real.log_mul (by linarith : p2 abar r / (2 / 5) ≠ 0) (by linarith : (1 - p2 abar r) / (3 / 5) ≠ 0),
          ← Real.log_div hp_pos.ne' (by norm_num : (6 / 25 : ℝ) ≠ 0)]
      congr 1; ring
    have hp2_prod : p2 abar r * (1 - p2 abar r) ≤ r * (1 - r) := by nlinarith
    have hlog_mono : Real.log (p2 abar r * (1 - p2 abar r)) ≤ Real.log (r * (1 - r)) :=
      Real.log_le_log (mul_pos (by linarith) (by linarith)) hp2_prod
    have hJ_ge_h : g r - 5 * Real.log (r * (1 - r) / (6 / 25)) ≤ J z v abar r := by
      have hratio : Real.log (r * (1 - r)) - Real.log (6 / 25) = Real.log (r * (1 - r) / (6 / 25)) := by
        rw [Real.log_div (mul_pos (by linarith) (by linarith)).ne' (by norm_num)]
      unfold J; linarith [hHz, hHu, hHd, hlog_sum, hlog_mono, hratio]
    have hmin_ge : (1 / 8 : ℝ) ≤ g r - 5 * Real.log (r * (1 - r) / (6 / 25)) := by
      -- Split [0.88, 0.90] into 4 subintervals of width 0.005 (margin > 0.25 on each!).
      have hsub : ∀ (a b : ℝ) (lo_log : ℝ) (t : ℝ),
          88 / 100 ≤ a → a ≤ r → r ≤ b → b ≤ 9 / 10 →
          0 ≤ t → t < 1 →
          (1 + t) / (1 - t) = (6 / 25) / (a * (1 - a)) →
          lo_log ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) →
          1 / 8 ≤ g b + 5 * lo_log →
          1 / 8 ≤ g r - 5 * Real.log (r * (1 - r) / (6 / 25)) := by
        intro a b lo_log t ha har hrb hb ht0 ht1 harg hlo_t hfin
        have hg_b : g b ≤ g r := g_antiOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hrb
        have hprod_le : r * (1 - r) ≤ a * (1 - a) := by nlinarith
        have hlog_inv : lo_log ≤ Real.log ((6 / 25) / (a * (1 - a))) := by
          rw [← harg]; exact le_trans hlo_t (artanh_lo_le ht0 ht1)
        have hlog_le : Real.log (r * (1 - r) / (6 / 25)) ≤ -lo_log := by
          have h1 := Real.log_le_log (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))
            (div_le_div_of_nonneg_right hprod_le (by norm_num : (0 : ℝ) ≤ 6 / 25))
          have h2 : Real.log (a * (1 - a) / (6 / 25)) = -Real.log ((6 / 25) / (a * (1 - a))) := by
            rw [← Real.log_inv, inv_div]
          linarith
        linarith
      by_cases h1 : r ≤ 885 / 1000
      · exact hsub (88/100) (885/1000) (82/100) (7/18) (by norm_num) hr_gt88.le h1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold g; norm_num)
      · push Not at h1
        by_cases h2 : r ≤ 890 / 1000
        · exact hsub (885/1000) (890/1000) (857/1000) (1843/4557) (by norm_num) h1.le h2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold g; norm_num)
        · push Not at h2
          by_cases h3 : r ≤ 895 / 1000
          · exact hsub (890/1000) (895/1000) (896/1000) (1421/3379) (by norm_num) h2.le h3 (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold g; norm_num)
          · push Not at h3
            exact hsub (895/1000) (9/10) (937/1000) (1947/4453) (by norm_num) h3.le hr_hi.le (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold g; norm_num)
    linarith [hJ_ge_h, hmin_ge]
  · push Not at hL
    by_cases hR : 1 / 10 ≤ z
    · -- Right tail: z ≥ 0.10 => r < 0.40003 => z_u, z_d ≥ 0.08 => J = g r ≥ g(0.40003) > 1/8
      have hr_lt : r < 40003 / 100000 := by
        by_contra hge; push Not at hge
        have hlt89 : r ≤ 89 / 100 := psi_r_le_89 hv0 ha0 ha1 hr_lo hr_hi hPsi hL
        have hpert := psi_perturbation hv0 hv1 ha0 ha1 hr_lo hlt89 hPsi
        have hG_le : Real.log (G0 r) ≤ Real.log (G0 (40003 / 100000)) := by
          have := log_G0_diff_ge (by norm_num) hge (by linarith); linarith
        linarith [(abs_le.mp hpert).2, log_G0_40003_lt]
      have hp2_lt : p2 abar r < 40007 / 100000 := by unfold p2; nlinarith
      have hzu_ge : 2 / 25 ≤ z - Real.log (p2 abar r / (2 / 5)) := by
        have h1 : Real.log (p2 abar r / (2 / 5)) ≤ p2 abar r / (2 / 5) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) (by norm_num))
        linarith
      have hzd_ge : 2 / 25 ≤ z - Real.log ((1 - p2 abar r) / (3 / 5)) := by
        have h1 : (1 - p2 abar r) / (3 / 5) ≤ 1 := by linarith
        have h2 : Real.log ((1 - p2 abar r) / (3 / 5)) ≤ 0 := Real.log_nonpos (by linarith) h1
        linarith
      have hz_ge : 2 / 25 ≤ z := by linarith
      unfold J; dsimp only
      rw [H_eq_zero_of_ge hzu_ge, H_eq_zero_of_ge hzd_ge, H_eq_zero_of_ge hz_ge]
      have hg_ge : g (40003 / 100000) ≤ g r :=
        g_antiOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hr_lt.le
      have hg_val : (1 / 8 : ℝ) ≤ g (40003 / 100000) := by unfold g; norm_num
      linarith
    · push Not at hR
      -- Middle region: z ∈ (-8/5, 1/10)
      -- First prove r ≤ 89/100 (same 1-line upper bound as right tail)
      have hr_le89 : r ≤ 89 / 100 := psi_r_le_89 hv0 ha0 ha1 hr_lo hr_hi hPsi hL
      have hpert := psi_perturbation hv0 hv1 ha0 ha1 hr_lo hr_le89 hPsi
      -- Prove r ∈ [400020/10^6, 890000/10^6]
      have hr_ge40002 : 400020 / 1000000 ≤ r := by
        by_contra hlt; push Not at hlt
        have hG_ge := log_G0_diff_ge hr_lo hlt.le (by norm_num)
        linarith [(abs_le.mp hpert).1, log_G0_40002_gt]
      -- Apply the 165-interval certificate directly at r!
      -- WAIT A SECOND! Because |100 z - 100 Z(r)| ≤ 0.016, we have |z - Z(r)| ≤ 0.00016!!
      -- We don't even NEED to find r₀(z)!! Just compare J(z, v, abar, r) directly to J₀(r)!!
      have hJ0 : (162 / 1000 : ℝ) ≤ J0 r :=
        J0_ge_162_on_middle r ⟨hr_ge40002, by linarith⟩
      have hz_diff : |z - Z r| ≤ 16 / 100000 := by
        rw [log_G0_eq_100_Z hr_lo hr_hi] at hpert
        have : |100 * (z - Z r)| ≤ 16 / 1000 := by simpa [mul_sub] using hpert
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at this
        linarith
      -- |z_u - zp r| ≤ |z - Z r| + |log(p2/r)| ≤ 0.00016 + 2.5 * 0.5 * abar
      have hzu_diff : |(z - Real.log (p2 abar r / (2 / 5))) - zp r| ≤ 16 / 100000 + 5 / 4 * abar := by
        have hrew : (z - Real.log (p2 abar r / (2 / 5))) - zp r =
            (z - Z r) - Real.log (p2 abar r / r) := by
          unfold zp
          have h1 : Real.log (p2 abar r / (2 / 5)) - Real.log (5 * r / 2) = Real.log (p2 abar r / r) := by
            rw [← Real.log_div (div_pos (by linarith) (by norm_num)).ne' (div_pos (by linarith) (by norm_num)).ne']
            congr 1; field_simp [show r ≠ 0 by linarith]
          linarith
        rw [hrew]
        have hlog_p2 : |Real.log (p2 abar r / r)| ≤ 5 / 4 * abar := by
          have hge1 : 1 ≤ p2 abar r / r := by rw [one_le_div (by linarith)]; exact hp2_ge_r
          rw [abs_of_nonneg (Real.log_nonneg hge1)]
          have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < p2 abar r) (by linarith : 0 < r))
          have hsub : p2 abar r / r - 1 = abar * (9 / 10 - r) / r := by unfold p2; field_simp [show r ≠ 0 by linarith]; ring
          rw [hsub] at hle
          have hfrac : (9 / 10 - r) / r ≤ 5 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
          have hmul : abar * (9 / 10 - r) / r ≤ 5 / 4 * abar := by rw [mul_div_assoc]; nlinarith [ha0]
          linarith
        calc |(z - Z r) - Real.log (p2 abar r / r)|
            ≤ |z - Z r| + |Real.log (p2 abar r / r)| := abs_sub _ _
          _ ≤ 16 / 100000 + 5 / 4 * abar := add_le_add hz_diff hlog_p2
      -- |z_d - zm r| ≤ |z - Z r| + |log((1-p2)/(1-r))| ≤ 0.00016 + 5 * abar
      have hzd_diff : |(z - Real.log ((1 - p2 abar r) / (3 / 5))) - zm r| ≤ 16 / 100000 + 5 * abar := by
        have h1p2_pos : 0 < 1 - p2 abar r := by linarith
        have h1r_pos : 0 < 1 - r := by linarith
        have hrew : (z - Real.log ((1 - p2 abar r) / (3 / 5))) - zm r =
            (z - Z r) - Real.log ((1 - p2 abar r) / (1 - r)) := by
          unfold Z
          have h1 : Real.log ((1 - p2 abar r) / (3 / 5)) - Real.log (5 * (1 - r) / 3) =
              Real.log ((1 - p2 abar r) / (1 - r)) := by
            rw [← Real.log_div (div_pos h1p2_pos (by norm_num)).ne'
                  (div_pos (by linarith) (by norm_num)).ne']
            congr 1; field_simp [h1r_pos.ne']
          linarith
        rw [hrew]
        have hlog_1p2 := abs_log_1p2_div_le ha0 ha1 hr_lo hr_le89
        calc |(z - Z r) - Real.log ((1 - p2 abar r) / (1 - r))|
            ≤ |z - Z r| + |Real.log ((1 - p2 abar r) / (1 - r))| := abs_sub _ _
          _ ≤ 16 / 100000 + 5 * abar := add_le_add hz_diff hlog_1p2
      -- Compare J directly to J0 r using H's 35-Lipschitz constant!
      have hJ_diff : |J z v abar r - J0 r| ≤ 35 / 2 * (32 / 100000 + 25 / 4 * abar) + 35 * (16 / 100000) := by
        have hrew : J z v abar r - J0 r =
            ((H (z - Real.log (p2 abar r / (2 / 5))) - H (zp r)) +
             (H (z - Real.log ((1 - p2 abar r) / (3 / 5))) - H (zm r))) / 2 -
            (H z - H (Z r)) := by unfold J J0; ring
        rw [hrew]
        have hu := H_abs_sub_le (z - Real.log (p2 abar r / (2 / 5))) (zp r)
        have hd := H_abs_sub_le (z - Real.log ((1 - p2 abar r) / (3 / 5))) (zm r)
        have hzH := H_abs_sub_le z (Z r)
        calc _ ≤ |((H (z - Real.log (p2 abar r / (2 / 5))) - H (zp r)) +
                  (H (z - Real.log ((1 - p2 abar r) / (3 / 5))) - H (zm r))) / 2| +
                 |H z - H (Z r)| := abs_sub _ _
          _ ≤ (|H (z - Real.log (p2 abar r / (2 / 5))) - H (zp r)| +
               |H (z - Real.log ((1 - p2 abar r) / (3 / 5))) - H (zm r)|) / 2 +
              |H z - H (Z r)| := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith [abs_add_le (H (z - Real.log (p2 abar r / (2 / 5))) - H (zp r))
                                   (H (z - Real.log ((1 - p2 abar r) / (3 / 5))) - H (zm r))]
          _ ≤ (35 * (16 / 100000 + 5 / 4 * abar) + 35 * (16 / 100000 + 5 * abar)) / 2 +
              35 * (16 / 100000) := by linarith
          _ = 35 / 2 * (32 / 100000 + 25 / 4 * abar) + 35 * (16 / 100000) := by ring
      -- 35/2 * (0.00032 + 0.0005) + 0.0056 = 0.01995 < 0.037 = 0.162 - 0.125!!
      have hJ_lo := (abs_le.mp hJ_diff).1
      linarith only [hJ0, hJ_lo, ha1]

end DindoMassari2020Cert

-- Axiom audit:
#print axioms DindoMassari2020Cert.J0_ge_162_on_middle
#print axioms DindoMassari2020Cert.proposition_3
