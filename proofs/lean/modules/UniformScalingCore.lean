/-
Algebraic core of the uniform joint-scaling results in the monograph
(uniform rent bounds and the joint-scaling insider count).

Notation: `s = √r`, where `r` solves the root equation `g_n(r) = q`;
`q = exp(-νΔ)`; `A = σ √(Σ₀ Δ)`; `s2` is the positive root of the `n = 2`
endpoint polynomial; `ρ(s2) = √2 · C₂`.

Not formalized here: the derivation of the model (root equation and rent formula),
rent descent, and the asymptotic corollaries.
-/
import Mathlib

set_option autoImplicit false

namespace UniformScaling

open Real Set

noncomputable section

/-! ### Definitions -/

/-- Root equation in the variable `s = √r`: `(n+1)r - 1 = q r^{3/2} (1+(n-1)r)`, `0 < r < 1`. -/
structure Root (n q s : ℝ) : Prop where
  pos : 0 < s
  lt_one : s < 1
  eq : (n + 1) * s ^ 2 - 1 = q * s ^ 3 * (1 + (n - 1) * s ^ 2)

/-- `R_n(q) = √(n r (1-r)) / (1 - q √r)` with `r = s²`. -/
def R (n q s : ℝ) : ℝ := √(n * s ^ 2 * (1 - s ^ 2)) / (1 - q * s)

/-- Rent per insider, `π_n = A q √(r(1-r)) / (n (1 - q √r))` with `r = s²`. -/
def rent (A n q s : ℝ) : ℝ := A * q * √(s ^ 2 * (1 - s ^ 2)) / (n * (1 - q * s))

/-- Endpoint polynomial `h_n`. -/
def h (n s : ℝ) : ℝ := (n - 1) * (s ^ 4 + s ^ 3) + n * s ^ 2 - s - 1

/-- `ρ(s) = (1+s) √((1+s³)/(1-s³))`. -/
def rho (s : ℝ) : ℝ := (1 + s) * √((1 + s ^ 3) / (1 - s ^ 3))

/-! ### The endpoint polynomial -/

lemma h_strictMono {n : ℝ} (hn : 2 ≤ n) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : h n s = 0) : 0 < h n t := by
  -- `h_n(t) - h_n(s)` is positive once `h_n(s) = 0`
  have h2 : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs.le two_ne_zero
  have h3 : s ^ 3 < t ^ 3 := pow_lt_pow_left₀ hst hs.le three_ne_zero
  have h4 : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ hst hs.le four_ne_zero
  have key : 1 < (n - 1) * (s ^ 3 + s ^ 2) + n * s := by
    have : s * ((n - 1) * (s ^ 3 + s ^ 2) + n * s - 1) = 1 := by
      unfold h at h1; linear_combination h1
    nlinarith
  have t1 : s * (t - s) ≤ t ^ 2 - s ^ 2 := by nlinarith
  unfold h at h1 ⊢
  have e3 : s ^ 2 * (t - s) ≤ t ^ 3 - s ^ 3 := by
    have : 0 ≤ (t - s) * (t ^ 2 + t * s) := by
      apply mul_nonneg <;> nlinarith
    nlinarith
  have e4 : s ^ 3 * (t - s) ≤ t ^ 4 - s ^ 4 := by
    have : 0 ≤ (t - s) * (t ^ 3 + t ^ 2 * s + t * s ^ 2) := by
      have ht : 0 < t := hs.trans hst
      apply mul_nonneg (by linarith); positivity
    nlinarith
  have e2 : 2 * s * (t - s) ≤ t ^ 2 - s ^ 2 := by nlinarith [sq_nonneg (t - s)]
  have hn1 : 0 ≤ n - 1 := by linarith
  have A := mul_le_mul_of_nonneg_left (add_le_add e4 e3) hn1
  have B := mul_le_mul_of_nonneg_left e2 (show 0 ≤ n by linarith)
  have C : 0 < (t - s) * ((n - 1) * (s ^ 3 + s ^ 2) + n * s - 1) :=
    mul_pos (by linarith) (by linarith)
  have D : 0 ≤ (t - s) * (n * s) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hs.le)
  nlinarith

/-- On `(0,∞)`, `h_n` is negative exactly to the left of its root. -/
lemma lt_of_h_neg {n s t : ℝ} (hn : 2 ≤ n) (ht : 0 < t) (h0 : h n t = 0)
    (hs : h n s < 0) : s < t := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | heq
  · exact absurd (h_strictMono hn ht hlt h0) (by linarith)
  · rw [← heq, h0] at hs; exact lt_irrefl _ hs

lemma exists_h_root (n : ℝ) (hn : 2 ≤ n) : ∃ s, 0 < s ∧ s < 1 ∧ h n s = 0 := by
  have hc : Continuous (h n) := by unfold h; fun_prop
  have h0 : h n 0 = -1 := by unfold h; ring
  have h1 : h n 1 = 3 * n - 4 := by unfold h; ring
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (h n 0) (h n 1) from ⟨by rw [h0]; norm_num, by rw [h1]; linarith⟩)
  exact ⟨s, hs.1, hs.2, hs0⟩

/-- `s_2`, the root of `h_2` in `(0,1)`. -/
def s2 : ℝ := Classical.choose (exists_h_root 2 le_rfl)

lemma s2_spec : 0 < s2 ∧ s2 < 1 ∧ h 2 s2 = 0 := Classical.choose_spec (exists_h_root 2 le_rfl)

/-- The duopoly constant `C₂ = ρ(s_2)/√2`. -/
def C2 : ℝ := rho s2 / √2

lemma sqrt2_mul_C2 : √2 * C2 = rho s2 := by
  unfold C2
  have : √2 ≠ (0 : ℝ) := by positivity
  field_simp

/-- `a = 2 C₂ - √2`. -/
def a : ℝ := 2 * C2 - √2

lemma a_eq : a = √2 * (rho s2 - 1) := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  unfold a
  rw [← sqrt2_mul_C2]
  linear_combination (-C2) * h2

lemma lt_s2_of {s : ℝ} (hs : h 2 s < 0) : s < s2 :=
  lt_of_h_neg le_rfl s2_spec.1 s2_spec.2.2 hs

lemma s2_lt_of {s : ℝ} (hs : 0 < s) (h0 : 0 < h 2 s) : s2 < s := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | heq
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hs.le
      (show ContinuousOn (h 2) (Icc 0 s) by unfold h; fun_prop)
      (show (0 : ℝ) ∈ Ioo (h 2 0) (h 2 s) from ⟨by unfold h; norm_num, h0⟩)
    have := h_strictMono le_rfl ht.1 (ht.2.trans hlt) ht0
    rw [s2_spec.2.2] at this
    exact lt_irrefl _ this
  · rw [heq, s2_spec.2.2] at h0; exact lt_irrefl _ h0

/-- `s_2² < 2/3`. -/
lemma s2_sq_lt : s2 ^ 2 < 2 / 3 := by
  have h9 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √(2 / 3) := by positivity
  have h1 : √(2 / 3 : ℝ) < 1 := by nlinarith
  have hh : 0 < h 2 (√(2 / 3)) := by
    have : h 2 (√(2 / 3)) = 7 / 9 - √(2 / 3) / 3 := by
      unfold h
      have h3 : √(2 / 3 : ℝ) ^ 3 = 2 / 3 * √(2 / 3) := by rw [pow_succ, h9]
      have h4 : √(2 / 3 : ℝ) ^ 4 = 4 / 9 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h9]; norm_num
      rw [h3, h4, h9]; ring
    rw [this]; linarith
  have := s2_lt_of hpos hh
  calc s2 ^ 2 < √(2 / 3) ^ 2 := pow_lt_pow_left₀ this s2_spec.1.le two_ne_zero
    _ = 2 / 3 := h9

/-! ### The root equation -/

/-- The paper's form `g_n(r) = q` implies `Root n q √r`. -/
lemma root_of_g {n q r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) (hr1 : r < 1)
    (hg : ((n + 1) * r - 1) / (r ^ (3 / 2 : ℝ) * (1 + (n - 1) * r)) = q) :
    Root n q (√r) := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hs2 : √r ^ 2 = r := Real.sq_sqrt hr.le
  have h32 : r ^ (3 / 2 : ℝ) = √r ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hr.le]; norm_num
  have hd : 0 < 1 + (n - 1) * r := by
    have : 0 ≤ (n - 1) * r := mul_nonneg (by linarith) hr.le
    linarith
  refine ⟨hs, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]; simpa using hr1
  · have hne : √r ^ 3 * (1 + (n - 1) * r) ≠ 0 := (mul_pos (pow_pos hs 3) hd).ne'
    rw [h32, div_eq_iff hne] at hg
    rw [hs2]
    linear_combination hg

/-- Every root satisfies `r > 1/(n+1)`. -/
lemma Root.lower {n q s : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq : 0 < q) : 1 < (n + 1) * s ^ 2 := by
  have h1 : 0 < 1 + (n - 1) * s ^ 2 := by
    have : 0 ≤ (n - 1) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have := mul_pos (mul_pos hq (pow_pos H.pos 3)) h1
  linarith [H.eq]

/-- For `q < 1` every root lies below the endpoint root: `h_n(s) < 0`. -/
lemma Root.h_neg {n q s : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq1 : q < 1) : h n s < 0 := by
  have h1 : 0 < 1 + (n - 1) * s ^ 2 := by
    have : 0 ≤ (n - 1) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have h2 : q * (s ^ 3 * (1 + (n - 1) * s ^ 2)) < 1 * (s ^ 3 * (1 + (n - 1) * s ^ 2)) :=
    mul_lt_mul_of_pos_right hq1 (mul_pos (pow_pos H.pos 3) h1)
  have fac : (s - 1) * h n s = s ^ 3 * (1 + (n - 1) * s ^ 2) - ((n + 1) * s ^ 2 - 1) := by
    unfold h; ring
  have : 0 < (s - 1) * h n s := by rw [fac]; linarith [H.eq]
  by_contra hc
  have : (s - 1) * h n s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [H.lt_one]) (not_lt.1 hc)
  linarith

/-- Existence of a root for every `n ≥ 2` and `q ∈ (0,1)`. -/
theorem exists_root {n q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) (hq1 : q < 1) : ∃ s, Root n q s := by
  obtain ⟨t, ht0, ht1, ht⟩ := exists_h_root n hn
  set F : ℝ → ℝ := fun s => (n + 1) * s ^ 2 - 1 - q * s ^ 3 * (1 + (n - 1) * s ^ 2)
  have hF : Continuous F := by fun_prop
  have F0 : F 0 = -1 := by simp [F]
  have d : 0 < t ^ 3 * (1 + (n - 1) * t ^ 2) := by
    have : 0 ≤ (n - 1) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    exact mul_pos (pow_pos ht0 3) (by linarith)
  have Ft : 0 < F t := by
    have fac : (n + 1) * t ^ 2 - 1 = t ^ 3 * (1 + (n - 1) * t ^ 2) := by
      have e : (t - 1) * h n t = t ^ 3 * (1 + (n - 1) * t ^ 2) - ((n + 1) * t ^ 2 - 1) := by
        unfold h; ring
      rw [ht, mul_zero] at e
      linarith
    have := mul_lt_mul_of_pos_right hq1 d
    simp only [F]; rw [fac]; linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo ht0.le hF.continuousOn
    (show (0 : ℝ) ∈ Ioo (F 0) (F t) from ⟨by rw [F0]; norm_num, Ft⟩)
  refine ⟨s, hs.1, hs.2.trans ht1, ?_⟩
  simp only [F] at hs0
  linarith

/-- `s < s_2`, and `s² < 1/n` when `n ≥ 3`. -/
lemma Root.lt_s2 {n q s : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq1 : q < 1) : s < s2 := by
  apply lt_s2_of
  refine lt_of_le_of_lt ?_ (H.h_neg hn hq1)
  unfold h
  have h1 : 0 ≤ (n - 2) * (s ^ 4 + s ^ 3 + s ^ 2) := by
    have := H.pos
    exact mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma Root.sq_lt_inv {n q s : ℝ} (H : Root n q s) (hn : 3 ≤ n) (hq1 : q < 1) : s ^ 2 < 1 / n := by
  have hn0 : 0 < n := by linarith
  set m := √n with hm
  have hm2 : m ^ 2 = n := Real.sq_sqrt hn0.le
  have hm0 : 0 < m := Real.sqrt_pos.2 hn0
  have hm32 : 3 / 2 < m := by nlinarith
  have val : h n (1 / m) = (n - 1 - m) / n ^ 2 := by
    unfold h
    rw [← hm2]
    field_simp
    ring
  have hpos : 0 < h n (1 / m) := by
    rw [val]
    apply div_pos _ (by positivity)
    nlinarith
  have hlt : s < 1 / m := by
    by_contra hc
    have hneg := H.h_neg (by linarith) hq1
    rcases (not_lt.1 hc).lt_or_eq with hlt | heq
    · -- `h_n` has its root below `1/m < s`, so `h_n(s) > 0`
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / m by positivity)
        (show ContinuousOn (h n) (Icc 0 (1 / m)) by unfold h; fun_prop)
        (show (0 : ℝ) ∈ Ioo (h n 0) (h n (1 / m)) from ⟨by unfold h; norm_num, hpos⟩)
      have := h_strictMono (by linarith) ht.1 (ht.2.trans hlt) ht0
      linarith
    · rw [heq] at hpos; linarith
  calc s ^ 2 < (1 / m) ^ 2 := pow_lt_pow_left₀ hlt H.pos.le two_ne_zero
    _ = 1 / n := by rw [div_pow, one_pow, hm2]

/-! ### `ρ` -/

lemma cube_lt_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) : s ^ 3 < 1 := pow_lt_one₀ hs hs1 three_ne_zero

lemma rho_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) : rho s < rho t := by
  have h3 : s ^ 3 < t ^ 3 := pow_lt_pow_left₀ hst hs three_ne_zero
  have ht3 : t ^ 3 < 1 := cube_lt_one (hs.trans hst.le) ht
  have hdiv : (1 + s ^ 3) / (1 - s ^ 3) ≤ (1 + t ^ 3) / (1 - t ^ 3) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hpos : 0 < √((1 + s ^ 3) / (1 - s ^ 3)) := by
    apply Real.sqrt_pos.2
    exact div_pos (by positivity) (by linarith)
  unfold rho
  exact mul_lt_mul (by linarith) (Real.sqrt_le_sqrt hdiv) hpos (by linarith)

/-- `(ρ(s)-1)/s` is nondecreasing on `(0,1)`. -/
lemma rho_slope_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (rho s - 1) / s ≤ (rho t - 1) / t := by
  have ht0 : 0 < t := hs.trans_le hst
  have key : ∀ u : ℝ, 0 < u → u < 1 → (rho u - 1) / u =
      2 * u ^ 2 / (1 - u ^ 3 + √(1 - u ^ 6)) + √((1 + u ^ 3) / (1 - u ^ 3)) := by
    intro u hu hu1
    have h3 : u ^ 3 < 1 := cube_lt_one hu.le hu1
    have hd : 0 < 1 - u ^ 3 := by linarith
    set G := √((1 + u ^ 3) / (1 - u ^ 3)) with hG
    have hG2 : G ^ 2 = (1 + u ^ 3) / (1 - u ^ 3) :=
      Real.sq_sqrt (div_nonneg (by positivity) hd.le)
    have hG0 : 0 ≤ G := Real.sqrt_nonneg _
    have h6 : √(1 - u ^ 6) = (1 - u ^ 3) * G := by
      rw [Real.sqrt_eq_iff_mul_self_eq]
      · have e : G ^ 2 * (1 - u ^ 3) = 1 + u ^ 3 := by rw [hG2, div_mul_cancel₀ _ hd.ne']
        linear_combination -(1 - u ^ 3) * e
      · have : u ^ 6 = u ^ 3 * u ^ 3 := by ring
        nlinarith [pow_nonneg hu.le 3]
      · exact mul_nonneg hd.le hG0
    have e : (G - 1) / u = 2 * u ^ 2 / (1 - u ^ 3 + √(1 - u ^ 6)) := by
      rw [h6, div_eq_div_iff hu.ne' (by have := mul_nonneg hd.le hG0; linarith)]
      have e : G ^ 2 * (1 - u ^ 3) = 1 + u ^ 3 := by rw [hG2, div_mul_cancel₀ _ hd.ne']
      linear_combination e
    rw [← e]
    unfold rho
    rw [← hG]
    field_simp
    ring
  rw [key s hs (hst.trans_lt ht), key t ht0 ht]
  have h3 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs.le hst 3
  have h6 : s ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ hs.le hst 6
  have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
  have ht3 : t ^ 3 < 1 := cube_lt_one ht0.le ht
  have ht6 : t ^ 6 < 1 := pow_lt_one₀ ht0.le ht (by norm_num)
  apply add_le_add
  · apply div_le_div₀ (by positivity) (by linarith)
    · have := Real.sqrt_nonneg (1 - t ^ 6); linarith
    · exact add_le_add (by linarith) (Real.sqrt_le_sqrt (by linarith))
  · apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Numerical enclosure `2.597 < ρ(s_2) = √2·C₂ < 2.598`. -/
theorem rho_s2_bounds : 2597 / 1000 < rho s2 ∧ rho s2 < 2598 / 1000 := by
  have lo : (72822 / 100000 : ℝ) < s2 := lt_s2_of (by unfold h; norm_num)
  have hi : s2 < (72835 / 100000 : ℝ) := s2_lt_of (by norm_num) (by unfold h; norm_num)
  constructor
  · refine lt_trans ?_ (rho_strictMono (by norm_num) lo s2_spec.2.1)
    unfold rho
    rw [← div_lt_iff₀' (by norm_num), Real.lt_sqrt (by positivity)]
    norm_num
  · refine lt_trans (rho_strictMono s2_spec.1.le hi (by norm_num)) ?_
    unfold rho
    rw [← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by positivity)]
    norm_num

/-! ### Uniform bounds on `R_n` -/

/-- `R_n(q) < ρ(s)` whenever `0 < q < 1`, in terms of the root itself. -/
lemma R_lt_rho_root {n q s : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq : 0 < q) (hq1 : q < 1)
    {t : ℝ} (hst : s < t) (ht1 : t < 1) :
    R n q s < √n * t * √((1 + t) / (1 - t)) := by
  have hs := H.pos
  have hs1 := H.lt_one
  have ht0 : 0 < t := hs.trans hst
  have hn0 : 0 < n := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hqs : q * s < s := by nlinarith
  have step1 : R n q s ≤ √(n * s ^ 2 * (1 - s ^ 2)) / (1 - s) := by
    unfold R
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) h1s (by linarith)
  have eq1 : √(n * s ^ 2 * (1 - s ^ 2)) / (1 - s) = √n * s * √((1 + s) / (1 - s)) := by
    have e : (1 + s) / (1 - s) = (1 - s ^ 2) / (1 - s) ^ 2 := by
      rw [div_eq_div_iff h1s.ne' (pow_ne_zero 2 h1s.ne')]; ring
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn0.le, Real.sqrt_sq hs.le, e,
      Real.sqrt_div h1s2.le, Real.sqrt_sq h1s.le]
    ring
  have lt2 : √n * s * √((1 + s) / (1 - s)) < √n * t * √((1 + t) / (1 - t)) := by
    have hd : (1 + s) / (1 - s) ≤ (1 + t) / (1 - t) := by
      rw [div_le_div_iff₀ h1s h1t]; nlinarith
    have hsn : 0 < √n := Real.sqrt_pos.2 hn0
    apply mul_lt_mul (mul_lt_mul_of_pos_left hst hsn) (Real.sqrt_le_sqrt hd)
    · exact Real.sqrt_pos.2 (div_pos (by linarith) h1s)
    · exact (mul_pos hsn ht0).le
  calc R n q s ≤ _ := step1
    _ = _ := eq1
    _ < _ := lt2

/-- At the endpoint root `t` of `h_n`, `√n t √((1+t)/(1-t)) = ρ(t)`. -/
lemma endpoint_identity {n t : ℝ} (hn : 0 ≤ n) (ht : 0 < t) (ht1 : t < 1) (h0 : h n t = 0) :
    √n * t * √((1 + t) / (1 - t)) = rho t := by
  have h1t : 0 < 1 - t := by linarith
  have h3 : t ^ 3 < 1 := cube_lt_one ht.le ht1
  have hd : 0 < 1 - t ^ 3 := by linarith
  have q1 : 0 < 1 + t + t ^ 2 := by positivity
  have ns : n * t ^ 2 = (1 + t) * (1 + t ^ 3) / (1 + t + t ^ 2) := by
    rw [eq_div_iff q1.ne']; unfold h at h0; linear_combination h0
  have sqeq : n * t ^ 2 * ((1 + t) / (1 - t)) = (1 + t) ^ 2 * ((1 + t ^ 3) / (1 - t ^ 3)) := by
    rw [ns, show 1 - t ^ 3 = (1 - t) * (1 + t + t ^ 2) by ring]
    have := h1t.ne'
    have := q1.ne'
    field_simp
  have := congrArg Real.sqrt sqeq
  rw [Real.sqrt_mul (mul_nonneg hn (sq_nonneg _)), Real.sqrt_mul hn, Real.sqrt_sq ht.le,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ 1 + t)] at this
  exact this

/-- `R_n(q) < ρ(s_n)`, where `s_n` is any root of `h_n` in `(0,1)`. -/
theorem R_lt_rho_sn {n q s t : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (ht1 : t < 1) (h0 : h n t = 0) : R n q s < rho t := by
  have hst : s < t := lt_of_h_neg hn ht h0 (H.h_neg hn hq1)
  have := R_lt_rho_root H hn hq hq1 hst ht1
  rwa [endpoint_identity (by linarith) ht ht1 h0] at this

/-- `R_n(q) < √2·C₂`. -/
theorem R_lt {n q s : ℝ} (H : Root n q s) (hn : 2 ≤ n) (hq : 0 < q) (hq1 : q < 1) :
    R n q s < rho s2 := by
  obtain ⟨t, ht, ht1, h0⟩ := exists_h_root n hn
  refine (R_lt_rho_sn H hn hq hq1 ht ht1 h0).trans_le ?_
  have hts : t ≤ s2 := by
    by_contra hc
    have := h_strictMono le_rfl s2_spec.1 (not_le.1 hc) s2_spec.2.2
    unfold h at this h0
    have : 0 ≤ (n - 2) * (t ^ 4 + t ^ 3 + t ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  rcases hts.lt_or_eq with hlt | heq
  · exact (rho_strictMono ht.le hlt s2_spec.2.1).le
  · rw [heq]

/-- `n/(n+1) < R_n(q)`. -/
theorem lt_R {n q s : ℝ} (H : Root n q s) (hn : n = 2 ∨ 3 ≤ n) (hq : 0 < q) (hq1 : q < 1) :
    n / (n + 1) < R n q s := by
  have hn2 : 2 ≤ n := by rcases hn with h | h <;> linarith
  have hn0 : 0 < n := by linarith
  have hs := H.pos
  have hs1 := H.lt_one
  have low := H.lower hn2 hq
  have up : (n + 1) * s ^ 2 < n := by
    rcases hn with h2 | h3
    · have := pow_lt_pow_left₀ (H.lt_s2 hn2 hq1) hs.le two_ne_zero
      have := s2_sq_lt
      rw [h2]; linarith
    · have := H.sq_lt_inv h3 hq1
      rw [lt_div_iff₀ hn0] at this
      nlinarith
  have key : (n / (n + 1)) ^ 2 < n * s ^ 2 * (1 - s ^ 2) := by
    have h1 : 0 < ((n + 1) * s ^ 2 - 1) * (n - (n + 1) * s ^ 2) :=
      mul_pos (by linarith) (by linarith)
    rw [div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hn0 h1]
  have h1 : n / (n + 1) < √(n * s ^ 2 * (1 - s ^ 2)) := by
    rw [Real.lt_sqrt (by positivity)]; exact key
  have hqs : 0 < 1 - q * s := by nlinarith
  refine h1.trans_le ?_
  unfold R
  rw [le_div_iff₀ hqs]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (by have := mul_pos hq hs; linarith)

/-- Natural-number version of `n = 2 ∨ 3 ≤ n`. -/
lemma two_or_three {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) = 2 ∨ (3 : ℝ) ≤ n := by
  rcases hn.lt_or_eq with h | h
  · right; exact_mod_cast h
  · left; exact_mod_cast h.symm

lemma two_thirds_le {n : ℕ} (hn : 2 ≤ n) : (2 / 3 : ℝ) ≤ (n : ℝ) / (n + 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

/-! ### The rent sandwich -/

lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) : x ^ (-(3 / 2) : ℝ) = 1 / (x * √x) := by
  rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

lemma rent_eq {A n q s : ℝ} (hn : 0 < n) :
    rent A n q s = A * q * n ^ (-(3 / 2) : ℝ) * R n q s := by
  have h1 : √(n * s ^ 2 * (1 - s ^ 2)) = √n * √(s ^ 2 * (1 - s ^ 2)) := by
    rw [mul_assoc, Real.sqrt_mul hn.le]
  have h2 : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  rw [rpow_neg_three_halves hn]
  unfold rent R
  rw [h1]
  field_simp

/-- `(2/3) A q n^{-3/2} < π_n < √2 C₂ A q n^{-3/2}` for all `n ≥ 2`, `0 < q < 1`. -/
theorem rent_sandwich {n : ℕ} (hn : 2 ≤ n) {A q s : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1)
    (H : Root n q s) :
    2 / 3 * (A * q * (n : ℝ) ^ (-(3 / 2) : ℝ)) < rent A n q s ∧
      rent A n q s < √2 * C2 * (A * q * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have P : 0 < A * q * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
    mul_pos (mul_pos hA hq) (Real.rpow_pos_of_pos hn0 _)
  have lo : 2 / 3 < R n q s := (two_thirds_le hn).trans_lt (lt_R H (two_or_three hn) hq hq1)
  have hi := R_lt H h2 hq hq1
  rw [rent_eq hn0, sqrt2_mul_C2, mul_comm (2 / 3 : ℝ), mul_comm (rho s2)]
  exact ⟨mul_lt_mul_of_pos_left lo P, mul_lt_mul_of_pos_left hi P⟩

/-! ### Best constants -/

/-- The `q` for which `s` solves the duopoly root equation. -/
def q2 (s : ℝ) : ℝ := (3 * s ^ 2 - 1) / (s ^ 3 * (1 + s ^ 2))

lemma root_q2 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : Root 2 (q2 s) s := by
  refine ⟨hs, hs1, ?_⟩
  have : s ^ 3 * (1 + s ^ 2) ≠ 0 := by positivity
  unfold q2
  rw [show (1 : ℝ) + (2 - 1) * s ^ 2 = 1 + s ^ 2 by ring, mul_assoc, div_mul_cancel₀ _ this]
  ring

/-- Both constants `2/3` and `√2·C₂` are attained in the limit at `n = 2`. -/
theorem constants_sharp (ε : ℝ) (hε : 0 < ε) :
    (∃ q s, 0 < q ∧ q < 1 ∧ Root 2 q s ∧ R 2 q s < 2 / 3 + ε) ∧
      (∃ q s, 0 < q ∧ q < 1 ∧ Root 2 q s ∧ rho s2 - ε < R 2 q s) := by
  set s0 : ℝ := √(1 / 3) with hs0
  have h02 : s0 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h00 : 0 < s0 := Real.sqrt_pos.2 (by norm_num)
  have h01 : s0 < 1 := by nlinarith
  have h0t : s0 < s2 := by
    apply lt_s2_of
    have e3 : s0 ^ 3 = s0 / 3 := by rw [pow_succ, h02]; ring
    have e4 : s0 ^ 4 = 1 / 9 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h02]; norm_num
    unfold h; rw [e3, e4, h02]; linarith
  obtain ⟨t0, t1, th⟩ := s2_spec
  -- inside `(s0, s2)` the value `q2 s` lies in `(0,1)`
  have range : ∀ s ∈ Ioo s0 s2, 0 < q2 s ∧ q2 s < 1 := by
    intro s hs
    have hs0' : 0 < s := h00.trans hs.1
    have hs1 : s < 1 := hs.2.trans t1
    have d : 0 < s ^ 3 * (1 + s ^ 2) := by positivity
    constructor
    · apply div_pos _ d
      have := pow_lt_pow_left₀ hs.1 h00.le two_ne_zero
      linarith
    · unfold q2
      rw [div_lt_one d]
      have hh : h 2 s < 0 := by
        by_contra hc
        rcases (not_lt.1 hc).lt_or_eq with hpos | heq
        · exact absurd (s2_lt_of hs0' hpos) (not_lt.2 hs.2.le)
        · have := h_strictMono le_rfl hs0' hs.2 heq.symm
          rw [th] at this; exact lt_irrefl _ this
      have fac : (s - 1) * h 2 s = s ^ 3 * (1 + s ^ 2) - (3 * s ^ 2 - 1) := by unfold h; ring
      have := mul_pos_of_neg_of_neg (show s - 1 < 0 by linarith) hh
      linarith
  -- continuity of `s ↦ R 2 (q2 s) s` at both ends
  have cont : ∀ u : ℝ, 0 < u → u < 1 → 1 - q2 u * u ≠ 0 →
      ContinuousAt (fun s => R 2 (q2 s) s) u := by
    intro u hu _ hne
    have d : u ^ 3 * (1 + u ^ 2) ≠ 0 := by positivity
    have cq : ContinuousAt q2 u := by
      unfold q2
      have c1 : Continuous fun s : ℝ => 3 * s ^ 2 - 1 :=
        (continuous_const.mul (continuous_id.pow 2)).sub continuous_const
      have c2 : Continuous fun s : ℝ => s ^ 3 * (1 + s ^ 2) :=
        (continuous_id.pow 3).mul (continuous_const.add (continuous_id.pow 2))
      exact ContinuousAt.div c1.continuousAt c2.continuousAt d
    unfold R
    exact ContinuousAt.div (by fun_prop) (continuousAt_const.sub (cq.mul continuousAt_id)) hne
  have q0 : q2 s0 = 0 := by
    unfold q2; rw [h02]; norm_num
  have qt : q2 s2 = 1 := by
    have d : s2 ^ 3 * (1 + s2 ^ 2) ≠ 0 := by positivity
    have fac : (s2 - 1) * h 2 s2 = s2 ^ 3 * (1 + s2 ^ 2) - (3 * s2 ^ 2 - 1) := by unfold h; ring
    rw [th, mul_zero] at fac
    unfold q2
    rw [div_eq_one_iff_eq d]; linarith
  have v0 : R 2 (q2 s0) s0 = 2 / 3 := by
    unfold R
    rw [q0, h02, show (2 : ℝ) * (1 / 3) * (1 - 1 / 3) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have vt : R 2 (q2 s2) s2 = rho s2 := by
    rw [qt, ← endpoint_identity (by norm_num : (0 : ℝ) ≤ 2) t0 t1 th]
    have h1s : 0 < 1 - s2 := by linarith
    have h1s2 : 0 < 1 - s2 ^ 2 := by nlinarith
    have e : (1 + s2) / (1 - s2) = (1 - s2 ^ 2) / (1 - s2) ^ 2 := by
      rw [div_eq_div_iff h1s.ne' (pow_ne_zero 2 h1s.ne')]; ring
    unfold R
    rw [one_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq t0.le, e,
      Real.sqrt_div h1s2.le, Real.sqrt_sq h1s.le]
    ring
  have ne0 : (nhdsWithin s0 (Ioo s0 s2)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [closure_Ioo h0t.ne]; exact left_mem_Icc.2 h0t.le
  have net : (nhdsWithin s2 (Ioo s0 s2)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [closure_Ioo h0t.ne]; exact right_mem_Icc.2 h0t.le
  constructor
  · have c := (cont s0 h00 h01 (by rw [q0]; norm_num)).continuousWithinAt (s := Ioo s0 s2)
    have ev := c.eventually_lt_const (show R 2 (q2 s0) s0 < 2 / 3 + ε by rw [v0]; linarith)
    obtain ⟨s, hs, hm⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨q2 s, s, (range s hm).1, (range s hm).2,
      root_q2 (h00.trans hm.1) (hm.2.trans t1), hs⟩
  · have c := (cont s2 t0 t1 (by rw [qt]; linarith)).continuousWithinAt (s := Ioo s0 s2)
    have ev := c.eventually_const_lt (show rho s2 - ε < R 2 (q2 s2) s2 by rw [vt]; linarith)
    obtain ⟨s, hs, hm⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨q2 s, s, (range s hm).1, (range s hm).2,
      root_q2 (h00.trans hm.1) (hm.2.trans t1), hs⟩

/-! ### Rate of convergence to `1` -/

lemma one_lt_rho_s2 : 5 / 2 < rho s2 := lt_trans (by norm_num) rho_s2_bounds.1

lemma eight_fifths_lt_a : (8 / 5 : ℝ) < a := by
  have h2 : (707 / 500 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have := one_lt_rho_s2
  rw [a_eq]
  have := mul_lt_mul h2 (show (3 / 2 : ℝ) ≤ rho s2 - 1 by linarith) (by norm_num)
    (Real.sqrt_nonneg 2)
  linarith

lemma a_pos : 0 < a := lt_trans (by norm_num) eight_fifths_lt_a

/-- `-1/(n+1) < R_n(q) - 1 < a/√n`. -/
theorem R_rate {n : ℕ} (hn : 2 ≤ n) {q s : ℝ} (hq : 0 < q) (hq1 : q < 1) (H : Root n q s) :
    -(1 / ((n : ℝ) + 1)) < R n q s - 1 ∧ R n q s - 1 < a / √n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · have := lt_R H (two_or_three hn) hq hq1
    have e : (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) := by field_simp; ring
    rw [e] at this; linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [lt_div_iff₀ hsn]
  rcases two_or_three hn with e | h3
  · have := R_lt H h2 hq hq1
    have e' : (rho s2 - 1) * √2 * √2 = (rho s2 - 1) * 2 := by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]
    rw [a_eq, e] at *
    rw [mul_comm (√2)]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · set u : ℝ := 1 / √n with hu
    set v : ℝ := 1 / √3 with hv
    have h3s : (0 : ℝ) < √3 := by positivity
    have hu0 : 0 < u := by positivity
    have huv : u ≤ v := one_div_le_one_div_of_le h3s (Real.sqrt_le_sqrt h3)
    have v578 : v < 578 / 1000 := by
      rw [hv, div_lt_iff₀ h3s]
      have : (1000 / 578 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have v1 : v < 1 := v578.trans (by norm_num)
    have hv0 : 0 < v := by positivity
    have u1 : u < 1 := huv.trans_lt v1
    have hsu : s < u := by
      have h1 := H.sq_lt_inv h3 hq1
      have h4 : u ^ 2 = 1 / (n : ℝ) := by rw [hu, div_pow, one_pow, Real.sq_sqrt hn0.le]
      rw [← h4] at h1
      exact lt_of_pow_lt_pow_left₀ 2 hu0.le h1
    obtain ⟨t, ht, ht1, h0⟩ := exists_h_root n h2
    -- `R < ρ(1/√n)`
    have hR : R n q s < rho u := by
      have hst : s < t := lt_of_h_neg h2 ht h0 (H.h_neg h2 hq1)
      have htu : t ≤ u := by
        have e : h n u = ((n : ℝ) - 1 - √n) / n ^ 2 := by
          have hm2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
          have := hsn.ne'
          rw [hu]; unfold h
          generalize √(n : ℝ) = m at *
          rw [← hm2]; field_simp; ring
        have hm : √(n : ℝ) < n - 1 := by
          rw [Real.sqrt_lt' (by linarith)]; nlinarith
        have hp : 0 < h n u := by
          rw [e]; exact div_pos (by linarith) (by positivity)
        by_contra hc
        have := h_strictMono h2 hu0 (not_le.1 hc) (s := u)
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo hu0.le
          (show ContinuousOn (h n) (Icc 0 u) by unfold h; fun_prop)
          (show (0 : ℝ) ∈ Ioo (h n 0) (h n u) from ⟨by unfold h; norm_num, hp⟩)
        have := h_strictMono h2 hw.1 (hw.2.trans (not_le.1 hc)) hw0
        linarith
      refine (R_lt_rho_sn H h2 hq hq1 ht ht1 h0).trans_le ?_
      rcases htu.lt_or_eq with hlt | heq
      · exact (rho_strictMono ht.le hlt u1).le
      · rw [heq]
    have slope := rho_slope_mono hu0 huv v1
    have e1 : (rho u - 1) / u = (rho u - 1) * √n := by rw [hu, div_div_eq_mul_div, div_one]
    have e2 : (rho v - 1) / v = (rho v - 1) * √3 := by rw [hv, div_div_eq_mul_div, div_one]
    rw [e1, e2] at slope
    have rv : rho v < 19189 / 10000 := by
      refine lt_trans (rho_strictMono hv0.le v578 (by norm_num)) ?_
      unfold rho
      rw [← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by positivity)]
      norm_num
    have s3 : √3 < (1733 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have bnd : (rho v - 1) * √3 < 8 / 5 := by
      have : (rho v - 1) * √3 ≤ (9189 / 10000) * √3 :=
        mul_le_mul_of_nonneg_right (by linarith) h3s.le
      linarith
    calc (R n q s - 1) * √n < (rho u - 1) * √n := mul_lt_mul_of_pos_right (by linarith) hsn
      _ ≤ (rho v - 1) * √3 := slope
      _ < 8 / 5 := bnd
      _ < a := eight_fifths_lt_a

/-! ### Joint scaling: the insider count -/

/-- The entry condition `π_n ≥ k` reads `K ≤ R_n n^{-3/2}` with `K = k/(A q)`. -/
lemma entry_iff {A n q s k : ℝ} (hA : 0 < A) (hq : 0 < q) (hn : 0 < n) :
    k ≤ rent A n q s ↔ k / (A * q) ≤ R n q s / (n * √n) := by
  rw [rent_eq hn, rpow_neg_three_halves hn, div_le_iff₀' (mul_pos hA hq)]
  constructor <;> intro h <;> refine h.trans_eq ?_ <;> ring

section Count

variable {q x : ℝ} {sn : ℕ → ℝ}

/-- With `x ≥ 4` (`K = x^{-3/2} ≤ 1/8`) there is a largest `n ≥ 2` with `π_n ≥ k`. -/
theorem exists_count (hq : 0 < q) (hq1 : q < 1) (hx : 4 ≤ x)
    (H : ∀ n : ℕ, 2 ≤ n → Root n q (sn n)) :
    ∃ N : ℕ, 2 ≤ N ∧ 1 / (x * √x) ≤ R N q (sn N) / (N * √N) ∧
      ∀ n : ℕ, 2 ≤ n → 1 / (x * √x) ≤ R n q (sn n) / (n * √n) → n ≤ N := by
  classical
  have hx0 : 0 < x := by linarith
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have K0 : 0 < 1 / (x * √x) := by positivity
  set P : ℕ → Prop := fun n => 2 ≤ n ∧ 1 / (x * √x) ≤ R n q (sn n) / (n * √n) with hP
  have sx2 : 2 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have P2 : P 2 := by
    refine ⟨le_rfl, ?_⟩
    have lo : 2 / 3 < R (2 : ℕ) q (sn 2) :=
      (two_thirds_le le_rfl).trans_lt (lt_R (H 2 le_rfl) (two_or_three le_rfl) hq hq1)
    have K8 : 1 / (x * √x) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have s2u : √((2 : ℕ) : ℝ) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have s20 : 0 < √((2 : ℕ) : ℝ) := by positivity
    refine K8.trans ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast at *
    linarith
  have bound : ∀ n, P n → n ≤ ⌈(rho s2 * (x * √x))⌉₊ := by
    intro n hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < n := by linarith
    have hi := R_lt (H n hn.1) h2 hq hq1
    have sn1 : 1 ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
    have h1 := hn.2
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
    have : (n : ℝ) ≤ rho s2 * (x * √x) := by
      have h3 : (n : ℝ) ≤ n * √n := le_mul_of_one_le_right hn0.le sn1
      have h4 : R n q (sn n) * (x * √x) ≤ rho s2 * (x * √x) :=
        mul_le_mul_of_nonneg_right hi.le (by positivity)
      linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  set B := ⌈(rho s2 * (x * √x))⌉₊ with hB
  have h2B : 2 ≤ B := bound 2 P2
  have spec : P (Nat.findGreatest P B) := Nat.findGreatest_spec h2B P2
  refine ⟨Nat.findGreatest P B, spec.1, spec.2, fun n hn hk => ?_⟩
  exact Nat.le_findGreatest (bound n ⟨hn, hk⟩) ⟨hn, hk⟩

/-- `x - 2 < n* ≤ x + (2√2 a/3) √x`. -/
theorem count_sandwich (hq : 0 < q) (hq1 : q < 1) (hx : 4 ≤ x)
    (H : ∀ n : ℕ, 2 ≤ n → Root n q (sn n)) {N : ℕ} (hN : 2 ≤ N)
    (enter : 1 / (x * √x) ≤ R N q (sn N) / (N * √N))
    (stop : R (N + 1 : ℕ) q (sn (N + 1)) / ((N + 1 : ℕ) * √((N + 1 : ℕ) : ℝ)) < 1 / (x * √x)) :
    x - 2 < N ∧ (N : ℝ) ≤ x + 2 * √2 * a / 3 * √x := by
  have hx0 : 0 < x := by linarith
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have tx : √x ^ 2 = x := Real.sq_sqrt hx0.le
  -- left side
  have left : x - 2 < N := by
    have hN1 : 2 ≤ N + 1 := by omega
    have lo := lt_R (H (N + 1) hN1) (two_or_three hN1) hq hq1
    push_cast at lo stop
    set M : ℝ := (N : ℝ) + 1 with hM
    have M0 : 0 < M := by linarith
    have sM : 0 < √M := Real.sqrt_pos.2 M0
    have h1 : M / (M + 1) / (M * √M) < 1 / (x * √x) :=
      lt_trans ((div_lt_div_iff_of_pos_right (by positivity)).2 lo) stop
    have e : M / (M + 1) / (M * √M) = 1 / ((M + 1) * √M) := by field_simp
    rw [e, one_div_lt_one_div (by positivity) (by positivity)] at h1
    have h3 : (M + 1) * √M ≤ (M + 1) * √(M + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by linarith)
    have h4 : x * √x < (M + 1) * √(M + 1) := h1.trans_le h3
    by_contra hc
    have h5 : M + 1 ≤ x := by linarith
    have : (M + 1) * √(M + 1) ≤ x * √x :=
      mul_le_mul h5 (Real.sqrt_le_sqrt h5) (Real.sqrt_nonneg _) hx0.le
    linarith
  refine ⟨left, ?_⟩
  -- right side
  set m := √(N : ℝ) with hm
  set t := √x with ht
  have m0 : 0 < m := Real.sqrt_pos.2 hN0
  have m2 : m ^ 2 = N := Real.sq_sqrt hN0.le
  have ha := a_pos
  have rate := (R_rate hN hq hq1 (H N hN)).2
  have h1 : (N : ℝ) * m ≤ (1 + a / m) * (x * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at enter
    refine enter.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  have h2' : m ^ 3 ≤ (1 + a / m) * t ^ 3 := by
    have e1 : m ^ 3 = (N : ℝ) * m := by rw [← m2]; ring
    have e2 : t ^ 3 = x * t := by rw [← tx]; ring
    rw [e1, e2]; exact h1
  set u := 2 * a / (3 * m) with hu
  have u0 : 0 < u := by positivity
  have hau : a / m = 3 * u / 2 := by rw [hu]; field_simp
  have h3 : m ^ 2 ≤ t ^ 2 * (1 + u) := by
    by_contra hc
    have hc' := not_le.1 hc
    have c3 : (t ^ 2 * (1 + u)) ^ 3 < (m ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hc' (by positivity) three_ne_zero
    have s6 : (m ^ 3) ^ 2 ≤ ((1 + a / m) * t ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
    have cub : (1 + a / m) ^ 2 ≤ (1 + u) ^ 3 := by
      rw [hau]; nlinarith [pow_pos u0 3, pow_pos u0 2]
    have : (1 + a / m) ^ 2 * t ^ 6 ≤ (1 + u) ^ 3 * t ^ 6 :=
      mul_le_mul_of_nonneg_right cub (by positivity)
    nlinarith
  rw [m2, tx] at h3
  -- `√N ≥ √(x/2)`
  have half : x / 2 ≤ N := by linarith
  have sm : t ≤ √2 * m := by
    have h5 : x ≤ 2 * (N : ℝ) := by linarith
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_mul (by norm_num)] at this
  have h4 : x * u ≤ 2 * √2 * a / 3 * t := by
    have e : x * u = 2 * a / 3 * (t * (t / m)) := by
      rw [hu, ← tx]; field_simp
    have h6 : t / m ≤ √2 := by rw [div_le_iff₀ m0]; exact sm
    rw [e]
    have h7 : t * (t / m) ≤ t * √2 := mul_le_mul_of_nonneg_left h6 hsx.le
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * a / 3 by positivity)
    exact h8.trans_eq (by ring)
  linarith

end Count

/-! ### The price error `V` -/

/-- `V = (1-q)/(1 - q r)` with `r = s²`. -/
def V (q s : ℝ) : ℝ := (1 - q) / (1 - q * s ^ 2)

/-- `νΔ(1 - νΔ/2) ≤ V ≤ νΔ · n/(n-1)`, with `y = νΔ > 0`, `q = e^{-y}`, `n ≥ 3`. -/
theorem V_sandwich {n y s : ℝ} (hn : 3 ≤ n) (hy : 0 < y) (H : Root n (Real.exp (-y)) s) :
    y * (1 - y / 2) ≤ V (Real.exp (-y)) s ∧ V (Real.exp (-y)) s ≤ y * (n / (n - 1)) := by
  set q := Real.exp (-y) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hs := H.pos
  have hs1 := H.lt_one
  have r0 : 0 < s ^ 2 := by positivity
  have r1 : s ^ 2 < 1 := pow_lt_one₀ hs.le hs1 two_ne_zero
  have den : 0 < 1 - q * s ^ 2 := by nlinarith
  have den1 : 1 - q * s ^ 2 ≤ 1 := by have := mul_pos q0 r0; linarith
  have up : 1 - q ≤ y := by
    have := Real.add_one_le_exp (-y)
    rw [← hq] at this; linarith
  have low : y * (1 - y / 2) ≤ 1 - q := by
    have h1 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy.le
    have h2 : q * Real.exp y = 1 := by rw [hq, ← Real.exp_add]; simp
    have h3 : q * (1 + y + y ^ 2 / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 q0.le).trans_eq h2
    have h4 : q ≤ 1 - y + y ^ 2 / 2 := by
      have P : 0 < 1 + y + y ^ 2 / 2 := by positivity
      have h5 : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by
        nlinarith [pow_nonneg hy.le 4]
      exact le_of_mul_le_mul_right (h3.trans h5) P
    linarith
  constructor
  · unfold V
    rw [le_div_iff₀ den]
    have h1 : 0 ≤ 1 - q := by linarith
    rcases le_or_gt 0 (y * (1 - y / 2)) with h | h
    · exact (mul_le_of_le_one_right h den1).trans low
    · exact (mul_nonpos_of_nonpos_of_nonneg h.le den.le).trans h1
  · have rn := H.sq_lt_inv hn q1
    have n0 : 0 < n := by linarith
    have n1 : 0 < n - 1 := by linarith
    have d2 : (n - 1) / n ≤ 1 - q * s ^ 2 := by
      have h1 : q * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left r0.le q1.le
      have h2 : (n - 1) / n = 1 - 1 / n := by field_simp
      linarith
    unfold V
    calc (1 - q) / (1 - q * s ^ 2) ≤ y / ((n - 1) / n) :=
          div_le_div₀ hy.le up (div_pos n1 n0) d2
      _ = y * (n / (n - 1)) := by rw [div_div_eq_mul_div, mul_div_assoc]

/-! ### Joint scaling, assembled -/

/-- For `x ≥ 4`: the largest `n ≥ 2` with `π_n ≥ k` exists, and
`x - 2 < n* ≤ x + (2√2 a/3)√x`, `νΔ(1-νΔ/2) ≤ V ≤ νΔ n*/(n*-1)`.
Here `x^{-3/2} = k/(A q)`, `A = σ√(Σ₀Δ)`, `y = νΔ`. -/
theorem joint_scaling {A k x y : ℝ} {sn : ℕ → ℝ} (hA : 0 < A) (hy : 0 < y) (hx : 4 ≤ x)
    (hK : k / (A * Real.exp (-y)) = x ^ (-(3 / 2) : ℝ))
    (H : ∀ n : ℕ, 2 ≤ n → Root n (Real.exp (-y)) (sn n)) :
    ∃ N : ℕ, 3 ≤ N ∧ k ≤ rent A N (Real.exp (-y)) (sn N) ∧
      (∀ n : ℕ, 2 ≤ n → k ≤ rent A n (Real.exp (-y)) (sn n) → n ≤ N) ∧
      (x - 2 < N ∧ (N : ℝ) ≤ x + 2 * √2 * a / 3 * √x) ∧
      (y * (1 - y / 2) ≤ V (Real.exp (-y)) (sn N) ∧
        V (Real.exp (-y)) (sn N) ≤ y * ((N : ℝ) / (N - 1))) := by
  have q0 : 0 < Real.exp (-y) := Real.exp_pos _
  have q1 : Real.exp (-y) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have iff : ∀ n : ℕ, 2 ≤ n → (k ≤ rent A n (Real.exp (-y)) (sn n) ↔
      1 / (x * √x) ≤ R n (Real.exp (-y)) (sn n) / (n * √n)) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [entry_iff hA q0 this, hK, rpow_neg_three_halves (by linarith)]
  obtain ⟨N, hN, enter, max⟩ := exists_count q0 q1 hx H
  have stop : R (N + 1 : ℕ) (Real.exp (-y)) (sn (N + 1)) / ((N + 1 : ℕ) * √((N + 1 : ℕ) : ℝ))
      < 1 / (x * √x) := by
    by_contra hc
    have := max (N + 1) (by omega) (not_lt.1 hc)
    omega
  have cnt := count_sandwich q0 q1 hx H hN enter stop
  have N3 : 3 ≤ N := by
    have : (2 : ℝ) < N := by linarith [cnt.1]
    exact_mod_cast this
  refine ⟨N, N3, (iff N hN).2 enter, fun n hn hk => max n hn ((iff n hn).1 hk), cnt, ?_⟩
  exact V_sandwich (by exact_mod_cast N3) hy (H N hN)

end

end UniformScaling
