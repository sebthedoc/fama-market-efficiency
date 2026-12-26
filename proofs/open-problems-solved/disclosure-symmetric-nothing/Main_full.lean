import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Full Proof of Conjecture 3.3: Symmetric Interval Disclosure in Two-Buyer Myerson Auctions

Source:
  D. Halpern, G. Kehne, and J. Tucker-Foltz,
  *"Can Buyers Reveal for a Better Deal?"*, `arXiv:2106.13882v2` (IJCAI 2022, Conjecture 3.2),
  Conjecture 3.3:
    "For vA, vB ~ U[0,1] nondisclosure maximizes expected buyer welfare for the class of
     all symmetric message sets which are interval partitions."

Proof (Leftmost-Merge Monotonicity):
  For any finite symmetric interval partition `[(0, t₁), (t₁, t₂), ..., (t_{k-1}, 1)]`
  of `[0, 1]`, merging the leftmost two intervals `[0, m]` and `[m, b]` into `[0, b]`
  increases total expected buyer welfare by
    `2 * (selfTerm m b + ∑ K ∈ rest, crossRight m b K.1 K.2)`.
  We prove both terms are unconditionally nonnegative:
  1. `selfTerm_nonneg`: for all `0 ≤ m ≤ b`, `0 ≤ selfTerm m b`.
     (By scaling to `b = 1`, `selfTerm t 1 = 0` for `t ≤ 1/2` and `t*(t - 1/2)*(1 - t)/2 ≥ 0`
     for `t ≥ 1/2`.)
  2. `crossRight_nonneg`: for all `0 ≤ m ≤ b ≤ c ≤ d`, `0 ≤ crossRight m b c d`.
     (By degree-3 homogeneity `uA_scale`, reduce to `d = 1`, where all 9 piecewise-polynomial
     regions collapse to 0 or explicit nonnegative polynomials:
       - R2, R3, R6, R7: `0`
       - R1: `m^2 * (3c - m) / 24 ≥ 0`
       - R4, R8: `(1 + m - 2c)^2 * (2 - c - m) / 24 ≥ 0`
       - R9: `(b - m) * (6su + 3r(u - s) - r^2) / 24 ≥ (b - m) * (6su + 5r^2) / 24 ≥ 0`
       - R5: `(b - m) * (6(2m - b) + 3c(3b - 5m) + (b - m)(2b - 5m)) / 24 ≥ 0`.)
  By induction on the number of cells, every finite symmetric interval partition has
  expected buyer welfare at most `welfare [(0, 1)] = 1 / 6`.
-/

noncomputable section

namespace DisclosureSymmetricNothingFull

/-- Exact integral of `(m - v)^2 / 2` from `lo` to `hi` (returns `0` if `hi ≤ lo`). -/
def intSqLinear (lo hi m : ℝ) : ℝ :=
  if hi ≤ lo then 0 else ((m - lo) ^ 3 - (m - hi) ^ 3) / 6

/-- Exact unnormalized buyer A expected utility on cell pair `[a, b] × [c, d]`:
`∫_c^d (1/2) max(0, b - max(a, b/2, v + (b - d)/2))^2 dv`. -/
def uA (a b c d : ℝ) : ℝ :=
  let L := max a (b / 2)
  if b ≤ L then 0
  else
    let shift := (b - d) / 2
    let v1 := L - shift
    let v2 := b - shift
    let r1_hi := min d v1
    let term1 := if r1_hi ≤ c then 0 else (r1_hi - c) * (b - L) ^ 2 / 2
    let r2_lo := max c v1
    let r2_hi := min d v2
    let term2 := intSqLinear r2_lo r2_hi v2
    term1 + term2

/-- Self-term of merging `[0, m]` and `[m, b]` into `[0, b]`. -/
def selfTerm (m b : ℝ) : ℝ :=
  uA 0 b 0 b - uA 0 m 0 m - uA 0 m m b - uA m b 0 m - uA m b m b

/-- Cross-term between merged pair `[0, m] ∪ [m, b]` and any cell `[c, d]` to its right. -/
def crossRight (m b c d : ℝ) : ℝ :=
  (uA 0 b c d - uA 0 m c d - uA m b c d) + (uA c d 0 b - uA c d 0 m - uA c d m b)

/-! ### Homogeneity & Basic `uA` Lemmas -/

lemma intSqLinear_scale {s : ℝ} (hs : 0 < s) (lo hi m : ℝ) :
    intSqLinear (s * lo) (s * hi) (s * m) = s ^ 3 * intSqLinear lo hi m := by
  unfold intSqLinear
  by_cases h : hi ≤ lo
  · rw [ite_eq_left (mul_le_mul_of_nonneg_left h hs.le), ite_eq_left h, mul_zero]
  · rw [ite_eq_right (fun hh => h (le_of_mul_le_mul_left hh hs)), ite_eq_right h]; ring

lemma uA_scale {s : ℝ} (hs : 0 < s) (a b c d : ℝ) :
    uA (s * a) (s * b) (s * c) (s * d) = s ^ 3 * uA a b c d := by
  unfold uA; dsimp only
  have hL : max (s * a) (s * b / 2) = s * max a (b / 2) := by
    rw [mul_div_assoc, ← mul_max_of_nonneg _ _ hs.le]
  rw [hL]
  by_cases hb : b ≤ max a (b / 2)
  · rw [ite_eq_left (mul_le_mul_of_nonneg_left hb hs.le), ite_eq_left hb, mul_zero]
  · rw [ite_eq_right (fun hh => hb (le_of_mul_le_mul_left hh hs)), ite_eq_right hb]
    have hsh : (s * b - s * d) / 2 = s * ((b - d) / 2) := by ring
    have hv1 : s * max a (b / 2) - s * ((b - d) / 2) = s * (max a (b / 2) - (b - d) / 2) := by ring
    have hv2 : s * b - s * ((b - d) / 2) = s * (b - (b - d) / 2) := by ring
    rw [hsh, hv1, hv2, ← mul_min_of_nonneg _ _ hs.le, ← mul_max_of_nonneg _ _ hs.le,
        ← mul_min_of_nonneg _ _ hs.le, intSqLinear_scale hs]
    by_cases ht : min d (max a (b / 2) - (b - d) / 2) ≤ c
    · rw [ite_eq_left (mul_le_mul_of_nonneg_left ht hs.le), ite_eq_left ht]; ring
    · rw [ite_eq_right (fun hh => ht (le_of_mul_le_mul_left hh hs)), ite_eq_right ht]; ring

lemma uA_zero_left (c d : ℝ) : uA 0 0 c d = 0 := by
  unfold uA; norm_num

lemma uA_zero_right (a b c : ℝ) : uA a b c c = 0 := by
  unfold uA intSqLinear; dsimp only
  by_cases h : b ≤ max a (b / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have h1 : min c (max a (b / 2) - (b - c) / 2) ≤ c := min_le_left _ _
    have h2 : min c (b - (b - c) / 2) ≤ max c (max a (b / 2) - (b - c) / 2) :=
      le_trans (min_le_left _ _) (le_max_left _ _)
    rw [ite_eq_left h1, ite_eq_left h2, add_zero]

lemma uA_0_diag {b : ℝ} (hb : 0 ≤ b) : uA 0 b 0 b = b ^ 3 / 12 := by
  by_cases h0 : b = 0
  · subst h0; unfold uA intSqLinear; norm_num
  · have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
    unfold uA intSqLinear; dsimp only
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ b / 2),
        ite_eq_right (by linarith : ¬ b ≤ b / 2),
        min_eq_right (by linarith : b / 2 - (b - b) / 2 ≤ b),
        ite_eq_right (by linarith : ¬ b / 2 - (b - b) / 2 ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ b / 2 - (b - b) / 2),
        min_eq_left (by linarith : b ≤ b - (b - b) / 2),
        ite_eq_right (by linarith : ¬ b ≤ b / 2 - (b - b) / 2)]
    ring

lemma uA_le_half_high {a b c d : ℝ}
    (hb : 0 < b) (hab : a ≤ b / 2) (hbd : b ≤ d) (hcv : c ≤ d / 2) :
    uA a b c d = (d / 2 - c) * (b / 2) ^ 2 / 2 + b ^ 3 / 48 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      max_eq_right (by linarith : c ≤ b / 2 - (b - d) / 2),
      min_eq_right (by linarith : b - (b - d) / 2 ≤ d),
      ite_eq_right (by linarith : ¬ b - (b - d) / 2 ≤ b / 2 - (b - d) / 2)]
  by_cases heq : c = d / 2
  · rw [ite_eq_left (by linarith : b / 2 - (b - d) / 2 ≤ c), heq]; ring
  · rw [ite_eq_right (fun h => heq (by linarith) : ¬ b / 2 - (b - d) / 2 ≤ c)]; ring

lemma uA_le_half_low {a b c d : ℝ}
    (hb : 0 < b) (hab : a ≤ b / 2) (hd : 0 < d) (hdb : d ≤ b) (hcv : c ≤ d / 2) :
    uA a b c d = (d / 2 - c) * (b / 2) ^ 2 / 2 + (b ^ 3 - (b - d) ^ 3) / 48 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      max_eq_right (by linarith : c ≤ b / 2 - (b - d) / 2),
      min_eq_left (by linarith : d ≤ b - (b - d) / 2),
      ite_eq_right (by linarith : ¬ d ≤ b / 2 - (b - d) / 2)]
  by_cases heq : c = d / 2
  · rw [ite_eq_left (by linarith : b / 2 - (b - d) / 2 ≤ c), heq]; ring
  · rw [ite_eq_right (fun h => heq (by linarith) : ¬ b / 2 - (b - d) / 2 ≤ c)]; ring

lemma uA_diag_of_ge_half {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) :
    uA a b a b = (b - a) ^ 3 / 6 := by
  by_cases heq : a = b
  · subst heq; unfold uA intSqLinear; dsimp only
    rw [max_eq_left hab, ite_eq_left le_rfl]; ring
  · have hlt : a < b := lt_of_le_of_ne hba heq
    unfold uA intSqLinear; dsimp only
    rw [max_eq_left hab,
        ite_eq_right (by linarith : ¬ b ≤ a),
        min_eq_right (by linarith : a - (b - b) / 2 ≤ b),
        ite_eq_left (by linarith : a - (b - b) / 2 ≤ a),
        max_eq_right (by linarith : a ≤ a - (b - b) / 2),
        min_eq_left (by linarith : b ≤ b - (b - b) / 2),
        ite_eq_right (by linarith : ¬ b ≤ a - (b - b) / 2)]
    ring

lemma uA_off_pos_high {a b c d : ℝ} (hab : a ≤ b / 2) (hb : 0 < b)
    (h_v1 : b / 2 - (b - d) / 2 ≤ c) (h_v2 : c ≤ (b + d) / 2)
    (h_d : (b + d) / 2 ≤ d) :
    uA a b c d = ((b + d) / 2 - c) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      ite_eq_left h_v1,
      max_eq_left h_v1,
      min_eq_right (by linarith : b - (b - d) / 2 ≤ d)]
  by_cases hcc : c = (b + d) / 2
  · rw [ite_eq_left (by linarith : b - (b - d) / 2 ≤ c), hcc]; ring
  · rw [ite_eq_right (fun h => hcc (by linarith) : ¬ b - (b - d) / 2 ≤ c)]; ring

lemma uA_zero_of_v2_le {a b c d : ℝ} (hv2 : b - (b - d) / 2 ≤ c) :
    uA a b c d = 0 := by
  unfold uA intSqLinear; dsimp only
  by_cases h : b ≤ max a (b / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hL : max a (b / 2) ≤ b := le_of_not_ge h
    have hv1 : max a (b / 2) - (b - d) / 2 ≤ c := by linarith
    have h1 : min d (max a (b / 2) - (b - d) / 2) ≤ c := le_trans (min_le_right _ _) hv1
    have h2 : min d (b - (b - d) / 2) ≤ max c (max a (b / 2) - (b - d) / 2) :=
      le_trans (min_le_right _ _) (le_trans hv2 (le_max_left _ _))
    rw [ite_eq_left h1, ite_eq_left h2, add_zero]

lemma uA_ge_half_flat {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hcd : c ≤ d) (hv1 : d ≤ a - (b - d) / 2) :
    uA a b c d = (d - c) * (b - a) ^ 2 / 2 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_left hv1,
      max_eq_right (by linarith : c ≤ a - (b - d) / 2),
      min_eq_left (by linarith : d ≤ b - (b - d) / 2),
      ite_eq_left (by linarith : d ≤ a - (b - d) / 2)]
  by_cases hcd' : d ≤ c
  · rw [ite_eq_left hcd']; have : d = c := le_antisymm hcd' hcd; subst this; ring
  · rw [ite_eq_right hcd']; ring

lemma uA_ge_half_mm {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : c ≤ a - (b - d) / 2) (hv1d : a - (b - d) / 2 ≤ d)
    (hv2d : b - (b - d) / 2 ≤ d) :
    uA a b c d = (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 + (b - a) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right hv1d,
      max_eq_right hc,
      min_eq_right hv2d,
      ite_eq_right (by linarith : ¬ b - (b - d) / 2 ≤ a - (b - d) / 2)]
  by_cases heq : a - (b - d) / 2 ≤ c
  · have hca : c = a - (b - d) / 2 := le_antisymm hc heq
    rw [ite_eq_left heq, hca]; ring
  · rw [ite_eq_right heq]; ring

lemma uA_ge_half_lm {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : a - (b - d) / 2 ≤ c) (hcv2 : c ≤ b - (b - d) / 2) (hv2d : b - (b - d) / 2 ≤ d) :
    uA a b c d = (b - (b - d) / 2 - c) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right (by linarith : a - (b - d) / 2 ≤ d),
      ite_eq_left hc,
      max_eq_left hc,
      min_eq_right hv2d]
  by_cases heq : b - (b - d) / 2 ≤ c
  · rw [ite_eq_left heq]; have : b - (b - d) / 2 = c := le_antisymm heq hcv2; rw [this]; ring
  · rw [ite_eq_right heq]; ring

lemma uA_ge_half_mr {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : c ≤ a - (b - d) / 2) (hv1d : a - (b - d) / 2 ≤ d) (hdv2 : d ≤ b - (b - d) / 2) :
    uA a b c d = (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 +
      ((b - a) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right hv1d,
      max_eq_right hc,
      min_eq_left hdv2]
  have h1 : (if a - (b - d) / 2 ≤ c then 0
      else (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2) =
      (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 := by
    by_cases hce : a - (b - d) / 2 ≤ c
    · rw [ite_eq_left hce]; have : a - (b - d) / 2 = c := le_antisymm hce hc; rw [this]; ring
    · rw [ite_eq_right hce]
  have h2 : (if d ≤ a - (b - d) / 2 then 0
      else ((b - (b - d) / 2 - (a - (b - d) / 2)) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6) =
      ((b - a) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
    by_cases hde : d ≤ a - (b - d) / 2
    · have hda : d = a - (b - d) / 2 := le_antisymm hde hv1d
      rw [ite_eq_left hde]
      have hba_eq : b - a = b - (b - d) / 2 - d := by linarith
      rw [hba_eq]; ring
    · rw [ite_eq_right hde]; ring
  rw [h1, h2]

lemma uA_ge_half_lr {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : a - (b - d) / 2 ≤ c) (hcd : c ≤ d) (hdv2 : d ≤ b - (b - d) / 2) :
    uA a b c d = ((b - (b - d) / 2 - c) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right (by linarith : a - (b - d) / 2 ≤ d),
      ite_eq_left hc,
      max_eq_left hc,
      min_eq_left hdv2]
  by_cases heq : d ≤ c
  · rw [ite_eq_left heq]; have : d = c := le_antisymm heq hcd; subst this; ring
  · rw [ite_eq_right heq]; ring

/-! ### Part 1: Self-term Nonnegativity (`selfTerm m b ≥ 0`) -/

lemma selfTerm_unit_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ selfTerm t 1 := by
  unfold selfTerm
  by_cases h0 : t = 0
  · subst h0
    have hz1 : uA 0 0 0 0 = 0 := uA_zero_left 0 0
    have hz2 : uA 0 0 0 1 = 0 := uA_zero_left 0 1
    have hz3 : uA 0 1 0 0 = 0 := uA_zero_right 0 1 0
    rw [hz1, hz2, hz3]; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    by_cases hth : t ≤ 1 / 2
    · have h1 := uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)
      have h2 := uA_0_diag ht0
      have h3 := uA_le_half_high htpos (by linarith : (0 : ℝ) ≤ t / 2) ht1
        (by linarith : t ≤ 1 / 2)
      have h4 := uA_le_half_low (by norm_num : (0 : ℝ) < 1) (by linarith : t ≤ 1 / 2)
        htpos ht1 (by linarith : (0 : ℝ) ≤ t / 2)
      have h5 := uA_le_half_high (by norm_num : (0 : ℝ) < 1) (by linarith : t ≤ 1 / 2)
        le_rfl (by linarith : t ≤ 1 / 2)
      have : uA 0 1 0 1 - uA 0 t 0 t - uA 0 t t 1 - uA t 1 0 t - uA t 1 t 1 = 0 := by
        rw [h1, h2, h3, h4, h5]; ring
      linarith
    · push Not at hth
      by_cases h1eq : t = 1
      · subst h1eq
        have hz1 : uA 1 1 0 1 = 0 := by unfold uA; norm_num
        have hz2 : uA 1 1 1 1 = 0 := by unfold uA; norm_num
        have hz3 : uA 0 1 1 1 = 0 := uA_zero_right 0 1 1
        rw [hz1, hz2, hz3]; linarith
      · have htlt : t < 1 := lt_of_le_of_ne ht1 h1eq
        have h1 := uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)
        have h2 := uA_0_diag ht0
        have h3 := uA_off_pos_high (by linarith : (0 : ℝ) ≤ t / 2) htpos
          (by linarith : t / 2 - (t - 1) / 2 ≤ t)
          (by linarith : t ≤ (t + 1) / 2)
          (by linarith : (t + 1) / 2 ≤ 1)
        have h4 : uA t 1 0 t =
            ((3 * t - 1) / 2) * (1 - t) ^ 2 / 2 +
            (((1 + t) / 2 - (3 * t - 1) / 2) ^ 3 - ((1 + t) / 2 - t) ^ 3) / 6 := by
          unfold uA intSqLinear; dsimp only
          rw [max_eq_left hth.le,
              ite_eq_right (by linarith : ¬ (1 : ℝ) ≤ t),
              min_eq_right (by linarith : t - (1 - t) / 2 ≤ t),
              ite_eq_right (by linarith : ¬ t - (1 - t) / 2 ≤ 0),
              max_eq_right (by linarith : (0 : ℝ) ≤ t - (1 - t) / 2),
              min_eq_left (by linarith : t ≤ 1 - (1 - t) / 2),
              ite_eq_right (by linarith : ¬ t ≤ t - (1 - t) / 2)]
          ring
        have h5 := uA_diag_of_ge_half (by linarith : (1 : ℝ) / 2 ≤ t) ht1
        have heq : uA 0 1 0 1 - uA 0 t 0 t - uA 0 t t 1 - uA t 1 0 t - uA t 1 t 1 =
            t * (t - 1 / 2) * (1 - t) / 2 := by
          rw [h1, h2, h3, h4, h5]; ring
        rw [heq]
        have h1 : 0 ≤ t * (t - 1 / 2) := mul_nonneg ht0 (by linarith)
        have h2 : 0 ≤ 1 - t := by linarith
        exact div_nonneg (mul_nonneg h1 h2) (by norm_num)

lemma selfTerm_nonneg {m b : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) : 0 ≤ selfTerm m b := by
  by_cases hb0 : b = 0
  · subst hb0
    have hm0 : m = 0 := le_antisymm hmb hm
    subst hm0; unfold selfTerm; rw [uA_zero_left]; ring_nf; linarith
  · have hbpos : 0 < b := lt_of_le_of_ne (le_trans hm hmb) (Ne.symm hb0)
    have hscale : selfTerm m b = b ^ 3 * selfTerm (m / b) 1 := by
      unfold selfTerm
      have hm_eq : b * (m / b) = m := mul_div_cancel₀ m (ne_of_gt hbpos)
      have h1_eq : b * (1 : ℝ) = b := mul_one b
      have h0_eq : b * (0 : ℝ) = 0 := mul_zero b
      have hs : ∀ a1 b1 c1 d1 : ℝ,
          b ^ 3 * uA a1 b1 c1 d1 = uA (b * a1) (b * b1) (b * c1) (b * d1) :=
        fun a1 b1 c1 d1 => (uA_scale hbpos a1 b1 c1 d1).symm
      rw [mul_sub, mul_sub, mul_sub, mul_sub, hs, hs, hs, hs, hs, hm_eq, h1_eq, h0_eq]
    rw [hscale]
    exact mul_nonneg (by positivity)
      (selfTerm_unit_nonneg (div_nonneg hm hbpos.le) ((div_le_one hbpos).mpr hmb))

/-! ### Part 2: Right Cross-term Nonnegativity (`crossRight m b c d ≥ 0`) -/

lemma uA_0_x_c_1_ge_half {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    uA 0 x c 1 = if x ≤ 2 * c - 1 then 0 else ((x + 1) / 2 - c) ^ 3 / 6 := by
  by_cases hx0' : x = 0
  · subst hx0'
    rw [uA_zero_left, ite_eq_left (by linarith)]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
    by_cases h : x ≤ 2 * c - 1
    · rw [ite_eq_left h]
      exact uA_zero_of_v2_le (by linarith)
    · rw [ite_eq_right h]
      exact uA_off_pos_high (by linarith) hxpos (by linarith) (by linarith) (by linarith)

lemma uA_c_1_0_x_ge_half {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    uA c 1 0 x = if x ≤ 2 * c - 1 then x * (1 - c) ^ 2 / 2
                 else (c - (1 - x) / 2) * (1 - c) ^ 2 / 2 +
                   ((1 - c) ^ 3 - (1 - (1 - x) / 2 - x) ^ 3) / 6 := by
  by_cases hc1' : c = 1
  · subst hc1'
    have h0 : uA 1 1 0 x = 0 := by unfold uA; norm_num
    rw [h0]
    split_ifs with h
    · ring
    · have : x = 1 := by linarith
      subst this; ring
  · have hclt : c < 1 := lt_of_le_of_ne hc1 hc1'
    by_cases h : x ≤ 2 * c - 1
    · rw [ite_eq_left h]
      have := uA_ge_half_flat (by linarith : (1 : ℝ) / 2 ≤ c) hclt hx0 (by linarith : x ≤ c - (1 - x) / 2)
      linarith
    · rw [ite_eq_right h]
      have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
        (by linarith : (0 : ℝ) ≤ c - (1 - x) / 2)
        (by linarith : c - (1 - x) / 2 ≤ x)
        (by linarith : x ≤ 1 - (1 - x) / 2)
      linarith

lemma crossRight_unit_nonneg {m b c : ℝ}
    (hm : 0 ≤ m) (hmb : m ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    0 ≤ crossRight m b c 1 := by
  unfold crossRight
  by_cases hc_half : 1 / 2 ≤ c
  · -- Case c ≥ 1/2: regions R2, R3, R4, R6, R7, R8, R9
    have hc1_cases : c = 1 ∨ c < 1 := eq_or_lt_of_le hc1
    rcases hc1_cases with rfl | hclt
    · -- Subcase c = 1: all 6 terms vanish!
      have hz1 : uA 1 1 0 b = 0 := by unfold uA; norm_num
      have hz2 : uA 1 1 0 m = 0 := by unfold uA; norm_num
      have hz3 : uA 1 1 m b = 0 := by unfold uA; norm_num
      have hz4 : uA 0 b 1 1 = 0 := uA_zero_right 0 b 1
      have hz5 : uA 0 m 1 1 = 0 := uA_zero_right 0 m 1
      have hz6 : uA m b 1 1 = 0 := uA_zero_right m b 1
      rw [hz1, hz2, hz3, hz4, hz5, hz6]; norm_num
    · have h0b := uA_0_x_c_1_ge_half (le_trans hm hmb) hbc hc_half hc1
      have h0m := uA_0_x_c_1_ge_half hm (le_trans hmb hbc) hc_half hc1
      have hc0b := uA_c_1_0_x_ge_half (le_trans hm hmb) hbc hc_half hc1
      have hc0m := uA_c_1_0_x_ge_half hm (le_trans hmb hbc) hc_half hc1
      by_cases hmb_eq : m = b
      · subst hmb_eq
        have hz1 : uA m m c 1 = 0 := by unfold uA; rw [max_eq_left (by linarith : m / 2 ≤ m), ite_eq_left le_rfl]
        have hz2 : uA c 1 m m = 0 := uA_zero_right c 1 m
        rw [hz1, hz2]; linarith
      · have hmblt : m < b := lt_of_le_of_ne hmb hmb_eq
        by_cases hb_cut : b ≤ 2 * c - 1
        · -- R2, R6: all terms cancel to 0!
          have hm_cut : m ≤ 2 * c - 1 := le_trans hmb hb_cut
          have hmb_c : uA m b c 1 = 0 := uA_zero_of_v2_le (by linarith)
          have hcm_b : uA c 1 m b = (b - m) * (1 - c) ^ 2 / 2 :=
            uA_ge_half_flat (by linarith) hclt hmb (by linarith)
          have hzero : (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
              (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) = 0 := by
            rw [h0b, h0m, hc0b, hc0m, ite_eq_left hb_cut, ite_eq_left hm_cut,
                ite_eq_left hb_cut, ite_eq_left hm_cut, hmb_c, hcm_b]; ring
          linarith
        · -- R3, R7: m ≤ 2c - 1 < b
          push Not at hb_cut
          by_cases hm_cut : m ≤ 2 * c - 1
          · have hmb_c : uA m b c 1 = ((b + 1) / 2 - c) ^ 3 / 6 := by
              by_cases hm_half : m ≤ b / 2
              · exact uA_off_pos_high hm_half (by linarith) (by linarith) (by linarith) (by linarith)
              · push Not at hm_half
                have := uA_ge_half_lm (c := c) (d := 1) hm_half.le hmblt (by linarith) (by linarith) (by linarith)
                linarith
            have hcm_b : uA c 1 m b = (c - (1 - b) / 2 - m) * (1 - c) ^ 2 / 2 +
                ((1 - c) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
              have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                (by linarith : m ≤ c - (1 - b) / 2)
                (by linarith : c - (1 - b) / 2 ≤ b)
                (by linarith : b ≤ 1 - (1 - b) / 2)
              linarith
            have hzero : (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) = 0 := by
              rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut), ite_eq_left hm_cut,
                  ite_eq_right (not_le.mpr hb_cut), ite_eq_left hm_cut, hmb_c, hcm_b]; ring
            linarith
          · push Not at hm_cut
            by_cases h2mb : 2 * m - b ≤ 2 * c - 1
            · -- R4, R8: (1 + m - 2c)^2 * (2 - c - m) / 24 ≥ 0!
              have hmb_c : uA m b c 1 = ((b + 1) / 2 - c) ^ 3 / 6 := by
                by_cases hm_half : m ≤ b / 2
                · exact uA_off_pos_high hm_half (by linarith) (by linarith) (by linarith) (by linarith)
                · push Not at hm_half
                  have := uA_ge_half_lm (c := c) (d := 1) hm_half.le hmblt (by linarith) (by linarith) (by linarith)
                  linarith
              have hcm_b : uA c 1 m b =
                  (c - (1 - b) / 2 - m) * (1 - c) ^ 2 / 2 +
                  ((1 - c) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
                have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                  (by linarith : m ≤ c - (1 - b) / 2)
                  (by linarith : c - (1 - b) / 2 ≤ b)
                  (by linarith : b ≤ 1 - (1 - b) / 2)
                linarith
              have heq :
                  (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                    (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
                  (1 + m - 2 * c) ^ 2 * (2 - c - m) / 24 := by
                rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), hmb_c, hcm_b]
                ring
              rw [heq]
              have h2cm : 0 ≤ 2 - c - m := by linarith
              exact div_nonneg (mul_nonneg (sq_nonneg _) h2cm) (by norm_num)
            · -- R9: 24 * crossRight = (b - m) * (6su + 3r(u - s) - r^2) ≥ (b - m) * (6su + 5r^2) ≥ 0!
              push Not at h2mb
              have hm_half : b / 2 ≤ m := by linarith
              have hmb_c : uA m b c 1 =
                  (m - (b - 1) / 2 - c) * (b - m) ^ 2 / 2 + (b - m) ^ 3 / 6 :=
                uA_ge_half_mm hm_half hmblt (by linarith) (by linarith) (by linarith)
              have hcm_b : uA c 1 m b =
                  ((1 - (1 - b) / 2 - m) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 :=
                uA_ge_half_lr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                  (by linarith : c - (1 - b) / 2 ≤ m) hmb (by linarith : b ≤ 1 - (1 - b) / 2)
              set u : ℝ := 1 - c
              set s : ℝ := (2 * m - b) - (2 * c - 1)
              set r : ℝ := b - m
              have hu : 0 ≤ u := by linarith
              have hs : 0 ≤ s := by linarith
              have hr : 0 ≤ r := by linarith
              have hsr : s + 2 * r ≤ u := by simp only [u, s, r]; linarith
              have heq :
                  (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                    (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
                  r * (6 * s * u + 3 * r * (u - s) - r ^ 2) / 24 := by
                rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), hmb_c, hcm_b]
                simp only [u, s, r]; ring
              rw [heq]
              have hinner : 0 ≤ 6 * s * u + 3 * r * (u - s) - r ^ 2 := by nlinarith
              exact div_nonneg (mul_nonneg hr hinner) (by norm_num)
  · -- Case c < 1/2: regions R1 and R5
    push Not at hc_half
    by_cases hm0 : m = 0
    · subst hm0
      rw [uA_zero_left, uA_zero_right c 1 0]; ring_nf; linarith
    · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have hbpos : 0 < b := lt_of_lt_of_le hmpos hmb
      have h0b := uA_le_half_high hbpos (by linarith : (0 : ℝ) ≤ b / 2) (le_trans hbc hc1)
        (by linarith : c ≤ 1 / 2)
      have h0m := uA_le_half_high hmpos (by linarith : (0 : ℝ) ≤ m / 2) (le_trans hmb (le_trans hbc hc1))
        (by linarith : c ≤ 1 / 2)
      have hc0b := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hbpos (le_trans hbc hc1)
        (by linarith : (0 : ℝ) ≤ b / 2)
      have hc0m := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hmpos (le_trans hmb (le_trans hbc hc1))
        (by linarith : (0 : ℝ) ≤ m / 2)
      by_cases hm_half : m ≤ b / 2
      · -- R1: crossRight = m^2 * (3c - m) / 24 ≥ 0!
        have hmb_c := uA_le_half_high hbpos hm_half (le_trans hbc hc1) (by linarith : c ≤ 1 / 2)
        have hcm_b := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hbpos (le_trans hbc hc1) hm_half
        have heq :
            (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
              (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
            m ^ 2 * (3 * c - m) / 24 := by
          rw [h0b, h0m, hc0b, hc0m, hmb_c, hcm_b]; ring
        rw [heq]
        have h3cm : 0 ≤ 3 * c - m := by linarith
        exact div_nonneg (mul_nonneg (sq_nonneg m) h3cm) (by norm_num)
      · -- R5: 24 * crossRight = (b - m) * Q5(m, b, c) ≥ 0!
        push Not at hm_half
        by_cases hmb_eq : m = b
        · subst hmb_eq
          have hz1 : uA m m c 1 = 0 := by unfold uA; rw [max_eq_left (by linarith : m / 2 ≤ m), ite_eq_left le_rfl]
          have hz2 : uA c 1 m m = 0 := uA_zero_right c 1 m
          rw [hz1, hz2]; linarith
        · have hmblt : m < b := lt_of_le_of_ne hmb hmb_eq
          have hmb_c : uA m b c 1 =
              (m - (b - 1) / 2 - c) * (b - m) ^ 2 / 2 + (b - m) ^ 3 / 6 :=
            uA_ge_half_mm hm_half.le hmblt (by linarith) (by linarith) (by linarith)
          have hcm_b : uA c 1 m b =
              ((1 - (1 - b) / 2 - m) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
            unfold uA intSqLinear; dsimp only
            rw [max_eq_right hc_half.le,
                ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
                min_eq_right (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ b),
                ite_eq_left (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ m),
                max_eq_left (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ m),
                min_eq_left (by linarith : b ≤ 1 - (1 - b) / 2),
                ite_eq_right (by linarith : ¬ b ≤ m)]
            ring
          set Q5 : ℝ := 6 * (2 * m - b) + 3 * c * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)
          have heq :
              (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
              (b - m) * Q5 / 24 := by
            rw [h0b, h0m, hc0b, hc0m, hmb_c, hcm_b]
            simp only [Q5]; ring
          rw [heq]
          have hQ5_nn : 0 ≤ Q5 := by
            -- Q5 is affine in c ∈ [b, 1/2], so min is attained at c = b or c = 1/2.
            -- Writing t = m / b ∈ [1/2, 1]: both endpoints are affine in b ∈ [0, 1/2],
            -- nonnegative at b = 0, and equal to b * (5t^2 + 2t - 1) / 2 ≥ 5b/8 ≥ 0 at b = 1/2!
            set t : ℝ := m / b
            have ht_eq : m = t * b := (div_mul_cancel₀ m (ne_of_gt hbpos)).symm
            have ht0 : 1 / 2 ≤ t := (le_div_iff₀ hbpos).mpr (by linarith)
            have ht1 : t ≤ 1 := (div_le_one hbpos).mpr hmb
            have hhalf_val : 0 ≤ 5 * t ^ 2 + 2 * t - 1 := by nlinarith
            have hQb : 0 ≤ 6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) := by
              have hfac : 6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) =
                  b * ((1 - 2 * b) * (6 * (2 * t - 1)) + 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2)) := by
                rw [ht_eq]; ring
              rw [hfac]
              have h1 : 0 ≤ 1 - 2 * b := by linarith
              have h2 : 0 ≤ 6 * (2 * t - 1) := by linarith
              have h3 : 0 ≤ 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2) := by positivity
              exact mul_nonneg hbpos.le (add_nonneg (mul_nonneg h1 h2) h3)
            have hQh : 0 ≤ 6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) := by
              have hfac : 6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) =
                  b * ((1 - 2 * b) * (3 / 2 * (3 * t - 1)) + 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2)) := by
                rw [ht_eq]; ring
              rw [hfac]
              have h1 : 0 ≤ 1 - 2 * b := by linarith
              have h2 : 0 ≤ 3 / 2 * (3 * t - 1) := by linarith
              have h3 : 0 ≤ 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2) := by positivity
              exact mul_nonneg hbpos.le (add_nonneg (mul_nonneg h1 h2) h3)
            -- Linear interpolation between c = b and c = 1/2:
            by_cases hcb_eq : b = 1 / 2
            · have hc_eq : c = b := by linarith
              simp only [Q5, hc_eq]; exact hQb
            · have hden : 0 < 1 / 2 - b := by linarith
              set α : ℝ := (1 / 2 - c) / (1 / 2 - b)
              have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
              have hα1 : 0 ≤ 1 - α := by
                have : α ≤ 1 := (div_le_one hden).mpr (by linarith)
                linarith
              have hc_lin : c = α * b + (1 - α) * (1 / 2) := by
                simp only [α]
                have h2 : 1 - 2 * b ≠ 0 := by linarith
                field_simp [ne_of_gt hden, h2]
                ring
              have hQ_lin : Q5 =
                  α * (6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)) +
                  (1 - α) * (6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)) := by
                simp only [Q5]; rw [hc_lin]; ring
              rw [hQ_lin]
              exact add_nonneg (mul_nonneg hα0 hQb) (mul_nonneg hα1 hQh)
          exact div_nonneg (mul_nonneg (by linarith) hQ5_nn) (by norm_num)

lemma crossRight_nonneg {m b c d : ℝ}
    (hm : 0 ≤ m) (hmb : m ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    0 ≤ crossRight m b c d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hm0 : m = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst hm0; subst hb0; subst hc0
    unfold crossRight; rw [uA_zero_left]; ring_nf; linarith
  · have hdpos : 0 < d := lt_of_le_of_ne (le_trans hm (le_trans hmb (le_trans hbc hcd))) (Ne.symm hd0)
    have hscale : crossRight m b c d = d ^ 3 * crossRight (m / d) (b / d) (c / d) 1 := by
      unfold crossRight
      have hm_eq : d * (m / d) = m := mul_div_cancel₀ m (ne_of_gt hdpos)
      have hb_eq : d * (b / d) = b := mul_div_cancel₀ b (ne_of_gt hdpos)
      have hc_eq : d * (c / d) = c := mul_div_cancel₀ c (ne_of_gt hdpos)
      have h1_eq : d * (1 : ℝ) = d := mul_one d
      have h0_eq : d * (0 : ℝ) = 0 := mul_zero d
      have hs : ∀ a1 b1 c1 d1 : ℝ,
          d ^ 3 * uA a1 b1 c1 d1 = uA (d * a1) (d * b1) (d * c1) (d * d1) :=
        fun a1 b1 c1 d1 => (uA_scale hdpos a1 b1 c1 d1).symm
      rw [mul_add, mul_sub, mul_sub, mul_sub, mul_sub, hs, hs, hs, hs, hs, hs,
          hm_eq, hb_eq, hc_eq, h1_eq, h0_eq]
    rw [hscale]
    exact mul_nonneg (by positivity)
      (crossRight_unit_nonneg
        (div_nonneg hm hdpos.le)
        (div_le_div_of_nonneg_right hmb hdpos.le)
        (div_le_div_of_nonneg_right hbc hdpos.le)
        ((div_le_one hdpos).mpr hcd))

/-! ### Part 3: Full Theorem over ALL Finite Symmetric Interval Partitions -/

/-- Recursive sum over a list of cells. -/
def listSum (f : ℝ × ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: xs => f x + listSum f xs

lemma listSum_add (f g : ℝ × ℝ → ℝ) (xs : List (ℝ × ℝ)) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; ring

lemma listSum_sub (f g : ℝ × ℝ → ℝ) (xs : List (ℝ × ℝ)) :
    listSum (fun x => f x - g x) xs = listSum f xs - listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; ring

lemma listSum_nonneg {f : ℝ × ℝ → ℝ} {xs : List (ℝ × ℝ)} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    exact add_nonneg (h x (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy))))

/-- Total expected buyer welfare of a finite symmetric interval partition `cs`. -/
def welfare (cs : List (ℝ × ℝ)) : ℝ :=
  2 * listSum (fun I => listSum (fun J => uA I.1 I.2 J.1 J.2) cs) cs

/-- Exact algebraic decomposition of merging the leftmost two cells `(0, m)` and `(m, b)`. -/
lemma welfare_merge_diff (m b : ℝ) (rest : List (ℝ × ℝ)) :
    welfare ((0, b) :: rest) - welfare ((0, m) :: (m, b) :: rest) =
    2 * (selfTerm m b + listSum (fun K => crossRight m b K.1 K.2) rest) := by
  unfold welfare selfTerm crossRight
  have hrow_diff :
      ∀ (xs : List (ℝ × ℝ)),
      listSum (fun I => uA I.1 I.2 0 b + listSum (fun J => uA I.1 I.2 J.1 J.2) rest) xs -
      listSum (fun I => uA I.1 I.2 0 m + (uA I.1 I.2 m b + listSum (fun J => uA I.1 I.2 J.1 J.2) rest)) xs =
      listSum (fun I => uA I.1 I.2 0 b - uA I.1 I.2 0 m - uA I.1 I.2 m b) xs := by
    intro xs
    induction xs with
    | nil => simp [listSum]
    | cons x xs ih => simp only [listSum]; linarith
  have h1 := hrow_diff rest
  have hcross :
      listSum (fun K => uA 0 b K.1 K.2) rest -
        listSum (fun K => uA 0 m K.1 K.2) rest -
        listSum (fun K => uA m b K.1 K.2) rest +
      listSum (fun I => uA I.1 I.2 0 b - uA I.1 I.2 0 m - uA I.1 I.2 m b) rest =
      listSum (fun K =>
        (uA 0 b K.1 K.2 - uA 0 m K.1 K.2 - uA m b K.1 K.2) +
          (uA K.1 K.2 0 b - uA K.1 K.2 0 m - uA K.1 K.2 m b)) rest := by
    rw [listSum_add, listSum_sub, listSum_sub, listSum_sub, listSum_sub]
  simp only [listSum]
  linarith

/-- Validity predicate for a contiguous chain of intervals partitioning `[lo, hi]`. -/
inductive ValidChain : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (x : ℝ) : ValidChain x x []
  | cons {lo mid hi : ℝ} {rest : List (ℝ × ℝ)}
      (h : lo ≤ mid) (hrest : ValidChain mid hi rest) :
      ValidChain lo hi ((lo, mid) :: rest)

lemma ValidChain_mem_ge {lo hi : ℝ} {cs : List (ℝ × ℝ)} (hv : ValidChain lo hi cs) :
    ∀ K ∈ cs, lo ≤ K.1 ∧ K.1 ≤ K.2 := by
  induction hv with
  | nil _ => intro K hK; cases hK
  | cons h hrest ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hmem
    · exact ⟨le_refl _, h⟩
    · have ⟨h1, h2⟩ := ih K hmem
      exact ⟨le_trans h h1, h2⟩

/-- Main induction: for any valid chain `rest` covering `[m, 1]` with `0 ≤ m`,
    `welfare ((0, m) :: rest) ≤ 1 / 6`. -/
lemma welfare_chain_le_one_sixth :
    ∀ (rest : List (ℝ × ℝ)) (m : ℝ), 0 ≤ m → ValidChain m 1 rest →
      welfare ((0, m) :: rest) ≤ 1 / 6 := by
  intro rest
  induction rest with
  | nil =>
    intro m hm hv
    cases hv
    unfold welfare
    simp only [listSum, add_zero]
    rw [uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  | cons _ rest' ih =>
    intro m hm hv
    cases hv with
    | @cons _ b _ _ hmb hrest =>
      have hmerge : welfare ((0, m) :: (m, b) :: rest') ≤ welfare ((0, b) :: rest') := by
        have hdiff := welfare_merge_diff m b rest'
        have hS : 0 ≤ selfTerm m b := selfTerm_nonneg hm hmb
        have hC : 0 ≤ listSum (fun K => crossRight m b K.1 K.2) rest' :=
          listSum_nonneg (fun K hK => by
            have ⟨h1, h2⟩ := ValidChain_mem_ge hrest K hK
            exact crossRight_nonneg hm hmb h1 h2)
        linarith
      exact le_trans hmerge (ih b (le_trans hm hmb) hrest)

/-- **Main Theorem (Conjecture 3.3 of Halpern, Kehne, and Tucker-Foltz, IJCAI 2022):**
    For ALL finite symmetric interval partitions `P` of `[0, 1]` (`ValidChain 0 1 P`),
    total expected buyer welfare is at most the nondisclosure welfare `1 / 6`. -/
theorem sym_interval_disclosure_le_one_sixth {P : List (ℝ × ℝ)}
    (hP : ValidChain 0 1 P) :
    welfare P ≤ 1 / 6 := by
  generalize hlo : (0 : ℝ) = lo at hP
  generalize hhi : (1 : ℝ) = hi at hP
  cases hP with
  | nil =>
    have : (0 : ℝ) = 1 := hlo.trans hhi.symm
    norm_num at this
  | cons h0m hrest =>
    subst hlo; subst hhi
    exact welfare_chain_le_one_sixth _ _ h0m hrest

#print axioms uA_scale
#print axioms selfTerm_nonneg
#print axioms crossRight_unit_nonneg
#print axioms crossRight_nonneg
#print axioms welfare_merge_diff
#print axioms sym_interval_disclosure_le_one_sixth

end DisclosureSymmetricNothingFull
