import Mathlib

set_option autoImplicit false

/-!
# Wave 41 — `G24LegendreCore`

Standalone Lean 4 formalization of the exact Variance–MMSE–Legendre dual core
from `wave34-g24-entry-gap/W34_G24_GAP_REPORT.md` (Witness 5, `N = 2`,
`k = 0.05`, `kappa = sqrt(0.1)`, `f = 0.20`).

Main results:
1. `variance_mmse_dual` and `variance_mmse_dual_hilbert`:
   From the two covariance projections (CS-1) `G^2 ≤ (1 - r_v)(1 - D)` and
   (CS-2) `G^2 ≤ r_v D`, we obtain `G^2 ≤ D(1 - D)` and `G ≤ √(D(1 - D))`.
2. `dual_cs_max_min` and `gaussian_strategy_tight`:
   The minimax bound `max_{r_v ∈ [0,1]} min{(1 - r_v)(1 - D), r_v D} = D(1 - D)`
   is attained at `r_v = 1 - D`, and every Gaussian linear strategy `X = b v`
   achieves exact equality.
3. `legendre_upper_bound`, `legendre_attained`, `legendre_isGreatest`:
   Closed-form Legendre transform `g*(λ) = (√(1 + λ^2) - λ) / 2` for all `λ > 0`,
   via the exact algebraic identity
   `(g*(λ) + λ D)^2 - D(1 - D) = (1 + λ^2)(D - D*(λ))^2`.
4. `g24_certified_J_bound`, `g24_gStar_w34_ub`, `g24_entry_margin_cert`:
   Certified rational/interval arithmetic yielding `J ≤ 0.19308511 < 0.20`
   at `λ = 351/1000`, `T = 1236/1000`.
5. Concrete semantic witnesses including the 3-point MMSE barrier check.
-/

namespace G24LegendreCore

open Real Set

/-! ## Section 1: Exact Variance–MMSE–Legendre Dual -/

/-- Exact scalar form of the dual Cauchy–Schwarz bound:
from `G^2 ≤ (1 - r_v) * (1 - D)` (CS-1) and `G^2 ≤ r_v * D` (CS-2),
we get `G^2 ≤ D * (1 - D)`. -/
theorem variance_mmse_dual_sq {G D r_v : ℝ}
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hcs1 : G ^ 2 ≤ (1 - r_v) * (1 - D))
    (hcs2 : G ^ 2 ≤ r_v * D) :
    G ^ 2 ≤ D * (1 - D) := by
  have h1 : D * G ^ 2 ≤ D * ((1 - r_v) * (1 - D)) :=
    mul_le_mul_of_nonneg_left hcs1 hD0
  have h2 : (1 - D) * G ^ 2 ≤ (1 - D) * (r_v * D) :=
    mul_le_mul_of_nonneg_left hcs2 (by linarith)
  linarith

/-- Square-root form of the dual Cauchy–Schwarz bound: `G ≤ √(D * (1 - D))`. -/
theorem variance_mmse_dual {G D r_v : ℝ}
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hcs1 : G ^ 2 ≤ (1 - r_v) * (1 - D))
    (hcs2 : G ^ 2 ≤ r_v * D) :
    G ≤ Real.sqrt (D * (1 - D)) := by
  have hsq : G ^ 2 ≤ D * (1 - D) := variance_mmse_dual_sq hD0 hD1 hcs1 hcs2
  exact Real.le_sqrt_of_sq_le hsq

/-- Abstract Hilbert-space (`L²`) derivation of `G^2 ≤ D * (1 - D)` directly from
two Cauchy–Schwarz covariance projections:
- (CS-1): `G = ⟪P, Z_hat⟫` with `‖P‖^2 = 1 - r_v`, `‖Z_hat‖^2 = 1 - D`.
- (CS-2): `G = -⟪v_res, Z_res⟫` with `‖v_res‖^2 = r_v`, `‖Z_res‖^2 = D`. -/
theorem variance_mmse_dual_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P v_res Z_hat Z_res : E) (G D r_v : ℝ)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hP : ‖P‖ ^ 2 = 1 - r_v)
    (hvr : ‖v_res‖ ^ 2 = r_v)
    (hZh : ‖Z_hat‖ ^ 2 = 1 - D)
    (hZr : ‖Z_res‖ ^ 2 = D)
    (hG1 : G = inner ℝ P Z_hat)
    (hG2 : G = -inner ℝ v_res Z_res) :
    G ^ 2 ≤ D * (1 - D) ∧ G ≤ Real.sqrt (D * (1 - D)) := by
  have hcs1 : G ^ 2 ≤ (1 - r_v) * (1 - D) := by
    have habs : |inner ℝ P Z_hat| ≤ ‖P‖ * ‖Z_hat‖ := abs_real_inner_le_norm P Z_hat
    have hsq : (inner ℝ P Z_hat) ^ 2 ≤ (‖P‖ * ‖Z_hat‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hG1]
    calc (inner ℝ P Z_hat) ^ 2 ≤ (‖P‖ * ‖Z_hat‖) ^ 2 := hsq
      _ = ‖P‖ ^ 2 * ‖Z_hat‖ ^ 2 := mul_pow _ _ 2
      _ = (1 - r_v) * (1 - D) := by rw [hP, hZh]
  have hcs2 : G ^ 2 ≤ r_v * D := by
    have habs : |inner ℝ v_res Z_res| ≤ ‖v_res‖ * ‖Z_res‖ := abs_real_inner_le_norm v_res Z_res
    have hsq : (inner ℝ v_res Z_res) ^ 2 ≤ (‖v_res‖ * ‖Z_res‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hG2, neg_sq]
    calc (inner ℝ v_res Z_res) ^ 2 ≤ (‖v_res‖ * ‖Z_res‖) ^ 2 := hsq
      _ = ‖v_res‖ ^ 2 * ‖Z_res‖ ^ 2 := mul_pow _ _ 2
      _ = r_v * D := by rw [hvr, hZr]
  exact ⟨variance_mmse_dual_sq hD0 hD1 hcs1 hcs2,
         variance_mmse_dual hD0 hD1 hcs1 hcs2⟩

/-- Exact minimax identity: for every `D ∈ [0, 1]`,
`min((1 - r_v)(1 - D), r_v D)` is maximized over `r_v ∈ [0, 1]` at `r_v = 1 - D`,
with maximum value `D * (1 - D)`. -/
theorem dual_cs_max_min {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    IsGreatest ((fun r_v => min ((1 - r_v) * (1 - D)) (r_v * D)) '' Icc (0 : ℝ) 1)
      (D * (1 - D)) := by
  constructor
  · refine ⟨1 - D, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [sub_sub_cancel]
    rw [mul_comm (1 - D) D, min_self]
  · rintro y ⟨r_v, _, rfl⟩
    have h1 : D * min ((1 - r_v) * (1 - D)) (r_v * D) ≤ D * ((1 - r_v) * (1 - D)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hD0
    have h2 : (1 - D) * min ((1 - r_v) * (1 - D)) (r_v * D) ≤ (1 - D) * (r_v * D) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith

/-- Tightness for every Gaussian linear strategy `X = b v`:
`D = b^2 / (b^2 + 1)`, `G = b / (b^2 + 1)` satisfy `G^2 = D * (1 - D)` identically. -/
theorem gaussian_strategy_tight (b : ℝ) :
    let D := b ^ 2 / (b ^ 2 + 1)
    let G := b / (b ^ 2 + 1)
    G ^ 2 = D * (1 - D) ∧ (0 ≤ b → G = Real.sqrt (D * (1 - D))) := by
  dsimp only
  have hpos : 0 < b ^ 2 + 1 := by positivity
  have hne : b ^ 2 + 1 ≠ 0 := ne_of_gt hpos
  have hsq : (b / (b ^ 2 + 1)) ^ 2 = b ^ 2 / (b ^ 2 + 1) * (1 - b ^ 2 / (b ^ 2 + 1)) := by
    field_simp
    ring
  refine ⟨hsq, ?_⟩
  intro hb
  rw [← hsq, Real.sqrt_sq (div_nonneg hb (le_of_lt hpos))]

/-! ## Section 2: Closed-Form Legendre Transform `g*(λ)` -/

/-- Exact Legendre transform `g*(λ) = (√(1 + λ^2) - λ) / 2`. -/
noncomputable def gStar (lam : ℝ) : ℝ :=
  (Real.sqrt (1 + lam ^ 2) - lam) / 2

/-- Unique maximizer `D*(λ) = (1 - λ / √(1 + λ^2)) / 2` in `(0, 1/2)` for `λ > 0`. -/
noncomputable def DStar (lam : ℝ) : ℝ :=
  (1 - lam / Real.sqrt (1 + lam ^ 2)) / 2

lemma sqrt_one_add_sq_pos (lam : ℝ) : 0 < Real.sqrt (1 + lam ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma gStar_pos (lam : ℝ) : 0 < gStar lam := by
  unfold gStar
  have h : lam < Real.sqrt (1 + lam ^ 2) := by
    by_cases hl : 0 ≤ lam
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · linarith [sqrt_one_add_sq_pos lam]
  linarith

lemma DStar_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    DStar lam ∈ Ioo (0 : ℝ) (1 / 2) := by
  unfold DStar
  have hs : 0 < Real.sqrt (1 + lam ^ 2) := sqrt_one_add_sq_pos lam
  have hlt : lam < Real.sqrt (1 + lam ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  constructor
  · have : lam / Real.sqrt (1 + lam ^ 2) < 1 := (div_lt_one hs).mpr hlt
    linarith
  · have : 0 < lam / Real.sqrt (1 + lam ^ 2) := div_pos hlam hs
    linarith

/-- Core exact quadratic completion-of-squares identity behind the Legendre transform:
`(g*(λ) + λ D)^2 - D(1 - D) = (1 + λ^2)(D - D*(λ))^2`. -/
theorem legendre_square_identity (lam D : ℝ) :
    (gStar lam + lam * D) ^ 2 - D * (1 - D) = (1 + lam ^ 2) * (D - DStar lam) ^ 2 := by
  unfold gStar DStar
  set s := Real.sqrt (1 + lam ^ 2) with hs_def
  have hs_pos : 0 < s := sqrt_one_add_sq_pos lam
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [hs_sq]
  congr 1
  nlinarith [hs_sq]

/-- Global Legendre upper bound: for every `λ > 0` and `D ∈ [0, 1]`,
`√(D(1 - D)) - λ D ≤ g*(λ)`. -/
theorem legendre_upper_bound {lam D : ℝ} (hlam : 0 < lam) (hD0 : 0 ≤ D) :
    Real.sqrt (D * (1 - D)) - lam * D ≤ gStar lam := by
  have hnonneg : 0 ≤ gStar lam + lam * D := by
    have hg := gStar_pos lam
    nlinarith
  have hsq : D * (1 - D) ≤ (gStar lam + lam * D) ^ 2 := by
    have hid := legendre_square_identity lam D
    have hrhs : 0 ≤ (1 + lam ^ 2) * (D - DStar lam) ^ 2 := by positivity
    linarith
  have hsqrt : Real.sqrt (D * (1 - D)) ≤ gStar lam + lam * D :=
    Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
  linarith

/-- Exact attainment of `g*(λ)` at `D = D*(λ)`. -/
theorem legendre_attained {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (DStar lam * (1 - DStar lam)) - lam * DStar lam = gStar lam := by
  have hD := DStar_mem_Ioo hlam
  have hnonneg : 0 ≤ gStar lam + lam * DStar lam := by
    have hg := gStar_pos lam
    nlinarith [hD.1]
  have hid := legendre_square_identity lam (DStar lam)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hid
  have hsq : DStar lam * (1 - DStar lam) = (gStar lam + lam * DStar lam) ^ 2 := by linarith
  rw [hsq, Real.sqrt_sq hnonneg]
  ring

/-- `g*(λ)` is the exact greatest value of `√(D(1 - D)) - λ D` on `[0, 1/2]`. -/
theorem legendre_isGreatest_half {lam : ℝ} (hlam : 0 < lam) :
    IsGreatest ((fun D => Real.sqrt (D * (1 - D)) - lam * D) '' Icc (0 : ℝ) (1 / 2))
      (gStar lam) := by
  constructor
  · have hD := DStar_mem_Ioo hlam
    exact ⟨DStar lam, ⟨le_of_lt hD.1, le_of_lt hD.2⟩, legendre_attained hlam⟩
  · rintro y ⟨D, hD, rfl⟩
    exact legendre_upper_bound hlam hD.1

/-- `g*(λ)` is also the exact greatest value on the full interval `[0, 1]`. -/
theorem legendre_isGreatest_unit {lam : ℝ} (hlam : 0 < lam) :
    IsGreatest ((fun D => Real.sqrt (D * (1 - D)) - lam * D) '' Icc (0 : ℝ) 1)
      (gStar lam) := by
  constructor
  · have hD := DStar_mem_Ioo hlam
    exact ⟨DStar lam, ⟨le_of_lt hD.1, by linarith [hD.2]⟩, legendre_attained hlam⟩
  · rintro y ⟨D, hD, rfl⟩
    exact legendre_upper_bound hlam hD.1

/-- `g*` is strictly decreasing on `(0, ∞)`. -/
theorem gStar_strictAnti {lam1 lam2 : ℝ} (h : lam1 < lam2) :
    gStar lam2 < gStar lam1 := by
  unfold gStar
  have hpos1 : 0 < Real.sqrt (1 + lam1 ^ 2) := sqrt_one_add_sq_pos lam1
  have hpos2 : 0 < Real.sqrt (1 + lam2 ^ 2) := sqrt_one_add_sq_pos lam2
  have hdiff : Real.sqrt (1 + lam2 ^ 2) - Real.sqrt (1 + lam1 ^ 2) < lam2 - lam1 := by
    by_cases hcmp : Real.sqrt (1 + lam2 ^ 2) ≤ Real.sqrt (1 + lam1 ^ 2)
    · linarith
    · push Not at hcmp
      have hsq_diff : (Real.sqrt (1 + lam2 ^ 2) - Real.sqrt (1 + lam1 ^ 2)) *
          (Real.sqrt (1 + lam2 ^ 2) + Real.sqrt (1 + lam1 ^ 2)) =
          lam2 ^ 2 - lam1 ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + lam1 ^ 2 by positivity),
                   Real.sq_sqrt (show 0 ≤ 1 + lam2 ^ 2 by positivity)]
      have hsum_gt : lam1 + lam2 < Real.sqrt (1 + lam1 ^ 2) + Real.sqrt (1 + lam2 ^ 2) := by
        have h1 : lam1 < Real.sqrt (1 + lam1 ^ 2) := by
          by_cases hl : 0 ≤ lam1
          · exact Real.lt_sqrt_of_sq_lt (by linarith)
          · linarith
        have h2 : lam2 < Real.sqrt (1 + lam2 ^ 2) := by
          by_cases hl : 0 ≤ lam2
          · exact Real.lt_sqrt_of_sq_lt (by linarith)
          · linarith
        linarith
      nlinarith
  linarith

/-! ## Section 3: Certified Arithmetic (`wave34-g24-entry-gap/W34_G24_GAP_REPORT.md`) -/

/-- Witness 5 entry parameters: `k = 0.05`, `κ = √(0.1)`, `f = 0.20`, `λ = 0.351`, `T = 1.236`. -/
noncomputable def lamW34 : ℝ := 351 / 1000
noncomputable def TW34 : ℝ := 1236 / 1000
noncomputable def feeW34 : ℝ := 20 / 100
noncomputable def gStarW34UB : ℝ := 3544058879 / 10000000000
noncomputable def supXW34UB : ℝ := 317643305 / 10000000000
noncomputable def JW34UB : ℝ := 19308511 / 100000000
noncomputable def JW29Opt : ℝ := 19625020 / 100000000
noncomputable def JW30Cert : ℝ := 19651042 / 100000000
noncomputable def JPrimalW34 : ℝ := 15479881 / 100000000

/-- Certified upper bound on `g*(351/1000) ≤ 0.3544058879` by exact rational squaring. -/
theorem gStar_w34_ub : gStar lamW34 ≤ gStarW34UB := by
  unfold gStar lamW34 gStarW34UB
  have hs : Real.sqrt (1 + (351 / 1000 : ℝ) ^ 2) ≤ 2 * (3544058879 / 10000000000) + 351 / 1000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  linarith

/-- Exact certified dual bound `J ≤ 0.19308511 < 0.20` from `2 J ≤ g*(λ) + sup_x`. -/
theorem g24_certified_J_bound {J sup_x : ℝ}
    (hdual : 2 * J ≤ gStar lamW34 + sup_x)
    (hsup : sup_x ≤ supXW34UB) :
    J ≤ JW34UB ∧ J < feeW34 := by
  have hg : gStar lamW34 ≤ gStarW34UB := gStar_w34_ub
  unfold gStarW34UB supXW34UB JW34UB feeW34 at *
  constructor <;> linarith

/-- Complete dual-step theorem connecting `(G, D, r_v, sup_x)` directly to `J ≤ 0.19308511 < 0.20`. -/
theorem g24_end_to_end_bound {J G D r_v sup_x kappa m : ℝ}
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hcs1 : G ^ 2 ≤ (1 - r_v) * (1 - D))
    (hcs2 : G ^ 2 ≤ r_v * D)
    (hJ : 2 * J ≤ G - kappa * m)
    (hestimator : lamW34 * D - kappa * m ≤ sup_x)
    (hsup : sup_x ≤ supXW34UB) :
    J ≤ JW34UB ∧ J < feeW34 := by
  have hG : G ≤ Real.sqrt (D * (1 - D)) := variance_mmse_dual hD0 hD1 hcs1 hcs2
  have hleg : Real.sqrt (D * (1 - D)) - lamW34 * D ≤ gStar lamW34 :=
    legendre_upper_bound (by unfold lamW34; norm_num) hD0
  have hdual : 2 * J ≤ gStar lamW34 + sup_x := by linarith
  exact g24_certified_J_bound hdual hsup

/-- Certified comparison vs Wave 29 optimal (`0.19625020`), Wave 30 certified (`0.19651042`),
entry margin (`+0.00691489`), and certified gap shrink (`0.03828630` vs `0.04172642`). -/
theorem g24_gap_improvements :
    JW34UB < JW29Opt ∧
    JW34UB < JW30Cert ∧
    feeW34 - JW34UB = 691489 / 100000000 ∧
    JW29Opt - JW34UB = 316509 / 100000000 ∧
    JW30Cert - JW34UB = 342531 / 100000000 ∧
    (JW34UB - JPrimalW34) < (JW30Cert - 154784 / 1000000) := by
  unfold JW34UB JW29Opt JW30Cert feeW34 JPrimalW34
  norm_num

/-! ## Section 4: Semantic Witnesses -/

/-- Witness 1: At `b = 1`, `D = 1/2`, `G = 1/2`, `r_v = 1/2` achieve exact equality
in both (CS-1), (CS-2), and `G = √(D(1 - D))`. -/
theorem witness_gaussian_b1 :
    let D : ℝ := 1 / 2
    let G : ℝ := 1 / 2
    G ^ 2 = D * (1 - D) ∧ G = Real.sqrt (D * (1 - D)) := by
  dsimp only
  constructor
  · norm_num
  · rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact (Real.sqrt_sq (by norm_num)).symm

/-- Witness 2: At `λ = 0`, `g*(0) = 1/2` and `D*(0) = 1/2`. -/
theorem witness_gStar_zero : gStar 0 = 1 / 2 ∧ DStar 0 = 1 / 2 := by
  unfold gStar DStar
  norm_num

/-- Witness 3: Concrete admissible tuple `(D*, 1 - D*, √(D*(1 - D*)))` achieving
`J ≤ 0.19308511 < 0.20` via the full end-to-end dual theorem. -/
theorem witness_w34_certified :
    let D : ℝ := DStar lamW34
    let r_v : ℝ := 1 - D
    let G : ℝ := Real.sqrt (D * (1 - D))
    let sup_x : ℝ := supXW34UB
    let J : ℝ := (gStar lamW34 + sup_x) / 2
    G ^ 2 = (1 - r_v) * (1 - D) ∧ G ^ 2 = r_v * D ∧ J ≤ JW34UB ∧ J < feeW34 := by
  dsimp only
  have hD := DStar_mem_Ioo (show 0 < lamW34 by unfold lamW34; norm_num)
  have hnn : 0 ≤ DStar lamW34 * (1 - DStar lamW34) := by nlinarith [hD.1, hD.2]
  have hsq : (Real.sqrt (DStar lamW34 * (1 - DStar lamW34))) ^ 2 =
      DStar lamW34 * (1 - DStar lamW34) := Real.sq_sqrt hnn
  have hJ := g24_certified_J_bound (sup_x := supXW34UB) (J := (gStar lamW34 + supXW34UB) / 2)
    (by linarith) le_rfl
  refine ⟨?_, ?_, hJ.1, hJ.2⟩
  · rw [hsq]; ring
  · rw [hsq]; ring

/-- Witness 4: 3-point MMSE-only structural barrier (`D = 0.319963`, `m = 0.272736`,
`κ = √(0.1)`) satisfies `(√(D(1-D)) - κ m) / 2 > 0.1901`. -/
theorem witness_mmse_barrier_gt_01901 :
    let D : ℝ := 319963 / 1000000
    let m : ℝ := 272736 / 1000000
    let kappa : ℝ := Real.sqrt (1 / 10)
    (Real.sqrt (D * (1 - D)) - kappa * m) / 2 > 1901 / 10000 := by
  dsimp only
  have h1 : (46646 / 100000 : ℝ) < Real.sqrt (319963 / 1000000 * (1 - 319963 / 1000000)) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have h2 : Real.sqrt (1 / 10 : ℝ) < 31623 / 100000 := by
    apply Real.sqrt_lt' (by norm_num) |>.mpr
    norm_num
  nlinarith

end G24LegendreCore

#print axioms G24LegendreCore.variance_mmse_dual_sq
#print axioms G24LegendreCore.variance_mmse_dual
#print axioms G24LegendreCore.variance_mmse_dual_hilbert
#print axioms G24LegendreCore.dual_cs_max_min
#print axioms G24LegendreCore.gaussian_strategy_tight
#print axioms G24LegendreCore.legendre_square_identity
#print axioms G24LegendreCore.legendre_upper_bound
#print axioms G24LegendreCore.legendre_attained
#print axioms G24LegendreCore.legendre_isGreatest_half
#print axioms G24LegendreCore.legendre_isGreatest_unit
#print axioms G24LegendreCore.gStar_strictAnti
#print axioms G24LegendreCore.gStar_w34_ub
#print axioms G24LegendreCore.g24_certified_J_bound
#print axioms G24LegendreCore.g24_end_to_end_bound
#print axioms G24LegendreCore.g24_gap_improvements
#print axioms G24LegendreCore.witness_gaussian_b1
#print axioms G24LegendreCore.witness_gStar_zero
#print axioms G24LegendreCore.witness_w34_certified
#print axioms G24LegendreCore.witness_mmse_barrier_gt_01901
