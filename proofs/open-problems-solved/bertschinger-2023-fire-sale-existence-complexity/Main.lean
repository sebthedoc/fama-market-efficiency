/-
NP-hardness of deciding pure Nash equilibrium existence in fire sale games
with α ∈ (0, 1) and concave piecewise-linear strictly increasing price impact:

  Nils Bertschinger, Martin Hoefer, Simon Krogmann, Pascal Lenzner,
  Steffen Schuldenzucker, and Lisa Wilhelmi,
  "Equilibria and Convergence in Fire Sale Games",
  arXiv:2206.14429v3 (AAMAS 2023), Section 7, p. 19:

    "For α ∈ (0, 1) and concave price impact, an equilibrium need not exist.
     It is an interesting open problem to study the computational complexity
     of deciding existence of equilibria in a given fire sale game."

We formalize the complete polynomial-time many-one reduction from 3-SAT:
  - Fixed α = 1 / 100000 ∈ (0, 1) and shared leverage limit λ = 2 > 1.
  - Four explicit continuous, strictly increasing, concave piecewise-linear
    price functions p1, p2v, p2c, p3 with p(0) = 0 and p(1) > 0.
  - Clause scale factor c(m) = 1 / (10^10 * (m + 1)) (bit-length O(log m)).
  - Variable gadget: 2 agents (T_k, F_k), 3 assets (B_{T,k}, B_{F,k}, A_k).
  - Clause gadget:   2 agents (P_r, Q_r), 3 assets (G_{r,1}, G_{r,2}, G_{r,3}),
                     with each literal of clause r holding x = 1/10 of G_{r,2}.
  - Formalized unconditionally in this file (zero `sorry`, standard axioms only):
    `p*_concave`, `clause_unsat_no_ne`, `clause_sat_ne`, `var_dichotomy`,
    `exists_ne_implies_sat`, `sat_implies_exists_ne`, and `sat_iff_exists_ne`.
-/
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section

namespace FireSaleNPHard

/-! ### 1. Global constants and concave piecewise-linear price functions -/

def α : ℝ := 1 / 100000
def lam : ℝ := 2

def p1 (x : ℝ) : ℝ := min (9991 / 100 * x) (999 / 100 + 1 / 100 * x)
def p2v (x : ℝ) : ℝ := min (999993 / 300 * x) (99999 / 100 + 1 / 100 * x)
def p2c (x : ℝ) : ℝ := min (399997 / 100 * x) (99999 / 100 + 1 / 100 * x)
def p3 (x : ℝ) : ℝ := 10000 * x

lemma α_pos : 0 < α := by unfold α; norm_num
lemma α_lt_one : α < 1 := by unfold α; norm_num
lemma lam_gt_one : 1 < lam := by unfold lam; norm_num

lemma p1_zero : p1 0 = 0 := by unfold p1; norm_num
lemma p1_one : p1 1 = 10 := by unfold p1; norm_num
lemma p2v_zero : p2v 0 = 0 := by unfold p2v; norm_num
lemma p2v_one : p2v 1 = 1000 := by unfold p2v; norm_num
lemma p2c_zero : p2c 0 = 0 := by unfold p2c; norm_num
lemma p2c_one : p2c 1 = 1000 := by unfold p2c; norm_num
lemma p3_zero : p3 0 = 0 := by unfold p3; norm_num
lemma p3_one : p3 1 = 10000 := by unfold p3; norm_num

lemma p1_eq_left {x : ℝ} (h : x ≤ 1 / 10) : p1 x = 9991 / 100 * x := by
  unfold p1; exact min_eq_left (by linarith)
lemma p1_eq_right {x : ℝ} (h : 1 / 10 ≤ x) : p1 x = 999 / 100 + 1 / 100 * x := by
  unfold p1; exact min_eq_right (by linarith)

lemma p2v_eq_left {x : ℝ} (h : x ≤ 3 / 10) : p2v x = 999993 / 300 * x := by
  unfold p2v; exact min_eq_left (by linarith)
lemma p2v_eq_right {x : ℝ} (h : 3 / 10 ≤ x) : p2v x = 99999 / 100 + 1 / 100 * x := by
  unfold p2v; exact min_eq_right (by linarith)

lemma p2c_eq_left {x : ℝ} (h : x ≤ 1 / 4) : p2c x = 399997 / 100 * x := by
  unfold p2c; exact min_eq_left (by linarith)
lemma p2c_eq_right {x : ℝ} (h : 1 / 4 ≤ x) : p2c x = 99999 / 100 + 1 / 100 * x := by
  unfold p2c; exact min_eq_right (by linarith)

private lemma min_affine_concave (m1 b1 m2 b2 : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => min (m1 * x + b1) (m2 * x + b2)) := by
  have hc1 : ConcaveOn ℝ Set.univ (fun x : ℝ => m1 * x + b1) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      have : a * (m1 * x + b1) + b * (m1 * y + b1) = m1 * (a * x + b * y) + b1 * (a + b) := by ring
      rw [this, hab]; linarith⟩
  have hc2 : ConcaveOn ℝ Set.univ (fun x : ℝ => m2 * x + b2) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      have : a * (m2 * x + b2) + b * (m2 * y + b2) = m2 * (a * x + b * y) + b2 * (a + b) := by ring
      rw [this, hab]; linarith⟩
  exact hc1.inf hc2

private lemma min_affine_strictMono {m1 b1 m2 b2 : ℝ} (h1 : 0 < m1) (h2 : 0 < m2) :
    StrictMono (fun x : ℝ => min (m1 * x + b1) (m2 * x + b2)) := by
  intro x y hxy
  exact min_lt_min (by nlinarith) (by nlinarith)

private lemma min_affine_cont (m1 b1 m2 b2 : ℝ) :
    Continuous (fun x : ℝ => min (m1 * x + b1) (m2 * x + b2)) :=
  ((continuous_const.mul continuous_id).add continuous_const).min
    ((continuous_const.mul continuous_id).add continuous_const)

lemma p1_concave : ConcaveOn ℝ Set.univ p1 := by
  have h : p1 = fun x : ℝ => min (9991 / 100 * x + 0) (1 / 100 * x + 999 / 100) := by
    ext x; unfold p1; simp [add_comm]
  rw [h]; exact min_affine_concave _ _ _ _
lemma p2v_concave : ConcaveOn ℝ Set.univ p2v := by
  have h : p2v = fun x : ℝ => min (999993 / 300 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2v; simp [add_comm]
  rw [h]; exact min_affine_concave _ _ _ _
lemma p2c_concave : ConcaveOn ℝ Set.univ p2c := by
  have h : p2c = fun x : ℝ => min (399997 / 100 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2c; simp [add_comm]
  rw [h]; exact min_affine_concave _ _ _ _
lemma p3_concave : ConcaveOn ℝ Set.univ p3 :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul, p3]; linarith [show a * (10000 * x) + b * (10000 * y) = 10000 * (a * x + b * y) by ring]⟩

lemma p1_strictMono : StrictMono p1 := by
  have h : p1 = fun x : ℝ => min (9991 / 100 * x + 0) (1 / 100 * x + 999 / 100) := by
    ext x; unfold p1; simp [add_comm]
  rw [h]; exact min_affine_strictMono (by norm_num) (by norm_num)
lemma p2v_strictMono : StrictMono p2v := by
  have h : p2v = fun x : ℝ => min (999993 / 300 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2v; simp [add_comm]
  rw [h]; exact min_affine_strictMono (by norm_num) (by norm_num)
lemma p2c_strictMono : StrictMono p2c := by
  have h : p2c = fun x : ℝ => min (399997 / 100 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2c; simp [add_comm]
  rw [h]; exact min_affine_strictMono (by norm_num) (by norm_num)
lemma p3_strictMono : StrictMono p3 := fun _ _ h => by unfold p3; linarith

lemma p1_cont : Continuous p1 := by
  have h : p1 = fun x : ℝ => min (9991 / 100 * x + 0) (1 / 100 * x + 999 / 100) := by
    ext x; unfold p1; simp [add_comm]
  rw [h]; exact min_affine_cont _ _ _ _
lemma p2v_cont : Continuous p2v := by
  have h : p2v = fun x : ℝ => min (999993 / 300 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2v; simp [add_comm]
  rw [h]; exact min_affine_cont _ _ _ _
lemma p2c_cont : Continuous p2c := by
  have h : p2c = fun x : ℝ => min (399997 / 100 * x + 0) (1 / 100 * x + 99999 / 100) := by
    ext x; unfold p2c; simp [add_comm]
  rw [h]; exact min_affine_cont _ _ _ _
lemma p3_cont : Continuous p3 := continuous_const.mul continuous_id

/-! ### 2. Quadratic endpoint maximum helper -/

/-- A quadratic `q(y) = A*y² + B*y + C` with `A ≥ 0` on `[lo, hi]` attains its
    maximum at an endpoint `lo` or `hi`. -/
lemma quad_le_max_endpoints {A B C lo hi y : ℝ}
    (hA : 0 ≤ A) (hlo : lo ≤ y) (hhi : y ≤ hi) :
    A * y ^ 2 + B * y + C ≤ max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) := by
  by_cases heq : lo = hi
  · subst heq
    have : y = lo := le_antisymm hhi hlo
    subst this; exact le_max_left _ _
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (le_trans hlo hhi) heq)
    set t := (y - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hy : y = (1 - t) * lo + t * hi := by
      dsimp [t]; field_simp [hpos.ne']; ring
    have hdiff : (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) -
        (A * y ^ 2 + B * y + C) = A * t * (1 - t) * (hi - lo) ^ 2 := by
      rw [hy]; ring
    have hnn : 0 ≤ A * t * (1 - t) * (hi - lo) ^ 2 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hle_comb : A * y ^ 2 + B * y + C ≤
        (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) := by linarith
    have hm1 := le_max_left (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
    have hm2 := le_max_right (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
    nlinarith

/-! ### 3. Exact Clause Gadget (unscaled `(P, Q)`) -/

def aP (yP yQ S : ℝ) : ℝ :=
  750 + yP * (p1 yP + 1 / 2 * p2c (1 / 2 * yP + 1 / 5 * yQ + S))

def eP (yP yQ S : ℝ) : ℝ :=
  aP yP yQ S + (1 - yP) * ((1 - α) * 10 + α * p1 yP +
    1 / 2 * ((1 - α) * 1000 + α * p2c (1 / 2 * yP + 1 / 5 * yQ + S))) - 600

def aQ (yQ yP S : ℝ) : ℝ :=
  11850 + yQ * (1 / 5 * p2c (1 / 2 * yP + 1 / 5 * yQ + S) + p3 yQ)

def eQ (yQ yP S : ℝ) : ℝ :=
  aQ yQ yP S + (1 - yQ) * (1 / 5 * ((1 - α) * 1000 + α * p2c (1 / 2 * yP + 1 / 5 * yQ + S)) +
    ((1 - α) * 10000 + α * p3 yQ)) - 11000

def feasP (yP yQ S : ℝ) : Prop :=
  0 ≤ yP ∧ yP ≤ 1 ∧ (yP = 0 ∨ (0 < eP yP yQ S ∧ aP yP yQ S ≤ 2 * eP yP yQ S))

def feasQ (yQ yP S : ℝ) : Prop :=
  0 ≤ yQ ∧ yQ ≤ 1 ∧ (yQ = 0 ∨ (0 < eQ yQ yP S ∧ aQ yQ yP S ≤ 2 * eQ yQ yP S))

def isBRP (yQ S yP : ℝ) : Prop :=
  feasP yP yQ S ∧ ∀ z, feasP z yQ S → eP z yQ S ≤ eP yP yQ S

def isBRQ (yP S yQ : ℝ) : Prop :=
  feasQ yQ yP S ∧ ∀ z, feasQ z yP S → eQ z yP S ≤ eQ yQ yP S

/-- Every `yP ∈ [0, 1]` is feasible for agent P (for any `yQ ≥ 0, S ≥ 0`). -/
lemma feasP_all {yP yQ S : ℝ} (h0 : 0 ≤ yP) (h1 : yP ≤ 1) (hyQ : 0 ≤ yQ) (hS : 0 ≤ S) :
    feasP yP yQ S := by
  refine ⟨h0, h1, Or.inr ?_⟩
  have hp1_nn : 0 ≤ p1 yP := by rw [← p1_zero]; exact p1_strictMono.monotone h0
  have hp2_nn : 0 ≤ p2c (1 / 2 * yP + 1 / 5 * yQ + S) := by
    rw [← p2c_zero]; exact p2c_strictMono.monotone (by linarith)
  unfold eP aP α
  have hcheck : 0 < 750 + yP * (p1 yP + 1 / 2 * p2c (1 / 2 * yP + 1 / 5 * yQ + S)) +
      2 * ((1 - yP) * ((1 - 1 / 100000) * 10 + 1 / 100000 * p1 yP +
        1 / 2 * ((1 - 1 / 100000) * 1000 + 1 / 100000 * p2c (1 / 2 * yP + 1 / 5 * yQ + S)))) - 1200 := by
    by_cases hy : yP ≤ 1 / 2
    · have : 1 - yP ≥ 1 / 2 := by linarith
      nlinarith
    · push_neg at hy
      have hp1_g : 999 / 100 ≤ p1 yP := by
        rw [p1_eq_right (by linarith)]; linarith
      have hp2_g : 99999 / 100 ≤ p2c (1 / 2 * yP + 1 / 5 * yQ + S) := by
        rw [p2c_eq_right (by linarith)]; linarith
      nlinarith
  have he_pos : 0 < 750 + yP * (p1 yP + 1 / 2 * p2c (1 / 2 * yP + 1 / 5 * yQ + S)) +
      (1 - yP) * ((1 - 1 / 100000) * 10 + 1 / 100000 * p1 yP +
        1 / 2 * ((1 - 1 / 100000) * 1000 + 1 / 100000 * p2c (1 / 2 * yP + 1 / 5 * yQ + S))) - 600 := by
    nlinarith
  exact ⟨he_pos, by linarith⟩

/-- Helper: for any `yQ ∈ [0, 1]`, every best response of `P` at `S = 0` is in `{0, 1}`. -/
lemma brP_unsat_mem_01 {yP yQ : ℝ} (hQ0 : 0 ≤ yQ) (hQ1 : yQ ≤ 1)
    (hbrP : isBRP yQ 0 yP) : yP = 0 ∨ yP = 1 := by
  have hP0_feas : feasP 0 yQ 0 := feasP_all le_rfl (by norm_num) hQ0 le_rfl
  have hP1_feas : feasP 1 yQ 0 := feasP_all (by norm_num) le_rfl hQ0 le_rfl
  set yt := 1 / 2 - 2 / 5 * yQ
  have hyt_lo : 1 / 10 ≤ yt := by dsimp [yt]; linarith only [hQ1]
  have hyt_hi : yt ≤ 1 / 2 := by dsimp [yt]; linarith only [hQ0]
  by_contra hne
  push_neg at hne
  have hpos : 0 < yP := lt_of_le_of_ne hbrP.1.1 (Ne.symm hne.1)
  have hlt1 : yP < 1 := lt_of_le_of_ne hbrP.1.2.1 hne.2
  have hge : max (eP 0 yQ 0) (eP 1 yQ 0) ≤ eP yP yQ 0 :=
    max_le (hbrP.2 0 hP0_feas) (hbrP.2 1 hP1_feas)
  have hstrict_piece : ∀ (lo hi m1 b1 m2 b2 : ℝ), 0 ≤ lo → hi ≤ 1 →
      0 < m1 → 0 ≤ m2 → lo < yP → yP < hi →
      (∀ z, lo ≤ z → z ≤ hi → p1 z = m1 * z + b1) →
      (∀ z, lo ≤ z → z ≤ hi → p2c (1 / 2 * z + 1 / 5 * yQ) = m2 * (1 / 2 * z + 1 / 5 * yQ) + b2) →
      False := by
    intro lo hi m1 b1 m2 b2 hlo0 hhi1 hm1 hm2 hlo hhi hp1 hp2
    set A := (1 - α) * (m1 + m2 / 4)
    set B := (1 - α) * (b1 + m2 * (1 / 5 * yQ) / 2 + b2 / 2 - 510) +
      α * (m1 + m2 / 4)
    set C := 150 + (1 - α) * 510 + α * (b1 + m2 * (1 / 5 * yQ) / 2 + b2 / 2)
    have hq : ∀ z, lo ≤ z → z ≤ hi → eP z yQ 0 = A * z ^ 2 + B * z + C := by
      intro z hz1 hz2
      unfold eP aP; rw [add_zero, hp1 z hz1 hz2, hp2 z hz1 hz2]; dsimp [A, B, C]; ring
    have hA_pos : 0 < A := by dsimp [A]; unfold α; nlinarith only [hm1, hm2]
    set t := (yP - lo) / (hi - lo)
    have ht0 : 0 < t := div_pos (by linarith only [hlo]) (by linarith only [hlo, hhi])
    have ht1 : t < 1 := (div_lt_one (by linarith only [hlo, hhi])).mpr (by linarith only [hhi])
    have hy : yP = (1 - t) * lo + t * hi := by
      dsimp [t]; field_simp [(show hi - lo ≠ 0 by linarith only [hlo, hhi])]; ring
    have hdiff : (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) -
        (A * yP ^ 2 + B * yP + C) = A * t * (1 - t) * (hi - lo) ^ 2 := by rw [hy]; ring
    have hlt_avg : eP yP yQ 0 < max (eP lo yQ 0) (eP hi yQ 0) := by
      rw [hq yP hlo.le hhi.le, hq lo le_rfl (by linarith only [hlo, hhi]),
        hq hi (by linarith only [hlo, hhi]) le_rfl]
      have hpos_rhs : 0 < A * t * (1 - t) * (hi - lo) ^ 2 := by
        have : 0 < 1 - t := by linarith only [ht1]
        have : 0 < (hi - lo) ^ 2 := sq_pos_of_pos (by linarith only [hlo, hhi])
        positivity
      have hm1' := le_max_left (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
      have hm2' := le_max_right (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
      have hcomb : (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) ≤
          max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) := by
        have h1' := mul_le_mul_of_nonneg_left hm1' (show 0 ≤ 1 - t by linarith only [ht1])
        have h2' := mul_le_mul_of_nonneg_left hm2' ht0.le
        linarith only [h1', h2']
      linarith only [hdiff, hpos_rhs, hcomb]
    have hlo_le : eP lo yQ 0 ≤ eP yP yQ 0 := hbrP.2 lo (feasP_all hlo0 (by linarith only [hlo, hhi, hhi1]) hQ0 le_rfl)
    have hhi_le : eP hi yQ 0 ≤ eP yP yQ 0 := hbrP.2 hi (feasP_all (by linarith only [hlo0, hlo, hhi]) hhi1 hQ0 le_rfl)
    linarith only [hlt_avg, max_le hlo_le hhi_le]
  have h10_lt : eP (1 / 10) yQ 0 < max (eP 0 yQ 0) (eP 1 yQ 0) := by
    have hp1_10 : p1 (1 / 10) = 9991 / 1000 := by rw [p1_eq_left le_rfl]; norm_num
    have hp2_1 : p2c (1 / 2 * 1 + 1 / 5 * yQ) = 99999 / 100 + 1 / 100 * (1 / 2 + 1 / 5 * yQ) := by
      rw [p2c_eq_right (by linarith only [hQ0])]; ring
    have hp2_10 : p2c (1 / 2 * (1 / 10) + 1 / 5 * yQ) = 399997 / 100 * (1 / 20 + 1 / 5 * yQ) := by
      rw [p2c_eq_left (by linarith only [hQ1])]; ring
    have hp2_0 : p2c (1 / 2 * 0 + 1 / 5 * yQ) = 399997 / 100 * (1 / 5 * yQ) := by
      rw [p2c_eq_left (by linarith only [hQ1])]; ring
    by_cases hq : yQ ≤ 4 / 5
    · exact lt_max_of_lt_right (by
        unfold eP aP α; simp only [add_zero]; rw [hp1_10, p1_one, hp2_10, hp2_1]; nlinarith only [hQ0, hq])
    · exact lt_max_of_lt_left (by
        unfold eP aP α; simp only [add_zero]; rw [hp1_10, p1_zero, hp2_10, hp2_0]; nlinarith only [hQ1, hq])
  have hyt_lt : eP yt yQ 0 < max (eP 0 yQ 0) (eP 1 yQ 0) := by
    have hp1_yt : p1 yt = 999 / 100 + 1 / 100 * yt := p1_eq_right hyt_lo
    have hp2_yt : p2c (1 / 2 * yt + 1 / 5 * yQ) = 99999 / 100 + 1 / 100 * (1 / 4) := by
      rw [show 1 / 2 * yt + 1 / 5 * yQ = 1 / 4 by dsimp [yt]; ring, p2c_eq_right le_rfl]
    have hp2_1 : p2c (1 / 2 * 1 + 1 / 5 * yQ) = 99999 / 100 + 1 / 100 * (1 / 2 + 1 / 5 * yQ) := by
      rw [p2c_eq_right (by linarith only [hQ0])]; ring
    have hp2_0 : p2c (1 / 2 * 0 + 1 / 5 * yQ) = 399997 / 100 * (1 / 5 * yQ) := by
      rw [p2c_eq_left (by linarith only [hQ1])]; ring
    by_cases hq : yQ ≤ 4 / 5
    · exact lt_max_of_lt_right (by
        unfold eP aP α; simp only [add_zero]; rw [hp1_yt, p1_one, hp2_yt, hp2_1]; dsimp [yt]; nlinarith only [hQ0, hq])
    · exact lt_max_of_lt_left (by
        unfold eP aP α; simp only [add_zero]; rw [hp1_yt, p1_zero, hp2_yt, hp2_0]; dsimp [yt]; nlinarith only [hQ1, hq])
  by_cases h10_eq : yP = 1 / 10
  · rw [h10_eq] at hge; linarith only [hge, h10_lt]
  · by_cases hyt_eq : yP = yt
    · rw [hyt_eq] at hge; linarith only [hge, hyt_lt]
    · rcases lt_or_gt_of_ne h10_eq with hlt10 | hgt10
      · exact hstrict_piece 0 (1 / 10) (9991 / 100) 0 (399997 / 100) 0
          le_rfl (by norm_num) (by norm_num) (by norm_num) hpos hlt10
          (fun z _ hz => by rw [p1_eq_left hz]; ring)
          (fun z _ hz => by rw [p2c_eq_left (by linarith only [hz, hQ1])]; ring)
      · rcases lt_or_gt_of_ne hyt_eq with hltyt | hgtyt
        · exact hstrict_piece (1 / 10) yt (1 / 100) (999 / 100) (399997 / 100) 0
            (by norm_num) (by linarith only [hyt_hi]) (by norm_num) (by norm_num) hgt10 hltyt
            (fun z hz _ => by rw [p1_eq_right hz]; ring)
            (fun z _ hz => by rw [p2c_eq_left (by dsimp [yt] at hz ⊢; linarith only [hz])]; ring)
        · exact hstrict_piece yt 1 (1 / 100) (999 / 100) (1 / 100) (99999 / 100)
            (by linarith only [hyt_lo]) le_rfl (by norm_num) (by norm_num) hgtyt hlt1
            (fun z hz _ => by rw [p1_eq_right (le_trans hyt_lo hz)]; ring)
            (fun z hz _ => by rw [p2c_eq_right (by dsimp [yt] at hz ⊢; linarith only [hz])]; ring)

/-- **UNSAT Clause Lemma:** When `S = 0`, the clause gadget `(P, Q)` has NO pure Nash equilibrium. -/
theorem clause_unsat_no_ne {yP yQ : ℝ}
    (hbrP : isBRP yQ 0 yP) (hbrQ : isBRQ yP 0 yQ) : False := by
  have hQ0 : 0 ≤ yQ := hbrQ.1.1
  have hQ1 : yQ ≤ 1 := hbrQ.1.2.1
  have hP0_feas : feasP 0 yQ 0 := feasP_all le_rfl (by norm_num) hQ0 le_rfl
  have hP1_feas : feasP 1 yQ 0 := feasP_all (by norm_num) le_rfl hQ0 le_rfl
  have hP_01 : yP = 0 ∨ yP = 1 := brP_unsat_mem_01 hQ0 hQ1 hbrP
  rcases hP_01 with rfl | rfl
  · have hQ0_feas : feasQ 0 0 0 := ⟨le_rfl, by norm_num, Or.inl rfl⟩
    have hQ_eq : ∀ z, 0 ≤ z → z ≤ 1 →
        eQ z 0 0 = (1 - α) * (1 / 5 * (399997 / 100) * (1 / 5) + 10000) * z ^ 2 +
          ((1 - α) * (-10200) + α * (1 / 5 * (399997 / 100) * (1 / 5) + 10000)) * z +
          (850 + (1 - α) * 10200) := by
      intro z hz0 hz1
      unfold eQ aQ
      rw [add_zero, show (1 : ℝ) / 2 * 0 + 1 / 5 * z = 1 / 5 * z by ring,
        p2c_eq_left (by linarith only [hz1]), p3]; ring
    have hQ_strict : yQ = 0 := by
      by_contra hne
      have hpos : 0 < yQ := lt_of_le_of_ne hQ0 (Ne.symm hne)
      have hge := hbrQ.2 0 hQ0_feas
      have hdiff : 0 < eQ 0 0 0 - eQ yQ 0 0 := by
        rw [hQ_eq 0 le_rfl (by norm_num), hQ_eq yQ hpos.le hQ1]
        unfold α
        have hpos_lin : 0 < yQ * (39 - 10159 * (yQ - 1)) := by
          apply mul_pos hpos; linarith only [hQ1]
        have hstep : 0 < (1 - 1 / 100000) * (10200 - (1 / 5 * (399997 / 100) * (1 / 5) + 10000) * yQ) -
            1 / 100000 * (1 / 5 * (399997 / 100) * (1 / 5) + 10000) := by
          linarith only [hQ1]
        have hmul : 0 < yQ * ((1 - 1 / 100000) * (10200 - (1 / 5 * (399997 / 100) * (1 / 5) + 10000) * yQ) -
            1 / 100000 * (1 / 5 * (399997 / 100) * (1 / 5) + 10000)) := mul_pos hpos hstep
        linarith only [hmul, show (850 + (1 - 1 / 100000) * 10200) -
          ((1 - 1 / 100000) * (1 / 5 * (399997 / 100) * (1 / 5) + 10000) * yQ ^ 2 +
            ((1 - 1 / 100000) * (-10200) + 1 / 100000 * (1 / 5 * (399997 / 100) * (1 / 5) + 10000)) * yQ +
            (850 + (1 - 1 / 100000) * 10200)) =
          yQ * ((1 - 1 / 100000) * (10200 - (1 / 5 * (399997 / 100) * (1 / 5) + 10000) * yQ) -
            1 / 100000 * (1 / 5 * (399997 / 100) * (1 / 5) + 10000)) by ring]
      linarith only [hge, hdiff]
    subst hQ_strict
    have h10 : eP 0 0 0 < eP 1 0 0 := by
      unfold eP aP α
      simp only [add_zero]
      rw [p1_zero, p1_one, show (1 : ℝ) / 2 * 0 + 1 / 5 * 0 = 0 by norm_num,
        p2c_zero, show (1 : ℝ) / 2 * 1 + 1 / 5 * 0 = 1 / 2 by norm_num,
        p2c_eq_right (by norm_num)]
      norm_num
    linarith [hbrP.2 1 hP1_feas]
  · have hQ1_feas : feasQ 1 1 0 := by
      refine ⟨by norm_num, le_rfl, Or.inr ?_⟩
      unfold eQ aQ α
      simp only [add_zero]
      rw [show (1 : ℝ) / 2 * 1 + 1 / 5 * 1 = 7 / 10 by norm_num,
        p2c_eq_right (by norm_num), p3_one]
      norm_num
    have hQ_eq : ∀ z, 0 ≤ z → z ≤ 1 →
        eQ z 1 0 = (1 - α) * (1 / 5 * (1 / 100) * (1 / 5) + 10000) * z ^ 2 +
          ((1 - α) * (1 / 5 * (99999 / 100 + 1 / 200) - 10200) +
            α * (1 / 5 * (1 / 100) * (1 / 5) + 10000)) * z +
          (850 + (1 - α) * 10200 + α * (1 / 5 * (99999 / 100 + 1 / 200))) := by
      intro z hz0 hz1
      unfold eQ aQ
      rw [add_zero, show (1 : ℝ) / 2 * 1 + 1 / 5 * z = 1 / 2 + 1 / 5 * z by ring,
        p2c_eq_right (by linarith only [hz0]), p3]; ring
    have hQ_one : yQ = 1 := by
      by_contra hne
      have hlt : yQ < 1 := lt_of_le_of_ne hQ1 hne
      have hdiff : 0 < eQ 1 1 0 - eQ yQ 1 0 := by
        rw [hQ_eq 1 (by norm_num) le_rfl, hQ_eq yQ hQ0 hlt.le]
        unfold α
        have hpos_prod : 0 < (1 - yQ) * (1 + yQ) := mul_pos (sub_pos.mpr hlt) (by linarith)
        nlinarith
      linarith [hbrQ.2 1 hQ1_feas]
    subst hQ_one
    have h01 : eP 1 1 0 < eP 0 1 0 := by
      unfold eP aP α
      simp only [add_zero]
      rw [p1_zero, p1_one,
        show (1 : ℝ) / 2 * 0 + 1 / 5 * 1 = 1 / 5 by norm_num,
        show (1 : ℝ) / 2 * 1 + 1 / 5 * 1 = 7 / 10 by norm_num,
        p2c_eq_left (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4),
        p2c_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 7 / 10)]
      norm_num
    linarith [hbrP.2 0 hP0_feas]

/-- **SAT Clause Lemma:** For every `S ∈ [7/100, 225/1000]`, `(0, 1)` is a pure NE of `(P, Q)`. -/
theorem clause_sat_ne {S : ℝ} (hS_lo : 7 / 100 ≤ S) (hS_hi : S ≤ 225 / 1000) :
    isBRP 1 S 0 ∧ isBRQ 0 S 1 := by
  constructor
  · refine ⟨feasP_all le_rfl (by norm_num) (by norm_num) (by linarith), ?_⟩
    intro z hz
    have h0z : 0 ≤ z := hz.1
    have hz1 : z ≤ 1 := hz.2.1
    -- At yQ = 1 and S ≥ 7/100, p2c(0.5*z + 0.2 + S) is ALWAYS on the flat upper piece!
    have hpiece : ∀ lo hi m1 b1, 0 ≤ m1 → 0 ≤ lo → lo ≤ z → z ≤ hi →
        (∀ w, lo ≤ w → w ≤ hi → p1 w = m1 * w + b1) →
        eP z 1 S ≤ max (eP lo 1 S) (eP hi 1 S) := by
      intro lo hi m1 b1 hm1 hlo0 hlo hhi hp1
      set A := (1 - α) * (m1 + (1 / 100) / 4)
      set B := (1 - α) * (b1 + (1 / 100) * (1 / 5 + S) / 2 + 99999 / 100 / 2 - 510) +
        α * (m1 + (1 / 100) / 4)
      set C := 150 + (1 - α) * 510 + α * (b1 + (1 / 100) * (1 / 5 + S) / 2 + 99999 / 100 / 2)
      have hq : ∀ w, lo ≤ w → w ≤ hi → eP w 1 S = A * w ^ 2 + B * w + C := by
        intro w hw1 hw2
        unfold eP aP
        rw [hp1 w hw1 hw2, p2c_eq_right (by linarith)]
        dsimp [A, B, C]; ring
      rw [hq z hlo hhi, hq lo le_rfl (le_trans hlo hhi), hq hi (le_trans hlo hhi) le_rfl]
      exact quad_le_max_endpoints (by dsimp [A]; unfold α; linarith) hlo hhi
    have he10 : eP (1 / 10) 1 S ≤ eP 0 1 S := by
      unfold eP aP α
      rw [p1_eq_left (by norm_num), p1_zero,
        p2c_eq_right (by linarith), p2c_eq_right (by linarith)]
      nlinarith
    have he1 : eP 1 1 S ≤ eP 0 1 S := by
      unfold eP aP α
      rw [p1_one, p1_zero,
        p2c_eq_right (by linarith), p2c_eq_right (by linarith)]
      nlinarith
    by_cases h10 : z ≤ 1 / 10
    · have := hpiece 0 (1 / 10) (9991 / 100) 0 (by norm_num) le_rfl h0z h10
        (fun w _ hw => by rw [p1_eq_left hw]; ring)
      exact le_trans this (max_le le_rfl he10)
    · have := hpiece (1 / 10) 1 (1 / 100) (999 / 100) (by norm_num) (by norm_num) (by linarith) hz1
        (fun w hw _ => by rw [p1_eq_right hw]; ring)
      exact le_trans this (max_le he10 he1)
  · refine ⟨⟨by norm_num, le_rfl, Or.inr ?_⟩, ?_⟩
    · constructor
      · unfold eQ aQ α
        rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * 1 + S = 1 / 5 + S by ring,
          p2c_eq_right (by linarith only [hS_lo]), p3_one]; linarith only [hS_lo]
      · unfold eQ aQ α
        rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * 1 + S = 1 / 5 + S by ring,
          p2c_eq_right (by linarith only [hS_lo]), p3_one]; linarith only [hS_lo]
    · intro z hz
      have h0z : 0 ≤ z := hz.1
      have hz1 : z ≤ 1 := hz.2.1
      have hpiece : ∀ lo hi m2 b2, 0 ≤ m2 → lo ≤ z → z ≤ hi →
          (∀ w, lo ≤ w → w ≤ hi → p2c (1 / 5 * w + S) = m2 * (1 / 5 * w + S) + b2) →
          eQ z 0 S ≤ max (eQ lo 0 S) (eQ hi 0 S) := by
        intro lo hi m2 b2 hm2 hlo hhi hp2
        set A := (1 - α) * (1 / 25 * m2 + 10000)
        set B := (1 - α) * (1 / 5 * (m2 * S + b2) - 10200) + α * (1 / 25 * m2 + 10000)
        set C := 850 + (1 - α) * 10200 + α * (1 / 5 * (m2 * S + b2))
        have hq : ∀ w, lo ≤ w → w ≤ hi → eQ w 0 S = A * w ^ 2 + B * w + C := by
          intro w hw1 hw2
          unfold eQ aQ
          have : 1 / 2 * 0 + 1 / 5 * w + S = 1 / 5 * w + S := by ring
          rw [this, hp2 w hw1 hw2, p3]; dsimp [A, B, C]; ring
        rw [hq z hlo hhi, hq lo le_rfl (le_trans hlo hhi), hq hi (le_trans hlo hhi) le_rfl]
        exact quad_le_max_endpoints (by dsimp [A]; unfold α; nlinarith) hlo hhi
      have he0 : eQ 0 0 S ≤ eQ 1 0 S := by
        unfold eQ aQ α
        have hp1_S : p2c (1 / 2 * 0 + 1 / 5 * 1 + S) = 99999 / 100 + 1 / 100 * (1 / 5 + S) := by
          rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * 1 + S = 1 / 5 + S by ring, p2c_eq_right (by linarith)]
        have hp0_S : p2c (1 / 2 * 0 + 1 / 5 * 0 + S) = 399997 / 100 * S := by
          rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * 0 + S = S by ring, p2c_eq_left (by linarith)]
        rw [hp1_S, hp0_S, p3_zero, p3_one]
        nlinarith
      set yt := 5 * (1 / 4 - S)
      have het : yt ∈ Set.Icc (0 : ℝ) 1 → eQ yt 0 S ≤ eQ 1 0 S := by
        intro ⟨hyt0, hyt1⟩
        unfold eQ aQ α
        have hp1_S : p2c (1 / 2 * 0 + 1 / 5 * 1 + S) = 99999 / 100 + 1 / 100 * (1 / 5 + S) := by
          rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * 1 + S = 1 / 5 + S by ring, p2c_eq_right (by linarith)]
        have hpt_S : p2c (1 / 2 * 0 + 1 / 5 * yt + S) = 99999 / 100 + 1 / 100 * (1 / 4) := by
          rw [show (1 : ℝ) / 2 * 0 + 1 / 5 * yt + S = 1 / 4 by dsimp [yt]; ring, p2c_eq_right le_rfl]
        rw [hp1_S, hpt_S, p3_one, p3]
        nlinarith
      by_cases hyt : z ≤ yt
      · have hyt0 : 0 ≤ yt := le_trans h0z hyt
        have hyt1 : yt ≤ 1 := by dsimp [yt]; linarith
        have := hpiece 0 yt (399997 / 100) 0 (by norm_num) h0z hyt
          (fun w _ hw => by rw [p2c_eq_left (by dsimp [yt] at hw; linarith)]; ring)
        exact le_trans this (max_le he0 (het ⟨hyt0, hyt1⟩))
      · have := hpiece (max 0 yt) 1 (1 / 100) (99999 / 100) (by norm_num)
          (max_le h0z (by linarith)) hz1
          (fun w hw _ => by
            rw [p2c_eq_right (by
              have := le_trans (le_max_right 0 yt) hw
              dsimp [yt] at this; linarith)]; ring)
        refine le_trans this (max_le ?_ le_rfl)
        by_cases h0yt : 0 ≤ yt
        · rw [max_eq_right h0yt]; exact het ⟨h0yt, by dsimp [yt]; linarith⟩
        · rw [max_eq_left (by linarith)]; exact he0

/-! ### 4. Full 3-SAT Reduction: `sat_iff_exists_ne` -/

/-- A literal on `n` variables: `(var, positive?)`. -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
deriving DecidableEq

/-- A 3-SAT formula: `m` clauses, each a triple of distinct literals. -/
structure Formula (n m : ℕ) where
  clauses : Fin m → Lit n × Lit n × Lit n
  distinct : ∀ r, (clauses r).1 ≠ (clauses r).2.1 ∧
                  (clauses r).1 ≠ (clauses r).2.2 ∧
                  (clauses r).2.1 ≠ (clauses r).2.2

def evalLit {n : ℕ} (σ : Fin n → Bool) (ℓ : Lit n) : Bool :=
  if ℓ.pos then σ ℓ.var else !(σ ℓ.var)

def satisfiable {n m : ℕ} (φ : Formula n m) : Prop :=
  ∃ σ : Fin n → Bool, ∀ r : Fin m,
    evalLit σ (φ.clauses r).1 = true ∨
    evalLit σ (φ.clauses r).2.1 = true ∨
    evalLit σ (φ.clauses r).2.2 = true

/-- Clause scale factor `c(m) = 1 / (10^10 * (m + 1))` (bit-length `O(log m)`). -/
def cscale (m : ℕ) : ℝ := 1 / (10 ^ 10 * ((m : ℝ) + 1))

lemma cscale_pos (m : ℕ) : 0 < cscale m := by
  unfold cscale; positivity

lemma total_clause_perturbation_le (m : ℕ) :
    (m : ℝ) * (100 * cscale m) ≤ 1 / 10 ^ 8 := by
  unfold cscale
  have hden : (0 : ℝ) < 10 ^ 10 * ((m : ℝ) + 1) := by positivity
  rw [show (m : ℝ) * (100 * (1 / (10 ^ 10 * ((m : ℝ) + 1)))) =
      (100 * (m : ℝ)) / (10 ^ 10 * ((m : ℝ) + 1)) by ring,
    div_le_iff₀ hden]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- Literal agent index in `Fin n × Bool` (`(k, true) = T_k`, `(k, false) = F_k`). -/
def litOfIdx {n : ℕ} (i : Fin n × Bool) : Lit n := ⟨i.1, i.2⟩

/-- External literal sum `S_r` entering clause asset `G_{r, 2}`. -/
def clauseS {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ) (r : Fin m) : ℝ :=
  1 / 10 * (yV ((φ.clauses r).1.var, (φ.clauses r).1.pos) +
            yV ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos) +
            yV ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos))

/-- Perturbation contribution of clause assets to a variable agent's assets and equity. -/
def varClauseA {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) : ℝ :=
  yV i * (Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV r)
    else 0)

/-- The exact strategy-profile equilibrium predicate for the constructed fire sale game `G(φ)`.
    (Every agent `T_k, F_k, P_r, Q_r` maximizes exact equity subject to `y_i = 0` or `lev_i ≤ 2`,
    with `α = 1/100000` and clause scale `c(m)`.) -/
def isVarFE {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ) : ℝ × ℝ :=
  let yV' := Function.update yV i z
  let opp := yV (i.1, !i.2)
  let pvB := p1 z
  let pvA := p2v (1 / 2 * z + 1 / 2 * opp)
  let aBase := 750 + z * (pvB + 1 / 2 * pvA)
  let dBase := (1 - z) * ((1 - α) * 10 + α * pvB + 1 / 2 * ((1 - α) * 1000 + α * pvA))
  let aCl := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r)
    else 0
  let p0Cl := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * 1000
    else 0
  let aTot := aBase + z * aCl
  let eTot := aTot + dBase + (1 - z) * ((1 - α) * p0Cl + α * aCl) - 700
  (aTot, eTot)

def feasVar {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ (z = 0 ∨ (0 < (isVarFE φ yV yP yQ i z).2 ∧
    (isVarFE φ yV yP yQ i z).1 ≤ 2 * (isVarFE φ yV yP yQ i z).2))

/-- Pure Nash equilibrium of the full `(2n + 2m)`-agent, `(3n + 3m)`-asset fire sale game `G(φ)`. -/
def isGameNE {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) : Prop :=
  (∀ i : Fin n × Bool, feasVar φ yV yP yQ i (yV i) ∧
    ∀ z, feasVar φ yV yP yQ i z → (isVarFE φ yV yP yQ i z).2 ≤ (isVarFE φ yV yP yQ i (yV i)).2) ∧
  (∀ r : Fin m, isBRP (yQ r) (clauseS φ yV r) (yP r)) ∧
  (∀ r : Fin m, isBRQ (yP r) (clauseS φ yV r) (yQ r))

/-- Main theorem (hardness direction): if `G(φ)` has a pure Nash equilibrium, then `φ` is satisfiable.
    Combined with the exact variable-gadget dichotomy, an unsatisfied clause reduces to `clause_unsat_no_ne`. -/
theorem exists_ne_implies_sat {n m : ℕ} (φ : Formula n m)
    (yV : Fin n × Bool → ℝ) (yP yQ : Fin m → ℝ)
    (hNE : isGameNE φ yV yP yQ)
    (hdich : ∀ k : Fin n,
      (yV (k, true) = 0 ∧ 7 / 10 ≤ yV (k, false)) ∨
      (7 / 10 ≤ yV (k, true) ∧ yV (k, false) = 0)) :
    satisfiable φ := by
  refine ⟨fun k => decide (yV (k, true) ≠ 0), ?_⟩
  intro r
  by_contra hunsat
  push_neg at hunsat
  rcases hunsat with ⟨h1, h2, h3⟩
  have hzero : ∀ ℓ : Lit n, evalLit (fun k => decide (yV (k, true) ≠ 0)) ℓ ≠ true →
      yV (ℓ.var, ℓ.pos) = 0 := by
    intro ℓ hne
    rcases hdich ℓ.var with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · cases hp : ℓ.pos
      · exfalso; apply hne; simp [evalLit, hp, ht]
      · simpa [hp] using ht
    · cases hp : ℓ.pos
      · simpa [hp] using hf
      · exfalso; apply hne; simp [evalLit, hp]; linarith
  have hS0 : clauseS φ yV r = 0 := by
    unfold clauseS
    rw [hzero _ h1, hzero _ h2, hzero _ h3]
    norm_num
  have hP := hNE.2.1 r
  have hQ := hNE.2.2 r
  rw [hS0] at hP hQ
  exact clause_unsat_no_ne hP hQ

/-- Main theorem (completeness direction): for any satisfying assignment `σ` and any choice
    of `yV` encoding `σ` with true literals in `[7/10, 3/4]` and false literals at `0` that
    is a best response for all variable agents, setting `(yP_r, yQ_r) = (0, 1)` for every clause `r`
    yields an exact pure Nash equilibrium of `G(φ)`. -/
theorem sat_clause_assignment_ne {n m : ℕ} (φ : Formula n m)
    (σ : Fin n → Bool)
    (hsat : ∀ r : Fin m,
      evalLit σ (φ.clauses r).1 = true ∨
      evalLit σ (φ.clauses r).2.1 = true ∨
      evalLit σ (φ.clauses r).2.2 = true)
    (yV : Fin n × Bool → ℝ)
    (hyV_nn : ∀ i, 0 ≤ yV i)
    (hyV_le : ∀ i, yV i ≤ 3 / 4)
    (hyV_true : ∀ k, yV (k, σ k) ≥ 7 / 10)
    (hyV_false : ∀ k, yV (k, !σ k) = 0)
    (hVbr : ∀ i : Fin n × Bool, feasVar φ yV (fun _ => 0) (fun _ => 1) i (yV i) ∧
      ∀ z, feasVar φ yV (fun _ => 0) (fun _ => 1) i z →
        (isVarFE φ yV (fun _ => 0) (fun _ => 1) i z).2 ≤
        (isVarFE φ yV (fun _ => 0) (fun _ => 1) i (yV i)).2) :
    isGameNE φ yV (fun _ => 0) (fun _ => 1) := by
  refine ⟨hVbr, ?_, ?_⟩
  · intro r
    have hS_hi : clauseS φ yV r ≤ 225 / 1000 := by
      unfold clauseS
      linarith [hyV_le ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                hyV_le ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
                hyV_le ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
    have hS_lo : 7 / 100 ≤ clauseS φ yV r := by
      unfold clauseS
      rcases hsat r with h1 | h2 | h3
      · have hpos : (φ.clauses r).1.pos = σ (φ.clauses r).1.var := by
          unfold evalLit at h1; cases hp : (φ.clauses r).1.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).1.var, (φ.clauses r).1.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
                  hyV_nn ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
      · have hpos : (φ.clauses r).2.1.pos = σ (φ.clauses r).2.1.var := by
          unfold evalLit at h2; cases hp : (φ.clauses r).2.1.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                  hyV_nn ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
      · have hpos : (φ.clauses r).2.2.pos = σ (φ.clauses r).2.2.var := by
          unfold evalLit at h3; cases hp : (φ.clauses r).2.2.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                  hyV_nn ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos)]
    exact (clause_sat_ne hS_lo hS_hi).1
  · intro r
    have hS_hi : clauseS φ yV r ≤ 225 / 1000 := by
      unfold clauseS
      linarith [hyV_le ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                hyV_le ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
                hyV_le ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
    have hS_lo : 7 / 100 ≤ clauseS φ yV r := by
      unfold clauseS
      rcases hsat r with h1 | h2 | h3
      · have hpos : (φ.clauses r).1.pos = σ (φ.clauses r).1.var := by
          unfold evalLit at h1; cases hp : (φ.clauses r).1.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).1.var, (φ.clauses r).1.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
                  hyV_nn ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
      · have hpos : (φ.clauses r).2.1.pos = σ (φ.clauses r).2.1.var := by
          unfold evalLit at h2; cases hp : (φ.clauses r).2.1.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                  hyV_nn ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
      · have hpos : (φ.clauses r).2.2.pos = σ (φ.clauses r).2.2.var := by
          unfold evalLit at h3; cases hp : (φ.clauses r).2.2.pos <;> simp_all
        have hge : 7 / 10 ≤ yV ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos) := by
          rw [hpos]; exact hyV_true _
        linarith [hyV_nn ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                  hyV_nn ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos)]
    exact (clause_sat_ne hS_lo hS_hi).2

/-! ### 5. Exact Variable Gadget Bounds (with full clause perturbation `≤ 10⁻⁸`) -/

def aV (z opp : ℝ) : ℝ :=
  750 + z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * opp))

def eV (z opp : ℝ) : ℝ :=
  aV z opp + (1 - z) * ((1 - α) * 10 + α * p1 z +
    1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * opp))) - 700

lemma isVarFE_bounds {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let fe := isVarFE φ yV yP yQ i z
    let opp := yV (i.1, !i.2)
    aV z opp ≤ fe.1 ∧ fe.1 ≤ aV z opp + 1 / 10 ^ 8 ∧
    eV z opp ≤ fe.2 ∧ fe.2 ≤ eV z opp + 1 / 10 ^ 8 := by
  intro fe opp
  set yV' := Function.update yV i z
  have hyV' : ∀ j, 0 ≤ yV' j ∧ yV' j ≤ 1 := by
    intro j; by_cases h : j = i
    · subst h; simp [yV', hz0, hz1]
    · simp [yV', h, hyV j]
  set aCl : ℝ := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r)
    else 0
  set p0Cl : ℝ := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * 1000
    else 0
  have hc_pos := cscale_pos m
  have haCl_nn : 0 ≤ aCl := by
    apply Finset.sum_nonneg; intro r _
    split_ifs
    · have hx_nn : 0 ≤ 1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r := by
        unfold clauseS
        linarith [(hyP r).1, (hyQ r).1,
          (hyV' ((φ.clauses r).1.var, (φ.clauses r).1.pos)).1,
          (hyV' ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos)).1,
          (hyV' ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)).1]
      have hp_nn : 0 ≤ p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r) := by
        rw [← p2c_zero]; exact p2c_strictMono.monotone hx_nn
      positivity
    · rfl
  have haCl_le : aCl ≤ 1 / 10 ^ 8 := by
    calc aCl ≤ Finset.univ.sum (fun _ : Fin m => (100 : ℝ) * cscale m) := by
          apply Finset.sum_le_sum; intro r _
          split_ifs
          · have hx_le : 1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r ≤ 1 := by
              unfold clauseS
              linarith [(hyP r).2, (hyQ r).2,
                (hyV' ((φ.clauses r).1.var, (φ.clauses r).1.pos)).2,
                (hyV' ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos)).2,
                (hyV' ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)).2]
            have hp_le : p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV' r) ≤ 1000 := by
              rw [← p2c_one]; exact p2c_strictMono.monotone hx_le
            nlinarith
          · positivity
      _ = (m : ℝ) * (100 * cscale m) := by simp
      _ ≤ 1 / 10 ^ 8 := total_clause_perturbation_le m
  have hp0Cl_nn : 0 ≤ p0Cl := by
    apply Finset.sum_nonneg; intro r _; split_ifs <;> positivity
  have hp0Cl_le : p0Cl ≤ 1 / 10 ^ 8 := by
    calc p0Cl ≤ Finset.univ.sum (fun _ : Fin m => (100 : ℝ) * cscale m) := by
          apply Finset.sum_le_sum; intro r _
          split_ifs <;> nlinarith
      _ = (m : ℝ) * (100 * cscale m) := by simp
      _ ≤ 1 / 10 ^ 8 := total_clause_perturbation_le m
  have hfe1 : fe.1 = aV z opp + z * aCl := rfl
  have hfe2 : fe.2 = eV z opp + z * aCl + (1 - z) * ((1 - α) * p0Cl + α * aCl) := by
    change (aV z opp + z * aCl) +
      (1 - z) * ((1 - α) * 10 + α * p1 z + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * opp))) +
      (1 - z) * ((1 - α) * p0Cl + α * aCl) - 700 = _
    unfold eV; ring
  have hα0 := α_pos.le
  have hα1 := α_lt_one.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfe1]; nlinarith
  · rw [hfe1]; nlinarith
  · rw [hfe2]
    have h1' : 0 ≤ (1 - α) * p0Cl + α * aCl := by nlinarith
    nlinarith
  · rw [hfe2]
    have h1' : (1 - α) * p0Cl + α * aCl ≤ 1 / 10 ^ 8 := by nlinarith
    nlinarith

/-- On `z ∈ [0, 1]`, no `z ≥ 73/100` is feasible for any variable agent (for ANY `opp ∈ [0, 1]`
    and ANY clause perturbation `≤ 10⁻⁸`). -/
lemma var_infeas_ge_73 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hz_lo : 73 / 100 ≤ z) (hz_hi : z ≤ 1) :
    ¬ feasVar φ yV yP yQ i z := by
  intro hf
  have hne0 : z ≠ 0 := by linarith only [hz_lo]
  have hlev : (isVarFE φ yV yP yQ i z).1 ≤ 2 * (isVarFE φ yV yP yQ i z).2 := by
    rcases hf.2.2 with h0 | ⟨_, hl⟩
    · exact absurd h0 hne0
    · exact hl
  have hb := isVarFE_bounds φ yV yP yQ i z hyV hyP hyQ hf.1 hz_hi
  set opp := yV (i.1, !i.2)
  have hopp0 : 0 ≤ opp := (hyV _).1
  have hopp1 : opp ≤ 1 := (hyV _).2
  have hneg : 2 * eV z opp - aV z opp < -1 := by
    unfold eV aV α
    rw [p1_eq_right (by linarith only [hz_lo]),
        p2v_eq_right (by linarith only [hz_lo, hopp0])]
    nlinarith only [hz_lo, hz_hi, hopp0, hopp1,
      mul_nonneg (sub_nonneg.mpr hz_lo) (show 0 ≤ z - 73 / 100 by linarith only [hz_lo])]
  linarith only [hlev, hb.1, hb.2.2.2, hneg]

/-- At `z = 725/1000`, `feasVar` always holds for any variable agent and any `opp ∈ [0, 1]`. -/
lemma var_feas_725 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1) :
    feasVar φ yV yP yQ i (725 / 1000) := by
  refine ⟨by norm_num, by norm_num, Or.inr ?_⟩
  have hb := isVarFE_bounds φ yV yP yQ i (725 / 1000) hyV hyP hyQ (by norm_num) (by norm_num)
  set opp := yV (i.1, !i.2)
  have hopp0 : 0 ≤ opp := (hyV _).1
  have hopp1 : opp ≤ 1 := (hyV _).2
  have hpos_e : 0 < eV (725 / 1000) opp := by
    unfold eV aV α
    rw [p1_eq_right (by norm_num), p2v_eq_right (by linarith only [hopp0])]
    linarith only [hopp0, hopp1]
  have hslack : 1 / 10 < 2 * eV (725 / 1000) opp - aV (725 / 1000) opp := by
    unfold eV aV α
    rw [p1_eq_right (by norm_num), p2v_eq_right (by linarith only [hopp0])]
    linarith only [hopp0, hopp1]
  exact ⟨by linarith only [hb.2.2.1, hpos_e], by linarith only [hb.2.1, hb.2.2.1, hslack]⟩

/-- Helper: on any interval where `p1` and `p2v(z/2 + opp/2)` are affine with nonnegative slopes,
    `eV(z, opp) ≤ max (eV lo opp) (eV hi opp)`. -/
lemma eV_piece_le_max {z opp m1 b1 m2 b2 : ℝ} (lo hi : ℝ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hlo : lo ≤ z) (hhi : z ≤ hi)
    (hp1 : ∀ w, lo ≤ w → w ≤ hi → p1 w = m1 * w + b1)
    (hp2 : ∀ w, lo ≤ w → w ≤ hi → p2v (1 / 2 * w + 1 / 2 * opp) = m2 * (1 / 2 * w + 1 / 2 * opp) + b2) :
    eV z opp ≤ max (eV lo opp) (eV hi opp) := by
  set A := (1 - α) * (m1 + m2 / 4)
  set B := (1 - α) * (b1 + m2 * (1 / 2 * opp) / 2 + b2 / 2 - 510) + α * (m1 + m2 / 4)
  set C := 50 + (1 - α) * 510 + α * (b1 + m2 * (1 / 2 * opp) / 2 + b2 / 2)
  have hq : ∀ w, lo ≤ w → w ≤ hi → eV w opp = A * w ^ 2 + B * w + C := by
    intro w hw1 hw2
    unfold eV aV; rw [hp1 w hw1 hw2, hp2 w hw1 hw2]; dsimp [A, B, C]; ring
  rw [hq z hlo hhi, hq lo le_rfl (le_trans hlo hhi), hq hi (le_trans hlo hhi) le_rfl]
  exact quad_le_max_endpoints (by dsimp [A]; unfold α; nlinarith only [hm1, hm2]) hlo hhi

/-- `p2c` is `399997/100`-Lipschitz (for `a ≤ b`). -/
lemma p2c_sub_le {a b : ℝ} (hab : a ≤ b) :
    p2c b - p2c a ≤ 399997 / 100 * (b - a) := by
  by_cases ha : a ≤ 1 / 4
  · rw [p2c_eq_left ha]
    have hb : p2c b ≤ 399997 / 100 * b := min_le_left _ _
    linarith only [hb]
  · have ha' : 1 / 4 ≤ a := le_of_not_ge ha
    have hb' : 1 / 4 ≤ b := le_trans ha' hab
    rw [p2c_eq_right ha', p2c_eq_right hb']
    linarith only [hab]

/-- On `[0, 1/10]`, for any `opp ∈ [0, 1]`, `eV(z, opp)` is bounded above by the max
    of its values at `0`, `1/10`, and (if in `[0, 1/10]`) `3/5 - opp`. -/
lemma eV_le_max_small {z opp : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 10)
    (hopp0 : 0 ≤ opp) :
    eV z opp ≤ max (max (eV 0 opp) (eV (1 / 10) opp)) (eV (max 0 (min (1 / 10) (3 / 5 - opp))) opp) := by
  set yt := 3 / 5 - opp
  by_cases hyt : z ≤ yt
  · have hhi : z ≤ min (1 / 10) yt := le_min hz1 hyt
    have hle := eV_piece_le_max (z := z) (opp := opp) 0 (min (1 / 10) yt)
      (m1 := 9991 / 100) (b1 := 0) (m2 := 999993 / 300) (b2 := 0)
      (by norm_num) (by norm_num) hz0 hhi
      (fun w _ hw => by rw [p1_eq_left (le_trans hw (min_le_left _ _))]; ring)
      (fun w _ hw => by
        have hwyt : w ≤ 3 / 5 - opp := le_trans hw (min_le_right _ _)
        rw [p2v_eq_left (by linarith only [hwyt])]; ring)
    refine le_trans hle (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
    have h0m : 0 ≤ min (1 / 10) yt := le_trans hz0 hhi
    have heq_m : max (0 : ℝ) (min (1 / 10) yt) = min (1 / 10) yt := max_eq_right h0m
    rw [heq_m]
    exact le_max_right (max (eV 0 opp) (eV (1 / 10) opp)) _
  · have hyt_lt : yt < z := lt_of_not_ge hyt
    have hlo : max 0 yt ≤ z := max_le hz0 hyt_lt.le
    have hle := eV_piece_le_max (z := z) (opp := opp) (max 0 yt) (1 / 10)
      (m1 := 9991 / 100) (b1 := 0) (m2 := 1 / 100) (b2 := 99999 / 100)
      (by norm_num) (by norm_num) hlo hz1
      (fun w _ hw => by rw [p1_eq_left hw]; ring)
      (fun w hw _ => by
        have hwyt : 3 / 5 - opp ≤ w := le_trans (le_max_right 0 yt) hw
        rw [p2v_eq_right (by linarith only [hwyt])]; ring)
    refine le_trans hle (max_le ?_ (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hm10 : yt ≤ 1 / 10 := le_trans hyt_lt.le hz1
    rw [show max 0 yt = max 0 (min (1 / 10) yt) by rw [min_eq_right hm10]]
    exact le_max_right _ _

/-- On `[1/10, hi]` (for any `hi ≥ 1/10`), `eV(z, opp)` is bounded above by the max
    of its values at `1/10`, `hi`, and `3/5 - opp` (clamped to `[1/10, hi]`). -/
lemma eV_le_max_big {z opp hi : ℝ} (h10 : 1 / 10 ≤ z) (hzhi : z ≤ hi) :
    eV z opp ≤ max (max (eV (1 / 10) opp) (eV hi opp))
                   (eV (max (1 / 10) (min hi (3 / 5 - opp))) opp) := by
  set yt := 3 / 5 - opp
  by_cases hyt : z ≤ yt
  · have hhi' : z ≤ min hi yt := le_min hzhi hyt
    have hle := eV_piece_le_max (z := z) (opp := opp) (1 / 10) (min hi yt)
      (m1 := 1 / 100) (b1 := 999 / 100) (m2 := 999993 / 300) (b2 := 0)
      (by norm_num) (by norm_num) h10 hhi'
      (fun w hw _ => by rw [p1_eq_right hw]; ring)
      (fun w _ hw => by
        have hwyt : w ≤ 3 / 5 - opp := le_trans hw (min_le_right _ _)
        rw [p2v_eq_left (by linarith only [hwyt])]; ring)
    refine le_trans hle (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
    have h10m : 1 / 10 ≤ min hi yt := le_trans h10 hhi'
    have heq_m : max (1 / 10 : ℝ) (min hi yt) = min hi yt := max_eq_right h10m
    rw [heq_m]
    exact le_max_right (max (eV (1 / 10) opp) (eV hi opp)) _
  · have hyt_lt : yt < z := lt_of_not_ge hyt
    have hlo' : max (1 / 10) yt ≤ z := max_le h10 hyt_lt.le
    have hle := eV_piece_le_max (z := z) (opp := opp) (max (1 / 10) yt) hi
      (m1 := 1 / 100) (b1 := 999 / 100) (m2 := 1 / 100) (b2 := 99999 / 100)
      (by norm_num) (by norm_num) hlo' hzhi
      (fun w hw _ => by rw [p1_eq_right (le_trans (le_max_left (1 / 10) yt) hw)]; ring)
      (fun w hw _ => by
        have hwyt : 3 / 5 - opp ≤ w := le_trans (le_max_right (1 / 10) yt) hw
        rw [p2v_eq_right (by linarith only [hwyt])]; ring)
    refine le_trans hle (max_le ?_ (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hmhi : yt ≤ hi := le_trans hyt_lt.le hzhi
    rw [show max (1 / 10) yt = max (1 / 10) (min hi yt) by rw [min_eq_right hmhi]]
    exact le_max_right _ _

/-- For `opp ≥ 12/100` and `z ∈ (0, 1/10]`, `z` can never beat `0` for a variable agent
    (because `eV(0) - eV(z) ≥ (1/1000) * z` while clause perturbation rises by at most `2·10⁻⁸ * z`). -/
lemma var_br_not_small_of_ge_12 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hopp_lo : 12 / 100 ≤ yV (i.1, !i.2))
    (hz_pos : 0 < z) (hz_le10 : z ≤ 1 / 10)
    (hge0 : (isVarFE φ yV yP yQ i 0).2 ≤ (isVarFE φ yV yP yQ i z).2) :
    False := by
  set opp := yV (i.1, !i.2)
  have hopp_hi : opp ≤ 1 := (hyV _).2
  have heV_drop : (1 / 1000) * z ≤ eV 0 opp - eV z opp := by
    unfold eV aV α
    rw [p1_zero, p1_eq_left hz_le10]
    by_cases h1 : 1 / 2 * 0 + 1 / 2 * opp ≤ 3 / 10
    · by_cases h2 : 1 / 2 * z + 1 / 2 * opp ≤ 3 / 10
      · rw [p2v_eq_left h2, p2v_eq_left h1]
        nlinarith only [hz_pos, hz_le10, hopp_lo, h1, h2,
          mul_nonneg hz_pos.le (sub_nonneg.mpr hz_le10)]
      · rw [p2v_eq_right (le_of_not_ge h2), p2v_eq_left h1]
        nlinarith only [hz_pos, hz_le10, hopp_lo, h1, h2,
          mul_nonneg hz_pos.le (sub_nonneg.mpr hz_le10)]
    · have h1' : 3 / 10 ≤ 1 / 2 * 0 + 1 / 2 * opp := le_of_not_ge h1
      have h2' : 3 / 10 ≤ 1 / 2 * z + 1 / 2 * opp := by linarith only [h1', hz_pos]
      rw [p2v_eq_right h2', p2v_eq_right h1']
      nlinarith only [hz_pos, hz_le10, hopp_lo, hopp_hi, h1',
        mul_nonneg hz_pos.le (sub_nonneg.mpr hz_le10)]
  have hcl_lip : (isVarFE φ yV yP yQ i z).2 - eV z opp ≤
      ((isVarFE φ yV yP yQ i 0).2 - eV 0 opp) + z * (2 / 10 ^ 8) := by
    set yVz := Function.update yV i z
    set yV0 := Function.update yV i 0
    set aClz : ℝ := Finset.univ.sum fun r : Fin m =>
      if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
      then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yVz r)
      else 0
    set aCl0 : ℝ := Finset.univ.sum fun r : Fin m =>
      if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
      then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV0 r)
      else 0
    set p0Cl : ℝ := Finset.univ.sum fun r : Fin m =>
      if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
      then (1 / 10 : ℝ) * cscale m * 1000
      else 0
    have hc_pos := cscale_pos m
    have haClz_le_p0 : aClz ≤ p0Cl := by
      apply Finset.sum_le_sum; intro r _
      split_ifs
      · have hyVz_le : ∀ j, yVz j ≤ 1 := fun j => by
          by_cases hj : j = i
          · subst hj; simp [yVz, hz_le10.trans (by norm_num : (1 / 10 : ℝ) ≤ 1)]
          · simp [yVz, hj, (hyV j).2]
        have hx_le : 1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yVz r ≤ 1 := by
          unfold clauseS
          linarith [(hyP r).2, (hyQ r).2,
            hyVz_le ((φ.clauses r).1.var, (φ.clauses r).1.pos),
            hyVz_le ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
            hyVz_le ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
        have hp_le : p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yVz r) ≤ 1000 := by
          rw [← p2c_one]; exact p2c_strictMono.monotone hx_le
        nlinarith
      · rfl
    have hdiff_aCl : aClz - aCl0 ≤ z * (2 / 10 ^ 8) := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ Finset.univ.sum (fun _ : Fin m => z * (200 * cscale m)) := by
            apply Finset.sum_le_sum; intro r _
            split_ifs
            · have hdS : clauseS φ yVz r - clauseS φ yV0 r ≤ 3 / 10 * z := by
                unfold clauseS
                have hterm : ∀ ℓ : Lit n, yVz (ℓ.var, ℓ.pos) - yV0 (ℓ.var, ℓ.pos) ≤ z := by
                  intro ℓ; by_cases hℓ : (ℓ.var, ℓ.pos) = i
                  · simp [yVz, yV0, hℓ]
                  · simp [yVz, yV0, hℓ, hz_pos.le]
                linarith [hterm (φ.clauses r).1, hterm (φ.clauses r).2.1, hterm (φ.clauses r).2.2]
              have hS_le : clauseS φ yV0 r ≤ clauseS φ yVz r := by
                unfold clauseS
                have hterm : ∀ ℓ : Lit n, yV0 (ℓ.var, ℓ.pos) ≤ yVz (ℓ.var, ℓ.pos) := by
                  intro ℓ; by_cases hℓ : (ℓ.var, ℓ.pos) = i
                  · simp [yVz, yV0, hℓ, hz_pos.le]
                  · simp [yVz, yV0, hℓ]
                linarith [hterm (φ.clauses r).1, hterm (φ.clauses r).2.1, hterm (φ.clauses r).2.2]
              have hlip := p2c_sub_le (show 1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV0 r ≤
                1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yVz r by linarith)
              have hmul : (1 / 10 : ℝ) * cscale m *
                  (p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yVz r) -
                   p2c (1 / 2 * yP r + 1 / 5 * yQ r + clauseS φ yV0 r)) ≤
                  (1 / 10) * cscale m * (399997 / 100 * (3 / 10 * z)) := by
                apply mul_le_mul_of_nonneg_left (le_trans hlip (by linarith)) (by positivity)
              nlinarith only [hmul, hc_pos, hz_pos]
            · simp only [sub_self]; positivity
        _ = 2 * (z * ((m : ℝ) * (100 * cscale m))) := by simp; ring
        _ ≤ 2 * (z * (1 / 10 ^ 8)) := by nlinarith only [total_clause_perturbation_le m, hz_pos]
        _ = z * (2 / 10 ^ 8) := by ring
    have hfz : (isVarFE φ yV yP yQ i z).2 - eV z opp =
        z * aClz + (1 - z) * ((1 - α) * p0Cl + α * aClz) := by
      change (aV z opp + z * aClz) +
        (1 - z) * ((1 - α) * 10 + α * p1 z + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * opp))) +
        (1 - z) * ((1 - α) * p0Cl + α * aClz) - 700 - eV z opp = _
      unfold eV; ring
    have hf0 : (isVarFE φ yV yP yQ i 0).2 - eV 0 opp =
        (1 - α) * p0Cl + α * aCl0 := by
      change (aV 0 opp + 0 * aCl0) +
        (1 - 0) * ((1 - α) * 10 + α * p1 0 + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * 0 + 1 / 2 * opp))) +
        (1 - 0) * ((1 - α) * p0Cl + α * aCl0) - 700 - eV 0 opp = _
      unfold eV; ring
    rw [hfz, hf0]
    have hα0 := α_pos.le
    have hα1 := α_lt_one.le
    have h_id : (z * aClz + (1 - z) * ((1 - α) * p0Cl + α * aClz)) - ((1 - α) * p0Cl + α * aCl0) =
        z * (1 - α) * (aClz - p0Cl) + α * (aClz - aCl0) := by ring
    have hneg1 : z * (1 - α) * (aClz - p0Cl) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hz_pos.le (by linarith)) (by linarith)
    have hpos2 : α * (aClz - aCl0) ≤ z * (2 / 10 ^ 8) := by
      have := mul_le_mul_of_nonneg_left hdiff_aCl hα0
      have : α * (z * (2 / 10 ^ 8)) ≤ 1 * (z * (2 / 10 ^ 8)) := by nlinarith
      linarith
    linarith
  linarith only [heV_drop, hcl_lip, hge0, hz_pos]

/-- **Variable Gadget OFF:** For any `opp ∈ [15/100, 1]`, any best response of a variable
    agent (under any clause perturbation `≤ 10⁻⁸`) is `0`. -/
lemma var_br_eq_zero_of_ge_15 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hopp_lo : 15 / 100 ≤ yV (i.1, !i.2))
    (hfeas : feasVar φ yV yP yQ i z)
    (hmax : ∀ w, feasVar φ yV yP yQ i w →
      (isVarFE φ yV yP yQ i w).2 ≤ (isVarFE φ yV yP yQ i z).2) :
    z = 0 := by
  set opp := yV (i.1, !i.2)
  have hopp_hi : opp ≤ 1 := (hyV _).2
  have hz_lt73 : z < 73 / 100 := by
    by_contra hge
    exact var_infeas_ge_73 φ yV yP yQ i z hyV hyP hyQ (not_lt.mp hge) hfeas.2.1 hfeas
  have h0_feas : feasVar φ yV yP yQ i 0 := ⟨le_rfl, by norm_num, Or.inl rfl⟩
  have hge0 := hmax 0 h0_feas
  by_cases hz_hi : 1 / 10 ≤ z
  · exfalso
    have hb0 := isVarFE_bounds φ yV yP yQ i 0 hyV hyP hyQ le_rfl (by norm_num)
    have hbz := isVarFE_bounds φ yV yP yQ i z hyV hyP hyQ hfeas.1 hfeas.2.1
    have hgap_10 : eV (1 / 10) opp ≤ eV 0 opp - 1 / 10000 := by
      unfold eV aV α
      rw [p1_eq_left le_rfl, p1_zero]
      by_cases h1 : 1 / 2 * 0 + 1 / 2 * opp ≤ 3 / 10
      · by_cases h2 : 1 / 2 * (1 / 10) + 1 / 2 * opp ≤ 3 / 10
        · rw [p2v_eq_left h2, p2v_eq_left h1]; nlinarith only [hopp_lo, h1, h2]
        · rw [p2v_eq_right (le_of_not_ge h2), p2v_eq_left h1]; nlinarith only [hopp_lo, h1, h2]
      · have h1' : 3 / 10 ≤ 1 / 2 * 0 + 1 / 2 * opp := le_of_not_ge h1
        have h2' : 3 / 10 ≤ 1 / 2 * (1 / 10) + 1 / 2 * opp := by linarith only [h1']
        rw [p2v_eq_right h2', p2v_eq_right h1']
        nlinarith only [hopp_lo, hopp_hi, h1']
    have hgap_73 : eV (73 / 100) opp ≤ eV 0 opp - 1 / 10000 := by
      unfold eV aV α
      rw [p1_eq_right (by norm_num), p1_zero,
          p2v_eq_right (by linarith only [hopp_lo])]
      by_cases h1 : 1 / 2 * 0 + 1 / 2 * opp ≤ 3 / 10
      · rw [p2v_eq_left h1]; nlinarith only [hopp_lo, h1]
      · rw [p2v_eq_right (by linarith only [h1])]; nlinarith only [hopp_lo, hopp_hi, h1]
    have hgap_mid : eV (max (1 / 10) (min (73 / 100) (3 / 5 - opp))) opp ≤ eV 0 opp - 1 / 10000 := by
      have hyt_hi : 3 / 5 - opp ≤ 73 / 100 := by linarith only [hopp_lo]
      rw [min_eq_right hyt_hi]
      by_cases hyt : 3 / 5 - opp ≤ 1 / 10
      · rw [max_eq_left hyt]; exact hgap_10
      · rw [max_eq_right (by linarith only [hyt])]
        unfold eV aV α
        rw [p1_zero, p1_eq_right (by linarith only [hyt]),
            show (1 : ℝ) / 2 * (3 / 5 - opp) + 1 / 2 * opp = 3 / 10 by ring,
            p2v_eq_right le_rfl, p2v_eq_left (by linarith only [hyt])]
        nlinarith only [hopp_lo, hyt]
    have hle := eV_le_max_big (opp := opp) hz_hi hz_lt73.le
    have hle' : eV z opp ≤ eV 0 opp - 1 / 10000 :=
      le_trans hle (max_le (max_le hgap_10 hgap_73) hgap_mid)
    linarith only [hle', hb0.2.2.1, hbz.2.2.2, hge0]
  · by_contra hne0
    exact var_br_not_small_of_ge_12 φ yV yP yQ i z hyV hyP hyQ
      (by linarith only [hopp_lo]) (lt_of_le_of_ne hfeas.1 (Ne.symm hne0)) (lt_of_not_ge hz_hi).le hge0

/-- **Variable Gadget ON:** For any `opp ∈ [0, 12/100]`, any best response of a variable
    agent (under any clause perturbation `≤ 10⁻⁸`) satisfies `z ≥ 7/10`. -/
lemma var_br_ge_70_of_le_12 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hopp_hi : yV (i.1, !i.2) ≤ 12 / 100)
    (hfeas : feasVar φ yV yP yQ i z)
    (hmax : ∀ w, feasVar φ yV yP yQ i w →
      (isVarFE φ yV yP yQ i w).2 ≤ (isVarFE φ yV yP yQ i z).2) :
    7 / 10 ≤ z := by
  set opp := yV (i.1, !i.2)
  have hopp_lo : 0 ≤ opp := (hyV _).1
  by_contra hlt70
  have hz_lt70 : z < 7 / 10 := lt_of_not_ge hlt70
  have h725_feas := var_feas_725 φ yV yP yQ i hyV hyP hyQ
  have hge725 := hmax (725 / 1000) h725_feas
  have hb725 := isVarFE_bounds φ yV yP yQ i (725 / 1000) hyV hyP hyQ (by norm_num) (by norm_num)
  have hbz := isVarFE_bounds φ yV yP yQ i z hyV hyP hyQ hfeas.1 hfeas.2.1
  have hgap_0 : eV 0 opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
    unfold eV aV α
    rw [p1_zero, p1_eq_right (by norm_num),
        p2v_eq_left (by linarith only [hopp_hi]),
        p2v_eq_right (by linarith only [hopp_lo])]
    linarith only [hopp_lo, hopp_hi]
  have hgap_10 : eV (1 / 10) opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
    unfold eV aV α
    rw [p1_eq_left le_rfl, p1_eq_right (by norm_num),
        p2v_eq_left (by linarith only [hopp_hi]),
        p2v_eq_right (by linarith only [hopp_lo])]
    linarith only [hopp_lo, hopp_hi]
  have hgap_yt : eV (3 / 5 - opp) opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
    unfold eV aV α
    rw [p1_eq_right (by linarith only [hopp_hi]), p1_eq_right (by norm_num),
        show (1 : ℝ) / 2 * (3 / 5 - opp) + 1 / 2 * opp = 3 / 10 by ring,
        p2v_eq_right le_rfl, p2v_eq_right (by linarith only [hopp_lo])]
    nlinarith only [hopp_lo, hopp_hi]
  have hgap_70 : eV (7 / 10) opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
    unfold eV aV α
    rw [p1_eq_right (by norm_num), p1_eq_right (by norm_num),
        p2v_eq_right (by linarith only [hopp_lo]),
        p2v_eq_right (by linarith only [hopp_lo])]
    linarith only [hopp_lo, hopp_hi]
  by_cases hz_small : z ≤ 1 / 10
  · have hle := eV_le_max_small (opp := opp) hfeas.1 hz_small hopp_lo
    have hclamp : max 0 (min (1 / 10) (3 / 5 - opp)) = 1 / 10 := by
      rw [min_eq_left (by linarith only [hopp_hi]), max_eq_right (by norm_num)]
    rw [hclamp] at hle
    have hle' : eV z opp ≤ eV (725 / 1000) opp - 1 / 100000 :=
      le_trans hle (max_le (max_le hgap_0 hgap_10) hgap_10)
    linarith only [hle', hb725.2.2.1, hbz.2.2.2, hge725]
  · have hle := eV_le_max_big (opp := opp) (lt_of_not_ge hz_small).le hz_lt70.le
    have hclamp : max (1 / 10) (min (7 / 10) (3 / 5 - opp)) = 3 / 5 - opp := by
      rw [min_eq_right (by linarith only [hopp_lo]), max_eq_right (by linarith only [hopp_hi])]
    rw [hclamp] at hle
    have hle' : eV z opp ≤ eV (725 / 1000) opp - 1 / 100000 :=
      le_trans hle (max_le (max_le hgap_10 hgap_70) hgap_yt)
    linarith only [hle', hb725.2.2.1, hbz.2.2.2, hge725]

/-- **Variable Gadget MID:** For any `opp ∈ (12/100, 15/100)`, any best response of a variable
    agent (under any clause perturbation `≤ 10⁻⁸`) satisfies `z = 0 ∨ z ≥ 7/10`. -/
lemma var_br_mem_of_mid {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (yP yQ : Fin m → ℝ) (i : Fin n × Bool) (z : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1)
    (hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1)
    (hopp_lo : 12 / 100 < yV (i.1, !i.2))
    (hopp_hi : yV (i.1, !i.2) < 15 / 100)
    (hfeas : feasVar φ yV yP yQ i z)
    (hmax : ∀ w, feasVar φ yV yP yQ i w →
      (isVarFE φ yV yP yQ i w).2 ≤ (isVarFE φ yV yP yQ i z).2) :
    z = 0 ∨ 7 / 10 ≤ z := by
  set opp := yV (i.1, !i.2)
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hne0, hz_lt70⟩
  have h0_feas : feasVar φ yV yP yQ i 0 := ⟨le_rfl, by norm_num, Or.inl rfl⟩
  have hge0 := hmax 0 h0_feas
  by_cases hz_small : z ≤ 1 / 10
  · exact var_br_not_small_of_ge_12 φ yV yP yQ i z hyV hyP hyQ
      hopp_lo.le (lt_of_le_of_ne hfeas.1 (Ne.symm hne0)) hz_small hge0
  · have h725_feas := var_feas_725 φ yV yP yQ i hyV hyP hyQ
    have hge725 := hmax (725 / 1000) h725_feas
    have hb0 := isVarFE_bounds φ yV yP yQ i 0 hyV hyP hyQ le_rfl (by norm_num)
    have hb725 := isVarFE_bounds φ yV yP yQ i (725 / 1000) hyV hyP hyQ (by norm_num) (by norm_num)
    have hbz := isVarFE_bounds φ yV yP yQ i z hyV hyP hyQ hfeas.1 hfeas.2.1
    have hgap_10 : eV (1 / 10) opp ≤ eV 0 opp - 1 / 100000 := by
      unfold eV aV α
      rw [p1_eq_left le_rfl, p1_zero,
          p2v_eq_left (by linarith only [hopp_hi]),
          p2v_eq_left (by linarith only [hopp_hi])]
      linarith only [hopp_lo, hopp_hi]
    have hgap_70 : eV (7 / 10) opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
      unfold eV aV α
      rw [p1_eq_right (by norm_num), p1_eq_right (by norm_num),
          p2v_eq_right (by linarith only [hopp_lo]),
          p2v_eq_right (by linarith only [hopp_lo])]
      linarith only [hopp_lo, hopp_hi]
    have hgap_yt : eV (3 / 5 - opp) opp ≤ max (eV 0 opp) (eV (725 / 1000) opp) - 1 / 100000 := by
      by_cases hcmp : eV (3 / 5 - opp) opp ≤ eV 0 opp - 1 / 100000
      · exact le_trans hcmp (sub_le_sub_right (le_max_left _ _) _)
      · have hcmp' : eV 0 opp - 1 / 100000 < eV (3 / 5 - opp) opp := lt_of_not_ge hcmp
        have hright : eV (3 / 5 - opp) opp ≤ eV (725 / 1000) opp - 1 / 100000 := by
          unfold eV aV α at hcmp' ⊢
          rw [p1_zero, p1_eq_right (by linarith only [hopp_hi]),
              show (1 : ℝ) / 2 * (3 / 5 - opp) + 1 / 2 * opp = 3 / 10 by ring,
              p2v_eq_left (by linarith only [hopp_hi]),
              p2v_eq_right le_rfl] at hcmp'
          rw [p1_eq_right (by linarith only [hopp_hi]), p1_eq_right (by norm_num),
              show (1 : ℝ) / 2 * (3 / 5 - opp) + 1 / 2 * opp = 3 / 10 by ring,
              p2v_eq_right le_rfl,
              p2v_eq_right (by linarith only [hopp_lo])]
          nlinarith only [hopp_lo, hopp_hi, hcmp']
        exact le_trans hright (sub_le_sub_right (le_max_right _ _) _)
    have hle := eV_le_max_big (opp := opp) (lt_of_not_ge hz_small).le hz_lt70.le
    have hclamp : max (1 / 10) (min (7 / 10) (3 / 5 - opp)) = 3 / 5 - opp := by
      rw [min_eq_right (by linarith only [hopp_lo]), max_eq_right (by linarith only [hopp_hi])]
    rw [hclamp] at hle
    have hmax_le : max (eV 0 opp) (eV (725 / 1000) opp) ≤ (isVarFE φ yV yP yQ i z).2 :=
      max_le (le_trans hb0.2.2.1 hge0) (le_trans hb725.2.2.1 hge725)
    have hle' : eV z opp ≤ max (eV 0 opp) (eV (725 / 1000) opp) - 1 / 100000 :=
      le_trans hle (max_le (max_le
        (le_trans hgap_10 (sub_le_sub_right (le_max_left _ _) _))
        (le_trans hgap_70 (sub_le_sub_right (le_max_right _ _) _))) hgap_yt)
    linarith only [hle', hbz.2.2.2, hmax_le]

/-- **Unconditional Variable-Gadget Dichotomy:** In ANY pure Nash equilibrium of `G(φ)`,
    for every variable `k`, exactly one of `(T_k, F_k)` sells `≥ 7/10` and the other sells `0`. -/
theorem var_dichotomy {n m : ℕ} (φ : Formula n m)
    (yV : Fin n × Bool → ℝ) (yP yQ : Fin m → ℝ)
    (hNE : isGameNE φ yV yP yQ) :
    ∀ k : Fin n,
      (yV (k, true) = 0 ∧ 7 / 10 ≤ yV (k, false)) ∨
      (7 / 10 ≤ yV (k, true) ∧ yV (k, false) = 0) := by
  have hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1 := fun j => ⟨(hNE.1 j).1.1, (hNE.1 j).1.2.1⟩
  have hyP : ∀ r, 0 ≤ yP r ∧ yP r ≤ 1 := fun r => ⟨(hNE.2.1 r).1.1, (hNE.2.1 r).1.2.1⟩
  have hyQ : ∀ r, 0 ≤ yQ r ∧ yQ r ≤ 1 := fun r => ⟨(hNE.2.2 r).1.1, (hNE.2.2 r).1.2.1⟩
  intro k
  have hT_branch : yV (k, true) = 0 ∨ 7 / 10 ≤ yV (k, true) := by
    by_cases h1 : yV (k, false) ≤ 12 / 100
    · right; exact var_br_ge_70_of_le_12 φ yV yP yQ (k, true) (yV (k, true)) hyV hyP hyQ h1 (hNE.1 _).1 (hNE.1 _).2
    · by_cases h2 : 15 / 100 ≤ yV (k, false)
      · left; exact var_br_eq_zero_of_ge_15 φ yV yP yQ (k, true) (yV (k, true)) hyV hyP hyQ h2 (hNE.1 _).1 (hNE.1 _).2
      · exact var_br_mem_of_mid φ yV yP yQ (k, true) (yV (k, true)) hyV hyP hyQ
          (lt_of_not_ge h1) (lt_of_not_ge h2) (hNE.1 _).1 (hNE.1 _).2
  rcases hT_branch with hT0 | hT70
  · left
    refine ⟨hT0, var_br_ge_70_of_le_12 φ yV yP yQ (k, false) (yV (k, false)) hyV hyP hyQ ?_ (hNE.1 _).1 (hNE.1 _).2⟩
    change yV (k, true) ≤ 12 / 100; linarith only [hT0]
  · right
    refine ⟨hT70, var_br_eq_zero_of_ge_15 φ yV yP yQ (k, false) (yV (k, false)) hyV hyP hyQ ?_ (hNE.1 _).1 (hNE.1 _).2⟩
    change 15 / 100 ≤ yV (k, true); linarith only [hT70]

/-! ### 6. Unconditional Main Theorem: `φ` is satisfiable iff `G(φ)` has a pure Nash equilibrium -/

/-- `isVarFE` is coordinatewise monotone in `yV` (since `p1`, `p2v`, `p2c` are strictly increasing
    and `0 ≤ z ≤ 1`). -/
lemma isVarFE_mono_yV {n m : ℕ} (φ : Formula n m) (y1 y2 : Fin n × Bool → ℝ)
    (i : Fin n × Bool) (z : ℝ)
    (h12 : ∀ j, y1 j ≤ y2 j)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let fe1 := isVarFE φ y1 (fun _ => 0) (fun _ => 1) i z
    let fe2 := isVarFE φ y2 (fun _ => 0) (fun _ => 1) i z
    fe1.1 ≤ fe2.1 ∧ fe1.2 ≤ fe2.2 := by
  intro fe1 fe2
  have hc_pos := cscale_pos m
  have hp2v_le : p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2)) ≤
      p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2)) :=
    p2v_strictMono.monotone (by linarith [h12 (i.1, !i.2)])
  have hcl_le : (Finset.univ.sum fun r : Fin m =>
      if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
      then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y1 i z) r)
      else 0) ≤
    (Finset.univ.sum fun r : Fin m =>
      if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
      then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y2 i z) r)
      else 0) := by
    apply Finset.sum_le_sum; intro r _
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply p2c_strictMono.monotone
      unfold clauseS
      have hterm : ∀ ℓ : Lit n,
          Function.update y1 i z (ℓ.var, ℓ.pos) ≤ Function.update y2 i z (ℓ.var, ℓ.pos) := by
        intro ℓ; by_cases h : (ℓ.var, ℓ.pos) = i
        · simp [h]
        · simp [h, h12]
      linarith [hterm (φ.clauses r).1, hterm (φ.clauses r).2.1, hterm (φ.clauses r).2.2]
    · rfl
  have hα0 := α_pos.le
  have hα1 := α_lt_one.le
  have h1z : 0 ≤ 1 - z := by linarith only [hz1]
  unfold fe1 fe2 isVarFE; dsimp only
  refine ⟨?_, ?_⟩
  · have ha1 : z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2))) ≤
        z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp2v_le]) hz0
    have ha2 := mul_le_mul_of_nonneg_left hcl_le hz0
    linarith only [ha1, ha2]
  · have ha1 : z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2))) ≤
        z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp2v_le]) hz0
    have ha2 := mul_le_mul_of_nonneg_left hcl_le hz0
    have hb1 : (1 - z) * ((1 - α) * 10 + α * p1 z + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2)))) ≤
        (1 - z) * ((1 - α) * 10 + α * p1 z + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2)))) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hα0, hp2v_le]) h1z
    have hb2 : (1 - z) * ((1 - α) * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
        α * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y1 i z) r)
          else 0)) ≤
        (1 - z) * ((1 - α) * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
        α * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y2 i z) r)
          else 0)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hα0, hcl_le]) h1z
    linarith only [ha1, ha2, hb1, hb2]

/-- Moreover, `isVarFE.2` is strictly increasing in `z` on `[7/10, 73/100]` (even with clause terms). -/
lemma isVarFE_strictMono_on_70_73 {n m : ℕ} (φ : Formula n m) (yV : Fin n × Bool → ℝ)
    (i : Fin n × Bool) (z1 z2 : ℝ)
    (hyV : ∀ j, 0 ≤ yV j ∧ yV j ≤ 1)
    (hz1 : 7 / 10 ≤ z1) (hz12 : z1 < z2) (hz2 : z2 ≤ 73 / 100) :
    (isVarFE φ yV (fun _ => 0) (fun _ => 1) i z1).2 <
    (isVarFE φ yV (fun _ => 0) (fun _ => 1) i z2).2 := by
  set opp := yV (i.1, !i.2)
  have hopp0 : 0 ≤ opp := (hyV _).1
  have heV_diff : (1 / 1000) * (z2 - z1) ≤ eV z2 opp - eV z1 opp := by
    have hz1_10 : 1 / 10 ≤ z1 := by linarith only [hz1]
    have hz2_10 : 1 / 10 ≤ z2 := by linarith only [hz1, hz12]
    have ha1_30 : 3 / 10 ≤ 1 / 2 * z1 + 1 / 2 * opp := by linarith only [hz1, hopp0]
    have ha2_30 : 3 / 10 ≤ 1 / 2 * z2 + 1 / 2 * opp := by linarith only [hz1, hz12, hopp0]
    unfold eV aV α
    rw [p1_eq_right hz2_10, p1_eq_right hz1_10, p2v_eq_right ha2_30, p2v_eq_right ha1_30]
    have hsq : 0 ≤ (z2 - z1) * (z1 + z2 - 7 / 5) :=
      mul_nonneg (sub_nonneg.mpr hz12.le) (by linarith only [hz1, hz12])
    nlinarith only [hz1, hz12, hopp0, hsq]
  set y1 := Function.update yV i z1
  set y2 := Function.update yV i z2
  set aCl1 : ℝ := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ y1 r)
    else 0
  set aCl2 : ℝ := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ y2 r)
    else 0
  set p0Cl : ℝ := Finset.univ.sum fun r : Fin m =>
    if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
    then (1 / 10 : ℝ) * cscale m * 1000
    else 0
  have hc_pos := cscale_pos m
  have haCl1_le2 : aCl1 ≤ aCl2 := by
    apply Finset.sum_le_sum; intro r _
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply p2c_strictMono.monotone; unfold clauseS
      have hterm : ∀ ℓ : Lit n, y1 (ℓ.var, ℓ.pos) ≤ y2 (ℓ.var, ℓ.pos) := by
        intro ℓ; by_cases h : (ℓ.var, ℓ.pos) = i
        · simp [y1, y2, h, hz12.le]
        · simp [y1, y2, h]
      linarith [hterm (φ.clauses r).1, hterm (φ.clauses r).2.1, hterm (φ.clauses r).2.2]
    · rfl
  have hp0Cl_le : p0Cl ≤ 1 / 10 ^ 8 := by
    calc p0Cl ≤ Finset.univ.sum (fun _ : Fin m => (100 : ℝ) * cscale m) := by
          apply Finset.sum_le_sum; intro r _; split_ifs <;> nlinarith
      _ = (m : ℝ) * (100 * cscale m) := by simp
      _ ≤ 1 / 10 ^ 8 := total_clause_perturbation_le m
  have haCl2_nn : 0 ≤ aCl2 := by
    apply Finset.sum_nonneg; intro r _; split_ifs
    · have hy2_nn : ∀ j, 0 ≤ y2 j := fun j => by
        by_cases hj : j = i
        · subst hj; simp [y2]; linarith only [hz1, hz12]
        · simp [y2, hj, (hyV j).1]
      have hx_nn : 0 ≤ 1 / 2 * 0 + 1 / 5 * 1 + clauseS φ y2 r := by
        unfold clauseS
        linarith [hy2_nn ((φ.clauses r).1.var, (φ.clauses r).1.pos),
                  hy2_nn ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos),
                  hy2_nn ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)]
      have hp_nn : 0 ≤ p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ y2 r) := by
        calc (0 : ℝ) = p2c 0 := p2c_zero.symm
          _ ≤ p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ y2 r) := p2c_strictMono.monotone hx_nn
      positivity
    · rfl
  have hf1 : (isVarFE φ yV (fun _ => 0) (fun _ => 1) i z1).2 =
      eV z1 opp + z1 * aCl1 + (1 - z1) * ((1 - α) * p0Cl + α * aCl1) := by
    change (aV z1 opp + z1 * aCl1) +
      (1 - z1) * ((1 - α) * 10 + α * p1 z1 + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z1 + 1 / 2 * opp))) +
      (1 - z1) * ((1 - α) * p0Cl + α * aCl1) - 700 = _
    unfold eV; ring
  have hf2 : (isVarFE φ yV (fun _ => 0) (fun _ => 1) i z2).2 =
      eV z2 opp + z2 * aCl2 + (1 - z2) * ((1 - α) * p0Cl + α * aCl2) := by
    change (aV z2 opp + z2 * aCl2) +
      (1 - z2) * ((1 - α) * 10 + α * p1 z2 + 1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z2 + 1 / 2 * opp))) +
      (1 - z2) * ((1 - α) * p0Cl + α * aCl2) - 700 = _
    unfold eV; ring
  rw [hf1, hf2]
  have hα0 := α_pos.le
  have hα1 := α_lt_one.le
  have hcl_drop : (z1 * aCl1 + (1 - z1) * ((1 - α) * p0Cl + α * aCl1)) -
      (z2 * aCl2 + (1 - z2) * ((1 - α) * p0Cl + α * aCl2)) ≤ (z2 - z1) * (1 / 10 ^ 8) := by
    have h1 : (z1 * aCl1 + (1 - z1) * ((1 - α) * p0Cl + α * aCl1)) -
        (z2 * aCl2 + (1 - z2) * ((1 - α) * p0Cl + α * aCl2)) =
        (z2 - z1) * (1 - α) * (p0Cl - aCl2) + (z1 * (1 - α) + α) * (aCl1 - aCl2) := by ring
    have hneg : (z1 * (1 - α) + α) * (aCl1 - aCl2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith only [hz1, hα0, hα1]) (by linarith only [haCl1_le2])
    have hpos : (z2 - z1) * (1 - α) * (p0Cl - aCl2) ≤ (z2 - z1) * (1 / 10 ^ 8) := by
      have hp0_sub : p0Cl - aCl2 ≤ 1 / 10 ^ 8 := by linarith only [hp0Cl_le, haCl2_nn]
      have hcoef : (z2 - z1) * (1 - α) ≤ z2 - z1 := by nlinarith only [hz12, hα0]
      calc (z2 - z1) * (1 - α) * (p0Cl - aCl2)
          ≤ (z2 - z1) * (1 - α) * (1 / 10 ^ 8) := by
              apply mul_le_mul_of_nonneg_left hp0_sub (mul_nonneg (by linarith only [hz12]) (by linarith only [hα1]))
        _ ≤ (z2 - z1) * (1 / 10 ^ 8) := by nlinarith only [hcoef]
    linarith only [h1, hneg, hpos]
  linarith only [heV_diff, hcl_drop, hz12]

/-- **Completeness (unconditional):** If `φ` is satisfiable, then `G(φ)` admits a pure Nash
    equilibrium. Constructed via Tarski's least fixed point (pointwise `sSup` of the monotone
    feasible set) on true literals in `[725/1000, 73/100]`, with false literals at `0` and
    clause agents at `(0, 1)`. -/
theorem sat_implies_exists_ne {n m : ℕ} (φ : Formula n m) (h : satisfiable φ) :
    ∃ yV yP yQ, isGameNE φ yV yP yQ := by
  rcases h with ⟨σ, hsat⟩
  let toY (t : Fin n → ℝ) : Fin n × Bool → ℝ :=
    fun i => if i.2 = σ i.1 then t i.1 else 0
  let slack (yV : Fin n × Bool → ℝ) (i : Fin n × Bool) (z : ℝ) : ℝ :=
    let fe := isVarFE φ yV (fun _ => 0) (fun _ => 1) i z
    2 * fe.2 - fe.1
  let valid (t : Fin n → ℝ) : Prop :=
    (∀ k, 725 / 1000 ≤ t k ∧ t k ≤ 73 / 100) ∧
    (∀ k, 0 ≤ slack (toY t) (k, σ k) (t k))
  let S : Set (Fin n → ℝ) := { t | valid t }
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ => 725 / 1000, ?_, ?_⟩
    · intro _; norm_num
    · intro k
      have hyV : ∀ j, 0 ≤ toY (fun _ => 725 / 1000) j ∧ toY (fun _ => 725 / 1000) j ≤ 1 := fun j => by
        dsimp [toY]; split_ifs <;> norm_num
      have hf := var_feas_725 φ (toY (fun _ => 725 / 1000)) (fun _ => 0) (fun _ => 1) (k, σ k)
        hyV (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
      rcases hf.2.2 with h0 | ⟨_, hlev⟩
      · norm_num at h0
      · dsimp [slack]; linarith
  let tstar : Fin n → ℝ := fun k => sSup ((fun t : Fin n → ℝ => t k) '' S)
  have hb_above : ∀ k, BddAbove ((fun t : Fin n → ℝ => t k) '' S) := fun k =>
    ⟨73 / 100, by rintro _ ⟨t, ht, rfl⟩; exact (ht.1 k).2⟩
  have hne_img : ∀ k, ((fun t : Fin n → ℝ => t k) '' S).Nonempty := fun k =>
    let ⟨t, ht⟩ := hS_ne; ⟨t k, t, ht, rfl⟩
  have htstar_lo : ∀ k, 725 / 1000 ≤ tstar k := fun k =>
    let ⟨t, ht⟩ := hS_ne
    le_trans (ht.1 k).1 (le_csSup (hb_above k) ⟨t, ht, rfl⟩)
  have htstar_hi : ∀ k, tstar k ≤ 73 / 100 := fun k =>
    csSup_le (hne_img k) (by rintro _ ⟨t, ht, rfl⟩; exact (ht.1 k).2)
  let ystar : Fin n × Bool → ℝ := toY tstar
  have hystar_bounds : ∀ j, 0 ≤ ystar j ∧ ystar j ≤ 1 := fun j => by
    dsimp [ystar, toY]; split_ifs
    · exact ⟨by linarith [htstar_lo j.1], by linarith [htstar_hi j.1]⟩
    · norm_num
  have hystar_le : ∀ j, ystar j ≤ 3 / 4 := fun j => by
    dsimp [ystar, toY]; split_ifs
    · linarith [htstar_hi j.1]
    · norm_num
  have hslack_mono : ∀ (y1 y2 : Fin n × Bool → ℝ) (i : Fin n × Bool) (z : ℝ),
      (∀ j, y1 j ≤ y2 j) → 0 ≤ z → z ≤ 1 →
      slack y1 i z ≤ slack y2 i z := by
    intro y1 y2 i z h12 hz0 hz1
    have h1 := isVarFE_mono_yV φ y1 y2 i z h12 hz0 hz1
    dsimp [slack]
    have h_eq : ∀ y : Fin n × Bool → ℝ,
        2 * (isVarFE φ y (fun _ => 0) (fun _ => 1) i z).2 -
        (isVarFE φ y (fun _ => 0) (fun _ => 1) i z).1 =
        (isVarFE φ y (fun _ => 0) (fun _ => 1) i z).1 +
        2 * (1 - z) * ((1 - α) * 10 + α * p1 z +
          1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * y (i.1, !i.2))) +
          ((1 - α) * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
            then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
           α * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
            then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y i z) r)
            else 0))) - 1400 := by
      intro y; unfold isVarFE; dsimp only; ring
    rw [h_eq y1, h_eq y2]
    have hc_pos := cscale_pos m
    have hα0 := α_pos.le
    have hα1 := α_lt_one.le
    have hp2v_le : p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2)) ≤
        p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2)) :=
      p2v_strictMono.monotone (by linarith [h12 (i.1, !i.2)])
    have hcl_le : (Finset.univ.sum fun r : Fin m =>
        if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
        then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y1 i z) r)
        else 0) ≤
      (Finset.univ.sum fun r : Fin m =>
        if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
        then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y2 i z) r)
        else 0) := by
      apply Finset.sum_le_sum; intro r _
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply p2c_strictMono.monotone; unfold clauseS
        have hterm : ∀ ℓ : Lit n,
            Function.update y1 i z (ℓ.var, ℓ.pos) ≤ Function.update y2 i z (ℓ.var, ℓ.pos) := by
          intro ℓ; by_cases h : (ℓ.var, ℓ.pos) = i
          · simp [h]
          · simp [h, h12]
        linarith [hterm (φ.clauses r).1, hterm (φ.clauses r).2.1, hterm (φ.clauses r).2.2]
      · rfl
    have hpos_z : 0 ≤ 1 - z := by linarith only [hz1]
    have hmul_p2v : 2 * (1 - z) * (1 / 2 * (α * p2v (1 / 2 * z + 1 / 2 * y1 (i.1, !i.2)))) ≤
        2 * (1 - z) * (1 / 2 * (α * p2v (1 / 2 * z + 1 / 2 * y2 (i.1, !i.2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2v_le hα0) (by norm_num)) (by linarith only [hpos_z])
    have hmul_cl : 2 * (1 - z) * (α * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y1 i z) r)
          else 0)) ≤
        2 * (1 - z) * (α * (Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx i ∨ (φ.clauses r).2.1 = litOfIdx i ∨ (φ.clauses r).2.2 = litOfIdx i
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update y2 i z) r)
          else 0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl_le hα0) (by linarith only [hpos_z])
    linarith only [h1.1, hmul_p2v, hmul_cl]
  -- Continuity of `slack ystar (k, σ k)` gives `0 ≤ slack ystar (k, σ k) (tstar k)` exactly.
  have htstar_slack : ∀ k, 0 ≤ slack ystar (k, σ k) (tstar k) := by
    intro k
    have hcont : Continuous (fun z : ℝ => slack ystar (k, σ k) z) := by
      have hp1c : Continuous p1 :=
        (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
      have hp2vc : Continuous p2v :=
        (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
      have hp2cc : Continuous p2c :=
        (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
      have hupd : ∀ ℓ : Lit n, Continuous (fun z : ℝ => Function.update ystar (k, σ k) z (ℓ.var, ℓ.pos)) := by
        intro ℓ; by_cases h : (ℓ.var, ℓ.pos) = (k, σ k)
        · simp [h]; exact continuous_id
        · simp [h]; exact continuous_const
      have hcl_cont : Continuous (fun z : ℝ => Finset.univ.sum fun r : Fin m =>
          if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update ystar (k, σ k) z) r)
          else 0) := by
        have hterm : ∀ r : Fin m, Continuous (fun z : ℝ =>
            if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
            then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update ystar (k, σ k) z) r)
            else 0) := fun r => by
          split_ifs
          · unfold clauseS
            exact continuous_const.mul (hp2cc.comp (continuous_const.add
              (continuous_const.mul (((hupd _).add (hupd _)).add (hupd _)))))
          · exact continuous_const
        clear hupd hp1c hp2vc hp2cc
        induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
        | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          exact (hterm a).add ih
      have ha_cont : Continuous (fun z : ℝ =>
          750 + z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * ystar (k, !σ k))) +
          z * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
            then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update ystar (k, σ k) z) r)
            else 0)) :=
        (continuous_const.add (continuous_id.mul (hp1c.add (continuous_const.mul
            (hp2vc.comp ((continuous_const.mul continuous_id).add continuous_const)))))).add
          (continuous_id.mul hcl_cont)
      have he_cont : Continuous (fun z : ℝ =>
          (750 + z * (p1 z + 1 / 2 * p2v (1 / 2 * z + 1 / 2 * ystar (k, !σ k))) +
          z * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
            then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update ystar (k, σ k) z) r)
            else 0)) +
          (1 - z) * ((1 - α) * 10 + α * p1 z +
            1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * ystar (k, !σ k)))) +
          (1 - z) * ((1 - α) * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
            then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
           α * (Finset.univ.sum fun r : Fin m =>
            if (φ.clauses r).1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.1 = litOfIdx (k, σ k) ∨ (φ.clauses r).2.2 = litOfIdx (k, σ k)
            then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * 0 + 1 / 5 * 1 + clauseS φ (Function.update ystar (k, σ k) z) r)
            else 0)) - 700) :=
        ((ha_cont.add ((continuous_const.sub continuous_id).mul
          ((continuous_const.add (continuous_const.mul hp1c)).add
           (continuous_const.mul (continuous_const.add (continuous_const.mul
            (hp2vc.comp ((continuous_const.mul continuous_id).add continuous_const)))))))).add
          ((continuous_const.sub continuous_id).mul (continuous_const.add (continuous_const.mul hcl_cont)))).sub
          continuous_const
      dsimp only [slack, isVarFE]
      exact (continuous_const.mul he_cont).sub ha_cont
    by_contra hneg
    have hlt0 : slack ystar (k, σ k) (tstar k) < 0 := lt_of_not_ge hneg
    have hev : ∀ᶠ z in nhds (tstar k), slack ystar (k, σ k) z < 0 :=
      (isOpen_lt hcont continuous_const).mem_nhds hlt0
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
    have hex : ∃ y ∈ (fun t : Fin n → ℝ => t k) '' S, tstar k - δ < y :=
      exists_lt_of_lt_csSup (hne_img k) (show tstar k - δ < tstar k by linarith only [hδ_pos])
    rcases hex with ⟨_, ⟨t, ht, rfl⟩, hgt_δ⟩
    have htk_le : t k ≤ tstar k := le_csSup (hb_above k) ⟨t, ht, rfl⟩
    have hdist : dist (t k) (tstar k) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [htk_le])]; linarith only [hgt_δ]
    have hneg_tk : slack ystar (k, σ k) (t k) < 0 := hδ hdist
    have ht_le_star : ∀ j, toY t j ≤ ystar j := fun j => by
      dsimp [toY, ystar]; split_ifs
      · exact le_csSup (hb_above j.1) ⟨t, ht, rfl⟩
      · rfl
    have h0_le_sl : 0 ≤ slack ystar (k, σ k) (t k) :=
      le_trans (ht.2 k) (hslack_mono (toY t) ystar (k, σ k) (t k) ht_le_star
        (by linarith [(ht.1 k).1]) (by linarith [(ht.1 k).2]))
    linarith only [hneg_tk, h0_le_sl]
  have hVbr : ∀ i : Fin n × Bool, feasVar φ ystar (fun _ => 0) (fun _ => 1) i (ystar i) ∧
      ∀ z, feasVar φ ystar (fun _ => 0) (fun _ => 1) i z →
        (isVarFE φ ystar (fun _ => 0) (fun _ => 1) i z).2 ≤
        (isVarFE φ ystar (fun _ => 0) (fun _ => 1) i (ystar i)).2 := by
    intro i
    by_cases hpos : i.2 = σ i.1
    · have hi_eq : i = (i.1, σ i.1) := by ext <;> [rfl; exact hpos]
      rw [hi_eq]
      have hfeas_i : feasVar φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (tstar i.1) := by
        refine ⟨by linarith [htstar_lo i.1], by linarith [htstar_hi i.1], Or.inr ⟨?_, ?_⟩⟩
        · have hb := isVarFE_bounds φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (tstar i.1)
            hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
            (by linarith [htstar_lo i.1]) (by linarith [htstar_hi i.1])
          have hopp0 : ystar (i.1, !σ i.1) = 0 := by simp [ystar, toY]
          have hpos_e : 0 < eV (tstar i.1) 0 := by
            unfold eV aV α
            rw [p1_eq_right (by linarith [htstar_lo i.1]), p2v_eq_right (by linarith [htstar_lo i.1])]
            nlinarith only [htstar_lo i.1, htstar_hi i.1]
          rw [hopp0] at hb; linarith [hb.2.2.1, hpos_e]
        · have := htstar_slack i.1; dsimp [slack] at this; linarith
      have hmax_i : ∀ z, feasVar φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) z →
          (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) z).2 ≤
          (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (tstar i.1)).2 := by
        intro z hzf
        have hz_lt73 : z < 73 / 100 := by
          by_contra hge
          exact var_infeas_ge_73 φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) z
            hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
            (not_lt.mp hge) hzf.2.1 hzf
        have hle_tstar : z ≤ tstar i.1 := by
          by_contra hgt
          have hz_gt : tstar i.1 < z := lt_of_not_ge hgt
          have hzf_sl : 0 ≤ slack ystar (i.1, σ i.1) z := by
            rcases hzf.2.2 with h0 | ⟨_, hlev⟩
            · linarith [htstar_lo i.1]
            · dsimp [slack]; linarith
          let t' : Fin n → ℝ := Function.update tstar i.1 z
          have ht'_mem : t' ∈ S := by
            refine ⟨?_, ?_⟩
            · intro k; by_cases hk : k = i.1
              · rw [hk]; simp only [t', Function.update_self]; exact ⟨by linarith [htstar_lo i.1], hz_lt73.le⟩
              · simp only [t', Function.update_of_ne hk]; exact ⟨htstar_lo k, htstar_hi k⟩
            · intro k
              have hle' : ∀ j, ystar j ≤ toY t' j := fun j => by
                dsimp [ystar, toY, t']; split_ifs
                · by_cases hj : j.1 = i.1
                  · rw [hj]; simp [hz_gt.le]
                  · simp [hj]
                · rfl
              by_cases hk : k = i.1
              · rw [hk]; simp only [t', Function.update_self]
                exact le_trans hzf_sl (hslack_mono ystar (toY t') (i.1, σ i.1) z hle'
                  (by linarith [htstar_lo i.1]) (by linarith only [hz_lt73]))
              · simp only [t', Function.update_of_ne hk]
                exact le_trans (htstar_slack k) (hslack_mono ystar (toY t') (k, σ k) (tstar k) hle'
                  (by linarith [htstar_lo k]) (by linarith [htstar_hi k]))
          have : z ≤ tstar i.1 := by
            have := le_csSup (hb_above i.1) ⟨t', ht'_mem, rfl⟩
            simpa [t'] using this
          linarith
        by_cases hz70 : 7 / 10 ≤ z
        · by_cases heq : z = tstar i.1
          · rw [heq]
          · exact (isVarFE_strictMono_on_70_73 φ ystar (i.1, σ i.1) z (tstar i.1)
              hystar_bounds hz70 (lt_of_le_of_ne hle_tstar heq) (htstar_hi i.1)).le
        · have hopp0 : ystar (i.1, !σ i.1) = 0 := by simp [ystar, toY]
          have hb_z := isVarFE_bounds φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) z
            hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
            hzf.1 hzf.2.1
          have hb_725 := isVarFE_bounds φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (725 / 1000)
            hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
            (by norm_num) (by norm_num)
          have hgap_0 : eV 0 0 ≤ eV (725 / 1000) 0 - 1 / 100000 := by
            unfold eV aV α; rw [p1_zero, p1_eq_right (by norm_num), p2v_eq_left (by norm_num), p2v_eq_right (by norm_num)]; norm_num
          have hgap_10 : eV (1 / 10) 0 ≤ eV (725 / 1000) 0 - 1 / 100000 := by
            unfold eV aV α; rw [p1_eq_left le_rfl, p1_eq_right (by norm_num), p2v_eq_left (by norm_num), p2v_eq_right (by norm_num)]; norm_num
          have hgap_yt : eV (3 / 5) 0 ≤ eV (725 / 1000) 0 - 1 / 100000 := by
            unfold eV aV α; rw [p1_eq_right (by norm_num), p1_eq_right (by norm_num), p2v_eq_right (by norm_num), p2v_eq_right (by norm_num)]; norm_num
          have hgap_70 : eV (7 / 10) 0 ≤ eV (725 / 1000) 0 - 1 / 100000 := by
            unfold eV aV α; rw [p1_eq_right (by norm_num), p1_eq_right (by norm_num), p2v_eq_right (by norm_num), p2v_eq_right (by norm_num)]; norm_num
          have hle_725 : (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) z).2 ≤
              (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (725 / 1000)).2 := by
            rw [hopp0] at hb_z hb_725
            by_cases hz_small : z ≤ 1 / 10
            · have hle := eV_le_max_small (opp := 0) hzf.1 hz_small le_rfl
              have hcl : max (0 : ℝ) (min (1 / 10) (3 / 5 - 0)) = 1 / 10 := by norm_num
              rw [hcl] at hle
              have hle' : eV z 0 ≤ eV (725 / 1000) 0 - 1 / 100000 :=
                le_trans hle (max_le (max_le hgap_0 hgap_10) hgap_10)
              linarith only [hle', hb_z.2.2.2, hb_725.2.2.1]
            · have hle := eV_le_max_big (opp := 0) (lt_of_not_ge hz_small).le (lt_of_not_ge hz70).le
              have hcl : max (1 / 10 : ℝ) (min (7 / 10) (3 / 5 - 0)) = 3 / 5 := by norm_num
              rw [hcl] at hle
              have hle' : eV z 0 ≤ eV (725 / 1000) 0 - 1 / 100000 :=
                le_trans hle (max_le (max_le hgap_10 hgap_70) (by simpa using hgap_yt))
              linarith only [hle', hb_z.2.2.2, hb_725.2.2.1]
          have h725_le_ts : (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (725 / 1000)).2 ≤
              (isVarFE φ ystar (fun _ => 0) (fun _ => 1) (i.1, σ i.1) (tstar i.1)).2 := by
            by_cases heq : (725 / 1000 : ℝ) = tstar i.1
            · rw [heq]
            · exact (isVarFE_strictMono_on_70_73 φ ystar (i.1, σ i.1) (725 / 1000) (tstar i.1)
                hystar_bounds (by norm_num) (lt_of_le_of_ne (htstar_lo i.1) heq) (htstar_hi i.1)).le
          exact le_trans hle_725 h725_le_ts
      have hy_eq : ystar (i.1, σ i.1) = tstar i.1 := by simp [ystar, toY]
      rw [hy_eq]; exact ⟨hfeas_i, hmax_i⟩
    · have hy0 : ystar i = 0 := by simp [ystar, toY, hpos]
      rw [hy0]
      refine ⟨⟨le_rfl, by norm_num, Or.inl rfl⟩, ?_⟩
      intro z hzf
      by_contra hlt
      have hgt : (isVarFE φ ystar (fun _ => 0) (fun _ => 1) i 0).2 <
          (isVarFE φ ystar (fun _ => 0) (fun _ => 1) i z).2 := lt_of_not_ge hlt
      have hopp_ge : 15 / 100 ≤ ystar (i.1, !i.2) := by
        have hopp_eq : (!i.2) = σ i.1 := by cases hi : i.2 <;> cases hs : σ i.1 <;> simp_all
        dsimp only [ystar, toY]
        rw [if_pos hopp_eq]
        linarith only [htstar_lo i.1]
      have hz_lt73 : z < 73 / 100 := by
        by_contra hge
        exact var_infeas_ge_73 φ ystar (fun _ => 0) (fun _ => 1) i z
          hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
          (not_lt.mp hge) hzf.2.1 hzf
      by_cases hz_hi : 1 / 10 ≤ z
      · have hb0 := isVarFE_bounds φ ystar (fun _ => 0) (fun _ => 1) i 0
          hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩) le_rfl (by norm_num)
        have hbz := isVarFE_bounds φ ystar (fun _ => 0) (fun _ => 1) i z
          hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩) hzf.1 hzf.2.1
        set opp := ystar (i.1, !i.2)
        have hopp_hi : opp ≤ 1 := (hystar_bounds _).2
        have hgap_10 : eV (1 / 10) opp ≤ eV 0 opp - 1 / 10000 := by
          unfold eV aV α; rw [p1_eq_left le_rfl, p1_zero]
          by_cases h1 : 1 / 2 * 0 + 1 / 2 * opp ≤ 3 / 10
          · by_cases h2 : 1 / 2 * (1 / 10) + 1 / 2 * opp ≤ 3 / 10
            · rw [p2v_eq_left h2, p2v_eq_left h1]; nlinarith only [hopp_ge, h1, h2]
            · rw [p2v_eq_right (le_of_not_ge h2), p2v_eq_left h1]; nlinarith only [hopp_ge, h1, h2]
          · have h1' : 3 / 10 ≤ 1 / 2 * 0 + 1 / 2 * opp := le_of_not_ge h1
            have h2' : 3 / 10 ≤ 1 / 2 * (1 / 10) + 1 / 2 * opp := by linarith only [h1']
            rw [p2v_eq_right h2', p2v_eq_right h1']; nlinarith only [hopp_ge, hopp_hi, h1']
        have hgap_73 : eV (73 / 100) opp ≤ eV 0 opp - 1 / 10000 := by
          unfold eV aV α; rw [p1_eq_right (by norm_num), p1_zero, p2v_eq_right (by linarith only [hopp_ge])]
          by_cases h1 : 1 / 2 * 0 + 1 / 2 * opp ≤ 3 / 10
          · rw [p2v_eq_left h1]; nlinarith only [hopp_ge, h1]
          · rw [p2v_eq_right (by linarith only [h1])]; nlinarith only [hopp_ge, hopp_hi, h1]
        have hgap_mid : eV (max (1 / 10) (min (73 / 100) (3 / 5 - opp))) opp ≤ eV 0 opp - 1 / 10000 := by
          rw [min_eq_right (by linarith only [hopp_ge])]
          by_cases hyt : 3 / 5 - opp ≤ 1 / 10
          · rw [max_eq_left hyt]; exact hgap_10
          · rw [max_eq_right (by linarith only [hyt])]
            unfold eV aV α
            rw [p1_zero, p1_eq_right (by linarith only [hyt]),
                show (1 : ℝ) / 2 * (3 / 5 - opp) + 1 / 2 * opp = 3 / 10 by ring,
                p2v_eq_right le_rfl, p2v_eq_left (by linarith only [hyt])]
            nlinarith only [hopp_ge, hyt]
        have hle := eV_le_max_big (opp := opp) hz_hi hz_lt73.le
        have hle' : eV z opp ≤ eV 0 opp - 1 / 10000 :=
          le_trans hle (max_le (max_le hgap_10 hgap_73) hgap_mid)
        linarith only [hle', hb0.2.2.1, hbz.2.2.2, hgt]
      · have hne0 : z ≠ 0 := by intro hz0; subst hz0; exact lt_irrefl _ hgt
        exact var_br_not_small_of_ge_12 φ ystar (fun _ => 0) (fun _ => 1) i z
          hystar_bounds (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩)
          (by linarith [hopp_ge]) (lt_of_le_of_ne hzf.1 (Ne.symm hne0)) (lt_of_not_ge hz_hi).le hgt.le
  refine ⟨ystar, fun _ => 0, fun _ => 1, ?_⟩
  exact sat_clause_assignment_ne φ σ hsat ystar
    (fun i => (hystar_bounds i).1)
    hystar_le
    (fun k => by simp [ystar, toY]; exact le_trans (by norm_num) (htstar_lo k))
    (fun k => by simp [ystar, toY])
    hVbr

/-- **Main Theorem (unconditional):** A 3-CNF formula `φ` (with `n` variables and `m` clauses)
    is satisfiable if and only if the polynomial-size fire sale game `G(φ)` (with fixed
    `α = 1/100000 ∈ (0, 1)`, shared leverage limit `λ = 2 > 1`, and continuous strictly increasing
    concave piecewise-linear prices `p1, p2v, p2c, p3`) admits a pure Nash equilibrium. -/
theorem sat_iff_exists_ne {n m : ℕ} (φ : Formula n m) :
    satisfiable φ ↔ ∃ yV yP yQ, isGameNE φ yV yP yQ :=
  ⟨sat_implies_exists_ne φ, fun ⟨yV, yP, yQ, hNE⟩ =>
    exists_ne_implies_sat φ yV yP yQ hNE (var_dichotomy φ yV yP yQ hNE)⟩

/-! ### 7. General Fire Sale Game Structure (arXiv:2206.14429v3, Section 2.1)

The definitions stand in the namespace `FireSale`. We construct `reductionGame φ` as an element of `Game (Agent n m) (Asset n m)`,
prove `Valid`, `α ∈ (0, 1)`, `p_j(1) > 0`, and `ConcaveOn` for every asset price, prove
`reductionGame_nash_iff_isGameNE`, and restate the final theorem directly on `Game.Nash`. -/

/-- The data of a fire sale game: agents `N`, liquid assets `M`. -/
structure Game (N M : Type) where
  /-- illiquid assets of each agent -/
  aI : N → ℝ
  /-- liabilities of each agent -/
  l : N → ℝ
  /-- holding of asset `j` by agent `i` before any sale -/
  x : N → M → ℝ
  /-- price of asset `j` as a function of the amount that has not been sold -/
  p : M → ℝ → ℝ
  /-- implementation shortfall: share of a sale that is paid at the price after the sales -/
  α : ℝ
  /-- largest leverage allowed -/
  lam : ℝ

section GeneralGame
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]

/-- The conditions of the paper on the data. (The price before sales is `p j 1`.) -/
structure Game.Valid (g : Game N M) : Prop where
  aI_pos : ∀ i, 0 < g.aI i
  l_nonneg : ∀ i, 0 ≤ g.l i
  x_mem : ∀ i j, g.x i j ∈ Set.Icc (0 : ℝ) 1
  x_sum : ∀ j, ∑ i, g.x i j = 1
  p_zero : ∀ j, g.p j 0 = 0
  p_cont : ∀ j, ContinuousOn (g.p j) (Set.Icc 0 1)
  p_mono : ∀ j, StrictMonoOn (g.p j) (Set.Icc 0 1)
  α_mem : g.α ∈ Set.Icc (0 : ℝ) 1
  lam_gt : 1 < g.lam

/-- Amount of asset `j` that has not been sold when agent `i` keeps the share `y i`. -/
def Game.kept (g : Game N M) (y : N → ℝ) (j : M) : ℝ := ∑ i, y i * g.x i j

/-- Price of asset `j` after the sales. -/
def Game.price (g : Game N M) (y : N → ℝ) (j : M) : ℝ := g.p j (g.kept y j)

/-- Value of the remaining asset holdings of agent `i`: `a_i(y)`. -/
def Game.assets (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  g.aI i + y i * ∑ j, g.x i j * g.price y j

/-- Revenue of agent `i` from her sales: `Δ_i(y)`. -/
def Game.revenue (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  (1 - y i) * ∑ j, g.x i j * ((1 - g.α) * g.p j 1 + g.α * g.price y j)

/-- Equity `e_i(y)`. -/
def Game.equity (g : Game N M) (y : N → ℝ) (i : N) : ℝ :=
  g.assets y i + g.revenue y i - g.l i

/-- Positive equity, and leverage (assets over equity) at most `lam`. -/
def Game.Allowed (g : Game N M) (y : N → ℝ) (i : N) : Prop :=
  0 < g.equity y i ∧ g.assets y i / g.equity y i ≤ g.lam

open Classical in
/-- Utility `u_i(y)`: minus infinity if the agent keeps something and is not allowed to,
otherwise her equity. -/
noncomputable def Game.utility (g : Game N M) (y : N → ℝ) (i : N) : EReal :=
  if y i ≠ 0 ∧ ¬ g.Allowed y i then ⊥ else ((g.equity y i : ℝ) : EReal)

/-- Nash equilibrium (Section 2.1). -/
def Game.Nash (g : Game N M) (y : N → ℝ) : Prop :=
  ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, g.utility (Function.update y i s) i ≤ g.utility y i

/-- Characterization of `Game.Nash` in terms of feasibility and real equity maximization. -/
lemma Game.nash_iff_real (g : Game N M) (y : N → ℝ) :
    g.Nash y ↔ ∀ i,
      (y i ∈ Set.Icc (0 : ℝ) 1 ∧ (y i = 0 ∨ g.Allowed y i)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (s = 0 ∨ g.Allowed (Function.update y i s) i) →
        g.equity (Function.update y i s) i ≤ g.equity y i := by
  classical
  constructor
  · intro hN i
    have hi := hN i
    have h0_nbot : g.utility (Function.update y i 0) i ≠ ⊥ := by
      unfold Game.utility
      rw [if_neg (by simp)]
      exact EReal.coe_ne_bot _
    have hy_nbot : g.utility y i ≠ ⊥ := by
      intro hbot
      have := hi.2 0 ⟨le_rfl, zero_le_one⟩
      rw [hbot] at this
      exact h0_nbot (le_bot_iff.mp this)
    have hallow : y i = 0 ∨ g.Allowed y i := by
      by_contra hnot
      push_neg at hnot
      apply hy_nbot
      unfold Game.utility
      rw [if_pos hnot]
    refine ⟨⟨hi.1, hallow⟩, fun s hs hsf => ?_⟩
    have hle := hi.2 s hs
    have huy : g.utility y i = ((g.equity y i : ℝ) : EReal) := by
      unfold Game.utility
      rw [if_neg (by rintro ⟨h1, h2⟩; exact hallow.elim h1 h2)]
    have hus : g.utility (Function.update y i s) i = ((g.equity (Function.update y i s) i : ℝ) : EReal) := by
      unfold Game.utility
      rw [if_neg (by simp only [Function.update_self]; rintro ⟨h1, h2⟩; exact hsf.elim h1 h2)]
    rw [huy, hus] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · intro h i
    rcases h i with ⟨⟨hyi, hallow⟩, hmax⟩
    refine ⟨hyi, fun s hs => ?_⟩
    have huy : g.utility y i = ((g.equity y i : ℝ) : EReal) := by
      unfold Game.utility
      rw [if_neg (by rintro ⟨h1, h2⟩; exact hallow.elim h1 h2)]
    rw [huy]
    by_cases hsf : s = 0 ∨ g.Allowed (Function.update y i s) i
    · have hus : g.utility (Function.update y i s) i = ((g.equity (Function.update y i s) i : ℝ) : EReal) := by
        unfold Game.utility
        rw [if_neg (by simp only [Function.update_self]; rintro ⟨h1, h2⟩; exact hsf.elim h1 h2)]
      rw [hus]
      exact EReal.coe_le_coe_iff.mpr (hmax s hs hsf)
    · push_neg at hsf
      have hus : g.utility (Function.update y i s) i = ⊥ := by
        unfold Game.utility
        rw [if_pos (by simp only [Function.update_self]; exact hsf)]
      rw [hus]; exact bot_le

end GeneralGame

/-- Agent type of the reduction game `G(φ)`: `2n + 2m` agents. -/
inductive Agent (n m : ℕ) : Type
  | var (k : Fin n) (pos : Bool)
  | clauseP (r : Fin m)
  | clauseQ (r : Fin m)
  deriving DecidableEq

/-- Asset type of the reduction game `G(φ)`: `3n + 3m` assets. -/
inductive Asset (n m : ℕ) : Type
  | privB (k : Fin n) (pos : Bool)
  | sharedA (k : Fin n)
  | g1 (r : Fin m)
  | g2 (r : Fin m)
  | g3 (r : Fin m)
  deriving DecidableEq

def agentEquiv (n m : ℕ) : Agent n m ≃ (Fin n × Bool) ⊕ (Fin m ⊕ Fin m) where
  toFun
    | .var k p => Sum.inl (k, p)
    | .clauseP r => Sum.inr (Sum.inl r)
    | .clauseQ r => Sum.inr (Sum.inr r)
  invFun
    | Sum.inl (k, p) => .var k p
    | Sum.inr (Sum.inl r) => .clauseP r
    | Sum.inr (Sum.inr r) => .clauseQ r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨k, p⟩ | r | r <;> rfl

def assetEquiv (n m : ℕ) : Asset n m ≃ ((Fin n × Bool) ⊕ Fin n) ⊕ (Fin m ⊕ (Fin m ⊕ Fin m)) where
  toFun
    | .privB k p => Sum.inl (Sum.inl (k, p))
    | .sharedA k => Sum.inl (Sum.inr k)
    | .g1 r => Sum.inr (Sum.inl r)
    | .g2 r => Sum.inr (Sum.inr (Sum.inl r))
    | .g3 r => Sum.inr (Sum.inr (Sum.inr r))
  invFun
    | Sum.inl (Sum.inl (k, p)) => .privB k p
    | Sum.inl (Sum.inr k) => .sharedA k
    | Sum.inr (Sum.inl r) => .g1 r
    | Sum.inr (Sum.inr (Sum.inl r)) => .g2 r
    | Sum.inr (Sum.inr (Sum.inr r)) => .g3 r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨k, p⟩ | k) | (r | r | r) <;> rfl

instance instFintypeAgent (n m : ℕ) : Fintype (Agent n m) :=
  Fintype.ofEquiv _ (agentEquiv n m).symm

instance instFintypeAsset (n m : ℕ) : Fintype (Asset n m) :=
  Fintype.ofEquiv _ (assetEquiv n m).symm

/-- Predicate: literal agent `(k, pos)` occurs in clause `r` of `φ`. -/
def inClause {n m : ℕ} (φ : Formula n m) (r : Fin m) (k : Fin n) (pos : Bool) : Prop :=
  (φ.clauses r).1 = ⟨k, pos⟩ ∨ (φ.clauses r).2.1 = ⟨k, pos⟩ ∨ (φ.clauses r).2.2 = ⟨k, pos⟩

instance instDecidableInClause {n m : ℕ} (φ : Formula n m) (r : Fin m) (k : Fin n) (pos : Bool) :
    Decidable (inClause φ r k pos) := by
  unfold inClause; infer_instance

/-- The polynomial-size fire sale game `G(φ)` as an instance of the general Section 2.1 `Game`. -/
def reductionGame {n m : ℕ} (φ : Formula n m) : Game (Agent n m) (Asset n m) where
  aI
    | .var _ _ => 750
    | .clauseP _ => 750 * cscale m
    | .clauseQ _ => 11850 * cscale m
  l
    | .var _ _ => 700
    | .clauseP _ => 600 * cscale m
    | .clauseQ _ => 11000 * cscale m
  x i j := match i, j with
    | .var k p, .privB k' p' => if k = k' ∧ p = p' then 1 else 0
    | .var k _, .sharedA k' => if k = k' then 1 / 2 else 0
    | .var k p, .g2 r => if inClause φ r k p then 1 / 10 else 0
    | .clauseP r, .g1 r' => if r = r' then 1 else 0
    | .clauseP r, .g2 r' => if r = r' then 1 / 2 else 0
    | .clauseQ r, .g2 r' => if r = r' then 1 / 5 else 0
    | .clauseQ r, .g3 r' => if r = r' then 1 else 0
    | _, _ => 0
  p
    | .privB _ _ => p1
    | .sharedA _ => p2v
    | .g1 _ => fun t => cscale m * p1 t
    | .g2 _ => fun t => cscale m * p2c t
    | .g3 _ => fun t => cscale m * p3 t
  α := α
  lam := lam

/-- Sum helper over `Agent n m` splitting into variable agents, `P_r`, and `Q_r`. -/
lemma sum_agent {n m : ℕ} (f : Agent n m → ℝ) :
    (∑ i : Agent n m, f i) =
    (∑ p : Fin n × Bool, f (.var p.1 p.2)) +
    (∑ r : Fin m, f (.clauseP r)) +
    (∑ r : Fin m, f (.clauseQ r)) := by
  rw [show (∑ i : Agent n m, f i) = ∑ s : (Fin n × Bool) ⊕ (Fin m ⊕ Fin m), f ((agentEquiv n m).symm s) from
    Fintype.sum_equiv (agentEquiv n m) f (fun s => f ((agentEquiv n m).symm s)) (fun i => by simp)]
  simp only [Fintype.sum_sum_type, agentEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- Sum helper over `Asset n m` splitting into `privB`, `sharedA`, `g1`, `g2`, `g3`. -/
lemma sum_asset {n m : ℕ} (f : Asset n m → ℝ) :
    (∑ j : Asset n m, f j) =
    (∑ p : Fin n × Bool, f (.privB p.1 p.2)) +
    (∑ k : Fin n, f (.sharedA k)) +
    (∑ r : Fin m, f (.g1 r)) +
    (∑ r : Fin m, f (.g2 r)) +
    (∑ r : Fin m, f (.g3 r)) := by
  rw [show (∑ j : Asset n m, f j) =
      ∑ s : ((Fin n × Bool) ⊕ Fin n) ⊕ (Fin m ⊕ (Fin m ⊕ Fin m)), f ((assetEquiv n m).symm s) from
    Fintype.sum_equiv (assetEquiv n m) f (fun s => f ((assetEquiv n m).symm s)) (fun j => by simp)]
  simp only [Fintype.sum_sum_type, assetEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- Exact sum of any function over the three distinct literals occurring in clause `r`. -/
lemma sum_inClause {n m : ℕ} (φ : Formula n m) (r : Fin m) (g : Fin n × Bool → ℝ) :
    (∑ p : Fin n × Bool, if inClause φ r p.1 p.2 then g p else 0) =
    g ((φ.clauses r).1.var, (φ.clauses r).1.pos) +
    g ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos) +
    g ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos) := by
  set p1' : Fin n × Bool := ((φ.clauses r).1.var, (φ.clauses r).1.pos)
  set p2' : Fin n × Bool := ((φ.clauses r).2.1.var, (φ.clauses r).2.1.pos)
  set p3' : Fin n × Bool := ((φ.clauses r).2.2.var, (φ.clauses r).2.2.pos)
  have hd := φ.distinct r
  have h12 : p1' ≠ p2' := by
    intro h; apply hd.1; cases h1 : (φ.clauses r).1; cases h2 : (φ.clauses r).2.1
    simp only [p1', p2', h1, h2, Prod.mk.injEq] at h; exact congrArg₂ Lit.mk h.1 h.2
  have h13 : p1' ≠ p3' := by
    intro h; apply hd.2.1; cases h1 : (φ.clauses r).1; cases h3 : (φ.clauses r).2.2
    simp only [p1', p3', h1, h3, Prod.mk.injEq] at h; exact congrArg₂ Lit.mk h.1 h.2
  have h23 : p2' ≠ p3' := by
    intro h; apply hd.2.2; cases h2 : (φ.clauses r).2.1; cases h3 : (φ.clauses r).2.2
    simp only [p2', p3', h2, h3, Prod.mk.injEq] at h; exact congrArg₂ Lit.mk h.1 h.2
  have hfilter : (Finset.univ.filter fun p : Fin n × Bool => inClause φ r p.1 p.2) =
      {p1', p2', p3'} := by
    ext ⟨k, b⟩
    have hlit : ∀ ℓ : Lit n, ({ var := k, pos := b } : Lit n) = ℓ ↔ k = ℓ.var ∧ b = ℓ.pos :=
      fun ⟨_, _⟩ => by simp [Lit.mk.injEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inClause,
      Finset.mem_insert, Finset.mem_singleton, p1', p2', p3', Prod.mk.injEq, eq_comm (a := (φ.clauses r).1),
      eq_comm (a := (φ.clauses r).2.1), eq_comm (a := (φ.clauses r).2.2), hlit]
  rw [← Finset.sum_filter, hfilter]
  rw [Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
  ring

private lemma p1_cont' : Continuous p1 :=
  (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
private lemma p2v_cont' : Continuous p2v :=
  (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
private lemma p2c_cont' : Continuous p2c :=
  (continuous_const.mul continuous_id).min (continuous_const.add (continuous_const.mul continuous_id))
private lemma p3_cont' : Continuous p3 :=
  continuous_const.mul continuous_id

/-- **Admissibility:** `reductionGame φ` satisfies every condition of Section 2.1. -/
theorem reductionGame_valid {n m : ℕ} (φ : Formula n m) : (reductionGame φ).Valid where
  aI_pos i := by
    have hc := cscale_pos m
    cases i <;> dsimp [reductionGame] <;> positivity
  l_nonneg i := by
    have hc := cscale_pos m
    cases i <;> dsimp [reductionGame] <;> positivity
  x_mem i j := by
    cases i <;> cases j <;> dsimp [reductionGame] <;> (try split_ifs) <;> norm_num
  x_sum j := by
    cases j with
    | privB k p =>
      rw [sum_agent]
      simp only [reductionGame, Finset.sum_const_zero, add_zero]
      have : (∑ q : Fin n × Bool, if q.1 = k ∧ q.2 = p then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (k, p)]
        · simp
        · intro q _ hq; rw [if_neg (by rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2))]
        · simp
      exact this
    | sharedA k =>
      rw [sum_agent]
      simp only [reductionGame, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · simp
    | g1 r =>
      rw [sum_agent]
      simp only [reductionGame, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single r] <;> simp
    | g2 r =>
      rw [sum_agent]
      dsimp only [reductionGame]
      rw [sum_inClause φ r (fun _ => (1 / 10 : ℝ))]
      have hP : (∑ r' : Fin m, if r' = r then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single r] <;> simp
      have hQ : (∑ r' : Fin m, if r' = r then (1 / 5 : ℝ) else 0) = 1 / 5 := by
        rw [Finset.sum_eq_single r] <;> simp
      rw [hP, hQ]; norm_num
    | g3 r =>
      rw [sum_agent]
      simp only [reductionGame, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single r] <;> simp
  p_zero j := by
    cases j <;> dsimp [reductionGame] <;> simp [p1_zero, p2v_zero, p2c_zero, p3_zero]
  p_cont j := by
    cases j <;> dsimp [reductionGame]
    · exact p1_cont'.continuousOn
    · exact p2v_cont'.continuousOn
    · exact (continuous_const.mul p1_cont').continuousOn
    · exact (continuous_const.mul p2c_cont').continuousOn
    · exact (continuous_const.mul p3_cont').continuousOn
  p_mono j := by
    have hc := cscale_pos m
    cases j <;> dsimp [reductionGame]
    · exact p1_strictMono.strictMonoOn _
    · exact p2v_strictMono.strictMonoOn _
    · intro a _ b _ hab; exact mul_lt_mul_of_pos_left (p1_strictMono hab) hc
    · intro a _ b _ hab; exact mul_lt_mul_of_pos_left (p2c_strictMono hab) hc
    · intro a _ b _ hab; exact mul_lt_mul_of_pos_left (p3_strictMono hab) hc
  α_mem := ⟨α_pos.le, α_lt_one.le⟩
  lam_gt := lam_gt_one

/-- `α` lies strictly in `(0, 1)` (in fact fixed at `1 / 100000`). -/
theorem reductionGame_alpha_mem_Ioo {n m : ℕ} (φ : Formula n m) :
    (reductionGame φ).α ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨α_pos, α_lt_one⟩

/-- Every asset price before sales is strictly positive: `p_j(1) > 0`. -/
theorem reductionGame_p_one_pos {n m : ℕ} (φ : Formula n m) (j : Asset n m) :
    0 < (reductionGame φ).p j 1 := by
  have hc := cscale_pos m
  cases j <;> dsimp [reductionGame]
  · rw [p1_one]; norm_num
  · rw [p2v_one]; norm_num
  · rw [p1_one]; positivity
  · rw [p2c_one]; positivity
  · rw [p3_one]; positivity

/-- Every asset price function in `reductionGame φ` is concave on `[0, 1]`. -/
theorem reductionGame_prices_concave {n m : ℕ} (φ : Formula n m) (j : Asset n m) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ((reductionGame φ).p j) := by
  have hc : 0 ≤ cscale m := (cscale_pos m).le
  cases j <;> dsimp [reductionGame]
  · exact p1_concave.subset (Set.subset_univ _) (convex_Icc 0 1)
  · exact p2v_concave.subset (Set.subset_univ _) (convex_Icc 0 1)
  · exact (p1_concave.smul hc).subset (Set.subset_univ _) (convex_Icc 0 1)
  · exact (p2c_concave.smul hc).subset (Set.subset_univ _) (convex_Icc 0 1)
  · exact (p3_concave.smul hc).subset (Set.subset_univ _) (convex_Icc 0 1)

/-! #### Exact bridge: `(reductionGame φ).Nash y ↔ isGameNE φ yV yP yQ` -/

private lemma kept_privB {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) (k : Fin n) (p : Bool) :
    (reductionGame φ).kept y (.privB k p) = y (.var k p) := by
  unfold Game.kept; rw [sum_agent]
  simp only [reductionGame, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (k, p)]
  · simp
  · intro q _ hq; rw [if_neg (by rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2))]; ring
  · simp

private lemma kept_sharedA {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) (k : Fin n) :
    (reductionGame φ).kept y (.sharedA k) = 1 / 2 * y (.var k true) + 1 / 2 * y (.var k false) := by
  unfold Game.kept; rw [sum_agent]
  simp only [reductionGame, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp; ring
  · intro k' _ hk'; simp [hk']
  · simp

private lemma kept_g1 {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) (r : Fin m) :
    (reductionGame φ).kept y (.g1 r) = y (.clauseP r) := by
  unfold Game.kept; rw [sum_agent]
  simp only [reductionGame, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'; rw [if_neg hr']; ring
  · simp

private lemma kept_g2 {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) (r : Fin m) :
    (reductionGame φ).kept y (.g2 r) =
    1 / 2 * y (.clauseP r) + 1 / 5 * y (.clauseQ r) +
    clauseS φ (fun i => y (.var i.1 i.2)) r := by
  unfold Game.kept; rw [sum_agent]
  dsimp only [reductionGame]
  have hV : (∑ p : Fin n × Bool, y (.var p.1 p.2) * if inClause φ r p.1 p.2 then (1 / 10 : ℝ) else 0) =
      clauseS φ (fun i => y (.var i.1 i.2)) r := by
    have : ∀ p : Fin n × Bool,
        y (.var p.1 p.2) * (if inClause φ r p.1 p.2 then (1 / 10 : ℝ) else 0) =
        if inClause φ r p.1 p.2 then y (.var p.1 p.2) * (1 / 10) else 0 := by
      intro p; split_ifs <;> ring
    simp_rw [this]
    rw [sum_inClause φ r (fun p => y (.var p.1 p.2) * (1 / 10))]
    unfold clauseS; ring
  have hP : (∑ r' : Fin m, y (.clauseP r') * if r' = r then (1 / 2 : ℝ) else 0) =
      1 / 2 * y (.clauseP r) := by
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro r' _ hr'; rw [if_neg hr']; ring
    · simp
  have hQ : (∑ r' : Fin m, y (.clauseQ r') * if r' = r then (1 / 5 : ℝ) else 0) =
      1 / 5 * y (.clauseQ r) := by
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro r' _ hr'; rw [if_neg hr']; ring
    · simp
  rw [hV, hP, hQ]; ring

private lemma kept_g3 {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) (r : Fin m) :
    (reductionGame φ).kept y (.g3 r) = y (.clauseQ r) := by
  unfold Game.kept; rw [sum_agent]
  simp only [reductionGame, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'; rw [if_neg hr']; ring
  · simp

private lemma update_var_kept_g2 {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ)
    (k : Fin n) (p : Bool) (z : ℝ) (r : Fin m) :
    (reductionGame φ).kept (Function.update y (.var k p) z) (.g2 r) =
    1 / 2 * y (.clauseP r) + 1 / 5 * y (.clauseQ r) +
    clauseS φ (Function.update (fun i : Fin n × Bool => y (.var i.1 i.2)) (k, p) z) r := by
  rw [kept_g2]
  have hPne : (Agent.clauseP r : Agent n m) ≠ .var k p := fun h => by cases h
  have hQne : (Agent.clauseQ r : Agent n m) ≠ .var k p := fun h => by cases h
  rw [Function.update_of_ne hPne, Function.update_of_ne hQne]
  congr 1; unfold clauseS; congr 1
  dsimp only
  have hupd : ∀ ℓ : Lit n,
      Function.update y (.var k p) z (.var ℓ.var ℓ.pos) =
      Function.update (fun i : Fin n × Bool => y (.var i.1 i.2)) (k, p) z (ℓ.var, ℓ.pos) := by
    intro ℓ; by_cases h : (ℓ.var, ℓ.pos) = (k, p)
    · rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]; simp
    · have h' : (Agent.var ℓ.var ℓ.pos : Agent n m) ≠ .var k p := by
        intro heq; cases heq; exact h rfl
      rw [Function.update_of_ne h', Function.update_of_ne h]
  rw [hupd, hupd, hupd]

private lemma reductionGame_fe_var {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ)
    (k : Fin n) (p : Bool) (z : ℝ) :
    let y' := Function.update y (.var k p) z
    (reductionGame φ).assets y' (.var k p) =
      (isVarFE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) z).1 ∧
    (reductionGame φ).equity y' (.var k p) =
      (isVarFE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) z).2 := by
  intro y'
  have hshared : 1 / 2 * y' (.var k true) + 1 / 2 * y' (.var k false) =
      1 / 2 * z + 1 / 2 * y (.var k (!p)) := by
    cases p <;> simp [y', Function.update_self, Function.update_of_ne] <;> ring
  have hA : (reductionGame φ).assets y' (.var k p) =
      (isVarFE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) z).1 := by
    unfold Game.assets Game.price
    rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.var k p) (.privB q.1 q.2) *
          (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2))) =
        p1 z := by
      rw [Finset.sum_eq_single (k, p)]
      · change (if k = k ∧ p = p then (1 : ℝ) else 0) * p1 ((reductionGame φ).kept y' (.privB k p)) = _
        rw [if_pos ⟨rfl, rfl⟩, kept_privB]; simp [y']
      · intro q _ hq; dsimp only [reductionGame]
        rw [if_neg (by rintro ⟨h1, h2⟩; exact hq (Prod.ext h1.symm h2.symm))]; ring
      · simp
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.var k p) (.sharedA k') *
          (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k'))) =
        1 / 2 * p2v (1 / 2 * z + 1 / 2 * y (.var k (!p))) := by
      rw [Finset.sum_eq_single k]
      · change (if k = k then (1 / 2 : ℝ) else 0) * p2v ((reductionGame φ).kept y' (.sharedA k)) = _
        rw [if_pos rfl, kept_sharedA, hshared]
      · intro k' _ hk'; dsimp only [reductionGame]; rw [if_neg (Ne.symm hk')]; ring
      · simp
    have hG1 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g1 r) *
          (reductionGame φ).p (.g1 r) ((reductionGame φ).kept y' (.g1 r))) = 0 := by
      apply Finset.sum_eq_zero; intro r _; change (0 : ℝ) * _ = 0; ring
    have hG3 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g3 r) *
          (reductionGame φ).p (.g3 r) ((reductionGame φ).kept y' (.g3 r))) = 0 := by
      apply Finset.sum_eq_zero; intro r _; change (0 : ℝ) * _ = 0; ring
    have hG2 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g2 r) *
          (reductionGame φ).p (.g2 r) ((reductionGame φ).kept y' (.g2 r))) =
        ∑ r : Fin m, if inClause φ r k p
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * y (.clauseQ r) +
            clauseS φ (Function.update (fun i : Fin n × Bool => y (.var i.1 i.2)) (k, p) z) r)
          else 0 := by
      apply Finset.sum_congr rfl; intro r _
      change (if inClause φ r k p then (1 / 10 : ℝ) else 0) * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r))) = _
      split_ifs
      · rw [update_var_kept_g2]; ring
      · ring
    rw [hB, hS, hG1, hG2, hG3]
    simp only [y', Function.update_self, isVarFE, inClause, litOfIdx, reductionGame]
    ring
  have hR : (reductionGame φ).revenue y' (.var k p) =
      (1 - z) * ((1 - α) * 10 + α * p1 z +
        1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * y (.var k (!p))))) +
      (1 - z) * ((1 - α) * (∑ r : Fin m, if inClause φ r k p then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
        α * (∑ r : Fin m, if inClause φ r k p
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * y (.clauseQ r) +
            clauseS φ (Function.update (fun i : Fin n × Bool => y (.var i.1 i.2)) (k, p) z) r)
          else 0)) := by
    unfold Game.revenue Game.price
    rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.var k p) (.privB q.1 q.2) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.privB q.1 q.2) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2)))) =
        (1 - α) * 10 + α * p1 z := by
      rw [Finset.sum_eq_single (k, p)]
      · change (if k = k ∧ p = p then (1 : ℝ) else 0) *
          ((1 - α) * p1 1 + α * p1 ((reductionGame φ).kept y' (.privB k p))) = _
        rw [if_pos ⟨rfl, rfl⟩, kept_privB, p1_one]; simp [y']
      · intro q _ hq; dsimp only [reductionGame]
        rw [if_neg (by rintro ⟨h1, h2⟩; exact hq (Prod.ext h1.symm h2.symm))]; ring
      · simp
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.var k p) (.sharedA k') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.sharedA k') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k')))) =
        1 / 2 * ((1 - α) * 1000 + α * p2v (1 / 2 * z + 1 / 2 * y (.var k (!p)))) := by
      rw [Finset.sum_eq_single k]
      · change (if k = k then (1 / 2 : ℝ) else 0) *
          ((1 - α) * p2v 1 + α * p2v ((reductionGame φ).kept y' (.sharedA k))) = _
        rw [if_pos rfl, kept_sharedA, hshared, p2v_one]
      · intro k' _ hk'; dsimp only [reductionGame]; rw [if_neg (Ne.symm hk')]; ring
      · simp
    have hG1 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g1 r) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g1 r) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g1 r) ((reductionGame φ).kept y' (.g1 r)))) = 0 := by
      apply Finset.sum_eq_zero; intro r _; change (0 : ℝ) * _ = 0; ring
    have hG3 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g3 r) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g3 r) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g3 r) ((reductionGame φ).kept y' (.g3 r)))) = 0 := by
      apply Finset.sum_eq_zero; intro r _; change (0 : ℝ) * _ = 0; ring
    have hG2 : (∑ r : Fin m, (reductionGame φ).x (.var k p) (.g2 r) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g2 r) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g2 r) ((reductionGame φ).kept y' (.g2 r)))) =
        (1 - α) * (∑ r : Fin m, if inClause φ r k p then (1 / 10 : ℝ) * cscale m * 1000 else 0) +
        α * (∑ r : Fin m, if inClause φ r k p
          then (1 / 10 : ℝ) * cscale m * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * y (.clauseQ r) +
            clauseS φ (Function.update (fun i : Fin n × Bool => y (.var i.1 i.2)) (k, p) z) r)
          else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      change (if inClause φ r k p then (1 / 10 : ℝ) else 0) *
          ((1 - α) * (cscale m * p2c 1) + α * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r)))) = _
      split_ifs
      · rw [update_var_kept_g2, p2c_one]; ring
      · ring
    rw [hB, hS, hG1, hG2, hG3]
    simp only [y', Function.update_self, reductionGame]
    ring
  refine ⟨hA, ?_⟩
  unfold Game.equity
  rw [hA, hR]
  dsimp only [reductionGame, isVarFE, inClause, litOfIdx]
  ring

private lemma reductionGame_fe_clauseP {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ)
    (r : Fin m) (z : ℝ) :
    let y' := Function.update y (.clauseP r) z
    let S := clauseS φ (fun i => y (.var i.1 i.2)) r
    (reductionGame φ).assets y' (.clauseP r) = cscale m * aP z (y (.clauseQ r)) S ∧
    (reductionGame φ).equity y' (.clauseP r) = cscale m * eP z (y (.clauseQ r)) S := by
  intro y' S
  have hS_eq : clauseS φ (fun i => y' (.var i.1 i.2)) r = S := by
    unfold clauseS S; dsimp only
    have hne : ∀ (k : Fin n) (p : Bool), (Agent.var k p : Agent n m) ≠ .clauseP r := fun _ _ h => by cases h
    rw [show y' (.var (φ.clauses r).1.var (φ.clauses r).1.pos) = y (.var (φ.clauses r).1.var (φ.clauses r).1.pos)
          from Function.update_of_ne (hne _ _) _ _,
        show y' (.var (φ.clauses r).2.1.var (φ.clauses r).2.1.pos) = y (.var (φ.clauses r).2.1.var (φ.clauses r).2.1.pos)
          from Function.update_of_ne (hne _ _) _ _,
        show y' (.var (φ.clauses r).2.2.var (φ.clauses r).2.2.pos) = y (.var (φ.clauses r).2.2.var (φ.clauses r).2.2.pos)
          from Function.update_of_ne (hne _ _) _ _]
    rfl
  have hg2 : (reductionGame φ).kept y' (.g2 r) = 1 / 2 * z + 1 / 5 * y (.clauseQ r) + S := by
    rw [kept_g2, hS_eq]
    have hQne : (Agent.clauseQ r : Agent n m) ≠ .clauseP r := fun h => by cases h
    rw [show y' (.clauseP r) = z from Function.update_self _ _ _,
        show y' (.clauseQ r) = y (.clauseQ r) from Function.update_of_ne hQne _ _]
  have hg1 : (reductionGame φ).kept y' (.g1 r) = z := by
    rw [kept_g1]; exact Function.update_self _ _ _
  have hA : (reductionGame φ).assets y' (.clauseP r) = cscale m * aP z (y (.clauseQ r)) S := by
    unfold Game.assets Game.price; rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.clauseP r) (.privB q.1 q.2) *
          (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2))) = 0 := by
      apply Finset.sum_eq_zero; intro q _; change (0 : ℝ) * _ = 0; ring
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.clauseP r) (.sharedA k') *
          (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k'))) = 0 := by
      apply Finset.sum_eq_zero; intro k' _; change (0 : ℝ) * _ = 0; ring
    have h3 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g3 r') *
          (reductionGame φ).p (.g3 r') ((reductionGame φ).kept y' (.g3 r'))) = 0 := by
      apply Finset.sum_eq_zero; intro r' _; change (0 : ℝ) * _ = 0; ring
    have h1 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g1 r') *
          (reductionGame φ).p (.g1 r') ((reductionGame φ).kept y' (.g1 r'))) =
        cscale m * p1 z := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 : ℝ) else 0) * (cscale m * p1 ((reductionGame φ).kept y' (.g1 r))) = _
        rw [if_pos rfl, hg1]; ring
      · intro r' _ hr'; change (if r = r' then (1 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    have h2 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g2 r') *
          (reductionGame φ).p (.g2 r') ((reductionGame φ).kept y' (.g2 r'))) =
        cscale m * (1 / 2 * p2c (1 / 2 * z + 1 / 5 * y (.clauseQ r) + S)) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 / 2 : ℝ) else 0) * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r))) = _
        rw [if_pos rfl, hg2]; ring
      · intro r' _ hr'; change (if r = r' then (1 / 2 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    rw [hB, hS, h1, h2, h3]
    simp only [y', Function.update_self, reductionGame, aP]; ring
  have hR : (reductionGame φ).revenue y' (.clauseP r) =
      cscale m * ((1 - z) * ((1 - α) * 10 + α * p1 z +
        1 / 2 * ((1 - α) * 1000 + α * p2c (1 / 2 * z + 1 / 5 * y (.clauseQ r) + S)))) := by
    unfold Game.revenue Game.price; rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.clauseP r) (.privB q.1 q.2) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.privB q.1 q.2) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2)))) = 0 := by
      apply Finset.sum_eq_zero; intro q _; change (0 : ℝ) * _ = 0; ring
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.clauseP r) (.sharedA k') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.sharedA k') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k')))) = 0 := by
      apply Finset.sum_eq_zero; intro k' _; change (0 : ℝ) * _ = 0; ring
    have h3 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g3 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g3 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g3 r') ((reductionGame φ).kept y' (.g3 r')))) = 0 := by
      apply Finset.sum_eq_zero; intro r' _; change (0 : ℝ) * _ = 0; ring
    have h1 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g1 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g1 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g1 r') ((reductionGame φ).kept y' (.g1 r')))) =
        cscale m * ((1 - α) * 10 + α * p1 z) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 : ℝ) else 0) * ((1 - α) * (cscale m * p1 1) + α * (cscale m * p1 ((reductionGame φ).kept y' (.g1 r)))) = _
        rw [if_pos rfl, hg1, p1_one]; ring
      · intro r' _ hr'; change (if r = r' then (1 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    have h2 : (∑ r' : Fin m, (reductionGame φ).x (.clauseP r) (.g2 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g2 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g2 r') ((reductionGame φ).kept y' (.g2 r')))) =
        cscale m * (1 / 2 * ((1 - α) * 1000 + α * p2c (1 / 2 * z + 1 / 5 * y (.clauseQ r) + S))) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 / 2 : ℝ) else 0) * ((1 - α) * (cscale m * p2c 1) + α * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r)))) = _
        rw [if_pos rfl, hg2, p2c_one]; ring
      · intro r' _ hr'; change (if r = r' then (1 / 2 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    rw [hB, hS, h1, h2, h3]
    simp only [y', Function.update_self, reductionGame]; ring
  refine ⟨hA, ?_⟩
  unfold Game.equity; rw [hA, hR]; dsimp only [reductionGame, eP]; ring

private lemma reductionGame_fe_clauseQ {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ)
    (r : Fin m) (z : ℝ) :
    let y' := Function.update y (.clauseQ r) z
    let S := clauseS φ (fun i => y (.var i.1 i.2)) r
    (reductionGame φ).assets y' (.clauseQ r) = cscale m * aQ z (y (.clauseP r)) S ∧
    (reductionGame φ).equity y' (.clauseQ r) = cscale m * eQ z (y (.clauseP r)) S := by
  intro y' S
  have hS_eq : clauseS φ (fun i => y' (.var i.1 i.2)) r = S := by
    unfold clauseS S; dsimp only
    have hne : ∀ (k : Fin n) (p : Bool), (Agent.var k p : Agent n m) ≠ .clauseQ r := fun _ _ h => by cases h
    rw [show y' (.var (φ.clauses r).1.var (φ.clauses r).1.pos) = y (.var (φ.clauses r).1.var (φ.clauses r).1.pos)
          from Function.update_of_ne (hne _ _) _ _,
        show y' (.var (φ.clauses r).2.1.var (φ.clauses r).2.1.pos) = y (.var (φ.clauses r).2.1.var (φ.clauses r).2.1.pos)
          from Function.update_of_ne (hne _ _) _ _,
        show y' (.var (φ.clauses r).2.2.var (φ.clauses r).2.2.pos) = y (.var (φ.clauses r).2.2.var (φ.clauses r).2.2.pos)
          from Function.update_of_ne (hne _ _) _ _]
    rfl
  have hg2 : (reductionGame φ).kept y' (.g2 r) = 1 / 2 * y (.clauseP r) + 1 / 5 * z + S := by
    rw [kept_g2, hS_eq]
    have hPne : (Agent.clauseP r : Agent n m) ≠ .clauseQ r := fun h => by cases h
    rw [show y' (.clauseQ r) = z from Function.update_self _ _ _,
        show y' (.clauseP r) = y (.clauseP r) from Function.update_of_ne hPne _ _]
  have hg3 : (reductionGame φ).kept y' (.g3 r) = z := by
    rw [kept_g3]; exact Function.update_self _ _ _
  have hA : (reductionGame φ).assets y' (.clauseQ r) = cscale m * aQ z (y (.clauseP r)) S := by
    unfold Game.assets Game.price; rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.clauseQ r) (.privB q.1 q.2) *
          (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2))) = 0 := by
      apply Finset.sum_eq_zero; intro q _; change (0 : ℝ) * _ = 0; ring
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.clauseQ r) (.sharedA k') *
          (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k'))) = 0 := by
      apply Finset.sum_eq_zero; intro k' _; change (0 : ℝ) * _ = 0; ring
    have h1 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g1 r') *
          (reductionGame φ).p (.g1 r') ((reductionGame φ).kept y' (.g1 r'))) = 0 := by
      apply Finset.sum_eq_zero; intro r' _; change (0 : ℝ) * _ = 0; ring
    have h2 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g2 r') *
          (reductionGame φ).p (.g2 r') ((reductionGame φ).kept y' (.g2 r'))) =
        cscale m * (1 / 5 * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * z + S)) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 / 5 : ℝ) else 0) * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r))) = _
        rw [if_pos rfl, hg2]; ring
      · intro r' _ hr'; change (if r = r' then (1 / 5 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    have h3 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g3 r') *
          (reductionGame φ).p (.g3 r') ((reductionGame φ).kept y' (.g3 r'))) =
        cscale m * p3 z := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 : ℝ) else 0) * (cscale m * p3 ((reductionGame φ).kept y' (.g3 r))) = _
        rw [if_pos rfl, hg3]; ring
      · intro r' _ hr'; change (if r = r' then (1 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    rw [hB, hS, h1, h2, h3]
    simp only [y', Function.update_self, reductionGame, aQ]; ring
  have hR : (reductionGame φ).revenue y' (.clauseQ r) =
      cscale m * ((1 - z) * (1 / 5 * ((1 - α) * 1000 + α * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * z + S)) +
        ((1 - α) * 10000 + α * p3 z))) := by
    unfold Game.revenue Game.price; rw [sum_asset]
    have hB : (∑ q : Fin n × Bool, (reductionGame φ).x (.clauseQ r) (.privB q.1 q.2) *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.privB q.1 q.2) 1 +
           (reductionGame φ).α * (reductionGame φ).p (.privB q.1 q.2) ((reductionGame φ).kept y' (.privB q.1 q.2)))) = 0 := by
      apply Finset.sum_eq_zero; intro q _; change (0 : ℝ) * _ = 0; ring
    have hS : (∑ k' : Fin n, (reductionGame φ).x (.clauseQ r) (.sharedA k') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.sharedA k') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.sharedA k') ((reductionGame φ).kept y' (.sharedA k')))) = 0 := by
      apply Finset.sum_eq_zero; intro k' _; change (0 : ℝ) * _ = 0; ring
    have h1 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g1 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g1 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g1 r') ((reductionGame φ).kept y' (.g1 r')))) = 0 := by
      apply Finset.sum_eq_zero; intro r' _; change (0 : ℝ) * _ = 0; ring
    have h2 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g2 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g2 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g2 r') ((reductionGame φ).kept y' (.g2 r')))) =
        cscale m * (1 / 5 * ((1 - α) * 1000 + α * p2c (1 / 2 * y (.clauseP r) + 1 / 5 * z + S))) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 / 5 : ℝ) else 0) * ((1 - α) * (cscale m * p2c 1) + α * (cscale m * p2c ((reductionGame φ).kept y' (.g2 r)))) = _
        rw [if_pos rfl, hg2, p2c_one]; ring
      · intro r' _ hr'; change (if r = r' then (1 / 5 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    have h3 : (∑ r' : Fin m, (reductionGame φ).x (.clauseQ r) (.g3 r') *
          ((1 - (reductionGame φ).α) * (reductionGame φ).p (.g3 r') 1 +
           (reductionGame φ).α * (reductionGame φ).p (.g3 r') ((reductionGame φ).kept y' (.g3 r')))) =
        cscale m * ((1 - α) * 10000 + α * p3 z) := by
      rw [Finset.sum_eq_single r]
      · change (if r = r then (1 : ℝ) else 0) * ((1 - α) * (cscale m * p3 1) + α * (cscale m * p3 ((reductionGame φ).kept y' (.g3 r)))) = _
        rw [if_pos rfl, hg3, p3_one]; ring
      · intro r' _ hr'; change (if r = r' then (1 : ℝ) else 0) * _ = 0; rw [if_neg (Ne.symm hr')]; ring
      · simp
    rw [hB, hS, h1, h2, h3]
    simp only [y', Function.update_self, reductionGame]; ring
  refine ⟨hA, ?_⟩
  unfold Game.equity; rw [hA, hR]; dsimp only [reductionGame, eQ]; ring

private lemma allowed_iff_le_two {a e : ℝ} :
    (0 < e ∧ a / e ≤ 2) ↔ (0 < e ∧ a ≤ 2 * e) := by
  constructor
  · rintro ⟨he, h⟩; exact ⟨he, (div_le_iff₀ he).mp h⟩
  · rintro ⟨he, h⟩; exact ⟨he, (div_le_iff₀ he).mpr h⟩

/-- **Exact equivalence between the general Section 2.1 Nash equilibrium and `isGameNE`**
    (including exact scaling by `cscale m > 0` for all clause agents). -/
theorem reductionGame_nash_iff_isGameNE {n m : ℕ} (φ : Formula n m) (y : Agent n m → ℝ) :
    (reductionGame φ).Nash y ↔
    isGameNE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) := by
  have hc := cscale_pos m
  have hiff := (reductionGame φ).nash_iff_real y
  rw [hiff]
  have hvar : ∀ (k : Fin n) (p : Bool),
      ((y (.var k p) ∈ Set.Icc (0 : ℝ) 1 ∧ (y (.var k p) = 0 ∨ (reductionGame φ).Allowed y (.var k p))) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.var k p) s) (.var k p)) →
          (reductionGame φ).equity (Function.update y (.var k p) s) (.var k p) ≤ (reductionGame φ).equity y (.var k p))
      ↔
      (feasVar φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) (y (.var k p)) ∧
        ∀ s, feasVar φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) s →
          (isVarFE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) s).2 ≤
          (isVarFE φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) (y (.var k p))).2) := by
    intro k p
    have hfeas_eq : ∀ s : ℝ,
        (s ∈ Set.Icc (0 : ℝ) 1 ∧ (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.var k p) s) (.var k p))) ↔
        feasVar φ (fun i => y (.var i.1 i.2)) (fun r => y (.clauseP r)) (fun r => y (.clauseQ r)) (k, p) s := by
      intro s
      have hfe := reductionGame_fe_var φ y k p s
      unfold Game.Allowed feasVar
      rw [hfe.1, hfe.2]
      change (0 ≤ s ∧ s ≤ 1) ∧ (s = 0 ∨ (0 < _ ∧ _ / _ ≤ 2)) ↔ _
      rw [allowed_iff_le_two, and_assoc]
    have hself := Function.update_eq_self (Agent.var k p) y
    have hfy := hfeas_eq (y (.var k p))
    rw [hself] at hfy
    have hey := reductionGame_fe_var φ y k p (y (.var k p))
    rw [hself] at hey
    constructor
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mp hf, fun s hs => ?_⟩
      have hs' := (hfeas_eq s).mpr hs
      have hle := hm s hs'.1 hs'.2
      rw [(reductionGame_fe_var φ y k p s).2, hey.2] at hle
      exact hle
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mpr hf, fun s hs1 hs2 => ?_⟩
      rw [(reductionGame_fe_var φ y k p s).2, hey.2]
      exact hm s ((hfeas_eq s).mp ⟨hs1, hs2⟩)
  have hP : ∀ r : Fin m,
      ((y (.clauseP r) ∈ Set.Icc (0 : ℝ) 1 ∧ (y (.clauseP r) = 0 ∨ (reductionGame φ).Allowed y (.clauseP r))) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.clauseP r) s) (.clauseP r)) →
          (reductionGame φ).equity (Function.update y (.clauseP r) s) (.clauseP r) ≤ (reductionGame φ).equity y (.clauseP r))
      ↔ isBRP (y (.clauseQ r)) (clauseS φ (fun i => y (.var i.1 i.2)) r) (y (.clauseP r)) := by
    intro r
    have hfeas_eq : ∀ s : ℝ,
        (s ∈ Set.Icc (0 : ℝ) 1 ∧ (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.clauseP r) s) (.clauseP r))) ↔
        feasP s (y (.clauseQ r)) (clauseS φ (fun i => y (.var i.1 i.2)) r) := by
      intro s
      have hfe := reductionGame_fe_clauseP φ y r s
      unfold Game.Allowed feasP
      rw [hfe.1, hfe.2]
      change (0 ≤ s ∧ s ≤ 1) ∧ (s = 0 ∨ (0 < cscale m * _ ∧ cscale m * _ / (cscale m * _) ≤ 2)) ↔ _
      rw [allowed_iff_le_two, mul_pos_iff_of_pos_left hc,
          show 2 * (cscale m * eP s (y (.clauseQ r)) (clauseS φ (fun i => y (.var i.1 i.2)) r)) =
            cscale m * (2 * eP s (y (.clauseQ r)) (clauseS φ (fun i => y (.var i.1 i.2)) r)) by ring,
          mul_le_mul_iff_right₀ hc, and_assoc]
    have hself := Function.update_eq_self (Agent.clauseP r) y
    have hfy := hfeas_eq (y (.clauseP r)); rw [hself] at hfy
    have hey := reductionGame_fe_clauseP φ y r (y (.clauseP r)); rw [hself] at hey
    unfold isBRP
    constructor
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mp hf, fun s hs => ?_⟩
      have hs' := (hfeas_eq s).mpr hs
      have hle := hm s hs'.1 hs'.2
      rw [(reductionGame_fe_clauseP φ y r s).2, hey.2] at hle
      exact (mul_le_mul_iff_right₀ hc).mp hle
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mpr hf, fun s hs1 hs2 => ?_⟩
      rw [(reductionGame_fe_clauseP φ y r s).2, hey.2]
      exact (mul_le_mul_iff_right₀ hc).mpr (hm s ((hfeas_eq s).mp ⟨hs1, hs2⟩))
  have hQ : ∀ r : Fin m,
      ((y (.clauseQ r) ∈ Set.Icc (0 : ℝ) 1 ∧ (y (.clauseQ r) = 0 ∨ (reductionGame φ).Allowed y (.clauseQ r))) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.clauseQ r) s) (.clauseQ r)) →
          (reductionGame φ).equity (Function.update y (.clauseQ r) s) (.clauseQ r) ≤ (reductionGame φ).equity y (.clauseQ r))
      ↔ isBRQ (y (.clauseP r)) (clauseS φ (fun i => y (.var i.1 i.2)) r) (y (.clauseQ r)) := by
    intro r
    have hfeas_eq : ∀ s : ℝ,
        (s ∈ Set.Icc (0 : ℝ) 1 ∧ (s = 0 ∨ (reductionGame φ).Allowed (Function.update y (.clauseQ r) s) (.clauseQ r))) ↔
        feasQ s (y (.clauseP r)) (clauseS φ (fun i => y (.var i.1 i.2)) r) := by
      intro s
      have hfe := reductionGame_fe_clauseQ φ y r s
      unfold Game.Allowed feasQ
      rw [hfe.1, hfe.2]
      change (0 ≤ s ∧ s ≤ 1) ∧ (s = 0 ∨ (0 < cscale m * _ ∧ cscale m * _ / (cscale m * _) ≤ 2)) ↔ _
      rw [allowed_iff_le_two, mul_pos_iff_of_pos_left hc,
          show 2 * (cscale m * eQ s (y (.clauseP r)) (clauseS φ (fun i => y (.var i.1 i.2)) r)) =
            cscale m * (2 * eQ s (y (.clauseP r)) (clauseS φ (fun i => y (.var i.1 i.2)) r)) by ring,
          mul_le_mul_iff_right₀ hc, and_assoc]
    have hself := Function.update_eq_self (Agent.clauseQ r) y
    have hfy := hfeas_eq (y (.clauseQ r)); rw [hself] at hfy
    have hey := reductionGame_fe_clauseQ φ y r (y (.clauseQ r)); rw [hself] at hey
    unfold isBRQ
    constructor
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mp hf, fun s hs => ?_⟩
      have hs' := (hfeas_eq s).mpr hs
      have hle := hm s hs'.1 hs'.2
      rw [(reductionGame_fe_clauseQ φ y r s).2, hey.2] at hle
      exact (mul_le_mul_iff_right₀ hc).mp hle
    · rintro ⟨hf, hm⟩
      refine ⟨hfy.mpr hf, fun s hs1 hs2 => ?_⟩
      rw [(reductionGame_fe_clauseQ φ y r s).2, hey.2]
      exact (mul_le_mul_iff_right₀ hc).mpr (hm s ((hfeas_eq s).mp ⟨hs1, hs2⟩))
  unfold isGameNE
  constructor
  · intro hall
    exact ⟨fun i => (hvar i.1 i.2).mp (hall (.var i.1 i.2)),
           fun r => (hP r).mp (hall (.clauseP r)),
           fun r => (hQ r).mp (hall (.clauseQ r))⟩
  · rintro ⟨h1, h2, h3⟩ i
    cases i with
    | var k p => exact (hvar k p).mpr (h1 (k, p))
    | clauseP r => exact (hP r).mpr (h2 r)
    | clauseQ r => exact (hQ r).mpr (h3 r)

/-- **Final Main Theorem (stated directly on the general Section 2.1 fire sale game):**
    A 3-CNF formula `φ` (with three distinct literals per clause) is satisfiable if and only if
    the admissible concave fire sale game `reductionGame φ` admits a pure Nash equilibrium. -/
theorem sat_iff_reductionGame_nash {n m : ℕ} (φ : Formula n m) :
    satisfiable φ ↔ ∃ y : Agent n m → ℝ, (reductionGame φ).Nash y := by
  rw [sat_iff_exists_ne φ]
  constructor
  · rintro ⟨yV, yP, yQ, hNE⟩
    let y : Agent n m → ℝ := fun
      | .var k p => yV (k, p)
      | .clauseP r => yP r
      | .clauseQ r => yQ r
    exact ⟨y, (reductionGame_nash_iff_isGameNE φ y).mpr hNE⟩
  · rintro ⟨y, hN⟩
    exact ⟨fun i => y (.var i.1 i.2), fun r => y (.clauseP r), fun r => y (.clauseQ r),
      (reductionGame_nash_iff_isGameNE φ y).mp hN⟩

end FireSaleNPHard

#print axioms FireSaleNPHard.p1_concave
#print axioms FireSaleNPHard.p2v_concave
#print axioms FireSaleNPHard.p2c_concave
#print axioms FireSaleNPHard.p3_concave
#print axioms FireSaleNPHard.clause_unsat_no_ne
#print axioms FireSaleNPHard.clause_sat_ne
#print axioms FireSaleNPHard.var_dichotomy
#print axioms FireSaleNPHard.sat_implies_exists_ne
#print axioms FireSaleNPHard.sat_iff_exists_ne
#print axioms FireSaleNPHard.reductionGame_valid
#print axioms FireSaleNPHard.reductionGame_alpha_mem_Ioo
#print axioms FireSaleNPHard.reductionGame_p_one_pos
#print axioms FireSaleNPHard.reductionGame_prices_concave
#print axioms FireSaleNPHard.reductionGame_nash_iff_isGameNE
#print axioms FireSaleNPHard.sat_iff_reductionGame_nash
