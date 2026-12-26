import KV.NotMono2
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A need not decrease, part 3: Sections 6 to 8 of PROOF_NOT_MONOTONE.md
-/

open Set Filter Topology

noncomputable section

namespace KV

/-- The point where `E = e`. -/
def yAt (e : ℝ) : ℝ := -100 * Real.log e

lemma Ex_yAt {e : ℝ} (he : 0 < e) : Ex (yAt e) = e := by
  unfold Ex yAt
  rw [show -(-100 * Real.log e) / 100 = Real.log e by ring, Real.exp_log he]

lemma log_le_of_sq {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (h : x ≤ (1 + t + t ^ 2 / 2) ^ 2) :
    Real.log x ≤ 2 * t := by
  rw [Real.log_le_iff_le_exp hx]
  refine h.trans ?_
  rw [two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (by positivity) (Real.quadratic_le_exp_of_nonneg ht) 2

namespace NM
variable {w u du lam V : ℝ → ℝ} (h : NM w u du lam V)
include h

/-- `V + E ≥ K - 1`. -/
lemma VE_ge (y : ℝ) : 99999 ≤ V y + Ex y := by
  have ht : Tendsto (fun y => V y + Ex y) atTop (𝓝 (99999 + 0)) := h.right_end.2.add Ex_top
  rw [add_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop y] with t ht
  have := mvt_le (C := 0) ht (fun s _ => h.dVE s) (fun s _ => by linarith [h.one_le_P s])
  linarith

/-- Section 6.1: `λ ≥ 1 - c x`, `c = 100/99`, `x = E/K`. -/
lemma lam_ge (y : ℝ) : 1 - Ex y / 99000 ≤ lam y := by
  have hd : ∀ y, HasDerivAt (fun y => (lam y - (1 - Ex y / 99000)) * Real.exp y)
      (((V y / 100000 + 1 / 100000 / lam y - lam y) - Ex y / 100 / 99000) * Real.exp y
        + (lam y - (1 - Ex y / 99000)) * Real.exp y) y := fun y =>
    (((h.dlam y).sub (((dEx y).div_const 99000).const_sub 1)).mul
      (Real.hasDerivAt_exp y)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have mono : Monotone fun y => (lam y - (1 - Ex y / 99000)) * Real.exp y := fun a b hab => by
    have := mvt_ge (C := 0) hab (fun s _ => hd s) (fun s _ => by
      have h1 := h.VE_ge s
      have h2 := h.one_le_P s
      have h3 : 1 / 100000 / lam s = 1 / lam s / 100000 := by ring
      have h4 : 0 ≤ V s / 100000 + 1 / 100000 / lam s - lam s - Ex s / 100 / 99000
          + (lam s - (1 - Ex s / 99000)) := by rw [h3]; linarith
      have := mul_nonneg h4 (Real.exp_pos s).le
      linarith)
    simp only at this ⊢
    linarith
  have ht : Tendsto (fun y => (lam y - (1 - Ex y / 99000)) * Real.exp y) atBot (𝓝 0) := by
    have t1 : Tendsto (fun y => lam y * Real.exp y) atBot (𝓝 0) :=
      squeeze_zero (fun y => (mul_pos (h.lam_pos y) (Real.exp_pos y)).le)
        (fun y => mul_le_of_le_one_left (Real.exp_pos y).le (h.lam_le_one y))
        Real.tendsto_exp_atBot
    have t2 : Tendsto (fun y => Ex y * Real.exp y) atBot (𝓝 0) := by
      have : Tendsto (fun y : ℝ => Real.exp (99 / 100 * y)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
      refine this.congr fun y => ?_
      unfold Ex; rw [← Real.exp_add]; congr 1; ring
    have := (t1.sub Real.tendsto_exp_atBot).add (t2.div_const 99000)
    simp only [sub_zero, zero_div, add_zero] at this
    exact this.congr fun y => by ring
  have h1 : 0 ≤ (lam y - (1 - Ex y / 99000)) * Real.exp y := mono.le_of_tendsto ht y
  have := nonneg_of_mul_nonneg_left h1 (Real.exp_pos y)
  linarith

/-- Section 6.2: `λ < 3/1000` where `E = 3K/2`. -/
lemma lam_small : lam (yAt 150000) < 3 / 1000 := by
  by_contra hc
  push Not at hc
  set y₁ := yAt 150000 with hy₁
  set y₃ := yAt 49500 with hy₃
  have E1 : Ex y₁ = 150000 := Ex_yAt (by norm_num)
  have E3 : Ex y₃ = 49500 := Ex_yAt (by norm_num)
  have h13 : y₁ < y₃ := Ex_anti.lt_iff_gt.mp (by rw [E1, E3]; norm_num)
  have hlen : y₃ - y₁ ≤ 120 := by
    have h1 : y₃ - y₁ = 100 * Real.log (150000 / 49500) := by
      rw [Real.log_div (by norm_num) (by norm_num), hy₁, hy₃]; unfold yAt; ring
    have h2 := log_le_of_sq (x := 150000 / 49500) (t := 6 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    rw [h1]; linarith
  -- on `[y₃, ∞)`
  have hd : ∀ y, HasDerivAt (fun y => V y + Ex y - Ex y / 495)
      (1 - 1 / lam y + Ex y / 100 / 495) y := fun y =>
    ((h.dVE y).sub ((dEx y).div_const 495)).congr_deriv (by ring)
  have a3 : V y₃ + Ex y₃ - Ex y₃ / 495 ≤ 99999 := by
    have ht : Tendsto (fun y => V y + Ex y - Ex y / 495) atTop (𝓝 (99999 + 0 - 0 / 495)) :=
      (h.right_end.2.add Ex_top).sub (Ex_top.div_const 495)
    rw [zero_div, add_zero, sub_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop y₃] with t ht
    have := mvt_ge (C := 0) ht (fun s _ => hd s) (fun s hs => by
      have e1 : Ex s ≤ 49500 := by rw [← E3]; exact Ex_anti.antitone hs.1.le
      have e2 := h.lam_ge s
      have e3 := Ex_pos s
      have e4 : 1 / lam s ≤ 1 + Ex s / 49500 := by
        rw [div_le_iff₀ (h.lam_pos s)]
        nlinarith
      linarith)
    linarith
  have a1 := mvt_ge (C := -(997 / 3)) h13.le (fun s _ => h.dVE s) (fun s hs => by
    have e1 := h.lam_mono hs.1.le
    have e2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3 / 1000) (hc.trans e1)
    norm_num at e2 ⊢
    linarith)
  rw [E1, E3] at a1
  rw [E3] at a3
  have a4 : V y₁ ≤ -10000 := by linarith
  have a5 := h.dlam_nonneg y₁
  have a6 : 1 / 100000 / lam y₁ ≤ 1 / 100000 / (3 / 1000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc
  norm_num at a6
  norm_num at a5
  linarith [h.lam_pos y₁]

/-- Sections 7 and 8: the contradiction. -/
theorem contra : False := by
  set y₁ := yAt 150000 with hy₁
  set y₂ := yAt 75000 with hy₂
  have E1 : Ex y₁ = 150000 := Ex_yAt (by norm_num)
  have E2 : Ex y₂ = 75000 := Ex_yAt (by norm_num)
  have h12 : y₁ < y₂ := Ex_anti.lt_iff_gt.mp (by rw [E1, E2]; norm_num)
  have hlen : y₂ - y₁ ≤ 70 := by
    have h1 : y₂ - y₁ = 100 * Real.log 2 := by
      have : Real.log 150000 = Real.log 75000 + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      rw [hy₁, hy₂]; unfold yAt; rw [this]; ring
    rw [h1]; linarith [Real.log_two_lt_d9]
  have hu1 := h.u_pos y₁
  -- Section 7
  have b1 : 150000 - 19 / 10 * u y₁ ≤ w y₁ := by
    have e1 := h.eqW y₁
    have e2 : lam y₁ ^ 2 ≤ (3 / 1000) ^ 2 := pow_le_pow_left₀ (h.lam_pos _).le h.lam_small.le 2
    have e3 : 100000 * lam y₁ ^ 2 * (du y₁ + u y₁) ≤ 100000 * lam y₁ ^ 2 * u y₁ :=
      mul_le_mul_of_nonneg_left (by linarith [h.du_nonpos y₁]) (by positivity)
    have e4 := mul_le_mul_of_nonneg_right e2 hu1.le
    rw [E1] at e1
    linarith
  have b2 : 25 * u y₁ ≤ w (y₁ - 25) - w y₁ := by
    have := mvt_le (C := -u y₁) (by linarith : y₁ - 25 ≤ y₁) (fun s _ => h.dw s)
      (fun s hs => by linarith [h.u_anti hs.2.le])
    linarith
  have b3 : Ex (y₁ - 25) ≤ 1285 / 1000 * 150000 := by
    have e1 : Ex (y₁ - 25) = Real.exp (1 / 4) * Ex y₁ := by
      unfold Ex; rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (1 / 4) ≤ 1285 / 1000 := by
      by_contra hn
      push Not at hn
      have e3 := pow_lt_pow_left₀ hn (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
      rw [← Real.exp_nat_mul] at e3
      norm_num at e3
      linarith [Real.exp_one_lt_d9]
    rw [e1, E1]
    linarith
  have b4 := h.w_le (y₁ - 25)
  have b5 : u y₁ ≤ 1851 := by linarith
  have b6 : w y₁ - 70 * u y₁ ≤ w y₂ := by
    have := mvt_ge (C := -u y₁) h12.le (fun s _ => h.dw s)
      (fun s hs => by linarith [h.u_anti hs.1.le])
    have := mul_le_mul_of_nonneg_right hlen hu1.le
    linarith
  -- Section 8
  have c1 : ∀ y, y₂ ≤ y → du y + u y ≤ Ex y / 5800 := by
    intro y hy
    have e1 := h.lam_ge y₂
    rw [E2] at e1
    have e2 : 24 / 99 ≤ lam y := by linarith [h.lam_mono hy]
    have e3 : (24 / 99) ^ 2 ≤ lam y ^ 2 := pow_le_pow_left₀ (by norm_num) e2 2
    have e4 := h.eqW y
    by_contra hn
    push Not at hn
    have e5 : 0 < du y + u y := lt_trans (div_pos (Ex_pos y) (by norm_num)) hn
    have e6 := mul_le_mul_of_nonneg_right e3 e5.le
    linarith [h.w_pos y, h.u_pos y]
  have c2 : 0 ≤ u y₂ - w y₂ + Ex y₂ / 58 := by
    have ht : Tendsto (fun y => -w y) atTop (𝓝 0) := by simpa using h.w_top.neg
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop y₂] with t ht
    have := mvt_le (C := 0) ht (fun s _ => ((h.du' s).sub (h.dw s)).add ((dEx s).div_const 58))
      (fun s hs => by linarith [c1 s hs.1.le])
    simp only [Pi.add_apply, Pi.sub_apply] at this
    linarith [h.u_pos t, Ex_pos t]
  rw [E2] at c2
  linarith [h.u_anti h12.le]

end NM

/-- At the parameters `nm` no solution has `A` nonincreasing. -/
theorem notMonotoneStatement : NotMonotoneStatement := by
  refine ⟨nm, fun q F hs hA => ?_⟩
  obtain ⟨w, u, du, lam, V, h⟩ := exists_NM hs hA
  exact h.contra

end KV

#print axioms KV.notMonotoneStatement
