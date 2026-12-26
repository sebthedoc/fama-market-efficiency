import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact worst-case revenue ratio `C_L⋆ = 1 + 1 / (e * p_{L-2}(1))` for all `L ≥ 2`

Resolves the exact worst-case revenue ratio `C_L⋆` for every `L = j + 1 ≥ 2` in
Yaonan Jin and Yingkai Li, *"Coarse Price Discrimination"*, `arXiv:2611.29933v1`
(23 Nov 2026), Section 7 (p. 23) and Appendix A.2, Proposition A.1 (pp. 25–26).

Main definitions:
- `L_op f u := e * f 1 - ∫ t in (0 : ℝ)..u, f t`
- `pSeq 0 _ := 1`, `pSeq (k + 1) := L_op (pSeq k)`
- `dSeq k u := pSeq k u - pSeq (k - 1) u`
- `aVal j := 1 / (e * pSeq (j - 1) 1)` (for `j ≥ 1`)
- `yCurve j k u := aVal j * exp u * pSeq (k - 1) u` (for `1 ≤ k ≤ j`, and `0` for `k = 0`)
- `thCurve j k u := yCurve j (j + 1 - k) (1 - u)` (for `1 ≤ k ≤ j`, and `0` for `k = j + 1`)

Main theorems:
- `Lambda_L_op`: `Λ (L_op f) = Λ f` where `Λ f := e * f 1 - ∫ t in (0:ℝ)..1, exp t * f t`
- `dSeq_pos`: `0 < dSeq k u` for all `k ≥ 1`, `u ∈ [0, 1]`
- `pSeq_pos`: `0 < pSeq k u` for all `k ≥ 0`, `u ∈ [0, 1]`
- `ej_upper_bound`: for all `j ≥ 1`, every antitone `θ : ℝ → ℝ` with values in `[0, 1]`
  on `(0, 1]`, and every `c` bounding all `j`-block sums, `∫_0^1 θ - c ≤ aVal j`.
- `curveSum_const`: `∑_{k=1}^j θ_k(u) (y_k(u) - y_{k-1}(u))` is constant on `[0, 1]`.
- `thetaStarG_integral`: `∫_0^1 thetaStarG j = aVal j + curveSum j 0`.
-/

open MeasureTheory Set Real
open scoped Classical

namespace JinLiGeneral

/-- Euler's number `e = exp 1`. -/
noncomputable def ee : ℝ := Real.exp 1

lemma ee_pos : 0 < ee := Real.exp_pos 1

lemma ee_gt_two : 2 < ee := by
  unfold ee
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

lemma ee_sub_two_pos : 0 < ee - 2 := by linarith [ee_gt_two]

/-! ## Part 1: Operator `L_op`, polynomial sequence `pSeq`, and conserved functional `Λ` -/

/-- Linear operator `(L_op f)(u) = e * f 1 - ∫_0^u f(t) dt`. -/
noncomputable def L_op (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ee * f 1 - ∫ t in (0 : ℝ)..u, f t

/-- Conserved linear functional `Λ(f) = e * f 1 - ∫_0^1 e^t f(t) dt`. -/
noncomputable def Lambda_fun (f : ℝ → ℝ) : ℝ :=
  ee * f 1 - ∫ t in (0 : ℝ)..1, Real.exp t * f t

/-- Polynomial sequence `p_0 = 1`, `p_{k+1} = L_op p_k`. -/
noncomputable def pSeq : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u => L_op (pSeq k) u

/-- Difference sequence `d_k = p_k - p_{k-1}` (with `d_0 = 1`). -/
noncomputable def dSeq : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u => pSeq (k + 1) u - pSeq k u

lemma continuous_L_op {f : ℝ → ℝ} (hf : Continuous f) : Continuous (L_op f) := by
  unfold L_op
  have hprim : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, f t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  exact continuous_const.sub hprim

lemma continuous_pSeq : ∀ k : ℕ, Continuous (pSeq k)
  | 0 => continuous_const
  | k + 1 => continuous_L_op (continuous_pSeq k)

lemma continuous_dSeq : ∀ k : ℕ, Continuous (dSeq k)
  | 0 => continuous_const
  | k + 1 => (continuous_pSeq (k + 1)).sub (continuous_pSeq k)

lemma hasDerivAt_L_op {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (L_op f) (-f u) u := by
  unfold L_op
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter volume (nhds u))
    hf.continuousAt
  have h2 := (hasDerivAt_const u (ee * f 1)).sub h1
  convert h2 using 1
  ring

lemma hasDerivAt_pSeq_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (pSeq (k + 1)) (-pSeq k u) u :=
  hasDerivAt_L_op (continuous_pSeq k) u

/-- Key invariance: `Λ (L_op f) = Λ f` for every continuous `f`. -/
lemma Lambda_L_op {f : ℝ → ℝ} (hf : Continuous f) :
    Lambda_fun (L_op f) = Lambda_fun f := by
  unfold Lambda_fun
  have hL_cont : Continuous (L_op f) := continuous_L_op hf
  -- Integration by parts on ∫_0^1 exp(u) * L_op(f)(u) du using antiderivative exp(u) * L_op(f)(u)
  have hprim : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.exp x * L_op f x)
        (Real.exp u * L_op f u - Real.exp u * f u) u := by
    intro u _
    have h1 := Real.hasDerivAt_exp u
    have h2 := hasDerivAt_L_op hf u
    convert h1.mul h2 using 1
    ring
  have hdiff_cont : Continuous (fun u => Real.exp u * L_op f u - Real.exp u * f u) :=
    (Real.continuous_exp.mul hL_cont).sub (Real.continuous_exp.mul hf)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hdiff_cont.intervalIntegrable 0 1)
  have hsub : ∫ u in (0 : ℝ)..1, (Real.exp u * L_op f u - Real.exp u * f u) =
      (∫ u in (0 : ℝ)..1, Real.exp u * L_op f u) - ∫ u in (0 : ℝ)..1, Real.exp u * f u :=
    intervalIntegral.integral_sub
      ((Real.continuous_exp.mul hL_cont).intervalIntegrable 0 1)
      ((Real.continuous_exp.mul hf).intervalIntegrable 0 1)
  rw [hsub] at hftc
  have hL0 : L_op f 0 = ee * f 1 := by unfold L_op; simp
  have h1 : Real.exp 1 = ee := rfl
  rw [Real.exp_zero, one_mul, hL0, h1] at hftc
  linarith

lemma Lambda_pSeq : ∀ k : ℕ, Lambda_fun (pSeq k) = 1
  | 0 => by
    unfold Lambda_fun pSeq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_exp u)
      (Real.continuous_exp.intervalIntegrable 0 1)
    simp only [mul_one, Real.exp_zero] at hftc ⊢
    unfold ee
    linarith
  | k + 1 => by
    change Lambda_fun (L_op (pSeq k)) = 1
    rw [Lambda_L_op (continuous_pSeq k), Lambda_pSeq k]

lemma Lambda_dSeq_succ (k : ℕ) : Lambda_fun (dSeq (k + 1)) = 0 := by
  unfold Lambda_fun
  have hsub : ∫ t in (0 : ℝ)..1, Real.exp t * dSeq (k + 1) t =
      (∫ t in (0 : ℝ)..1, Real.exp t * pSeq (k + 1) t) -
      (∫ t in (0 : ℝ)..1, Real.exp t * pSeq k t) := by
    have heq : (fun t => Real.exp t * dSeq (k + 1) t) =
        fun t => Real.exp t * pSeq (k + 1) t - Real.exp t * pSeq k t := by
      ext t; unfold dSeq; ring
    rw [heq]
    exact intervalIntegral.integral_sub
      ((Real.continuous_exp.mul (continuous_pSeq (k + 1))).intervalIntegrable 0 1)
      ((Real.continuous_exp.mul (continuous_pSeq k)).intervalIntegrable 0 1)
  rw [hsub]
  have hp1 := Lambda_pSeq (k + 1)
  have hp0 := Lambda_pSeq k
  unfold Lambda_fun at hp1 hp0
  unfold dSeq
  linarith

lemma dSeq_eq_L_op (k : ℕ) (u : ℝ) : dSeq (k + 2) u = L_op (dSeq (k + 1)) u := by
  show pSeq (k + 2) u - pSeq (k + 1) u =
    ee * (pSeq (k + 1) 1 - pSeq k 1) - ∫ t in (0 : ℝ)..u, (pSeq (k + 1) t - pSeq k t)
  have hsub := intervalIntegral.integral_sub (μ := volume)
    ((continuous_pSeq (k + 1)).intervalIntegrable 0 u)
    ((continuous_pSeq k).intervalIntegrable 0 u)
  rw [hsub]
  show (ee * pSeq (k + 1) 1 - ∫ t in (0 : ℝ)..u, pSeq (k + 1) t) -
       (ee * pSeq k 1 - ∫ t in (0 : ℝ)..u, pSeq k t) =
       ee * (pSeq (k + 1) 1 - pSeq k 1) -
       ((∫ t in (0 : ℝ)..u, pSeq (k + 1) t) - ∫ t in (0 : ℝ)..u, pSeq k t)
  ring

/-- Strict positivity of `d_k` on `[0, 1]` for all `k ≥ 1`, proved in 3 lines
    from the conserved identity `e * d_{k-1}(1) = ∫_0^1 e^t d_{k-1}(t) dt`. -/
lemma dSeq_pos : ∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, 0 < dSeq k u
  | 0, _, _ => by simp [dSeq]
  | 1, u, hu => by
    show 0 < (ee * (1 : ℝ) - ∫ _ in (0 : ℝ)..u, (1 : ℝ)) - 1
    have h1 : (∫ _ in (0 : ℝ)..u, (1 : ℝ)) = u := by simp
    rw [h1]
    linarith [hu.2, ee_gt_two]
  | k + 2, u, hu => by
    rw [dSeq_eq_L_op k u]
    unfold L_op
    have hlam := Lambda_dSeq_succ k
    unfold Lambda_fun at hlam
    have hee_d : ee * dSeq (k + 1) 1 = ∫ t in (0 : ℝ)..1, Real.exp t * dSeq (k + 1) t := by
      linarith
    rw [hee_d]
    have hc : Continuous (dSeq (k + 1)) := continuous_dSeq (k + 1)
    have hce : Continuous (fun t => Real.exp t * dSeq (k + 1) t) := Real.continuous_exp.mul hc
    have hsplit : ∫ t in (0 : ℝ)..1, Real.exp t * dSeq (k + 1) t =
        (∫ t in (0 : ℝ)..u, Real.exp t * dSeq (k + 1) t) +
        (∫ t in u..1, Real.exp t * dSeq (k + 1) t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hce.intervalIntegrable 0 u) (hce.intervalIntegrable u 1)).symm
    rw [hsplit]
    have hfirst : (∫ t in (0 : ℝ)..u, Real.exp t * dSeq (k + 1) t) -
        (∫ t in (0 : ℝ)..u, dSeq (k + 1) t) =
        ∫ t in (0 : ℝ)..u, (Real.exp t - 1) * dSeq (k + 1) t := by
      have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := u)
        (hce.intervalIntegrable 0 u) (hc.intervalIntegrable 0 u)
      rw [← hsub]
      congr 1; ext t; ring
    have heq_main : ((∫ t in (0 : ℝ)..u, Real.exp t * dSeq (k + 1) t) +
        (∫ t in u..1, Real.exp t * dSeq (k + 1) t)) -
        (∫ t in (0 : ℝ)..u, dSeq (k + 1) t) =
        (∫ t in (0 : ℝ)..u, (Real.exp t - 1) * dSeq (k + 1) t) +
        (∫ t in u..1, Real.exp t * dSeq (k + 1) t) := by linarith [hfirst]
    rw [heq_main]
    have hpos_d : ∀ t ∈ Icc (0 : ℝ) 1, 0 < dSeq (k + 1) t := dSeq_pos (k + 1)
    have hterm1_nn : 0 ≤ ∫ t in (0 : ℝ)..u, (Real.exp t - 1) * dSeq (k + 1) t := by
      apply intervalIntegral.integral_nonneg hu.1
      intro t ht
      exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.1))
        (hpos_d t ⟨ht.1, ht.2.trans hu.2⟩).le
    have hterm2_nn : 0 ≤ ∫ t in u..1, Real.exp t * dSeq (k + 1) t := by
      apply intervalIntegral.integral_nonneg hu.2
      intro t ht
      exact mul_nonneg (Real.exp_pos t).le
        (hpos_d t ⟨hu.1.trans ht.1, ht.2⟩).le
    by_cases hu1 : u < 1
    · -- Second integral is strictly positive
      have hterm2_pos : 0 < ∫ t in u..1, Real.exp t * dSeq (k + 1) t := by
        rw [intervalIntegral.integral_of_le hu.2, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
            mul_nonneg (Real.exp_pos t).le (hpos_d t ⟨hu.1.trans ht.1.le, ht.2.le⟩).le)
          (hce.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        |>.mpr <| by
          have hsub : Ioo u 1 ⊆ Function.support (fun t => Real.exp t * dSeq (k + 1) t) ∩ Ioo u 1 := by
            intro t ht
            exact ⟨(mul_pos (Real.exp_pos t) (hpos_d t ⟨hu.1.trans ht.1.le, ht.2.le⟩)).ne', ht⟩
          calc 0 < volume (Ioo u 1) := by simp [Real.volume_Ioo]; linarith
            _ ≤ volume (Function.support (fun t => Real.exp t * dSeq (k + 1) t) ∩ Ioo u 1) :=
                measure_mono hsub
      linarith
    · -- u = 1: first integral is strictly positive
      have hu_eq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
      subst hu_eq
      have hterm1_pos : 0 < ∫ t in (0 : ℝ)..1, (Real.exp t - 1) * dSeq (k + 1) t := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        have hcf : Continuous (fun t => (Real.exp t - 1) * dSeq (k + 1) t) :=
          (Real.continuous_exp.sub continuous_const).mul hc
        exact setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
            mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.1.le)) (hpos_d t ⟨ht.1.le, ht.2.le⟩).le)
          (hcf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        |>.mpr <| by
          have hsub : Ioo (0 : ℝ) 1 ⊆
              Function.support (fun t => (Real.exp t - 1) * dSeq (k + 1) t) ∩ Ioo 0 1 := by
            intro t ht
            exact ⟨(mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1))
              (hpos_d t ⟨ht.1.le, ht.2.le⟩)).ne', ht⟩
          calc 0 < volume (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
            _ ≤ volume (Function.support (fun t => (Real.exp t - 1) * dSeq (k + 1) t) ∩ Ioo 0 1) :=
                measure_mono hsub
      linarith

/-- Strict positivity of `p_k` on `[0, 1]` for all `k ≥ 0`. -/
lemma pSeq_pos : ∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, 0 < pSeq k u
  | 0, _, _ => by simp [pSeq]
  | k + 1, u, hu => by
    have h1 := pSeq_pos k u hu
    have h2 := dSeq_pos (k + 1) u hu
    unfold dSeq at h2
    linarith

lemma pSeq_succ_zero (k : ℕ) : pSeq (k + 1) 0 = ee * pSeq k 1 := by
  show L_op (pSeq k) 0 = ee * pSeq k 1
  unfold L_op; simp

/-! ## Part 2: Curves `yCurve`, dual curves `thCurve`, and Upper Bound `E_j ≤ aVal j` -/

/-- Exact constant `a_j = 1 / (e * p_{j-1}(1))` for `j ≥ 1`. -/
noncomputable def aVal (j : ℕ) : ℝ :=
  1 / (ee * pSeq (j - 1) 1)

lemma aVal_pos (j : ℕ) : 0 < aVal j := by
  unfold aVal
  exact div_pos one_pos (mul_pos ee_pos (pSeq_pos (j - 1) 1 ⟨zero_le_one, le_rfl⟩))

/-- Curve `y_k(u) = a_j * exp(u) * p_{k-1}(u)` for `1 ≤ k ≤ j`, and `y_0(u) = 0`. -/
noncomputable def yCurve (j : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, u => aVal j * Real.exp u * pSeq k u

/-- Dual curve `θ_k(u) = y_{j+1-k}(1 - u)` for `1 ≤ k ≤ j`, and `0` for `k ≥ j + 1`. -/
noncomputable def thCurve (j k : ℕ) (u : ℝ) : ℝ :=
  if k = 0 then 1 else if k ≤ j then yCurve j (j + 1 - k) (1 - u) else 0

lemma yCurve_zero (j : ℕ) (u : ℝ) : yCurve j 0 u = 0 := rfl

lemma yCurve_one_zero (j : ℕ) : yCurve j 1 0 = aVal j := by
  unfold yCurve pSeq; simp

lemma yCurve_glue (j k : ℕ) (hk : 1 ≤ k) :
    yCurve j (k + 1) 0 = yCurve j k 1 := by
  cases k with
  | zero => omega
  | succ m =>
    show aVal j * Real.exp 0 * pSeq (m + 1) 0 = aVal j * Real.exp 1 * pSeq m 1
    rw [Real.exp_zero, mul_one, pSeq_succ_zero m]
    change aVal j * (ee * pSeq m 1) = aVal j * ee * pSeq m 1
    ring

lemma yCurve_last_one (j : ℕ) (hj : 1 ≤ j) : yCurve j j 1 = 1 := by
  cases j with
  | zero => omega
  | succ m =>
    have hpos : ee * pSeq m 1 ≠ 0 :=
      (mul_pos ee_pos (pSeq_pos m 1 ⟨zero_le_one, le_rfl⟩)).ne'
    show (1 / (ee * pSeq m 1)) * Real.exp 1 * pSeq m 1 = 1
    change 1 / (ee * pSeq m 1) * ee * pSeq m 1 = 1
    field_simp [hpos]
    exact div_self hpos

lemma hasDerivAt_yCurve (j k : ℕ) (u : ℝ) :
    HasDerivAt (yCurve j k) (yCurve j k u - yCurve j (k - 1) u) u := by
  cases k with
  | zero =>
    have heq : yCurve j 0 = fun _ => (0 : ℝ) := rfl
    rw [heq]
    simpa [yCurve] using hasDerivAt_const u (0 : ℝ)
  | succ m =>
    cases m with
    | zero =>
      have h1 : HasDerivAt (fun x => aVal j * Real.exp x) (aVal j * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul (aVal j)
      have heq : yCurve j 1 = fun x => aVal j * Real.exp x := by
        ext x; show aVal j * Real.exp x * (1 : ℝ) = aVal j * Real.exp x; ring
      have hd : (fun x => aVal j * Real.exp x) u - yCurve j 0 u = aVal j * Real.exp u := by
        show aVal j * Real.exp u - 0 = aVal j * Real.exp u; ring
      rw [heq, Nat.add_sub_cancel]
      exact h1.congr_deriv hd.symm
    | succ r =>
      have h1 : HasDerivAt (fun x => aVal j * Real.exp x) (aVal j * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul (aVal j)
      have h2 : HasDerivAt (pSeq (r + 1)) (-pSeq r u) u :=
        hasDerivAt_pSeq_succ r u
      have heq : yCurve j (r + 2) = fun x => (aVal j * Real.exp x) * pSeq (r + 1) x := rfl
      rw [heq, Nat.add_sub_cancel]
      convert h1.mul h2 using 1
      change aVal j * Real.exp u * pSeq (r + 1) u - aVal j * Real.exp u * pSeq r u =
        aVal j * Real.exp u * pSeq (r + 1) u + aVal j * Real.exp u * -pSeq r u
      ring

lemma yCurve_deriv_pos (j k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < yCurve j k u - yCurve j (k - 1) u := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hfact : yCurve j (m + 1) u - yCurve j m u =
        aVal j * Real.exp u * dSeq m u := by
      cases m with
      | zero => show aVal j * Real.exp u * 1 - 0 = aVal j * Real.exp u * 1; ring
      | succ r =>
        show aVal j * Real.exp u * pSeq (r + 1) u - aVal j * Real.exp u * pSeq r u =
          aVal j * Real.exp u * (pSeq (r + 1) u - pSeq r u)
        ring
    rw [hfact]
    exact mul_pos (mul_pos (aVal_pos j) (Real.exp_pos u)) (dSeq_pos m u hu)

lemma strictMonoOn_yCurve (j k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (yCurve j k) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro u _; exact (hasDerivAt_yCurve j k u).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_yCurve j k u).deriv]
    exact yCurve_deriv_pos j k hk ⟨hu.1.le, hu.2.le⟩

lemma yCurve_image_Ioo (j k : ℕ) (hk : 1 ≤ k) :
    yCurve j k '' Ioo 0 1 = Ioo (yCurve j k 0) (yCurve j k 1) := by
  have hcont : ContinuousOn (yCurve j k) (Icc 0 1) :=
    fun u _ => (hasDerivAt_yCurve j k u).continuousAt.continuousWithinAt
  have hsm := strictMonoOn_yCurve j k hk
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hsm ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
           hsm ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2⟩
  · intro hy
    have h := intermediate_value_Icc zero_le_one hcont
    obtain ⟨u, hu, rfl⟩ := h ⟨hy.1.le, hy.2.le⟩
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · exact lt_of_le_of_ne hu.1 (fun heq => by subst heq; linarith [hy.1])
    · exact lt_of_le_of_ne hu.2 (fun heq => by subst heq; linarith [hy.2])

lemma yCurve_bounds (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    aVal j ≤ yCurve j k u ∧ yCurve j k u ≤ 1 := by
  have hmono_k : ∀ r : ℕ, 1 ≤ r → yCurve j r 0 ≤ yCurve j r u ∧ yCurve j r u ≤ yCurve j r 1 :=
    fun r hr => ⟨(strictMonoOn_yCurve j r hr).monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1,
                 (strictMonoOn_yCurve j r hr).monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have hle_a : ∀ r : ℕ, 1 ≤ r → aVal j ≤ yCurve j r 0 := by
    intro r hr
    induction r with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [yCurve_one_zero]
      | succ t =>
        rw [yCurve_glue j (t + 1) (by omega)]
        exact (ih (by omega)).trans ((strictMonoOn_yCurve j (t + 1) (by omega)).monotoneOn
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have hle_1 : ∀ r : ℕ, 1 ≤ r → r ≤ j → yCurve j r 1 ≤ 1 := by
    intro r hr hrj
    have hstep : ∀ t : ℕ, 1 ≤ t → t < j → yCurve j t 1 ≤ yCurve j (t + 1) 1 := by
      intro t ht _
      rw [← yCurve_glue j t ht]
      exact (strictMonoOn_yCurve j (t + 1) (by omega)).monotoneOn
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hchain : ∀ d : ℕ, r + d ≤ j → yCurve j r 1 ≤ yCurve j (r + d) 1 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc yCurve j r 1 ≤ yCurve j (r + d) 1 := ih (by omega)
          _ ≤ yCurve j (r + d + 1) 1 := hstep (r + d) (by omega) (by omega)
    have h := hchain (j - r) (by omega)
    rw [show r + (j - r) = j by omega, yCurve_last_one j (by omega)] at h
    exact h
  exact ⟨(hle_a k hk1).trans (hmono_k k hk1).1, (hmono_k k hk1).2.trans (hle_1 k hk1 hkj)⟩

lemma yCurve_le_succ (j k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    yCurve j k u ≤ yCurve j (k + 1) u := by
  have hd := yCurve_deriv_pos j (k + 1) (by omega) hu
  simp only [Nat.add_sub_cancel] at hd
  linarith

/-- Helper: `j`-block sum for `z : Fin j → ℝ` with `z_0 = 0`. -/
def blockSum (θ : ℝ → ℝ) {j : ℕ} (z : Fin j → ℝ) : ℝ :=
  ∑ i : Fin j, θ (z i) * (z i - if h : 0 < i.val then z ⟨i.val - 1, by omega⟩ else 0)

/-- General upper bound: for EVERY `j ≥ 1` (`L = j + 1 ≥ 2`), every antitone
    `θ : ℝ → ℝ` with values in `[0, 1]` on `(0, 1]`, and every `c` bounding all
    `j`-block sums, `∫_0^1 θ - c ≤ aVal j = 1 / (e * p_{j-1}(1))`. -/
theorem ej_upper_bound (j : ℕ) (hj : 1 ≤ j) (θ : ℝ → ℝ) (c : ℝ)
    (hanti : AntitoneOn θ (Ioc 0 1))
    (hnonneg : ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ θ y)
    (hle1 : ∀ y ∈ Ioc (0 : ℝ) 1, θ y ≤ 1)
    (hSj : ∀ z : Fin j → ℝ, Monotone z → (∀ i, 0 ≤ z i ∧ z i ≤ 1) → blockSum θ z ≤ c) :
    (∫ y in (0 : ℝ)..1, θ y) - c ≤ aVal j := by
  -- Integrability of θ on Ioc 0 1 via global antitone extension
  have hint_01 : IntegrableOn θ (Ioc 0 1) := by
    let θext : ℝ → ℝ := fun y => if y ≤ 0 then 1 else if y ≤ 1 then θ y else 0
    have hθext_anti : Antitone θext := by
      intro a b hab
      by_cases ha0 : a ≤ 0
      · by_cases hb0 : b ≤ 0
        · simp [θext, ha0, hb0]
        · by_cases hb1 : b ≤ 1
          · simp [θext, ha0, hb0, hb1, hle1 b ⟨not_le.mp hb0, hb1⟩]
          · simp [θext, ha0, hb0, hb1]
      · have hb0 : ¬ b ≤ 0 := by linarith
        by_cases ha1 : a ≤ 1
        · by_cases hb1 : b ≤ 1
          · simp [θext, ha0, hb0, ha1, hb1]
            exact hanti ⟨not_le.mp ha0, ha1⟩ ⟨not_le.mp hb0, hb1⟩ hab
          · simp [θext, ha0, hb0, ha1, hb1, hnonneg a ⟨not_le.mp ha0, ha1⟩]
        · have hb1 : ¬ b ≤ 1 := by linarith
          simp [θext, ha0, hb0, ha1, hb1]
    have hmeas : AEStronglyMeasurable θ (volume.restrict (Ioc 0 1)) :=
      hθext_anti.measurable.aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
          simp [θext, not_le.mpr hy.1, hy.2])
    refine IntegrableOn.of_bound (by norm_num [volume_Ioc]) hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg y hy)]
    exact hle1 y hy
  -- Change of variables on each block k = 1, ..., j
  have hcov : ∀ i : Fin j,
      ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y =
      ∫ u in Ioo 0 1, θ (yCurve j (i.val + 1) u) *
        (yCurve j (i.val + 1) u - yCurve j i.val u) := by
    intro i
    rw [← yCurve_image_Ioo j (i.val + 1) (by omega)]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := yCurve j (i.val + 1))
      (f' := fun u => yCurve j (i.val + 1) u - yCurve j i.val u)
      measurableSet_Ioo
      (fun u _ => (hasDerivAt_yCurve j (i.val + 1) u).hasDerivWithinAt)
      ((strictMonoOn_yCurve j (i.val + 1) (by omega)).injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hd := yCurve_deriv_pos j (i.val + 1) (by omega) ⟨hu.1.le, hu.2.le⟩
    simp only [Nat.add_sub_cancel] at hd
    rw [abs_of_pos hd, smul_eq_mul, mul_comm]
  have hint_block : ∀ i : Fin j,
      IntegrableOn (fun u => θ (yCurve j (i.val + 1) u) *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) (Ioo 0 1) := by
    intro i
    have hsub : Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1) ⊆ Ioc 0 1 := by
      intro y hy
      have hb0 := yCurve_bounds j (i.val + 1) (by omega) (by omega) ⟨le_rfl, zero_le_one⟩
      have hb1 := yCurve_bounds j (i.val + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩
      exact ⟨(aVal_pos j).trans_le hb0.1 |>.trans hy.1, hy.2.le.trans hb1.2⟩
    have hcov_int := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (f := yCurve j (i.val + 1))
      (f' := fun u => yCurve j (i.val + 1) u - yCurve j i.val u)
      (g := θ)
      measurableSet_Ioo
      (fun u _ => (hasDerivAt_yCurve j (i.val + 1) u).hasDerivWithinAt)
      ((strictMonoOn_yCurve j (i.val + 1) (by omega)).injOn.mono Ioo_subset_Icc_self)
    rw [yCurve_image_Ioo j (i.val + 1) (by omega)] at hcov_int
    refine (hcov_int.mp (hint_01.mono_set hsub)).congr_fun (fun u hu => ?_) measurableSet_Ioo
    have hd := yCurve_deriv_pos j (i.val + 1) (by omega) ⟨hu.1.le, hu.2.le⟩
    simp only [Nat.add_sub_cancel] at hd
    change |yCurve j (i.val + 1) u - yCurve j i.val u| • θ (yCurve j (i.val + 1) u) =
      θ (yCurve j (i.val + 1) u) * (yCurve j (i.val + 1) u - yCurve j i.val u)
    rw [abs_of_pos hd, smul_eq_mul, mul_comm]
  -- Sum of integrals over blocks = ∫_{a_j}^1 θ
  have hsum_int : ∑ i : Fin j, ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y =
      ∫ y in Ioc (aVal j) 1, θ y := by
    have haux : ∀ k : ℕ, 1 ≤ k → k ≤ j →
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < k),
          ∫ y in Ioc (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y =
        ∫ y in Ioc (aVal j) (yCurve j k 1), θ y := by
      intro k hk1 hkj
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have hfilt : Finset.univ.filter (fun i : Fin j => i.val < 1) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_singleton, yCurve_one_zero]
        | succ t =>
          have hfilt : Finset.univ.filter (fun i : Fin j => i.val < t + 2) =
              insert ⟨t + 1, by omega⟩ (Finset.univ.filter (fun i : Fin j => i.val < t + 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnotmem : (⟨t + 1, by omega⟩ : Fin j) ∉
              Finset.univ.filter (fun i : Fin j => i.val < t + 1) := by
            simp
          rw [hfilt, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
          simp only [yCurve_glue j (t + 1) (by omega)]
          have hsub1 : Ioc (aVal j) (yCurve j (t + 1) 1) ⊆ Ioc 0 1 := fun y hy =>
            ⟨(aVal_pos j).trans hy.1,
             hy.2.trans (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).2⟩
          have hsub2 : Ioc (yCurve j (t + 1) 1) (yCurve j (t + 2) 1) ⊆ Ioc 0 1 := fun y hy =>
            ⟨(aVal_pos j).trans_le (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).1
               |>.trans hy.1,
             hy.2.trans (yCurve_bounds j (t + 2) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).2⟩
          have hle_a : aVal j ≤ yCurve j (t + 1) 1 :=
            (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).1
          have hle_b : yCurve j (t + 1) 1 ≤ yCurve j (t + 2) 1 := by
            rw [← yCurve_glue j (t + 1) (by omega)]
            exact (strictMonoOn_yCurve j (t + 2) (by omega)).monotoneOn
              ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
          rw [add_comm, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hint_01.mono_set hsub1) (hint_01.mono_set hsub2),
              Ioc_union_Ioc_eq_Ioc hle_a hle_b]
    calc ∑ i : Fin j, ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y
        = ∑ i : Fin j, ∫ y in Ioc (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y := by
          refine Finset.sum_congr rfl fun i _ => (integral_Ioc_eq_integral_Ioo).symm
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < j),
            ∫ y in Ioc (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y := by
          congr 1; ext i; simp
      _ = ∫ y in Ioc (aVal j) (yCurve j j 1), θ y := haux j hj le_rfl
      _ = ∫ y in Ioc (aVal j) 1, θ y := by rw [yCurve_last_one j hj]
  -- Bound ∫_{a_j}^1 θ ≤ c
  have hsum_int_eq : ∀ (s : Finset (Fin j)),
      IntegrableOn (fun u => ∑ i ∈ s, θ (yCurve j (i.val + 1) u) *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) (Ioo 0 1) ∧
      (∑ i ∈ s, ∫ u in Ioo 0 1, θ (yCurve j (i.val + 1) u) *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) =
      ∫ u in Ioo 0 1, ∑ i ∈ s, θ (yCurve j (i.val + 1) u) *
        (yCurve j (i.val + 1) u - yCurve j i.val u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      have h1 := hint_block a
      refine ⟨?_, ?_⟩
      · have heq : (fun u => ∑ i ∈ insert a t, θ (yCurve j (i.val + 1) u) *
            (yCurve j (i.val + 1) u - yCurve j i.val u)) =
            fun u => θ (yCurve j (a.val + 1) u) * (yCurve j (a.val + 1) u - yCurve j a.val u) +
              ∑ i ∈ t, θ (yCurve j (i.val + 1) u) * (yCurve j (i.val + 1) u - yCurve j i.val u) := by
          ext u; exact Finset.sum_insert hat
        rw [heq]; exact h1.add ih.1
      · rw [Finset.sum_insert hat, ih.2, ← integral_add h1 ih.1]
        congr 1; ext u; exact (Finset.sum_insert hat).symm
  have htail_le_c : ∫ y in Ioc (aVal j) 1, θ y ≤ c := by
    rw [← hsum_int]
    calc ∑ i : Fin j, ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), θ y
        = ∑ i : Fin j, ∫ u in Ioo 0 1, θ (yCurve j (i.val + 1) u) *
            (yCurve j (i.val + 1) u - yCurve j i.val u) :=
          Finset.sum_congr rfl fun i _ => hcov i
      _ = ∫ u in Ioo 0 1, ∑ i : Fin j, θ (yCurve j (i.val + 1) u) *
            (yCurve j (i.val + 1) u - yCurve j i.val u) :=
          (hsum_int_eq Finset.univ).2
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, c := by
          refine setIntegral_mono_on
            (hsum_int_eq Finset.univ).1
            (integrableOn_const (by simp))
            measurableSet_Ioo fun u hu => ?_
          have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
          let z : Fin j → ℝ := fun i => yCurve j (i.val + 1) u
          have hz_mono : Monotone z := by
            intro a b hab
            have hstep : ∀ d : ℕ, yCurve j (a.val + 1) u ≤ yCurve j (a.val + 1 + d) u := by
              intro d
              induction d with
              | zero => simp
              | succ d ih =>
                exact ih.trans (yCurve_le_succ j (a.val + 1 + d) (by omega) hu')
            have := hstep (b.val - a.val)
            rw [show a.val + 1 + (b.val - a.val) = b.val + 1 by omega] at this
            exact this
          have hz_bd : ∀ i : Fin j, 0 ≤ z i ∧ z i ≤ 1 := fun i =>
            let h := yCurve_bounds j (i.val + 1) (by omega) (by omega) hu'
            ⟨(aVal_pos j).le.trans h.1, h.2⟩
          have hbs : blockSum θ z = ∑ i : Fin j, θ (yCurve j (i.val + 1) u) *
              (yCurve j (i.val + 1) u - yCurve j i.val u) := by
            unfold blockSum
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [z]
            split_ifs with h
            · rw [show i.val - 1 + 1 = i.val by omega]
            · have hi0 : i.val = 0 := by omega
              rw [hi0, yCurve_zero]
          rw [← hbs]
          exact hSj z hz_mono hz_bd
      _ = c := by simp
  -- Bound ∫_0^{a_j} θ ≤ a_j
  have hhead_le_a : ∫ y in Ioc (0 : ℝ) (aVal j), θ y ≤ aVal j := by
    have ha_le_1 : aVal j ≤ 1 :=
      (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).1.trans
      (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).2
    calc ∫ y in Ioc (0 : ℝ) (aVal j), θ y
        ≤ ∫ _ in Ioc (0 : ℝ) (aVal j), (1 : ℝ) := by
          refine setIntegral_mono_on
            (hint_01.mono_set (Ioc_subset_Ioc_right ha_le_1))
            (integrableOn_const (by simp))
            measurableSet_Ioc fun y hy => hle1 y ⟨hy.1, hy.2.trans ha_le_1⟩
      _ = aVal j := by simp [(aVal_pos j).le]
  -- Combine
  have ha_le_1 : aVal j ≤ 1 :=
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).1.trans
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).2
  have hsplit : ∫ y in (0 : ℝ)..1, θ y =
      (∫ y in Ioc (0 : ℝ) (aVal j), θ y) + ∫ y in Ioc (aVal j) 1, θ y := by
    rw [intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_01.mono_set (Ioc_subset_Ioc_right ha_le_1))
          (hint_01.mono_set (Ioc_subset_Ioc_left (aVal_pos j).le)),
        Ioc_union_Ioc_eq_Ioc (aVal_pos j).le ha_le_1]
  linarith

/-! ## Part 3: Dual curves, constant sum along the curves, and exact area of `θ_j*` -/

lemma hasDerivAt_thCurve (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j) (u : ℝ) :
    HasDerivAt (thCurve j k) (thCurve j (k + 1) u - thCurve j k u) u := by
  have heq : thCurve j k = fun x => yCurve j (j + 1 - k) (1 - x) := by
    ext x; unfold thCurve; simp [show k ≠ 0 by omega, hkj]
  rw [heq]
  have h1 := hasDerivAt_yCurve j (j + 1 - k) (1 - u)
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) using 1
    · ext x; simp
    · ring
  have hcomp := h1.comp u h2
  refine (hcomp.congr_deriv ?_)
  dsimp only [thCurve]
  simp only [show k + 1 ≠ 0 by omega, ↓reduceIte]
  by_cases hkj' : k + 1 ≤ j
  · simp only [hkj', ↓reduceIte]
    rw [show j + 1 - k - 1 = j + 1 - (k + 1) by omega]
    ring
  · have hkeq : k = j := by omega
    subst hkeq
    simp only [hkj', ↓reduceIte, Nat.add_sub_cancel_left]
    simp [yCurve]

lemma thCurve_one_zero (j : ℕ) (hj : 1 ≤ j) : thCurve j 1 0 = 1 := by
  unfold thCurve
  simp [hj, yCurve_last_one j hj]

lemma thCurve_last_one (j : ℕ) (hj : 1 ≤ j) : thCurve j j 1 = aVal j := by
  unfold thCurve
  simp [show j ≠ 0 by omega, yCurve_one_zero]

lemma thCurve_glue (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k < j) :
    thCurve j k 1 = thCurve j (k + 1) 0 := by
  unfold thCurve
  simp only [show k ≠ 0 by omega, show k ≤ j by omega, show k + 1 ≠ 0 by omega,
             show k + 1 ≤ j by omega, ↓reduceIte, sub_self, sub_zero]
  have := yCurve_glue j (j + 1 - (k + 1)) (by omega)
  rw [show j + 1 - (k + 1) + 1 = j + 1 - k by omega] at this
  exact this

/-- Sum along the curves `F(u) = ∑_{k=1}^j θ_k(u) * (y_k(u) - y_{k-1}(u))`. -/
noncomputable def curveSum (j : ℕ) (u : ℝ) : ℝ :=
  ∑ i : Fin j, thCurve j (i.val + 1) u * (yCurve j (i.val + 1) u - yCurve j i.val u)

/-- Exact cancellation: `F'(u) = 0` identically for all `j ≥ 1`. -/
lemma hasDerivAt_curveSum (j : ℕ) (u : ℝ) :
    HasDerivAt (curveSum j) 0 u := by
  unfold curveSum
  have hterm : ∀ i : Fin j, HasDerivAt
      (fun x => thCurve j (i.val + 1) x * (yCurve j (i.val + 1) x - yCurve j i.val x))
      ((thCurve j (i.val + 2) u - thCurve j (i.val + 1) u) *
         (yCurve j (i.val + 1) u - yCurve j i.val u) +
       thCurve j (i.val + 1) u *
         ((yCurve j (i.val + 1) u - yCurve j i.val u) -
          (yCurve j i.val u - yCurve j (i.val - 1) u))) u := by
    intro i
    have h1 := hasDerivAt_thCurve j (i.val + 1) (by omega) (by omega) u
    have h2 := (hasDerivAt_yCurve j (i.val + 1) u).sub (hasDerivAt_yCurve j i.val u)
    have hprod := h1.mul h2
    refine (hprod.congr_deriv ?_)
    simp only [Pi.sub_apply, Nat.add_sub_cancel]
  have hsum_d := HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
  have hzero : ∑ i : Fin j,
      ((thCurve j (i.val + 2) u - thCurve j (i.val + 1) u) *
         (yCurve j (i.val + 1) u - yCurve j i.val u) +
       thCurve j (i.val + 1) u *
         ((yCurve j (i.val + 1) u - yCurve j i.val u) -
          (yCurve j i.val u - yCurve j (i.val - 1) u))) = 0 := by
    let y' : ℕ → ℝ := fun k => yCurve j k u - yCurve j (k - 1) u
    have hy'0 : y' 0 = 0 := by simp [y', yCurve]
    have hth_last : thCurve j (j + 1) u = 0 := by
      unfold thCurve; simp
    have hsimp : ∑ i : Fin j,
        ((thCurve j (i.val + 2) u - thCurve j (i.val + 1) u) *
           (yCurve j (i.val + 1) u - yCurve j i.val u) +
         thCurve j (i.val + 1) u *
           ((yCurve j (i.val + 1) u - yCurve j i.val u) -
            (yCurve j i.val u - yCurve j (i.val - 1) u))) =
        ∑ i : Fin j, (thCurve j (i.val + 2) u * y' (i.val + 1) -
          thCurve j (i.val + 1) u * y' i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y', Nat.add_sub_cancel]
      ring
    rw [hsimp]
    have htel : ∀ k : ℕ, k ≤ j →
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < k),
          (thCurve j (i.val + 2) u * y' (i.val + 1) - thCurve j (i.val + 1) u * y' i.val) =
        thCurve j (k + 1) u * y' k - thCurve j 1 u * y' 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hfilt : Finset.univ.filter (fun i : Fin j => i.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin j => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, by omega⟩ : Fin j) ∉
            Finset.univ.filter (fun i : Fin j => i.val < m) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
        ring
    have hall : Finset.univ = Finset.univ.filter (fun i : Fin j => i.val < j) := by
      ext i; simp
    rw [hall, htel j le_rfl, hth_last, hy'0]
    ring
  rw [hzero] at hsum_d
  exact hsum_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)

lemma curveSum_const (j : ℕ) (u : ℝ) :
    curveSum j u = curveSum j 0 := by
  have h := is_const_of_deriv_eq_zero (fun x => (hasDerivAt_curveSum j x).differentiableAt)
    (fun x => (hasDerivAt_curveSum j x).deriv) u 0
  exact h

/-! ## Part 4: Parameterization `yParam`, `thParam`, extremal profile `thetaStarG`, and Lower Bound -/

/-- Parameterization of `[a_j, 1]` by `s ∈ [0, j]`: maps `k + u ↦ y_{k+1}(u)`. -/
noncomputable def yParam (j : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then aVal j
  else if (j : ℝ) ≤ s then 1
  else yCurve j (Nat.floor s + 1) (s - Nat.floor s)

/-- Matching value parameterization: maps `k + u ↦ θ_{k+1}(u)`. -/
noncomputable def thParam (j : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 1
  else if (j : ℝ) ≤ s then aVal j
  else thCurve j (Nat.floor s + 1) (s - Nat.floor s)

/-- Previous-curve map: `0` for `s ≤ 0`, `yParam j s` for `s > 0`. -/
noncomputable def yPrev (j : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else yParam j s

/-- Next-value map: `thParam j s` for `s < j`, `0` for `s ≥ j`. -/
noncomputable def thNext (j : ℕ) (s : ℝ) : ℝ :=
  if (j : ℝ) ≤ s then 0 else thParam j s

lemma yParam_eq_yCurve (j k : ℕ) (hk : k < j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    yParam j (k + u) = yCurve j (k + 1) u := by
  unfold yParam
  by_cases h0 : (k : ℝ) + u ≤ 0
  · have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by linarith [hu.1]
      exact_mod_cast le_antisymm this (Nat.cast_nonneg (α := ℝ) k)
    have hu0 : u = 0 := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) k)]
    subst hk0; subst hu0; simp [yCurve_one_zero]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (j : ℝ) ≤ (k : ℝ) + u
    · have hkj : k + 1 = j := by
        have hku : (j : ℝ) ≤ (k : ℝ) + 1 := by linarith [hu.2]
        have : j ≤ k + 1 := by exact_mod_cast hku
        omega
      have hu1 : u = 1 := by
        have : (k : ℝ) + 1 ≤ (k : ℝ) + u := by
          have : (k + 1 : ℝ) = (j : ℝ) := by exact_mod_cast hkj
          linarith
        linarith [hu.2]
      subst hu1
      simp only [h1, ↓reduceIte, hkj, yCurve_last_one j (by omega)]
    · simp only [h1, ↓reduceIte]
      by_cases hu1 : u < 1
      · have hfl : Nat.floor ((k : ℝ) + u) = k := by
          rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg (α := ℝ) k), hu.1])]
          exact ⟨by linarith [hu.1], by linarith [hu1]⟩
        rw [hfl]; ring_nf
      · have hueq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
        subst hueq
        have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        rw [hfl, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, sub_self]
        exact yCurve_glue j (k + 1) (by omega)

lemma thParam_eq_thCurve (j k : ℕ) (hk : k < j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    thParam j (k + u) = thCurve j (k + 1) u := by
  unfold thParam
  by_cases h0 : (k : ℝ) + u ≤ 0
  · have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by linarith [hu.1]
      exact_mod_cast le_antisymm this (Nat.cast_nonneg (α := ℝ) k)
    have hu0 : u = 0 := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) k)]
    subst hk0; subst hu0; simp [thCurve_one_zero j (by omega)]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (j : ℝ) ≤ (k : ℝ) + u
    · have hkj : k + 1 = j := by
        have hku : (j : ℝ) ≤ (k : ℝ) + 1 := by linarith [hu.2]
        have : j ≤ k + 1 := by exact_mod_cast hku
        omega
      have hu1 : u = 1 := by
        have : (k : ℝ) + 1 ≤ (k : ℝ) + u := by
          have : (k + 1 : ℝ) = (j : ℝ) := by exact_mod_cast hkj
          linarith
        linarith [hu.2]
      subst hu1
      simp only [h1, ↓reduceIte, hkj, thCurve_last_one j (by omega)]
    · simp only [h1, ↓reduceIte]
      by_cases hu1 : u < 1
      · have hfl : Nat.floor ((k : ℝ) + u) = k := by
          rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg (α := ℝ) k), hu.1])]
          exact ⟨by linarith [hu.1], by linarith [hu1]⟩
        rw [hfl]; ring_nf
      · have hueq : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
        subst hueq
        have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        have hlt : k + 1 < j := by
          have : (k : ℝ) + 1 < (j : ℝ) := not_le.mp h1
          exact_mod_cast this
        rw [hfl, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, sub_self]
        exact (thCurve_glue j (k + 1) (by omega) hlt).symm

lemma thParam_symm (j : ℕ) (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) j) :
    thParam j s = yParam j ((j : ℝ) - s) := by
  by_cases h0 : s ≤ 0
  · have hnot_le : ¬((j : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)
    have hseq : s = 0 := le_antisymm h0 hs.1
    subst hseq
    simp only [thParam, yParam, le_rfl, ↓reduceIte, sub_zero, hnot_le]
  · by_cases h1 : (j : ℝ) ≤ s
    · have hnot_le : ¬((j : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)
      have hseq : s = (j : ℝ) := le_antisymm hs.2 h1
      subst hseq
      simp [thParam, yParam, hnot_le]
    · set k : ℕ := Nat.floor s
      have hkj : k < j := by
        have : (k : ℝ) ≤ s := Nat.floor_le hs.1
        have : (k : ℝ) < (j : ℝ) := by linarith [not_le.mp h1]
        exact_mod_cast this
      set u : ℝ := s - k
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hs.1),
        by linarith [Nat.lt_floor_add_one s]⟩
      have hseq : s = (k : ℝ) + u := by simp [u]
      have hjs : (j : ℝ) - s = ((j - 1 - k : ℕ) : ℝ) + (1 - u) := by
        have hcast : ((j - 1 - k : ℕ) : ℝ) = (j : ℝ) - 1 - (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hj]; simp
        rw [hcast, hseq]; ring
      rw [hseq, thParam_eq_thCurve j k hkj hu,
          show (j : ℝ) - ((k : ℝ) + u) = (j : ℝ) - s by rw [hseq], hjs,
          yParam_eq_yCurve j (j - 1 - k) (by omega) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      unfold thCurve
      simp only [show k + 1 ≠ 0 by omega, show k + 1 ≤ j by omega, ↓reduceIte]
      congr 1; omega

lemma strictMonoOn_yParam (j : ℕ) (_hj : 1 ≤ j) : StrictMonoOn (yParam j) (Icc (0 : ℝ) j) := by
  intro s hs t ht hst
  -- Compare across floor blocks
  have hblk_mono : ∀ k : ℕ, k < j → ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u < v →
      yParam j ((k : ℝ) + u) < yParam j ((k : ℝ) + v) := by
    intro k hk u v hu hv huv
    rw [yParam_eq_yCurve j k hk hu, yParam_eq_yCurve j k hk hv]
    exact strictMonoOn_yCurve j (k + 1) (by omega) hu hv huv
  have hblk_end : ∀ k : ℕ, k < j → ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      yParam j ((k : ℝ) + u) ≤ yParam j ((k + 1 : ℕ) : ℝ) := by
    intro k hk u hu
    rw [yParam_eq_yCurve j k hk hu]
    have h1 : yCurve j (k + 1) u ≤ yCurve j (k + 1) 1 :=
      (strictMonoOn_yCurve j (k + 1) (by omega)).monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
    have h2 : yParam j ((k + 1 : ℕ) : ℝ) = yCurve j (k + 1) 1 := by
      have := yParam_eq_yCurve j k hk ⟨zero_le_one, le_rfl⟩
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
      exact this
    linarith
  have hnat_mono : ∀ m n : ℕ, m ≤ n → n ≤ j → yParam j m ≤ yParam j n := by
    intro m n hmn hnj
    induction hmn with
    | refl => exact le_rfl
    | @step r hmr ih =>
      exact (ih (by omega)).trans (by
        have h := hblk_end r (by omega) 0 ⟨le_rfl, zero_le_one⟩
        simpa using h)
  by_cases hs_j : (j : ℝ) ≤ s
  · linarith [ht.2]
  · set ks : ℕ := Nat.floor s
    have hks_lt : ks < j := by
      have : (ks : ℝ) ≤ s := Nat.floor_le hs.1
      exact_mod_cast (show (ks : ℝ) < (j : ℝ) by linarith [not_le.mp hs_j])
    have hus : s - ks ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le hs.1), by linarith [Nat.lt_floor_add_one s]⟩
    by_cases ht_j : (j : ℝ) ≤ t
    · have hteq : t = (j : ℝ) := le_antisymm ht.2 ht_j
      subst hteq
      have h1 : yParam j s < yParam j ((ks + 1 : ℕ) : ℝ) := by
        have := hblk_mono ks hks_lt (s - ks) 1 hus ⟨zero_le_one, le_rfl⟩
          (by linarith [Nat.lt_floor_add_one s])
        rw [show (ks : ℝ) + (s - ks) = s by ring,
            show (ks : ℝ) + 1 = ((ks + 1 : ℕ) : ℝ) by push_cast; ring] at this
        exact this
      exact h1.trans_le (hnat_mono (ks + 1) j (by omega) le_rfl)
    · set kt : ℕ := Nat.floor t
      have hkt_lt : kt < j := by
        have : (kt : ℝ) ≤ t := Nat.floor_le ht.1
        exact_mod_cast (show (kt : ℝ) < (j : ℝ) by linarith [not_le.mp ht_j])
      have hut : t - kt ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le ht.1), by linarith [Nat.lt_floor_add_one t]⟩
      have hkle : ks ≤ kt := Nat.floor_mono hst.le
      by_cases hkeq : ks = kt
      · have h_sub := hblk_mono ks hks_lt (s - ks) (t - ks) hus (by rwa [hkeq]) (by linarith)
        rw [add_sub_cancel, add_sub_cancel] at h_sub
        exact h_sub
      · have hklt : ks + 1 ≤ kt := by omega
        have h1 : yParam j s < yParam j ((ks + 1 : ℕ) : ℝ) := by
          have := hblk_mono ks hks_lt (s - ks) 1 hus ⟨zero_le_one, le_rfl⟩
            (by linarith [Nat.lt_floor_add_one s])
          rw [show (ks : ℝ) + (s - ks) = s by ring,
              show (ks : ℝ) + 1 = ((ks + 1 : ℕ) : ℝ) by push_cast; ring] at this
          exact this
        have h2 : yParam j ((ks + 1 : ℕ) : ℝ) ≤ yParam j (kt : ℝ) :=
          hnat_mono (ks + 1) kt hklt (by omega)
        have h3 : yParam j (kt : ℝ) ≤ yParam j t := by
          by_cases htu : (kt : ℝ) = t
          · rw [htu]
          · have := hblk_mono kt hkt_lt 0 (t - kt) ⟨le_rfl, zero_le_one⟩ hut
              (by linarith [Nat.floor_le ht.1, lt_of_le_of_ne (Nat.floor_le ht.1) htu])
            rw [add_zero, add_sub_cancel] at this
            exact this.le
        exact h1.trans_le (h2.trans h3)

lemma strictAntiOn_thParam (j : ℕ) (hj : 1 ≤ j) : StrictAntiOn (thParam j) (Icc (0 : ℝ) j) := by
  intro s hs t ht hst
  rw [thParam_symm j hj hs, thParam_symm j hj ht]
  exact strictMonoOn_yParam j hj ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)

lemma yParam_zero (j : ℕ) : yParam j 0 = aVal j := by simp [yParam]

lemma yParam_j (j : ℕ) (hj : 1 ≤ j) : yParam j j = 1 := by
  have hnot_le : ¬((j : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)
  simp [yParam, hnot_le]

lemma continuousOn_yParam (j : ℕ) (hj : 1 ≤ j) : ContinuousOn (yParam j) (Icc (0 : ℝ) j) := by
  -- Prove by induction on k ≤ j that yParam is continuous on [0, k]
  have haux : ∀ k : ℕ, 1 ≤ k → k ≤ j → ContinuousOn (yParam j) (Icc (0 : ℝ) k) := by
    intro k hk1 hkj
    induction k with
    | zero => omega
    | succ m ih =>
      have hseg : ContinuousOn (yParam j) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        have hc : ContinuousOn (fun s => yCurve j (m + 1) (s - m))
            (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_yCurve j (m + 1) x).continuousAt).comp
            (continuous_id.sub continuous_const)).continuousOn
        refine hc.congr fun s hs => ?_
        have hu : s - (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
          exact ⟨by linarith [hs.1], by push_cast at hs; linarith [hs.2]⟩
        have := yParam_eq_yCurve j m (by omega) hu
        simpa [add_sub_cancel] using this
      cases m with
      | zero => simpa using hseg
      | succ t =>
        have h1 := ih (by omega) (by omega)
        have heq_u : Icc (0 : ℝ) ((t + 2 : ℕ) : ℝ) =
            Icc (0 : ℝ) ((t + 1 : ℕ) : ℝ) ∪ Icc ((t + 1 : ℕ) : ℝ) ((t + 2 : ℕ) : ℝ) := by
          ext s; simp only [mem_Icc, mem_union]; constructor
          · intro ⟨a, b⟩
            by_cases h : s ≤ ((t + 1 : ℕ) : ℝ)
            · left; exact ⟨a, h⟩
            · right; exact ⟨le_of_not_ge h, b⟩
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            · exact ⟨a, b.trans (by push_cast; linarith)⟩
            · exact ⟨(Nat.cast_nonneg (α := ℝ) (t + 1)).trans a, by push_cast at b ⊢; linarith⟩
        rw [heq_u]
        exact h1.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  exact haux j hj le_rfl

lemma continuousOn_thParam (j : ℕ) (hj : 1 ≤ j) : ContinuousOn (thParam j) (Icc (0 : ℝ) j) := by
  have heq : EqOn (thParam j) (fun s => yParam j ((j : ℝ) - s)) (Icc (0 : ℝ) j) :=
    fun _ hs => thParam_symm j hj hs
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_yParam j hj).comp (continuous_const.sub continuous_id).continuousOn
    (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Inverse of `yParam j` on `[a_j, 1]`, mapping `[a_j, 1] → [0, j]`. -/
noncomputable def psiCoord (j : ℕ) (y : ℝ) : ℝ :=
  if h : ∃ s ∈ Icc (0 : ℝ) j, yParam j s = y then h.choose else 0

lemma psiCoord_spec (j : ℕ) (hj : 1 ≤ j) {y : ℝ} (hy : y ∈ Icc (aVal j) 1) :
    psiCoord j y ∈ Icc (0 : ℝ) j ∧ yParam j (psiCoord j y) = y := by
  have hex : ∃ s ∈ Icc (0 : ℝ) j, yParam j s = y := by
    have h := intermediate_value_Icc (show (0 : ℝ) ≤ j by exact_mod_cast (by omega : 0 ≤ j))
      (continuousOn_yParam j hj)
    rw [yParam_zero, yParam_j j hj] at h
    exact h hy
  simp only [psiCoord, dite_eq_left hex]
  exact hex.choose_spec

lemma psiCoord_yParam (j : ℕ) (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) j) :
    psiCoord j (yParam j s) = s := by
  have hy : yParam j s ∈ Icc (aVal j) 1 := by
    rw [← yParam_zero j, ← yParam_j j hj]
    exact ⟨(strictMonoOn_yParam j hj).monotoneOn ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ j)⟩ hs hs.1,
           (strictMonoOn_yParam j hj).monotoneOn hs ⟨by exact_mod_cast (by omega : 0 ≤ j), le_rfl⟩ hs.2⟩
  have hspec := psiCoord_spec j hj hy
  exact (strictMonoOn_yParam j hj).injOn hspec.1 hs hspec.2

/-- Exact extremal profile `θ_j*` for all `j ≥ 1`. -/
noncomputable def thetaStarG (j : ℕ) (y : ℝ) : ℝ :=
  if y ≤ aVal j then 1
  else if 1 ≤ y then aVal j
  else thParam j (psiCoord j y)

lemma thetaStarG_le_a (j : ℕ) {y : ℝ} (hy : y ≤ aVal j) : thetaStarG j y = 1 := by
  simp [thetaStarG, hy]

lemma thetaStarG_yParam (j : ℕ) (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) j) :
    thetaStarG j (yParam j s) = thParam j s := by
  unfold thetaStarG
  by_cases h0 : yParam j s ≤ aVal j
  · have hseq : s = 0 := by
      have : yParam j s = yParam j 0 := le_antisymm (by rw [yParam_zero]; exact h0)
        ((strictMonoOn_yParam j hj).monotoneOn ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ j)⟩ hs hs.1)
      exact (strictMonoOn_yParam j hj).injOn hs ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ j)⟩ this
    subst hseq; simp [h0, thParam]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : 1 ≤ yParam j s
    · have hseq : s = j := by
        have : yParam j s = yParam j j := le_antisymm
          ((strictMonoOn_yParam j hj).monotoneOn hs ⟨by exact_mod_cast (by omega : 0 ≤ j), le_rfl⟩ hs.2)
          (by rw [yParam_j j hj]; exact h1)
        exact (strictMonoOn_yParam j hj).injOn hs ⟨by exact_mod_cast (by omega : 0 ≤ j), le_rfl⟩ this
      subst hseq
      have hnot_le : ¬((j : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)
      simp [h1, thParam, hnot_le]
    · simp only [h1, ↓reduceIte, psiCoord_yParam j hj hs]

lemma thetaStarG_strictAntiOn (j : ℕ) (hj : 1 ≤ j) :
    StrictAntiOn (thetaStarG j) (Icc (aVal j) 1) := by
  intro x hx y hy hxy
  have hxs := psiCoord_spec j hj hx
  have hys := psiCoord_spec j hj hy
  rw [← hxs.2, ← hys.2, thetaStarG_yParam j hj hxs.1, thetaStarG_yParam j hj hys.1]
  have hlt : psiCoord j x < psiCoord j y := by
    by_contra hc; push Not at hc
    have := (strictMonoOn_yParam j hj).monotoneOn hys.1 hxs.1 hc
    rw [hxs.2, hys.2] at this; linarith
  exact strictAntiOn_thParam j hj hxs.1 hys.1 hlt

lemma thetaStarG_antitoneOn (j : ℕ) (hj : 1 ≤ j) :
    AntitoneOn (thetaStarG j) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hxa : x ≤ aVal j
  · rw [thetaStarG_le_a j hxa]
    by_cases hya : y ≤ aVal j
    · rw [thetaStarG_le_a j hya]
    · have h1 := (thetaStarG_strictAntiOn j hj).antitoneOn
        ⟨le_rfl, (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).1.trans
          (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).2⟩
        ⟨(not_le.mp hya).le, hy.2⟩ (not_le.mp hya).le
      rwa [thetaStarG_le_a j le_rfl] at h1
  · exact (thetaStarG_strictAntiOn j hj).antitoneOn
      ⟨(not_le.mp hxa).le, hx.2⟩ ⟨(not_le.mp hxa).le.trans hxy, hy.2⟩ hxy

lemma thetaStarG_bounds (j : ℕ) (hj : 1 ≤ j) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    aVal j ≤ thetaStarG j y ∧ thetaStarG j y ≤ 1 := by
  have ha1 : aVal j ≤ 1 :=
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).1.trans
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).2
  constructor
  · have h := thetaStarG_antitoneOn j hj hy ⟨zero_le_one, le_rfl⟩ hy.2
    have h1 : thetaStarG j 1 = aVal j := by
      rw [← yParam_j j hj, thetaStarG_yParam j hj ⟨by exact_mod_cast (by omega : 0 ≤ j), le_rfl⟩]
      have hnot_le : ¬((j : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)
      simp [thParam, hnot_le]
    linarith
  · have h := thetaStarG_antitoneOn j hj ⟨le_rfl, zero_le_one⟩ hy hy.1
    rw [thetaStarG_le_a j (aVal_pos j).le] at h
    exact h

/-- Exact integral of the extremal profile: `A(θ_j*) = a_j + curveSum j 0`. -/
lemma thetaStarG_integral (j : ℕ) (hj : 1 ≤ j) :
    ∫ y in (0 : ℝ)..1, thetaStarG j y = aVal j + curveSum j 0 := by
  have ha1 : aVal j ≤ 1 :=
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).1.trans
    (yCurve_bounds j 1 (by omega) hj ⟨le_rfl, zero_le_one⟩).2
  have hint_01 : IntegrableOn (thetaStarG j) (Ioc 0 1) := by
    let θext : ℝ → ℝ := fun y => if y ≤ 0 then 1 else if y ≤ 1 then thetaStarG j y else 0
    have hθext_anti : Antitone θext := by
      intro a b hab
      by_cases ha0 : a ≤ 0
      · by_cases hb0 : b ≤ 0
        · simp [θext, ha0, hb0]
        · by_cases hb1 : b ≤ 1
          · simp [θext, ha0, hb0, hb1, (thetaStarG_bounds j hj ⟨(not_le.mp hb0).le, hb1⟩).2]
          · simp [θext, ha0, hb0, hb1]
      · have hb0 : ¬ b ≤ 0 := by linarith
        by_cases ha1' : a ≤ 1
        · by_cases hb1 : b ≤ 1
          · simp [θext, ha0, hb0, ha1', hb1]
            exact thetaStarG_antitoneOn j hj ⟨(not_le.mp ha0).le, ha1'⟩ ⟨(not_le.mp hb0).le, hb1⟩ hab
          · simp [θext, ha0, hb0, ha1', hb1]
            exact (aVal_pos j).le.trans (thetaStarG_bounds j hj ⟨(not_le.mp ha0).le, ha1'⟩).1
        · have hb1 : ¬ b ≤ 1 := by linarith
          simp [θext, ha0, hb0, ha1', hb1]
    have hmeas : AEStronglyMeasurable (thetaStarG j) (volume.restrict (Ioc 0 1)) :=
      hθext_anti.measurable.aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
          simp [θext, not_le.mpr hy.1, hy.2])
    refine IntegrableOn.of_bound (by norm_num [volume_Ioc]) hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hb := thetaStarG_bounds j hj (Ioc_subset_Icc_self hy)
    rw [Real.norm_eq_abs, abs_of_nonneg ((aVal_pos j).le.trans hb.1)]
    exact hb.2
  have hhead : ∫ y in Ioc (0 : ℝ) (aVal j), thetaStarG j y = aVal j := by
    calc ∫ y in Ioc (0 : ℝ) (aVal j), thetaStarG j y
        = ∫ _ in Ioc (0 : ℝ) (aVal j), (1 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun y hy => thetaStarG_le_a j hy.2
      _ = aVal j := by simp [(aVal_pos j).le]
  have hcov : ∀ i : Fin j,
      ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), thetaStarG j y =
      ∫ u in Ioo 0 1, thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u) := by
    intro i
    rw [← yCurve_image_Ioo j (i.val + 1) (by omega)]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := yCurve j (i.val + 1))
      (f' := fun u => yCurve j (i.val + 1) u - yCurve j i.val u)
      measurableSet_Ioo
      (fun u _ => (hasDerivAt_yCurve j (i.val + 1) u).hasDerivWithinAt)
      ((strictMonoOn_yCurve j (i.val + 1) (by omega)).injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hd := yCurve_deriv_pos j (i.val + 1) (by omega) ⟨hu.1.le, hu.2.le⟩
    simp only [Nat.add_sub_cancel] at hd
    rw [abs_of_pos hd, smul_eq_mul, mul_comm]
    congr 1
    rw [← yParam_eq_yCurve j i.val i.isLt ⟨hu.1.le, hu.2.le⟩,
        thetaStarG_yParam j hj ⟨by linarith [(Nat.cast_nonneg (α := ℝ) i.val), hu.1.le],
          by
            have hij : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ j)
            linarith [hu.2.le]⟩,
        thParam_eq_thCurve j i.val i.isLt ⟨hu.1.le, hu.2.le⟩]
  have hint_block : ∀ i : Fin j,
      IntegrableOn (fun u => thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) (Ioo 0 1) := by
    intro i
    have hc : Continuous (fun u => thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) := by
      have h1 : Continuous (thCurve j (i.val + 1)) :=
        continuous_iff_continuousAt.mpr fun u => (hasDerivAt_thCurve j (i.val + 1) (by omega) (by omega) u).continuousAt
      have h2 : Continuous (yCurve j (i.val + 1)) :=
        continuous_iff_continuousAt.mpr fun u => (hasDerivAt_yCurve j (i.val + 1) u).continuousAt
      have h3 : Continuous (yCurve j i.val) :=
        continuous_iff_continuousAt.mpr fun u => (hasDerivAt_yCurve j i.val u).continuousAt
      exact h1.mul (h2.sub h3)
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum_int_eq : ∀ (s : Finset (Fin j)),
      IntegrableOn (fun u => ∑ i ∈ s, thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) (Ioo 0 1) ∧
      (∑ i ∈ s, ∫ u in Ioo 0 1, thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u)) =
      ∫ u in Ioo 0 1, ∑ i ∈ s, thCurve j (i.val + 1) u *
        (yCurve j (i.val + 1) u - yCurve j i.val u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      have h1 := hint_block a
      refine ⟨?_, ?_⟩
      · have heq : (fun u => ∑ i ∈ insert a t, thCurve j (i.val + 1) u *
            (yCurve j (i.val + 1) u - yCurve j i.val u)) =
            fun u => thCurve j (a.val + 1) u * (yCurve j (a.val + 1) u - yCurve j a.val u) +
              ∑ i ∈ t, thCurve j (i.val + 1) u * (yCurve j (i.val + 1) u - yCurve j i.val u) := by
          ext u; exact Finset.sum_insert hat
        rw [heq]; exact h1.add ih.1
      · rw [Finset.sum_insert hat, ih.2, ← integral_add h1 ih.1]
        congr 1; ext u; exact (Finset.sum_insert hat).symm
  have htail_eq : ∫ y in Ioc (aVal j) 1, thetaStarG j y = curveSum j 0 := by
    have haux : ∀ k : ℕ, 1 ≤ k → k ≤ j →
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < k),
          ∫ y in Ioc (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), thetaStarG j y =
        ∫ y in Ioc (aVal j) (yCurve j k 1), thetaStarG j y := by
      intro k hk1 hkj
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have hfilt : Finset.univ.filter (fun i : Fin j => i.val < 1) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_singleton, yCurve_one_zero]
        | succ t =>
          have hfilt : Finset.univ.filter (fun i : Fin j => i.val < t + 2) =
              insert ⟨t + 1, by omega⟩ (Finset.univ.filter (fun i : Fin j => i.val < t + 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnotmem : (⟨t + 1, by omega⟩ : Fin j) ∉
              Finset.univ.filter (fun i : Fin j => i.val < t + 1) := by simp
          rw [hfilt, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
          simp only [yCurve_glue j (t + 1) (by omega)]
          have hsub1 : Ioc (aVal j) (yCurve j (t + 1) 1) ⊆ Ioc 0 1 := fun y hy =>
            ⟨(aVal_pos j).trans hy.1,
             hy.2.trans (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).2⟩
          have hsub2 : Ioc (yCurve j (t + 1) 1) (yCurve j (t + 2) 1) ⊆ Ioc 0 1 := fun y hy =>
            ⟨(aVal_pos j).trans_le (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).1
               |>.trans hy.1,
             hy.2.trans (yCurve_bounds j (t + 2) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).2⟩
          have hle_a : aVal j ≤ yCurve j (t + 1) 1 :=
            (yCurve_bounds j (t + 1) (by omega) (by omega) ⟨zero_le_one, le_rfl⟩).1
          have hle_b : yCurve j (t + 1) 1 ≤ yCurve j (t + 2) 1 := by
            rw [← yCurve_glue j (t + 1) (by omega)]
            exact (strictMonoOn_yCurve j (t + 2) (by omega)).monotoneOn
              ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
          rw [add_comm, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hint_01.mono_set hsub1) (hint_01.mono_set hsub2),
              Ioc_union_Ioc_eq_Ioc hle_a hle_b]
    calc ∫ y in Ioc (aVal j) 1, thetaStarG j y
        = ∫ y in Ioc (aVal j) (yCurve j j 1), thetaStarG j y := by rw [yCurve_last_one j hj]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < j),
            ∫ y in Ioc (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), thetaStarG j y :=
          (haux j hj le_rfl).symm
      _ = ∑ i : Fin j,
            ∫ y in Ioo (yCurve j (i.val + 1) 0) (yCurve j (i.val + 1) 1), thetaStarG j y := by
          rw [show Finset.univ.filter (fun i : Fin j => i.val < j) = Finset.univ by ext i; simp]
          exact Finset.sum_congr rfl fun i _ => integral_Ioc_eq_integral_Ioo
      _ = ∑ i : Fin j, ∫ u in Ioo 0 1, thCurve j (i.val + 1) u *
            (yCurve j (i.val + 1) u - yCurve j i.val u) :=
          Finset.sum_congr rfl fun i _ => hcov i
      _ = ∫ u in Ioo 0 1, curveSum j u := (hsum_int_eq Finset.univ).2
      _ = ∫ _ in Ioo (0 : ℝ) 1, curveSum j 0 :=
          setIntegral_congr_fun measurableSet_Ioo fun u _ => curveSum_const j u
      _ = curveSum j 0 := by simp
  rw [intervalIntegral.integral_of_le zero_le_one,
      ← Ioc_union_Ioc_eq_Ioc (aVal_pos j).le ha1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_01.mono_set (Ioc_subset_Ioc_right ha1))
        (hint_01.mono_set (Ioc_subset_Ioc_left (aVal_pos j).le)),
      hhead, htail_eq]

/-! ## Part 5: Optimality of the curve points (`S_j(θ_j*) = curveSum j 0`) via Claims 2.1–2.4 -/

/-- Exact value of `blockSum (thetaStarG j)` along the curve at `u ∈ [0, 1]`. -/
lemma blockSum_yCurve (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    blockSum (thetaStarG j) (fun i : Fin j => yCurve j (i.val + 1) u) = curveSum j u := by
  unfold blockSum curveSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hth : thetaStarG j (yCurve j (i.val + 1) u) = thCurve j (i.val + 1) u := by
    rw [← yParam_eq_yCurve j i.val i.isLt hu,
        thetaStarG_yParam j hj ⟨by linarith [(Nat.cast_nonneg (α := ℝ) i.val), hu.1],
          by
            have hij : (i.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ j)
            linarith [hu.2]⟩,
        thParam_eq_thCurve j i.val i.isLt hu]
  dsimp only
  rw [hth]
  split_ifs with h
  · rw [show i.val - 1 + 1 = i.val by omega]
  · have hi0 : i.val = 0 := by omega
    rw [hi0, yCurve_zero]

/-- Derivative of the single-coordinate objective `x ↦ θ_k(x)*(y_k(x) - prev) + next*(y_k(x))`
    at `x = u` inside curve segment `k`. -/
lemma hasDerivAt_coordObj (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j)
    (prev next u : ℝ) :
    HasDerivAt
      (fun x => thCurve j k x * (yCurve j k x - prev) - next * yCurve j k x)
      ((thCurve j (k + 1) u - next) * (yCurve j k u - yCurve j (k - 1) u) +
       (yCurve j (k - 1) u - prev) * (thCurve j (k + 1) u - thCurve j k u)) u := by
  have h1 := hasDerivAt_thCurve j k hk1 hkj u
  have h2 := (hasDerivAt_yCurve j k u).sub (hasDerivAt_const u prev)
  have h3 := (hasDerivAt_yCurve j k u).const_mul next
  have hd := (h1.mul h2).sub h3
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-! ## Part 5: Numerical checks `aVal 2` and `aVal 3`, and Claim 2.1 (strict separation) -/

/-- Check: `aVal 2 = 1 / (e * (e - 1))`. -/
lemma aVal_two : aVal 2 = 1 / (ee * (ee - 1)) := by
  unfold aVal
  change 1 / (ee * (ee * (1 : ℝ) - ∫ _ in (0 : ℝ)..1, (1 : ℝ))) = 1 / (ee * (ee - 1))
  simp

/-- Check: `aVal 3 = 1 / (e * (e^2 - 2e + 1/2))`. -/
lemma aVal_three : aVal 3 = 1 / (ee * (ee ^ 2 - 2 * ee + 1 / 2)) := by
  unfold aVal
  have hp1 : ∀ t : ℝ, pSeq 1 t = ee - t := by
    intro t
    show ee * (1 : ℝ) - ∫ _ in (0 : ℝ)..t, (1 : ℝ) = ee - t
    simp
  have hp2 : pSeq 2 1 = ee ^ 2 - 2 * ee + 1 / 2 := by
    show ee * pSeq 1 1 - ∫ t in (0 : ℝ)..1, pSeq 1 t = ee ^ 2 - 2 * ee + 1 / 2
    rw [hp1 1]
    have heq : ∫ t in (0 : ℝ)..1, pSeq 1 t = ∫ t in (0 : ℝ)..1, (ee - t) := by
      congr 1; ext t; exact hp1 t
    rw [heq]
    have hprim : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => ee * x - x * x / 2) (ee - u) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => ee * x) ee u := by
        simpa using (hasDerivAt_id u).const_mul ee
      have h2 : HasDerivAt (fun x : ℝ => x * x / 2) u u := by
        have hsq : HasDerivAt (fun x : ℝ => x * x) (1 * u + u * 1) u :=
          (hasDerivAt_id u).mul (hasDerivAt_id u)
        exact (hsq.div_const 2).congr_deriv (by ring)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    ring
  change 1 / (ee * pSeq 2 1) = 1 / (ee * (ee ^ 2 - 2 * ee + 1 / 2))
  rw [hp2]

/-- Auxiliary sum on a list of points, starting from `prev`. -/
def listSum (θ : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | prev, x :: xs => θ x * (x - prev) + listSum θ x xs

/-- Sum of `blockSum` in terms of `s : Fin j → ℝ` via `yParam` and `thParam`. -/
noncomputable def paramSum (j : ℕ) (s : Fin j → ℝ) : ℝ :=
  ∑ i : Fin j, thParam j (s i) *
    (yParam j (s i) - if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)

/-- The dual derivative `thCurve j (k + 1) u - thCurve j k u` is strictly negative
    for all `1 ≤ k ≤ j` and `u ∈ [0, 1]`. -/
lemma thCurve_deriv_neg (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    thCurve j (k + 1) u - thCurve j k u < 0 := by
  have hd : thCurve j (k + 1) u - thCurve j k u =
      -(yCurve j (j + 1 - k) (1 - u) - yCurve j (j + 1 - k - 1) (1 - u)) := by
    unfold thCurve
    simp only [show k ≠ 0 by omega, hkj, show k + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases hkj' : k + 1 ≤ j
    · simp only [hkj', ↓reduceIte]
      rw [show j + 1 - k - 1 = j + 1 - (k + 1) by omega]
      ring
    · have hkeq : k = j := by omega
      subst hkeq
      simp only [hkj', ↓reduceIte, Nat.add_sub_cancel_left]
      simp [yCurve]
  rw [hd]
  have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hpos := yCurve_deriv_pos j (j + 1 - k) (by omega) h1u
  linarith

/-- Helper: `yParam j` and `thParam j` values at `0` and `j`, and `aVal j < 1` for `j ≥ 2`. -/
lemma aVal_lt_one (j : ℕ) (hj : 2 ≤ j) : aVal j < 1 := by
  have h1 : yParam j 0 < yParam j j :=
    strictMonoOn_yParam j (by omega) ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ j)⟩
      ⟨by exact_mod_cast (by omega : 0 ≤ j), le_rfl⟩ (by exact_mod_cast (by omega : 0 < j))
  rwa [yParam_zero, yParam_j j (by omega)] at h1

/-- Remove adjacent duplicates from a list; preserves `listSum`. -/
noncomputable def dedupAdj : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

lemma listSum_dedupAdj (θ : ℝ → ℝ) (prev : ℝ) :
    ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ x ∈ l, prev ≤ x) →
      listSum θ prev (dedupAdj l) = listSum θ prev l
  | [], _, _ => rfl
  | [x], _, _ => rfl
  | x :: y :: rest, hp, hle => by
    unfold dedupAdj
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (by simp)
    have hp' : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have hle' : ∀ z ∈ y :: rest, y ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp').1 z hz'
    split_ifs with heq
    · subst heq
      rw [listSum_dedupAdj θ prev (x :: rest) hp' (fun z hz => (hle x (by simp)).trans (hle' z hz))]
      simp only [listSum]; ring
    · simp only [listSum]
      rw [listSum_dedupAdj θ x (y :: rest) hp' (fun z hz => hxy.trans (hle' z hz))]
      simp only [listSum]

lemma dedupAdj_length_le : ∀ l : List ℝ, (dedupAdj l).length ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    unfold dedupAdj
    split_ifs
    · exact (dedupAdj_length_le (y :: rest)).trans (by simp)
    · simpa using dedupAdj_length_le (y :: rest)

lemma dedupAdj_mem : ∀ (l : List ℝ) (w : ℝ), w ∈ dedupAdj l → w ∈ l
  | [], _, hw => by simp [dedupAdj] at hw
  | [x], w, hw => by simpa [dedupAdj] using hw
  | x :: y :: rest, w, hw => by
    simp only [dedupAdj] at hw
    split_ifs at hw
    · exact List.mem_cons_of_mem x (dedupAdj_mem (y :: rest) w hw)
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (dedupAdj_mem (y :: rest) w hw')

lemma dedupAdj_pairwise_lt : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (dedupAdj l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ x
  | x :: y :: rest, hp => by
    unfold dedupAdj
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (by simp)
    have hp' : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have ih := dedupAdj_pairwise_lt (y :: rest) hp'
    split_ifs with heq
    · exact ih
    · refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro z hz
      have hyz : y ≤ z := by
        rcases List.mem_cons.mp (dedupAdj_mem (y :: rest) z hz) with rfl | hz'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp').1 z hz'
      exact (lt_of_le_of_ne hxy heq).trans_le hyz

/-- Strictly increasing list of length `l.length + 1` in `[0, j]` with strictly larger `listSum (thetaStarG j)`. -/
lemma list_insert_strict (j : ℕ) (hj : 1 ≤ j) (prev : ℝ) (hprev_mem : prev ∈ Icc (0 : ℝ) j)
    (l : List ℝ) (hne : l ≠ []) (hsorted : l.Pairwise (· < ·))
    (hbd : ∀ x ∈ l, x ∈ Icc (0 : ℝ) j) (hge : ∀ x ∈ l, prev ≤ x)
    (hprev_lt : prev < (j : ℝ)) :
    ∃ l' : List ℝ, l'.length = l.length + 1 ∧ l'.Pairwise (· < ·) ∧
      (∀ x ∈ l', x ∈ Icc (0 : ℝ) j) ∧
      (∀ x ∈ l', prev ≤ x) ∧
      listSum (thetaStarG j) (yParam j prev) (l.map (yParam j)) <
      listSum (thetaStarG j) (yParam j prev) (l'.map (yParam j)) := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
  match l with
  | [] => exact absurd rfl hne
  | [x] =>
    have hx_mem := hbd x (by simp)
    have hpx := hge x (by simp)
    by_cases hxj : x < (j : ℝ)
    · refine ⟨[x, (j : ℝ)], by simp, by simp [hxj], ?_, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx_mem
        · simp at hz'; subst hz'; exact ⟨hj_nn, le_rfl⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hpx
        · simp at hz'; subst hz'; linarith
      · simp only [List.map_cons, List.map_nil, listSum, add_zero]
        rw [thetaStarG_yParam j hj hx_mem, thetaStarG_yParam j hj ⟨hj_nn, le_rfl⟩]
        have hth_pos : 0 < thParam j (j : ℝ) := by
          have : thParam j (j : ℝ) = aVal j := by
            simp [thParam, not_le.mpr (by exact_mod_cast hj : (0 : ℝ) < j)]
          rw [this]; exact aVal_pos j
        have hylt : yParam j x < yParam j (j : ℝ) :=
          strictMonoOn_yParam j hj hx_mem ⟨hj_nn, le_rfl⟩ hxj
        nlinarith
    · have hxeq : x = (j : ℝ) := le_antisymm hx_mem.2 (not_lt.mp hxj)
      subst hxeq
      let m : ℝ := (prev + (j : ℝ)) / 2
      have hpm : prev < m := by dsimp [m]; linarith
      have hmj : m < (j : ℝ) := by dsimp [m]; linarith
      have hm_mem : m ∈ Icc (0 : ℝ) j := ⟨hprev_mem.1.trans hpm.le, hmj.le⟩
      refine ⟨[m, (j : ℝ)], by simp, by simp [hmj], ?_, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hm_mem
        · simp at hz'; subst hz'; exact ⟨hj_nn, le_rfl⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hpm.le
        · simp at hz'; subst hz'; exact hprev_lt.le
      · simp only [List.map_cons, List.map_nil, listSum, add_zero]
        rw [thetaStarG_yParam j hj hm_mem, thetaStarG_yParam j hj ⟨hj_nn, le_rfl⟩]
        have hth_gt : thParam j (j : ℝ) < thParam j m :=
          strictAntiOn_thParam j hj hm_mem ⟨hj_nn, le_rfl⟩ hmj
        have hy_gt : yParam j prev < yParam j m :=
          strictMonoOn_yParam j hj hprev_mem hm_mem hpm
        nlinarith
  | x :: y :: rest =>
    have hxy : x < y := (List.pairwise_cons.mp hsorted).1 y (by simp)
    have hrest_lt : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    have hx_mem := hbd x (by simp)
    have hy_mem := hbd y (by simp)
    let m : ℝ := (x + y) / 2
    have hxm : x < m := by dsimp [m]; linarith
    have hmy : m < y := by dsimp [m]; linarith
    have hm_mem : m ∈ Icc (0 : ℝ) j := ⟨hx_mem.1.trans hxm.le, hmy.le.trans hy_mem.2⟩
    refine ⟨x :: m :: y :: rest, by simp, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hrest_lt⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxm
        · exact (List.pairwise_cons.mp hsorted).1 z hz'
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hmy
        · exact hmy.trans ((List.pairwise_cons.mp hrest_lt).1 z hz')
    · intro z hz
      rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]; exact hx_mem
      · rcases List.mem_cons.mp hz' with hzm | hz''
        · rw [hzm]; exact hm_mem
        · exact hbd z (List.mem_cons_of_mem x hz'')
    · intro z hz
      rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]; exact hge x (by simp)
      · rcases List.mem_cons.mp hz' with hzm | hz''
        · rw [hzm]; exact (hge x (by simp)).trans hxm.le
        · exact hge z (List.mem_cons_of_mem x hz'')
    · simp only [List.map_cons, listSum]
      rw [thetaStarG_yParam j hj hm_mem, thetaStarG_yParam j hj hy_mem]
      have hth_gt : thParam j y < thParam j m :=
        strictAntiOn_thParam j hj hm_mem hy_mem hmy
      have hy_gt : yParam j x < yParam j m :=
        strictMonoOn_yParam j hj hx_mem hm_mem hxm
      nlinarith

/-! ## Part 6: One-sided FOCs (Claim 2.2), gap propagation (Claim 2.3),
    all gaps equal 1 (Claim 2.4), `thetaStarG_Sj_le`, and `ej_is_greatest` -/

/-- If `g` attains a maximum on `[a, b]` at `a` (`a < b`) and `HasDerivAt g d a`, then `d ≤ 0`. -/
lemma deriv_nonpos_of_isMaxOn_left {g : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivAt g d a) (hmax : ∀ x ∈ Icc a b, g x ≤ g a) : d ≤ 0 := by
  by_contra hc; push Not at hc
  have hslope := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t⁻¹ • (g (a + t) - g a) :=
    hslope.eventually (Ioi_mem_nhds hc)
  have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t < b - a :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hab))
  have hmem_ioi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_slope, ht_lt⟩ := (hmem_ioi.and (hev.and hsmall)).exists
  have hgx : g (a + t) ≤ g a :=
    hmax (a + t) ⟨by linarith [mem_Ioi.mp ht_pos], by linarith [ht_lt]⟩
  rw [smul_eq_mul] at ht_slope
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr (mem_Ioi.mp ht_pos)
  nlinarith

/-- If `g` attains a maximum on `[a, b]` at `b` (`a < b`) and `HasDerivAt g d b`, then `0 ≤ d`. -/
lemma deriv_nonneg_of_isMaxOn_right {g : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivAt g d b) (hmax : ∀ x ∈ Icc a b, g x ≤ g b) : 0 ≤ d := by
  have h := deriv_nonpos_of_isMaxOn_left (g := fun x => g (a + b - x)) (d := -d) (a := a) (b := b) hab
    (by
      have hsub : HasDerivAt (fun x : ℝ => a + b - x) (-1) a := by
        convert (hasDerivAt_const a (a + b)).sub (hasDerivAt_id a) using 1
        · ext x; simp
        · ring
      have hd' : HasDerivAt g d (a + b - a) := by
        rw [show a + b - a = b by ring]; exact hd
      exact (hd'.comp a hsub).congr_deriv (by ring))
    (fun x hx => by
      rw [show a + b - a = b by ring]
      exact hmax (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  linarith

/-- Helper: `paramSum j` agrees with `blockSum (thetaStarG j)` composed with `yParam j`. -/
lemma paramSum_eq_blockSum (j : ℕ) (hj : 1 ≤ j) (s : Fin j → ℝ)
    (hs_bd : ∀ i, s i ∈ Icc (0 : ℝ) j) :
    paramSum j s = blockSum (thetaStarG j) (fun i => yParam j (s i)) := by
  unfold paramSum blockSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thetaStarG_yParam j hj (hs_bd i)]

/-- Helper: `paramSum j` of `s i = i + u` equals `curveSum j u` for `u ∈ [0, 1]`. -/
lemma paramSum_curve (j : ℕ) (_hj : 1 ≤ j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    paramSum j (fun i : Fin j => (i.val : ℝ) + u) = curveSum j u := by
  unfold paramSum curveSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [yParam_eq_yCurve j i.val i.isLt hu, thParam_eq_thCurve j i.val i.isLt hu]
  split_ifs with h
  · have := yParam_eq_yCurve j (i.val - 1) (by omega) hu
    rw [show i.val - 1 + 1 = i.val by omega] at this
    rw [this]
  · have hi0 : i.val = 0 := by omega
    rw [hi0, yCurve_zero]

/-- Helper: `thCurve j (k + 2) u = thParam j (k + u + 1)` when `k + 1 < j`. -/
lemma thCurve_succ_eq_thParam (j k : ℕ) (hk : k + 1 < j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    thCurve j (k + 2) u = thParam j ((k : ℝ) + u + 1) := by
  have h := thParam_eq_thCurve j (k + 1) hk hu
  rw [show ((k + 1 : ℕ) : ℝ) + u = (k : ℝ) + u + 1 by push_cast; ring] at h
  exact h.symm

/-- Helper: `yCurve j k u = yParam j (k + u - 1)` when `1 ≤ k < j`. -/
lemma yCurve_eq_yParam_sub_one (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k < j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    yCurve j k u = yParam j ((k : ℝ) + u - 1) := by
  have h := yParam_eq_yCurve j (k - 1) (by omega) hu
  have hcast : ((k - 1 : ℕ) : ℝ) + u = (k : ℝ) + u - 1 := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hcast, show k - 1 + 1 = k by omega] at h
  exact h.symm

/-- Core Claim 2.3(1): Right optimality condition implies `δ_{l+1} < 1` whenever `δ_l < 1`.
    Here `s_next = s (l + 1) ∈ [0, j]`, so the next value is `thParam j s_next > 0`. -/
lemma foc_right_spread (j : ℕ) (hj : 2 ≤ j) (s_prev s_cur s_next : ℝ)
    (hp_mem : s_prev ∈ Icc (0 : ℝ) j) (hc_mem : s_cur ∈ Icc (0 : ℝ) j) (hn_mem : s_next ∈ Icc (0 : ℝ) j)
    (hcur_lt_j : s_cur < (j : ℝ)) (hnext_lt_j : s_next < (j : ℝ))
    (hgap_lt : s_cur - s_prev < 1)
    (hfoc : ∀ (k : ℕ) (_hk : k < j) (u : ℝ) (_hu : u ∈ Icc (0 : ℝ) 1),
      (k : ℝ) + u = s_cur → u < 1 →
      (thCurve j (k + 2) u - thParam j s_next) * (yCurve j (k + 1) u - yCurve j k u) +
      (yCurve j k u - yParam j s_prev) * (thCurve j (k + 2) u - thCurve j (k + 1) u) ≤ 0) :
    s_next - s_cur < 1 := by
  have hj1 : 1 ≤ j := by omega
  have hjj_nn : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
  by_cases hhi : (j : ℝ) - 1 < s_cur
  · linarith [hn_mem.2]
  · set k : ℕ := Nat.floor s_cur
    set u : ℝ := s_cur - k
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hc_mem.1),
      by linarith [Nat.lt_floor_add_one s_cur]⟩
    have hu_lt : u < 1 := by linarith [Nat.lt_floor_add_one s_cur]
    have hkj : k < j := by
      have h1 : (k : ℝ) ≤ s_cur := Nat.floor_le hc_mem.1
      exact_mod_cast (show (k : ℝ) < (j : ℝ) by linarith [hcur_lt_j])
    have hcond := hfoc k hkj u hu (by simp [u]) hu_lt
    have hprev_gt : yCurve j k u < yParam j s_prev := by
      cases hk_eq : k with
      | zero =>
        rw [yCurve_zero]
        exact (aVal_pos j).trans_le (by
          rw [← yParam_zero j]
          exact (strictMonoOn_yParam j hj1).monotoneOn ⟨le_rfl, hjj_nn⟩ hp_mem hp_mem.1)
      | succ m =>
        rw [yCurve_eq_yParam_sub_one j (m + 1) (by omega) (by omega) hu]
        exact strictMonoOn_yParam j hj1
          ⟨by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m), hu.1],
           by
             have hm_lt : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ j)
             push_cast; linarith [hu.2]⟩
          hp_mem
          (by dsimp [u] at *; rw [hk_eq] at *; push_cast at *; linarith)
    have hdp := yCurve_deriv_pos j (k + 1) (by omega) hu
    simp only [Nat.add_sub_cancel] at hdp
    have hdn := thCurve_deriv_neg j (k + 1) (by omega) (by omega) hu
    have hterm2_pos : 0 < (yCurve j k u - yParam j s_prev) * (thCurve j (k + 2) u - thCurve j (k + 1) u) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hprev_gt) hdn
    have hterm1_neg : thCurve j (k + 2) u - thParam j s_next < 0 := by
      by_contra hc; push Not at hc
      linarith [mul_nonneg hc hdp.le]
    by_cases hklast : k = j - 1
    · have hsc : s_cur = (j : ℝ) - 1 := by
        have hk_eq : (k : ℝ) = (j : ℝ) - 1 := by rw [hklast, Nat.cast_sub hj1]; push_cast; ring
        have : s_cur ≤ (j : ℝ) - 1 := not_lt.mp hhi
        linarith [Nat.floor_le hc_mem.1]
      linarith [hnext_lt_j]
    · have hk_lt_jm1 : k + 1 < j := by omega
      have hth_eq := thCurve_succ_eq_thParam j k hk_lt_jm1 hu
      rw [hth_eq] at hterm1_neg
      have hsc1_mem : (k : ℝ) + u + 1 ∈ Icc (0 : ℝ) j :=
        ⟨by linarith [(Nat.cast_nonneg (α := ℝ) k), hu.1],
         by
           have hk2 : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ j)
           linarith [hu.2]⟩
      have hlt : s_next < (k : ℝ) + u + 1 := by
        by_contra hc; push Not at hc
        linarith [(strictAntiOn_thParam j hj1).antitoneOn hsc1_mem hn_mem hc]
      dsimp [u] at hlt
      linarith

/-- Core Claim 2.3(2): Left optimality condition implies `δ_{l+1} > 1` whenever `prev_y < yParam j (s_cur - 1)`. -/
lemma foc_left_spread (j : ℕ) (hj : 2 ≤ j) (prev_y s_cur s_next : ℝ)
    (hc_mem : s_cur ∈ Icc (0 : ℝ) j) (hn_mem : s_next ∈ Icc (0 : ℝ) j)
    (hcur_gt_1 : 1 < s_cur)
    (hprev_lt : prev_y < yParam j (s_cur - 1))
    (hfoc : ∀ (k : ℕ) (_hk : k < j) (u : ℝ) (_hu : u ∈ Icc (0 : ℝ) 1),
      (k : ℝ) + u = s_cur → 0 < u →
      0 ≤ (thCurve j (k + 2) u - thParam j s_next) * (yCurve j (k + 1) u - yCurve j k u) +
          (yCurve j k u - prev_y) * (thCurve j (k + 2) u - thCurve j (k + 1) u)) :
    1 < s_next - s_cur := by
  have hj1 : 1 ≤ j := by omega
  have hjj_nn : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
  have hku : ∃ k : ℕ, 1 ≤ k ∧ k < j ∧ ∃ u ∈ Icc (0 : ℝ) 1, 0 < u ∧ (k : ℝ) + u = s_cur := by
    by_cases hfl_eq : (Nat.floor s_cur : ℝ) = s_cur
    · set k0 : ℕ := Nat.floor s_cur
      have hk0_ge_2 : 2 ≤ k0 := by
        have : (1 : ℝ) < (k0 : ℝ) := by linarith
        exact_mod_cast this
      have hk0_le_j : k0 ≤ j := by
        have : (k0 : ℝ) ≤ (j : ℝ) := by linarith [hc_mem.2]
        exact_mod_cast this
      refine ⟨k0 - 1, by omega, by omega, 1, ⟨zero_le_one, le_rfl⟩, zero_lt_one, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    · set k0 : ℕ := Nat.floor s_cur
      have hk0_ge_1 : 1 ≤ k0 := by
        have hlt : (k0 : ℝ) + 1 > s_cur := Nat.lt_floor_add_one s_cur
        have : (0 : ℝ) < (k0 : ℝ) := by linarith
        exact_mod_cast this
      have hk0_lt_j : k0 < j := by
        have hle : (k0 : ℝ) ≤ s_cur := Nat.floor_le hc_mem.1
        have : (k0 : ℝ) < (j : ℝ) := by
          linarith [lt_of_le_of_ne (hle.trans hc_mem.2) fun h =>
            hfl_eq (le_antisymm hle (by linarith [hc_mem.2]))]
        exact_mod_cast this
      refine ⟨k0, hk0_ge_1, hk0_lt_j, s_cur - k0,
        ⟨sub_nonneg.mpr (Nat.floor_le hc_mem.1), by linarith [Nat.lt_floor_add_one s_cur]⟩,
        sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hc_mem.1) hfl_eq), by ring⟩
  obtain ⟨k, hk1, hkj, u, hu, hu_pos, hsum_eq⟩ := hku
  have hcond := hfoc k hkj u hu hsum_eq hu_pos
  have hy_k_eq : yCurve j k u = yParam j (s_cur - 1) := by
    rw [yCurve_eq_yParam_sub_one j k hk1 hkj hu, hsum_eq]
  have hdp := yCurve_deriv_pos j (k + 1) (by omega) hu
  simp only [Nat.add_sub_cancel] at hdp
  have hdn := thCurve_deriv_neg j (k + 1) (by omega) (by omega) hu
  have hterm2_neg : (yCurve j k u - prev_y) * (thCurve j (k + 2) u - thCurve j (k + 1) u) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hy_k_eq, hprev_lt]) hdn
  have hterm1_pos : 0 < thCurve j (k + 2) u - thParam j s_next := by
    by_contra hc; push Not at hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hc hdp.le]
  have htn_ge_a : aVal j ≤ thParam j s_next := by
    rw [← thetaStarG_yParam j hj1 hn_mem]
    exact (thetaStarG_bounds j hj1 ⟨
      (aVal_pos j).le.trans (by rw [← yParam_zero j]; exact (strictMonoOn_yParam j hj1).monotoneOn ⟨le_rfl, hjj_nn⟩ hn_mem hn_mem.1),
      by rw [← yParam_j j hj1]; exact (strictMonoOn_yParam j hj1).monotoneOn hn_mem ⟨hjj_nn, le_rfl⟩ hn_mem.2⟩).1
  by_cases hklast : k = j - 1
  · exfalso
    have hzero : thCurve j (k + 2) u = 0 := by
      unfold thCurve; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith [aVal_pos j]
  · have hk_lt_jm1 : k + 1 < j := by omega
    have hth_eq := thCurve_succ_eq_thParam j k hk_lt_jm1 hu
    rw [hth_eq, hsum_eq] at hterm1_pos
    have hsc1_mem : s_cur + 1 ∈ Icc (0 : ℝ) j :=
      ⟨by linarith [hc_mem.1], by
        have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ j)
        linarith [hu.2, hsum_eq]⟩
    have hgt : s_cur + 1 < s_next := by
      by_contra hc; push Not at hc
      linarith [(strictAntiOn_thParam j hj1).antitoneOn hn_mem hsc1_mem hc]
    linarith

/-! ## Part 7: Final assembly: `thetaStarG_Sj_le` and `ej_is_greatest` -/

/-- `paramSum j s` equals `listSum (thetaStarG j) 0 ((List.ofFn s).map (yParam j))`. -/
lemma paramSum_eq_listSum (j : ℕ) (hj : 1 ≤ j) (s : Fin j → ℝ)
    (hs_bd : ∀ i, s i ∈ Icc (0 : ℝ) j) :
    paramSum j s = listSum (thetaStarG j) 0 ((List.ofFn s).map (yParam j)) := by
  have haux : ∀ (n : ℕ) (prev : ℝ) (f : Fin n → ℝ),
      (∀ i, f i ∈ Icc (0 : ℝ) j) →
      (∑ i : Fin n, thParam j (f i) *
        (yParam j (f i) - if h : 0 < i.val then yParam j (f ⟨i.val - 1, by omega⟩) else prev)) =
      listSum (thetaStarG j) prev ((List.ofFn f).map (yParam j)) := by
    intro n
    induction n with
    | zero => intro prev f _; simp [listSum]
    | succ m ih =>
      intro prev f hf
      rw [Fin.sum_univ_succ, List.ofFn_succ, List.map_cons, listSum]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
      rw [thetaStarG_yParam j hj (hf 0)]
      congr 1
      have hrest := ih (yParam j (f 0)) (fun i : Fin m => f i.succ) (fun i => hf i.succ)
      rw [← hrest]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte]
      congr 2
      split_ifs with h
      · congr 2; ext; dsimp; omega
      · have hi0 : i.val = 0 := by omega
        congr 2; ext; exact hi0
  exact haux j 0 s hs_bd

/-- Repeatedly apply `list_insert_strict` to grow a strictly increasing list of length `≤ j`
    up to length `j` with strictly larger `listSum (thetaStarG j)`. -/
lemma list_pad_strict (j : ℕ) (hj : 1 ≤ j) (d : ℕ)
    (l : List ℝ) (hne : l ≠ []) (hsorted : l.Pairwise (· < ·))
    (hbd : ∀ x ∈ l, x ∈ Icc (0 : ℝ) j)
    (hlen : l.length + d = j) (hd_pos : 0 < d) :
    ∃ l' : List ℝ, l'.length = j ∧ l'.Pairwise (· < ·) ∧
      (∀ x ∈ l', x ∈ Icc (0 : ℝ) j) ∧
      listSum (thetaStarG j) 0 (l.map (yParam j)) <
      listSum (thetaStarG j) 0 (l'.map (yParam j)) := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  -- Note: listSum at prev = 0 vs prev = yParam j 0 = aVal j differs by θ(head) * aVal j
  -- So instead of prev = 0, insert directly using list_insert_strict on l with prev = 0's real value!
  have hstep : ∀ (m : List ℝ), m ≠ [] → m.Pairwise (· < ·) → (∀ x ∈ m, x ∈ Icc (0 : ℝ) j) →
      ∃ m' : List ℝ, m'.length = m.length + 1 ∧ m'.Pairwise (· < ·) ∧
        (∀ x ∈ m', x ∈ Icc (0 : ℝ) j) ∧
        listSum (thetaStarG j) 0 (m.map (yParam j)) <
        listSum (thetaStarG j) 0 (m'.map (yParam j)) := by
    intro m hm_ne hm_lt hm_bd
    match m with
    | [] => exact absurd rfl hm_ne
    | [x] =>
      have hx_mem := hm_bd x (by simp)
      by_cases hxj : x < (j : ℝ)
      · refine ⟨[x, (j : ℝ)], by simp, by simp [hxj], ?_, ?_⟩
        · intro z hz; rcases List.mem_cons.mp hz with hzx | hz'
          · rw [hzx]; exact hx_mem
          · simp at hz'; rw [hz']; exact ⟨hj_nn, le_rfl⟩
        · simp only [List.map_cons, List.map_nil, listSum, add_zero]
          rw [thetaStarG_yParam j hj ⟨hj_nn, le_rfl⟩]
          have hth_pos : 0 < thParam j (j : ℝ) := by
            simp [thParam, not_le.mpr hj_pos, aVal_pos j]
          have hy_lt : yParam j x < yParam j (j : ℝ) :=
            strictMonoOn_yParam j hj hx_mem ⟨hj_nn, le_rfl⟩ hxj
          nlinarith
      · have hxeq : x = (j : ℝ) := le_antisymm hx_mem.2 (not_lt.mp hxj)
        rw [hxeq]
        refine ⟨[0, (j : ℝ)], by simp, by simp [hj_pos], ?_, ?_⟩
        · intro z hz; rcases List.mem_cons.mp hz with hz0 | hz'
          · rw [hz0]; exact ⟨le_rfl, hj_nn⟩
          · simp at hz'; rw [hz']; exact ⟨hj_nn, le_rfl⟩
        · simp only [List.map_cons, List.map_nil, listSum, add_zero, sub_zero]
          rw [thetaStarG_yParam j hj ⟨le_rfl, hj_nn⟩, thetaStarG_yParam j hj ⟨hj_nn, le_rfl⟩]
          have hth0 : thParam j 0 = 1 := by simp [thParam]
          have hthj : thParam j (j : ℝ) = aVal j := by simp [thParam, not_le.mpr hj_pos]
          rw [hth0, hthj, yParam_zero, yParam_j j hj]
          have ha1 : aVal j < 1 := by
            have := strictMonoOn_yParam j hj ⟨le_rfl, hj_nn⟩ ⟨hj_nn, le_rfl⟩ hj_pos
            rwa [yParam_zero, yParam_j j hj] at this
          nlinarith [aVal_pos j, ha1]
    | x :: y :: rest =>
      have hx_mem := hm_bd x (by simp)
      have hxy : x < y := (List.pairwise_cons.mp hm_lt).1 y (by simp)
      have hy_mem := hm_bd y (by simp)
      have hrest_lt : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hm_lt).2
      let mid : ℝ := (x + y) / 2
      have hxm : x < mid := by dsimp [mid]; linarith
      have hmy : mid < y := by dsimp [mid]; linarith
      have hmid_mem : mid ∈ Icc (0 : ℝ) j := ⟨hx_mem.1.trans hxm.le, hmy.le.trans hy_mem.2⟩
      refine ⟨x :: mid :: y :: rest, by simp, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hrest_lt⟩⟩
        · intro z hz; rcases List.mem_cons.mp hz with hzm | hz'
          · rw [hzm]; exact hxm
          · exact (List.pairwise_cons.mp hm_lt).1 z hz'
        · intro z hz; rcases List.mem_cons.mp hz with hzy | hz'
          · rw [hzy]; exact hmy
          · exact hmy.trans ((List.pairwise_cons.mp hrest_lt).1 z hz')
      · intro z hz
        rcases List.mem_cons.mp hz with hzx | hz'
        · rw [hzx]; exact hx_mem
        · rcases List.mem_cons.mp hz' with hzm | hz''
          · rw [hzm]; exact hmid_mem
          · exact hm_bd z (List.mem_cons_of_mem x hz'')
      · simp only [List.map_cons, listSum]
        rw [thetaStarG_yParam j hj hmid_mem, thetaStarG_yParam j hj hy_mem]
        have hth_gt : thParam j y < thParam j mid :=
          strictAntiOn_thParam j hj hmid_mem hy_mem hmy
        have hy_gt : yParam j x < yParam j mid :=
          strictMonoOn_yParam j hj hx_mem hmid_mem hxm
        nlinarith
  induction d generalizing l with
  | zero => omega
  | succ t ih =>
    obtain ⟨l1, hlen1, hlt1, hbd1, hsum1⟩ := hstep l hne hsorted hbd
    cases t with
    | zero => exact ⟨l1, by omega, hlt1, hbd1, hsum1⟩
    | succ t' =>
      have hl1_ne : l1 ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
      obtain ⟨l', hlen', hlt', hbd', hsum'⟩ := ih l1 hl1_ne hlt1 hbd1 (by omega) (by omega)
      exact ⟨l', hlen', hlt', hbd', hsum1.trans hsum'⟩

/-- Every global maximizer of `paramSum j` on `[0, j]^j` (monotone) is strictly increasing! -/
lemma strictMono_of_isMax_paramSum (j : ℕ) (hj : 1 ≤ j) (s : Fin j → ℝ)
    (hs_mono : Monotone s) (hs_bd : ∀ i, s i ∈ Icc (0 : ℝ) j)
    (hs_max : ∀ w : Fin j → ℝ, Monotone w → (∀ i, w i ∈ Icc (0 : ℝ) j) →
      paramSum j w ≤ paramSum j s) :
    StrictMono s := by
  have hdedup_lt : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∃ i : ℕ, ∃ hi : i + 1 < l.length,
      l[i] = l[i + 1]) → (dedupAdj l).length < l.length := by
    intro l
    induction l with
    | nil => rintro _ ⟨i, hi, _⟩; simp at hi
    | cons x rest ih =>
      cases rest with
      | nil => rintro _ ⟨i, hi, _⟩; simp at hi
      | cons y rest' =>
        intro hp ⟨i, hi, heq⟩
        unfold dedupAdj
        split_ifs with hxy
        · exact (dedupAdj_length_le (y :: rest')).trans_lt (by simp)
        · cases i with
          | zero => exact absurd heq hxy
          | succ i' =>
            simp only [List.length_cons] at hi ⊢
            have hp' := (List.pairwise_cons.mp hp).2
            have hlt := ih hp' ⟨i', by simp at hi ⊢; omega, heq⟩
            exact Nat.succ_lt_succ hlt
  by_contra hnot
  have hdup : ∃ i : ℕ, ∃ hi : i + 1 < j, s ⟨i, by omega⟩ = s ⟨i + 1, hi⟩ := by
    by_contra hnd; push Not at hnd
    apply hnot
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ hd : a.val + d < j, 0 < d →
        s a < s ⟨a.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _ h; omega
      | succ d' ih =>
        intro hlt _
        cases d' with
        | zero =>
          exact lt_of_le_of_ne (hs_mono (show a.val ≤ a.val + 1 by omega)) (hnd a.val hlt)
        | succ d'' =>
          exact (ih (by omega) (by omega)).trans
            (lt_of_le_of_ne (hs_mono (show a.val + (d'' + 1) ≤ a.val + (d'' + 2) by omega))
              (hnd (a.val + (d'' + 1)) (by omega)))
    have := hstep (b.val - a.val) (by omega) (by omega)
    have hbeq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin j) = b := by ext; dsimp; omega
    rwa [hbeq] at this
  let l := List.ofFn s
  have hl_sorted : l.Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr (fun a b hab => hs_mono hab.le)
  have hl_dup : ∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i] = l[i + 1] := by
    obtain ⟨i, hi, heq⟩ := hdup
    refine ⟨i, by simp [l, hi], ?_⟩
    simpa [l] using heq
  have hd_len_lt : (dedupAdj l).length < j := by
    have := hdedup_lt l hl_sorted hl_dup
    simpa [l] using this
  have hd_ne : dedupAdj l ≠ [] := by
    have haux : ∀ t : List ℝ, t ≠ [] → dedupAdj t ≠ [] := by
      intro t ht
      induction t with
      | nil => exact absurd rfl ht
      | cons a t' iht =>
        cases t' with
        | nil => simp [dedupAdj]
        | cons b t'' =>
          unfold dedupAdj; split_ifs
          · exact iht (by simp)
          · simp
    exact haux l (by intro h0; have := congrArg List.length h0; simp [l] at this; omega)
  have hd_bd : ∀ x ∈ dedupAdj l, x ∈ Icc (0 : ℝ) j := fun x hx => by
    have := dedupAdj_mem l x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp this
    exact hs_bd i
  obtain ⟨l', hlen', hlt', hbd', hsum_lt⟩ := list_pad_strict j hj (j - (dedupAdj l).length)
    (dedupAdj l) hd_ne (dedupAdj_pairwise_lt l hl_sorted) hd_bd (by omega) (by omega)
  let w : Fin j → ℝ := fun i => l'[i.val]'(by omega)
  have hw_mono : Monotone w := by
    intro a b hab
    by_cases heq : a = b
    · rw [heq]
    · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => heq (Fin.ext h))
      exact (List.pairwise_iff_getElem.mp hlt' a.val b.val (by omega) (by omega) hlt).le
  have hw_bd : ∀ i, w i ∈ Icc (0 : ℝ) j := fun i => hbd' (w i) (List.getElem_mem _)
  have hw_eq : List.ofFn w = l' := List.ext_getElem (by simp [hlen']) (fun i h1 h2 => by simp [w])
  have hsum_w : paramSum j w = listSum (thetaStarG j) 0 (l'.map (yParam j)) := by
    rw [paramSum_eq_listSum j hj w hw_bd, hw_eq]
  have hsum_s : paramSum j s = listSum (thetaStarG j) 0 ((dedupAdj l).map (yParam j)) := by
    rw [paramSum_eq_listSum j hj s hs_bd]
    have haux : ∀ (prev : ℝ) (t : List ℝ), t.Pairwise (· ≤ ·) → (∀ x ∈ t, x ∈ Icc (0 : ℝ) j) →
        (∀ x ∈ t, prev ≤ yParam j x) →
        listSum (thetaStarG j) prev ((dedupAdj t).map (yParam j)) =
        listSum (thetaStarG j) prev (t.map (yParam j)) := by
      intro prev t
      induction t generalizing prev with
      | nil => intro _ _ _; rfl
      | cons a t' iht =>
        cases t' with
        | nil => intro _ _ _; rfl
        | cons b t'' =>
          intro hp ht hle
          unfold dedupAdj
          have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
          have hp' := (List.pairwise_cons.mp hp).2
          have ht' : ∀ x ∈ b :: t'', x ∈ Icc (0 : ℝ) j := fun x hx => ht x (List.mem_cons_of_mem a hx)
          have hle' : ∀ x ∈ b :: t'', yParam j b ≤ yParam j x := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact (strictMonoOn_yParam j hj).monotoneOn (ht' b (by simp)) (ht' x hx)
                ((List.pairwise_cons.mp hp').1 x hx')
          split_ifs with heq
          · subst heq
            rw [iht prev hp' ht' (fun x hx => (hle a (by simp)).trans (hle' x hx))]
            simp only [List.map_cons, listSum]; ring
          · simp only [List.map_cons, listSum]
            rw [iht (yParam j a) hp' ht' (fun x hx =>
              ((strictMonoOn_yParam j hj).monotoneOn (ht a (by simp)) (ht' b (by simp)) hab).trans (hle' x hx))]
            simp only [List.map_cons, listSum]
    exact (haux 0 l hl_sorted (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hs_bd i)
      (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (aVal_pos j).le.trans (by
          rw [← yParam_zero j]
          exact (strictMonoOn_yParam j hj).monotoneOn ⟨le_rfl, by exact_mod_cast (by omega : 0 ≤ j)⟩ (hs_bd i) (hs_bd i).1))).symm
  linarith [hs_max w hw_mono hw_bd]

/-- Global optimality: for every `j ≥ 1` and every monotone `z : Fin j → ℝ` in `[0, 1]`,
    `blockSum (thetaStarG j) z ≤ curveSum j 0`. -/
theorem thetaStarG_Sj_le (j : ℕ) (hj : 1 ≤ j) (z0 : Fin j → ℝ)
    (hz0_mono : Monotone z0) (hz0_bd : ∀ i, 0 ≤ z0 i ∧ z0 i ≤ 1) :
    blockSum (thetaStarG j) z0 ≤ curveSum j 0 := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  -- Step 1: Compact simplex Δ_s = {s : Fin j → ℝ | Monotone s ∧ ∀ i, s i ∈ [0, j]}
  let Δs : Set (Fin j → ℝ) := {s | Monotone s ∧ ∀ i, s i ∈ Icc (0 : ℝ) j}
  have hΔs_compact : IsCompact Δs := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin j => Icc (0 : ℝ) j) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed Δs := by
      have h1 : IsClosed {s : Fin j → ℝ | Monotone s} := by
        rw [show {s : Fin j → ℝ | Monotone s} =
            ⋂ (a : Fin j) (b : Fin j) (_ : a ≤ b), {s | s a ≤ s b} by ext s; simp [Monotone]]
        exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply a) (continuous_apply b)
      have h2 : IsClosed {s : Fin j → ℝ | ∀ i, s i ∈ Icc (0 : ℝ) j} := by
        rw [show {s : Fin j → ℝ | ∀ i, s i ∈ Icc (0 : ℝ) j} =
            ⋂ i : Fin j, {s | 0 ≤ s i ∧ s i ≤ (j : ℝ)} by ext s; simp]
        exact isClosed_iInter fun i =>
          (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed fun s hs i _ => hs.2 i
  have hf_cont : ContinuousOn (paramSum j) Δs := by
    unfold paramSum
    have hterm_c : ∀ i : Fin j, ContinuousOn (fun s : Fin j → ℝ =>
        thParam j (s i) * (yParam j (s i) - if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)) Δs := by
      intro i
      have hc1 : ContinuousOn (fun s : Fin j → ℝ => thParam j (s i)) Δs :=
        (continuousOn_thParam j hj).comp (continuous_apply i).continuousOn fun s hs => hs.2 i
      have hc2 : ContinuousOn (fun s : Fin j → ℝ => yParam j (s i)) Δs :=
        (continuousOn_yParam j hj).comp (continuous_apply i).continuousOn fun s hs => hs.2 i
      have hc3 : ContinuousOn (fun s : Fin j → ℝ =>
          if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0) Δs := by
        split_ifs
        · exact (continuousOn_yParam j hj).comp (continuous_apply _).continuousOn fun s hs => hs.2 _
        · exact continuousOn_const
      exact hc1.mul (hc2.sub hc3)
    have hsum_c : ∀ fs : Finset (Fin j), ContinuousOn (fun s : Fin j → ℝ =>
        ∑ i ∈ fs, thParam j (s i) *
          (yParam j (s i) - if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)) Δs := by
      intro fs
      induction fs using Finset.induction_on with
      | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Fin j → ℝ => (0 : ℝ)) Δs)
      | @insert a t hat ih =>
        have heq : (fun s : Fin j → ℝ => ∑ i ∈ insert a t, thParam j (s i) *
            (yParam j (s i) - if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)) =
            fun s => thParam j (s a) *
              (yParam j (s a) - if h : 0 < a.val then yParam j (s ⟨a.val - 1, by omega⟩) else 0) +
              ∑ i ∈ t, thParam j (s i) *
                (yParam j (s i) - if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0) := by
          ext s; exact Finset.sum_insert hat
        rw [heq]; exact (hterm_c a).add ih
    exact hsum_c Finset.univ
  have hΔs_ne : Δs.Nonempty := ⟨fun i => (i.val : ℝ),
    fun a b hab => Nat.cast_le.mpr hab,
    fun i => ⟨Nat.cast_nonneg i.val, Nat.cast_le.mpr i.isLt.le⟩⟩
  obtain ⟨s, hs_mem, hs_max⟩ := hΔs_compact.exists_isMaxOn hΔs_ne hf_cont
  -- Step 2: Reduce z0 to some s0 ∈ Δs with blockSum (thetaStarG j) z0 ≤ paramSum j s0
  have hz0_le_s : blockSum (thetaStarG j) z0 ≤ paramSum j s := by
    let s0 : Fin j → ℝ := fun i => if z0 i ≤ aVal j then 0 else psiCoord j (z0 i)
    have hs0_bd : ∀ i, s0 i ∈ Icc (0 : ℝ) j := fun i => by
      dsimp only [s0]; split_ifs with h
      · exact ⟨le_rfl, hj_nn⟩
      · exact (psiCoord_spec j hj ⟨(not_le.mp h).le, (hz0_bd i).2⟩).1
    have hs0_mono : Monotone s0 := by
      intro a b hab
      dsimp only [s0]; split_ifs with ha hb hb
      · exact le_rfl
      · exact (psiCoord_spec j hj ⟨(not_le.mp hb).le, (hz0_bd b).2⟩).1.1
      · linarith [hz0_mono hab]
      · have hpa := psiCoord_spec j hj ⟨(not_le.mp ha).le, (hz0_bd a).2⟩
        have hpb := psiCoord_spec j hj ⟨(not_le.mp hb).le, (hz0_bd b).2⟩
        by_contra hc; push Not at hc
        have := strictMonoOn_yParam j hj hpb.1 hpa.1 hc
        rw [hpa.2, hpb.2] at this; linarith [hz0_mono hab]
    have hle_s0 : blockSum (thetaStarG j) z0 ≤ paramSum j s0 := by
      -- Telescoping clamp lemma: raising every z_i ≤ aVal j up to aVal j weakly increases blockSum!
      rw [paramSum_eq_blockSum j hj s0 hs0_bd]
      have hy_eq : (fun i => yParam j (s0 i)) = fun i => max (aVal j) (z0 i) := by
        ext i; dsimp only [s0]; split_ifs with h
        · rw [yParam_zero, max_eq_left h]
        · rw [(psiCoord_spec j hj ⟨(not_le.mp h).le, (hz0_bd i).2⟩).2, max_eq_right (not_le.mp h).le]
      rw [hy_eq]
      -- General telescoping inequality by induction on list length!
      have hclamp_list : ∀ (prev : ℝ) (l : List ℝ), prev ∈ Icc (0 : ℝ) 1 →
          (∀ x ∈ l, x ∈ Icc (0 : ℝ) 1) → l.Pairwise (· ≤ ·) → (∀ x ∈ l, prev ≤ x) →
          listSum (thetaStarG j) prev l ≤
          (max (aVal j) prev - prev) +
          listSum (thetaStarG j) (max (aVal j) prev) (l.map (max (aVal j))) := by
        intro prev l
        induction l generalizing prev with
        | nil => intro _ _ _ _; simp [listSum]
        | cons x rest ih =>
          intro hprev hl hsorted hge
          have hx := hl x (by simp)
          have hrest : ∀ z ∈ rest, z ∈ Icc (0 : ℝ) 1 := fun z hz => hl z (List.mem_cons_of_mem x hz)
          have hrest_s := (List.pairwise_cons.mp hsorted).2
          have hrest_ge : ∀ z ∈ rest, x ≤ z := fun z hz => (List.pairwise_cons.mp hsorted).1 z hz
          have hih := ih x hx hrest hrest_s hrest_ge
          simp only [List.map_cons, listSum]
          by_cases hx_le : x ≤ aVal j
          · have hprev_le : prev ≤ aVal j := (hge x (by simp)).trans hx_le
            rw [thetaStarG_le_a j hx_le, max_eq_left hx_le, max_eq_left hprev_le,
                thetaStarG_le_a j le_rfl]
            rw [max_eq_left hx_le] at hih
            linarith
          · have hth_le : thetaStarG j x ≤ 1 := (thetaStarG_bounds j hj hx).2
            rw [max_eq_right (not_le.mp hx_le).le] at hih ⊢
            have hprev_le_max : prev ≤ max (aVal j) prev := le_max_right _ _
            nlinarith [hih, hth_le, hprev_le_max]
      have hlist_eq : ∀ (n : ℕ) (p : ℝ) (f : Fin n → ℝ),
          (∑ i : Fin n, thetaStarG j (f i) *
            (f i - if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else p)) =
          listSum (thetaStarG j) p (List.ofFn f) := by
        intro n
        induction n with
        | zero => intro p f; simp [listSum]
        | succ m ih =>
          intro p f
          rw [Fin.sum_univ_succ, List.ofFn_succ, listSum]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
          congr 1
          rw [← ih (f 0) (fun i : Fin m => f i.succ)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte]
          refine congrArg (thetaStarG j (f i.succ) * ·) (congrArg (f i.succ - ·) ?_)
          by_cases h : 0 < i.val
          · rw [dite_eq_left h]; exact congrArg f (Fin.ext (by dsimp; omega))
          · rw [dite_eq_right h]; exact congrArg f (Fin.ext (by dsimp; omega))
      unfold blockSum
      rw [hlist_eq j 0 z0, hlist_eq j 0 (fun i => max (aVal j) (z0 i))]
      have hmap_eq : List.ofFn (fun i => max (aVal j) (z0 i)) = (List.ofFn z0).map (max (aVal j)) :=
        (List.map_ofFn (f := z0) (g := max (aVal j))).symm
      rw [hmap_eq]
      have hl_sorted := List.pairwise_ofFn.mpr fun a b hab => hz0_mono hab.le
      have hl_bd : ∀ x ∈ List.ofFn z0, x ∈ Icc (0 : ℝ) 1 :=
        fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hz0_bd i
      have hl_ge : ∀ x ∈ List.ofFn z0, (0 : ℝ) ≤ x :=
        fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (hz0_bd i).1
      cases h0 : List.ofFn z0 with
      | nil => simp [listSum]
      | cons hd tl =>
        rw [h0] at hl_sorted hl_bd hl_ge
        by_cases hhd : hd ≤ aVal j
        · have hstep := hclamp_list hd tl (hl_bd hd (by simp))
            (fun x hx => hl_bd x (List.mem_cons_of_mem hd hx))
            (List.pairwise_cons.mp hl_sorted).2
            (fun x hx => (List.pairwise_cons.mp hl_sorted).1 x hx)
          rw [max_eq_left hhd] at hstep
          simp only [List.map_cons, listSum, sub_zero, thetaStarG_le_a j hhd,
                     max_eq_left hhd, thetaStarG_le_a j le_rfl]
          linarith
        · have hmap_id : (hd :: tl).map (max (aVal j)) = hd :: tl := by
            conv_rhs => rw [← List.map_id (hd :: tl)]
            refine List.map_congr_left fun x hx => ?_
            have hxge : hd ≤ x := by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_rfl
              · exact (List.pairwise_cons.mp hl_sorted).1 x hx'
            exact max_eq_right ((not_le.mp hhd).le.trans hxge)
          rw [hmap_id]
    exact hle_s0.trans (hs_max ⟨hs0_mono, hs0_bd⟩)
  suffices hparam_le : paramSum j s ≤ curveSum j 0 from hz0_le_s.trans hparam_le
  -- Step 3: Claim 2.1: s is strictly increasing!
  have hs_strict : StrictMono s :=
    strictMono_of_isMax_paramSum j hj s hs_mem.1 hs_mem.2 fun w hwm hwb => hs_max ⟨hwm, hwb⟩
  -- For j = 1: s 0 ∈ [0, 1], paramSum = curveSum j (s 0) = curveSum j 0!
  by_cases hj1_eq : j = 1
  · subst hj1_eq
    have hu : s 0 ∈ Icc (0 : ℝ) 1 := hs_mem.2 0
    have heq_s : s = fun i : Fin 1 => (i.val : ℝ) + s 0 := by ext i; fin_cases i; simp
    rw [heq_s, paramSum_curve 1 le_rfl hu, curveSum_const]
  have hj2 : 2 ≤ j := by omega
  -- Step 4: One-sided FOCs at every index i : Fin j (Claim 2.2), via shared update-difference lemma
  have hupd_sub : ∀ (i : Fin j) (k : ℕ) (hk : k < j) (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
      (k : ℝ) + u = s i →
      let prev : ℝ := if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0
      let next : ℝ := if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0
      paramSum j (Function.update s i ((k : ℝ) + v)) - paramSum j s =
        (thCurve j (k + 1) v * (yCurve j (k + 1) v - prev) - next * yCurve j (k + 1) v) -
        (thCurve j (k + 1) u * (yCurve j (k + 1) u - prev) - next * yCurve j (k + 1) u) := by
    intro i k hk u v hu hv hku
    dsimp only
    let w : Fin j → ℝ := Function.update s i ((k : ℝ) + v)
    let prev : ℝ := if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0
    let next : ℝ := if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0
    change paramSum j w - paramSum j s = _
    unfold paramSum
    rw [← Finset.sum_sub_distrib]
    have hkeep : ∀ r : Fin j, r ≠ i → r.val ≠ i.val + 1 →
        thParam j (w r) * (yParam j (w r) - if h : 0 < r.val then yParam j (w ⟨r.val - 1, by omega⟩) else 0) -
        thParam j (s r) * (yParam j (s r) - if h : 0 < r.val then yParam j (s ⟨r.val - 1, by omega⟩) else 0) = 0 := by
      intro r hr1 hr2
      have hwr : w r = s r := Function.update_of_ne hr1 ..
      rw [hwr]
      by_cases hp : 0 < r.val
      · rw [dif_pos hp, dif_pos hp]
        have hne : (⟨r.val - 1, by omega⟩ : Fin j) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hwp : w ⟨r.val - 1, by omega⟩ = s ⟨r.val - 1, by omega⟩ := Function.update_of_ne hne ..
        rw [hwp]; ring
      · rw [dif_neg hp, dif_neg hp]; ring
    have hwi : w i = (k : ℝ) + v := Function.update_self i ((k : ℝ) + v) s
    have hprev_w : (if h : 0 < i.val then yParam j (w ⟨i.val - 1, by omega⟩) else 0) = prev := by
      dsimp only [prev]
      by_cases hp : 0 < i.val
      · rw [dif_pos hp, dif_pos hp]
        have hne : (⟨i.val - 1, by omega⟩ : Fin j) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [show w ⟨i.val - 1, by omega⟩ = s ⟨i.val - 1, by omega⟩ from Function.update_of_ne hne ..]
      · rw [dif_neg hp, dif_neg hp]
    have hprev_s : (if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0) = prev := rfl
    by_cases hsucc : i.val + 1 < j
    · let i1 : Fin j := ⟨i.val + 1, hsucc⟩
      have hi1_ne : i1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hall : Finset.univ = ({i, i1} : Finset (Fin j)) ∪
          Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and, i1]
        constructor
        · intro _
          by_cases h1 : r = i
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : r.val = i.val + 1
            · exact Or.inl (Or.inr (Fin.ext h2))
            · exact Or.inr ⟨h1, h2⟩
        · intro _; trivial
      have hdisj : Disjoint ({i, i1} : Finset (Fin j))
          (Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        rcases hr1 with rfl | rfl
        · exact hr2.1 rfl
        · exact hr2.2 rfl
      rw [hall, Finset.sum_union hdisj]
      have hzero_rest : ∑ r ∈ Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1),
          (thParam j (w r) * (yParam j (w r) - if h : 0 < r.val then yParam j (w ⟨r.val - 1, by omega⟩) else 0) -
           thParam j (s r) * (yParam j (s r) - if h : 0 < r.val then yParam j (s ⟨r.val - 1, by omega⟩) else 0)) = 0 :=
        Finset.sum_eq_zero fun r hr => hkeep r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      rw [hzero_rest, add_zero, Finset.sum_pair hi1_ne.symm]
      have hwi1 : w i1 = s i1 := Function.update_of_ne hi1_ne ..
      have hi1_pos : 0 < i1.val := by dsimp [i1]; omega
      have hprev_i1 : (⟨i1.val - 1, by omega⟩ : Fin j) = i := rfl
      rw [hwi, hwi1, hprev_w, hprev_s, dite_eq_left hi1_pos, dite_eq_left hi1_pos, hprev_i1, hwi,
          yParam_eq_yCurve j k hk hv, thParam_eq_thCurve j k hk hv,
          ← hku, yParam_eq_yCurve j k hk hu, thParam_eq_thCurve j k hk hu]
      rw [dite_eq_left hsucc]
      dsimp only [i1]
      ring
    · have hall : Finset.univ = ({i} : Finset (Fin j)) ∪
          Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_filter, true_and]; constructor
        · intro _; by_cases h : r = i
          · exact Or.inl h
          · exact Or.inr ⟨h, by omega⟩
        · intro _; trivial
      have hdisj : Disjoint ({i} : Finset (Fin j))
          (Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        exact hr2.1 hr1
      rw [hall, Finset.sum_union hdisj]
      have hzero_rest : ∑ r ∈ Finset.univ.filter (fun r : Fin j => r ≠ i ∧ r.val ≠ i.val + 1),
          (thParam j (w r) * (yParam j (w r) - if h : 0 < r.val then yParam j (w ⟨r.val - 1, by omega⟩) else 0) -
           thParam j (s r) * (yParam j (s r) - if h : 0 < r.val then yParam j (s ⟨r.val - 1, by omega⟩) else 0)) = 0 :=
        Finset.sum_eq_zero fun r hr => hkeep r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      rw [hzero_rest, add_zero, Finset.sum_singleton]
      rw [hwi, hprev_w, hprev_s, yParam_eq_yCurve j k hk hv, thParam_eq_thCurve j k hk hv,
          ← hku, yParam_eq_yCurve j k hk hu, thParam_eq_thCurve j k hk hu]
      rw [dif_neg hsucc]
      ring
  have hfoc_r : ∀ (i : Fin j) (k : ℕ) (hk : k < j) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      (k : ℝ) + u = s i → u < 1 →
      (thCurve j (k + 2) u - (if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0)) *
        (yCurve j (k + 1) u - yCurve j k u) +
      (yCurve j k u - (if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)) *
        (thCurve j (k + 2) u - thCurve j (k + 1) u) ≤ 0 := by
    intro i k hk u hu hku hu_lt
    let prev : ℝ := if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0
    let next : ℝ := if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0
    let b_hi : ℝ := if h : i.val + 1 < j then min 1 (s ⟨i.val + 1, h⟩ - (k : ℝ)) else 1
    have hu_lt_b : u < b_hi := by
      dsimp only [b_hi]
      by_cases h : i.val + 1 < j
      · rw [dif_pos h]; refine lt_min hu_lt ?_
        have := hs_strict (show i < ⟨i.val + 1, h⟩ by show i.val < i.val + 1; omega); linarith
      · rw [dif_neg h]; exact hu_lt
    have hd := hasDerivAt_coordObj j (k + 1) (by omega) (by omega) prev next u
    simp only [Nat.add_sub_cancel] at hd
    refine deriv_nonpos_of_isMaxOn_left hu_lt_b hd fun v hv => ?_
    have hv_le1 : v ≤ 1 := hv.2.trans (by dsimp only [b_hi]; split_ifs; exact min_le_left _ _; exact le_rfl)
    have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv_le1⟩
    let w : Fin j → ℝ := Function.update s i ((k : ℝ) + v)
    have hw_mem : w ∈ Δs := by
      constructor
      · intro a b hab
        dsimp only [w]
        by_cases ha : a = i
        · by_cases hb : b = i
          · rw [ha, hb]
          · rw [ha, Function.update_self, Function.update_of_ne hb]
            have hlt : i.val < b.val := lt_of_le_of_ne (ha ▸ hab) (fun h => hb (Fin.ext h.symm))
            have hsucc : i.val + 1 < j := by omega
            have h1 : (k : ℝ) + v ≤ s ⟨i.val + 1, hsucc⟩ := by
              have hvb := hv.2; dsimp only [b_hi] at hvb; rw [dite_eq_left hsucc] at hvb
              linarith [hvb.trans (min_le_right _ _)]
            exact h1.trans (hs_mem.1 (show (⟨i.val + 1, hsucc⟩ : Fin j) ≤ b by show i.val + 1 ≤ b.val; omega))
        · by_cases hb : b = i
          · rw [hb, Function.update_of_ne ha, Function.update_self]
            have hle : a ≤ i := hb ▸ hab
            exact (hs_mem.1 hle).trans (by linarith [hv.1])
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hs_mem.1 hab
      · intro r; dsimp only [w]
        by_cases hr : r = i
        · rw [hr, Function.update_self]
          have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k, hv_mem.1], by linarith [hv_mem.2]⟩
        · rw [Function.update_of_ne hr]; exact hs_mem.2 r
    have hdiff := hs_max hw_mem
    have hsub := hupd_sub i k hk u v hu hv_mem hku
    change paramSum j w ≤ paramSum j s at hdiff
    dsimp only [w] at hdiff
    dsimp only at hsub
    dsimp only [prev, next] at hsub ⊢
    linarith
  have hfoc_l : ∀ (i : Fin j) (k : ℕ) (hk : k < j) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      (k : ℝ) + u = s i → 0 < u →
      0 ≤ (thCurve j (k + 2) u - (if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0)) *
        (yCurve j (k + 1) u - yCurve j k u) +
      (yCurve j k u - (if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0)) *
        (thCurve j (k + 2) u - thCurve j (k + 1) u) := by
    intro i k hk u hu hku hu_pos
    let prev : ℝ := if h : 0 < i.val then yParam j (s ⟨i.val - 1, by omega⟩) else 0
    let next : ℝ := if h : i.val + 1 < j then thParam j (s ⟨i.val + 1, h⟩) else 0
    let a_lo : ℝ := if h : 0 < i.val then max 0 (s ⟨i.val - 1, by omega⟩ - (k : ℝ)) else 0
    have ha_lt_u : a_lo < u := by
      dsimp only [a_lo]
      by_cases h : 0 < i.val
      · rw [dif_pos h]; refine max_lt hu_pos ?_
        have := hs_strict (show (⟨i.val - 1, by omega⟩ : Fin j) < i by show i.val - 1 < i.val; omega); linarith
      · rw [dif_neg h]; exact hu_pos
    have hd := hasDerivAt_coordObj j (k + 1) (by omega) (by omega) prev next u
    simp only [Nat.add_sub_cancel] at hd
    refine deriv_nonneg_of_isMaxOn_right ha_lt_u hd fun v hv => ?_
    have ha_nn : (0 : ℝ) ≤ a_lo := by dsimp only [a_lo]; split_ifs; exact le_max_left _ _; exact le_rfl
    have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨ha_nn.trans hv.1, hv.2.trans hu.2⟩
    let w : Fin j → ℝ := Function.update s i ((k : ℝ) + v)
    have hw_mem : w ∈ Δs := by
      constructor
      · intro a b hab
        dsimp only [w]
        by_cases ha : a = i
        · by_cases hb : b = i
          · rw [ha, hb]
          · rw [ha, Function.update_self, Function.update_of_ne hb]
            have hle : i ≤ b := ha ▸ hab
            exact (by linarith [hv.2] : (k : ℝ) + v ≤ s i).trans (hs_mem.1 hle)
        · by_cases hb : b = i
          · rw [hb, Function.update_of_ne ha, Function.update_self]
            have hlt : a.val < i.val := lt_of_le_of_ne (hb ▸ hab) (fun h => ha (Fin.ext h))
            have hprev_ex : 0 < i.val := by omega
            have h1 : s ⟨i.val - 1, by omega⟩ ≤ (k : ℝ) + v := by
              have hvb := hv.1; dsimp only [a_lo] at hvb; rw [dite_eq_left hprev_ex] at hvb
              linarith [(le_max_right (0 : ℝ) (s ⟨i.val - 1, by omega⟩ - (k : ℝ))).trans hvb]
            exact (hs_mem.1 (show a ≤ (⟨i.val - 1, by omega⟩ : Fin j) by show a.val ≤ i.val - 1; omega)).trans h1
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hs_mem.1 hab
      · intro r; dsimp only [w]
        by_cases hr : r = i
        · rw [hr, Function.update_self]
          have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k, hv_mem.1], by linarith [hv_mem.2]⟩
        · rw [Function.update_of_ne hr]; exact hs_mem.2 r
    have hdiff := hs_max hw_mem
    have hsub := hupd_sub i k hk u v hu hv_mem hku
    change paramSum j w ≤ paramSum j s at hdiff
    dsimp only [w] at hdiff
    dsimp only at hsub
    dsimp only [prev, next] at hsub ⊢
    linarith
  -- Step 5: Gap propagation lemmas (Claim 2.3)
  have hspread_lt : ∀ (hs_last_lt : s ⟨j - 1, by omega⟩ < (j : ℝ))
      (l : ℕ) (hl1 : 1 ≤ l) (hlj : l + 1 < j),
      s ⟨l, by omega⟩ - s ⟨l - 1, by omega⟩ < 1 →
      s ⟨l + 1, hlj⟩ - s ⟨l, by omega⟩ < 1 := by
    intro hs_last_lt l hl1 hlj hgap
    refine foc_right_spread j hj2 (s ⟨l - 1, by omega⟩) (s ⟨l, by omega⟩) (s ⟨l + 1, hlj⟩)
      (hs_mem.2 _) (hs_mem.2 _) (hs_mem.2 _)
      (lt_of_lt_of_le (hs_strict (show (⟨l, by omega⟩ : Fin j) < ⟨l + 1, hlj⟩ by show l < l + 1; omega)) (hs_mem.2 _).2)
      (lt_of_le_of_lt (hs_mem.1 (show (⟨l + 1, hlj⟩ : Fin j) ≤ ⟨j - 1, by omega⟩ by show l + 1 ≤ j - 1; omega)) hs_last_lt)
      hgap fun k hk u hu hku hult => by
        have h := hfoc_r ⟨l, by omega⟩ k hk u hu hku hult
        rw [dif_pos hlj, dif_pos (by omega : 0 < l)] at h
        exact h
  have hspread_gt : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlj : l + 1 < j),
      1 < s ⟨l, by omega⟩ - s ⟨l - 1, by omega⟩ →
      1 < s ⟨l + 1, hlj⟩ - s ⟨l, by omega⟩ := by
    intro l hl1 hlj hgap
    have hc_gt1 : 1 < s ⟨l, by omega⟩ := by linarith [(hs_mem.2 ⟨l - 1, by omega⟩).1]
    refine foc_left_spread j hj2 (yParam j (s ⟨l - 1, by omega⟩)) (s ⟨l, by omega⟩) (s ⟨l + 1, hlj⟩)
      (hs_mem.2 _) (hs_mem.2 _) hc_gt1
      (strictMonoOn_yParam j hj (hs_mem.2 ⟨l - 1, by omega⟩)
        ⟨by linarith [hc_gt1], by linarith [(hs_mem.2 ⟨l, by omega⟩).2]⟩ (by linarith))
      fun k hk u hu hku hupos => by
        have h := hfoc_l ⟨l, by omega⟩ k hk u hu hku hupos
        rw [dif_pos hlj, dif_pos (by omega : 0 < l)] at h
        exact h
  -- Forward propagation from any index to j - 1:
  have hall_lt_to_end : ∀ (hs_last_lt : s ⟨j - 1, by omega⟩ < (j : ℝ))
      (l : ℕ) (hl1 : 1 ≤ l) (hlj : l < j),
      s ⟨l, hlj⟩ - s ⟨l - 1, by omega⟩ < 1 →
      s ⟨j - 1, by omega⟩ - s ⟨j - 2, by omega⟩ < 1 := by
    intro hs_last_lt l hl1 hlj hgap
    have haux : ∀ d : ℕ, ∀ hd : l + d < j,
        s ⟨l + d, hd⟩ - s ⟨l + d - 1, by omega⟩ < 1 := by
      intro d
      induction d with
      | zero => intro hd; simpa using hgap
      | succ d' ih =>
        intro hd
        have h1 := hspread_lt hs_last_lt (l + d') (by omega) hd (ih (by omega))
        have he1 : (⟨l + d' + 1, hd⟩ : Fin j) = ⟨l + (d' + 1), hd⟩ := Fin.ext (by dsimp; omega)
        have he2 : (⟨l + (d' + 1) - 1, by omega⟩ : Fin j) = ⟨l + d', by omega⟩ := rfl
        rwa [he1, ← he2] at h1
    have hfin := haux (j - 1 - l) (by omega)
    have he1 : (⟨l + (j - 1 - l), by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have he2 : (⟨l + (j - 1 - l) - 1, by omega⟩ : Fin j) = ⟨j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [he1, he2] at hfin
    exact hfin
  have hall_gt_to_end : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlj : l < j),
      1 < s ⟨l, hlj⟩ - s ⟨l - 1, by omega⟩ →
      1 < s ⟨j - 1, by omega⟩ - s ⟨j - 2, by omega⟩ := by
    intro l hl1 hlj hgap
    have haux : ∀ d : ℕ, ∀ hd : l + d < j,
        1 < s ⟨l + d, hd⟩ - s ⟨l + d - 1, by omega⟩ := by
      intro d
      induction d with
      | zero => intro hd; simpa using hgap
      | succ d' ih =>
        intro hd
        have h1 := hspread_gt (l + d') (by omega) hd (ih (by omega))
        have he1 : (⟨l + d' + 1, hd⟩ : Fin j) = ⟨l + (d' + 1), hd⟩ := Fin.ext (by dsimp; omega)
        have he2 : (⟨l + (d' + 1) - 1, by omega⟩ : Fin j) = ⟨l + d', by omega⟩ := rfl
        rwa [he1, ← he2] at h1
    have hfin := haux (j - 1 - l) (by omega)
    have he1 : (⟨l + (j - 1 - l), by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have he2 : (⟨l + (j - 1 - l) - 1, by omega⟩ : Fin j) = ⟨j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [he1, he2] at hfin
    exact hfin
  -- Step 6: Claim 2.4(1): s 0 ≤ 1
  have hs0_le_1 : s ⟨0, by omega⟩ ≤ 1 := by
    by_contra hc; push Not at hc
    have hgap1 : 1 < s ⟨1, by omega⟩ - s ⟨0, by omega⟩ :=
      foc_left_spread j hj2 0 (s ⟨0, by omega⟩) (s ⟨1, by omega⟩)
        (hs_mem.2 ⟨0, by omega⟩) (hs_mem.2 ⟨1, by omega⟩) hc
        ((aVal_pos j).trans_le (by
          rw [← yParam_zero j]
          exact (strictMonoOn_yParam j hj).monotoneOn ⟨le_rfl, hj_nn⟩
            ⟨by linarith [hc], by linarith [(hs_mem.2 ⟨0, by omega⟩).2]⟩ (by linarith)))
        fun k hk u hu hku hupos => by
          have h := hfoc_l ⟨0, by omega⟩ k hk u hu hku hupos
          rw [dif_pos (by omega : 0 + 1 < j), dif_neg (by omega : ¬(0 < 0))] at h
          exact h
    have hgap_all : ∀ t : ℕ, ∀ ht : 1 + t < j,
        1 < s ⟨1 + t, ht⟩ - s ⟨t, by omega⟩ := by
      intro t
      induction t with
      | zero => intro ht; simpa using hgap1
      | succ t' iht =>
        intro ht
        have hp : 1 < s ⟨1 + t', by omega⟩ - s ⟨1 + t' - 1, by omega⟩ := by
          have he : (⟨1 + t' - 1, by omega⟩ : Fin j) = ⟨t', by omega⟩ := Fin.ext (by dsimp; omega)
          rw [he]; exact iht (by omega)
        have h1 := hspread_gt (1 + t') (by omega) ht hp
        have he1 : (⟨1 + t' + 1, ht⟩ : Fin j) = ⟨1 + (t' + 1), ht⟩ := Fin.ext (by dsimp; omega)
        have he2 : (⟨1 + t', by omega⟩ : Fin j) = ⟨t' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [he1, he2] using h1
    have hsum_gt : ∀ d : ℕ, ∀ hd : d < j, ((d + 1 : ℕ) : ℝ) < s ⟨d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hc
      | succ d' ih =>
        intro hd
        have hg := hgap_all d' (by omega)
        have hp := ih (by omega)
        have he : (⟨1 + d', by omega⟩ : Fin j) = ⟨d' + 1, hd⟩ := Fin.ext (by dsimp; omega)
        rw [he] at hg
        push_cast at hp ⊢; linarith
    have hfin := hsum_gt (j - 1) (by omega)
    have hcast : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
    rw [hcast] at hfin
    linarith [(hs_mem.2 ⟨j - 1, by omega⟩).2]
  -- Step 7: Claim 2.4(2): no gap > 1
  have hno_gt : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlj : l < j),
      s ⟨l, hlj⟩ - s ⟨l - 1, by omega⟩ ≤ 1 := by
    intro l hl1 hlj
    by_contra hgt; push Not at hgt
    have hlast_gt := hall_gt_to_end l hl1 hlj hgt
    have hcast_jm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; push_cast; ring
    have hlast_gt_jm1 : (j : ℝ) - 1 < s ⟨j - 1, by omega⟩ := by
      by_cases hs_last_eq : s ⟨j - 1, by omega⟩ = (j : ℝ)
      · linarith [hs_last_eq, (show (1 : ℝ) < 2 by norm_num)]
      · have hs_last_lt : s ⟨j - 1, by omega⟩ < (j : ℝ) :=
          lt_of_le_of_ne (hs_mem.2 ⟨j - 1, by omega⟩).2 hs_last_eq
        have hall_ge : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrj : r < j),
            1 ≤ s ⟨r, hrj⟩ - s ⟨r - 1, by omega⟩ := by
          intro r hr1 hrj
          by_contra hlt; push Not at hlt
          linarith [hall_lt_to_end hs_last_lt r hr1 hrj hlt]
        have hsum : ∀ d : ℕ, ∀ hd : d < j, (d : ℝ) ≤ s ⟨d, hd⟩ - s ⟨0, by omega⟩ := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d' ih =>
            intro hd
            have h1 := hall_ge (d' + 1) (by omega) hd
            have h2 := ih (by omega)
            simp only [Nat.add_sub_cancel] at h1
            push_cast; linarith
        have hprev := hsum (j - 2) (by omega)
        have hcast_jm2 : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub hj2]; push_cast; ring
        rw [hcast_jm2] at hprev
        linarith [(hs_mem.2 ⟨0, by omega⟩).1]
    set u : ℝ := s ⟨j - 1, by omega⟩ - ((j - 1 : ℕ) : ℝ)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith [hcast_jm1, hlast_gt_jm1],
      by dsimp [u]; linarith [hcast_jm1, (hs_mem.2 ⟨j - 1, by omega⟩).2]⟩
    have hu_pos : 0 < u := by dsimp [u]; linarith [hcast_jm1, hlast_gt_jm1]
    have hcond := hfoc_l ⟨j - 1, by omega⟩ (j - 1) (by omega) u hu (by dsimp [u]; ring) hu_pos
    simp only [show ¬(j - 1 + 1 < j) by omega, ↓reduceDIte, sub_zero,
               show 0 < j - 1 by omega] at hcond
    have hth_zero : thCurve j (j - 1 + 2) u = 0 := by
      unfold thCurve; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hth_zero, zero_mul, zero_add] at hcond
    have hy_prev : yParam j (s ⟨j - 1 - 1, by omega⟩) < yCurve j (j - 1) u := by
      rw [yCurve_eq_yParam_sub_one j (j - 1) (by omega) (by omega) hu]
      have he : (⟨j - 1 - 1, by omega⟩ : Fin j) = ⟨j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]
      exact strictMonoOn_yParam j hj (hs_mem.2 ⟨j - 2, by omega⟩)
        ⟨by rw [hcast_jm1]; linarith [hu.1, (show (2 : ℝ) ≤ j by exact_mod_cast hj2)],
         by rw [hcast_jm1]; linarith [hu.2]⟩
        (by dsimp [u]; rw [hcast_jm1]; linarith [hlast_gt])
    have hdn := thCurve_deriv_neg j (j - 1 + 1) (by omega) (by omega) hu
    have hneg : (yCurve j (j - 1) u - yParam j (s ⟨j - 1 - 1, by omega⟩)) *
        (thCurve j (j - 1 + 1 + 1) u - thCurve j (j - 1 + 1) u) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hy_prev) hdn
    rw [show j - 1 + 1 + 1 = j - 1 + 2 by omega, hth_zero] at hneg
    linarith
  -- Step 8: Claim 2.4(3): no gap < 1
  have hno_lt : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlj : l < j),
      1 ≤ s ⟨l, hlj⟩ - s ⟨l - 1, by omega⟩ := by
    intro l hl1 hlj
    by_contra hlt; push Not at hlt
    by_cases hs_last_eq : s ⟨j - 1, by omega⟩ = (j : ℝ)
    · -- Since every gap ≤ 1 and s 0 ≤ 1, s (j - 1) = j forces every gap = 1!
      have hsum_ub : ∀ d : ℕ, ∀ hd : d < j,
          s ⟨d, hd⟩ - s ⟨0, by omega⟩ ≤ (d : ℝ) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d' ih =>
          intro hd
          have h1 := hno_gt (d' + 1) (by omega) hd
          have h2 := ih (by omega)
          simp only [Nat.add_sub_cancel] at h1
          push_cast; linarith
      have hprefix := hsum_ub (l - 1) (by omega)
      have hsuffix : ∀ d : ℕ, ∀ hd : l + d < j,
          s ⟨l + d, hd⟩ - s ⟨l, hlj⟩ ≤ (d : ℝ) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d' ih =>
          intro hd
          have h1 := hno_gt (l + d' + 1) (by omega) hd
          have h2 := ih (by omega)
          have he : (⟨l + d' + 1 - 1, by omega⟩ : Fin j) = ⟨l + d', by omega⟩ := rfl
          have he2 : (⟨l + d' + 1, hd⟩ : Fin j) = ⟨l + (d' + 1), hd⟩ := Fin.ext (by dsimp; omega)
          rw [he, he2] at h1
          push_cast; linarith
      have hsuf := hsuffix (j - 1 - l) (by omega)
      have he1 : (⟨l + (j - 1 - l), by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he1] at hsuf
      have hc1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1]; push_cast; ring
      have hc2 : ((j - 1 - l : ℕ) : ℝ) = (j : ℝ) - 1 - (l : ℝ) := by
        rw [Nat.cast_sub (by omega : l ≤ j - 1), Nat.cast_sub hj]; push_cast; ring
      rw [hc1] at hprefix; rw [hc2] at hsuf
      linarith [hs_last_eq, hs0_le_1]
    have hs_last_lt_j : s ⟨j - 1, by omega⟩ < (j : ℝ) :=
      lt_of_le_of_ne (hs_mem.2 ⟨j - 1, by omega⟩).2 hs_last_eq
    have hlast_lt := hall_lt_to_end hs_last_lt_j l hl1 hlj hlt
    set k : ℕ := Nat.floor (s ⟨j - 1, by omega⟩)
    set u : ℝ := s ⟨j - 1, by omega⟩ - k
    have hk_lt : k < j := by
      have h1 : (k : ℝ) ≤ s ⟨j - 1, by omega⟩ := Nat.floor_le (hs_mem.2 ⟨j - 1, by omega⟩).1
      exact_mod_cast (show (k : ℝ) < (j : ℝ) by linarith)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le (hs_mem.2 ⟨j - 1, by omega⟩).1),
      by linarith [Nat.lt_floor_add_one (s ⟨j - 1, by omega⟩)]⟩
    have hu_lt : u < 1 := by linarith [Nat.lt_floor_add_one (s ⟨j - 1, by omega⟩)]
    have hcond := hfoc_r ⟨j - 1, by omega⟩ k hk_lt u hu (by dsimp [u]; ring) hu_lt
    simp only [show ¬(j - 1 + 1 < j) by omega, ↓reduceDIte, sub_zero,
               show 0 < j - 1 by omega] at hcond
    have hprev_gt : yCurve j k u < yParam j (s ⟨j - 1 - 1, by omega⟩) := by
      have he : (⟨j - 1 - 1, by omega⟩ : Fin j) = ⟨j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]
      cases hk_eq : k with
      | zero =>
        rw [yCurve_zero]
        exact (aVal_pos j).trans_le (by
          rw [← yParam_zero j]
          exact (strictMonoOn_yParam j hj).monotoneOn ⟨le_rfl, hj_nn⟩
            (hs_mem.2 ⟨j - 2, by omega⟩) (hs_mem.2 ⟨j - 2, by omega⟩).1)
      | succ m =>
        rw [yCurve_eq_yParam_sub_one j (m + 1) (by omega) (by omega) hu]
        exact strictMonoOn_yParam j hj
          ⟨by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m), hu.1],
           by
             have hm_lt : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ j)
             push_cast; linarith [hu.2]⟩
          (hs_mem.2 ⟨j - 2, by omega⟩)
          (by dsimp [u] at *; rw [hk_eq] at *; push_cast at *; linarith [hlast_lt])
    have hdp := yCurve_deriv_pos j (k + 1) (by omega) hu
    simp only [Nat.add_sub_cancel] at hdp
    have hdn := thCurve_deriv_neg j (k + 1) (by omega) (by omega) hu
    have hth_nn : 0 ≤ thCurve j (k + 2) u := by
      unfold thCurve
      split_ifs <;> first
        | exact zero_le_one
        | exact le_rfl
        | exact (aVal_pos j).le.trans (yCurve_bounds j (j + 1 - (k + 2)) (by omega) (by omega)
            ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
    have hterm1 : 0 ≤ thCurve j (k + 2) u * (yCurve j (k + 1) u - yCurve j k u) := mul_nonneg hth_nn hdp.le
    have hterm2 : 0 < (yCurve j k u - yParam j (s ⟨j - 1 - 1, by omega⟩)) *
        (thCurve j (k + 2) u - thCurve j (k + 1) u) := mul_pos_of_neg_of_neg (sub_neg.mpr hprev_gt) hdn
    linarith
  -- Step 9: All gaps equal 1, so s i = i + s 0, and paramSum j s = curveSum j (s 0) = curveSum j 0!
  have hs_eq : s = fun i : Fin j => (i.val : ℝ) + s ⟨0, by omega⟩ := by
    ext i
    have haux : ∀ (d : ℕ) (hd : d < j), s ⟨d, hd⟩ = (d : ℝ) + s ⟨0, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hd
        have h1 := hno_gt (d' + 1) (by omega) hd
        have h2 := hno_lt (d' + 1) (by omega) hd
        have h3 := ih (by omega)
        simp only [Nat.add_sub_cancel] at h1 h2
        push_cast; linarith
    exact haux i.val i.isLt
  rw [hs_eq, paramSum_curve j hj ⟨(hs_mem.2 ⟨0, by omega⟩).1, hs0_le_1⟩, curveSum_const]

/-- **Exact constant for every `L = j + 1 ≥ 2` (`C_L⋆ = 1 + E_{L-1} = 1 + 1 / (e * p_{L-2}(1))`):**
    `aVal j = 1 / (e * p_{j-1}(1))` is the greatest value of `A(θ) - c` over all antitone
    profiles `θ : ℝ → ℝ` with values in `[0, 1]` on `[0, 1]` and all upper bounds `c` on
    all `j`-block sums. -/
theorem ej_is_greatest (j : ℕ) (hj : 1 ≤ j) :
    IsGreatest
      {v : ℝ | ∃ (θ : ℝ → ℝ) (c : ℝ),
        AntitoneOn θ (Icc 0 1) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ θ y ∧ θ y ≤ 1) ∧
        (∀ z : Fin j → ℝ, Monotone z → (∀ i, 0 ≤ z i ∧ z i ≤ 1) → blockSum θ z ≤ c) ∧
        v = (∫ y in (0 : ℝ)..1, θ y) - c}
      (aVal j) := by
  constructor
  · refine ⟨thetaStarG j, curveSum j 0, thetaStarG_antitoneOn j hj,
      fun y hy => ⟨(aVal_pos j).le.trans (thetaStarG_bounds j hj hy).1, (thetaStarG_bounds j hj hy).2⟩,
      thetaStarG_Sj_le j hj, ?_⟩
    rw [thetaStarG_integral j hj]
    ring
  · rintro v ⟨θ, c, hanti, hb, hSj, rfl⟩
    exact ej_upper_bound j hj θ c (hanti.mono Ioc_subset_Icc_self)
      (fun y hy => (hb y (Ioc_subset_Icc_self hy)).1)
      (fun y hy => (hb y (Ioc_subset_Icc_self hy)).2)
      hSj

end JinLiGeneral

#print axioms JinLiGeneral.dSeq_pos
#print axioms JinLiGeneral.pSeq_pos
#print axioms JinLiGeneral.ej_upper_bound
#print axioms JinLiGeneral.curveSum_const
#print axioms JinLiGeneral.thetaStarG_integral
#print axioms JinLiGeneral.blockSum_yCurve
#print axioms JinLiGeneral.hasDerivAt_coordObj
#print axioms JinLiGeneral.aVal_two
#print axioms JinLiGeneral.aVal_three
#print axioms JinLiGeneral.thetaStarG_Sj_le
#print axioms JinLiGeneral.ej_is_greatest

