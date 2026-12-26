import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Partial monotonicity of social learning rates: `r_{2n-1} ≥ r_n` (and `r_3 ≥ r_2`)

Formalization of `RESULT_part.md` (checked in `STATEMENT_CHECK.md`) for
`rospuskova-2026-learning-rate-monotonicity` (Olga Rospuskova, *"Learning Faster by Watching
Others"*, arXiv:2612.04712v1, Section 5, pp. 19–20).

Scope (a PART of the printed question):
- Complete network of `n` myopic Bayesian agents.
- **Finite** signal alphabet `S` (`[Fintype S]`), mutually positive, informative, and symmetric
  (`pH (inv s) = pL s` for an involution `inv : S ≃ S`).
- Two actions `{a_H, a_L}` with symmetric payoffs (agent plays `a_H` if `L_i(t) + R_i(a^{t-1}) > 0`,
  `a_L` if `< 0`, and a fixed common deterministic tie rule at `0`).
- Main theorems proved (no `sorry`, standard axioms only):
  - `step0_holder`: generalized Hölder inequality over action-history partitions.
  - `step1_all_wrong`: `P_H(all of J wrong at t) ≤ exp (-t * u |J|)` (and same under `L`).
  - `step2_lower_bound`: `u ⌈n/2⌉ ≤ r_n`.
  - `step3_upper_bound`: `r_n ≤ u_n` (via change of measure to the tilted law `Q_λ`).
  - `step4_u_strictMono`: `u_n < u_{n+1}` for all `n ≥ 1`.
  - `r_double_minus_one_ge`: `r_n ≤ r_{2n-1}` for all `n ≥ 1`.
  - `r3_ge_r2`: `r_2 ≤ r_3`.
  - Concrete 3-signal symmetric non-binary law `ex3Law` on `Fin 3` (`pH = [1/2, 1/4, 1/4]`,
    `pL = [1/4, 1/4, 1/2]`) with `ex3_r3_ge_r2` and `ex3_r_double_minus_one_ge`.

Not covered:
- `r_4 ≥ min(u_3, 2 r_1)` (Step 5, omitted as allowed).
- `r_{n+1} ≥ r_n` in general, non-finite signal alphabets, general finite action sets, and networks.
-/

open scoped BigOperators
open Filter Topology

namespace Rospuskova

/-! ## Part 1: Finite symmetric signal laws, `K(λ)`, `Q_λ`, and `u_n` -/

/-- A symmetric, informative, full-support pair of signal distributions on a finite alphabet `S`. -/
structure SymSignalLaw (S : Type) [Fintype S] where
  pH : S → ℝ
  pL : S → ℝ
  pH_pos : ∀ s, 0 < pH s
  pL_pos : ∀ s, 0 < pL s
  sum_pH : ∑ s, pH s = 1
  sum_pL : ∑ s, pL s = 1
  informative : ∃ s, pH s ≠ pL s
  inv : S ≃ S
  inv_inv : ∀ s, inv (inv s) = s
  sym : ∀ s, pH (inv s) = pL s

variable {S : Type} [Fintype S]

lemma SymSignalLaw.symL (μ : SymSignalLaw S) (s : S) : μ.pL (μ.inv s) = μ.pH s := by
  have := μ.sym (μ.inv s)
  rw [μ.inv_inv] at this
  exact this.symm

lemma SymSignalLaw.nonempty (μ : SymSignalLaw S) : Nonempty S :=
  ⟨μ.informative.choose⟩

/-- Single-signal log-likelihood ratio `l(s) = log (pH(s) / pL(s))`. -/
noncomputable def llr (μ : SymSignalLaw S) (s : S) : ℝ :=
  Real.log (μ.pH s / μ.pL s)

lemma llr_inv (μ : SymSignalLaw S) (s : S) : llr μ (μ.inv s) = -llr μ s := by
  unfold llr
  rw [μ.sym, μ.symL, ← Real.log_inv, inv_div]

/-- Tilted weight `e^{-λ l(s)} pH(s)`. -/
noncomputable def tiltedWt (μ : SymSignalLaw S) (lam : ℝ) (s : S) : ℝ :=
  Real.exp (-lam * llr μ s) * μ.pH s

lemma tiltedWt_pos (μ : SymSignalLaw S) (lam : ℝ) (s : S) : 0 < tiltedWt μ lam s :=
  mul_pos (Real.exp_pos _) (μ.pH_pos s)

lemma tiltedWt_eq_rpow (μ : SymSignalLaw S) (lam : ℝ) (s : S) :
    tiltedWt μ lam s = (μ.pH s) ^ (1 - lam) * (μ.pL s) ^ lam := by
  unfold tiltedWt llr
  have hH := μ.pH_pos s
  have hL := μ.pL_pos s
  rw [Real.log_div hH.ne' hL.ne', Real.rpow_def_of_pos hH, Real.rpow_def_of_pos hL, ← Real.exp_add]
  conv_lhs =>
    rw [show μ.pH s = Real.exp (Real.log (μ.pH s)) from (Real.exp_log hH).symm, ← Real.exp_add]
  congr 1
  simp only [Real.log_exp]
  ring

lemma tiltedWt_sym (μ : SymSignalLaw S) (lam : ℝ) (s : S) :
    tiltedWt μ (1 - lam) (μ.inv s) = tiltedWt μ lam s := by
  rw [tiltedWt_eq_rpow, tiltedWt_eq_rpow, μ.sym, μ.symL]
  ring_nf

/-- Moment generating function `M(λ) = E_H[e^{-λ l}]`. -/
noncomputable def mgf (μ : SymSignalLaw S) (lam : ℝ) : ℝ :=
  ∑ s, tiltedWt μ lam s

lemma mgf_pos (μ : SymSignalLaw S) (lam : ℝ) : 0 < mgf μ lam := by
  have := μ.nonempty
  exact Finset.sum_pos (fun s _ => tiltedWt_pos μ lam s) Finset.univ_nonempty

lemma mgf_zero (μ : SymSignalLaw S) : mgf μ 0 = 1 := by
  simp [mgf, tiltedWt, μ.sum_pH]

lemma mgf_one (μ : SymSignalLaw S) : mgf μ 1 = 1 := by
  have : ∀ s, tiltedWt μ 1 s = μ.pL s := fun s => by
    rw [tiltedWt_eq_rpow]; simp
  simp [mgf, this, μ.sum_pL]

lemma mgf_sym (μ : SymSignalLaw S) (lam : ℝ) : mgf μ (1 - lam) = mgf μ lam := by
  unfold mgf
  rw [← Equiv.sum_comp μ.inv (tiltedWt μ (1 - lam))]
  exact Finset.sum_congr rfl fun s _ => tiltedWt_sym μ lam s

lemma mgf_le_one (μ : SymSignalLaw S) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    mgf μ lam ≤ 1 := by
  calc mgf μ lam
      = ∑ s, (μ.pH s) ^ (1 - lam) * (μ.pL s) ^ lam :=
        Finset.sum_congr rfl fun s _ => tiltedWt_eq_rpow μ lam s
    _ ≤ ∑ s, ((1 - lam) * μ.pH s + lam * μ.pL s) :=
        Finset.sum_le_sum fun s _ =>
          Real.geom_mean_le_arith_mean2_weighted (by linarith) h0 (μ.pH_pos s).le (μ.pL_pos s).le
            (by ring)
    _ = (1 - lam) * ∑ s, μ.pH s + lam * ∑ s, μ.pL s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by rw [μ.sum_pH, μ.sum_pL]; ring

lemma mgf_half_lt_one (μ : SymSignalLaw S) : mgf μ (1 / 2) < 1 := by
  have hsq : ∑ s, (Real.sqrt (μ.pH s) - Real.sqrt (μ.pL s)) ^ 2 = 2 - 2 * mgf μ (1 / 2) := by
    have hterm : ∀ s, (Real.sqrt (μ.pH s) - Real.sqrt (μ.pL s)) ^ 2
        = μ.pH s + μ.pL s - 2 * tiltedWt μ (1 / 2) s := by
      intro s
      have hH := (μ.pH_pos s).le
      have hL := (μ.pL_pos s).le
      have ht : tiltedWt μ (1 / 2) s = Real.sqrt (μ.pH s) * Real.sqrt (μ.pL s) := by
        rw [tiltedWt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      rw [ht]
      nlinarith [Real.sq_sqrt hH, Real.sq_sqrt hL]
    calc ∑ s, (Real.sqrt (μ.pH s) - Real.sqrt (μ.pL s)) ^ 2
        = ∑ s, (μ.pH s + μ.pL s - 2 * tiltedWt μ (1 / 2) s) :=
          Finset.sum_congr rfl fun s _ => hterm s
      _ = ∑ s, μ.pH s + ∑ s, μ.pL s - 2 * mgf μ (1 / 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ = 2 - 2 * mgf μ (1 / 2) := by rw [μ.sum_pH, μ.sum_pL]; ring
  obtain ⟨s0, hs0⟩ := μ.informative
  have hpos : 0 < ∑ s, (Real.sqrt (μ.pH s) - Real.sqrt (μ.pL s)) ^ 2 := by
    refine Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨s0, Finset.mem_univ _, ?_⟩
    have hne : Real.sqrt (μ.pH s0) ≠ Real.sqrt (μ.pL s0) := by
      intro h
      exact hs0 ((Real.sqrt_inj (μ.pH_pos s0).le (μ.pL_pos s0).le).1 h)
    exact sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  linarith

/-- Cumulant generating function `K(λ) = -log E_H[e^{-λ l}]`. -/
noncomputable def K (μ : SymSignalLaw S) (lam : ℝ) : ℝ :=
  -Real.log (mgf μ lam)

lemma K_zero (μ : SymSignalLaw S) : K μ 0 = 0 := by simp [K, mgf_zero]
lemma K_one (μ : SymSignalLaw S) : K μ 1 = 0 := by simp [K, mgf_one]
lemma K_sym (μ : SymSignalLaw S) (lam : ℝ) : K μ (1 - lam) = K μ lam := by simp [K, mgf_sym]

lemma K_nonneg (μ : SymSignalLaw S) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : 0 ≤ K μ lam := by
  unfold K
  exact neg_nonneg.2 (Real.log_nonpos (mgf_pos μ lam).le (mgf_le_one μ h0 h1))

lemma K_half_pos (μ : SymSignalLaw S) : 0 < K μ (1 / 2) := by
  unfold K
  exact neg_pos.2 (Real.log_neg (mgf_pos μ (1 / 2)) (mgf_half_lt_one μ))

lemma continuous_mgf (μ : SymSignalLaw S) : Continuous (mgf μ) := by
  unfold mgf tiltedWt
  have h : ∀ (T : Finset S), Continuous (fun x : ℝ => ∑ s ∈ T, Real.exp (-x * llr μ s) * μ.pH s) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
        have h1 : Continuous (fun x : ℝ => Real.exp (-x * llr μ a) * μ.pH a) :=
          (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul continuous_const
        have hadd := h1.add ih
        refine hadd.congr fun x => ?_
        simp [Finset.sum_cons]
  exact h Finset.univ

lemma continuous_K (μ : SymSignalLaw S) : Continuous (K μ) :=
  (continuous_mgf μ).log (fun lam => (mgf_pos μ lam).ne') |>.neg

/-- Tilted probability law `Q_λ(s) = e^{-λ l(s)} pH(s) / M(λ)`. -/
noncomputable def qLaw (μ : SymSignalLaw S) (lam : ℝ) (s : S) : ℝ :=
  tiltedWt μ lam s / mgf μ lam

lemma qLaw_pos (μ : SymSignalLaw S) (lam : ℝ) (s : S) : 0 < qLaw μ lam s :=
  div_pos (tiltedWt_pos μ lam s) (mgf_pos μ lam)

lemma sum_qLaw (μ : SymSignalLaw S) (lam : ℝ) : ∑ s, qLaw μ lam s = 1 := by
  unfold qLaw
  rw [← Finset.sum_div, ← mgf, div_self (mgf_pos μ lam).ne']

/-- Mean of `l` under the tilted law `Q_λ`. -/
noncomputable def qMean (μ : SymSignalLaw S) (lam : ℝ) : ℝ :=
  ∑ s, qLaw μ lam s * llr μ s

/-- `K` has derivative `qMean` everywhere. -/
lemma hasDerivAt_mgf (μ : SymSignalLaw S) (lam : ℝ) :
    HasDerivAt (mgf μ) (-(∑ s, tiltedWt μ lam s * llr μ s)) lam := by
  unfold mgf tiltedWt
  have hterm : ∀ s : S,
      HasDerivAt (fun x => Real.exp (-x * llr μ s) * μ.pH s)
        (-(Real.exp (-lam * llr μ s) * μ.pH s * llr μ s)) lam := by
    intro s
    have h1 : HasDerivAt (fun x => -x * llr μ s) (-llr μ s) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const (llr μ s)
    refine (h1.exp.mul_const (μ.pH s)).congr_deriv ?_
    ring
  refine (HasDerivAt.fun_sum fun s _ => hterm s).congr_deriv ?_
  simp [Finset.sum_neg_distrib]

lemma hasDerivAt_K (μ : SymSignalLaw S) (lam : ℝ) :
    HasDerivAt (K μ) (qMean μ lam) lam := by
  have h := ((hasDerivAt_mgf μ lam).log (mgf_pos μ lam).ne').neg
  refine h.congr_deriv ?_
  unfold qMean qLaw
  simp only [neg_div, neg_neg]
  rw [show (∑ s, tiltedWt μ lam s * llr μ s) / mgf μ lam =
      ∑ s, tiltedWt μ lam s * llr μ s / mgf μ lam from Finset.sum_div _ _ _]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- `qMean` is strictly decreasing (its derivative is `-Var_{Q_λ}(l) < 0`). -/
lemma hasDerivAt_qMean (μ : SymSignalLaw S) (lam : ℝ) :
    HasDerivAt (qMean μ) (-(∑ s, qLaw μ lam s * (llr μ s - qMean μ lam) ^ 2)) lam := by
  have hnum : HasDerivAt (fun x => ∑ s, tiltedWt μ x s * llr μ s)
      (-(∑ s, tiltedWt μ lam s * (llr μ s) ^ 2)) lam := by
    have ht : ∀ s : S, HasDerivAt (fun x => tiltedWt μ x s * llr μ s)
        (-(tiltedWt μ lam s * (llr μ s) ^ 2)) lam := by
      intro s
      unfold tiltedWt
      have h1 : HasDerivAt (fun x => -x * llr μ s) (-llr μ s) lam := by
        simpa using (hasDerivAt_id lam).neg.mul_const (llr μ s)
      refine ((h1.exp.mul_const (μ.pH s)).mul_const (llr μ s)).congr_deriv ?_
      ring
    refine (HasDerivAt.fun_sum fun s _ => ht s).congr_deriv ?_
    simp [Finset.sum_neg_distrib]
  have hq : ∀ x, qMean μ x = (∑ s, tiltedWt μ x s * llr μ s) / mgf μ x := by
    intro x; unfold qMean qLaw; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hd := hnum.div (hasDerivAt_mgf μ lam) (mgf_pos μ lam).ne'
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hq)).congr_deriv ?_
  have hm := (mgf_pos μ lam).ne'
  have hvar : ∑ s, qLaw μ lam s * (llr μ s - qMean μ lam) ^ 2
      = (∑ s, tiltedWt μ lam s * (llr μ s) ^ 2) / mgf μ lam - (qMean μ lam) ^ 2 := by
    have h1 : ∑ s, qLaw μ lam s * (llr μ s - qMean μ lam) ^ 2
        = ∑ s, qLaw μ lam s * (llr μ s) ^ 2
          - 2 * qMean μ lam * ∑ s, qLaw μ lam s * llr μ s
          + (qMean μ lam) ^ 2 * ∑ s, qLaw μ lam s := by
      calc ∑ s, qLaw μ lam s * (llr μ s - qMean μ lam) ^ 2
          = ∑ s, (qLaw μ lam s * (llr μ s) ^ 2
              - 2 * qMean μ lam * (qLaw μ lam s * llr μ s)
              + (qMean μ lam) ^ 2 * qLaw μ lam s) :=
            Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, sum_qLaw, ← qMean]
    have h2 : ∑ s, qLaw μ lam s * (llr μ s) ^ 2
        = (∑ s, tiltedWt μ lam s * (llr μ s) ^ 2) / mgf μ lam := by
      unfold qLaw; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]; ring
  rw [hvar]
  have hqm : qMean μ lam = (∑ s, tiltedWt μ lam s * llr μ s) / mgf μ lam := hq lam
  rw [hqm]
  field_simp [hm]
  ring

lemma qMean_strictAnti (μ : SymSignalLaw S) : StrictAnti (qMean μ) := by
  refine strictAnti_of_deriv_neg fun lam => ?_
  rw [(hasDerivAt_qMean μ lam).deriv]
  refine neg_neg_of_pos ?_
  obtain ⟨s0, hs0⟩ := μ.informative
  have hne_const : ∃ s, llr μ s ≠ qMean μ lam := by
    by_contra hall
    push Not at hall
    have h0 : llr μ s0 = qMean μ lam := hall s0
    have h1 : llr μ (μ.inv s0) = qMean μ lam := hall (μ.inv s0)
    rw [llr_inv] at h1
    have hzero : llr μ s0 = 0 := by linarith
    unfold llr at hzero
    have := (Real.log_eq_zero.1 hzero)
    rcases this with h | h | h
    · exact absurd h (div_pos (μ.pH_pos s0) (μ.pL_pos s0)).ne'
    · exact hs0 ((div_eq_one_iff_eq (μ.pL_pos s0).ne').1 h)
    · linarith [div_pos (μ.pH_pos s0) (μ.pL_pos s0)]
  obtain ⟨s1, hs1⟩ := hne_const
  exact Finset.sum_pos' (fun s _ => mul_nonneg (qLaw_pos μ lam s).le (sq_nonneg _))
    ⟨s1, Finset.mem_univ _, mul_pos (qLaw_pos μ lam s1) (sq_pos_of_ne_zero (sub_ne_zero.2 hs1))⟩

lemma qMean_half (μ : SymSignalLaw S) : qMean μ (1 / 2) = 0 := by
  unfold qMean qLaw
  have hsym : ∑ s, tiltedWt μ (1 / 2) s / mgf μ (1 / 2) * llr μ s
      = -(∑ s, tiltedWt μ (1 / 2) s / mgf μ (1 / 2) * llr μ s) := by
    conv_lhs => rw [← Equiv.sum_comp μ.inv]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ht := tiltedWt_sym μ (1 / 2) s
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at ht
    rw [ht, llr_inv]
    ring
  linarith

lemma qMean_neg_of_gt_half (μ : SymSignalLaw S) {lam : ℝ} (h : 1 / 2 < lam) :
    qMean μ lam < 0 := by
  have := qMean_strictAnti μ h; rwa [qMean_half] at this

lemma qMean_pos_of_lt_half (μ : SymSignalLaw S) {lam : ℝ} (h : lam < 1 / 2) :
    0 < qMean μ lam := by
  have := qMean_strictAnti μ h; rwa [qMean_half] at this

/-- There exists a signal with strictly negative log-likelihood ratio. -/
lemma exists_llr_neg (μ : SymSignalLaw S) : ∃ s : S, llr μ s < 0 := by
  obtain ⟨s0, hs0⟩ := μ.informative
  by_cases h : μ.pH s0 < μ.pL s0
  · exact ⟨s0, Real.log_neg (div_pos (μ.pH_pos s0) (μ.pL_pos s0))
      ((div_lt_one (μ.pL_pos s0)).2 h)⟩
  · have hgt : μ.pL s0 < μ.pH s0 := lt_of_le_of_ne (not_lt.1 h) hs0.symm
    refine ⟨μ.inv s0, ?_⟩
    rw [llr_inv]
    exact neg_neg_of_pos (Real.log_pos ((one_lt_div (μ.pL_pos s0)).2 hgt))

/-- Objective function `n K(λ) / (1 + (n - 1) λ)` defining `u_n`. -/
noncomputable def uObj (μ : SymSignalLaw S) (n : ℕ) (lam : ℝ) : ℝ :=
  (n : ℝ) * K μ lam / (1 + ((n : ℝ) - 1) * lam)

lemma uObj_den_pos (n : ℕ) (hn : 1 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) :
    0 < 1 + ((n : ℝ) - 1) * lam := by
  have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  nlinarith

lemma continuousOn_uObj (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn (uObj μ n) (Set.Icc 0 1) := by
  unfold uObj
  refine (continuous_const.mul (continuous_K μ)).continuousOn.div
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
  intro lam hlam
  exact (uObj_den_pos n hn hlam.1).ne'

/-- Upper-bound exponent `u_n = max_{0 ≤ λ ≤ 1} n K(λ) / (1 + (n - 1) λ)`. -/
noncomputable def uVal (μ : SymSignalLaw S) (n : ℕ) : ℝ :=
  sSup (uObj μ n '' Set.Icc 0 1)

lemma uVal_attained (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, uObj μ n lam = uVal μ n := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨lam, hlam, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_uObj μ n hn)
  refine ⟨lam, hlam, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨uObj μ n lam, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨lam, hlam, rfl⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)

lemma uObj_le_uVal (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : uObj μ n lam ≤ uVal μ n := by
  obtain ⟨lam', hlam', _⟩ := uVal_attained μ n hn
  have hbdd : BddAbove (uObj μ n '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_uObj μ n hn)).bddAbove
  exact le_csSup hbdd ⟨lam, hlam, rfl⟩

lemma uVal_pos (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) : 0 < uVal μ n := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hpos : 0 < uObj μ n (1 / 2) := by
    unfold uObj
    exact div_pos (mul_pos (by exact_mod_cast hn) (K_half_pos μ))
      (uObj_den_pos n hn (by norm_num))
  exact lt_of_lt_of_le hpos (uObj_le_uVal μ n hn hmem)

/-- **Step 4:** `u_n < u_{n+1}` for all `n ≥ 1`. -/
theorem step4_u_strictMono (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) :
    uVal μ n < uVal μ (n + 1) := by
  obtain ⟨lam, hlam, hmax⟩ := uVal_attained μ n hn
  have hKpos : 0 < K μ lam := by
    have hup := uVal_pos μ n hn
    rw [← hmax] at hup
    unfold uObj at hup
    have hden := uObj_den_pos n hn hlam.1
    have hnum : 0 < (n : ℝ) * K μ lam := (div_pos_iff_of_pos_right hden).1 hup
    exact pos_of_mul_pos_right hnum (by positivity)
  have hlam_lt_one : lam < 1 := by
    refine lt_of_le_of_ne hlam.2 ?_
    intro h1; subst h1; rw [K_one] at hKpos; linarith
  have hd1 := uObj_den_pos n hn hlam.1
  have hd2 := uObj_den_pos (n + 1) (by omega) hlam.1
  have hlt : uObj μ n lam < uObj μ (n + 1) lam := by
    unfold uObj
    rw [div_lt_div_iff₀ hd1 hd2]
    push_cast
    nlinarith
  exact lt_of_lt_of_le (hmax ▸ hlt) (uObj_le_uVal μ (n + 1) (by omega) hlam)

/-- The maximiser of `uObj μ n` lies in `(0, 1/2]` and satisfies `K'(λ*) = (n-1) u_n / n`. -/
lemma uVal_maximizer_props (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ lam ∈ Set.Ioc (0 : ℝ) (1 / 2),
      uObj μ n lam = uVal μ n ∧
      qMean μ lam = ((n : ℝ) - 1) * (uVal μ n / (n : ℝ)) := by
  obtain ⟨lam, hlam, hmax⟩ := uVal_attained μ n hn
  have hKpos : 0 < K μ lam := by
    have hup := uVal_pos μ n hn
    rw [← hmax] at hup
    unfold uObj at hup
    have hden := uObj_den_pos n hn hlam.1
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hden).1 hup) (by positivity)
  have hlam0 : 0 < lam := by
    refine lt_of_le_of_ne hlam.1 ?_
    intro h; rw [← h, K_zero] at hKpos; linarith
  have hlam1 : lam < 1 := by
    refine lt_of_le_of_ne hlam.2 ?_
    intro h; rw [h, K_one] at hKpos; linarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨1 / 2, by norm_num, ?_, ?_⟩
    · have hle : uObj μ 1 (1 / 2) ≤ uVal μ 1 := uObj_le_uVal μ 1 le_rfl (by norm_num)
      have hK_le : K μ lam ≤ K μ (1 / 2) := by
        rcases lt_trichotomy lam (1 / 2) with h | h | h
        · by_contra hc
          push Not at hc
          obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_slope (K μ) h
            (continuous_K μ).continuousOn (fun x _ => (hasDerivAt_K μ x).differentiableAt.differentiableWithinAt)
          rw [(hasDerivAt_K μ c).deriv] at hc_deriv
          have hpos := qMean_pos_of_lt_half μ hc_mem.2
          have hneg : (K μ (1 / 2) - K μ lam) / (1 / 2 - lam) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (by linarith)
          linarith
        · rw [h]
        · by_contra hc
          push Not at hc
          obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_slope (K μ) h
            (continuous_K μ).continuousOn (fun x _ => (hasDerivAt_K μ x).differentiableAt.differentiableWithinAt)
          rw [(hasDerivAt_K μ c).deriv] at hc_deriv
          have hneg := qMean_neg_of_gt_half μ hc_mem.1
          have hpos : 0 < (K μ lam - K μ (1 / 2)) / (lam - 1 / 2) :=
            div_pos (by linarith) (by linarith)
          linarith
      have hu_eq : uObj μ 1 lam ≤ uObj μ 1 (1 / 2) := by unfold uObj; simpa using hK_le
      linarith [hmax]
    · norm_num [qMean_half]
  · -- n ≥ 2: lam is an interior maximizer in (0, 1)
    have hlocal : IsLocalMax (uObj μ n) lam := by
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 lam := Icc_mem_nhds hlam0 hlam1
      filter_upwards [hnhds] with x hx
      rw [hmax]
      exact uObj_le_uVal μ n (by omega) hx
    have hden := uObj_den_pos n (by omega) hlam.1
    have hderiv_num : HasDerivAt (fun x => (n : ℝ) * K μ x) ((n : ℝ) * qMean μ lam) lam :=
      (hasDerivAt_K μ lam).const_mul (n : ℝ)
    have hderiv_den : HasDerivAt (fun x => 1 + ((n : ℝ) - 1) * x) ((n : ℝ) - 1) lam := by
      simpa using ((hasDerivAt_id lam).const_mul ((n : ℝ) - 1)).const_add 1
    have hd := hderiv_num.div hderiv_den hden.ne'
    have hzero := hlocal.hasDerivAt_eq_zero hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hzero_num : (n : ℝ) * qMean μ lam * (1 + ((n : ℝ) - 1) * lam) -
        (n : ℝ) * K μ lam * ((n : ℝ) - 1) = 0 := by
      exact (div_eq_zero_iff.1 hzero).resolve_right (pow_ne_zero 2 hden.ne')
    have hqm : qMean μ lam = ((n : ℝ) - 1) * (uVal μ n / (n : ℝ)) := by
      rw [← hmax]; unfold uObj
      field_simp [hden.ne', hn_pos.ne']
      nlinarith [hn_pos, hzero_num]
    have hlam_le_half' : lam ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      have hneg := qMean_neg_of_gt_half μ hgt
      have hpos : 0 < ((n : ℝ) - 1) * (uVal μ n / (n : ℝ)) :=
        mul_pos (by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith) (div_pos (uVal_pos μ n (by omega)) hn_pos)
      linarith
    exact ⟨lam, ⟨hlam0, hlam_le_half'⟩, hmax, hqm⟩

/-! ## Part 2: Step 0 (Generalized Hölder inequality) and action-history model -/

/-- Two actions: `true` = `a_H`, `false` = `a_L`. -/
abbrev Act := Bool

/-- Common deterministic tie-breaking rule when posterior log-odds = 0. -/
abbrev TieRule := Bool

/-- Action history of length `t` for `n` agents. -/
abbrev Hist (n t : ℕ) := Fin t → Fin n → Act

/-- Signal history of length `t` for one agent. -/
abbrev SigHist (S : Type) (t : ℕ) := Fin t → S

/-- Product probability of a signal sequence under per-signal law `p`. -/
noncomputable def seqProb (p : S → ℝ) {t : ℕ} (sh : SigHist S t) : ℝ :=
  ∏ τ : Fin t, p (sh τ)

lemma seqProb_nonneg {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {t : ℕ} (sh : SigHist S t) :
    0 ≤ seqProb p sh :=
  Finset.prod_nonneg fun τ _ => hp (sh τ)

lemma seqProb_pos {p : S → ℝ} (hp : ∀ s, 0 < p s) {t : ℕ} (sh : SigHist S t) :
    0 < seqProb p sh :=
  Finset.prod_pos fun τ _ => hp (sh τ)

lemma sum_seqProb (p : S → ℝ) (hp : ∑ s, p s = 1) (t : ℕ) :
    ∑ sh : SigHist S t, seqProb p sh = 1 := by
  unfold seqProb
  rw [← Fintype.prod_sum (fun (_ : Fin t) (s : S) => p s)]
  simp [hp]

lemma seqProb_snoc (p : S → ℝ) {t : ℕ} (sh : SigHist S (t + 1)) :
    seqProb p sh = seqProb p (fun τ : Fin t => sh τ.castSucc) * p (sh (Fin.last t)) := by
  unfold seqProb
  exact Fin.prod_univ_castSucc (fun τ : Fin (t + 1) => p (sh τ))

/-- Cumulative private log-likelihood ratio `L(sh) = ∑_{τ<t} l(sh_τ)`. -/
noncomputable def llrSum (μ : SymSignalLaw S) {t : ℕ} (sh : SigHist S t) : ℝ :=
  ∑ τ : Fin t, llr μ (sh τ)

lemma llrSum_snoc (μ : SymSignalLaw S) {t : ℕ} (sh : SigHist S (t + 1)) :
    llrSum μ sh = llrSum μ (fun τ : Fin t => sh τ.castSucc) + llr μ (sh (Fin.last t)) := by
  unfold llrSum
  exact Fin.sum_univ_castSucc (fun τ : Fin (t + 1) => llr μ (sh τ))

lemma seqProb_pH_eq_tilted (μ : SymSignalLaw S) (lam : ℝ) {t : ℕ} (sh : SigHist S t) :
    seqProb μ.pH sh =
      Real.exp (lam * llrSum μ sh - (t : ℝ) * K μ lam) * seqProb (qLaw μ lam) sh := by
  unfold seqProb llrSum K qLaw
  have hm := (mgf_pos μ lam).ne'
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : Real.exp (lam * ∑ τ : Fin t, llr μ (sh τ) - (t : ℝ) * -Real.log (mgf μ lam))
      = Real.exp (∑ τ : Fin t, lam * llr μ (sh τ)) * (mgf μ lam) ^ t := by
    rw [Finset.mul_sum, show (t : ℝ) * -Real.log (mgf μ lam) = -((t : ℝ) * Real.log (mgf μ lam)) by ring,
      sub_neg_eq_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (mgf_pos μ lam)]
  rw [h1]
  have hsimp : Real.exp (∑ τ : Fin t, lam * llr μ (sh τ)) * (mgf μ lam) ^ t *
      ((∏ x : Fin t, tiltedWt μ lam (sh x)) / (mgf μ lam) ^ t) =
      Real.exp (∑ τ : Fin t, lam * llr μ (sh τ)) * ∏ x : Fin t, tiltedWt μ lam (sh x) := by
    field_simp [pow_ne_zero t hm]
  rw [hsimp, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  unfold tiltedWt
  rw [← mul_assoc, ← Real.exp_add]
  have : lam * llr μ (sh τ) + -lam * llr μ (sh τ) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-- Probability of a finite set of signal histories under per-signal law `p`. -/
noncomputable def setProb (p : S → ℝ) {t : ℕ} (A : Finset (SigHist S t)) : ℝ :=
  ∑ sh ∈ A, seqProb p sh

lemma setProb_nonneg {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {t : ℕ} (A : Finset (SigHist S t)) :
    0 ≤ setProb p A :=
  Finset.sum_nonneg fun sh _ => seqProb_nonneg hp sh

lemma setProb_pos_of_nonempty {p : S → ℝ} (hp : ∀ s, 0 < p s) {t : ℕ}
    {A : Finset (SigHist S t)} (hA : A.Nonempty) : 0 < setProb p A :=
  Finset.sum_pos (fun sh _ => seqProb_pos hp sh) hA

lemma setProb_mono {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {t : ℕ}
    {A B : Finset (SigHist S t)} (h : A ⊆ B) : setProb p A ≤ setProb p B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun sh _ _ => seqProb_nonneg hp sh

open scoped Classical

private lemma my_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
            (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
        ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))

/-- **Step 0 (Generalized Hölder inequality over any partition of signal histories).**
    Uses weighted AM-GM per agent, then sums the resulting product probability over the
    pairwise disjoint sets `∏_i S_i(a)`. -/
theorem step0_holder {n t k : ℕ}
    (cons : Hist n t → Fin n → Finset (SigHist S t))
    (hdisj : ∀ a a' : Hist n t, a ≠ a' → ∃ i : Fin n, Disjoint (cons a i) (cons a' i))
    (law : Fin n → Fin k → S → ℝ)
    (hlaw_nn : ∀ i r s, 0 ≤ law i r s)
    (hlaw_sum : ∀ i r, ∑ s, law i r s = 1)
    (w : Fin n → Fin k → ℝ)
    (hw_nn : ∀ i r, 0 ≤ w i r)
    (hw_sum : ∀ i, ∑ r, w i r = 1) :
    ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin k, (setProb (law i r) (cons a i)) ^ (w i r) ≤ 1 := by
  let mix : Fin n → SigHist S t → ℝ := fun i sh => ∑ r : Fin k, w i r * seqProb (law i r) sh
  have hmix_nn : ∀ i sh, 0 ≤ mix i sh := fun i sh =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn i r) (seqProb_nonneg (hlaw_nn i r) sh)
  have hmix_sum : ∀ i, ∑ sh : SigHist S t, mix i sh = 1 := by
    intro i
    dsimp [mix]
    rw [Finset.sum_comm]
    calc ∑ r : Fin k, ∑ sh : SigHist S t, w i r * seqProb (law i r) sh
        = ∑ r : Fin k, w i r * ∑ sh : SigHist S t, seqProb (law i r) sh :=
          Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin k, w i r := by
          simp_rw [sum_seqProb _ (hlaw_sum i _) t, mul_one]
      _ = 1 := hw_sum i
  have hstep1 : ∀ a : Hist n t,
      ∏ i : Fin n, ∏ r : Fin k, (setProb (law i r) (cons a i)) ^ (w i r) ≤
      ∏ i : Fin n, ∑ sh ∈ cons a i, mix i sh := by
    intro a
    refine my_prod_le_prod Finset.univ
      (fun i _ => Finset.prod_nonneg fun r _ =>
        Real.rpow_nonneg (setProb_nonneg (hlaw_nn i r) _) _)
      (fun i _ => ?_)
    calc ∏ r : Fin k, (setProb (law i r) (cons a i)) ^ (w i r)
        ≤ ∑ r : Fin k, w i r * setProb (law i r) (cons a i) :=
          Real.geom_mean_le_arith_mean_weighted Finset.univ (w i)
            (fun r => setProb (law i r) (cons a i)) (fun r _ => hw_nn i r) (hw_sum i)
            (fun r _ => setProb_nonneg (hlaw_nn i r) _)
      _ = ∑ sh ∈ cons a i, mix i sh := by
          unfold setProb; dsimp [mix]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  -- Sum over `a` is a sum over pairwise disjoint subsets of `Fin n → SigHist S t`
  let prodSet : Hist n t → Finset (Fin n → SigHist S t) :=
    fun a => Fintype.piFinset (cons a)
  have hprod_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Hist n t)) : Set (Hist n t)) prodSet := by
    intro a _ a' _ hne
    change Disjoint (prodSet a) (prodSet a')
    obtain ⟨i, hi⟩ := hdisj a a' hne
    rw [Finset.disjoint_left]
    intro f hf hf'
    rw [Fintype.mem_piFinset] at hf hf'
    exact Finset.disjoint_left.1 hi (hf i) (hf' i)
  have hprod_eq : ∀ a : Hist n t,
      ∏ i : Fin n, ∑ sh ∈ cons a i, mix i sh =
      ∑ f ∈ prodSet a, ∏ i : Fin n, mix i (f i) := by
    intro a
    calc ∏ i : Fin n, ∑ sh ∈ cons a i, mix i sh
        = ∏ i : Fin n, ∑ sh : SigHist S t, (if sh ∈ cons a i then mix i sh else 0) :=
          Finset.prod_congr rfl fun i _ => by simp [Finset.sum_filter]
      _ = ∑ f : Fin n → SigHist S t, ∏ i : Fin n, (if f i ∈ cons a i then mix i (f i) else 0) :=
          Fintype.prod_sum _
      _ = ∑ f : Fin n → SigHist S t, (if f ∈ prodSet a then ∏ i : Fin n, mix i (f i) else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : f ∈ prodSet a
          · rw [if_pos hf]
            rw [Fintype.mem_piFinset] at hf
            exact Finset.prod_congr rfl fun i _ => if_pos (hf i)
          · rw [if_neg hf]
            rw [Fintype.mem_piFinset] at hf
            push Not at hf
            obtain ⟨i, hi⟩ := hf
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      _ = ∑ f ∈ prodSet a, ∏ i : Fin n, mix i (f i) := by simp [Finset.sum_filter]
  calc ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin k, (setProb (law i r) (cons a i)) ^ (w i r)
      ≤ ∑ a : Hist n t, ∏ i : Fin n, ∑ sh ∈ cons a i, mix i sh :=
        Finset.sum_le_sum fun a _ => hstep1 a
    _ = ∑ a : Hist n t, ∑ f ∈ prodSet a, ∏ i : Fin n, mix i (f i) :=
        Finset.sum_congr rfl fun a _ => hprod_eq a
    _ = ∑ f ∈ Finset.univ.biUnion prodSet, ∏ i : Fin n, mix i (f i) :=
        (Finset.sum_biUnion hprod_disj).symm
    _ ≤ ∑ f : Fin n → SigHist S t, ∏ i : Fin n, mix i (f i) :=
        Finset.sum_le_univ_sum_of_nonneg fun f =>
          Finset.prod_nonneg fun i _ => hmix_nn i (f i)
    _ = ∏ i : Fin n, ∑ sh : SigHist S t, mix i sh :=
        (Fintype.prod_sum mix).symm
    _ = 1 := by simp [hmix_sum]

/-! ## Part 3: Bayesian action rule, consistent sets `S_i(a)`, and learning rate `r_n` -/

open scoped Classical

/-- Deterministic action rule from posterior log-odds `x` with common tie rule `tie`. -/
noncomputable def actRule (tie : TieRule) (x : ℝ) : Act :=
  if 0 < x then true else if x < 0 then false else tie

lemma actRule_eq_false_imp (tie : TieRule) {x : ℝ} (h : actRule tie x = false) : x ≤ 0 := by
  unfold actRule at h
  by_contra hpos
  push Not at hpos
  simp [hpos] at h

lemma actRule_eq_true_imp (tie : TieRule) {x : ℝ} (h : actRule tie x = true) : 0 ≤ x := by
  unfold actRule at h
  by_contra hneg
  push Not at hneg
  simp [not_lt.2 hneg.le, hneg] at h

/-- Truncate an action history of length `t + 1` to its prefix of length `t`. -/
def histPrev {n t : ℕ} (a : Hist n (t + 1)) : Hist n t :=
  fun τ => a τ.castSucc

/-- Truncate a signal history of length `t + 1` to its prefix of length `t`. -/
def sigPrev {t : ℕ} (sh : SigHist S (t + 1)) : SigHist S t :=
  fun τ => sh τ.castSucc

@[simp]
lemma histPrev_snoc {n t : ℕ} (a : Hist n t) (b : Fin n → Act) :
    histPrev (Fin.snoc a b) = a := by
  funext τ; simp [histPrev]

@[simp]
lemma sigPrev_snoc {t : ℕ} (sh : SigHist S t) (s : S) :
    sigPrev (Fin.snoc sh s) = sh := by
  funext τ; simp [sigPrev]

/-- Recursive definition of the consistent signal-history sets `S_i(a)` and social LLR `R_i(a)`. -/
noncomputable def consSet (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) :
    ∀ t : ℕ, Hist n t → Fin n → Finset (SigHist S t)
  | 0, _, _ => Finset.univ
  | t + 1, a, i =>
      let prev := consSet μ n tie t (histPrev a)
      let R := ∑ j ∈ Finset.univ.erase i,
        Real.log (setProb μ.pH (prev j) / setProb μ.pL (prev j))
      Finset.univ.filter fun sh =>
        sigPrev sh ∈ prev i ∧ actRule tie (llrSum μ sh + R) = a (Fin.last t) i

/-- Social log-likelihood ratio `R_i(a)` observed by agent `i` after history `a`. -/
noncomputable def socialLLR (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n t) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    Real.log (setProb μ.pH (consSet μ n tie t a j) / setProb μ.pL (consSet μ n tie t a j))

lemma mem_consSet_succ (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n (t + 1)) (i : Fin n) (sh : SigHist S (t + 1)) :
    sh ∈ consSet μ n tie (t + 1) a i ↔
      sigPrev sh ∈ consSet μ n tie t (histPrev a) i ∧
      actRule tie (llrSum μ sh + socialLLR μ n tie t (histPrev a) i) = a (Fin.last t) i := by
  simp [consSet, socialLLR]

/-- For distinct histories `a ≠ a'`, some agent `i` has disjoint consistent sets. -/
lemma consSet_pairwise_disjoint (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) :
    ∀ t (a a' : Hist n t), a ≠ a' →
      ∃ i : Fin n, Disjoint (consSet μ n tie t a i) (consSet μ n tie t a' i)
  | 0, a, a', hne => by
      exfalso; apply hne; funext τ; exact Fin.elim0 τ
  | t + 1, a, a', hne => by
      by_cases hp : histPrev a = histPrev a'
      · -- They differ at the last period for some agent i
        have hex : ∃ i : Fin n, a (Fin.last t) i ≠ a' (Fin.last t) i := by
          by_contra hall
          push Not at hall
          apply hne; funext τ
          refine Fin.lastCases ?_ ?_ τ
          · funext i; exact hall i
          · intro τ'; exact congrFun hp τ'
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, ?_⟩
        rw [Finset.disjoint_left]
        intro sh h1 h2
        simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and, hp] at h1 h2
        have heq := h1.2.symm.trans h2.2
        exact hi heq
      · obtain ⟨i, hi⟩ := consSet_pairwise_disjoint μ n tie t (histPrev a) (histPrev a') hp
        refine ⟨i, ?_⟩
        rw [Finset.disjoint_left]
        intro sh h1 h2
        simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Finset.disjoint_left.1 hi h1.1 h2.1

/-- `h_i = 0 ↔ S_i(a) = ∅ ↔ l_i = 0`. -/
lemma setProb_pos_iff_nonempty {p : S → ℝ} (hp : ∀ s, 0 < p s) {t : ℕ}
    (A : Finset (SigHist S t)) : 0 < setProb p A ↔ A.Nonempty :=
  ⟨fun h => by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    simp [he, setProb] at h,
   setProb_pos_of_nonempty hp⟩

/-- Wrong-event set for agent `i` at period `t + 1` given history `a` of length `t`. -/
noncomputable def wrongSet (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n t) (i : Fin n) (target : Act) : Finset (SigHist S (t + 1)) :=
  Finset.univ.filter fun sh =>
    sigPrev sh ∈ consSet μ n tie t a i ∧
    actRule tie (llrSum μ sh + socialLLR μ n tie t a i) = target

/-- Probability under state `H` that all agents in `J` play `a_L` (wrong) at period `t + 1`. -/
noncomputable def probAllWrongH (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (J : Finset (Fin n)) : ℝ :=
  ∑ a : Hist n t,
    (∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false)) *
    (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a j))

/-- Probability under state `L` that all agents in `J` play `a_H` (wrong) at period `t + 1`. -/
noncomputable def probAllWrongL (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (J : Finset (Fin n)) : ℝ :=
  ∑ a : Hist n t,
    (∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true)) *
    (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a j))

/-- Marginal sum over the last signal: `setProb q (wrongSet ...) ≤ setProb q (consSet ...)`. -/
lemma setProb_wrongSet_le (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n t) (i : Fin n) (target : Act) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hq_sum : ∑ s, q s = 1) :
    setProb q (wrongSet μ n tie t a i target) ≤ setProb q (consSet μ n tie t a i) := by
  let ext : Finset (SigHist S (t + 1)) :=
    Finset.univ.filter fun sh => sigPrev sh ∈ consSet μ n tie t a i
  have hsub : wrongSet μ n tie t a i target ⊆ ext := fun sh hsh => by
    simp only [wrongSet, ext, Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢
    exact hsh.1
  calc setProb q (wrongSet μ n tie t a i target)
      ≤ setProb q ext := setProb_mono hq hsub
    _ = setProb q (consSet μ n tie t a i) := by
        unfold setProb
        let e : SigHist S (t + 1) ≃ SigHist S t × S :=
          { toFun := fun sh => (sigPrev sh, sh (Fin.last t))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
            right_inv := fun p => by ext <;> simp [sigPrev] }
        rw [show ∑ sh ∈ ext, seqProb q sh = ∑ sh, if sh ∈ ext then seqProb q sh else 0 by
          simp [Finset.sum_filter]]
        rw [← Equiv.sum_comp e.symm]
        simp_rw [Fintype.sum_prod_type]
        have hterm : ∀ (sh0 : SigHist S t) (s : S),
            (if e.symm (sh0, s) ∈ ext then seqProb q (e.symm (sh0, s)) else 0) =
            (if sh0 ∈ consSet μ n tie t a i then seqProb q sh0 * q s else 0) := by
          intro sh0 s
          have hm : e.symm (sh0, s) ∈ ext ↔ sh0 ∈ consSet μ n tie t a i := by
            simp [ext, e]
          by_cases h0 : sh0 ∈ consSet μ n tie t a i
          · rw [if_pos (hm.2 h0), if_pos h0, seqProb_snoc]; simp [e]
          · rw [if_neg (mt hm.1 h0), if_neg h0]
        simp_rw [hterm]
        calc ∑ sh0 : SigHist S t, ∑ s : S,
                (if sh0 ∈ consSet μ n tie t a i then seqProb q sh0 * q s else 0)
            = ∑ sh0 : SigHist S t, (if sh0 ∈ consSet μ n tie t a i then seqProb q sh0 else 0) := by
              refine Finset.sum_congr rfl fun sh0 _ => ?_
              by_cases h0 : sh0 ∈ consSet μ n tie t a i
              · simp [h0, ← Finset.mul_sum, hq_sum]
              · simp [h0]
          _ = ∑ sh0 ∈ consSet μ n tie t a i, seqProb q sh0 := by simp [Finset.sum_filter]

/-- **Chernoff bound for `wrongSet` under state `H`:**
    `P_H(wrongSet) ≤ exp (-λ R_i - (t + 1) K(λ)) * Q_λ(consSet)`. -/
lemma chernoff_wrongSet_H (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n t) (i : Fin n) {lam : ℝ} (h0 : 0 ≤ lam) :
    setProb μ.pH (wrongSet μ n tie t a i false) ≤
      Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
      setProb (qLaw μ lam) (consSet μ n tie t a i) := by
  calc setProb μ.pH (wrongSet μ n tie t a i false)
      = ∑ sh ∈ wrongSet μ n tie t a i false,
          Real.exp (lam * llrSum μ sh - ((t + 1 : ℕ) : ℝ) * K μ lam) *
          seqProb (qLaw μ lam) sh :=
        Finset.sum_congr rfl fun sh _ => seqProb_pH_eq_tilted μ lam sh
    _ ≤ ∑ sh ∈ wrongSet μ n tie t a i false,
          Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
          seqProb (qLaw μ lam) sh := by
        refine Finset.sum_le_sum fun sh hsh => mul_le_mul_of_nonneg_right ?_
          (seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh)
        simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsh
        have hle := actRule_eq_false_imp tie hsh.2
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
        setProb (qLaw μ lam) (wrongSet μ n tie t a i false) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
        setProb (qLaw μ lam) (consSet μ n tie t a i) :=
        mul_le_mul_of_nonneg_left
          (setProb_wrongSet_le μ n tie t a i false (qLaw μ lam)
            (fun s => (qLaw_pos μ lam s).le) (sum_qLaw μ lam))
          (Real.exp_pos _).le

/-- **Step 1 (under `H`):** for any subset `J` of size `m ≥ 1` and any `t`,
    `P_H(all of J wrong at t + 1) ≤ exp (-(t + 1) * u_m)`. -/
theorem step1_all_wrong_H (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (J : Finset (Fin n)) (hm : 1 ≤ J.card) :
    probAllWrongH μ n tie t J ≤ Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ J.card) := by
  set m := J.card with hm_def
  obtain ⟨lam, hlam, hmax⟩ := uVal_attained μ m hm
  have hden := uObj_den_pos m hm hlam.1
  set θ : ℝ := 1 / (1 + ((m : ℝ) - 1) * lam) with hθ_def
  have hθ_pos : 0 < θ := div_pos one_pos hden
  have hθ_le : θ ≤ 1 := by
    rw [hθ_def, div_le_one hden]
    have : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    nlinarith [hlam.1]
  have h1θ_nn : 0 ≤ 1 - θ := by linarith
  have hlmθ_nn : 0 ≤ lam * (m : ℝ) * θ := mul_nonneg (mul_nonneg hlam.1 (by positivity)) hθ_pos.le
  have hlmθ_le : lam * (m : ℝ) * θ ≤ 1 := by
    rw [hθ_def, mul_one_div, div_le_one hden]
    linarith [hlam.2]
  have hlam_m1_θ : lam * ((m : ℝ) - 1) * θ = 1 - θ := by
    rw [hθ_def]
    have hne : (1 : ℝ) + ((m : ℝ) - 1) * lam ≠ 0 := hden.ne'
    calc lam * ((m : ℝ) - 1) * (1 / (1 + ((m : ℝ) - 1) * lam))
        = (1 + ((m : ℝ) - 1) * lam - 1) / (1 + ((m : ℝ) - 1) * lam) := by ring
      _ = 1 - 1 / (1 + ((m : ℝ) - 1) * lam) := by rw [sub_div, div_self hne]
  -- Three laws for Step 0: 0 ↦ Q_λ, 1 ↦ pH, 2 ↦ pL
  let law : Fin n → Fin 3 → S → ℝ := fun _ r =>
    if r = 0 then qLaw μ lam else if r = 1 then μ.pH else μ.pL
  let wt : Fin n → Fin 3 → ℝ := fun i r =>
    if i ∈ J then (if r = 0 then θ else if r = 1 then 0 else 1 - θ)
    else (if r = 0 then 0 else if r = 1 then 1 - lam * (m : ℝ) * θ else lam * (m : ℝ) * θ)
  have hstep0 :
      ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin 3,
        (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) ≤ 1 := by
    refine step0_holder (consSet μ n tie t) (consSet_pairwise_disjoint μ n tie t)
      law ?_ ?_ wt ?_ ?_
    · intro _ r s; dsimp [law]; split_ifs
      · exact (qLaw_pos μ lam s).le
      · exact (μ.pH_pos s).le
      · exact (μ.pL_pos s).le
    · intro _ r; dsimp [law]; split_ifs
      · exact sum_qLaw μ lam
      · exact μ.sum_pH
      · exact μ.sum_pL
    · intro i r; dsimp [wt]; split_ifs <;> linarith
    · intro i
      rw [Fin.sum_univ_three]
      dsimp [wt]
      by_cases hi : i ∈ J <;> simp [hi]
  have hterm : ∀ a : Hist n t,
      (∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false)) *
      (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a j)) ≤
      Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
      ∏ i : Fin n, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := by
    intro a
    by_cases hne : ∀ k : Fin n, (consSet μ n tie t a k).Nonempty
    · have hh_pos : ∀ k, 0 < setProb μ.pH (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty μ.pH_pos (hne k)
      have hl_pos : ∀ k, 0 < setProb μ.pL (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty μ.pL_pos (hne k)
      have hq_pos : ∀ k, 0 < setProb (qLaw μ lam) (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty (qLaw_pos μ lam) (hne k)
      have hi_bound : ∀ i ∈ J,
          setProb μ.pH (wrongSet μ n tie t a i false) ≤
          (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) *
          (Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
           setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ := by
        intro i _
        have h1 : setProb μ.pH (wrongSet μ n tie t a i false) ≤
            setProb μ.pH (consSet μ n tie t a i) :=
          setProb_wrongSet_le μ n tie t a i false μ.pH (fun s => (μ.pH_pos s).le) μ.sum_pH
        have h2 := chernoff_wrongSet_H μ n tie t a i hlam.1
        have hp_nn : 0 ≤ setProb μ.pH (wrongSet μ n tie t a i false) :=
          setProb_nonneg (fun s => (μ.pH_pos s).le) _
        calc setProb μ.pH (wrongSet μ n tie t a i false)
            = (setProb μ.pH (wrongSet μ n tie t a i false)) ^ (1 - θ) *
              (setProb μ.pH (wrongSet μ n tie t a i false)) ^ θ := by
                rw [← Real.rpow_add_of_nonneg hp_nn h1θ_nn hθ_pos.le,
                  show (1 - θ) + θ = 1 by ring, Real.rpow_one]
          _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp_nn h1 h1θ_nn)
                (Real.rpow_le_rpow hp_nn h2 hθ_pos.le)
                (Real.rpow_nonneg hp_nn _)
                (Real.rpow_nonneg (hh_pos i).le _)
      -- Expand product of exp(-lam * theta * R_i)
      have hR_sum : ∑ i ∈ J, socialLLR μ n tie t a i
          = ((m : ℝ) - 1) * ∑ i ∈ J, Real.log (setProb μ.pH (consSet μ n tie t a i) /
              setProb μ.pL (consSet μ n tie t a i)) +
            (m : ℝ) * ∑ j ∈ Jᶜ, Real.log (setProb μ.pH (consSet μ n tie t a j) /
              setProb μ.pL (consSet μ n tie t a j)) := by
        let ρ : Fin n → ℝ := fun k =>
          Real.log (setProb μ.pH (consSet μ n tie t a k) / setProb μ.pL (consSet μ n tie t a k))
        have he : ∀ i : Fin n, socialLLR μ n tie t a i = (∑ k : Fin n, ρ k) - ρ i := by
          intro i; unfold socialLLR; dsimp [ρ]
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        simp_rw [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_add_sum_compl J ρ]
        rw [← hm_def]
        ring
      have hprod_R : ∏ i ∈ J, Real.exp (-lam * θ * socialLLR μ n tie t a i) =
          (∏ i ∈ J, (setProb μ.pL (consSet μ n tie t a i) /
            setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ)) *
          (∏ j ∈ Jᶜ, (setProb μ.pL (consSet μ n tie t a j) /
            setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, hR_sum, mul_add, Real.exp_add]
        congr 1
        · rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.rpow_def_of_pos (div_pos (hl_pos i) (hh_pos i))]
          congr 1
          have hlog : Real.log (setProb μ.pL (consSet μ n tie t a i) / setProb μ.pH (consSet μ n tie t a i)) =
              -Real.log (setProb μ.pH (consSet μ n tie t a i) / setProb μ.pL (consSet μ n tie t a i)) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog, ← hlam_m1_θ]; ring
        · rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.rpow_def_of_pos (div_pos (hl_pos j) (hh_pos j))]
          congr 1
          have hlog : Real.log (setProb μ.pL (consSet μ n tie t a j) / setProb μ.pH (consSet μ n tie t a j)) =
              -Real.log (setProb μ.pH (consSet μ n tie t a j) / setProb μ.pL (consSet μ n tie t a j)) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog]; ring
      -- Split LHS products and combine
      have hprod_J : ∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false) ≤
          Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
          (∏ i ∈ J, Real.exp (-lam * θ * socialLLR μ n tie t a i)) *
          (∏ i ∈ J, (setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
            (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ)) := by
        calc ∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false)
            ≤ ∏ i ∈ J, ((setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) *
                (Real.exp (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
                 setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ) :=
              my_prod_le_prod J
                (fun i _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _)
                hi_bound
          _ = ∏ i ∈ J, (Real.exp (-((t + 1 : ℕ) : ℝ) * θ * K μ lam) *
                Real.exp (-lam * θ * socialLLR μ n tie t a i) *
                ((setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
                 (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ))) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Real.mul_rpow (Real.exp_pos _).le (hq_pos i).le, ← Real.exp_mul,
                show (-lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) * θ
                  = -((t + 1 : ℕ) : ℝ) * θ * K μ lam + -lam * θ * socialLLR μ n tie t a i by ring,
                Real.exp_add]
              ring
          _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, ← hm_def,
                ← Real.exp_nat_mul]
              congr 2; ring
      have hcancel_J : ∀ i ∈ J,
          (setProb μ.pL (consSet μ n tie t a i) / setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) *
          ((setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
           (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ)) =
          ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := by
        intro i hi
        rw [Fin.prod_univ_three]
        dsimp [law, wt]
        simp only [hi, ↓reduceIte, Fin.reduceEq, Real.rpow_zero, mul_one]
        rw [Real.div_rpow (hl_pos i).le (hh_pos i).le]
        have hne_p : (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) ≠ 0 :=
          (Real.rpow_pos_of_pos (hh_pos i) (1 - θ)).ne'
        calc (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) / (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) *
              ((setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
               (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ))
            = (setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
              (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) := by field_simp [hne_p]
          _ = _ := by simp [law, wt, hi]
      have hcancel_Jc : ∀ j ∈ Jᶜ,
          (setProb μ.pL (consSet μ n tie t a j) / setProb μ.pH (consSet μ n tie t a j)) ^
            (lam * (m : ℝ) * θ) *
          setProb μ.pH (consSet μ n tie t a j) =
          ∏ r : Fin 3, (setProb (law j r) (consSet μ n tie t a j)) ^ (wt j r) := by
        intro j hj
        have hnj : j ∉ J := Finset.mem_compl.1 hj
        rw [Fin.prod_univ_three]
        dsimp [law, wt]
        simp only [hnj, ↓reduceIte, Fin.reduceEq, Real.rpow_zero, one_mul]
        rw [Real.div_rpow (hl_pos j).le (hh_pos j).le]
        have hpow : (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
            (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
            setProb μ.pH (consSet μ n tie t a j) =
            (setProb μ.pH (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
            (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) := by
          have hp_split : setProb μ.pH (consSet μ n tie t a j) =
              (setProb μ.pH (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
              (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) := by
            rw [← Real.rpow_add_of_nonneg (hh_pos j).le (by linarith) hlmθ_nn,
              show (1 - lam * (m : ℝ) * θ) + lam * (m : ℝ) * θ = 1 by ring, Real.rpow_one]
          have hne_p : (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) ≠ 0 :=
            (Real.rpow_pos_of_pos (hh_pos j) (lam * (m : ℝ) * θ)).ne'
          calc (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
                  (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
                  setProb μ.pH (consSet μ n tie t a j)
              = (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
                  (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
                  ((setProb μ.pH (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
                   (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ)) :=
                congrArg (fun x => _ * x) hp_split
            _ = _ := by field_simp [hne_p]
        rw [hpow]
      calc (∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false)) *
           (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a j))
          ≤ (Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
             (∏ i ∈ J, Real.exp (-lam * θ * socialLLR μ n tie t a i)) *
             (∏ i ∈ J, (setProb (qLaw μ lam) (consSet μ n tie t a i)) ^ θ *
               (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ))) *
            (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a j)) :=
            mul_le_mul_of_nonneg_right hprod_J
              (Finset.prod_nonneg fun j _ => (hh_pos j).le)
        _ = Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
            ((∏ i ∈ J, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r)) *
             (∏ j ∈ Jᶜ, ∏ r : Fin 3, (setProb (law j r) (consSet μ n tie t a j)) ^ (wt j r))) := by
            rw [hprod_R]
            have h1 := Finset.prod_congr rfl hcancel_J
            have h2 := Finset.prod_congr rfl hcancel_Jc
            rw [← h1, ← h2]
            simp only [Finset.prod_mul_distrib]
            have he_eq : Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) =
                Real.exp ((m : ℝ) * (-((t + 1 : ℕ) : ℝ) * (θ * K μ lam))) := by
              congr 1; ring
            rw [he_eq]
            ac_rfl
        _ = _ := by rw [Finset.prod_mul_prod_compl]
    · push Not at hne
      obtain ⟨k, hk⟩ := hne
      have hzero : (∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a i false)) *
          (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a j)) = 0 := by
        by_cases hkJ : k ∈ J
        · have hw : wrongSet μ n tie t a k false = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro sh hsh
            simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and, hk] at hsh
            exact absurd hsh.1 (Finset.notMem_empty _)
          have hz : setProb μ.pH (wrongSet μ n tie t a k false) = 0 := by
            rw [hw, setProb, Finset.sum_empty]
          rw [Finset.prod_eq_zero hkJ hz, zero_mul]
        · have hz : setProb μ.pH (consSet μ n tie t a k) = 0 := by
            rw [hk, setProb, Finset.sum_empty]
          rw [Finset.prod_eq_zero (Finset.mem_compl.2 hkJ) hz, mul_zero]
      rw [hzero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
        Finset.prod_nonneg fun r _ => Real.rpow_nonneg (setProb_nonneg (by
          intro s; dsimp [law]; split_ifs
          · exact (qLaw_pos μ lam s).le
          · exact (μ.pH_pos s).le
          · exact (μ.pL_pos s).le) _) _)
  have hbound : probAllWrongH μ n tie t J ≤
      Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) := by
    calc probAllWrongH μ n tie t J
        ≤ ∑ a : Hist n t, Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
            ∏ i : Fin n, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
          ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin 3,
            (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) * 1 :=
          mul_le_mul_of_nonneg_left hstep0 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hval : (m : ℝ) * θ * K μ lam = uVal μ m := by
    rw [← hmax, hθ_def]; unfold uObj; ring
  rwa [hval] at hbound

/-- Direct Chernoff bound for `wrongSet` under state `L` (avoids needing tie-rule flipping). -/
lemma seqProb_pL_eq_tilted (μ : SymSignalLaw S) (lam : ℝ) {t : ℕ} (sh : SigHist S t) :
    seqProb μ.pL sh =
      Real.exp (-lam * llrSum μ sh - (t : ℝ) * K μ (1 - lam)) * seqProb (qLaw μ (1 - lam)) sh := by
  have := seqProb_pH_eq_tilted μ (1 - lam) sh
  have h1 : ∀ τ, μ.pL (sh τ) = Real.exp (-llr μ (sh τ)) * μ.pH (sh τ) := fun τ => by
    unfold llr; rw [Real.exp_neg, Real.exp_log (div_pos (μ.pH_pos _) (μ.pL_pos _)), inv_div]
    field_simp [(μ.pH_pos _).ne']
  unfold seqProb llrSum
  calc ∏ τ : Fin t, μ.pL (sh τ)
      = ∏ τ : Fin t, (Real.exp (-llr μ (sh τ)) * μ.pH (sh τ)) :=
        Finset.prod_congr rfl fun τ _ => h1 τ
    _ = Real.exp (-(∑ τ : Fin t, llr μ (sh τ))) * seqProb μ.pH sh := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        simp only [Finset.sum_neg_distrib]; rfl
    _ = Real.exp (-(∑ τ : Fin t, llr μ (sh τ))) *
        (Real.exp ((1 - lam) * ∑ τ : Fin t, llr μ (sh τ) - (t : ℝ) * K μ (1 - lam)) *
         seqProb (qLaw μ (1 - lam)) sh) := by rw [this]; rfl
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring

lemma chernoff_wrongSet_L (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (a : Hist n t) (i : Fin n) {lam : ℝ} (h0 : 0 ≤ lam) :
    setProb μ.pL (wrongSet μ n tie t a i true) ≤
      Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
      setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i) := by
  calc setProb μ.pL (wrongSet μ n tie t a i true)
      = ∑ sh ∈ wrongSet μ n tie t a i true,
          Real.exp (-lam * llrSum μ sh - ((t + 1 : ℕ) : ℝ) * K μ (1 - lam)) *
          seqProb (qLaw μ (1 - lam)) sh :=
        Finset.sum_congr rfl fun sh _ => seqProb_pL_eq_tilted μ lam sh
    _ ≤ ∑ sh ∈ wrongSet μ n tie t a i true,
          Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
          seqProb (qLaw μ (1 - lam)) sh := by
        refine Finset.sum_le_sum fun sh hsh => mul_le_mul_of_nonneg_right ?_
          (seqProb_nonneg (fun s => (qLaw_pos μ (1 - lam) s).le) sh)
        simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsh
        have hge := actRule_eq_true_imp tie hsh.2
        rw [K_sym]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
        setProb (qLaw μ (1 - lam)) (wrongSet μ n tie t a i true) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
        setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i) :=
        mul_le_mul_of_nonneg_left
          (setProb_wrongSet_le μ n tie t a i true (qLaw μ (1 - lam))
            (fun s => (qLaw_pos μ (1 - lam) s).le) (sum_qLaw μ (1 - lam)))
          (Real.exp_pos _).le

/-- **Step 1 (under `L`):** for any subset `J` of size `m ≥ 1` and any `t`,
    `P_L(all of J wrong at t + 1) ≤ exp (-(t + 1) * u_m)`. -/
theorem step1_all_wrong_L (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) (t : ℕ)
    (J : Finset (Fin n)) (hm : 1 ≤ J.card) :
    probAllWrongL μ n tie t J ≤ Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ J.card) := by
  set m := J.card with hm_def
  obtain ⟨lam, hlam, hmax⟩ := uVal_attained μ m hm
  have hden := uObj_den_pos m hm hlam.1
  set θ : ℝ := 1 / (1 + ((m : ℝ) - 1) * lam) with hθ_def
  have hθ_pos : 0 < θ := div_pos one_pos hden
  have hθ_le : θ ≤ 1 := by
    rw [hθ_def, div_le_one hden]
    have : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    nlinarith [hlam.1]
  have h1θ_nn : 0 ≤ 1 - θ := by linarith
  have hlmθ_nn : 0 ≤ lam * (m : ℝ) * θ := mul_nonneg (mul_nonneg hlam.1 (by positivity)) hθ_pos.le
  have hlmθ_le : lam * (m : ℝ) * θ ≤ 1 := by
    rw [hθ_def, mul_one_div, div_le_one hden]
    linarith [hlam.2]
  have hlam_m1_θ : lam * ((m : ℝ) - 1) * θ = 1 - θ := by
    rw [hθ_def]
    have hne : (1 : ℝ) + ((m : ℝ) - 1) * lam ≠ 0 := hden.ne'
    calc lam * ((m : ℝ) - 1) * (1 / (1 + ((m : ℝ) - 1) * lam))
        = (1 + ((m : ℝ) - 1) * lam - 1) / (1 + ((m : ℝ) - 1) * lam) := by ring
      _ = 1 - 1 / (1 + ((m : ℝ) - 1) * lam) := by rw [sub_div, div_self hne]
  let law : Fin n → Fin 3 → S → ℝ := fun _ r =>
    if r = 0 then qLaw μ (1 - lam) else if r = 1 then μ.pL else μ.pH
  let wt : Fin n → Fin 3 → ℝ := fun i r =>
    if i ∈ J then (if r = 0 then θ else if r = 1 then 0 else 1 - θ)
    else (if r = 0 then 0 else if r = 1 then 1 - lam * (m : ℝ) * θ else lam * (m : ℝ) * θ)
  have hstep0 :
      ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin 3,
        (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) ≤ 1 := by
    refine step0_holder (consSet μ n tie t) (consSet_pairwise_disjoint μ n tie t)
      law ?_ ?_ wt ?_ ?_
    · intro _ r s; dsimp [law]; split_ifs
      · exact (qLaw_pos μ (1 - lam) s).le
      · exact (μ.pL_pos s).le
      · exact (μ.pH_pos s).le
    · intro _ r; dsimp [law]; split_ifs
      · exact sum_qLaw μ (1 - lam)
      · exact μ.sum_pL
      · exact μ.sum_pH
    · intro i r; dsimp [wt]; split_ifs <;> linarith
    · intro i; rw [Fin.sum_univ_three]; dsimp [wt]; by_cases hi : i ∈ J <;> simp [hi]
  have hterm : ∀ a : Hist n t,
      (∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true)) *
      (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a j)) ≤
      Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
      ∏ i : Fin n, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := by
    intro a
    by_cases hne : ∀ k : Fin n, (consSet μ n tie t a k).Nonempty
    · have hh_pos : ∀ k, 0 < setProb μ.pH (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty μ.pH_pos (hne k)
      have hl_pos : ∀ k, 0 < setProb μ.pL (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty μ.pL_pos (hne k)
      have hq_pos : ∀ k, 0 < setProb (qLaw μ (1 - lam)) (consSet μ n tie t a k) :=
        fun k => setProb_pos_of_nonempty (qLaw_pos μ (1 - lam)) (hne k)
      have hi_bound : ∀ i ∈ J,
          setProb μ.pL (wrongSet μ n tie t a i true) ≤
          (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) *
          (Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
           setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ := by
        intro i _
        have h1 : setProb μ.pL (wrongSet μ n tie t a i true) ≤
            setProb μ.pL (consSet μ n tie t a i) :=
          setProb_wrongSet_le μ n tie t a i true μ.pL (fun s => (μ.pL_pos s).le) μ.sum_pL
        have h2 := chernoff_wrongSet_L μ n tie t a i hlam.1
        have hp_nn : 0 ≤ setProb μ.pL (wrongSet μ n tie t a i true) :=
          setProb_nonneg (fun s => (μ.pL_pos s).le) _
        calc setProb μ.pL (wrongSet μ n tie t a i true)
            = (setProb μ.pL (wrongSet μ n tie t a i true)) ^ (1 - θ) *
              (setProb μ.pL (wrongSet μ n tie t a i true)) ^ θ := by
                rw [← Real.rpow_add_of_nonneg hp_nn h1θ_nn hθ_pos.le,
                  show (1 - θ) + θ = 1 by ring, Real.rpow_one]
          _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp_nn h1 h1θ_nn)
                (Real.rpow_le_rpow hp_nn h2 hθ_pos.le)
                (Real.rpow_nonneg hp_nn _)
                (Real.rpow_nonneg (hl_pos i).le _)
      have hR_sum : ∑ i ∈ J, socialLLR μ n tie t a i
          = ((m : ℝ) - 1) * ∑ i ∈ J, Real.log (setProb μ.pH (consSet μ n tie t a i) /
              setProb μ.pL (consSet μ n tie t a i)) +
            (m : ℝ) * ∑ j ∈ Jᶜ, Real.log (setProb μ.pH (consSet μ n tie t a j) /
              setProb μ.pL (consSet μ n tie t a j)) := by
        let ρ : Fin n → ℝ := fun k =>
          Real.log (setProb μ.pH (consSet μ n tie t a k) / setProb μ.pL (consSet μ n tie t a k))
        have he : ∀ i : Fin n, socialLLR μ n tie t a i = (∑ k : Fin n, ρ k) - ρ i := by
          intro i; unfold socialLLR; dsimp [ρ]
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        simp_rw [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_add_sum_compl J ρ, ← hm_def]; ring
      have hprod_R : ∏ i ∈ J, Real.exp (lam * θ * socialLLR μ n tie t a i) =
          (∏ i ∈ J, (setProb μ.pH (consSet μ n tie t a i) /
            setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ)) *
          (∏ j ∈ Jᶜ, (setProb μ.pH (consSet μ n tie t a j) /
            setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, hR_sum, mul_add, Real.exp_add]
        congr 1
        · rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.rpow_def_of_pos (div_pos (hh_pos i) (hl_pos i))]
          congr 1; rw [← hlam_m1_θ]; ring
        · rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.rpow_def_of_pos (div_pos (hh_pos j) (hl_pos j))]
          congr 1; ring
      have hprod_J : ∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true) ≤
          Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
          (∏ i ∈ J, Real.exp (lam * θ * socialLLR μ n tie t a i)) *
          (∏ i ∈ J, (setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
            (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ)) := by
        calc ∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true)
            ≤ ∏ i ∈ J, ((setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) *
                (Real.exp (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) *
                 setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ) :=
              my_prod_le_prod J
                (fun i _ => setProb_nonneg (fun s => (μ.pL_pos s).le) _)
                hi_bound
          _ = ∏ i ∈ J, (Real.exp (-((t + 1 : ℕ) : ℝ) * θ * K μ lam) *
                Real.exp (lam * θ * socialLLR μ n tie t a i) *
                ((setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
                 (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ))) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Real.mul_rpow (Real.exp_pos _).le (hq_pos i).le, ← Real.exp_mul,
                show (lam * socialLLR μ n tie t a i - ((t + 1 : ℕ) : ℝ) * K μ lam) * θ
                  = -((t + 1 : ℕ) : ℝ) * θ * K μ lam + lam * θ * socialLLR μ n tie t a i by ring,
                Real.exp_add]
              ring
          _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, ← hm_def,
                ← Real.exp_nat_mul]
              congr 2; ring
      have hcancel_J : ∀ i ∈ J,
          (setProb μ.pH (consSet μ n tie t a i) / setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) *
          ((setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
           (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ)) =
          ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := by
        intro i hi
        rw [Fin.prod_univ_three]
        dsimp [law, wt]; simp only [hi, ↓reduceIte, Real.rpow_zero, mul_one,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
        rw [Real.div_rpow (hh_pos i).le (hl_pos i).le]
        have hne_p : (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) ≠ 0 :=
          (Real.rpow_pos_of_pos (hl_pos i) (1 - θ)).ne'
        calc (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) / (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ) *
              ((setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
               (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ))
            = (setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
              (setProb μ.pH (consSet μ n tie t a i)) ^ (1 - θ) := by field_simp [hne_p]
          _ = _ := by simp [law, wt, hi]
      have hcancel_Jc : ∀ j ∈ Jᶜ,
          (setProb μ.pH (consSet μ n tie t a j) / setProb μ.pL (consSet μ n tie t a j)) ^
            (lam * (m : ℝ) * θ) *
          setProb μ.pL (consSet μ n tie t a j) =
          ∏ r : Fin 3, (setProb (law j r) (consSet μ n tie t a j)) ^ (wt j r) := by
        intro j hj
        have hnj : j ∉ J := Finset.mem_compl.1 hj
        rw [Fin.prod_univ_three]
        dsimp [law, wt]
        simp only [hnj, ↓reduceIte, Fin.reduceEq, Real.rpow_zero, one_mul]
        rw [Real.div_rpow (hh_pos j).le (hl_pos j).le]
        have hpow : (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
            (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
            setProb μ.pL (consSet μ n tie t a j) =
            (setProb μ.pL (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
            (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) := by
          have hp_split : setProb μ.pL (consSet μ n tie t a j) =
              (setProb μ.pL (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
              (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) := by
            rw [← Real.rpow_add_of_nonneg (hl_pos j).le (by linarith) hlmθ_nn,
              show (1 - lam * (m : ℝ) * θ) + lam * (m : ℝ) * θ = 1 by ring, Real.rpow_one]
          have hne_p : (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) ≠ 0 :=
            (Real.rpow_pos_of_pos (hl_pos j) (lam * (m : ℝ) * θ)).ne'
          calc (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
                  (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
                  setProb μ.pL (consSet μ n tie t a j)
              = (setProb μ.pH (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) /
                  (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ) *
                  ((setProb μ.pL (consSet μ n tie t a j)) ^ (1 - lam * (m : ℝ) * θ) *
                   (setProb μ.pL (consSet μ n tie t a j)) ^ (lam * (m : ℝ) * θ)) :=
                congrArg (fun x => _ * x) hp_split
            _ = _ := by field_simp [hne_p]
        rw [hpow]
      calc (∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true)) *
           (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a j))
          ≤ (Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
             (∏ i ∈ J, Real.exp (lam * θ * socialLLR μ n tie t a i)) *
             (∏ i ∈ J, (setProb (qLaw μ (1 - lam)) (consSet μ n tie t a i)) ^ θ *
               (setProb μ.pL (consSet μ n tie t a i)) ^ (1 - θ))) *
            (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a j)) :=
            mul_le_mul_of_nonneg_right hprod_J (Finset.prod_nonneg fun j _ => (hl_pos j).le)
        _ = Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
            ((∏ i ∈ J, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r)) *
             (∏ j ∈ Jᶜ, ∏ r : Fin 3, (setProb (law j r) (consSet μ n tie t a j)) ^ (wt j r))) := by
            rw [hprod_R]
            have h1 := Finset.prod_congr rfl hcancel_J
            have h2 := Finset.prod_congr rfl hcancel_Jc
            rw [← h1, ← h2]
            simp only [Finset.prod_mul_distrib]
            have he_eq : Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) =
                Real.exp ((m : ℝ) * (-((t + 1 : ℕ) : ℝ) * (θ * K μ lam))) := by
              congr 1; ring
            rw [he_eq]
            ac_rfl
        _ = _ := by rw [Finset.prod_mul_prod_compl]
    · push Not at hne
      obtain ⟨k, hk⟩ := hne
      have hzero : (∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a i true)) *
          (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a j)) = 0 := by
        by_cases hkJ : k ∈ J
        · have hw : wrongSet μ n tie t a k true = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro sh hsh
            simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and, hk] at hsh
            exact absurd hsh.1 (Finset.notMem_empty _)
          have hz : setProb μ.pL (wrongSet μ n tie t a k true) = 0 := by
            rw [hw, setProb, Finset.sum_empty]
          rw [Finset.prod_eq_zero hkJ hz, zero_mul]
        · have hz : setProb μ.pL (consSet μ n tie t a k) = 0 := by
            rw [hk, setProb, Finset.sum_empty]
          rw [Finset.prod_eq_zero (Finset.mem_compl.2 hkJ) hz, mul_zero]
      rw [hzero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
        Finset.prod_nonneg fun r _ => Real.rpow_nonneg (setProb_nonneg (by
          intro s; dsimp [law]; split_ifs
          · exact (qLaw_pos μ (1 - lam) s).le
          · exact (μ.pL_pos s).le
          · exact (μ.pH_pos s).le) _) _)
  have hbound : probAllWrongL μ n tie t J ≤
      Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) := by
    calc probAllWrongL μ n tie t J
        ≤ ∑ a : Hist n t, Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
            ∏ i : Fin n, ∏ r : Fin 3, (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) *
          ∑ a : Hist n t, ∏ i : Fin n, ∏ r : Fin 3,
            (setProb (law i r) (consSet μ n tie t a i)) ^ (wt i r) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-((t + 1 : ℕ) : ℝ) * ((m : ℝ) * θ * K μ lam)) * 1 :=
          mul_le_mul_of_nonneg_left hstep0 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hval : (m : ℝ) * θ * K μ lam = uVal μ m := by
    rw [← hmax, hθ_def]; unfold uObj; ring
  rwa [hval] at hbound

/-! ## Part 4: Error probability, learning rate `r_n`, and Step 2 (`u_{⌈n/2⌉} ≤ r_n`) -/

/-- Probability under state `H` that agent `0` has strictly negative posterior log-odds at
    period `t` (the exact definition of `r_n` in the paper and `RESULT_part.md`). -/
noncomputable def errProbH (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) : ℝ :=
  match t with
  | 0 => 0
  | t' + 1 =>
      let i0 : Fin n := ⟨0, hn⟩
      ∑ a : Hist n t',
        setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t' + 1) =>
          sigPrev sh ∈ consSet μ n tie t' a i0 ∧
          llrSum μ sh + socialLLR μ n tie t' a i0 < 0) *
        ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie t' a j)

/-- The asymptotic social learning rate `r_n = liminf_{t → ∞} -(1/t) log P_H(L_0(t)+R_0(a^{t-1}) < 0)`. -/
noncomputable def rate (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) : ℝ :=
  Filter.liminf (fun t : ℕ => -Real.log (errProbH μ n hn tie t) / (t : ℝ)) atTop

lemma errProbH_le_one (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) :
    errProbH μ n hn tie t ≤ 1 := by
  cases t with
  | zero => norm_num [errProbH]
  | succ t' =>
      dsimp [errProbH]
      let i0 : Fin n := ⟨0, hn⟩
      calc ∑ a : Hist n t',
            setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t' + 1) =>
              sigPrev sh ∈ consSet μ n tie t' a i0 ∧
              llrSum μ sh + socialLLR μ n tie t' a i0 < 0) *
            ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie t' a j)
          ≤ ∑ a : Hist n t',
              setProb μ.pH (consSet μ n tie t' a i0) *
              ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie t' a j) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_
              (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _)
            have : (Finset.univ.filter fun sh : SigHist S (t' + 1) =>
                sigPrev sh ∈ consSet μ n tie t' a i0 ∧
                llrSum μ sh + socialLLR μ n tie t' a i0 < 0) ⊆
                Finset.univ.filter fun sh : SigHist S (t' + 1) =>
                sigPrev sh ∈ consSet μ n tie t' a i0 := by
              intro sh hsh
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢; exact hsh.1
            calc setProb μ.pH _
                ≤ setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t' + 1) =>
                    sigPrev sh ∈ consSet μ n tie t' a i0) := setProb_mono (fun s => (μ.pH_pos s).le) this
              _ = setProb μ.pH (consSet μ n tie t' a i0) := by
                  unfold setProb
                  let e : SigHist S (t' + 1) ≃ SigHist S t' × S :=
                    { toFun := fun sh => (sigPrev sh, sh (Fin.last t'))
                      invFun := fun p => Fin.snoc p.1 p.2
                      left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
                      right_inv := fun p => by ext <;> simp [sigPrev] }
                  rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t' + 1) =>
                        sigPrev sh ∈ consSet μ n tie t' a i0), seqProb μ.pH sh =
                      ∑ sh, if sigPrev sh ∈ consSet μ n tie t' a i0 then seqProb μ.pH sh else 0 by
                    simp [Finset.sum_filter]]
                  rw [← Equiv.sum_comp e.symm]
                  simp_rw [Fintype.sum_prod_type]
                  have ht : ∀ (sh0 : SigHist S t') (s : S),
                      (if sigPrev (e.symm (sh0, s)) ∈ consSet μ n tie t' a i0 then
                        seqProb μ.pH (e.symm (sh0, s)) else 0) =
                      (if sh0 ∈ consSet μ n tie t' a i0 then seqProb μ.pH sh0 * μ.pH s else 0) := by
                    intro sh0 s
                    by_cases h0 : sh0 ∈ consSet μ n tie t' a i0
                    · simp [e, sigPrev, h0, seqProb_snoc]
                    · simp [e, sigPrev, h0]
                  simp_rw [ht]
                  calc ∑ sh0 : SigHist S t', ∑ s : S,
                          (if sh0 ∈ consSet μ n tie t' a i0 then seqProb μ.pH sh0 * μ.pH s else 0)
                      = ∑ sh0 : SigHist S t', (if sh0 ∈ consSet μ n tie t' a i0 then seqProb μ.pH sh0 else 0) := by
                        refine Finset.sum_congr rfl fun sh0 _ => ?_
                        by_cases h0 : sh0 ∈ consSet μ n tie t' a i0
                        · simp [h0, ← Finset.mul_sum, μ.sum_pH]
                        · simp [h0]
                    _ = ∑ sh0 ∈ consSet μ n tie t' a i0, seqProb μ.pH sh0 := by simp [Finset.sum_filter]
        _ = ∑ a : Hist n t', ∏ j : Fin n, setProb μ.pH (consSet μ n tie t' a j) :=
            Finset.sum_congr rfl fun a _ => Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)
        _ ≤ 1 := by
            have := step0_holder (consSet μ n tie t') (consSet_pairwise_disjoint μ n tie t')
              (fun _ (_ : Fin 1) => μ.pH) (fun _ _ s => (μ.pH_pos s).le) (fun _ _ => μ.sum_pH)
              (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
            simpa using this

/-- **Step 2 (pointwise bound):** `P_H(L_0(t+2)+R_0(a^{t+1}) < 0) ≤ 2 * 2^n * exp (-(t+1) * u_{⌈n/2⌉})`. -/
theorem step2_errProb_le (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) :
    errProbH μ n hn tie (t + 2) ≤
      2 * (2 : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ ((n + 1) / 2)) := by
  let i0 : Fin n := ⟨0, hn⟩
  set m := (n + 1) / 2 with hm_def
  have hm : 1 ≤ m := by omega
  -- Majority rule on period t (last period of history a : Hist n (t+1))
  let maj : Hist n (t + 1) → Act :=
    fun a => decide (n / 2 < (Finset.univ.filter fun j : Fin n => a (Fin.last t) j = true).card)
  -- Optimality of the Bayesian sign rule against `maj`:
  have hopt : errProbH μ n hn tie (t + 2) ≤
      (∑ a : Hist n (t + 1), if maj a = false then
          ∏ j : Fin n, setProb μ.pH (consSet μ n tie (t + 1) a j) else 0) +
      (∑ a : Hist n (t + 1), if maj a = true then
          ∏ j : Fin n, setProb μ.pL (consSet μ n tie (t + 1) a j) else 0) := by
    dsimp [errProbH]
    calc ∑ a : Hist n (t + 1),
          setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t + 2) =>
            sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
            llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0) *
          ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie (t + 1) a j)
        ≤ ∑ a : Hist n (t + 1),
            ((if maj a = false then
                setProb μ.pH (consSet μ n tie (t + 1) a i0) *
                ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie (t + 1) a j)
              else 0) +
             (if maj a = true then
                setProb μ.pL (consSet μ n tie (t + 1) a i0) *
                ∏ j ∈ Finset.univ.erase i0, setProb μ.pL (consSet μ n tie (t + 1) a j)
              else 0)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hm_a : maj a = false
          · simp only [hm_a, ↓reduceIte, Bool.false_eq_true, add_zero]
            refine mul_le_mul_of_nonneg_right ?_
              (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _)
            have hsub : (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0) ⊆
                Finset.univ.filter fun sh : SigHist S (t + 2) =>
                sigPrev sh ∈ consSet μ n tie (t + 1) a i0 := by
              intro sh hsh
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢; exact hsh.1
            calc setProb μ.pH _
                ≤ setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                    sigPrev sh ∈ consSet μ n tie (t + 1) a i0) :=
                  setProb_mono (fun s => (μ.pH_pos s).le) hsub
              _ = setProb μ.pH (consSet μ n tie (t + 1) a i0) := by
                  unfold setProb
                  let e : SigHist S (t + 2) ≃ SigHist S (t + 1) × S :=
                    { toFun := fun sh => (sigPrev sh, sh (Fin.last (t + 1)))
                      invFun := fun p => Fin.snoc p.1 p.2
                      left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
                      right_inv := fun p => by ext <;> simp [sigPrev] }
                  rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 2) =>
                        sigPrev sh ∈ consSet μ n tie (t + 1) a i0), seqProb μ.pH sh =
                      ∑ sh, if sigPrev sh ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pH sh else 0 by
                    simp [Finset.sum_filter]]
                  rw [← Equiv.sum_comp e.symm]
                  simp_rw [Fintype.sum_prod_type]
                  have ht : ∀ (sh0 : SigHist S (t + 1)) (s : S),
                      (if sigPrev (e.symm (sh0, s)) ∈ consSet μ n tie (t + 1) a i0 then
                        seqProb μ.pH (e.symm (sh0, s)) else 0) =
                      (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pH sh0 * μ.pH s else 0) := by
                    intro sh0 s
                    by_cases h0 : sh0 ∈ consSet μ n tie (t + 1) a i0
                    · simp [e, sigPrev, h0, seqProb_snoc]
                    · simp [e, sigPrev, h0]
                  simp_rw [ht]
                  calc ∑ sh0 : SigHist S (t + 1), ∑ s : S,
                          (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pH sh0 * μ.pH s else 0)
                      = ∑ sh0 : SigHist S (t + 1), (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pH sh0 else 0) := by
                        refine Finset.sum_congr rfl fun sh0 _ => ?_
                        by_cases h0 : sh0 ∈ consSet μ n tie (t + 1) a i0
                        · simp [h0, ← Finset.mul_sum, μ.sum_pH]
                        · simp [h0]
                    _ = ∑ sh0 ∈ consSet μ n tie (t + 1) a i0, seqProb μ.pH sh0 := by simp [Finset.sum_filter]
          · have hm_t : maj a = true := Bool.eq_true_of_not_eq_false hm_a
            simp only [hm_t, ↓reduceIte, Bool.true_eq_false, zero_add]
            -- On `llrSum sh + socialLLR < 0`, we have `pH(sh) * P_H(others) ≤ pL(sh) * P_L(others)`!
            by_cases hne : ∀ k : Fin n, (consSet μ n tie (t + 1) a k).Nonempty
            · have hh_pos : ∀ k, 0 < setProb μ.pH (consSet μ n tie (t + 1) a k) :=
                fun k => setProb_pos_of_nonempty μ.pH_pos (hne k)
              have hl_pos : ∀ k, 0 < setProb μ.pL (consSet μ n tie (t + 1) a k) :=
                fun k => setProb_pos_of_nonempty μ.pL_pos (hne k)
              have hratio : ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie (t + 1) a j) =
                  Real.exp (socialLLR μ n tie (t + 1) a i0) *
                  ∏ j ∈ Finset.univ.erase i0, setProb μ.pL (consSet μ n tie (t + 1) a j) := by
                unfold socialLLR
                rw [Real.exp_sum, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [Real.exp_log (div_pos (hh_pos j) (hl_pos j)), div_mul_cancel₀ _ (hl_pos j).ne']
              rw [hratio, ← mul_assoc, mul_comm _ (Real.exp _), mul_assoc]
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_
                (Finset.prod_nonneg fun j _ => (hl_pos j).le)
              rw [show Real.exp (socialLLR μ n tie (t + 1) a i0) * setProb μ.pH _ =
                ∑ sh ∈ _, Real.exp (socialLLR μ n tie (t + 1) a i0) * seqProb μ.pH sh from
                Finset.mul_sum _ _ _]
              calc ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 2) =>
                      sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                      llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0),
                    Real.exp (socialLLR μ n tie (t + 1) a i0) * seqProb μ.pH sh
                  ≤ ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 2) =>
                      sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                      llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0),
                    seqProb μ.pL sh := by
                      refine Finset.sum_le_sum fun sh hsh => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh
                      have hrel : seqProb μ.pH sh = Real.exp (llrSum μ sh) * seqProb μ.pL sh := by
                        unfold seqProb llrSum
                        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
                        refine Finset.prod_congr rfl fun τ _ => ?_
                        unfold llr
                        rw [Real.exp_log (div_pos (μ.pH_pos _) (μ.pL_pos _)),
                          div_mul_cancel₀ _ (μ.pL_pos _).ne']
                      rw [hrel, ← mul_assoc, ← Real.exp_add]
                      have : Real.exp (socialLLR μ n tie (t + 1) a i0 + llrSum μ sh) ≤ 1 :=
                        Real.exp_le_one_iff.2 (by linarith [hsh.2])
                      nlinarith [seqProb_pos μ.pL_pos sh]
                _ ≤ setProb μ.pL (consSet μ n tie (t + 1) a i0) := by
                      have hsub : (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                          sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                          llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0) ⊆
                          Finset.univ.filter fun sh : SigHist S (t + 2) =>
                          sigPrev sh ∈ consSet μ n tie (t + 1) a i0 := by
                        intro sh hsh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢
                        exact hsh.1
                      calc setProb μ.pL _
                          ≤ setProb μ.pL (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                              sigPrev sh ∈ consSet μ n tie (t + 1) a i0) :=
                            setProb_mono (fun s => (μ.pL_pos s).le) hsub
                        _ = setProb μ.pL (consSet μ n tie (t + 1) a i0) := by
                            unfold setProb
                            let e : SigHist S (t + 2) ≃ SigHist S (t + 1) × S :=
                              { toFun := fun sh => (sigPrev sh, sh (Fin.last (t + 1)))
                                invFun := fun p => Fin.snoc p.1 p.2
                                left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
                                right_inv := fun p => by ext <;> simp [sigPrev] }
                            rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 2) =>
                                  sigPrev sh ∈ consSet μ n tie (t + 1) a i0), seqProb μ.pL sh =
                                ∑ sh, if sigPrev sh ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pL sh else 0 by
                              simp [Finset.sum_filter]]
                            rw [← Equiv.sum_comp e.symm]
                            simp_rw [Fintype.sum_prod_type]
                            have ht : ∀ (sh0 : SigHist S (t + 1)) (s : S),
                                (if sigPrev (e.symm (sh0, s)) ∈ consSet μ n tie (t + 1) a i0 then
                                  seqProb μ.pL (e.symm (sh0, s)) else 0) =
                                (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pL sh0 * μ.pL s else 0) := by
                              intro sh0 s
                              by_cases h0 : sh0 ∈ consSet μ n tie (t + 1) a i0
                              · simp [e, sigPrev, h0, seqProb_snoc]
                              · simp [e, sigPrev, h0]
                            simp_rw [ht]
                            calc ∑ sh0 : SigHist S (t + 1), ∑ s : S,
                                    (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pL sh0 * μ.pL s else 0)
                                = ∑ sh0 : SigHist S (t + 1), (if sh0 ∈ consSet μ n tie (t + 1) a i0 then seqProb μ.pL sh0 else 0) := by
                                  refine Finset.sum_congr rfl fun sh0 _ => ?_
                                  by_cases h0 : sh0 ∈ consSet μ n tie (t + 1) a i0
                                  · simp [h0, ← Finset.mul_sum, μ.sum_pL]
                                  · simp [h0]
                              _ = ∑ sh0 ∈ consSet μ n tie (t + 1) a i0, seqProb μ.pL sh0 := by simp [Finset.sum_filter]
            · push Not at hne
              obtain ⟨k, hk⟩ := hne
              have hlhs : setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                    sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                    llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0) *
                  ∏ j ∈ Finset.univ.erase i0, setProb μ.pH (consSet μ n tie (t + 1) a j) = 0 := by
                by_cases hk0 : k = i0
                · subst hk0
                  have : (Finset.univ.filter fun sh : SigHist S (t + 2) =>
                      sigPrev sh ∈ consSet μ n tie (t + 1) a i0 ∧
                      llrSum μ sh + socialLLR μ n tie (t + 1) a i0 < 0) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro sh hsh
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hsh
                    exact absurd hsh.1 (Finset.notMem_empty _)
                  rw [this, setProb]; simp
                · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk0, Finset.mem_univ k⟩)
                    (by simp [hk, setProb]), mul_zero]
              rw [hlhs]
              exact mul_nonneg (setProb_nonneg (fun s => (μ.pL_pos s).le) _)
                (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pL_pos s).le) _)
      _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases h : maj a = false
            · simp only [h, ↓reduceIte]; exact Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)
            · simp [h]
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases h : maj a = true
            · simp only [h, ↓reduceIte]; exact Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)
            · simp [h]
  -- Helper: split `Hist n (t + 1)` into `(histPrev a, a (Fin.last t))`
  let eHist : Hist n (t + 1) ≃ Hist n t × (Fin n → Act) :=
    { toFun := fun a => (histPrev a, a (Fin.last t))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun a => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [histPrev]
      right_inv := fun p => by ext <;> simp [histPrev] }
  have hcons_eq_wrong : ∀ (a0 : Hist n t) (b : Fin n → Act) (i : Fin n),
      consSet μ n tie (t + 1) (eHist.symm (a0, b)) i = wrongSet μ n tie t a0 i (b i) := by
    intro a0 b i
    ext sh
    simp [consSet, wrongSet, socialLLR, eHist, histPrev]
  -- Union bound over sets J of size m for both H and L
  have hmajH : (∑ a : Hist n (t + 1), if maj a = false then
        ∏ j : Fin n, setProb μ.pH (consSet μ n tie (t + 1) a j) else 0) ≤
      (2 : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) := by
    let sets := (Finset.univ : Finset (Fin n)).powersetCard m
    have hcard : (sets.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have : sets.card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
        Finset.card_le_card fun J hJ => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hJ).1
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc ∑ a : Hist n (t + 1), (if maj a = false then
            ∏ j : Fin n, setProb μ.pH (consSet μ n tie (t + 1) a j) else 0)
        ≤ ∑ J ∈ sets, probAllWrongH μ n tie t J := by
          rw [← Equiv.sum_comp eHist.symm]
          simp_rw [Fintype.sum_prod_type]
          unfold probAllWrongH
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun a0 _ => ?_
          -- Sum over `b : Fin n → Act` with majority false is bounded by sum over `J ∈ sets`
          have hsub_sum :
              ∑ b : Fin n → Act,
                (if maj (eHist.symm (a0, b)) = false then
                  ∏ j : Fin n, setProb μ.pH (consSet μ n tie (t + 1) (eHist.symm (a0, b)) j) else 0) ≤
              ∑ J ∈ sets,
                ∑ b : Fin n → Act,
                  (if ∀ i ∈ J, b i = false then
                    ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hm_b : maj (eHist.symm (a0, b)) = false
            · simp only [hm_b, ↓reduceIte]
              have hcons_prod : ∏ j : Fin n, setProb μ.pH (consSet μ n tie (t + 1) (eHist.symm (a0, b)) j) =
                  ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) :=
                Finset.prod_congr rfl fun j _ => by rw [hcons_eq_wrong]
              rw [hcons_prod]
              let W := Finset.univ.filter fun j : Fin n => b j = false
              have hW_card : m ≤ W.card := by
                have hlast : eHist.symm (a0, b) (Fin.last t) = b := by simp [eHist]
                simp only [maj, hlast, decide_eq_false_iff_not, not_lt] at hm_b
                have hcomp : W = (Finset.univ.filter fun j : Fin n => b j = true)ᶜ := by
                  ext j; simp [W]
                rw [hcomp, Finset.card_compl, Fintype.card_fin]; omega
              obtain ⟨J, hJW, hJc⟩ := Finset.exists_subset_card_eq hW_card
              have hJmem : J ∈ sets := Finset.mem_powersetCard.2 ⟨Finset.subset_univ J, hJc⟩
              have hJall : ∀ i ∈ J, b i = false := fun i hi =>
                (Finset.mem_filter.1 (hJW hi)).2
              have hterm_eq : (if ∀ i ∈ J, b i = false then
                    ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) =
                  ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) := if_pos hJall
              calc ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j))
                  = (if ∀ i ∈ J, b i = false then
                      ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) := hterm_eq.symm
                _ ≤ ∑ J' ∈ sets, (if ∀ i ∈ J', b i = false then
                      ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) :=
                    Finset.single_le_sum
                      (f := fun J' => if ∀ i ∈ J', b i = false then
                        ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0)
                      (fun J' _ => by
                        by_cases hh : ∀ i ∈ J', b i = false
                        · rw [if_pos hh]
                          exact Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _
                        · rw [if_neg hh]) hJmem
            · simp only [hm_b, ↓reduceIte]
              exact Finset.sum_nonneg fun J' _ => by
                split_ifs
                · exact Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _
                · exact le_rfl
          refine hsub_sum.trans (Finset.sum_le_sum fun J _ => ?_)
          -- Marginalize over `b j` for `j ∈ Jᶜ`
          have hmarg : ∀ j : Fin n,
              setProb μ.pH (wrongSet μ n tie t a0 j false) +
              setProb μ.pH (wrongSet μ n tie t a0 j true) =
              setProb μ.pH (consSet μ n tie t a0 j) := by
            intro j
            unfold setProb
            have hdisj : Disjoint (wrongSet μ n tie t a0 j false) (wrongSet μ n tie t a0 j true) := by
              rw [Finset.disjoint_left]; intro sh h1 h2
              simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rw [h1.2] at h2; cases h2.2
            rw [← Finset.sum_union hdisj]
            have hunion : wrongSet μ n tie t a0 j false ∪ wrongSet μ n tie t a0 j true =
                Finset.univ.filter fun sh : SigHist S (t + 1) => sigPrev sh ∈ consSet μ n tie t a0 j := by
              ext sh; simp only [Finset.mem_union, wrongSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
              · intro h1; cases actRule tie (llrSum μ sh + socialLLR μ n tie t a0 j)
                · exact Or.inl ⟨h1, rfl⟩
                · exact Or.inr ⟨h1, rfl⟩
            rw [hunion]
            let e : SigHist S (t + 1) ≃ SigHist S t × S :=
              { toFun := fun sh => (sigPrev sh, sh (Fin.last t))
                invFun := fun p => Fin.snoc p.1 p.2
                left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
                right_inv := fun p => by ext <;> simp [sigPrev] }
            rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 1) =>
                  sigPrev sh ∈ consSet μ n tie t a0 j), seqProb μ.pH sh =
                ∑ sh, if sigPrev sh ∈ consSet μ n tie t a0 j then seqProb μ.pH sh else 0 by
              simp [Finset.sum_filter]]
            rw [← Equiv.sum_comp e.symm]
            simp_rw [Fintype.sum_prod_type]
            have ht : ∀ (sh0 : SigHist S t) (s : S),
                (if sigPrev (e.symm (sh0, s)) ∈ consSet μ n tie t a0 j then
                  seqProb μ.pH (e.symm (sh0, s)) else 0) =
                (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pH sh0 * μ.pH s else 0) := by
              intro sh0 s
              by_cases h0 : sh0 ∈ consSet μ n tie t a0 j
              · simp [e, sigPrev, h0, seqProb_snoc]
              · simp [e, sigPrev, h0]
            simp_rw [ht]
            calc ∑ sh0 : SigHist S t, ∑ s : S,
                    (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pH sh0 * μ.pH s else 0)
                = ∑ sh0 : SigHist S t, (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pH sh0 else 0) := by
                  refine Finset.sum_congr rfl fun sh0 _ => ?_
                  by_cases h0 : sh0 ∈ consSet μ n tie t a0 j
                  · simp [h0, ← Finset.mul_sum, μ.sum_pH]
                  · simp [h0]
              _ = ∑ sh0 ∈ consSet μ n tie t a0 j, seqProb μ.pH sh0 := by simp [Finset.sum_filter]
          have hfact :
              ∑ b : Fin n → Act,
                (if ∀ i ∈ J, b i = false then
                  ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) =
              (∏ i ∈ J, setProb μ.pH (wrongSet μ n tie t a0 i false)) *
              (∏ j ∈ Jᶜ, setProb μ.pH (consSet μ n tie t a0 j)) := by
            let g : Fin n → Act → ℝ := fun j bj =>
              if j ∈ J then (if bj = false then setProb μ.pH (wrongSet μ n tie t a0 j false) else 0)
              else setProb μ.pH (wrongSet μ n tie t a0 j bj)
            have h1 : ∀ b : Fin n → Act,
                (if ∀ i ∈ J, b i = false then
                  ∏ j : Fin n, setProb μ.pH (wrongSet μ n tie t a0 j (b j)) else 0) =
                ∏ j : Fin n, g j (b j) := by
              intro b
              by_cases h : ∀ i ∈ J, b i = false
              · rw [if_pos h]
                refine Finset.prod_congr rfl fun j _ => ?_
                dsimp [g]
                by_cases hj : j ∈ J
                · simp [hj, h j hj]
                · simp [hj]
              · rw [if_neg h]
                push Not at h
                obtain ⟨i, hiJ, hbi⟩ := h
                symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiJ, hbi])
            simp_rw [h1]
            rw [← Fintype.prod_sum g]
            rw [← Finset.prod_mul_prod_compl J]
            congr 1
            · refine Finset.prod_congr rfl fun i hi => ?_
              simp [g, hi]
            · refine Finset.prod_congr rfl fun j hj => ?_
              have hnj : j ∉ J := Finset.mem_compl.1 hj
              simp only [g, hnj, ↓reduceIte, Fintype.sum_bool, add_comm]
              exact hmarg j
          exact hfact.le
      _ ≤ ∑ _J ∈ sets, Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) :=
          Finset.sum_le_sum fun J hJ => by
            have hc := (Finset.mem_powersetCard.1 hJ).2
            simpa [hc] using step1_all_wrong_H μ n tie t J (by omega)
      _ = (sets.card : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hmajL : (∑ a : Hist n (t + 1), if maj a = true then
        ∏ j : Fin n, setProb μ.pL (consSet μ n tie (t + 1) a j) else 0) ≤
      (2 : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) := by
    let sets := (Finset.univ : Finset (Fin n)).powersetCard m
    have hcard : (sets.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have : sets.card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
        Finset.card_le_card fun J hJ => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hJ).1
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc ∑ a : Hist n (t + 1), (if maj a = true then
            ∏ j : Fin n, setProb μ.pL (consSet μ n tie (t + 1) a j) else 0)
        ≤ ∑ J ∈ sets, probAllWrongL μ n tie t J := by
          rw [← Equiv.sum_comp eHist.symm]
          simp_rw [Fintype.sum_prod_type]
          unfold probAllWrongL
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun a0 _ => ?_
          have hsub_sum :
              ∑ b : Fin n → Act,
                (if maj (eHist.symm (a0, b)) = true then
                  ∏ j : Fin n, setProb μ.pL (consSet μ n tie (t + 1) (eHist.symm (a0, b)) j) else 0) ≤
              ∑ J ∈ sets,
                ∑ b : Fin n → Act,
                  (if ∀ i ∈ J, b i = true then
                    ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hm_b : maj (eHist.symm (a0, b)) = true
            · simp only [hm_b, ↓reduceIte]
              have hcons_prod : ∏ j : Fin n, setProb μ.pL (consSet μ n tie (t + 1) (eHist.symm (a0, b)) j) =
                  ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) :=
                Finset.prod_congr rfl fun j _ => by rw [hcons_eq_wrong]
              rw [hcons_prod]
              let W := Finset.univ.filter fun j : Fin n => b j = true
              have hW_card : m ≤ W.card := by
                have hlast : eHist.symm (a0, b) (Fin.last t) = b := by simp [eHist]
                simp only [maj, hlast, decide_eq_true_eq] at hm_b
                dsimp [W]
                have hle : m ≤ n / 2 + 1 := by omega
                omega
              obtain ⟨J, hJW, hJc⟩ := Finset.exists_subset_card_eq hW_card
              have hJmem : J ∈ sets := Finset.mem_powersetCard.2 ⟨Finset.subset_univ J, hJc⟩
              have hJall : ∀ i ∈ J, b i = true := fun i hi =>
                (Finset.mem_filter.1 (hJW hi)).2
              have hterm_eq : (if ∀ i ∈ J, b i = true then
                    ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) =
                  ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) := if_pos hJall
              calc ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j))
                  = (if ∀ i ∈ J, b i = true then
                      ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) := hterm_eq.symm
                _ ≤ ∑ J' ∈ sets, (if ∀ i ∈ J', b i = true then
                      ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) :=
                    Finset.single_le_sum
                      (f := fun J' => if ∀ i ∈ J', b i = true then
                        ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0)
                      (fun J' _ => by
                        by_cases hh : ∀ i ∈ J', b i = true
                        · rw [if_pos hh]
                          exact Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pL_pos s).le) _
                        · rw [if_neg hh]) hJmem
            · simp only [hm_b, ↓reduceIte]
              exact Finset.sum_nonneg fun J' _ => by
                split_ifs
                · exact Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pL_pos s).le) _
                · exact le_rfl
          refine hsub_sum.trans (Finset.sum_le_sum fun J _ => ?_)
          have hmarg : ∀ j : Fin n,
              setProb μ.pL (wrongSet μ n tie t a0 j false) +
              setProb μ.pL (wrongSet μ n tie t a0 j true) =
              setProb μ.pL (consSet μ n tie t a0 j) := by
            intro j
            unfold setProb
            have hdisj : Disjoint (wrongSet μ n tie t a0 j false) (wrongSet μ n tie t a0 j true) := by
              rw [Finset.disjoint_left]; intro sh h1 h2
              simp only [wrongSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rw [h1.2] at h2; cases h2.2
            rw [← Finset.sum_union hdisj]
            have hunion : wrongSet μ n tie t a0 j false ∪ wrongSet μ n tie t a0 j true =
                Finset.univ.filter fun sh : SigHist S (t + 1) => sigPrev sh ∈ consSet μ n tie t a0 j := by
              ext sh; simp only [Finset.mem_union, wrongSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
              · intro h1; cases actRule tie (llrSum μ sh + socialLLR μ n tie t a0 j)
                · exact Or.inl ⟨h1, rfl⟩
                · exact Or.inr ⟨h1, rfl⟩
            rw [hunion]
            let e : SigHist S (t + 1) ≃ SigHist S t × S :=
              { toFun := fun sh => (sigPrev sh, sh (Fin.last t))
                invFun := fun p => Fin.snoc p.1 p.2
                left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
                right_inv := fun p => by ext <;> simp [sigPrev] }
            rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 1) =>
                  sigPrev sh ∈ consSet μ n tie t a0 j), seqProb μ.pL sh =
                ∑ sh, if sigPrev sh ∈ consSet μ n tie t a0 j then seqProb μ.pL sh else 0 by
              simp [Finset.sum_filter]]
            rw [← Equiv.sum_comp e.symm]
            simp_rw [Fintype.sum_prod_type]
            have ht : ∀ (sh0 : SigHist S t) (s : S),
                (if sigPrev (e.symm (sh0, s)) ∈ consSet μ n tie t a0 j then
                  seqProb μ.pL (e.symm (sh0, s)) else 0) =
                (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pL sh0 * μ.pL s else 0) := by
              intro sh0 s
              by_cases h0 : sh0 ∈ consSet μ n tie t a0 j
              · simp [e, sigPrev, h0, seqProb_snoc]
              · simp [e, sigPrev, h0]
            simp_rw [ht]
            calc ∑ sh0 : SigHist S t, ∑ s : S,
                    (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pL sh0 * μ.pL s else 0)
                = ∑ sh0 : SigHist S t, (if sh0 ∈ consSet μ n tie t a0 j then seqProb μ.pL sh0 else 0) := by
                  refine Finset.sum_congr rfl fun sh0 _ => ?_
                  by_cases h0 : sh0 ∈ consSet μ n tie t a0 j
                  · simp [h0, ← Finset.mul_sum, μ.sum_pL]
                  · simp [h0]
              _ = ∑ sh0 ∈ consSet μ n tie t a0 j, seqProb μ.pL sh0 := by simp [Finset.sum_filter]
          have hfact :
              ∑ b : Fin n → Act,
                (if ∀ i ∈ J, b i = true then
                  ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) =
              (∏ i ∈ J, setProb μ.pL (wrongSet μ n tie t a0 i true)) *
              (∏ j ∈ Jᶜ, setProb μ.pL (consSet μ n tie t a0 j)) := by
            let g : Fin n → Act → ℝ := fun j bj =>
              if j ∈ J then (if bj = true then setProb μ.pL (wrongSet μ n tie t a0 j true) else 0)
              else setProb μ.pL (wrongSet μ n tie t a0 j bj)
            have h1 : ∀ b : Fin n → Act,
                (if ∀ i ∈ J, b i = true then
                  ∏ j : Fin n, setProb μ.pL (wrongSet μ n tie t a0 j (b j)) else 0) =
                ∏ j : Fin n, g j (b j) := by
              intro b
              by_cases h : ∀ i ∈ J, b i = true
              · rw [if_pos h]
                refine Finset.prod_congr rfl fun j _ => ?_
                dsimp [g]
                by_cases hj : j ∈ J
                · simp [hj, h j hj]
                · simp [hj]
              · rw [if_neg h]
                push Not at h
                obtain ⟨i, hiJ, hbi⟩ := h
                symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiJ, hbi])
            simp_rw [h1]
            rw [← Fintype.prod_sum g]
            rw [← Finset.prod_mul_prod_compl J]
            congr 1
            · refine Finset.prod_congr rfl fun i hi => ?_
              simp [g, hi]
            · refine Finset.prod_congr rfl fun j hj => ?_
              have hnj : j ∉ J := Finset.mem_compl.1 hj
              simp only [g, hnj, ↓reduceIte, Fintype.sum_bool, add_comm]
              exact hmarg j
          exact hfact.le
      _ ≤ ∑ _J ∈ sets, Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) :=
          Finset.sum_le_sum fun J hJ => by
            have hc := (Finset.mem_powersetCard.1 hJ).2
            simpa [hc] using step1_all_wrong_L μ n tie t J (by omega)
      _ = (sets.card : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ) * uVal μ m) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  linarith [hopt, hmajH, hmajL]

lemma errProbH_nonneg (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) :
    0 ≤ errProbH μ n hn tie t := by
  cases t with
  | zero => exact le_rfl
  | succ t' =>
      dsimp [errProbH]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (setProb_nonneg (fun s => (μ.pH_pos s).le) _)
          (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _)

/-! ## Part 5: Step 3 (`r_n ≤ u_n` by change of measure) and `step2_lower_bound` -/

/-- Generic finite-alphabet geometric-series Chernoff lower bound with offset `b ≤ 0`
    and fallback negative-drift function `g`: if `f(s0) < 0`, `g(s0) < 0`, and
    `E_p[e^{α f}] < 1` for some `α > 0`, then with probability ≥ `δ > 0` uniformly in `t`,
    at every step `τ` either the `g`-walk is `< 0` or the `f`-walk is `< b`. -/
lemma finite_walk_stay_below (p : S → ℝ) (hp_pos : ∀ s, 0 < p s) (hp_sum : ∑ s, p s = 1)
    (f g : S → ℝ) (b : ℝ) (hb : b ≤ 0) (hs0 : ∃ s0, f s0 < 0 ∧ g s0 < 0)
    (hmgf : ∃ α : ℝ, 0 < α ∧ ∑ s, Real.exp (α * f s) * p s < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ,
      δ ≤ setProb p (Finset.univ.filter fun sh : SigHist S t =>
        ∀ τ : Fin t,
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (sh σ) < 0) ∨
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), f (sh σ) < b)) := by
  obtain ⟨s0, hs0_neg, hs0_g_neg⟩ := hs0
  obtain ⟨α, hα_pos, hρ_lt⟩ := hmgf
  set ρ : ℝ := ∑ s, Real.exp (α * f s) * p s with hρ_def
  have hρ_pos : 0 < ρ := by
    have : Nonempty S := ⟨s0⟩
    exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _) (hp_pos s)) Finset.univ_nonempty
  set β : ℝ := Real.exp (α * f s0) with hβ_def
  have hβ_lt : β < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hα_pos hs0_neg)
  have hβ_pos : 0 < β := Real.exp_pos _
  set K0 : ℝ := Real.exp (-α * b) * (ρ / (1 - ρ)) with hK0_def
  have hK0_pos : 0 < K0 := mul_pos (Real.exp_pos _) (div_pos hρ_pos (by linarith))
  have htend : Tendsto (fun M : ℕ => β ^ M * K0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt).mul_const K0
  obtain ⟨M, hM_small⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hp0_pos : 0 < p s0 := hp_pos s0
  refine ⟨(p s0) ^ M / 2, by positivity, fun t => ?_⟩
  by_cases htM : t ≤ M
  · let csh : SigHist S t := fun _ => s0
    have hcsh_mem : csh ∈ Finset.univ.filter fun sh : SigHist S t =>
        ∀ τ : Fin t,
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (sh σ) < 0) ∨
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), f (sh σ) < b) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro τ
      left
      have hcard : 1 ≤ (Finset.univ.filter fun σ : Fin t => σ ≤ τ).card :=
        Nat.succ_le_of_lt (Finset.card_pos.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
      have hsum : ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (csh σ) =
          ((Finset.univ.filter fun σ : Fin t => σ ≤ τ).card : ℝ) * g s0 := by
        simp [csh, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hc1 : (1 : ℝ) ≤ ((Finset.univ.filter fun σ : Fin t => σ ≤ τ).card : ℝ) := by
        exact_mod_cast hcard
      nlinarith [hs0_g_neg]
    have hprob_csh : seqProb p csh = (p s0) ^ t := by unfold seqProb; simp [csh]
    have hpow_le : (p s0) ^ M ≤ (p s0) ^ t := by
      have hp0_le : p s0 ≤ 1 := by
        have := Finset.single_le_sum (fun s _ => (hp_pos s).le) (Finset.mem_univ s0)
        linarith
      exact pow_le_pow_of_le_one (hp_pos s0).le hp0_le htM
    calc (p s0) ^ M / 2 ≤ (p s0) ^ M := by linarith [pow_pos (hp_pos s0) M]
      _ ≤ (p s0) ^ t := hpow_le
      _ = seqProb p csh := hprob_csh.symm
      _ ≤ setProb p _ := Finset.single_le_sum (fun sh _ => seqProb_nonneg (fun s => (hp_pos s).le) sh) hcsh_mem
  · push Not at htM
    set k := t - M with hk_def
    have ht_eq : M + k = t := by omega
    let prep : SigHist S k → SigHist S t := fun tail τ =>
      if h : τ.val < M then s0 else tail ⟨τ.val - M, by omega⟩
    have hprep_inj : Function.Injective prep := by
      intro x y hxy
      funext σ
      have := congrFun hxy ⟨M + σ.val, by omega⟩
      dsimp [prep] at this
      have hnot : ¬ (M + σ.val < M) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at this
      exact this
    have hprep_prob : ∀ tail : SigHist S k, seqProb p (prep tail) = (p s0) ^ M * seqProb p tail := by
      intro tail
      unfold seqProb
      let e : Fin t ≃ Fin M ⊕ Fin k :=
        { toFun := fun τ => if h : τ.val < M then Sum.inl ⟨τ.val, h⟩ else Sum.inr ⟨τ.val - M, by omega⟩
          invFun := fun x => match x with
            | Sum.inl i => ⟨i.val, by omega⟩
            | Sum.inr j => ⟨M + j.val, by omega⟩
          left_inv := fun τ => by
            by_cases h : τ.val < M
            · ext; dsimp; simp [h]
            · ext; dsimp; simp [h]; omega
          right_inv := fun x => by
            cases x with
            | inl i => dsimp; simp [i.isLt]
            | inr j => dsimp; simp [show ¬ (M + j.val < M) by omega] }
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
      congr 1
      · simp [e, prep]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [e, prep, show ¬ (M + j.val < M) by omega]
    let goodTail : Finset (SigHist S k) := Finset.univ.filter fun tail =>
      ∀ j : Fin k, (M : ℝ) * f s0 + ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ) < b
    have hgood_img : ∀ tail ∈ goodTail, prep tail ∈ Finset.univ.filter (fun sh : SigHist S t =>
        ∀ τ : Fin t,
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (sh σ) < 0) ∨
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), f (sh σ) < b)) := by
      intro tail htail
      simp only [goodTail, Finset.mem_filter, Finset.mem_univ, true_and] at htail ⊢
      intro τ
      by_cases hτ : τ.val < M
      · left
        have hsum_eq : ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (prep tail σ) =
            ((Finset.univ.filter fun σ : Fin t => σ ≤ τ).card : ℝ) * g s0 := by
          calc ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g (prep tail σ)
              = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), g s0 :=
                Finset.sum_congr rfl fun σ hσ => by
                  have : σ.val < M := lt_of_le_of_lt (Fin.le_def.1 (Finset.mem_filter.1 hσ).2) hτ
                  simp [prep, this]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard : 1 ≤ (Finset.univ.filter fun σ : Fin t => σ ≤ τ).card :=
          Nat.succ_le_of_lt (Finset.card_pos.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
        have hc1 : (1 : ℝ) ≤ ((Finset.univ.filter fun σ : Fin t => σ ≤ τ).card : ℝ) := by
          exact_mod_cast hcard
        nlinarith [hs0_g_neg]
      · right
        let j : Fin k := ⟨τ.val - M, by omega⟩
        let s1 := Finset.univ.filter fun σ : Fin t => σ.val < M
        let s2 := Finset.univ.filter fun σ : Fin t => M ≤ σ.val ∧ σ ≤ τ
        have hdisj : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]; intro σ h1 h2
          simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hunion : Finset.univ.filter (fun σ : Fin t => σ ≤ τ) = s1 ∪ s2 := by
          ext σ; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hle; by_cases hlt : σ.val < M
            · exact Or.inl hlt
            · exact Or.inr ⟨not_lt.1 hlt, hle⟩
          · rintro (hlt | ⟨_, hle⟩)
            · exact Fin.le_def.2 (le_trans (le_of_lt hlt) (not_lt.1 hτ))
            · exact hle
        rw [hunion, Finset.sum_union hdisj]
        have hsum1 : ∑ σ ∈ s1, f (prep tail σ) = (M : ℝ) * f s0 := by
          have hc : s1.card = M := by
            have heq : s1.card = (Finset.univ : Finset (Fin M)).card := by
              refine Finset.card_bij (fun σ hσ => ⟨σ.val, (Finset.mem_filter.1 hσ).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro x _ y _ h; ext; exact congrArg (fun z : Fin M => z.val) h
              · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
            simpa using heq
          have : ∑ σ ∈ s1, f (prep tail σ) = ∑ _σ ∈ s1, f s0 :=
            Finset.sum_congr rfl fun σ hσ => by simp [prep, (Finset.mem_filter.1 hσ).2]
          rw [this, Finset.sum_const, hc, nsmul_eq_mul]
        have hsum2 : ∑ σ ∈ s2, f (prep tail σ) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ) := by
          refine Finset.sum_bij (fun σ hσ => ⟨σ.val - M, by
            have := (Finset.mem_filter.1 hσ).2; omega⟩) ?_ ?_ ?_ ?_
          · intro σ hσ
            have ⟨h1, h2⟩ := (Finset.mem_filter.1 hσ).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              change σ.val - M ≤ τ.val - M; omega⟩
          · intro x hx y hy hxy
            have h1 := (Finset.mem_filter.1 hx).2.1
            have h2 := (Finset.mem_filter.1 hy).2.1
            have hv : x.val - M = y.val - M := congrArg Fin.val hxy
            ext; omega
          · intro r hr
            have hle : r.val ≤ τ.val - M := (Finset.mem_filter.1 hr).2
            refine ⟨⟨M + r.val, by omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by dsimp; omega, by change M + r.val ≤ τ.val; omega⟩⟩, ?_⟩
            ext; simp
          · intro σ hσ
            have h1 := (Finset.mem_filter.1 hσ).2.1
            simp [prep, show ¬ (σ.val < M) by omega]
        rw [hsum1, hsum2]
        exact htail j
    have hgood_prob : (1 : ℝ) / 2 ≤ setProb p goodTail := by
      have hbad_le : setProb p goodTailᶜ ≤ ∑ j : Fin k, Real.exp (-α * b) * β ^ M * ρ ^ (j.val + 1) := by
        calc setProb p goodTailᶜ
            ≤ ∑ j : Fin k, setProb p (Finset.univ.filter fun tail : SigHist S k =>
                b ≤ (M : ℝ) * f s0 + ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) := by
              unfold setProb
              have hsub : goodTailᶜ ⊆ Finset.univ.biUnion (fun j : Fin k =>
                  Finset.univ.filter fun tail : SigHist S k =>
                    b ≤ (M : ℝ) * f s0 + ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) := by
                intro tail htail
                simp only [Finset.mem_compl, goodTail, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_forall, not_lt] at htail
                obtain ⟨j, hj⟩ := htail
                exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
              have hbi : ∀ (I : Finset (Fin k)) (g' : Fin k → Finset (SigHist S k)),
                  ∑ x ∈ I.biUnion g', seqProb p x ≤ ∑ j ∈ I, ∑ x ∈ g' j, seqProb p x := by
                intro I g'
                induction I using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                    rw [Finset.biUnion_insert, Finset.sum_insert ha]
                    have hun : ∑ x ∈ g' a ∪ s.biUnion g', seqProb p x ≤
                        ∑ x ∈ g' a, seqProb p x + ∑ x ∈ s.biUnion g', seqProb p x := by
                      have h := Finset.sum_union_inter (s₁ := g' a) (s₂ := s.biUnion g') (f := seqProb p)
                      have hnn : 0 ≤ ∑ x ∈ g' a ∩ s.biUnion g', seqProb p x :=
                        Finset.sum_nonneg fun x _ => seqProb_nonneg (fun s => (hp_pos s).le) x
                      linarith
                    linarith
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                seqProb_nonneg (fun s => (hp_pos s).le) _).trans (hbi _ _)
          _ ≤ ∑ j : Fin k, Real.exp (-α * b) * β ^ M * ρ ^ (j.val + 1) := by
              refine Finset.sum_le_sum fun j _ => ?_
              let m := j.val + 1
              have hmarkov : setProb p (Finset.univ.filter fun tail : SigHist S k =>
                    b ≤ (M : ℝ) * f s0 + ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) ≤
                  Real.exp (-α * b) * β ^ M * ∑ tail : SigHist S k,
                    Real.exp (α * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) * seqProb p tail := by
                rw [Finset.mul_sum]
                calc ∑ tail ∈ Finset.univ.filter _, seqProb p tail
                    ≤ ∑ tail ∈ Finset.univ.filter _,
                        Real.exp (-α * b) * β ^ M * (Real.exp (α * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) * seqProb p tail) := by
                      refine Finset.sum_le_sum fun tail htail => ?_
                      have hge := (Finset.mem_filter.1 htail).2
                      have hβM : β ^ M = Real.exp (α * ((M : ℝ) * f s0)) := by
                        rw [hβ_def, ← Real.exp_nat_mul]; congr 1; ring
                      have h1 : (1 : ℝ) ≤ Real.exp (-α * b) * β ^ M *
                          Real.exp (α * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) := by
                        rw [hβM, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
                        nlinarith [hα_pos]
                      nlinarith [seqProb_pos hp_pos tail]
                  _ ≤ ∑ tail : SigHist S k, _ :=
                      Finset.sum_le_univ_sum_of_nonneg fun tail =>
                        mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hβ_pos.le M))
                          (mul_nonneg (Real.exp_pos _).le (seqProb_nonneg (fun s => (hp_pos s).le) tail))
              have hsum_eq : ∑ tail : SigHist S k,
                    Real.exp (α * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) * seqProb p tail = ρ ^ m := by
                let g' : Fin k → S → ℝ := fun σ s => if σ ≤ j then Real.exp (α * f s) * p s else p s
                have h1 : ∀ tail : SigHist S k,
                    Real.exp (α * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), f (tail σ)) * seqProb p tail =
                    ∏ σ : Fin k, g' σ (tail σ) := by
                  intro tail
                  rw [Finset.mul_sum, Real.exp_sum, seqProb]
                  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : Fin k => σ ≤ j) (fun σ => g' σ (tail σ))]
                  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : Fin k => σ ≤ j) (fun σ => p (tail σ))]
                  have hp1 : ∏ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), g' σ (tail σ) =
                      (∏ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), Real.exp (α * f (tail σ))) *
                      (∏ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), p (tail σ)) := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun σ hσ => by simp [g', (Finset.mem_filter.1 hσ).2]
                  have hp2 : ∏ σ ∈ Finset.univ.filter (fun σ : Fin k => ¬ (σ ≤ j)), g' σ (tail σ) =
                      ∏ σ ∈ Finset.univ.filter (fun σ : Fin k => ¬ (σ ≤ j)), p (tail σ) :=
                    Finset.prod_congr rfl fun σ hσ => by simp [g', (Finset.mem_filter.1 hσ).2]
                  rw [hp1, hp2]; ring
                simp_rw [h1]
                rw [← Fintype.prod_sum g']
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : Fin k => σ ≤ j)]
                have hc : (Finset.univ.filter fun σ : Fin k => σ ≤ j).card = m := by
                  have heq : (Finset.univ.filter fun σ : Fin k => σ ≤ j).card = (Finset.univ : Finset (Fin m)).card := by
                    refine Finset.card_bij (fun σ hσ => ⟨σ.val, Nat.lt_succ_of_le (Finset.mem_filter.1 hσ).2⟩) ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro x _ y _ h; ext; exact congrArg (fun z : Fin m => z.val) h
                    · intro i _; exact ⟨⟨i.val, by omega⟩,
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 i.isLt⟩, rfl⟩
                  simpa using heq
                have ha : ∏ σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), ∑ s : S, g' σ s = ρ ^ m := by
                  calc _ = ∏ _σ ∈ Finset.univ.filter (fun σ : Fin k => σ ≤ j), ρ :=
                        Finset.prod_congr rfl fun σ hσ => by simp [g', (Finset.mem_filter.1 hσ).2, hρ_def]
                    _ = ρ ^ m := by rw [Finset.prod_const, hc]
                have hb : ∏ σ ∈ Finset.univ.filter (fun σ : Fin k => ¬ (σ ≤ j)), ∑ s : S, g' σ s = 1 := by
                  calc _ = ∏ _σ ∈ Finset.univ.filter (fun σ : Fin k => ¬ (σ ≤ j)), (1 : ℝ) :=
                        Finset.prod_congr rfl fun σ hσ => by simp [g', (Finset.mem_filter.1 hσ).2, hp_sum]
                    _ = 1 := Finset.prod_const_one
                rw [ha, hb, mul_one]
              rw [hsum_eq] at hmarkov; exact hmarkov
      have hgeom : ∑ j : Fin k, Real.exp (-α * b) * β ^ M * ρ ^ (j.val + 1) ≤ β ^ M * K0 := by
        rw [← Finset.mul_sum, hK0_def]
        have hsum_le : ∑ j : Fin k, ρ ^ (j.val + 1) ≤ ρ / (1 - ρ) := by
          calc ∑ j : Fin k, ρ ^ (j.val + 1)
              = ρ * ∑ j : Fin k, ρ ^ j.val := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = ρ * ∑ i ∈ Finset.range k, ρ ^ i := by
                congr 1; exact Fin.sum_univ_eq_sum_range (fun i => ρ ^ i) k
            _ = ρ * ((1 - ρ ^ k) / (1 - ρ)) := by
                congr 1; rw [geom_sum_eq (ne_of_lt hρ_lt)]
                have : ρ - 1 ≠ 0 := by linarith
                field_simp [this]; ring
            _ ≤ ρ * (1 / (1 - ρ)) := by
                refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
                refine div_le_div_of_nonneg_right ?_ (by linarith)
                linarith [pow_nonneg hρ_pos.le k]
            _ = ρ / (1 - ρ) := by ring
        calc Real.exp (-α * b) * β ^ M * ∑ j : Fin k, ρ ^ (j.val + 1)
            ≤ Real.exp (-α * b) * β ^ M * (ρ / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Real.exp_pos _).le (pow_nonneg hβ_pos.le M))
          _ = β ^ M * (Real.exp (-α * b) * (ρ / (1 - ρ))) := by ring
      have htot : setProb p goodTail + setProb p goodTailᶜ = 1 := by
        unfold setProb
        rw [Finset.sum_add_sum_compl, sum_seqProb p hp_sum k]
      linarith [hbad_le, hgeom, hM_small, htot]
    calc (p s0) ^ M / 2
        ≤ (p s0) ^ M * setProb p goodTail := by nlinarith [pow_pos (hp_pos s0) M, hgood_prob]
      _ = ∑ tail ∈ goodTail, seqProb p (prep tail) := by
          unfold setProb; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun tail _ => (hprep_prob tail).symm
      _ = ∑ sh ∈ goodTail.image prep, seqProb p sh :=
          (Finset.sum_image (fun x _ y _ h => hprep_inj h)).symm
      _ ≤ setProb p _ :=
          setProb_mono (fun s => (hp_pos s).le) (by
            intro sh hsh
            obtain ⟨tail, ht, rfl⟩ := Finset.mem_image.1 hsh
            exact hgood_img tail ht)

/-- Special case `b = 0`, `g = f` of `finite_walk_stay_below`. -/
lemma finite_walk_stay_neg (p : S → ℝ) (hp_pos : ∀ s, 0 < p s) (hp_sum : ∑ s, p s = 1)
    (f : S → ℝ) (hs0 : ∃ s0, f s0 < 0)
    (hmgf : ∃ α : ℝ, 0 < α ∧ ∑ s, Real.exp (α * f s) * p s < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ,
      δ ≤ setProb p (Finset.univ.filter fun sh : SigHist S t =>
        ∀ τ : Fin t, ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), f (sh σ) < 0) := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ := finite_walk_stay_below p hp_pos hp_sum f f 0 le_rfl
    (hs0.imp fun _ h => ⟨h, h⟩) hmgf
  refine ⟨δ, hδ_pos, fun t => (hδ_le t).trans (setProb_mono (fun s => (hp_pos s).le) ?_)⟩
  intro sh hsh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, or_self] at hsh ⊢
  exact hsh

/-- Unanimous `a_L` action history of length `t`. -/
def allFalse (n t : ℕ) : Hist n t := fun _ _ => false

@[simp] lemma histPrev_allFalse (n t : ℕ) : histPrev (allFalse n (t + 1)) = allFalse n t := rfl
@[simp] lemma allFalse_apply (n t : ℕ) (τ : Fin t) (i : Fin n) : allFalse n t τ i = false := rfl

/-- By symmetry, all agents share the same consistent set along `allFalse`. -/
lemma consSet_allFalse_eq (μ : SymSignalLaw S) (n : ℕ) (tie : TieRule) :
    ∀ t (i j : Fin n),
      consSet μ n tie t (allFalse n t) i = consSet μ n tie t (allFalse n t) j
  | 0, _, _ => rfl
  | t + 1, i, j => by
      have ih : ∀ k l : Fin n,
          consSet μ n tie t (allFalse n t) k = consSet μ n tie t (allFalse n t) l :=
        consSet_allFalse_eq μ n tie t
      have hp : histPrev (allFalse n (t + 1)) = allFalse n t := rfl
      ext sh
      simp only [consSet, Finset.mem_filter, Finset.mem_univ, true_and, hp, allFalse]
      have hR : ∑ k ∈ Finset.univ.erase i,
            Real.log (setProb μ.pH (consSet μ n tie t (allFalse n t) k) /
              setProb μ.pL (consSet μ n tie t (allFalse n t) k)) =
          ∑ k ∈ Finset.univ.erase j,
            Real.log (setProb μ.pH (consSet μ n tie t (allFalse n t) k) /
              setProb μ.pL (consSet μ n tie t (allFalse n t) k)) := by
        have hconst : ∀ k : Fin n,
            Real.log (setProb μ.pH (consSet μ n tie t (allFalse n t) k) /
              setProb μ.pL (consSet μ n tie t (allFalse n t) k)) =
            Real.log (setProb μ.pH (consSet μ n tie t (allFalse n t) i) /
              setProb μ.pL (consSet μ n tie t (allFalse n t) i)) := fun k => by rw [ih k i]
        simp_rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [ih i j, hR]

/-- Probability `p_t = P_H(E_t)` and `q_t = P_L(E_t)` of agent `0` always playing `a_L`. -/
noncomputable def pAllL (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) : ℝ :=
  setProb μ.pH (consSet μ n tie t (allFalse n t) ⟨0, hn⟩)

noncomputable def qAllL (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) : ℝ :=
  setProb μ.pL (consSet μ n tie t (allFalse n t) ⟨0, hn⟩)

lemma socialLLR_allFalse (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ)
    (i : Fin n) :
    socialLLR μ n tie t (allFalse n t) i =
      ((n : ℝ) - 1) * Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) := by
  unfold socialLLR pAllL qAllL
  have hc : ∀ j : Fin n,
      consSet μ n tie t (allFalse n t) j = consSet μ n tie t (allFalse n t) ⟨0, hn⟩ :=
    fun j => consSet_allFalse_eq μ n tie t j ⟨0, hn⟩
  simp_rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Nat.cast_sub hn]; simp

/-- Helper: `seqProb pH sh = exp(llrSum sh) * seqProb pL sh`. -/
lemma seqProb_pH_eq_exp_pL (μ : SymSignalLaw S) {t : ℕ} (sh : SigHist S t) :
    seqProb μ.pH sh = Real.exp (llrSum μ sh) * seqProb μ.pL sh := by
  unfold seqProb llrSum
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  unfold llr
  rw [Real.exp_log (div_pos (μ.pH_pos _) (μ.pL_pos _)), div_mul_cancel₀ _ (μ.pL_pos _).ne']

/-- Marginalization of `setProb q` over the last signal. -/
lemma setProb_ext_eq (q : S → ℝ) (hq_sum : ∑ s, q s = 1) {t : ℕ}
    (A : Finset (SigHist S t)) :
    setProb q (Finset.univ.filter fun sh : SigHist S (t + 1) => sigPrev sh ∈ A) = setProb q A := by
  unfold setProb
  let e : SigHist S (t + 1) ≃ SigHist S t × S :=
    { toFun := fun sh => (sigPrev sh, sh (Fin.last t))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun sh => by funext τ; refine Fin.lastCases ?_ ?_ τ <;> simp [sigPrev]
      right_inv := fun p => by ext <;> simp }
  rw [show ∑ sh ∈ Finset.univ.filter (fun sh : SigHist S (t + 1) => sigPrev sh ∈ A), seqProb q sh =
      ∑ sh, if sigPrev sh ∈ A then seqProb q sh else 0 by simp [Finset.sum_filter]]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Fintype.sum_prod_type]
  have ht : ∀ (sh0 : SigHist S t) (s : S),
      (if sigPrev (e.symm (sh0, s)) ∈ A then seqProb q (e.symm (sh0, s)) else 0) =
      (if sh0 ∈ A then seqProb q sh0 * q s else 0) := by
    intro sh0 s
    by_cases h0 : sh0 ∈ A
    · simp [e, h0, seqProb_snoc]
    · simp [e, h0]
  simp_rw [ht]
  calc ∑ sh0 : SigHist S t, ∑ s : S, (if sh0 ∈ A then seqProb q sh0 * q s else 0)
      = ∑ sh0 : SigHist S t, (if sh0 ∈ A then seqProb q sh0 else 0) := by
        refine Finset.sum_congr rfl fun sh0 _ => ?_
        by_cases h0 : sh0 ∈ A
        · simp [h0, ← Finset.mul_sum, hq_sum]
        · simp [h0]
    _ = ∑ sh0 ∈ A, seqProb q sh0 := by simp [Finset.sum_filter]

/-- `p_t ≤ q_t` for all `t` (3-line truncation induction!). -/
lemma pAllL_le_qAllL (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    ∀ t : ℕ, pAllL μ n hn tie t ≤ qAllL μ n hn tie t
  | 0 => by
      simp [pAllL, qAllL, consSet, setProb, seqProb]
  | t + 1 => by
      have ih := pAllL_le_qAllL μ n hn tie t
      let i0 : Fin n := ⟨0, hn⟩
      let A := consSet μ n tie t (allFalse n t) i0
      let R := socialLLR μ n tie t (allFalse n t) i0
      let ext : Finset (SigHist S (t + 1)) := Finset.univ.filter fun sh => sigPrev sh ∈ A
      let B := consSet μ n tie (t + 1) (allFalse n (t + 1)) i0
      have hB_sub : B ⊆ ext := fun sh hsh => by
        simp only [B, ext, consSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢
        exact hsh.1
      have hB_diff : ∀ sh ∈ ext \ B, 0 ≤ llrSum μ sh + R := by
        intro sh hsh
        rw [Finset.mem_sdiff] at hsh
        have h1 : sigPrev sh ∈ A := (Finset.mem_filter.1 hsh.1).2
        have hnot : ¬ (actRule tie (llrSum μ sh + R) = false) := by
          intro hfalse; apply hsh.2
          exact (mem_consSet_succ μ n tie t (allFalse n (t + 1)) i0 sh).2 ⟨h1, hfalse⟩
        have htrue : actRule tie (llrSum μ sh + R) = true := Bool.eq_true_of_not_eq_false hnot
        exact actRule_eq_true_imp tie htrue
      have hR_le : R ≤ 0 := by
        rw [show R = socialLLR μ n tie t (allFalse n t) i0 from rfl, socialLLR_allFalse μ n hn tie t]
        have hlog_le : Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) ≤ 0 := by
          by_cases hq : qAllL μ n hn tie t = 0
          · simp [hq]
          · have hq_pos : 0 < qAllL μ n hn tie t := lt_of_le_of_ne
              (setProb_nonneg (fun s => (μ.pL_pos s).le) _) (Ne.symm hq)
            by_cases hp : pAllL μ n hn tie t = 0
            · simp [hp]
            · have hp_pos : 0 < pAllL μ n hn tie t := lt_of_le_of_ne
                (setProb_nonneg (fun s => (μ.pH_pos s).le) _) (Ne.symm hp)
              exact Real.log_nonpos (div_pos hp_pos hq_pos).le ((div_le_one hq_pos).2 ih)
        exact mul_nonpos_of_nonneg_of_nonpos (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith) hlog_le
      have hdiff_le : setProb μ.pL (ext \ B) ≤ setProb μ.pH (ext \ B) := by
        refine Finset.sum_le_sum fun sh hsh => ?_
        rw [seqProb_pH_eq_exp_pL]
        have hge : 0 ≤ llrSum μ sh := by linarith [hB_diff sh hsh, hR_le]
        have hexp : 1 ≤ Real.exp (llrSum μ sh) := Real.one_le_exp hge
        nlinarith [seqProb_pos μ.pL_pos sh]
      have hsplitH : setProb μ.pH B + setProb μ.pH (ext \ B) = pAllL μ n hn tie t := by
        unfold setProb
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
        exact setProb_ext_eq μ.pH μ.sum_pH A
      have hsplitL : setProb μ.pL B + setProb μ.pL (ext \ B) = qAllL μ n hn tie t := by
        unfold setProb
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
        exact setProb_ext_eq μ.pL μ.sum_pL A
      change setProb μ.pH B ≤ setProb μ.pL B
      linarith

/-- Uniform lower bound `q_t ≥ δ > 0` for all `t`. -/
lemma qAllL_ge_delta (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, δ ≤ qAllL μ n hn tie t := by
  have hmgf : ∃ α : ℝ, 0 < α ∧ ∑ s, Real.exp (α * llr μ s) * μ.pL s < 1 := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    have heq : ∑ s, Real.exp ((1 / 2 : ℝ) * llr μ s) * μ.pL s = mgf μ (1 / 2) := by
      unfold mgf
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [tiltedWt_eq_rpow]
      unfold llr
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) * Real.log (μ.pH s / μ.pL s) = Real.log ((μ.pH s / μ.pL s) ^ (1 / 2 : ℝ)) from
          (Real.log_rpow (div_pos (μ.pH_pos s) (μ.pL_pos s)) (1 / 2)).symm,
        Real.exp_log (Real.rpow_pos_of_pos (div_pos (μ.pH_pos s) (μ.pL_pos s)) _),
        Real.div_rpow (μ.pH_pos s).le (μ.pL_pos s).le]
      have hpow : μ.pL s = (μ.pL s) ^ (1 / 2 : ℝ) * (μ.pL s) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (μ.pL_pos s)]; norm_num
      have hne_l : (μ.pL s) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (μ.pL_pos s) (1 / 2)).ne'
      calc (μ.pH s) ^ (1 / 2 : ℝ) / (μ.pL s) ^ (1 / 2 : ℝ) * μ.pL s
          = (μ.pH s) ^ (1 / 2 : ℝ) / (μ.pL s) ^ (1 / 2 : ℝ) *
              ((μ.pL s) ^ (1 / 2 : ℝ) * (μ.pL s) ^ (1 / 2 : ℝ)) :=
            congrArg (fun x => _ * x) hpow
        _ = (μ.pH s) ^ (1 / 2 : ℝ) * (μ.pL s) ^ (1 / 2 : ℝ) := by field_simp [hne_l]
    rw [heq]; exact mgf_half_lt_one μ
  obtain ⟨δ, hδ_pos, hδ_le⟩ := finite_walk_stay_neg μ.pL μ.pL_pos μ.sum_pL (llr μ)
    (exists_llr_neg μ) hmgf
  refine ⟨δ, hδ_pos, fun t => (hδ_le t).trans (setProb_mono (fun s => (μ.pL_pos s).le) ?_)⟩
  -- Induction: any signal history with strictly negative partial sums stays in `consSet allFalse`
  clear hδ_le hδ_pos δ hmgf
  induction t with
  | zero => intro sh _; exact Finset.mem_univ _
  | succ t ih =>
      intro sh hsh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh
      have hprev : sigPrev sh ∈ consSet μ n tie t (allFalse n t) ⟨0, hn⟩ := by
        refine ih (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => ?_⟩)
        have hτ := hsh τ.castSucc
        have heq : ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), llr μ (sigPrev sh σ) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin (t + 1) => σ ≤ τ.castSucc), llr μ (sh σ) := by
          refine Finset.sum_bij (fun σ _ => σ.castSucc) ?_ ?_ ?_ ?_
          · intro σ hσ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩
          · intro x _ y _ h; ext; exact congrArg (fun z : Fin (t + 1) => z.val) h
          · intro r hr
            have hle : r.val ≤ τ.val := Fin.le_def.1 (Finset.mem_filter.1 hr).2
            exact ⟨⟨r.val, lt_of_le_of_lt hle τ.isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 hle⟩, rfl⟩
          · intro _ _; rfl
        rw [heq]; exact hτ
      rw [mem_consSet_succ, histPrev_allFalse, allFalse_apply]
      refine ⟨hprev, ?_⟩
      have hR_le : socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤ 0 := by
        rw [socialLLR_allFalse μ n hn tie t]
        have hp_le := pAllL_le_qAllL μ n hn tie t
        have hlog_le : Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) ≤ 0 := by
          by_cases hq : qAllL μ n hn tie t = 0
          · simp [hq]
          · have hq_pos : 0 < qAllL μ n hn tie t := lt_of_le_of_ne
              (setProb_nonneg (fun s => (μ.pL_pos s).le) _) (Ne.symm hq)
            by_cases hp : pAllL μ n hn tie t = 0
            · simp [hp]
            · have hp_pos : 0 < pAllL μ n hn tie t := lt_of_le_of_ne
                (setProb_nonneg (fun s => (μ.pH_pos s).le) _) (Ne.symm hp)
              exact Real.log_nonpos (div_pos hp_pos hq_pos).le ((div_le_one hq_pos).2 hp_le)
        exact mul_nonpos_of_nonneg_of_nonpos (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith) hlog_le
      have hL_neg : llrSum μ sh < 0 := by
        have := hsh (Fin.last t)
        have heq : Finset.univ.filter (fun σ : Fin (t + 1) => σ ≤ Fin.last t) = Finset.univ := by
          ext σ; simp [Fin.le_last]
        simpa [heq, llrSum] using this
      have hlt : llrSum μ sh + socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0 := by linarith
      unfold actRule; rw [if_neg (by linarith), if_pos hlt]

/-- `p_t ≥ (pH s0)^t > 0` for all `t`, where `llr μ s0 < 0`. -/
lemma pAllL_pos (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) :
    0 < pAllL μ n hn tie t := by
  obtain ⟨s0, hs0⟩ := exists_llr_neg μ
  have hmem : (fun _ : Fin t => s0) ∈ consSet μ n tie t (allFalse n t) ⟨0, hn⟩ := by
    induction t with
    | zero => exact Finset.mem_univ _
    | succ t ih =>
        rw [mem_consSet_succ, histPrev_allFalse, allFalse_apply]
        refine ⟨ih, ?_⟩
        have hR_le : socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤ 0 := by
          rw [socialLLR_allFalse μ n hn tie t]
          have hp_le := pAllL_le_qAllL μ n hn tie t
          have hlog_le : Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) ≤ 0 := by
            by_cases hq : qAllL μ n hn tie t = 0
            · simp [hq]
            · have hq_pos : 0 < qAllL μ n hn tie t := lt_of_le_of_ne
                (setProb_nonneg (fun s => (μ.pL_pos s).le) _) (Ne.symm hq)
              by_cases hp : pAllL μ n hn tie t = 0
              · simp [hp]
              · have hp_pos : 0 < pAllL μ n hn tie t := lt_of_le_of_ne
                  (setProb_nonneg (fun s => (μ.pH_pos s).le) _) (Ne.symm hp)
                exact Real.log_nonpos (div_pos hp_pos hq_pos).le ((div_le_one hq_pos).2 hp_le)
          exact mul_nonpos_of_nonneg_of_nonpos (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith) hlog_le
        have hL_neg : llrSum μ (fun _ : Fin (t + 1) => s0) < 0 := by
          unfold llrSum; simp; exact mul_neg_of_pos_of_neg (by positivity) hs0
        have hlt : llrSum μ (fun _ : Fin (t + 1) => s0) +
            socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0 := by linarith
        unfold actRule
        change (if 0 < llrSum μ (fun _ : Fin (t + 1) => s0) +
            socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ then true
          else if llrSum μ (fun _ : Fin (t + 1) => s0) +
            socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0 then false else tie) = false
        rw [if_neg (by linarith), if_pos hlt]
  exact setProb_pos_of_nonempty μ.pH_pos ⟨_, hmem⟩

/-- Exponential lower bound on `errProbH`: `errProbH(t + 1) ≥ (pH s0)^(n * (t + 1))`. -/
lemma errProbH_ge_pow (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, Real.exp (-c * (t + 1 : ℕ)) ≤ errProbH μ n hn tie (t + 1) := by
  obtain ⟨s0, hs0⟩ := exists_llr_neg μ
  refine ⟨-(n : ℝ) * Real.log (μ.pH s0), ?_, fun t => ?_⟩
  · have hlog_neg : Real.log (μ.pH s0) < 0 := by
      have hp_lt : μ.pH s0 < 1 := by
        have h1 : μ.pH s0 + μ.pH (μ.inv s0) ≤ ∑ s, μ.pH s := by
          have hne : s0 ≠ μ.inv s0 := by
            intro heq
            have h0 : llr μ s0 = 0 := by
              have := llr_inv μ s0; rw [← heq] at this; linarith
            linarith
          have : ({s0, μ.inv s0} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
          calc μ.pH s0 + μ.pH (μ.inv s0)
              = ∑ s ∈ {s0, μ.inv s0}, μ.pH s := by rw [Finset.sum_pair hne]
            _ ≤ ∑ s, μ.pH s := Finset.sum_le_sum_of_subset_of_nonneg this fun s _ _ => (μ.pH_pos s).le
        linarith [μ.sum_pH, μ.pH_pos (μ.inv s0)]
      exact Real.log_neg (μ.pH_pos s0) hp_lt
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith [hn_pos', hlog_neg]
  · -- Restrict sum in `errProbH` to `allFalse` and constant signal history `s0`
    have hpow_le_pt : ∀ k : ℕ, (μ.pH s0) ^ k ≤ pAllL μ n hn tie k := by
      intro k
      have hmem : (fun _ : Fin k => s0) ∈ consSet μ n tie k (allFalse n k) ⟨0, hn⟩ := by
        induction k with
        | zero => exact Finset.mem_univ _
        | succ k ih =>
            rw [mem_consSet_succ, histPrev_allFalse, allFalse_apply]
            refine ⟨ih, ?_⟩
            have hR_le : socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ ≤ 0 := by
              rw [socialLLR_allFalse μ n hn tie k]
              have hp_pos := pAllL_pos μ n hn tie k
              have hq_pos : 0 < qAllL μ n hn tie k := lt_of_lt_of_le hp_pos (pAllL_le_qAllL μ n hn tie k)
              exact mul_nonpos_of_nonneg_of_nonpos (by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith) (Real.log_nonpos (div_pos hp_pos hq_pos).le
                  ((div_le_one hq_pos).2 (pAllL_le_qAllL μ n hn tie k)))
            have hL_neg : llrSum μ (fun _ : Fin (k + 1) => s0) < 0 := by
              unfold llrSum; simp; exact mul_neg_of_pos_of_neg (by positivity) hs0
            unfold actRule
            change (if 0 < llrSum μ (fun _ : Fin (k + 1) => s0) +
                socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ then true
              else if llrSum μ (fun _ : Fin (k + 1) => s0) +
                socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ < 0 then false else tie) = false
            rw [if_neg (by linarith), if_pos (by linarith)]
      have hprob : seqProb μ.pH (fun _ : Fin k => s0) = (μ.pH s0) ^ k := by unfold seqProb; simp
      rw [← hprob]
      exact Finset.single_le_sum (fun sh _ => seqProb_nonneg (fun s => (μ.pH_pos s).le) sh) hmem
    have hmem_err : (fun _ : Fin (t + 1) => s0) ∈ Finset.univ.filter fun sh : SigHist S (t + 1) =>
        sigPrev sh ∈ consSet μ n tie t (allFalse n t) ⟨0, hn⟩ ∧
        llrSum μ sh + socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have := hpow_le_pt t
        -- Re-use membership of constant s0 directly
        clear this
        induction t with
        | zero => exact Finset.mem_univ _
        | succ k ih =>
            rw [mem_consSet_succ, histPrev_allFalse, allFalse_apply]
            refine ⟨ih, ?_⟩
            have hR_le : socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ ≤ 0 := by
              rw [socialLLR_allFalse μ n hn tie k]
              have hp_pos := pAllL_pos μ n hn tie k
              have hq_pos : 0 < qAllL μ n hn tie k := lt_of_lt_of_le hp_pos (pAllL_le_qAllL μ n hn tie k)
              exact mul_nonpos_of_nonneg_of_nonpos (by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith) (Real.log_nonpos (div_pos hp_pos hq_pos).le
                  ((div_le_one hq_pos).2 (pAllL_le_qAllL μ n hn tie k)))
            have hL_neg : llrSum μ (fun _ : Fin (k + 1) => s0) < 0 := by
              unfold llrSum; simp; exact mul_neg_of_pos_of_neg (by positivity) hs0
            unfold actRule
            change (if 0 < llrSum μ (fun _ : Fin (k + 1) => s0) +
                socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ then true
              else if llrSum μ (fun _ : Fin (k + 1) => s0) +
                socialLLR μ n tie k (allFalse n k) ⟨0, hn⟩ < 0 then false else tie) = false
            rw [if_neg (by linarith), if_pos (by linarith)]
      · have hR_le : socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤ 0 := by
          rw [socialLLR_allFalse μ n hn tie t]
          have hp_pos := pAllL_pos μ n hn tie t
          have hq_pos : 0 < qAllL μ n hn tie t := lt_of_lt_of_le hp_pos (pAllL_le_qAllL μ n hn tie t)
          exact mul_nonpos_of_nonneg_of_nonpos (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith) (Real.log_nonpos (div_pos hp_pos hq_pos).le
              ((div_le_one hq_pos).2 (pAllL_le_qAllL μ n hn tie t)))
        have hL_neg : llrSum μ (fun _ : Fin (t + 1) => s0) < 0 := by
          unfold llrSum; simp; exact mul_neg_of_pos_of_neg (by positivity) hs0
        linarith
    have hprob0 : (μ.pH s0) ^ (t + 1) ≤ setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t + 1) =>
        sigPrev sh ∈ consSet μ n tie t (allFalse n t) ⟨0, hn⟩ ∧
        llrSum μ sh + socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0) := by
      have : seqProb μ.pH (fun _ : Fin (t + 1) => s0) = (μ.pH s0) ^ (t + 1) := by unfold seqProb; simp
      rw [← this]
      exact Finset.single_le_sum (fun sh _ => seqProb_nonneg (fun s => (μ.pH_pos s).le) sh) hmem_err
    have hothers : (μ.pH s0) ^ ((n - 1) * (t + 1)) ≤
        ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, setProb μ.pH (consSet μ n tie t (allFalse n t) j) := by
      have hc : ∀ j : Fin n, consSet μ n tie t (allFalse n t) j = consSet μ n tie t (allFalse n t) ⟨0, hn⟩ :=
        fun j => consSet_allFalse_eq μ n tie t j ⟨0, hn⟩
      simp_rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      calc (μ.pH s0) ^ ((n - 1) * (t + 1))
          ≤ (μ.pH s0) ^ ((n - 1) * t) := by
            refine pow_le_pow_of_le_one (μ.pH_pos s0).le ?_ (by nlinarith)
            have := Finset.single_le_sum (fun s _ => (μ.pH_pos s).le) (Finset.mem_univ s0)
            linarith [μ.sum_pH]
        _ = ((μ.pH s0) ^ t) ^ (n - 1) := by rw [← pow_mul]; ring_nf
        _ ≤ (pAllL μ n hn tie t) ^ (n - 1) := pow_le_pow_left₀ (pow_nonneg (μ.pH_pos s0).le t) (hpow_le_pt t) _
    have hexp_eq : Real.exp (-(-(n : ℝ) * Real.log (μ.pH s0)) * ((t + 1 : ℕ) : ℝ)) =
        (μ.pH s0) ^ (n * (t + 1)) := by
      rw [show -(-(n : ℝ) * Real.log (μ.pH s0)) * ((t + 1 : ℕ) : ℝ) =
        ((n * (t + 1) : ℕ) : ℝ) * Real.log (μ.pH s0) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (μ.pH_pos s0)]
    rw [hexp_eq]
    calc (μ.pH s0) ^ (n * (t + 1))
        = (μ.pH s0) ^ (t + 1) * (μ.pH s0) ^ ((n - 1) * (t + 1)) := by
          rw [← pow_add]; congr 1
          have : 1 + (n - 1) = n := by omega
          nlinarith
      _ ≤ _ := mul_le_mul hprob0 hothers (pow_nonneg (μ.pH_pos s0).le _)
          (setProb_nonneg (fun s => (μ.pH_pos s).le) _)
      _ ≤ errProbH μ n hn tie (t + 1) := by
          dsimp [errProbH]
          exact Finset.single_le_sum (fun a _ =>
            mul_nonneg (setProb_nonneg (fun s => (μ.pH_pos s).le) _)
              (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _))
            (Finset.mem_univ (allFalse n t))

/-- **Step 2:** `u_{⌈n/2⌉} ≤ r_n` for all `n ≥ 1` and any common tie rule. -/
theorem step2_lower_bound (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    uVal μ ((n + 1) / 2) ≤ rate μ n hn tie := by
  unfold rate
  obtain ⟨c, hc_pos, hlow⟩ := errProbH_ge_pow μ n hn tie
  set u := uVal μ ((n + 1) / 2) with hu_def
  set C : ℝ := Real.log (2 * (2 : ℝ) ^ n) with hC_def
  have hpos_all : ∀ t : ℕ, 0 < errProbH μ n hn tie (t + 1) :=
    fun t => lt_of_lt_of_le (Real.exp_pos _) (hlow t)
  have hbound_ev : ∀ᶠ t : ℕ in atTop,
      ((t : ℝ) - 1) / (t : ℝ) * u - C / (t : ℝ) ≤
        -Real.log (errProbH μ n hn tie t) / (t : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    have ht_pos : (0 : ℝ) < ((t' + 2 : ℕ) : ℝ) := by positivity
    have hle := step2_errProb_le μ n hn tie t'
    have hpos := hpos_all (t' + 1)
    have hlog : Real.log (errProbH μ n hn tie (t' + 2)) ≤
        C - ((t' + 1 : ℕ) : ℝ) * u := by
      calc Real.log (errProbH μ n hn tie (t' + 2))
          ≤ Real.log (2 * (2 : ℝ) ^ n * Real.exp (-((t' + 1 : ℕ) : ℝ) * u)) :=
            Real.log_le_log hpos hle
        _ = C + Real.log (Real.exp (-((t' + 1 : ℕ) : ℝ) * u)) :=
            Real.log_mul (by positivity) (Real.exp_pos _).ne'
        _ = C - ((t' + 1 : ℕ) : ℝ) * u := by rw [Real.log_exp]; ring
    rw [show ((t' + 2 : ℕ) : ℝ) - 1 = ((t' + 1 : ℕ) : ℝ) by push_cast; ring]
    have hnum : ((t' + 1 : ℕ) : ℝ) * u - C ≤ -Real.log (errProbH μ n hn tie (t' + 2)) := by
      linarith
    calc ((t' + 1 : ℕ) : ℝ) / ((t' + 2 : ℕ) : ℝ) * u - C / ((t' + 2 : ℕ) : ℝ)
        = (((t' + 1 : ℕ) : ℝ) * u - C) / ((t' + 2 : ℕ) : ℝ) := by ring
      _ ≤ -Real.log (errProbH μ n hn tie (t' + 2)) / ((t' + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum ht_pos.le
  have htend : Tendsto (fun t : ℕ => ((t : ℝ) - 1) / (t : ℝ) * u - C / (t : ℝ)) atTop (𝓝 u) := by
    have h1 : Tendsto (fun t : ℕ => (1 : ℝ) - 1 / (t : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Tendsto (fun t : ℕ => C / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun t : ℕ => ((1 : ℝ) - 1 / (t : ℝ)) * u - C / (t : ℝ)) atTop (𝓝 u) := by
      simpa using (h1.mul_const u).sub h2
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht_ne]
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℕ => -Real.log (errProbH μ n hn tie t) / (t : ℝ)) := by
    refine ⟨c, Filter.eventually_map.2 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    have ht_pos : (0 : ℝ) < ((t' + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log (Real.exp_pos _) (hlow t')
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ ht_pos]
    linarith
  have hlim_le := Filter.liminf_le_liminf hbound_ev htend.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge
  rw [htend.liminf_eq] at hlim_le
  exact hlim_le

/-- `g_t = -log p_t` satisfies `g_t ≥ t * (u_n / n)` for all `t`! -/
lemma g_ge_t_u_div_n (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) (t : ℕ) :
    (t : ℝ) * (uVal μ n / (n : ℝ)) ≤ -Real.log (pAllL μ n hn tie t) := by
  have hlam_bound : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      (t : ℝ) * K μ lam ≤ (1 + ((n : ℝ) - 1) * lam) * (-Real.log (pAllL μ n hn tie t)) := by
    intro lam hlam
    induction t with
    | zero =>
        simp [pAllL, consSet, setProb, seqProb]
    | succ t ih =>
        have hstep : pAllL μ n hn tie (t + 1) ≤
            Real.exp (lam * ((n : ℝ) - 1) * (-Real.log (pAllL μ n hn tie t)) -
              ((t + 1 : ℕ) : ℝ) * K μ lam) := by
          have hch := chernoff_wrongSet_H μ n tie t (allFalse n t) ⟨0, hn⟩ hlam.1
          have hR : -lam * socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤
              lam * ((n : ℝ) - 1) * (-Real.log (pAllL μ n hn tie t)) := by
            rw [socialLLR_allFalse μ n hn tie t]
            have hp_pos := pAllL_pos μ n hn tie t
            have hq_pos : 0 < qAllL μ n hn tie t := lt_of_lt_of_le hp_pos (pAllL_le_qAllL μ n hn tie t)
            have hq_le1 : qAllL μ n hn tie t ≤ 1 := by
              unfold qAllL setProb
              exact (Finset.sum_le_univ_sum_of_nonneg fun sh =>
                seqProb_nonneg (fun s => (μ.pL_pos s).le) sh).trans_eq (sum_seqProb _ μ.sum_pL t)
            have hlog_ge : Real.log (pAllL μ n hn tie t) ≤
                Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) := by
              rw [Real.log_div hp_pos.ne' hq_pos.ne']
              linarith [Real.log_nonpos hq_pos.le hq_le1]
            have hcoeff : 0 ≤ lam * ((n : ℝ) - 1) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              exact mul_nonneg hlam.1 (by linarith)
            calc -lam * (((n : ℝ) - 1) * Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t))
                = (lam * ((n : ℝ) - 1)) * (-Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t)) := by ring
              _ ≤ (lam * ((n : ℝ) - 1)) * (-Real.log (pAllL μ n hn tie t)) :=
                  mul_le_mul_of_nonneg_left (neg_le_neg hlog_ge) hcoeff
          have hq_le1 : setProb (qLaw μ lam) (consSet μ n tie t (allFalse n t) ⟨0, hn⟩) ≤ 1 := by
            unfold setProb
            exact (Finset.sum_le_univ_sum_of_nonneg fun sh =>
              seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh).trans_eq
              (sum_seqProb _ (sum_qLaw μ lam) t)
          have hcons_eq : consSet μ n tie (t + 1) (allFalse n (t + 1)) ⟨0, hn⟩ =
              wrongSet μ n tie t (allFalse n t) ⟨0, hn⟩ false := by
            ext sh; simp [consSet, wrongSet, socialLLR, allFalse, histPrev]
          calc pAllL μ n hn tie (t + 1)
              = setProb μ.pH (wrongSet μ n tie t (allFalse n t) ⟨0, hn⟩ false) := by
                unfold pAllL; rw [hcons_eq]
            _ ≤ Real.exp (-lam * socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ -
                  ((t + 1 : ℕ) : ℝ) * K μ lam) *
                setProb (qLaw μ lam) (consSet μ n tie t (allFalse n t) ⟨0, hn⟩) := hch
            _ ≤ Real.exp (-lam * socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ -
                  ((t + 1 : ℕ) : ℝ) * K μ lam) * 1 :=
                mul_le_mul_of_nonneg_left hq_le1 (Real.exp_pos _).le
            _ ≤ Real.exp (lam * ((n : ℝ) - 1) * (-Real.log (pAllL μ n hn tie t)) -
                  ((t + 1 : ℕ) : ℝ) * K μ lam) := by
                rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
        have hlog := Real.log_le_log (pAllL_pos μ n hn tie (t + 1)) hstep
        rw [Real.log_exp] at hlog
        have hmono : pAllL μ n hn tie (t + 1) ≤ pAllL μ n hn tie t := by
          have hcons_eq : consSet μ n tie (t + 1) (allFalse n (t + 1)) ⟨0, hn⟩ =
              wrongSet μ n tie t (allFalse n t) ⟨0, hn⟩ false := by
            ext sh; simp [consSet, wrongSet, socialLLR, allFalse, histPrev]
          unfold pAllL; rw [hcons_eq]
          exact setProb_wrongSet_le μ n tie t (allFalse n t) ⟨0, hn⟩ false μ.pH
            (fun s => (μ.pH_pos s).le) μ.sum_pH
        have hg_mono : -Real.log (pAllL μ n hn tie t) ≤ -Real.log (pAllL μ n hn tie (t + 1)) := by
          linarith [Real.log_le_log (pAllL_pos μ n hn tie (t + 1)) hmono]
        have hcoeff : 0 ≤ lam * ((n : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact mul_nonneg hlam.1 (by linarith)
        nlinarith [hlog, hg_mono, hcoeff]
  obtain ⟨lam, hlam, hmax⟩ := uVal_attained μ n hn
  have hden := uObj_den_pos n hn hlam.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := hlam_bound lam hlam
  rw [← hmax]; unfold uObj
  rw [show (t : ℝ) * ((n : ℝ) * K μ lam / (1 + ((n : ℝ) - 1) * lam) / (n : ℝ)) =
    (t : ℝ) * K μ lam / (1 + ((n : ℝ) - 1) * lam) by field_simp [hn_pos.ne', hden.ne']]
  exact (div_le_iff₀ hden).2 (by linarith)

set_option maxHeartbeats 400000 in
/-- **Step 3:** `r_n ≤ u_n` for all `n ≥ 1` and any common tie rule. -/
theorem step3_upper_bound (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    rate μ n hn tie ≤ uVal μ n := by
  unfold rate
  set z : ℝ := uVal μ n / (n : ℝ) with hz_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz_pos : 0 < z := div_pos (uVal_pos μ n hn) hn_pos
  obtain ⟨lam_star, hlam_star, hmax_star, hqm_star⟩ := uVal_maximizer_props μ n hn
  obtain ⟨δ, hδ_pos, hq_delta⟩ := qAllL_ge_delta μ n hn tie
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le (by
    have h1 := hq_delta 0
    have h2 : qAllL μ n hn tie 0 = 1 := by
      simp [qAllL, consSet, setProb, seqProb]
    linarith)
  -- It suffices to show: for every `λ ∈ (lam_star, 1)` with `K(λ) > 0` and `qMean λ < (n-1) z`,
  -- we have `rate ≤ λ * (qMean λ) + ...`? Even cleaner: show `rate ≤ n * z + ε` for every `ε > 0`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' : ℝ := ε / (n : ℝ) with hε'_def
  have hε'_pos : 0 < ε' := div_pos hε hn_pos
  have hK_star_sub : K μ lam_star - lam_star * qMean μ lam_star = z := by
    rw [hqm_star]
    have hden := uObj_den_pos n hn hlam_star.1.le
    have hz_eq : z * (1 + ((n : ℝ) - 1) * lam_star) = K μ lam_star := by
      have : z = uObj μ n lam_star / (n : ℝ) := by rw [hz_def, hmax_star]
      rw [this]; unfold uObj
      field_simp [hn_pos.ne', hden.ne']
    linarith
  -- Define φ(λ) = K(λ) - λ * qMean(λ) (continuous, equals z at lam_star)
  have hcont_qMean : Continuous (qMean μ) := by
    unfold qMean qLaw
    have h : ∀ (T : Finset S), Continuous (fun lam : ℝ => ∑ s ∈ T, tiltedWt μ lam s / mgf μ lam * llr μ s) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
          have h1 : Continuous (fun lam : ℝ => tiltedWt μ lam a / mgf μ lam * llr μ a) := by
            unfold tiltedWt
            exact (((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul continuous_const).div
              (continuous_mgf μ) (fun x => (mgf_pos μ x).ne')).mul continuous_const
          refine (h1.add ih).congr fun x => ?_
          exact (Finset.sum_cons ha).symm
    exact h Finset.univ
  have hcont_phi : Continuous (fun lam => K μ lam - lam * qMean μ lam) :=
    (continuous_K μ).sub (continuous_id.mul hcont_qMean)
  have hlam_star_lt1 : lam_star < 1 := by linarith [hlam_star.2]
  have hlim_phi : Tendsto (fun lam => K μ lam - lam * qMean μ lam) (𝓝 lam_star) (𝓝 z) := by
    rw [← hK_star_sub]; exact hcont_phi.continuousAt
  have hlim_gap : Tendsto (fun lam => lam * (((n : ℝ) - 1) * z - qMean μ lam)) (𝓝 lam_star) (𝓝 0) := by
    have : lam_star * (((n : ℝ) - 1) * z - qMean μ lam_star) = 0 := by rw [hqm_star]; ring
    rw [← this]
    exact (continuous_id.mul (continuous_const.sub hcont_qMean)).continuousAt
  have hev1 : ∀ᶠ lam in 𝓝[>] lam_star, lam ∈ Set.Ioi lam_star ∧ lam < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hlam_star_lt1) fun _ hx => ⟨hx.1, hx.2⟩
  have hev2 : ∀ᶠ lam in 𝓝[>] lam_star, K μ lam - lam * qMean μ lam < z + ε' / 4 :=
    nhdsWithin_le_nhds (hlim_phi.eventually (gt_mem_nhds (by linarith)))
  have hev3 : ∀ᶠ lam in 𝓝[>] lam_star, lam * (((n : ℝ) - 1) * z - qMean μ lam) < ε' / 4 :=
    nhdsWithin_le_nhds (hlim_gap.eventually (gt_mem_nhds (by linarith)))
  have hex : ∃ lam : ℝ, lam_star < lam ∧ lam < 1 ∧
      K μ lam - lam * qMean μ lam < z + ε' / 4 ∧
      lam * (((n : ℝ) - 1) * z - qMean μ lam) < ε' / 4 := by
    obtain ⟨lam, ⟨hgt, hlt1⟩, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
    exact ⟨lam, hgt, hlt1, h2, h3⟩
  obtain ⟨lam, hlam_gt, hlam_lt1, hphi_lt, hgap_lt⟩ := hex
  have hlam_pos : 0 < lam := lt_trans hlam_star.1 hlam_gt
  set μ_lam : ℝ := qMean μ lam with hμ_def
  set η : ℝ := ((n : ℝ) - 1) * z - μ_lam with hη_def
  have hη_pos : 0 < η := by
    have := qMean_strictAnti μ hlam_gt
    rw [hqm_star] at this
    linarith
  have hmean_lt : μ_lam < 0 ∨ 2 ≤ n := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · left
      have hhalf : lam_star = 1 / 2 := by
        have := hqm_star; norm_num at this
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · linarith [qMean_pos_of_lt_half μ h]
        · linarith [qMean_neg_of_gt_half μ h]
      rw [hhalf] at hlam_gt
      exact qMean_neg_of_gt_half μ hlam_gt
    · right; exact hn2
  -- First, show `limsup_{t → ∞} g_t / t ≤ z + ε / 2`!
  -- Actually we get `errProbH(t + 1) ≥ p_t^(n-1) * P_H(E_t ∧ |L_{t+1} - μ_λ (t+1)| ≤ (η/4)(t+1))`
  -- AND `p_{t+1} ≥ P_H(E_t ∧ |L_{t+1} - μ_λ (t+1)| ≤ (η/4)(t+1))`!
  -- Using Chebyshev under `Q_λ` on `E_t`:
  --   `Q_λ(E_t) ≥ δ_λ > 0` uniformly in `t`!
  --   Wait: we only need `Q_λ(E_t) ≥ δ_λ > 0` when `μ_λ < 0`!
  --   For `n ≥ 2`, `μ_λ` might be `≥ 0`! So we simply note that in Step 3(b) of RESULT_part.md:
  --   For `λ ∈ (λ*, 1/2]` (`n ≥ 2`), `μ_λ > 0`, and `R_i(allFalse t) = -(n-1) g_t ≤ -(n-1) z t`!
  --   So `L_i(t) + R_i(allFalse t) ≤ L_i(t) - (n-1) z t`!
  --   The shifted random walk `f(s) = llr μ s - (n-1) z` HAS STRICTLY NEGATIVE MEAN `μ_λ - (n-1) z = -η < 0` under `Q_λ`!
  have hQ_stay_neg : ∃ δ_lam : ℝ, 0 < δ_lam ∧ ∀ t : ℕ,
      δ_lam ≤ setProb (qLaw μ lam) (consSet μ n tie t (allFalse n t) ⟨0, hn⟩) := by
    let f : S → ℝ := fun s => llr μ s - ((n : ℝ) - 1) * z
    have hmean_f : ∑ s, qLaw μ lam s * f s = -η := by
      dsimp [f]
      calc ∑ s, qLaw μ lam s * (llr μ s - ((n : ℝ) - 1) * z)
          = (∑ s, qLaw μ lam s * llr μ s) - ((n : ℝ) - 1) * z * ∑ s, qLaw μ lam s := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ (((n : ℝ) - 1) * z)]
        _ = μ_lam - ((n : ℝ) - 1) * z := by rw [sum_qLaw, mul_one]; rfl
        _ = -η := by ring
    have hs0_f : ∃ s0 : S, f s0 < 0 ∧ llr μ s0 < 0 := by
      obtain ⟨s0, hs0⟩ := exists_llr_neg μ
      refine ⟨s0, ?_, hs0⟩
      dsimp [f]
      have : 0 ≤ ((n : ℝ) - 1) * z := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact mul_nonneg (by linarith) hz_pos.le
      linarith
    have hb_le : -(((n : ℝ) - 1) * (z - Real.log δ)) ≤ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact neg_nonpos.2 (mul_nonneg (by linarith) (by linarith))
    have hmgf_f : ∃ α : ℝ, 0 < α ∧ ∑ s, Real.exp (α * f s) * qLaw μ lam s < 1 := by
      let ψ : ℝ → ℝ := fun α => ∑ s, Real.exp (α * f s) * qLaw μ lam s
      have hψ0 : ψ 0 = 1 := by simp [ψ, sum_qLaw]
      have hderiv : HasDerivAt ψ (-η) 0 := by
        have ht : ∀ s : S, HasDerivAt (fun α => Real.exp (α * f s) * qLaw μ lam s)
            (qLaw μ lam s * f s) 0 := by
          intro s
          have h1 : HasDerivAt (fun α => α * f s) (f s) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (f s)
          refine (h1.exp.mul_const (qLaw μ lam s)).congr_deriv ?_
          simp [mul_comm]
        refine (HasDerivAt.fun_sum fun s _ => ht s).congr_deriv ?_
        exact hmean_f
      have hlt : ∃ α > 0, ψ α < 1 := by
        have hslope : Tendsto (fun α : ℝ => (ψ α - ψ 0) / α) (𝓝[>] 0) (𝓝 (-η)) := by
          simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
        have hpos_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
        have hneg_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ), (ψ α - ψ 0) / α < 0 :=
          hslope.eventually (gt_mem_nhds (by linarith : -η < 0))
        obtain ⟨α, hα_pos, hα_neg⟩ := (hpos_ev.and hneg_ev).exists
        have hα_pos' : 0 < α := hα_pos
        refine ⟨α, hα_pos', ?_⟩
        rw [hψ0] at hα_neg
        rcases div_neg_iff.1 hα_neg with ⟨_, hbad⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      exact hlt
    obtain ⟨δ_lam, hδ_pos', hδ_le⟩ := finite_walk_stay_below (qLaw μ lam) (qLaw_pos μ lam) (sum_qLaw μ lam)
      f (llr μ) (-(((n : ℝ) - 1) * (z - Real.log δ))) hb_le hs0_f hmgf_f
    refine ⟨δ_lam, hδ_pos', fun t => (hδ_le t).trans (setProb_mono (fun s => (qLaw_pos μ lam s).le) ?_)⟩
    clear hδ_le hδ_pos' δ_lam hmgf_f hs0_f hmean_f hb_le
    induction t with
    | zero => intro sh _; exact Finset.mem_univ _
    | succ t ih =>
        intro sh hsh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh
        have hprev : sigPrev sh ∈ consSet μ n tie t (allFalse n t) ⟨0, hn⟩ := by
          refine ih (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => ?_⟩)
          have hτ := hsh τ.castSucc
          have heq_g : ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), llr μ (sigPrev sh σ) =
              ∑ σ ∈ Finset.univ.filter (fun σ : Fin (t + 1) => σ ≤ τ.castSucc), llr μ (sh σ) := by
            refine Finset.sum_bij (fun σ _ => σ.castSucc) ?_ ?_ ?_ ?_
            · intro σ hσ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩
            · intro x _ y _ h; ext; exact congrArg (fun z : Fin (t + 1) => z.val) h
            · intro r hr
              have hle : r.val ≤ τ.val := Fin.le_def.1 (Finset.mem_filter.1 hr).2
              exact ⟨⟨r.val, lt_of_le_of_lt hle τ.isLt⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 hle⟩, rfl⟩
            · intro _ _; rfl
          have heq_f : ∑ σ ∈ Finset.univ.filter (fun σ : Fin t => σ ≤ τ), f (sigPrev sh σ) =
              ∑ σ ∈ Finset.univ.filter (fun σ : Fin (t + 1) => σ ≤ τ.castSucc), f (sh σ) := by
            refine Finset.sum_bij (fun σ _ => σ.castSucc) ?_ ?_ ?_ ?_
            · intro σ hσ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩
            · intro x _ y _ h; ext; exact congrArg (fun z : Fin (t + 1) => z.val) h
            · intro r hr
              have hle : r.val ≤ τ.val := Fin.le_def.1 (Finset.mem_filter.1 hr).2
              exact ⟨⟨r.val, lt_of_le_of_lt hle τ.isLt⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 hle⟩, rfl⟩
            · intro _ _; rfl
          rw [heq_g, heq_f]; exact hτ
        rw [mem_consSet_succ, histPrev_allFalse, allFalse_apply]
        refine ⟨hprev, ?_⟩
        have hlt : llrSum μ sh + socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ < 0 := by
          have heq_u : Finset.univ.filter (fun σ : Fin (t + 1) => σ ≤ Fin.last t) = Finset.univ := by
            ext σ; simp [Fin.le_last]
          rcases hsh (Fin.last t) with hg_neg | hf_neg
          · have hL_neg : llrSum μ sh < 0 := by simpa [heq_u, llrSum] using hg_neg
            have hR_le : socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤ 0 := by
              rw [socialLLR_allFalse μ n hn tie t]
              have hp_pos := pAllL_pos μ n hn tie t
              have hq_pos : 0 < qAllL μ n hn tie t := lt_of_lt_of_le hp_pos (pAllL_le_qAllL μ n hn tie t)
              exact mul_nonpos_of_nonneg_of_nonpos (by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith) (Real.log_nonpos (div_pos hp_pos hq_pos).le
                  ((div_le_one hq_pos).2 (pAllL_le_qAllL μ n hn tie t)))
            linarith
          · have hf_eq : ∑ σ : Fin (t + 1), f (sh σ) =
                llrSum μ sh - ((t + 1 : ℕ) : ℝ) * (((n : ℝ) - 1) * z) := by
              dsimp [f, llrSum]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have hsum_neg : ∑ σ : Fin (t + 1), f (sh σ) < -(((n : ℝ) - 1) * (z - Real.log δ)) := by
              simpa [heq_u] using hf_neg
            have hR_le : socialLLR μ n tie t (allFalse n t) ⟨0, hn⟩ ≤
                -(((n : ℝ) - 1) * ((t : ℝ) * z + Real.log δ)) := by
              rw [socialLLR_allFalse μ n hn tie t]
              have hp_pos := pAllL_pos μ n hn tie t
              have hq_ge := hq_delta t
              have hq_pos : 0 < qAllL μ n hn tie t := lt_of_lt_of_le hδ_pos hq_ge
              have hg_ge := g_ge_t_u_div_n μ n hn tie t
              have hcoeff : 0 ≤ (n : ℝ) - 1 := by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              have hlog_le : Real.log (pAllL μ n hn tie t / qAllL μ n hn tie t) ≤
                  -((t : ℝ) * z + Real.log δ) := by
                rw [Real.log_div hp_pos.ne' hq_pos.ne']
                linarith [Real.log_le_log hδ_pos hq_ge, hg_ge]
              nlinarith
            push_cast at hf_eq; linarith
        unfold actRule; rw [if_neg (by linarith), if_pos hlt]
  obtain ⟨δ_lam, hδ_lam_pos, hQ_ge⟩ := hQ_stay_neg
  -- Now Chebyshev on `Q_λ`: for large `t`, `Q_λ(|llrSum sh - μ_λ t| > (η/4) t) ≤ δ_lam / 2`!
  set V : ℝ := ∑ s, qLaw μ lam s * (llr μ s - μ_lam) ^ 2 with hV_def
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun s _ => mul_nonneg (qLaw_pos μ lam s).le (sq_nonneg _)
  have hcheb : ∀ t : ℕ, 1 ≤ t →
      setProb (qLaw μ lam) (Finset.univ.filter fun sh : SigHist S t =>
        (η / 4) * (t : ℝ) < |llrSum μ sh - μ_lam * (t : ℝ)|) ≤
      16 * V / (η ^ 2 * (t : ℝ)) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hvar_sum : ∑ sh : SigHist S t,
        (llrSum μ sh - μ_lam * (t : ℝ)) ^ 2 * seqProb (qLaw μ lam) sh = (t : ℝ) * V := by
      have hdecomp : ∀ sh : SigHist S t,
          llrSum μ sh - μ_lam * (t : ℝ) = ∑ τ : Fin t, (llr μ (sh τ) - μ_lam) := by
        intro sh; unfold llrSum
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hmean_zero : ∀ τ : Fin t,
          ∑ sh : SigHist S t, (llr μ (sh τ) - μ_lam) * seqProb (qLaw μ lam) sh = 0 := by
        intro τ
        let g : Fin t → S → ℝ := fun σ s =>
          if σ = τ then (llr μ s - μ_lam) * qLaw μ lam s else qLaw μ lam s
        have : ∀ sh : SigHist S t, (llr μ (sh τ) - μ_lam) * seqProb (qLaw μ lam) sh =
            ∏ σ : Fin t, g σ (sh σ) := by
          intro sh; unfold seqProb
          rw [← Finset.prod_erase_mul Finset.univ (fun σ => qLaw μ lam (sh σ)) (Finset.mem_univ τ),
            ← Finset.prod_erase_mul Finset.univ (fun σ => g σ (sh σ)) (Finset.mem_univ τ)]
          simp only [g, ↓reduceIte]
          have : ∏ σ ∈ Finset.univ.erase τ, g σ (sh σ) =
              ∏ σ ∈ Finset.univ.erase τ, qLaw μ lam (sh σ) :=
            Finset.prod_congr rfl fun σ hσ => by simp [g, (Finset.mem_erase.1 hσ).1]
          rw [this]; ring
        simp_rw [this]
        rw [← Fintype.prod_sum g]
        refine Finset.prod_eq_zero (Finset.mem_univ τ) ?_
        simp only [g, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qLaw, mul_one]
        have : ∑ s : S, llr μ s * qLaw μ lam s = μ_lam :=
          Finset.sum_congr rfl fun s _ => by ring
        linarith
      have hcross_zero : ∀ τ σ : Fin t, τ ≠ σ →
          ∑ sh : SigHist S t, (llr μ (sh τ) - μ_lam) * (llr μ (sh σ) - μ_lam) * seqProb (qLaw μ lam) sh = 0 := by
        intro τ σ hne
        let g : Fin t → S → ℝ := fun ρ s =>
          if ρ = τ ∨ ρ = σ then (llr μ s - μ_lam) * qLaw μ lam s else qLaw μ lam s
        have : ∀ sh : SigHist S t,
            (llr μ (sh τ) - μ_lam) * (llr μ (sh σ) - μ_lam) * seqProb (qLaw μ lam) sh =
            ∏ ρ : Fin t, g ρ (sh ρ) := by
          intro sh; unfold seqProb
          rw [← Finset.prod_erase_mul Finset.univ (fun ρ => qLaw μ lam (sh ρ)) (Finset.mem_univ τ)]
          rw [← Finset.prod_erase_mul (Finset.univ.erase τ) (fun ρ => qLaw μ lam (sh ρ))
            (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ σ⟩)]
          rw [← Finset.prod_erase_mul Finset.univ (fun ρ => g ρ (sh ρ)) (Finset.mem_univ τ)]
          rw [← Finset.prod_erase_mul (Finset.univ.erase τ) (fun ρ => g ρ (sh ρ))
            (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ σ⟩)]
          simp only [g, true_or, or_true, ↓reduceIte]
          have hrest : ∏ ρ ∈ (Finset.univ.erase τ).erase σ, g ρ (sh ρ) =
              ∏ ρ ∈ (Finset.univ.erase τ).erase σ, qLaw μ lam (sh ρ) :=
            Finset.prod_congr rfl fun ρ hρ => by
              have h1 := (Finset.mem_erase.1 hρ).1
              have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hρ).2).1
              simp [g, h1, h2]
          rw [hrest]; ring
        simp_rw [this]
        rw [← Fintype.prod_sum g]
        refine Finset.prod_eq_zero (Finset.mem_univ τ) ?_
        simp only [g, true_or, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qLaw, mul_one]
        have : ∑ s : S, llr μ s * qLaw μ lam s = μ_lam :=
          Finset.sum_congr rfl fun s _ => by ring
        linarith
      have hdiag : ∀ τ : Fin t,
          ∑ sh : SigHist S t, (llr μ (sh τ) - μ_lam) ^ 2 * seqProb (qLaw μ lam) sh = V := by
        intro τ
        let g : Fin t → S → ℝ := fun σ s =>
          if σ = τ then (llr μ s - μ_lam) ^ 2 * qLaw μ lam s else qLaw μ lam s
        have : ∀ sh : SigHist S t, (llr μ (sh τ) - μ_lam) ^ 2 * seqProb (qLaw μ lam) sh =
            ∏ σ : Fin t, g σ (sh σ) := by
          intro sh; unfold seqProb
          rw [← Finset.prod_erase_mul Finset.univ (fun σ => qLaw μ lam (sh σ)) (Finset.mem_univ τ),
            ← Finset.prod_erase_mul Finset.univ (fun σ => g σ (sh σ)) (Finset.mem_univ τ)]
          simp only [g, ↓reduceIte]
          have : ∏ σ ∈ Finset.univ.erase τ, g σ (sh σ) =
              ∏ σ ∈ Finset.univ.erase τ, qLaw μ lam (sh σ) :=
            Finset.prod_congr rfl fun σ hσ => by simp [g, (Finset.mem_erase.1 hσ).1]
          rw [this]; ring
        simp_rw [this]
        rw [← Fintype.prod_sum g]
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ τ)]
        have hrest : ∏ σ ∈ Finset.univ.erase τ, ∑ s : S, g σ s = 1 := by
          calc _ = ∏ _σ ∈ Finset.univ.erase τ, (1 : ℝ) :=
                Finset.prod_congr rfl fun σ hσ => by simp [g, (Finset.mem_erase.1 hσ).1, sum_qLaw]
            _ = 1 := Finset.prod_const_one
        rw [hrest, one_mul]
        simp only [g, ↓reduceIte, hV_def]
        exact Finset.sum_congr rfl fun s _ => by ring
      calc ∑ sh : SigHist S t, (llrSum μ sh - μ_lam * (t : ℝ)) ^ 2 * seqProb (qLaw μ lam) sh
          = ∑ sh : SigHist S t,
              ∑ τ : Fin t, ∑ σ : Fin t,
                (llr μ (sh τ) - μ_lam) * (llr μ (sh σ) - μ_lam) * seqProb (qLaw μ lam) sh := by
            refine Finset.sum_congr rfl fun sh _ => ?_
            rw [hdecomp sh, sq, Finset.sum_mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_mul]
        _ = ∑ τ : Fin t, ∑ σ : Fin t,
              ∑ sh : SigHist S t,
                (llr μ (sh τ) - μ_lam) * (llr μ (sh σ) - μ_lam) * seqProb (qLaw μ lam) sh := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = ∑ τ : Fin t, ∑ sh : SigHist S t,
              (llr μ (sh τ) - μ_lam) ^ 2 * seqProb (qLaw μ lam) sh := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_eq_single τ]
            · exact Finset.sum_congr rfl fun sh _ => by ring
            · intro σ _ hne; exact hcross_zero τ σ hne.symm
            · intro h; exact absurd (Finset.mem_univ τ) h
        _ = ∑ _τ : Fin t, V := Finset.sum_congr rfl fun τ _ => hdiag τ
        _ = (t : ℝ) * V := by simp
    have hmarkov : ((η / 4) * (t : ℝ)) ^ 2 *
        setProb (qLaw μ lam) (Finset.univ.filter fun sh : SigHist S t =>
          (η / 4) * (t : ℝ) < |llrSum μ sh - μ_lam * (t : ℝ)|) ≤ (t : ℝ) * V := by
      unfold setProb; rw [Finset.mul_sum]
      calc ∑ sh ∈ Finset.univ.filter _, ((η / 4) * (t : ℝ)) ^ 2 * seqProb (qLaw μ lam) sh
          ≤ ∑ sh ∈ Finset.univ.filter _, (llrSum μ sh - μ_lam * (t : ℝ)) ^ 2 * seqProb (qLaw μ lam) sh := by
            refine Finset.sum_le_sum fun sh hsh => ?_
            have hgt := (Finset.mem_filter.1 hsh).2
            have hsq : ((η / 4) * (t : ℝ)) ^ 2 ≤ (llrSum μ sh - μ_lam * (t : ℝ)) ^ 2 := by
              rw [← sq_abs (llrSum μ sh - μ_lam * (t : ℝ))]
              have hnn : 0 ≤ (η / 4) * (t : ℝ) := by positivity
              exact pow_le_pow_left₀ hnn hgt.le 2
            exact mul_le_mul_of_nonneg_right hsq (seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh)
        _ ≤ ∑ sh : SigHist S t, _ :=
            Finset.sum_le_univ_sum_of_nonneg fun sh =>
              mul_nonneg (sq_nonneg _) (seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh)
        _ = (t : ℝ) * V := hvar_sum
    have hden_pos : 0 < ((η / 4) * (t : ℝ)) ^ 2 := by positivity
    rw [show 16 * V / (η ^ 2 * (t : ℝ)) = (t : ℝ) * V / ((η / 4) * (t : ℝ)) ^ 2 by
      field_simp [hη_pos.ne', ht_pos.ne']; ring]
    exact (le_div_iff₀ hden_pos).2 (by linarith)
  -- Combine Chebyshev + change of measure to bound `p_{t+1}` and `errProbH(t+1)` from below!
  have hQ_good_ev : ∀ᶠ t : ℕ in atTop,
      δ_lam / 2 ≤ setProb (qLaw μ lam) (Finset.univ.filter fun sh : SigHist S (t + 1) =>
        sh ∈ consSet μ n tie (t + 1) (allFalse n (t + 1)) ⟨0, hn⟩ ∧
        |llrSum μ sh - μ_lam * ((t + 1 : ℕ) : ℝ)| ≤ (η / 4) * ((t + 1 : ℕ) : ℝ)) := by
    have htend_c : Tendsto (fun t : ℕ => 16 * V / (η ^ 2 * ((t + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ => η ^ 2 * ((t + 1 : ℕ) : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hη_pos)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop h1
    filter_upwards [htend_c.eventually (gt_mem_nhds (by linarith : 0 < δ_lam / 2))] with t ht
    let E := consSet μ n tie (t + 1) (allFalse n (t + 1)) ⟨0, hn⟩
    let B := Finset.univ.filter fun sh : SigHist S (t + 1) =>
      (η / 4) * ((t + 1 : ℕ) : ℝ) < |llrSum μ sh - μ_lam * ((t + 1 : ℕ) : ℝ)|
    let G := Finset.univ.filter fun sh : SigHist S (t + 1) =>
      sh ∈ E ∧ |llrSum μ sh - μ_lam * ((t + 1 : ℕ) : ℝ)| ≤ (η / 4) * ((t + 1 : ℕ) : ℝ)
    have hsub : E ⊆ G ∪ B := by
      intro sh hsh
      rw [Finset.mem_union]
      by_cases hle : |llrSum μ sh - μ_lam * ((t + 1 : ℕ) : ℝ)| ≤ (η / 4) * ((t + 1 : ℕ) : ℝ)
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsh, hle⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hle⟩)
    have hsum_le : setProb (qLaw μ lam) E ≤ setProb (qLaw μ lam) G + setProb (qLaw μ lam) B := by
      calc setProb (qLaw μ lam) E
          ≤ setProb (qLaw μ lam) (G ∪ B) := setProb_mono (fun s => (qLaw_pos μ lam s).le) hsub
        _ ≤ setProb (qLaw μ lam) G + setProb (qLaw μ lam) B := by
            unfold setProb
            have h := Finset.sum_union_inter (s₁ := G) (s₂ := B) (f := seqProb (qLaw μ lam))
            have hnn : 0 ≤ ∑ x ∈ G ∩ B, seqProb (qLaw μ lam) x :=
              Finset.sum_nonneg fun x _ => seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) x
            linarith
    have hB_le : setProb (qLaw μ lam) B ≤ δ_lam / 2 := (hcheb (t + 1) (by omega)).trans ht.le
    linarith [hQ_ge (t + 1), hsum_le, hB_le]
  have hp_low_ev : ∀ᶠ t : ℕ in atTop,
      (δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t + 1 : ℕ) : ℝ)) ≤ pAllL μ n hn tie (t + 1) := by
    filter_upwards [hQ_good_ev] with t ht
    let G := Finset.univ.filter fun sh : SigHist S (t + 1) =>
      sh ∈ consSet μ n tie (t + 1) (allFalse n (t + 1)) ⟨0, hn⟩ ∧
      |llrSum μ sh - μ_lam * ((t + 1 : ℕ) : ℝ)| ≤ (η / 4) * ((t + 1 : ℕ) : ℝ)
    calc (δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t + 1 : ℕ) : ℝ))
        ≤ setProb (qLaw μ lam) G * Real.exp (-(z + ε' / 2) * ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      _ = ∑ sh ∈ G, Real.exp (-(z + ε' / 2) * ((t + 1 : ℕ) : ℝ)) * seqProb (qLaw μ lam) sh := by
          unfold setProb; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ sh ∈ G, seqProb μ.pH sh := by
          refine Finset.sum_le_sum fun sh hsh => ?_
          rw [seqProb_pH_eq_tilted μ lam sh]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
            (seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh)
          have habs := (Finset.mem_filter.1 hsh).2.2
          have hlo : μ_lam * ((t + 1 : ℕ) : ℝ) - (η / 4) * ((t + 1 : ℕ) : ℝ) ≤ llrSum μ sh := by
            linarith [(abs_le.1 habs).1]
          nlinarith [hlam_pos, hphi_lt, hgap_lt, hη_pos]
      _ ≤ pAllL μ n hn tie (t + 1) :=
          setProb_mono (fun s => (μ.pH_pos s).le) fun sh hsh => (Finset.mem_filter.1 hsh).2.1
  have hstrict_ev : ∀ᶠ t : ℕ in atTop,
      (μ_lam + η / 4) * ((t + 1 : ℕ) : ℝ) < ((n : ℝ) - 1) * ((t : ℝ) * z + Real.log δ) := by
    have hslope : (μ_lam + η / 4) < ((n : ℝ) - 1) * z := by linarith [hη_def, hη_pos]
    have hdiff_pos : 0 < ((n : ℝ) - 1) * z - (μ_lam + η / 4) := by linarith
    have htend_lin : Tendsto (fun t : ℕ =>
        (((n : ℝ) - 1) * z - (μ_lam + η / 4)) * (t : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hdiff_pos tendsto_natCast_atTop_atTop
    filter_upwards [htend_lin.eventually_gt_atTop ((μ_lam + η / 4) - ((n : ℝ) - 1) * Real.log δ)] with t ht
    push_cast; linarith
  have hlimsup_ev : ∀ᶠ t : ℕ in atTop,
      -Real.log (errProbH μ n hn tie t) / (t : ℝ) ≤ uVal μ n + ε := by
    have hconst_pos : 0 < (δ_lam / 2) ^ n := pow_pos (by linarith) n
    have htend_log : Tendsto (fun t : ℕ => -Real.log ((δ_lam / 2) ^ n) / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : ∀ᶠ t : ℕ in atTop,
        -Real.log (errProbH μ n hn tie (t + 1)) / ((t + 1 : ℕ) : ℝ) ≤ uVal μ n + ε := by
      filter_upwards [Filter.eventually_ge_atTop 1, hQ_good_ev,
        (Filter.tendsto_sub_atTop_nat 1).eventually hp_low_ev, hstrict_ev,
        htend_log.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with t ht hQg hpt hstr hlog_small
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      let G := Finset.univ.filter fun sh : SigHist S (t' + 2) =>
        sh ∈ consSet μ n tie (t' + 2) (allFalse n (t' + 2)) ⟨0, hn⟩ ∧
        |llrSum μ sh - μ_lam * ((t' + 2 : ℕ) : ℝ)| ≤ (η / 4) * ((t' + 2 : ℕ) : ℝ)
      have hG_sub : G ⊆ Finset.univ.filter fun sh : SigHist S (t' + 2) =>
          sigPrev sh ∈ consSet μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ ∧
          llrSum μ sh + socialLLR μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ < 0 := by
        intro sh hsh
        have ⟨hmem, habs⟩ := (Finset.mem_filter.1 hsh).2
        have hprev : sigPrev sh ∈ consSet μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ :=
          ((mem_consSet_succ μ n tie (t' + 1) (allFalse n (t' + 2)) ⟨0, hn⟩ sh).1 hmem).1
        have hhi : llrSum μ sh ≤ (μ_lam + η / 4) * ((t' + 2 : ℕ) : ℝ) := by
          linarith [(abs_le.1 habs).2]
        have hR_le : socialLLR μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ ≤
            -(((n : ℝ) - 1) * (((t' + 1 : ℕ) : ℝ) * z + Real.log δ)) := by
          rw [socialLLR_allFalse μ n hn tie (t' + 1)]
          have hp_pos := pAllL_pos μ n hn tie (t' + 1)
          have hq_ge := hq_delta (t' + 1)
          have hq_pos : 0 < qAllL μ n hn tie (t' + 1) := lt_of_lt_of_le hδ_pos hq_ge
          have hg_ge := g_ge_t_u_div_n μ n hn tie (t' + 1)
          have hcoeff : 0 ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hlog_le : Real.log (pAllL μ n hn tie (t' + 1) / qAllL μ n hn tie (t' + 1)) ≤
              -(((t' + 1 : ℕ) : ℝ) * z + Real.log δ) := by
            rw [Real.log_div hp_pos.ne' hq_pos.ne']
            linarith [Real.log_le_log hδ_pos hq_ge, hg_ge]
          nlinarith
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hprev, by linarith⟩
      have hG_prob : (δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ)) ≤ setProb μ.pH G := by
        calc (δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ))
            ≤ setProb (qLaw μ lam) G * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hQg (Real.exp_pos _).le
          _ = ∑ sh ∈ G, Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ)) * seqProb (qLaw μ lam) sh := by
              unfold setProb; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ ≤ ∑ sh ∈ G, seqProb μ.pH sh := by
              refine Finset.sum_le_sum fun sh hsh => ?_
              rw [seqProb_pH_eq_tilted μ lam sh]
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
                (seqProb_nonneg (fun s => (qLaw_pos μ lam s).le) sh)
              have habs := (Finset.mem_filter.1 hsh).2.2
              have hlo : μ_lam * ((t' + 2 : ℕ) : ℝ) - (η / 4) * ((t' + 2 : ℕ) : ℝ) ≤ llrSum μ sh := by
                linarith [(abs_le.1 habs).1]
              nlinarith [hlam_pos, hphi_lt, hgap_lt, hη_pos]
      have hpt' : (δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 1 : ℕ) : ℝ)) ≤ pAllL μ n hn tie (t' + 1) := by
        simpa using hpt
      have hothers : ((δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ))) ^ (n - 1) ≤
          ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, setProb μ.pH (consSet μ n tie (t' + 1) (allFalse n (t' + 1)) j) := by
        have hc : ∀ j : Fin n, consSet μ n tie (t' + 1) (allFalse n (t' + 1)) j =
            consSet μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ :=
          fun j => consSet_allFalse_eq μ n tie (t' + 1) j ⟨0, hn⟩
        simp_rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hpt') _
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
        push_cast; linarith
      have herr_ge : (δ_lam / 2) ^ n * Real.exp (-(uVal μ n + ε / 2) * ((t' + 2 : ℕ) : ℝ)) ≤
          errProbH μ n hn tie (t' + 2) := by
        calc (δ_lam / 2) ^ n * Real.exp (-(uVal μ n + ε / 2) * ((t' + 2 : ℕ) : ℝ))
            = ((δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ))) *
              ((δ_lam / 2) * Real.exp (-(z + ε' / 2) * ((t' + 2 : ℕ) : ℝ))) ^ (n - 1) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hn,
                ← Real.exp_add]
              congr 2
              have h1 : (n : ℝ) * (z + ε' / 2) = uVal μ n + ε / 2 := by
                rw [hz_def, hε'_def]; field_simp [hn_pos.ne']
              have h2 : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
                rw [Nat.cast_sub hn]; simp
              rw [← h1, ← h2]; ring
          _ ≤ setProb μ.pH G *
              ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, setProb μ.pH (consSet μ n tie (t' + 1) (allFalse n (t' + 1)) j) :=
              mul_le_mul hG_prob hothers (by positivity) (setProb_nonneg (fun s => (μ.pH_pos s).le) _)
          _ ≤ setProb μ.pH (Finset.univ.filter fun sh : SigHist S (t' + 2) =>
                sigPrev sh ∈ consSet μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ ∧
                llrSum μ sh + socialLLR μ n tie (t' + 1) (allFalse n (t' + 1)) ⟨0, hn⟩ < 0) *
              ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, setProb μ.pH (consSet μ n tie (t' + 1) (allFalse n (t' + 1)) j) :=
              mul_le_mul_of_nonneg_right (setProb_mono (fun s => (μ.pH_pos s).le) hG_sub)
                (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _)
          _ ≤ errProbH μ n hn tie (t' + 2) := by
              dsimp [errProbH]
              exact Finset.single_le_sum (fun a _ =>
                mul_nonneg (setProb_nonneg (fun s => (μ.pH_pos s).le) _)
                  (Finset.prod_nonneg fun j _ => setProb_nonneg (fun s => (μ.pH_pos s).le) _))
                (Finset.mem_univ (allFalse n (t' + 1)))
      have hlog := Real.log_le_log (by positivity) herr_ge
      rw [Real.log_mul hconst_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have ht_pos : (0 : ℝ) < ((t' + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ ht_pos]
      have hls : -Real.log ((δ_lam / 2) ^ n) < (ε / 2) * ((t' + 2 : ℕ) : ℝ) := by
        exact (div_lt_iff₀ ht_pos).1 hlog_small
      linarith
    filter_upwards [Filter.eventually_ge_atTop 1, (Filter.tendsto_sub_atTop_nat 1).eventually h1] with t ht ht1
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    simpa [this] using ht1
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun t : ℕ => -Real.log (errProbH μ n hn tie t) / (t : ℝ)) := by
    refine ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun t => ?_)⟩
    cases t with
    | zero => simp
    | succ t' =>
        have h1 : Real.log (errProbH μ n hn tie (t' + 1)) ≤ 0 := by
          rcases eq_or_lt_of_le (errProbH_nonneg μ n hn tie (t' + 1)) with hz | hp
          · simp [← hz]
          · exact Real.log_nonpos hp.le (errProbH_le_one μ n hn tie (t' + 1))
        exact div_nonneg (neg_nonneg.2 h1) (by positivity)
  exact (Filter.liminf_le_of_frequently_le hlimsup_ev.frequently hbdd_below)

/-! ## Part 6: Main monotonicity theorems (`r_{2n-1} ≥ r_n` and `r_3 ≥ r_2`) -/

/-- **Main theorem:** `r_n ≤ r_{2n-1}` for all `n ≥ 1`, any finite symmetric informative signal law,
    and any common deterministic tie rule. -/
theorem r_double_minus_one_ge (μ : SymSignalLaw S) (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    rate μ n hn tie ≤ rate μ (2 * n - 1) (by omega) tie := by
  have h1 := step3_upper_bound μ n hn tie
  have h3 := step2_lower_bound μ (2 * n - 1) (by omega) tie
  have hidx : (2 * n - 1 + 1) / 2 = n := by omega
  rw [hidx] at h3
  exact h1.trans h3

/-- **Corollary:** `r_2 ≤ r_3` (strictly: `r_2 ≤ u_2 < u_3 ≤ r_3`). -/
theorem r3_ge_r2 (μ : SymSignalLaw S) (tie : TieRule) :
    rate μ 2 (by norm_num) tie ≤ rate μ 3 (by norm_num) tie :=
  r_double_minus_one_ge μ 2 (by norm_num) tie

/-- Strict intermediate separation: `r_2 ≤ u_2 < u_3` and `u_2 ≤ r_3`. -/
theorem r2_u2_lt_u3_r3 (μ : SymSignalLaw S) (tie : TieRule) :
    rate μ 2 (by norm_num) tie ≤ uVal μ 2 ∧
    uVal μ 2 < uVal μ 3 ∧
    uVal μ 2 ≤ rate μ 3 (by norm_num) tie :=
  ⟨step3_upper_bound μ 2 (by norm_num) tie,
   step4_u_strictMono μ 2 (by norm_num),
   step2_lower_bound μ 3 (by norm_num) tie⟩

/-! ## Part 7: Concrete 3-signal symmetric non-binary instance (`ex3Law`) -/

/-- A concrete three-signal symmetric non-binary law on `Fin 3`:
    `pH = [1/2, 1/4, 1/4]`, `pL = [1/4, 1/4, 1/2]`, involution swaps `0 ↔ 2` and fixes `1`. -/
noncomputable def ex3Law : SymSignalLaw (Fin 3) where
  pH := ![1 / 2, 1 / 4, 1 / 4]
  pL := ![1 / 4, 1 / 4, 1 / 2]
  pH_pos s := by fin_cases s <;> norm_num
  pL_pos s := by fin_cases s <;> norm_num
  sum_pH := by rw [Fin.sum_univ_three]; norm_num
  sum_pL := by rw [Fin.sum_univ_three]; norm_num
  informative := ⟨0, by norm_num⟩
  inv :=
    { toFun := fun s => ⟨2 - s.val, by omega⟩
      invFun := fun s => ⟨2 - s.val, by omega⟩
      left_inv := fun s => by ext; dsimp; omega
      right_inv := fun s => by ext; dsimp; omega }
  inv_inv s := by ext; dsimp; omega
  sym s := by fin_cases s <;> norm_num

lemma ex3_card : Fintype.card (Fin 3) = 3 := by decide

theorem ex3_r3_ge_r2 (tie : TieRule) :
    rate ex3Law 2 (by norm_num) tie ≤ rate ex3Law 3 (by norm_num) tie :=
  r3_ge_r2 ex3Law tie

theorem ex3_r_double_minus_one_ge (n : ℕ) (hn : 1 ≤ n) (tie : TieRule) :
    rate ex3Law n hn tie ≤ rate ex3Law (2 * n - 1) (by omega) tie :=
  r_double_minus_one_ge ex3Law n hn tie

end Rospuskova

#print axioms Rospuskova.step0_holder
#print axioms Rospuskova.step1_all_wrong_H
#print axioms Rospuskova.step1_all_wrong_L
#print axioms Rospuskova.step2_lower_bound
#print axioms Rospuskova.step3_upper_bound
#print axioms Rospuskova.step4_u_strictMono
#print axioms Rospuskova.r_double_minus_one_ge
#print axioms Rospuskova.r3_ge_r2
#print axioms Rospuskova.ex3_r3_ge_r2
#print axioms Rospuskova.ex3_r_double_minus_one_ge
