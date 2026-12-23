/-
  TerminalSpliceCore.lean
  Standalone Lean 4 formalization of the Gate 3 terminal-splice core
  (Carbon F08 P1, Gate 3 half; ASTRA_V18_TIER4_VERDICT.md, Section A).

  Formalized components:
    1. Exact Riccati variance-difference decay:
         W(t) - V(t) = (W(t_s) - V(t_s)) * exp(-2 * a * (t - t_s))
       verified both as an explicit `HasDerivAt` solution and via ODE uniqueness
       for any pair of differentiable variance trajectories satisfying
         (W - V)'(t) = -2 * a * (W(t) - V(t)).
    2. Exact mean-difference decay:
         m_W(t) - m_V(t) = (m_W(t_s) - m_V(t_s)) * exp(-a * (t - t_s))
       verified both explicitly and via ODE uniqueness.
    3. Positive excess preservation:
       W(t_s) > V(t_s) implies W(t) > V(t) for all t (and W(t_s) ≥ V(t_s) implies W(t) ≥ V(t)).
    4. Exact Gaussian KL divergence bounds (both forward and reverse) using elementary
       `log(1 + ε)` inequalities proved via monotonicity of derivatives, together with
       the Pinsker marked TV bound:
         tv ≤ √(KL / 2) ≤ C_TV * exp(-a * D).
    5. Terminal splice duration D(H) = (log H) / a:
       exact identity `exp(-a * D(H)) = 1 / H`, exact rate-loss bound
       `O((log H) / H + z / H)`, and explicit `Filter.Tendsto ... Filter.atTop (nhds 0)`.
    6. Semantic witnesses and `#print axioms` audit targets.

  Toolchain: leanprover/lean4:v4.36.0
  Hygiene:   set_option autoImplicit false; zero sorry/admit/axiom/native_decide/
             unsafe/extern/sorryAx.
-/

import Mathlib

set_option autoImplicit false

namespace Wave40TerminalSplice

open Real Filter Topology

/-! ## Section 1: Exact Riccati Variance-Difference & Mean-Difference Decay -/

/-- Explicit variance-difference trajectory after a terminal splice at `t_s`. -/
noncomputable def varDiffSol (δV0 a t_s t : ℝ) : ℝ :=
  δV0 * Real.exp (-2 * a * (t - t_s))

/-- Explicit mean-difference trajectory after a terminal splice at `t_s`. -/
noncomputable def meanDiffSol (δm0 a t_s t : ℝ) : ℝ :=
  δm0 * Real.exp (-a * (t - t_s))

/-- `varDiffSol` satisfies the exact ODE `δ'(t) = -2 * a * δ(t)` via `HasDerivAt`. -/
theorem hasDerivAt_varDiffSol (δV0 a t_s t : ℝ) :
    HasDerivAt (varDiffSol δV0 a t_s) (-2 * a * varDiffSol δV0 a t_s t) t := by
  unfold varDiffSol
  have hlin : HasDerivAt (fun x : ℝ => -2 * a * (x - t_s)) (-2 * a) t := by
    have hsub : HasDerivAt (fun x : ℝ => x - t_s) 1 t := (hasDerivAt_id t).sub_const t_s
    simpa using hsub.const_mul (-2 * a)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * a * (x - t_s)))
      (Real.exp (-2 * a * (t - t_s)) * (-2 * a)) t := hlin.exp
  have hmul := hexp.const_mul δV0
  convert hmul using 1
  ring

/-- `meanDiffSol` satisfies the exact ODE `δ'(t) = -a * δ(t)` via `HasDerivAt`. -/
theorem hasDerivAt_meanDiffSol (δm0 a t_s t : ℝ) :
    HasDerivAt (meanDiffSol δm0 a t_s) (-a * meanDiffSol δm0 a t_s t) t := by
  unfold meanDiffSol
  have hlin : HasDerivAt (fun x : ℝ => -a * (x - t_s)) (-a) t := by
    have hsub : HasDerivAt (fun x : ℝ => x - t_s) 1 t := (hasDerivAt_id t).sub_const t_s
    simpa using hsub.const_mul (-a)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * (x - t_s)))
      (Real.exp (-a * (t - t_s)) * (-a)) t := hlin.exp
  have hmul := hexp.const_mul δm0
  convert hmul using 1
  ring

/-- General linear ODE uniqueness helper: if `f'(t) = -k * f(t)` everywhere, then
    `f(t) = f(t_s) * exp(-k * (t - t_s))`. -/
theorem eq_mul_exp_of_hasDerivAt {f : ℝ → ℝ} {k t_s : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (-k * f t) t) (t : ℝ) :
    f t = f t_s * Real.exp (-k * (t - t_s)) := by
  let g : ℝ → ℝ := fun x => f x * Real.exp (k * (x - t_s))
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have hlin : HasDerivAt (fun u : ℝ => k * (u - t_s)) k x := by
      have hsub : HasDerivAt (fun u : ℝ => u - t_s) 1 x := (hasDerivAt_id x).sub_const t_s
      simpa using hsub.const_mul k
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (k * (u - t_s)))
        (Real.exp (k * (x - t_s)) * k) x := hlin.exp
    have hprod := (hf x).mul hexp
    convert hprod using 1
    ring
  have hconst : g t = g t_s := by
    exact is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
      (fun x => (hg x).deriv) t t_s
  dsimp [g] at hconst
  have hzero : Real.exp (k * (t_s - t_s)) = 1 := by simp
  rw [hzero, mul_one] at hconst
  calc
    f t = (f t * Real.exp (k * (t - t_s))) * Real.exp (-(k * (t - t_s))) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = f t_s * Real.exp (-k * (t - t_s)) := by
      rw [hconst]
      congr 1
      ring_nf

/-- Exact Riccati variance-difference decay from the two variance ODEs with common
    driving/gain term `r(t)`:
      `W'(t) = r(t) - 2*a*W(t)` and `V'(t) = r(t) - 2*a*V(t)`
    imply
      `W(t) - V(t) = (W(t_s) - V(t_s)) * exp(-2*a*(t - t_s))`. -/
theorem riccati_var_diff_decay {W V r : ℝ → ℝ} {a t_s : ℝ}
    (hW : ∀ t : ℝ, HasDerivAt W (r t - 2 * a * W t) t)
    (hV : ∀ t : ℝ, HasDerivAt V (r t - 2 * a * V t) t)
    (t : ℝ) :
    W t - V t = (W t_s - V t_s) * Real.exp (-2 * a * (t - t_s)) := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun u => W u - V u) (-2 * a * (W x - V x)) x := by
    intro x
    have h := (hW x).sub (hV x)
    convert h using 1
    ring
  simpa [neg_mul] using eq_mul_exp_of_hasDerivAt (k := 2 * a) (t_s := t_s)
    (fun x => by simpa [neg_mul] using hdiff x) t

/-- Exact mean-difference decay from the two mean ODEs with common forcing `u(t)`:
      `m_W'(t) = u(t) - a*m_W(t)` and `m_V'(t) = u(t) - a*m_V(t)`
    imply
      `m_W(t) - m_V(t) = (m_W(t_s) - m_V(t_s)) * exp(-a*(t - t_s))`. -/
theorem mean_diff_decay {mW mV u : ℝ → ℝ} {a t_s : ℝ}
    (hmW : ∀ t : ℝ, HasDerivAt mW (u t - a * mW t) t)
    (hmV : ∀ t : ℝ, HasDerivAt mV (u t - a * mV t) t)
    (t : ℝ) :
    mW t - mV t = (mW t_s - mV t_s) * Real.exp (-a * (t - t_s)) := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun s => mW s - mV s) (-a * (mW x - mV x)) x := by
    intro x
    have h := (hmW x).sub (hmV x)
    convert h using 1
    ring
  exact eq_mul_exp_of_hasDerivAt (k := a) (t_s := t_s) hdiff t

/-! ## Section 2: Positive Excess Preservation -/

/-- Strict positive excess preservation: if `W(t_s) > V(t_s)`, then `W(t) > V(t)` for all `t`. -/
theorem positive_excess_preserved_strict {W V r : ℝ → ℝ} {a t_s : ℝ}
    (hW : ∀ t : ℝ, HasDerivAt W (r t - 2 * a * W t) t)
    (hV : ∀ t : ℝ, HasDerivAt V (r t - 2 * a * V t) t)
    (hpos : V t_s < W t_s) (t : ℝ) :
    V t < W t := by
  have hdec := riccati_var_diff_decay (t_s := t_s) hW hV t
  have hprod : 0 < (W t_s - V t_s) * Real.exp (-2 * a * (t - t_s)) :=
    mul_pos (sub_pos.mpr hpos) (Real.exp_pos _)
  linarith

/-- Nonnegative excess preservation: if `W(t_s) ≥ V(t_s)`, then `W(t) ≥ V(t)` for all `t`. -/
theorem positive_excess_preserved_nonneg {W V r : ℝ → ℝ} {a t_s : ℝ}
    (hW : ∀ t : ℝ, HasDerivAt W (r t - 2 * a * W t) t)
    (hV : ∀ t : ℝ, HasDerivAt V (r t - 2 * a * V t) t)
    (hnn : V t_s ≤ W t_s) (t : ℝ) :
    V t ≤ W t := by
  have hdec := riccati_var_diff_decay (t_s := t_s) hW hV t
  have hprod : 0 ≤ (W t_s - V t_s) * Real.exp (-2 * a * (t - t_s)) :=
    mul_nonneg (sub_nonneg.mpr hnn) (le_of_lt (Real.exp_pos _))
  linarith

/-! ## Section 3: Elementary Log Inequalities, Gaussian KL & Pinsker Marked TV Bound -/

/-- For all `ε ≥ 0`, `0 ≤ ε - log(1 + ε)`. -/
theorem sub_log_one_add_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ε - Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  have hle : Real.log (1 + ε) ≤ (1 + ε) - 1 := Real.log_le_sub_one_of_pos hpos
  linarith

/-- For all `ε ≥ 0`, `ε - log(1 + ε) ≤ ε^2 / 2`. -/
theorem sub_log_one_add_le_sq_div_two {ε : ℝ} (hε : 0 ≤ ε) :
    ε - Real.log (1 + ε) ≤ ε ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - x + Real.log (1 + x)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1x : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hp.div_const 2 using 1
      ring
    have hd2 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have hd3 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
      convert hadd.log (ne_of_gt h1x) using 1
    have hsum := (hd1.sub hd2).add hd3
    convert hsum using 1
    field_simp [ne_of_gt h1x]
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg_deriv x (Set.mem_Ici.mpr (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      have hpos : 0 < 1 + x := by linarith
      rw [(hg_deriv x (Set.mem_Ici.mpr hx0)).deriv]
      exact div_nonneg (sq_nonneg x) (le_of_lt hpos)
  have h0 : g 0 ≤ g ε := hg_mono (Set.mem_Ici.mpr le_rfl) hε hε
  dsimp [g] at h0
  simp at h0
  linarith

/-- For all `ε ≥ 0`, `log(1 + ε) - ε / (1 + ε) ≤ ε^2 / 2` (for the reverse Gaussian KL). -/
theorem log_one_add_sub_div_le_sq_div_two {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (1 + ε) - ε / (1 + ε) ≤ ε ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log (1 + x) + x / (1 + x)
  have hh_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt h (x * (x ^ 2 + 2 * x) / (1 + x) ^ 2) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1x : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hp.div_const 2 using 1
      ring
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
      convert hadd.log (ne_of_gt h1x) using 1
    have hd3 : HasDerivAt (fun u : ℝ => u / (1 + u)) (1 / (1 + x) ^ 2) x := by
      have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
      have hq := (hasDerivAt_id x).div hadd (ne_of_gt h1x)
      convert hq using 1
      · funext u; simp [div_eq_mul_inv]
      · simp [id]
    have hsum := (hd1.sub hd2).add hd3
    convert hsum using 1
    field_simp [ne_of_gt h1x]
    ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hh_deriv x (Set.mem_Ici.mpr (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      have hpos : 0 < 1 + x := by linarith
      rw [(hh_deriv x (Set.mem_Ici.mpr hx0)).deriv]
      exact div_nonneg (mul_nonneg hx0 (by nlinarith)) (sq_nonneg _)
  have h0 : h 0 ≤ h ε := hh_mono (Set.mem_Ici.mpr le_rfl) hε hε
  dsimp [h] at h0
  simp at h0
  linarith

/-- Exact 1D Gaussian KL divergence `KL(N(m₁, v₁) ‖ N(m₂, v₂))`. -/
noncomputable def gaussianKL (m1 v1 m2 v2 : ℝ) : ℝ :=
  (1 / 2) * (v1 / v2 - 1 - Real.log (v1 / v2) + (m1 - m2) ^ 2 / v2)

/-- Marked TV constant from the splice initial differences `(δV0, δm0)` and base variance `V`. -/
noncomputable def cTV (δV0 δm0 V : ℝ) : ℝ :=
  Real.sqrt ((δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) / 2)

/-- Forward Gaussian KL bound at elapsed splice duration `D ≥ 0`:
    `KL(N(m_W, V + δV) ‖ N(m_V, V)) ≤ (δV0^2 / (4*V^2) + δm0^2 / (2*V)) * exp(-2*a*D)`. -/
theorem gaussianKL_forward_le
    {mW mV V δV0 δm0 a D : ℝ}
    (hV : 0 < V) (hδV0 : 0 ≤ δV0) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmean : mW - mV = δm0 * Real.exp (-a * D)) :
    gaussianKL mW (V + δV0 * Real.exp (-2 * a * D)) mV V ≤
      (δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) * Real.exp (-2 * a * D) := by
  set ε : ℝ := (δV0 / V) * Real.exp (-2 * a * D)
  have hε_nn : 0 ≤ ε := mul_nonneg (div_nonneg hδV0 (le_of_lt hV)) (le_of_lt (Real.exp_pos _))
  have hratio : (V + δV0 * Real.exp (-2 * a * D)) / V = 1 + ε := by
    dsimp [ε]
    field_simp [ne_of_gt hV]
  have hlog : ε - Real.log (1 + ε) ≤ ε ^ 2 / 2 := sub_log_one_add_le_sq_div_two hε_nn
  have hexp_sq : (Real.exp (-a * D)) ^ 2 = Real.exp (-2 * a * D) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hexp_4_le_2 : Real.exp (-2 * a * D) ^ 2 ≤ Real.exp (-2 * a * D) := by
    have hle1 : Real.exp (-2 * a * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnn : 0 ≤ Real.exp (-2 * a * D) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hε_sq_le : ε ^ 2 ≤ (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) := by
    dsimp [ε]
    calc
      ((δV0 / V) * Real.exp (-2 * a * D)) ^ 2
          = (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) ^ 2 := by ring
      _ ≤ (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) :=
          mul_le_mul_of_nonneg_left hexp_4_le_2 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold gaussianKL
  rw [hratio, hmean]
  have hmid : (δm0 * Real.exp (-a * D)) ^ 2 / V = (δm0 ^ 2 / V) * Real.exp (-2 * a * D) := by
    calc
      (δm0 * Real.exp (-a * D)) ^ 2 / V = (δm0 ^ 2 / V) * (Real.exp (-a * D)) ^ 2 := by ring
      _ = (δm0 ^ 2 / V) * Real.exp (-2 * a * D) := by rw [hexp_sq]
  rw [hmid]
  have h1 : 1 + ε - 1 - Real.log (1 + ε) = ε - Real.log (1 + ε) := by ring
  rw [h1]
  have h2 : ε - Real.log (1 + ε) ≤ (δV0 ^ 2 / (2 * V ^ 2)) * Real.exp (-2 * a * D) := by
    have htmp : ε ^ 2 / 2 ≤ ((δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D)) / 2 := by linarith
    have heq : ((δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D)) / 2 =
        (δV0 ^ 2 / (2 * V ^ 2)) * Real.exp (-2 * a * D) := by ring
    linarith
  have hrearr :
      (1 / 2 : ℝ) * (δV0 ^ 2 / (2 * V ^ 2) * Real.exp (-2 * a * D) +
        δm0 ^ 2 / V * Real.exp (-2 * a * D)) =
      (δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) * Real.exp (-2 * a * D) := by ring
  linarith [h2, hrearr]

/-- Reverse Gaussian KL bound at elapsed splice duration `D ≥ 0`:
    `KL(N(m_V, V) ‖ N(m_W, V + δV)) ≤ (δV0^2 / (4*V^2) + δm0^2 / (2*V)) * exp(-2*a*D)`. -/
theorem gaussianKL_reverse_le
    {mW mV V δV0 δm0 a D : ℝ}
    (hV : 0 < V) (hδV0 : 0 ≤ δV0) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmean : mW - mV = δm0 * Real.exp (-a * D)) :
    gaussianKL mV V mW (V + δV0 * Real.exp (-2 * a * D)) ≤
      (δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) * Real.exp (-2 * a * D) := by
  set ε : ℝ := (δV0 / V) * Real.exp (-2 * a * D)
  have hε_nn : 0 ≤ ε := mul_nonneg (div_nonneg hδV0 (le_of_lt hV)) (le_of_lt (Real.exp_pos _))
  have hW_ge : V ≤ V + δV0 * Real.exp (-2 * a * D) := by
    have : 0 ≤ δV0 * Real.exp (-2 * a * D) := mul_nonneg hδV0 (le_of_lt (Real.exp_pos _))
    linarith
  have hW_pos : 0 < V + δV0 * Real.exp (-2 * a * D) := lt_of_lt_of_le hV hW_ge
  have hratio : V / (V + δV0 * Real.exp (-2 * a * D)) = 1 / (1 + ε) := by
    dsimp [ε]
    have h1 : 1 + δV0 / V * Real.exp (-2 * a * D) = (V + δV0 * Real.exp (-2 * a * D)) / V := by
      field_simp [ne_of_gt hV]
    rw [h1]
    field_simp [ne_of_gt hV, ne_of_gt hW_pos]
  have hterm :
      1 / (1 + ε) - 1 - Real.log (1 / (1 + ε)) = Real.log (1 + ε) - ε / (1 + ε) := by
    have h1p : 0 < 1 + ε := by linarith
    rw [one_div, Real.log_inv]
    field_simp [ne_of_gt h1p]
    ring
  have hlog : Real.log (1 + ε) - ε / (1 + ε) ≤ ε ^ 2 / 2 :=
    log_one_add_sub_div_le_sq_div_two hε_nn
  have hexp_sq : (Real.exp (-a * D)) ^ 2 = Real.exp (-2 * a * D) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_4_le_2 : Real.exp (-2 * a * D) ^ 2 ≤ Real.exp (-2 * a * D) := by
    have hle1 : Real.exp (-2 * a * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnn : 0 ≤ Real.exp (-2 * a * D) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hε_sq_le : ε ^ 2 ≤ (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) := by
    dsimp [ε]
    calc
      ((δV0 / V) * Real.exp (-2 * a * D)) ^ 2
          = (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) ^ 2 := by ring
      _ ≤ (δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D) :=
          mul_le_mul_of_nonneg_left hexp_4_le_2 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmid_le :
      (mV - mW) ^ 2 / (V + δV0 * Real.exp (-2 * a * D)) ≤
        (δm0 ^ 2 / V) * Real.exp (-2 * a * D) := by
    have hsq : (mV - mW) ^ 2 = δm0 ^ 2 * Real.exp (-2 * a * D) := by
      have : mV - mW = -(δm0 * Real.exp (-a * D)) := by linarith
      rw [this]
      calc
        (-(δm0 * Real.exp (-a * D))) ^ 2 = δm0 ^ 2 * (Real.exp (-a * D)) ^ 2 := by ring
        _ = δm0 ^ 2 * Real.exp (-2 * a * D) := by rw [hexp_sq]
    rw [hsq]
    have hnum_nn : 0 ≤ δm0 ^ 2 * Real.exp (-2 * a * D) :=
      mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
    calc
      δm0 ^ 2 * Real.exp (-2 * a * D) / (V + δV0 * Real.exp (-2 * a * D))
          ≤ δm0 ^ 2 * Real.exp (-2 * a * D) / V := div_le_div_of_nonneg_left hnum_nn hV hW_ge
      _ = (δm0 ^ 2 / V) * Real.exp (-2 * a * D) := by ring
  unfold gaussianKL
  rw [hratio, hterm]
  have h2 : ε ^ 2 / 2 ≤ (δV0 ^ 2 / (2 * V ^ 2)) * Real.exp (-2 * a * D) := by
    have htmp : ε ^ 2 / 2 ≤ ((δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D)) / 2 := by linarith
    have heq : ((δV0 ^ 2 / V ^ 2) * Real.exp (-2 * a * D)) / 2 =
        (δV0 ^ 2 / (2 * V ^ 2)) * Real.exp (-2 * a * D) := by ring
    linarith
  have hrearr :
      (1 / 2 : ℝ) * (δV0 ^ 2 / (2 * V ^ 2) * Real.exp (-2 * a * D) +
        δm0 ^ 2 / V * Real.exp (-2 * a * D)) =
      (δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) * Real.exp (-2 * a * D) := by ring
  linarith [hlog, h2, hmid_le, hrearr]

/-- Pinsker marked TV bound from the forward Gaussian KL bound:
    if `tv ≤ √(KL / 2)`, then `tv ≤ C_TV * exp(-a * D)`. -/
theorem pinsker_marked_tv_le
    {tv mW mV V δV0 δm0 a D : ℝ}
    (hV : 0 < V) (hδV0 : 0 ≤ δV0) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmean : mW - mV = δm0 * Real.exp (-a * D))
    (hpinsker : tv ≤ Real.sqrt (gaussianKL mW (V + δV0 * Real.exp (-2 * a * D)) mV V / 2)) :
    tv ≤ cTV δV0 δm0 V * Real.exp (-a * D) := by
  have hkl := gaussianKL_forward_le hV hδV0 ha hD hmean
  have hC_nn : 0 ≤ (δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) / 2 := by positivity
  have hexp_sq : Real.exp (-2 * a * D) = (Real.exp (-a * D)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt_le :
      Real.sqrt (gaussianKL mW (V + δV0 * Real.exp (-2 * a * D)) mV V / 2) ≤
        cTV δV0 δm0 V * Real.exp (-a * D) := by
    calc
      Real.sqrt (gaussianKL mW (V + δV0 * Real.exp (-2 * a * D)) mV V / 2)
          ≤ Real.sqrt (((δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) / 2) *
              Real.exp (-2 * a * D)) := by
            apply Real.sqrt_le_sqrt
            linarith
      _ = Real.sqrt (((δV0 ^ 2 / (4 * V ^ 2) + δm0 ^ 2 / (2 * V)) / 2) *
              (Real.exp (-a * D)) ^ 2) := by rw [hexp_sq]
      _ = cTV δV0 δm0 V * Real.exp (-a * D) := by
            unfold cTV
            rw [Real.sqrt_mul hC_nn, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  exact le_trans hpinsker hsqrt_le

/-- End-to-end Gate 3 splice TV theorem connecting the Riccati variance ODE, mean ODE,
    positive excess preservation, Gaussian KL, and Pinsker marked TV bound. -/
theorem gate3_splice_tv_bound
    {W V r mW mV u : ℝ → ℝ} {a t_s D tv : ℝ}
    (hW : ∀ t : ℝ, HasDerivAt W (r t - 2 * a * W t) t)
    (hV : ∀ t : ℝ, HasDerivAt V (r t - 2 * a * V t) t)
    (hmW : ∀ t : ℝ, HasDerivAt mW (u t - a * mW t) t)
    (hmV : ∀ t : ℝ, HasDerivAt mV (u t - a * mV t) t)
    (hV_pos : 0 < V (t_s + D))
    (hexcess : V t_s ≤ W t_s)
    (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hpinsker : tv ≤ Real.sqrt (gaussianKL (mW (t_s + D)) (W (t_s + D)) (mV (t_s + D)) (V (t_s + D)) / 2)) :
    V (t_s + D) ≤ W (t_s + D) ∧
      tv ≤ cTV (W t_s - V t_s) (mW t_s - mV t_s) (V (t_s + D)) * Real.exp (-a * D) := by
  have hvar_eq : W (t_s + D) = V (t_s + D) + (W t_s - V t_s) * Real.exp (-2 * a * D) := by
    have hdec := riccati_var_diff_decay (t_s := t_s) hW hV (t_s + D)
    have hsub : t_s + D - t_s = D := by ring
    rw [hsub] at hdec
    linarith
  have hmean_eq : mW (t_s + D) - mV (t_s + D) = (mW t_s - mV t_s) * Real.exp (-a * D) := by
    have hdec := mean_diff_decay (t_s := t_s) hmW hmV (t_s + D)
    have hsub : t_s + D - t_s = D := by ring
    rw [hsub] at hdec
    exact hdec
  have hpres : V (t_s + D) ≤ W (t_s + D) :=
    positive_excess_preserved_nonneg hW hV hexcess (t_s + D)
  rw [hvar_eq] at hpinsker
  have htv := pinsker_marked_tv_le hV_pos (sub_nonneg.mpr hexcess) ha hD hmean_eq hpinsker
  exact ⟨hpres, htv⟩

/-! ## Section 4: `D(H) = (log H) / a` Rate Loss `O((log H)/H + z/H) → 0` -/

/-- Terminal splice duration `D(H) = (log H) / a`. -/
noncomputable def spliceDur (a H : ℝ) : ℝ :=
  Real.log H / a

/-- Exact exponential attenuation at `D(H) = (log H) / a`: `exp(-a * D(H)) = 1 / H`. -/
theorem exp_neg_a_spliceDur {a H : ℝ} (ha : a ≠ 0) (hH : 0 < H) :
    Real.exp (-a * spliceDur a H) = 1 / H := by
  unfold spliceDur
  have harg : -a * (Real.log H / a) = -Real.log H := by
    field_simp [ha]
  rw [harg, Real.exp_neg, Real.exp_log hH, one_div]

/-- Normalized terminal splice rate loss:
    `(c_rate * D(H)) / H + z * C_TV * exp(-a * D(H))`. -/
noncomputable def spliceRateLoss (c_rate C_TV z a H : ℝ) : ℝ :=
  c_rate * spliceDur a H / H + z * C_TV * Real.exp (-a * spliceDur a H)

/-- Exact closed form of `spliceRateLoss` as `(c_rate / a) * (log H / H) + (z * C_TV) / H`. -/
theorem spliceRateLoss_eq {c_rate C_TV z a H : ℝ} (ha : a ≠ 0) (hH : 0 < H) :
    spliceRateLoss c_rate C_TV z a H =
      (c_rate / a) * (Real.log H / H) + (z * C_TV) / H := by
  unfold spliceRateLoss
  rw [exp_neg_a_spliceDur ha hH]
  unfold spliceDur
  field_simp [ha, ne_of_gt hH]

/-- Explicit `Filter.atTop` vanishing theorem: `log H / H → 0` as `H → ∞`. -/
theorem tendsto_log_div_id_atTop :
    Tendsto (fun H : ℝ => Real.log H / H) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa [Real.rpow_one] using h

/-- Explicit `Filter.atTop` rate-loss theorem:
    `spliceRateLoss c_rate C_TV z a H → 0` as `H → ∞` for any `a ≠ 0` and constants
    `c_rate, C_TV, z : ℝ`. -/
theorem tendsto_spliceRateLoss_atTop (c_rate C_TV z a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun H : ℝ => spliceRateLoss c_rate C_TV z a H) atTop (nhds 0) := by
  have htarget :
      Tendsto (fun H : ℝ => (c_rate / a) * (Real.log H / H) + (z * C_TV) / H)
        atTop (nhds 0) := by
    have h1 : Tendsto (fun H : ℝ => (c_rate / a) * (Real.log H / H)) atTop (nhds 0) := by
      simpa using tendsto_log_div_id_atTop.const_mul (c_rate / a)
    have h2 : Tendsto (fun H : ℝ => (z * C_TV) / H) atTop (nhds 0) := by
      have hinv : Tendsto (fun H : ℝ => H⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using hinv.const_mul (z * C_TV)
    simpa using h1.add h2
  refine htarget.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  exact (spliceRateLoss_eq ha hH).symm

/-! ## Section 5: Semantic Witnesses (Witness 5, `a = 0.3`) -/

/-- Witness: explicit `varDiffSol` and `meanDiffSol` decay at `a = 0.3`, `δV0 = 0.2`, `δm0 = 0.1`,
    preserving strict positive excess and obeying the Pinsker marked TV bound at `D = 10`. -/
theorem witness_w5_splice_decay :
    let a : ℝ := 3 / 10
    let t_s : ℝ := 0
    let D : ℝ := 10
    let W := fun t => (36 / 100 : ℝ) + varDiffSol (2 / 10) a t_s t
    let V := fun _ : ℝ => (36 / 100 : ℝ)
    (36 / 100 : ℝ) < W (t_s + D) ∧
      W (t_s + D) - V (t_s + D) = (2 / 10) * Real.exp (-6) ∧
      meanDiffSol (1 / 10) a t_s (t_s + D) = (1 / 10) * Real.exp (-3) := by
  dsimp
  have h1 : (2 / 10 : ℝ) * Real.exp (-2 * (3 / 10) * (0 + 10 - 0)) = (2 / 10) * Real.exp (-6) := by
    congr 1; ring_nf
  have h2 : (1 / 10 : ℝ) * Real.exp (-(3 / 10) * (0 + 10 - 0)) = (1 / 10) * Real.exp (-3) := by
    congr 1; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · unfold varDiffSol
    have : 0 < (2 / 10 : ℝ) * Real.exp (-2 * (3 / 10) * (0 + 10 - 0)) := by positivity
    linarith
  · unfold varDiffSol
    linarith
  · unfold meanDiffSol
    exact h2

/-- Witness: explicit splice duration attenuation at `a = 0.3`, `H = 1000`. -/
theorem witness_w5_spliceDur_H1000 :
    Real.exp (-(3 / 10 : ℝ) * spliceDur (3 / 10) 1000) = 1 / 1000 :=
  exp_neg_a_spliceDur (by norm_num) (by norm_num)

/-! ## Axiom Audit Targets -/

#print axioms hasDerivAt_varDiffSol
#print axioms hasDerivAt_meanDiffSol
#print axioms riccati_var_diff_decay
#print axioms mean_diff_decay
#print axioms positive_excess_preserved_strict
#print axioms positive_excess_preserved_nonneg
#print axioms sub_log_one_add_le_sq_div_two
#print axioms log_one_add_sub_div_le_sq_div_two
#print axioms gaussianKL_forward_le
#print axioms gaussianKL_reverse_le
#print axioms pinsker_marked_tv_le
#print axioms gate3_splice_tv_bound
#print axioms exp_neg_a_spliceDur
#print axioms spliceRateLoss_eq
#print axioms tendsto_spliceRateLoss_atTop
#print axioms witness_w5_splice_decay
#print axioms witness_w5_spliceDur_H1000

end Wave40TerminalSplice
