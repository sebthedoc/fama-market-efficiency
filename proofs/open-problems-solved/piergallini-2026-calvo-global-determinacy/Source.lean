import Mathlib

/-!
# Piergallini (2026): Unindexed Continuous-Time Calvo Source Theorem (`α = 0`, `π* = 9/190`)

Lean 4 formalization of **Theorem 3** (Section 8 of `PROOF.md`) for
Alessandro Piergallini, "Fiscal Dominance and Global Determinacy", arXiv:2610.32963v1, p. 6, fn. 9.

## Parameters (all exact rationals)
- `ε = 2` (demand elasticity `η = -2 < -1`), `δ = 1/10` (Calvo reset hazard),
- `r = 1/10` (discount rate), `π* = 9/190 ∈ (-r, δ/ε) = (-1/10, 1/20)`,
- `φ = 4/5`, `R'(π*) = 1/2`, `α = 0` (pure fiscal dominance), constant surplus `sbar > 0`,
- `u(c) = log c` (`σ ≡ 1`), `z(h) = (200/29) * (-h - log(1 - h))` on `[0, 1)`,
- `R(π) = (φ/k) * log(1 + exp(k * (π - ξ)))` with `k = (38/7) * log(8/3)`, `ξ = π* - log(5/3) / k`.

## Exact steady state (all exact rationals)
- `p* = 19/10`, `h* = 1/2`, `y* = 19/200`, `Δ* = 100/19`, `x₁* = 190/29`, `x₂* = 361/58`,
- `ω_z = h* z''(h*) / z'(h*) = 2`, `b* = 10 * sbar`.

## Main theorems proved in this file (no `sorry`, standard axioms only)
1. `lyapP_sub_id_pos`: exact rational SOS certificate showing `wᵀ P w ≥ ‖w‖²`.
2. `lyapQ_sub_half_pos`: exact rational SOS certificate showing `wᵀ (Jᵀ P + P J) w ≥ (1/2) ‖w‖²`.
3. `calvoF_hasFDerivAt_zero`: exact Fréchet derivative of the nonlinear 4D Calvo vector field `F`
   at the steady state `w = 0` equals `J`.
4. `no_nonconst_converging_path`: ANY feasible solution `(y, Δ, x₁, x₂)` on `[0, ∞)` of the exact
   nonlinear continuous-time Calvo system (2) that converges to the target steady state MUST be
   identically constant (`∀ t ≥ 0, y t = y* ∧ Δ t = Δ* ∧ x₁ t = x₁* ∧ x₂ t = x₂*`).
   Proved via the explicit Lyapunov function `V(w) = wᵀ P w` and backward Grönwall uniqueness
   on `[0, T]`: no path-existence or uniqueness hypotheses are assumed.
5. `fiscal_dominance_converging_implies_steady_state`: adding the exact `α = 0` debt ODE
   `ḃ = (R(π) - π) b - sbar` and household TVC `q(t) → 0`, forces `b(0) = b*` and `b(t) = b*`.
6. `no_converging_equilibrium_off_steady_state`: corollary: for `Δ(0) ≠ Δ*` or `b(0) ≠ b*`,
   NO feasible equilibrium converges to the target steady state.
7. `steady_state_satisfies_all_hypotheses` and `model_assumptions_verified`: concrete witness
   showing all hypotheses hold together (and `u, z, R` satisfy Piergallini's pp. 7–10 assumptions).

Note: `π` is written `pi` throughout to avoid clashing with `Real.pi`.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace PiergalliniSource

/-! ## 1. Exact Rational Parameters and Steady State -/

def r_val : ℝ := 1 / 10
def δ_val : ℝ := 1 / 10
def ε_val : ℝ := 2
def π_star : ℝ := 9 / 190
def p_star : ℝ := 19 / 10
def φ_val : ℝ := 4 / 5
def Rp_star : ℝ := 1 / 2
def k_val : ℝ := (38 / 7) * Real.log (8 / 3)
def ξ_val : ℝ := π_star - Real.log (5 / 3) / k_val

def y_star : ℝ := 19 / 200
def Δ_star : ℝ := 100 / 19
def x1_star : ℝ := 190 / 29
def x2_star : ℝ := 361 / 58
def h_star : ℝ := 1 / 2
def z_scale : ℝ := 200 / 29

/-- Instantaneous utility `u(c) = log c` (Piergallini eq. (1), p. 7; `σ(c) ≡ 1 ≥ 1`). -/
def exU (c : ℝ) : ℝ := Real.log c

/-- Labor disutility `z(h) = (200/29)(-h - log(1 - h))` on `[0, 1)` (Piergallini p. 7). -/
def exZ (h : ℝ) : ℝ := z_scale * (-h - Real.log (1 - h))

/-- Marginal labor disutility `z'(h) = (200/29) h / (1 - h)`. -/
def exZ' (h : ℝ) : ℝ := z_scale * (h / (1 - h))

/-- Globally passive monetary policy rule (Piergallini Appendix G, p. 38) calibrated to `π* = 9/190`. -/
def exR (pi : ℝ) : ℝ := (φ_val / k_val) * Real.log (1 + Real.exp (k_val * (pi - ξ_val)))

/-- Derivative `R'(π)`. -/
def exR' (pi : ℝ) : ℝ :=
  φ_val * Real.exp (k_val * (pi - ξ_val)) / (1 + Real.exp (k_val * (pi - ξ_val)))

lemma k_val_pos : 0 < k_val := by
  unfold k_val
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

lemma exR_hasDerivAt (pi : ℝ) : HasDerivAt exR (exR' pi) pi := by
  unfold exR exR'
  have hk : k_val ≠ 0 := k_val_pos.ne'
  have hlin : HasDerivAt (fun x => k_val * (x - ξ_val)) k_val pi := by
    simpa using ((hasDerivAt_id pi).sub_const ξ_val).const_mul k_val
  have hexp : HasDerivAt (fun x => 1 + Real.exp (k_val * (x - ξ_val)))
      (Real.exp (k_val * (pi - ξ_val)) * k_val) pi := by
    simpa using hlin.exp.const_add 1
  have hpos : 1 + Real.exp (k_val * (pi - ξ_val)) ≠ 0 := by positivity
  have hmul := (hexp.log hpos).const_mul (φ_val / k_val)
  convert hmul using 1
  field_simp [hk, hpos]

lemma exR_contDiff : ContDiff ℝ 1 exR := by
  unfold exR
  apply ContDiff.mul contDiff_const
  apply ContDiff.log
  · exact contDiff_const.add (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · intro pi; positivity

lemma exR_at_pi_star : exR π_star = r_val + π_star := by
  unfold exR φ_val r_val
  have hk : k_val ≠ 0 := k_val_pos.ne'
  have he : Real.exp (k_val * (π_star - ξ_val)) = 5 / 3 := by
    have : k_val * (π_star - ξ_val) = Real.log (5 / 3) := by
      unfold ξ_val; field_simp [hk]; ring
    rw [this, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 3)]
  rw [he]
  have h1 : (1 : ℝ) + 5 / 3 = 8 / 3 := by norm_num
  rw [h1]
  unfold k_val π_star
  have hlog : Real.log (8 / 3) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 8 / 3)).ne'
  field_simp [hlog]
  norm_num

lemma exR'_at_pi_star : exR' π_star = Rp_star := by
  unfold exR' φ_val Rp_star
  have hk : k_val ≠ 0 := k_val_pos.ne'
  have he : Real.exp (k_val * (π_star - ξ_val)) = 5 / 3 := by
    have : k_val * (π_star - ξ_val) = Real.log (5 / 3) := by
      unfold ξ_val; field_simp [hk]; ring
    rw [this, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 3)]
  rw [he]; norm_num

lemma exR_globally_passive (pi : ℝ) : 0 < exR' pi ∧ exR' pi < φ_val := by
  unfold exR'
  have he : 0 < Real.exp (k_val * (pi - ξ_val)) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (k_val * (pi - ξ_val)) := by linarith
  have hφ : 0 < φ_val := by unfold φ_val; norm_num
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hd]
  nlinarith

lemma exR_pos (pi : ℝ) : 0 < exR pi := by
  unfold exR
  have hφ : 0 < φ_val := by unfold φ_val; norm_num
  have hk : 0 < k_val := k_val_pos
  have hlog : 0 < Real.log (1 + Real.exp (k_val * (pi - ξ_val))) :=
    Real.log_pos (by linarith [Real.exp_pos (k_val * (pi - ξ_val))])
  positivity

/-- Piergallini's model assumptions on `u`, `z`, `R`, and `π*` (pp. 7–9) all hold together. -/
theorem model_assumptions_verified :
    (∀ h ∈ Ico (0 : ℝ) 1, 0 ≤ exZ' h) ∧
    (∀ h ∈ Ico (0 : ℝ) 1, HasDerivAt exZ (exZ' h) h) ∧
    exZ' 0 = 0 ∧
    Tendsto exZ' (𝓝[<] 1) atTop ∧
    (-r_val < π_star ∧ π_star < δ_val / ε_val) ∧
    exR π_star = r_val + π_star ∧
    exR' π_star = Rp_star ∧
    (∀ pi : ℝ, 0 < exR pi ∧ 0 < exR' pi ∧ exR' pi < 1) ∧
    Δ_star ≥ 1 ∧
    Δ_star * y_star = h_star ∧
    h_star ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, exR_at_pi_star, exR'_at_pi_star, ?_, ?_, ?_, ?_⟩
  · intro h hh
    unfold exZ' z_scale
    have h1 : 0 < 1 - h := by linarith [hh.2]
    have h2 : 0 ≤ h := hh.1
    positivity
  · intro h hh
    unfold exZ exZ'
    have h1 : 1 - h ≠ 0 := by linarith [hh.2]
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) h := by
      have := (hasDerivAt_id h).const_sub (1 : ℝ)
      exact this
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - h)) h :=
      hlin.log h1
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) h := (hasDerivAt_id h).neg
    have hsub : HasDerivAt (fun x : ℝ => -x - Real.log (1 - x)) (-1 - -1 / (1 - h)) h :=
      hneg.sub hlog
    have hd := hsub.const_mul z_scale
    have heq : z_scale * (-1 - -1 / (1 - h)) = z_scale * (h / (1 - h)) := by
      field_simp [h1]; ring
    rwa [heq] at hd
  · unfold exZ' z_scale; norm_num
  · unfold exZ' z_scale
    have h1 : Tendsto (fun h : ℝ => 1 - h) (𝓝[<] 1) (𝓝[>] 0) := by
      have h0 : Tendsto (fun h : ℝ => 1 - h) (𝓝[<] 1) (𝓝 0) := by
        have hid : Tendsto (fun h : ℝ => h) (𝓝[<] 1) (𝓝 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact sub_pos.mpr (show h < 1 from hh)
    have hinv : Tendsto (fun h : ℝ => (1 - h)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have hnum : Tendsto (fun h : ℝ => (200 / 29 : ℝ) * h) (𝓝[<] 1) (𝓝 (200 / 29)) := by
      have hid : Tendsto (fun h : ℝ => h) (𝓝[<] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul (200 / 29 : ℝ)
    have hmul : Tendsto (fun h : ℝ => (200 / 29 : ℝ) * h * (1 - h)⁻¹) (𝓝[<] 1) atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 200 / 29) hnum hinv
    simpa [div_eq_mul_inv, mul_assoc] using hmul
  · unfold r_val π_star δ_val ε_val; norm_num
  · intro pi
    have hp := exR_globally_passive pi
    refine ⟨exR_pos pi, hp.1, lt_trans hp.2 (by unfold φ_val; norm_num)⟩
  · unfold Δ_star; norm_num
  · unfold Δ_star y_star h_star; norm_num
  · unfold h_star; norm_num

/-! ## 2. Exact Nonlinear 4D Calvo Vector Field in Relative-Deviation Coordinates -/

/-- Inflation as an exact function of relative deviations `w = (ŷ, Δ̂, x̂₁, x̂₂)`. -/
def piOfW (w : Fin 4 → ℝ) : ℝ :=
  (1 / 10 : ℝ) - (1 / 19 : ℝ) * ((1 + w 2) / (1 + w 3))

/-- Exact nonlinear 4D real-block vector field in relative-deviation coordinates `w`.
`w = 0` corresponds to `(y*, Δ*, x₁*, x₂*) = (19/200, 100/19, 190/29, 361/58)`. -/
def calvoF (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(1 + w 0) * (exR (piOfW w) - piOfW w - 1 / 10),
    (1 / 190) * ((1 + w 2) / (1 + w 3)) ^ 2 - (1 / 10 - 2 * piOfW w) * (1 + w 1),
    (1 / 5 - piOfW w) * (1 + w 2) - 29 / 190,
    (1 / 5 - 2 * piOfW w) * (1 + w 3) -
      (2 / 19) * ((1 + w 0) ^ 2 * (1 + w 1)) / (2 - (1 + w 0) * (1 + w 1))]

/-- Open feasible domain in relative-deviation coordinates `w`. -/
def feasibleW : Set (Fin 4 → ℝ) :=
  {w | 0 < 1 + w 0 ∧ 0 < 1 + w 1 ∧ (1 + w 0) * (1 + w 1) < 2 ∧ 0 < 1 + w 2 ∧ 0 < 1 + w 3}

lemma zero_mem_feasibleW : (0 : Fin 4 → ℝ) ∈ feasibleW := by
  simp [feasibleW]

lemma isOpen_feasibleW : IsOpen feasibleW := by
  have hc : ∀ i : Fin 4, Continuous (fun w : Fin 4 → ℝ => 1 + w i) :=
    fun i => continuous_const.add (continuous_apply i)
  have h0 : IsOpen {w : Fin 4 → ℝ | (0 : ℝ) < 1 + w 0} := isOpen_lt continuous_const (hc 0)
  have h1 : IsOpen {w : Fin 4 → ℝ | (0 : ℝ) < 1 + w 1} := isOpen_lt continuous_const (hc 1)
  have h01 : IsOpen {w : Fin 4 → ℝ | (1 + w 0) * (1 + w 1) < (2 : ℝ)} :=
    isOpen_lt ((hc 0).mul (hc 1)) continuous_const
  have h2 : IsOpen {w : Fin 4 → ℝ | (0 : ℝ) < 1 + w 2} := isOpen_lt continuous_const (hc 2)
  have h3 : IsOpen {w : Fin 4 → ℝ | (0 : ℝ) < 1 + w 3} := isOpen_lt continuous_const (hc 3)
  exact h0.inter (h1.inter (h01.inter (h2.inter h3)))

lemma piOfW_zero : piOfW 0 = π_star := by
  simp [piOfW, π_star]; norm_num

lemma calvoF_zero : calvoF 0 = 0 := by
  ext i
  fin_cases i
  · simp [calvoF, piOfW_zero, exR_at_pi_star, r_val]
  · simp [calvoF, piOfW_zero, π_star]; norm_num
  · simp [calvoF, piOfW_zero, π_star]; norm_num
  · simp [calvoF, piOfW_zero, π_star]; norm_num

/-! ## 3. Exact Rational Jacobian `J`, Lyapunov Matrix `P`, and SOS Certificates -/

/-- Exact rational Jacobian `J = DF(0)` at `ω_z = 2`. -/
def J_mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,       0,       1 / 38,   -(1 / 38);
     0,     -(1 / 190), -(9 / 95), 9 / 95;
     0,       0,       39 / 190, -(1 / 19);
   -(6 / 19), -(4 / 19), 2 / 19,  0]

/-- Explicit all-integer symmetric positive-definite Lyapunov matrix `P`. -/
def P_mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1654, 599,  27,  -2;
      599, 262,  24,  -9;
       27,  24,  23, -25;
       -2,  -9, -25,  37]

/-- Exact rational matrix `Q = Jᵀ P + P J`. -/
def Q_mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![24 / 19,  21 / 190,  1 / 190, 11 / 95;
     21 / 190, 98 / 95,  11 / 190,  1 / 19;
      1 / 190, 11 / 190, 20 / 19,  -(8 / 95);
     11 / 95,   1 / 19,  -(8 / 95), 98 / 95]

lemma P_mat_symm : ∀ i j : Fin 4, P_mat i j = P_mat j i := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [P_mat]

lemma Q_mat_eq : J_mat.transpose * P_mat + P_mat * J_mat = Q_mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, J_mat, P_mat, Q_mat] <;>
    norm_num

/-- Squared Euclidean norm `∑ i, (w i)^2`. -/
def sqNorm4 (w : Fin 4 → ℝ) : ℝ :=
  (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2

/-- Quadratic Lyapunov function `V(w) = wᵀ P w`. -/
def lyapV (w : Fin 4 → ℝ) : ℝ :=
  dotProduct w (P_mat.mulVec w)

/-- Exact rational quadratic form `wᵀ Q w`. -/
def quadQ (w : Fin 4 → ℝ) : ℝ :=
  dotProduct w (Q_mat.mulVec w)

/-- Exact SOS certificate: `wᵀ P w ≥ ‖w‖²` for all `w : Fin 4 → ℝ`. -/
theorem lyapP_ge_sqNorm (w : Fin 4 → ℝ) : sqNorm4 w ≤ lyapV w := by
  have hsos : lyapV w - sqNorm4 w =
      1653 * (w 0 + (599 / 1653) * w 1 + (9 / 551) * w 2 + (-(2 / 1653)) * w 3) ^ 2 +
      (72632 / 1653) * (w 1 + (3357 / 10376) * w 2 + (-(13679 / 72632)) * w 3) ^ 2 +
      (175973 / 10376) * (w 2 + (-(231281 / 175973)) * w 3) ^ 2 +
      (905095 / 175973) * (w 3) ^ 2 := by
    simp [lyapV, sqNorm4, P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hnn : 0 ≤ lyapV w - sqNorm4 w := by rw [hsos]; positivity
  linarith

/-- Exact SOS certificate: `wᵀ Q w ≥ (1/2) ‖w‖²` for all `w : Fin 4 → ℝ`. -/
theorem lyapQ_ge_half_sqNorm (w : Fin 4 → ℝ) : (1 / 2) * sqNorm4 w ≤ quadQ w := by
  have hsos : quadQ w - (1 / 2) * sqNorm4 w =
      (29 / 38) * (w 0 + (21 / 145) * w 1 + (1 / 145) * w 2 + (22 / 145) * w 3) ^ 2 +
      (7102 / 13775) * (w 1 + (787 / 7102) * w 2 + (247 / 3551) * w 3) ^ 2 +
      (368559 / 674690) * (w 2 + (-(20012 / 122853)) * w 3) ^ 2 +
      (3867171 / 7780690) * (w 3) ^ 2 := by
    simp [quadQ, sqNorm4, Q_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hnn : 0 ≤ quadQ w - (1 / 2) * sqNorm4 w := by rw [hsos]; positivity
  linarith

/-- Exact Lyapunov algebraic identity: `2 ⟨P w, J w⟩ = wᵀ Q w`. -/
lemma two_dot_P_J (w : Fin 4 → ℝ) :
    2 * dotProduct (P_mat.mulVec w) (J_mat.mulVec w) = quadQ w := by
  simp [quadQ, Q_mat, P_mat, J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Cauchy–Schwarz bound on `|⟨P w, r⟩|` using an explicit rational constant `10000`. -/
lemma abs_dot_P_le (w e : Fin 4 → ℝ) :
    |dotProduct (P_mat.mulVec w) e| ≤ 10000 * ‖w‖ * ‖e‖ := by
  have hcoord : ∀ i : Fin 4, |w i| ≤ ‖w‖ := fun i => norm_le_pi_norm w i
  have hce : ∀ i : Fin 4, |e i| ≤ ‖e‖ := fun i => norm_le_pi_norm e i
  have hlin : ∀ (a b c d : ℝ),
      |a * w 0 + b * w 1 + c * w 2 + d * w 3| ≤ (|a| + |b| + |c| + |d|) * ‖w‖ := by
    intro a b c d
    have h1 := abs_add_le (a * w 0 + b * w 1 + c * w 2) (d * w 3)
    have h2 := abs_add_le (a * w 0 + b * w 1) (c * w 2)
    have h3 := abs_add_le (a * w 0) (b * w 1)
    simp only [abs_mul] at h1 h2 h3
    have ha := mul_le_mul_of_nonneg_left (hcoord 0) (abs_nonneg a)
    have hb := mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg b)
    have hc := mul_le_mul_of_nonneg_left (hcoord 2) (abs_nonneg c)
    have hd := mul_le_mul_of_nonneg_left (hcoord 3) (abs_nonneg d)
    linarith
  have h0 : |(1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3) * e 0| ≤ 2282 * ‖w‖ * ‖e‖ := by
    rw [abs_mul]
    have hb := hlin 1654 599 27 (-2)
    have hnum : |1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3| ≤ 2282 * ‖w‖ := by
      calc |1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3|
          ≤ (|(1654 : ℝ)| + |599| + |27| + |-2|) * ‖w‖ := hb
        _ = 2282 * ‖w‖ := by norm_num
    calc |1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3| * |e 0|
        ≤ (2282 * ‖w‖) * ‖e‖ := mul_le_mul hnum (hce 0) (abs_nonneg _) (by positivity)
      _ = 2282 * ‖w‖ * ‖e‖ := by ring
  have h1 : |(599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3) * e 1| ≤ 894 * ‖w‖ * ‖e‖ := by
    rw [abs_mul]
    have hb := hlin 599 262 24 (-9)
    have hnum : |599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3| ≤ 894 * ‖w‖ := by
      calc |599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3|
          ≤ (|(599 : ℝ)| + |262| + |24| + |-9|) * ‖w‖ := hb
        _ = 894 * ‖w‖ := by norm_num
    calc |599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3| * |e 1|
        ≤ (894 * ‖w‖) * ‖e‖ := mul_le_mul hnum (hce 1) (abs_nonneg _) (by positivity)
      _ = 894 * ‖w‖ * ‖e‖ := by ring
  have h2 : |(27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3) * e 2| ≤ 99 * ‖w‖ * ‖e‖ := by
    rw [abs_mul]
    have hb := hlin 27 24 23 (-25)
    have hnum : |27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3| ≤ 99 * ‖w‖ := by
      calc |27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3|
          ≤ (|(27 : ℝ)| + |24| + |23| + |-25|) * ‖w‖ := hb
        _ = 99 * ‖w‖ := by norm_num
    calc |27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3| * |e 2|
        ≤ (99 * ‖w‖) * ‖e‖ := mul_le_mul hnum (hce 2) (abs_nonneg _) (by positivity)
      _ = 99 * ‖w‖ * ‖e‖ := by ring
  have h3 : |((-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3) * e 3| ≤ 73 * ‖w‖ * ‖e‖ := by
    rw [abs_mul]
    have hb := hlin (-2) (-9) (-25) 37
    have hnum : |(-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3| ≤ 73 * ‖w‖ := by
      calc |(-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3|
          ≤ (|(-2 : ℝ)| + |-9| + |-25| + |37|) * ‖w‖ := hb
        _ = 73 * ‖w‖ := by norm_num
    calc |(-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3| * |e 3|
        ≤ (73 * ‖w‖) * ‖e‖ := mul_le_mul hnum (hce 3) (abs_nonneg _) (by positivity)
      _ = 73 * ‖w‖ * ‖e‖ := by ring
  have hexp : dotProduct (P_mat.mulVec w) e =
      (1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3) * e 0 +
      (599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3) * e 1 +
      (27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3) * e 2 +
      ((-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3) * e 3 := by
    simp [P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hexp]
  have ht1 := abs_add_le
    ((1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3) * e 0 +
     (599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3) * e 1 +
     (27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3) * e 2)
    (((-2) * w 0 + (-9) * w 1 + (-25) * w 2 + 37 * w 3) * e 3)
  have ht2 := abs_add_le
    ((1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3) * e 0 +
     (599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3) * e 1)
    ((27 * w 0 + 24 * w 1 + 23 * w 2 + (-25) * w 3) * e 2)
  have ht3 := abs_add_le
    ((1654 * w 0 + 599 * w 1 + 27 * w 2 + (-2) * w 3) * e 0)
    ((599 * w 0 + 262 * w 1 + 24 * w 2 + (-9) * w 3) * e 1)
  have hwnn : 0 ≤ ‖w‖ * ‖e‖ := mul_nonneg (norm_nonneg w) (norm_nonneg e)
  linarith

/-- Comparison between the sup-norm squared `‖w‖²` and `sqNorm4 w`. -/
lemma norm_sq_le_sqNorm4 (w : Fin 4 → ℝ) : ‖w‖ ^ 2 ≤ sqNorm4 w := by
  have h : ‖w‖ ≤ Real.sqrt (sqNorm4 w) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> simp [sqNorm4] <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hsq := pow_le_pow_left₀ (norm_nonneg w) h 2
  rw [Real.sq_sqrt (by unfold sqNorm4; positivity)] at hsq
  exact hsq

/-! ## 4. Smoothness and Exact Fréchet Derivative `DF(0) = J` -/

lemma piOfW_contDiffOn : ContDiffOn ℝ 1 piOfW feasibleW := by
  have hc : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w : Fin 4 → ℝ => 1 + w i) feasibleW :=
    fun i => contDiffOn_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffOn)
  unfold piOfW
  exact contDiffOn_const.sub (contDiffOn_const.mul
    ((hc 2).div (hc 3) (fun w hw => hw.2.2.2.2.ne')))

lemma calvoF_contDiffOn : ContDiffOn ℝ 1 calvoF feasibleW := by
  have hc : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w : Fin 4 → ℝ => 1 + w i) feasibleW :=
    fun i => contDiffOn_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffOn)
  have hpi : ContDiffOn ℝ 1 piOfW feasibleW := piOfW_contDiffOn
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · change ContDiffOn ℝ 1 (fun w => (1 + w 0) * (exR (piOfW w) - piOfW w - 1 / 10)) feasibleW
    exact (hc 0).mul (((exR_contDiff.comp_contDiffOn hpi).sub hpi).sub contDiffOn_const)
  · change ContDiffOn ℝ 1
      (fun w => (1 / 190 : ℝ) * ((1 + w 2) / (1 + w 3)) ^ 2 - (1 / 10 - 2 * piOfW w) * (1 + w 1))
      feasibleW
    have hrat : ContDiffOn ℝ 1 (fun w => (1 + w 2) / (1 + w 3)) feasibleW :=
      (hc 2).div (hc 3) (fun w hw => hw.2.2.2.2.ne')
    exact (contDiffOn_const.mul (hrat.pow 2)).sub
      ((contDiffOn_const.sub (contDiffOn_const.mul hpi)).mul (hc 1))
  · change ContDiffOn ℝ 1 (fun w => (1 / 5 - piOfW w) * (1 + w 2) - 29 / 190) feasibleW
    exact ((contDiffOn_const.sub hpi).mul (hc 2)).sub contDiffOn_const
  · change ContDiffOn ℝ 1
      (fun w => (1 / 5 - 2 * piOfW w) * (1 + w 3) -
        (2 / 19) * ((1 + w 0) ^ 2 * (1 + w 1)) / (2 - (1 + w 0) * (1 + w 1))) feasibleW
    refine ((contDiffOn_const.sub (contDiffOn_const.mul hpi)).mul (hc 3)).sub ?_
    apply ContDiffOn.div
    · exact contDiffOn_const.mul (((hc 0).pow 2).mul (hc 1))
    · exact contDiffOn_const.sub ((hc 0).mul (hc 1))
    · intro w hw; linarith [hw.2.2.1]

/-- Helper for `HasFDerivAt` of a quotient `f / g` into `ℝ`. -/
lemma hasFDerivAt_div_real {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun w => f w / g w)
      ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun w => (g w)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun w => f w * (g w)⁻¹)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := hf.mul hinv
  have hmul' : HasFDerivAt (fun w => f w / g w)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := by
    convert hmul using 1; ext w; exact div_eq_mul_inv (f w) (g w)
  refine hmul'.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private abbrev proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private lemma one_add_proj_hasFDerivAt (i : Fin 4) :
    HasFDerivAt (fun w : Fin 4 → ℝ => 1 + w i) (proj4 i) 0 :=
  (proj4 i).hasFDerivAt.const_add (1 : ℝ)

private lemma piOfW_hasFDerivAt_zero :
    HasFDerivAt piOfW (-(1 / 19 : ℝ) • (proj4 2 - proj4 3)) 0 := by
  unfold piOfW
  have hdiv := hasFDerivAt_div_real (one_add_proj_hasFDerivAt 2) (one_add_proj_hasFDerivAt 3)
    (by norm_num : (1 : ℝ) + (0 : Fin 4 → ℝ) 3 ≠ 0)
  have h1 := (hdiv.const_mul (1 / 19 : ℝ)).const_sub (1 / 10 : ℝ)
  refine h1.congr_fderiv ?_
  ext v
  simp [proj4]

private lemma calvoF_0_hasFDerivAt_zero :
    HasFDerivAt (fun w : Fin 4 → ℝ => calvoF w 0)
      ((proj4 0).comp (J_mat.mulVecLin.toContinuousLinearMap)) 0 := by
  have hpi := piOfW_hasFDerivAt_zero
  have hR_base : HasDerivAt exR Rp_star (piOfW 0) := by
    rw [piOfW_zero, ← exR'_at_pi_star]
    exact exR_hasDerivAt π_star
  have hR : HasFDerivAt (fun w => exR (piOfW w))
      (Rp_star • (-(1 / 19 : ℝ) • (proj4 2 - proj4 3))) 0 :=
    hR_base.comp_hasFDerivAt 0 hpi
  have hinner := (hR.sub hpi).sub_const (1 / 10 : ℝ)
  have hmul := (one_add_proj_hasFDerivAt 0).mul hinner
  refine hmul.congr_fderiv ?_
  ext v
  simp only [proj4, J_mat, piOfW_zero, exR_at_pi_star, r_val, Rp_star,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, dotProduct, Fin.sum_univ_four,
    FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply, ContinuousLinearMap.proj_apply]
  ring

private lemma calvoF_1_hasFDerivAt_zero :
    HasFDerivAt (fun w : Fin 4 → ℝ => calvoF w 1)
      ((proj4 1).comp (J_mat.mulVecLin.toContinuousLinearMap)) 0 := by
  have hpi := piOfW_hasFDerivAt_zero
  have hdiv := hasFDerivAt_div_real (one_add_proj_hasFDerivAt 2) (one_add_proj_hasFDerivAt 3)
    (by norm_num : (1 : ℝ) + (0 : Fin 4 → ℝ) 3 ≠ 0)
  have hsq := (hdiv.pow 2).const_mul (1 / 190 : ℝ)
  have hlin := ((hpi.const_mul 2).const_sub (1 / 10 : ℝ)).mul (one_add_proj_hasFDerivAt 1)
  have hsub := hsq.sub hlin
  refine hsub.congr_fderiv ?_
  ext v
  simp [proj4, J_mat, piOfW_zero, π_star, dotProduct, Fin.sum_univ_four]
  ring

private lemma calvoF_2_hasFDerivAt_zero :
    HasFDerivAt (fun w : Fin 4 → ℝ => calvoF w 2)
      ((proj4 2).comp (J_mat.mulVecLin.toContinuousLinearMap)) 0 := by
  have hpi := piOfW_hasFDerivAt_zero
  have h := ((hpi.const_sub (1 / 5 : ℝ)).mul (one_add_proj_hasFDerivAt 2)).sub_const (29 / 190 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp [proj4, J_mat, piOfW_zero, π_star, dotProduct, Fin.sum_univ_four]
  ring

private lemma calvoF_3_hasFDerivAt_zero :
    HasFDerivAt (fun w : Fin 4 → ℝ => calvoF w 3)
      ((proj4 3).comp (J_mat.mulVecLin.toContinuousLinearMap)) 0 := by
  have hpi := piOfW_hasFDerivAt_zero
  have hleft := ((hpi.const_mul 2).const_sub (1 / 5 : ℝ)).mul (one_add_proj_hasFDerivAt 3)
  have hnum := (((one_add_proj_hasFDerivAt 0).pow 2).mul (one_add_proj_hasFDerivAt 1)).const_mul (2 / 19 : ℝ)
  have hden := ((one_add_proj_hasFDerivAt 0).mul (one_add_proj_hasFDerivAt 1)).const_sub (2 : ℝ)
  have hright := hasFDerivAt_div_real hnum hden
    (by norm_num : (2 : ℝ) - (1 + (0 : Fin 4 → ℝ) 0) * (1 + (0 : Fin 4 → ℝ) 1) ≠ 0)
  have hsub := hleft.sub hright
  refine hsub.congr_fderiv ?_
  ext v
  simp [proj4, J_mat, piOfW_zero, π_star, dotProduct, Fin.sum_univ_four]
  ring

/-- Exact Fréchet derivative of `calvoF` at `0` equals `J_mat.toLin'`. -/
theorem calvoF_hasFDerivAt_zero :
    HasFDerivAt calvoF (J_mat.mulVecLin.toContinuousLinearMap) 0 := by
  have hcomp : ∀ i : Fin 4,
      HasFDerivAt (fun w : Fin 4 → ℝ => calvoF w i)
        ((proj4 i).comp (J_mat.mulVecLin.toContinuousLinearMap)) 0 := by
    intro i
    fin_cases i
    · exact calvoF_0_hasFDerivAt_zero
    · exact calvoF_1_hasFDerivAt_zero
    · exact calvoF_2_hasFDerivAt_zero
    · exact calvoF_3_hasFDerivAt_zero
  have hpi_all := hasFDerivAt_pi.mpr hcomp
  refine hpi_all.congr_fderiv ?_
  ext v i
  simp [proj4]

/-! ## 5. Lyapunov Repeller Theorem (No Non-Constant Converging Path) -/

/-- Near `w = 0`, `V(w(t))` has derivative `≥ (1/4) ‖w(t)‖² ≥ 0`. -/
lemma exists_lyap_radius :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ w : Fin 4 → ℝ, ‖w‖ ≤ δ₀ →
        (1 / 4) * sqNorm4 w ≤ 2 * dotProduct (P_mat.mulVec w) (calvoF w) := by
  have hlittle := calvoF_hasFDerivAt_zero.isLittleO
  have hbound : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ),
      ‖calvoF w - calvoF 0 - J_mat.mulVec w‖ ≤ (1 / 80000 : ℝ) * ‖w - 0‖ := by
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      hlittle.bound (by norm_num : (0 : ℝ) < 1 / 80000)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r₀, hr₀, hball⟩ := hbound
  refine ⟨r₀ / 2, by linarith, ?_⟩
  intro w hw
  have hmem : dist w 0 < r₀ := by
    rw [dist_zero_right]; linarith
  have hrem : ‖calvoF w - J_mat.mulVec w‖ ≤ (1 / 80000 : ℝ) * ‖w‖ := by
    simpa [calvoF_zero] using hball hmem
  have hsplit : 2 * dotProduct (P_mat.mulVec w) (calvoF w) =
      quadQ w + 2 * dotProduct (P_mat.mulVec w) (calvoF w - J_mat.mulVec w) := by
    have hadd : calvoF w = J_mat.mulVec w + (calvoF w - J_mat.mulVec w) := by abel
    conv_lhs => rw [hadd]
    rw [dotProduct_add, mul_add, two_dot_P_J]
  have hpert : |2 * dotProduct (P_mat.mulVec w) (calvoF w - J_mat.mulVec w)| ≤
      (1 / 4) * sqNorm4 w := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |dotProduct (P_mat.mulVec w) (calvoF w - J_mat.mulVec w)|
        ≤ 2 * (10000 * ‖w‖ * ‖calvoF w - J_mat.mulVec w‖) := by
          gcongr; exact abs_dot_P_le w (calvoF w - J_mat.mulVec w)
      _ ≤ 2 * (10000 * ‖w‖ * ((1 / 80000 : ℝ) * ‖w‖)) := by gcongr
      _ = (1 / 4) * ‖w‖ ^ 2 := by ring
      _ ≤ (1 / 4) * sqNorm4 w := by gcongr; exact norm_sq_le_sqNorm4 w
  have hQ := lyapQ_ge_half_sqNorm w
  linarith [hsplit, (abs_le.mp hpert).1, hQ]

/-- Derivative of `t ↦ lyapV (w t)` along a solution `w' = calvoF w`. -/
lemma lyapV_hasDerivAt (w : ℝ → Fin 4 → ℝ) {t : ℝ}
    (hw : HasDerivAt w (calvoF (w t)) t) :
    HasDerivAt (fun s => lyapV (w s)) (2 * dotProduct (P_mat.mulVec (w t)) (calvoF (w t))) t := by
  have hcoord : ∀ i : Fin 4, HasDerivAt (fun s => w s i) (calvoF (w t) i) t :=
    fun i => by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
      exact h
  have hexp : ∀ s, lyapV (w s) =
      ∑ i : Fin 4, ∑ j : Fin 4, P_mat i j * (w s i * w s j) := by
    intro s
    simp [lyapV, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hsum : HasDerivAt (fun s => ∑ i : Fin 4, ∑ j : Fin 4, P_mat i j * (w s i * w s j))
      (∑ i : Fin 4, ∑ j : Fin 4, P_mat i j * (calvoF (w t) i * w t j + w t i * calvoF (w t) j)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hcoord i).mul (hcoord j)).const_mul (P_mat i j)
  convert hsum using 1
  · ext s; exact hexp s
  · simp [P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Core Repeller Theorem (relative-deviation coordinates):**
ANY feasible solution `w` on `[0, ∞)` of `w' = calvoF w` that converges to `0` must be
identically `0` on `[0, ∞)`. No existence or uniqueness assumption is made. -/
theorem repeller_no_converging_path
    (w : ℝ → Fin 4 → ℝ)
    (hfeas : ∀ t ≥ (0 : ℝ), w t ∈ feasibleW)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt w (calvoF (w t)) t)
    (hconv : Tendsto w atTop (𝓝 0)) :
    ∀ t ≥ (0 : ℝ), w t = 0 := by
  obtain ⟨δ₀, hδ₀, hlyap⟩ := exists_lyap_radius
  -- Step 1: pick T ≥ 0 such that ‖w t‖ ≤ δ₀ for all t ≥ T
  have hev : ∀ᶠ t in atTop, ‖w t‖ ≤ δ₀ := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hconv).eventually (ge_mem_nhds hδ₀)
    filter_upwards [this] with t ht
    simpa using ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hsmall : ∀ t ≥ T, ‖w t‖ ≤ δ₀ := fun t ht => hT₀ t (le_trans (le_max_left T₀ 0) ht)
  -- Step 2: V(w(t)) is nondecreasing on [T, ∞)
  have hV_deriv : ∀ t ≥ T,
      HasDerivAt (fun s => lyapV (w s)) (2 * dotProduct (P_mat.mulVec (w t)) (calvoF (w t))) t :=
    fun t ht => lyapV_hasDerivAt w (hderiv t (le_trans hT_nonneg ht))
  have hV_mono : MonotoneOn (fun s => lyapV (w s)) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · intro t ht; exact (hV_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hV_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hV_deriv t (le_of_lt ht)).deriv]
      have h1 := hlyap (w t) (hsmall t (le_of_lt ht))
      have h2 : 0 ≤ sqNorm4 (w t) := by unfold sqNorm4; positivity
      linarith
  -- Step 3: V(w(t)) → 0 as t → ∞, so V(w(T)) ≤ 0, hence w(T) = 0
  have hV_cont : Continuous lyapV := by
    unfold lyapV
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fun_prop
  have hV_tendsto : Tendsto (fun s => lyapV (w s)) atTop (𝓝 0) := by
    have hV0 : lyapV 0 = 0 := by simp [lyapV, Matrix.mulVec, dotProduct]
    have h := (hV_cont.tendsto 0).comp hconv
    simpa [hV0, Function.comp_def] using h
  have hw_zero_ge_T : ∀ t ≥ T, w t = 0 := by
    intro t ht
    have hle : lyapV (w t) ≤ 0 := by
      apply ge_of_tendsto hV_tendsto
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hV_mono ht (le_trans ht hs) hs
    have hsq_le : sqNorm4 (w t) ≤ 0 := le_trans (lyapP_ge_sqNorm (w t)) hle
    ext i
    fin_cases i <;> simp [sqNorm4] at hsq_le ⊢ <;>
      nlinarith [sq_nonneg (w t 0), sq_nonneg (w t 1), sq_nonneg (w t 2), sq_nonneg (w t 3)]
  have hwT : w T = 0 := hw_zero_ge_T T le_rfl
  -- Step 4: backward Grönwall on [0, T] using a linear growth bound ‖calvoF x‖ ≤ L * ‖x‖ on K
  let K : Set (Fin 4 → ℝ) := w '' Icc 0 T
  have hw_cont : ContinuousOn w (Icc 0 T) := fun t ht =>
    (hderiv t ht.1).continuousAt.continuousWithinAt
  have hK_compact : IsCompact K := isCompact_Icc.image_of_continuousOn hw_cont
  have hK_sub : K ⊆ feasibleW := by
    rintro x ⟨t, ht, rfl⟩
    exact hfeas t ht.1
  -- Near 0, DF(0) = J implies ‖calvoF x‖ ≤ (‖J‖ + 1) * ‖x‖
  have hJ_bound : ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ),
      ‖calvoF x - J_mat.mulVec x‖ ≤ 1 * ‖x‖ := by
    have h := calvoF_hasFDerivAt_zero.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
    simpa [calvoF_zero, LinearMap.coe_toContinuousLinearMap'] using h
  rw [Metric.eventually_nhds_iff] at hJ_bound
  obtain ⟨r₁, hr₁, hball₁⟩ := hJ_bound
  let L₀ : ℝ := ‖J_mat.mulVecLin.toContinuousLinearMap‖ + 1
  -- Away from 0 on the compact set K \ ball 0 r₁, ‖calvoF x‖ is bounded by some M ≥ 0
  let K_far : Set (Fin 4 → ℝ) := K \ Metric.ball 0 r₁
  have hK_far_compact : IsCompact K_far := hK_compact.diff Metric.isOpen_ball
  have hF_cont_far : ContinuousOn calvoF K_far :=
    calvoF_contDiffOn.continuousOn.mono (fun x hx => hK_sub hx.1)
  obtain ⟨M, hM⟩ := hK_far_compact.exists_bound_of_continuousOn hF_cont_far
  let L : ℝ := max L₀ (max M 0 / r₁)
  have hL_nonneg : 0 ≤ L := le_trans (by dsimp [L₀]; positivity) (le_max_left _ _)
  have hF_growth : ∀ x ∈ K, ‖calvoF x‖ ≤ L * ‖x‖ := by
    intro x hx
    by_cases hnear : x ∈ Metric.ball 0 r₁
    · have hrem : ‖calvoF x - J_mat.mulVec x‖ ≤ ‖x‖ := by
        simpa using hball₁ (by simpa [Metric.mem_ball] using hnear)
      have hJx : ‖J_mat.mulVec x‖ ≤ ‖J_mat.mulVecLin.toContinuousLinearMap‖ * ‖x‖ :=
        J_mat.mulVecLin.toContinuousLinearMap.le_opNorm x
      have htri : ‖calvoF x‖ ≤ ‖calvoF x - J_mat.mulVec x‖ + ‖J_mat.mulVec x‖ := by
        calc ‖calvoF x‖ = ‖(calvoF x - J_mat.mulVec x) + J_mat.mulVec x‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      have h1 : ‖calvoF x‖ ≤ L₀ * ‖x‖ := by dsimp [L₀]; linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
    · have hfar : x ∈ K_far := ⟨hx, hnear⟩
      have hx_norm : r₁ ≤ ‖x‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnear
      have hFx : ‖calvoF x‖ ≤ max M 0 := le_trans (hM x hfar) (le_max_left _ _)
      have h1 : max M 0 = (max M 0 / r₁) * r₁ := by field_simp [hr₁.ne']
      calc ‖calvoF x‖ ≤ max M 0 := hFx
        _ = (max M 0 / r₁) * r₁ := h1
        _ ≤ (max M 0 / r₁) * ‖x‖ := mul_le_mul_of_nonneg_left hx_norm (by positivity)
        _ ≤ L * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  -- Function g(t) = exp(8 L t) * sqNorm4(w(t)) is nondecreasing on [0, T]
  let g : ℝ → ℝ := fun t => Real.exp (8 * L * t) * sqNorm4 (w t)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt g (Real.exp (8 * L * t) *
        (8 * L * sqNorm4 (w t) + 2 * dotProduct (w t) (calvoF (w t)))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (8 * L * s))
        ((8 * L) * Real.exp (8 * L * t)) t := by
      have := ((hasDerivAt_id t).const_mul (8 * L)).exp
      simpa [mul_comm] using this
    have hc : ∀ i : Fin 4, HasDerivAt (fun s => w s i) (calvoF (w t) i) t :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t (hderiv t ht.1)
    have hsq : HasDerivAt (fun s => sqNorm4 (w s))
        (2 * dotProduct (w t) (calvoF (w t))) t := by
      have h0 := (hc 0).pow 2
      have h1 := (hc 1).pow 2
      have h2 := (hc 2).pow 2
      have h3 := (hc 3).pow 2
      have hs := ((h0.add h1).add h2).add h3
      exact hs.congr_deriv (by simp only [dotProduct, Fin.sum_univ_four]; ring)
    have hmul := hE.mul hsq
    convert hmul using 1
    ring
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro t ht; exact (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      exact (hg_deriv t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      rw [(hg_deriv t ht').deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hF_le : ‖calvoF (w t)‖ ≤ L * ‖w t‖ := hF_growth (w t) ⟨t, ht', rfl⟩
      have hdot_le : |dotProduct (w t) (calvoF (w t))| ≤ 4 * L * sqNorm4 (w t) := by
        have hF_c : ∀ i : Fin 4, |calvoF (w t) i| ≤ L * ‖w t‖ :=
          fun i => le_trans (norm_le_pi_norm (calvoF (w t)) i) hF_le
        have hwt_c : ∀ i : Fin 4, |w t i| ≤ ‖w t‖ :=
          fun i => norm_le_pi_norm (w t) i
        have hprod : ∀ i : Fin 4, |w t i * calvoF (w t) i| ≤ L * ‖w t‖ ^ 2 := by
          intro i
          rw [abs_mul]
          calc |w t i| * |calvoF (w t) i|
              ≤ ‖w t‖ * (L * ‖w t‖) := mul_le_mul (hwt_c i) (hF_c i) (abs_nonneg _) (by positivity)
            _ = L * ‖w t‖ ^ 2 := by ring
        simp only [dotProduct, Fin.sum_univ_four]
        have ha1 := abs_add_le (w t 0 * calvoF (w t) 0 + w t 1 * calvoF (w t) 1 + w t 2 * calvoF (w t) 2)
          (w t 3 * calvoF (w t) 3)
        have ha2 := abs_add_le (w t 0 * calvoF (w t) 0 + w t 1 * calvoF (w t) 1)
          (w t 2 * calvoF (w t) 2)
        have ha3 := abs_add_le (w t 0 * calvoF (w t) 0) (w t 1 * calvoF (w t) 1)
        have hnsq := norm_sq_le_sqNorm4 (w t)
        nlinarith [hprod 0, hprod 1, hprod 2, hprod 3]
      linarith [(abs_le.mp hdot_le).1]
  -- Conclude for all t ≥ 0
  intro t ht
  by_cases hle : t ≤ T
  · have hgT : g T = 0 := by simp [g, hwT, sqNorm4]
    have hgt_le : g t ≤ 0 := by
      rw [← hgT]
      exact hg_mono ⟨ht, hle⟩ ⟨hT_nonneg, le_rfl⟩ hle
    have hsq_le : sqNorm4 (w t) ≤ 0 := by
      have hpos : 0 < Real.exp (8 * L * t) := Real.exp_pos _
      by_contra h
      push Not at h
      linarith [mul_pos hpos h]
    ext i
    fin_cases i <;> simp [sqNorm4] at hsq_le ⊢ <;>
      nlinarith [sq_nonneg (w t 0), sq_nonneg (w t 1), sq_nonneg (w t 2), sq_nonneg (w t 3)]
  · exact hw_zero_ge_T t (le_of_not_ge hle)

/-! ## 6. Original-Variable Theorems, Fiscal Dominance (`α = 0`), and Joint Witness -/

/-- Exact inflation as a function of `(x₁, x₂)` for `ε = 2`, `δ = 1/10`. -/
def piOfX (x1 x2 : ℝ) : ℝ := δ_val * (1 - x1 / (ε_val * x2))

/-- **Main Theorem (original variables `(y, Δ, x₁, x₂)`):**
Take ANY functions `y, Δ, x₁, x₂ : ℝ → ℝ` on `[0, ∞)` that satisfy the exact nonlinear
unindexed continuous-time Calvo real block (2) (with `u(c) = log c`,
`z(h) = (200/29)(-h - log(1 - h))`, `exR`, `ε = 2`, `δ = r = 1/10`), are feasible,
and converge to the target steady state `(y*, Δ*, x₁*, x₂*)`. Then all four are constant. -/
theorem no_nonconst_converging_path
    (y Δ x1 x2 : ℝ → ℝ)
    (hfeas : ∀ t ≥ (0 : ℝ),
      0 < y t ∧ 0 < Δ t ∧ Δ t * y t < 1 ∧ 0 < x1 t ∧ 0 < x2 t)
    (hy : ∀ t ≥ (0 : ℝ), HasDerivAt y (y t * (exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) - r_val)) t)
    (hΔ : ∀ t ≥ (0 : ℝ), HasDerivAt Δ
      (δ_val * (x1 t / (ε_val * x2 t)) ^ 2 - (δ_val - ε_val * piOfX (x1 t) (x2 t)) * Δ t) t)
    (hx1 : ∀ t ≥ (0 : ℝ), HasDerivAt x1
      ((r_val + δ_val - piOfX (x1 t) (x2 t)) * x1 t - 1) t)
    (hx2 : ∀ t ≥ (0 : ℝ), HasDerivAt x2
      ((r_val + δ_val - ε_val * piOfX (x1 t) (x2 t)) * x2 t - exZ' (Δ t * y t) * y t) t)
    (hy_conv : Tendsto y atTop (𝓝 y_star))
    (hΔ_conv : Tendsto Δ atTop (𝓝 Δ_star))
    (hx1_conv : Tendsto x1 atTop (𝓝 x1_star))
    (hx2_conv : Tendsto x2 atTop (𝓝 x2_star)) :
    ∀ t ≥ (0 : ℝ), y t = y_star ∧ Δ t = Δ_star ∧ x1 t = x1_star ∧ x2 t = x2_star := by
  let w : ℝ → Fin 4 → ℝ := fun t =>
    ![y t / y_star - 1, Δ t / Δ_star - 1, x1 t / x1_star - 1, x2 t / x2_star - 1]
  have hy_pos : (0 : ℝ) < y_star := by unfold y_star; norm_num
  have hΔ_pos : (0 : ℝ) < Δ_star := by unfold Δ_star; norm_num
  have hx1_pos : (0 : ℝ) < x1_star := by unfold x1_star; norm_num
  have hx2_pos : (0 : ℝ) < x2_star := by unfold x2_star; norm_num
  have hw_feas : ∀ t ≥ (0 : ℝ), w t ∈ feasibleW := by
    intro t ht
    obtain ⟨hyt, hΔt, hht, hx1t, hx2t⟩ := hfeas t ht
    dsimp [feasibleW, w]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp; exact div_pos hyt hy_pos
    · simp; exact div_pos hΔt hΔ_pos
    · simp
      have hmul : (y t / y_star) * (Δ t / Δ_star) = 2 * (Δ t * y t) := by
        unfold y_star Δ_star; ring
      rw [hmul]; linarith
    · simp; exact div_pos hx1t hx1_pos
    · simp; exact div_pos hx2t hx2_pos
  have hw_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt w (calvoF (w t)) t := by
    intro t ht
    obtain ⟨hyt, hΔt, hht, hx1t, hx2t⟩ := hfeas t ht
    have hpt : piOfW (w t) = piOfX (x1 t) (x2 t) := by
      unfold piOfW piOfX w δ_val ε_val x1_star x2_star
      simp
      have hx2ne : x2 t ≠ 0 := hx2t.ne'
      field_simp [hx2ne]
      ring
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((hy t ht).div_const y_star).sub_const 1
      have heq : (1 + (y t / y_star - 1)) * (exR (piOfW (w t)) - piOfW (w t) - 1 / 10) =
          y t * (exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) - r_val) / y_star := by
        rw [hpt]; unfold r_val; field_simp [hy_pos.ne']; ring
      exact (show HasDerivAt (fun x => w x 0) _ t from h).congr_deriv heq.symm
    · have h := ((hΔ t ht).div_const Δ_star).sub_const 1
      have heq : (1 / 190 : ℝ) * ((1 + (x1 t / x1_star - 1)) / (1 + (x2 t / x2_star - 1))) ^ 2 -
          (1 / 10 - 2 * piOfW (w t)) * (1 + (Δ t / Δ_star - 1)) =
          (δ_val * (x1 t / (ε_val * x2 t)) ^ 2 - (δ_val - ε_val * piOfX (x1 t) (x2 t)) * Δ t) / Δ_star := by
        rw [hpt]; unfold δ_val ε_val Δ_star x1_star x2_star
        have hx2ne : x2 t ≠ 0 := hx2t.ne'
        field_simp [hx2ne]; ring
      exact (show HasDerivAt (fun x => w x 1) _ t from h).congr_deriv heq.symm
    · have h := ((hx1 t ht).div_const x1_star).sub_const 1
      have heq : (1 / 5 - piOfW (w t)) * (1 + (x1 t / x1_star - 1)) - 29 / 190 =
          ((r_val + δ_val - piOfX (x1 t) (x2 t)) * x1 t - 1) / x1_star := by
        rw [hpt]; unfold r_val δ_val x1_star; norm_num; ring
      exact (show HasDerivAt (fun x => w x 2) _ t from h).congr_deriv heq.symm
    · have h := ((hx2 t ht).div_const x2_star).sub_const 1
      have heq : (1 / 5 - 2 * piOfW (w t)) * (1 + (x2 t / x2_star - 1)) -
          (2 / 19) * ((1 + (y t / y_star - 1)) ^ 2 * (1 + (Δ t / Δ_star - 1))) /
            (2 - (1 + (y t / y_star - 1)) * (1 + (Δ t / Δ_star - 1))) =
          ((r_val + δ_val - ε_val * piOfX (x1 t) (x2 t)) * x2 t - exZ' (Δ t * y t) * y t) / x2_star := by
        rw [hpt]; unfold r_val δ_val ε_val exZ' z_scale x2_star y_star Δ_star
        have h1h : 1 - Δ t * y t ≠ 0 := by linarith
        have h2d : 2 - y t / (19 / 200) * (Δ t / (100 / 19)) ≠ 0 := by
          have : y t / (19 / 200) * (Δ t / (100 / 19)) = 2 * (Δ t * y t) := by ring
          rw [this]; linarith
        have hden1 : (2 : ℝ) * 19 * 100 - (19 + (y t * 200 - 19)) * (100 + (19 * Δ t - 100)) =
            3800 * (1 - y t * Δ t) := by ring
        field_simp [h1h, h2d]
        rw [hden1]
        field_simp [show (1 : ℝ) - y t * Δ t ≠ 0 by linarith]
        ring
      exact (show HasDerivAt (fun x => w x 3) _ t from h).congr_deriv heq.symm
  have hw_conv : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have := (hy_conv.div_const y_star).sub_const 1
      simpa [w, hy_pos.ne'] using this
    · have := (hΔ_conv.div_const Δ_star).sub_const 1
      simpa [w, hΔ_pos.ne'] using this
    · have := (hx1_conv.div_const x1_star).sub_const 1
      simpa [w, hx1_pos.ne'] using this
    · have := (hx2_conv.div_const x2_star).sub_const 1
      simpa [w, hx2_pos.ne'] using this
  have hzero := repeller_no_converging_path w hw_feas hw_deriv hw_conv
  intro t ht
  have hwt := hzero t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := congrFun hwt 0; dsimp [w] at h0; exact (div_eq_one_iff_eq hy_pos.ne').mp (by linarith)
  · have h1 := congrFun hwt 1; dsimp [w] at h1; exact (div_eq_one_iff_eq hΔ_pos.ne').mp (by linarith)
  · have h2 := congrFun hwt 2; dsimp [w] at h2; exact (div_eq_one_iff_eq hx1_pos.ne').mp (by linarith)
  · have h3 := congrFun hwt 3; dsimp [w] at h3; exact (div_eq_one_iff_eq hx2_pos.ne').mp (by linarith)

/-- **Pure fiscal dominance (`α = 0`, constant surplus `sbar > 0`):**
Any feasible equilibrium converging to the target steady state and satisfying the household
transversality condition `exp(-∫₀ᵗ (R(π) - π) dv) b(t) → 0` must start at `(Δ*, b*)`
and remain identically at the steady state. -/
theorem fiscal_dominance_converging_implies_steady_state
    (y Δ x1 x2 b : ℝ → ℝ) (sbar : ℝ)
    (hfeas : ∀ t ≥ (0 : ℝ),
      0 < y t ∧ 0 < Δ t ∧ Δ t * y t < 1 ∧ 0 < x1 t ∧ 0 < x2 t)
    (hy : ∀ t ≥ (0 : ℝ), HasDerivAt y (y t * (exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) - r_val)) t)
    (hΔ : ∀ t ≥ (0 : ℝ), HasDerivAt Δ
      (δ_val * (x1 t / (ε_val * x2 t)) ^ 2 - (δ_val - ε_val * piOfX (x1 t) (x2 t)) * Δ t) t)
    (hx1 : ∀ t ≥ (0 : ℝ), HasDerivAt x1
      ((r_val + δ_val - piOfX (x1 t) (x2 t)) * x1 t - 1) t)
    (hx2 : ∀ t ≥ (0 : ℝ), HasDerivAt x2
      ((r_val + δ_val - ε_val * piOfX (x1 t) (x2 t)) * x2 t - exZ' (Δ t * y t) * y t) t)
    (hb : ∀ t ≥ (0 : ℝ), HasDerivAt b
      ((exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t)) * b t - sbar) t)
    (hy_conv : Tendsto y atTop (𝓝 y_star))
    (hΔ_conv : Tendsto Δ atTop (𝓝 Δ_star))
    (hx1_conv : Tendsto x1 atTop (𝓝 x1_star))
    (hx2_conv : Tendsto x2 atTop (𝓝 x2_star))
    (htvc : Tendsto (fun t => Real.exp (-(∫ v in (0 : ℝ)..t,
        (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)))) * b t) atTop (𝓝 0)) :
    ∀ t ≥ (0 : ℝ),
      y t = y_star ∧ Δ t = Δ_star ∧ x1 t = x1_star ∧ x2 t = x2_star ∧ b t = 10 * sbar := by
  have hreal := no_nonconst_converging_path y Δ x1 x2 hfeas hy hΔ hx1 hx2
    hy_conv hΔ_conv hx1_conv hx2_conv
  have hpi_const : ∀ t ≥ (0 : ℝ), piOfX (x1 t) (x2 t) = π_star := by
    intro t ht
    obtain ⟨_, _, hx1t, hx2t⟩ := hreal t ht
    rw [hx1t, hx2t]
    unfold piOfX δ_val ε_val x1_star x2_star π_star
    norm_num
  have hrr_const : ∀ t ≥ (0 : ℝ), exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) = r_val := by
    intro t ht
    rw [hpi_const t ht, exR_at_pi_star]
    ring
  -- Along any path with constant real rate r = 1/10, q(t) = exp(-r t) * b(t) satisfies q'(t) = -exp(-r t) * sbar
  let q : ℝ → ℝ := fun t => Real.exp (-r_val * t) * b t
  have hq_eq_tvc : ∀ t ≥ (0 : ℝ),
      Real.exp (-(∫ v in (0 : ℝ)..t, (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)))) * b t = q t := by
    intro t ht
    have hint : ∫ v in (0 : ℝ)..t, (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)) = r_val * t := by
      have : ∫ v in (0 : ℝ)..t, (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)) =
          ∫ _v in (0 : ℝ)..t, r_val := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le ht] at hv
        exact hrr_const v hv.1
      rw [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    simp [q, hint]
  have hq_tendsto : Tendsto q atTop (𝓝 0) := by
    refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hq_eq_tvc t ht
  -- Exact closed form: q(t) + 10 * sbar * exp(-r t) is constant on [0, ∞)
  let c : ℝ → ℝ := fun t => q t - 10 * sbar * Real.exp (-r_val * t)
  have hc_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt c 0 t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-r_val * s)) (-r_val * Real.exp (-r_val * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-r_val)).exp
      simpa [mul_comm] using this
    have hb' : HasDerivAt b (r_val * b t - sbar) t := by
      simpa [hrr_const t ht] using hb t ht
    have hq' : HasDerivAt q (-Real.exp (-r_val * t) * sbar) t := by
      have := hE.mul hb'
      convert this using 1; ring
    have hc' := hq'.sub (hE.const_mul (10 * sbar))
    convert hc' using 1
    unfold r_val; ring
  have hc_const : ∀ t ≥ (0 : ℝ), c t = c 0 := by
    have hmono : MonotoneOn c (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro s hs; exact (hc_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ici] at hs; exact (hc_deriv s (le_of_lt hs)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Ici] at hs; rw [(hc_deriv s (le_of_lt hs)).deriv]
    have hanti : AntitoneOn c (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · intro s hs; exact (hc_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ici] at hs; exact (hc_deriv s (le_of_lt hs)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Ici] at hs; rw [(hc_deriv s (le_of_lt hs)).deriv]
    intro t ht
    exact le_antisymm (hanti (mem_Ici.mpr le_rfl) ht ht)
      (hmono (mem_Ici.mpr le_rfl) ht ht)
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hE0 : Tendsto (fun t : ℝ => 10 * sbar * Real.exp (-r_val * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => -r_val * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by unfold r_val; norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (10 * sbar)
    simpa [c] using hq_tendsto.sub hE0
  have hc0 : c 0 = 0 := by
    have h1 : Tendsto (fun _ : ℝ => c 0) atTop (𝓝 (c 0)) := tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℝ => c 0) atTop (𝓝 0) := by
      refine hc_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hc_const t ht
    exact tendsto_nhds_unique h1 h2
  intro t ht
  obtain ⟨hyt, hΔt, hx1t, hx2t⟩ := hreal t ht
  refine ⟨hyt, hΔt, hx1t, hx2t, ?_⟩
  have hct : c t = 0 := by rw [hc_const t ht, hc0]
  dsimp [c, q] at hct
  have hpos : Real.exp (-r_val * t) ≠ 0 := (Real.exp_pos _).ne'
  have : Real.exp (-r_val * t) * (b t - 10 * sbar) = 0 := by linarith
  linarith [(mul_eq_zero.mp this).resolve_left hpos]

/-- **Corollary (contrast with Piergallini pp. 25–26):**
For ANY `Δ(0) ≠ 100/19` or ANY `b(0) ≠ 10 * sbar`, NO feasible equilibrium converges to the
target steady state and satisfies the household transversality condition. -/
theorem no_converging_equilibrium_off_steady_state
    (y Δ x1 x2 b : ℝ → ℝ) (sbar : ℝ)
    (hoff : Δ 0 ≠ Δ_star ∨ b 0 ≠ 10 * sbar)
    (hfeas : ∀ t ≥ (0 : ℝ),
      0 < y t ∧ 0 < Δ t ∧ Δ t * y t < 1 ∧ 0 < x1 t ∧ 0 < x2 t)
    (hy : ∀ t ≥ (0 : ℝ), HasDerivAt y (y t * (exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) - r_val)) t)
    (hΔ : ∀ t ≥ (0 : ℝ), HasDerivAt Δ
      (δ_val * (x1 t / (ε_val * x2 t)) ^ 2 - (δ_val - ε_val * piOfX (x1 t) (x2 t)) * Δ t) t)
    (hx1 : ∀ t ≥ (0 : ℝ), HasDerivAt x1
      ((r_val + δ_val - piOfX (x1 t) (x2 t)) * x1 t - 1) t)
    (hx2 : ∀ t ≥ (0 : ℝ), HasDerivAt x2
      ((r_val + δ_val - ε_val * piOfX (x1 t) (x2 t)) * x2 t - exZ' (Δ t * y t) * y t) t)
    (hb : ∀ t ≥ (0 : ℝ), HasDerivAt b
      ((exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t)) * b t - sbar) t)
    (hy_conv : Tendsto y atTop (𝓝 y_star))
    (hΔ_conv : Tendsto Δ atTop (𝓝 Δ_star))
    (hx1_conv : Tendsto x1 atTop (𝓝 x1_star))
    (hx2_conv : Tendsto x2 atTop (𝓝 x2_star))
    (htvc : Tendsto (fun t => Real.exp (-(∫ v in (0 : ℝ)..t,
        (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)))) * b t) atTop (𝓝 0)) :
    False := by
  have h := fiscal_dominance_converging_implies_steady_state y Δ x1 x2 b sbar
    hfeas hy hΔ hx1 hx2 hb hy_conv hΔ_conv hx1_conv hx2_conv htvc 0 le_rfl
  rcases hoff with hΔ0 | hb0
  · exact hΔ0 h.2.1
  · exact hb0 h.2.2.2.2

/-- **Joint satisfiability witness:** the constant steady-state path satisfies every hypothesis
of `fiscal_dominance_converging_implies_steady_state` simultaneously (for any `sbar : ℝ`). -/
theorem steady_state_satisfies_all_hypotheses (sbar : ℝ) :
    let y : ℝ → ℝ := fun _ => y_star
    let Δ : ℝ → ℝ := fun _ => Δ_star
    let x1 : ℝ → ℝ := fun _ => x1_star
    let x2 : ℝ → ℝ := fun _ => x2_star
    let b : ℝ → ℝ := fun _ => 10 * sbar
    (∀ t ≥ (0 : ℝ), 0 < y t ∧ 0 < Δ t ∧ Δ t * y t < 1 ∧ 0 < x1 t ∧ 0 < x2 t) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt y (y t * (exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t) - r_val)) t) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt Δ
      (δ_val * (x1 t / (ε_val * x2 t)) ^ 2 - (δ_val - ε_val * piOfX (x1 t) (x2 t)) * Δ t) t) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt x1 ((r_val + δ_val - piOfX (x1 t) (x2 t)) * x1 t - 1) t) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt x2 ((r_val + δ_val - ε_val * piOfX (x1 t) (x2 t)) * x2 t - exZ' (Δ t * y t) * y t) t) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt b ((exR (piOfX (x1 t) (x2 t)) - piOfX (x1 t) (x2 t)) * b t - sbar) t) ∧
    Tendsto y atTop (𝓝 y_star) ∧
    Tendsto Δ atTop (𝓝 Δ_star) ∧
    Tendsto x1 atTop (𝓝 x1_star) ∧
    Tendsto x2 atTop (𝓝 x2_star) ∧
    Tendsto (fun t => Real.exp (-(∫ v in (0 : ℝ)..t,
        (exR (piOfX (x1 v) (x2 v)) - piOfX (x1 v) (x2 v)))) * b t) atTop (𝓝 0) := by
  have hpi : piOfX x1_star x2_star = π_star := by
    unfold piOfX δ_val ε_val x1_star x2_star π_star; norm_num
  have hrr : exR (piOfX x1_star x2_star) - piOfX x1_star x2_star = r_val := by
    rw [hpi, exR_at_pi_star]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  · intro _ _; unfold y_star Δ_star x1_star x2_star; norm_num
  · intro t _; rw [hrr]; simpa using hasDerivAt_const t y_star
  · intro t _
    have h0 : δ_val * (x1_star / (ε_val * x2_star)) ^ 2 -
        (δ_val - ε_val * piOfX x1_star x2_star) * Δ_star = 0 := by
      rw [hpi]; unfold δ_val ε_val x1_star x2_star Δ_star π_star; norm_num
    rw [h0]; exact hasDerivAt_const t Δ_star
  · intro t _
    have h0 : (r_val + δ_val - piOfX x1_star x2_star) * x1_star - 1 = 0 := by
      rw [hpi]; unfold r_val δ_val x1_star π_star; norm_num
    rw [h0]; exact hasDerivAt_const t x1_star
  · intro t _
    have h0 : (r_val + δ_val - ε_val * piOfX x1_star x2_star) * x2_star -
        exZ' (Δ_star * y_star) * y_star = 0 := by
      rw [hpi]; unfold r_val δ_val ε_val x2_star Δ_star y_star π_star exZ' z_scale; norm_num
    rw [h0]; exact hasDerivAt_const t x2_star
  · intro t _
    have h0 : (exR (piOfX x1_star x2_star) - piOfX x1_star x2_star) * (10 * sbar) - sbar = 0 := by
      rw [hrr]; unfold r_val; ring
    rw [h0]; exact hasDerivAt_const t (10 * sbar)
  · have hsimp : (fun t : ℝ => Real.exp (-(∫ _v in (0 : ℝ)..t,
        (exR (piOfX x1_star x2_star) - piOfX x1_star x2_star))) * (10 * sbar)) =
        fun t : ℝ => Real.exp (-r_val * t) * (10 * sbar) := by
      ext t
      rw [hrr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      congr 2; ring
    rw [hsimp]
    have : Tendsto (fun t : ℝ => -r_val * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by unfold r_val; norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp this).mul_const (10 * sbar)

end PiergalliniSource

#print axioms PiergalliniSource.model_assumptions_verified
#print axioms PiergalliniSource.lyapP_ge_sqNorm
#print axioms PiergalliniSource.lyapQ_ge_half_sqNorm
#print axioms PiergalliniSource.calvoF_hasFDerivAt_zero
#print axioms PiergalliniSource.exists_lyap_radius
#print axioms PiergalliniSource.repeller_no_converging_path
#print axioms PiergalliniSource.no_nonconst_converging_path
#print axioms PiergalliniSource.fiscal_dominance_converging_implies_steady_state
#print axioms PiergalliniSource.no_converging_equilibrium_off_steady_state
#print axioms PiergalliniSource.steady_state_satisfies_all_hypotheses
