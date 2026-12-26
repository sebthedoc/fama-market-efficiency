import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
/-!
# Trade among large traders with private values: when does it exist?

A. S. Kyle, A. A. Obizhaeva, Y. Wang, "Smooth Trading with Overconfidence and Market Power",
Review of Economic Studies 85(1), 2018, 611-662, Supplementary Appendix C, page C-14:

  "Conjecture 2. Existence Condition. An equilibrium with trade exists if and only if k^2 > N/(N-2), (C44)"

and, "in terms of exogenous parameters", if and only if πJ exceeds the bound (C45), with Ω from (C46).
Here `k` is not a parameter: it is the weight of the private value in the signals, determined by (C71).
Their Theorem 7: an equilibrium with positive trading volume exists if and only if the five equations
(C65)-(C69) have a solution with γP > 0 and γS > 0.

**In this file** (`EqTrade` = the five equations as printed, γP > 0, γS > 0, ψnn ≤ 0):
* `exists_unique_k`: every market has exactly one `k > 0` with (C4), (C9), (C10), (C71);
* `conjecture2`: at that `k`, there is a solution if and only if `k^2 > N/(N-2)`;
* `conjecture2_exogenous`: there is a solution if and only if πJ exceeds the bound (C45)-(C46);
* `signs_alone_never_suffice`: with the two signs only, every market has a solution, so the condition
  ψnn ≤ 0 is needed. The authors use it: page C-23, "Take the negative root, which implies private
  signals have positive value".

**On paper only:** the step between equilibrium and the five equations (their Theorem 7), and that ψnn ≤ 0
in an equilibrium, since a trader without inventory may never trade, which is worth the same at all signals.
-/
namespace KOWPrivate

/-- The exogenous parameters. -/
structure Market where
  N : ℕ
  r : ℝ
  A : ℝ
  αD : ℝ
  σD : ℝ
  αG : ℝ
  σG : ℝ
  τI : ℝ
  πJ : ℝ
  hN : 3 ≤ N
  hr : 0 < r
  hA : 0 < A
  hαD : 0 < αD
  hσD : 0 < σD
  hαG : 0 < αG
  hσG : 0 < σG
  hτI : 0 < τI
  hπJ : 0 < πJ

namespace Market
variable (M : Market)

/-- Error variance and precisions that belong to a weight `k`. -/
structure Info (k Ω τ0 τ : ℝ) : Prop where
  hk : 0 < k
  hΩ : 0 < Ω
  C4 : τ0 = Ω*M.σG^2/M.σD^2
  C9 : τ = τ0 + M.τI + (M.N-1)*M.τI/(1+k^2)
  C10 : Ω⁻¹ = 2*M.αG + τ

/-- (C71) -/
def C71 (k Ω τ : ℝ) : Prop :=
  k = (M.r+M.αD)*M.πJ/(M.σG*√Ω*√M.τI*(1+τ/(M.r+M.αG)))

/-- (C22) -/
noncomputable def ahat (k τ0 : ℝ) : ℝ := √τ0/(√M.τI*(1+(M.N-1)*(1+k^2)⁻¹))

/-- The five equations (C65)-(C69). -/
structure Eqs (k Ω τ0 τ γP ψSS ψSn ψnn : ℝ) : Prop where
  C65 : 0 = -(1/2)*M.r*ψSS - γP*(M.N-1)/(M.r*M.A)*ψSS^2 + M.r^2*M.A^2*M.σD^2/(2*(M.r+M.αD)^2)
      + 1/2*(1+M.ahat k τ0^2+k^2)*ψSn^2 + 1/2*((1+k^2)/(M.N-1)+M.ahat k τ0^2)*((M.N-2)^2/4)*ψSn^2
      - M.r*M.A/(M.r+M.αD)*M.ahat k τ0*M.σD*(M.N/2)*ψSn + M.ahat k τ0^2*((M.N-2)/2)*ψSn^2
  C66 : 0 = -(M.r+M.αG+τ)*ψSn - γP*(M.N-1)/(M.r*M.A)*ψSS*ψSn - M.r*M.A*M.πJ/k
      + M.N*(1+k^2)/(2*(M.N-1))*ψnn*ψSn
  C67 : 0 = -(M.r+M.αG+τ)*ψSn - γP*(M.N-1)/(M.r*M.A)*ψSS*ψSn
      - M.r*M.A/(M.r+M.αD)*M.σG*√Ω*√M.τI
      + M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*ψSn + (1+k^2)*(M.N/(2*(M.N-1)))*ψnn*ψSn
  C68 : 0 = -(M.r+M.αG+τ)*((M.N-2)/2)*ψSn + γP*(M.N-1)/(M.r*M.A)*ψSS*ψSn
      - M.N*(1+k^2)/(2*(M.N-1))*ψSn*ψnn
      - M.r*M.A/(M.r+M.αD)*M.σG*√Ω*(M.N-1)*(√M.τI/(1+k^2))
      + M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*((M.N-1)/(1+k^2))*ψSn
  C69 : 0 = -(M.r/2+M.αG+τ)*ψnn - γP*(M.N-1)/(4*M.r*M.A)*ψSn^2
      + (1+k^2)/2*(M.N/(M.N-1))*ψnn^2

/-- (C60) with ψM = -rA (C62): the speed of trade. -/
noncomputable def γS (γP ψSS : ℝ) : ℝ := (M.N-1)*γP/(M.r*M.A)*ψSS

lemma N3 : (3:ℝ) ≤ M.N := by exact_mod_cast M.hN

variable {M} {k Ω τ0 τ : ℝ}

lemma Info.τ0pos (h : M.Info k Ω τ0 τ) : 0 < τ0 := by
  rw [h.C4]; have := h.hΩ; have := M.hσG; have := M.hσD; positivity
lemma Info.τpos (h : M.Info k Ω τ0 τ) : 0 < τ := by
  have h1 := h.τ0pos; have h2 := M.hτI; have h3 := M.N3
  have h4 : (0:ℝ) < M.N-1 := by linarith
  rw [h.C9]; positivity

/-- `M0 = 1 + (N-1)/(1+k²)` -/
noncomputable def M0 (M : Market) (k : ℝ) : ℝ := 1+(M.N-1)*(1+k^2)⁻¹
lemma M0pos (M : Market) (k : ℝ) : 0 < M.M0 k := by
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  unfold M0; positivity

lemma ahat_mul (M : Market) (k τ0 : ℝ) : M.ahat k τ0*(√M.τI*M.M0 k) = √τ0 := by
  have h1 := M.M0pos k; have h2 := Real.sqrt_pos.mpr M.hτI
  unfold ahat; rw [← M0]; field_simp

lemma Info.theta (h : M.Info k Ω τ0 τ) :
    (√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.M0 k = τ := by
  have h1 := M.ahat_mul k τ0
  have h2 := Real.mul_self_sqrt M.hτI.le; have h3 := Real.mul_self_sqrt h.τ0pos.le
  rw [h.C9]
  have : (√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.M0 k = (√M.τI*√M.τI)*M.M0 k + √τ0*(M.ahat k τ0*(√M.τI*M.M0 k)) := by ring
  rw [this, h1, h2, h3]; unfold M0; rw [div_eq_mul_inv]; ring

/-- `p = N(1+k²)/(2(N-1))` -/
noncomputable def p (M : Market) (k : ℝ) : ℝ := M.N*(1+k^2)/(2*(M.N-1))
lemma ppos (M : Market) (k : ℝ) : 0 < M.p k := by
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  unfold p; positivity
/-- the bound on `p ψnn` that comes from `γS > 0` -/
noncomputable def low (M : Market) (k τ : ℝ) : ℝ :=
  (M.r+M.αG+τ)*(M.N-(M.N-2)*k^2)/(2*(M.N+k^2))
/-- the solution (C70) for ψSn -/
noncomputable def y0 (M : Market) (k Ω : ℝ) : ℝ :=
  -(2*(M.r*M.A/(M.r+M.αD))*(M.σG*√Ω)*√M.τI*M.M0 k/(M.N*(M.r+M.αG)))

lemma Info.y0neg (h : M.Info k Ω τ0 τ) : M.y0 k Ω < 0 := by
  have h1 := M.M0pos k; have h2 := Real.sqrt_pos.mpr M.hτI; have h3 := Real.sqrt_pos.mpr h.hΩ
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have := M.hr; have := M.hA; have := M.hαD; have := M.hαG; have := M.hσG
  unfold y0; rw [neg_lt_zero]; positivity

lemma low_eq (M : Market) (k τ : ℝ) :
    M.low k τ = (M.r+M.αG+τ) - (M.r+M.αG+τ)*M.N/(2*M.M0 k) := by
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have h6 : (0:ℝ) < M.N+k^2 := by positivity
  have e : M.M0 k = (M.N+k^2)/(1+k^2) := by unfold M0; field_simp; ring
  rw [e]; unfold low; field_simp; ring

/-- The equations (C66)-(C69) in short form. -/
lemma Info.eqs_short (h : M.Info k Ω τ0 τ) {γP ψSS ψSn ψnn : ℝ} (hE : M.Eqs k Ω τ0 τ γP ψSS ψSn ψnn) :
    ψSn = M.y0 k Ω ∧ M.γS γP ψSS = M.p k*ψnn - M.low k τ := by
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have hr := M.hr; have hA := M.hA; have hg := M.hαG; have hM := M.M0pos k
  have hrg : 0 < M.N*(M.r+M.αG) := by positivity
  have hθ := h.theta
  set c := M.r*M.A/(M.r+M.αD)*M.σG*√Ω*√M.τI with hc
  have hM1 : (M.N-1)/(1+k^2) = M.M0 k - 1 := by unfold M0; rw [div_eq_mul_inv]; ring
  have E7 := hE.C67; have E8 := hE.C68
  have e8 : M.r*M.A/(M.r+M.αD)*M.σG*√Ω*(M.N-1)*(√M.τI/(1+k^2)) = c*(M.M0 k-1) := by
    rw [← hM1, hc]; ring
  rw [e8, hM1] at E8
  have hy : ψSn*(M.N*(M.r+M.αG)) = -(2*c*M.M0 k) := by
    linear_combination 2*E7 + 2*E8 + M.N*ψSn*hθ
  have hyy : ψSn = M.y0 k Ω := by
    rw [eq_div_of_mul_eq hrg.ne' hy]; unfold y0; rw [hc]; ring
  refine ⟨hyy, ?_⟩
  have hyn : ψSn ≠ 0 := by rw [hyy]; exact h.y0neg.ne
  have hgS : γP*(M.N-1)/(M.r*M.A)*ψSS = M.γS γP ψSS := by unfold γS; ring
  rw [hgS] at E7
  have hp : (1+k^2)*(M.N/(2*(M.N-1))) = M.p k := by unfold p; ring
  rw [hp] at E7
  have hM2 : 0 < 2*M.M0 k := by positivity
  have key : ψSn*(2*M.M0 k*(M.γS γP ψSS) - 2*M.M0 k*(M.p k*ψnn - M.low k τ)) = 0 := by
    have hl : 2*M.M0 k*M.low k τ = 2*M.M0 k*(M.r+M.αG+τ) - (M.r+M.αG+τ)*M.N := by
      rw [M.low_eq]; field_simp
    linear_combination 2*M.M0 k*E7 + ψSn*hl - hy + M.N*ψSn*hθ
  have := (mul_eq_zero.mp key).resolve_left hyn
  have : 2*M.M0 k*(M.γS γP ψSS) = 2*M.M0 k*(M.p k*ψnn - M.low k τ) := by linarith
  exact mul_left_cancel₀ hM2.ne' this

lemma low_neg (h : M.Info k Ω τ0 τ) : M.low k τ < 0 ↔ (M.N:ℝ)/(M.N-2) < k^2 := by
  have h2 : (0:ℝ) < M.N-2 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have := M.hr; have := M.hαG; have := h.τpos
  have h6 : (0:ℝ) < 2*(M.N+k^2) := by positivity
  unfold low
  rw [div_lt_iff₀ h6, zero_mul, div_lt_iff₀ h2, mul_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exfalso; linarith
  · intro h; left; exact ⟨by positivity, by linarith⟩

/-- the constant term of (C65) -/
noncomputable def S (M : Market) (k Ω τ0 : ℝ) : ℝ :=
  M.r^2*M.A^2*M.σD^2/(2*(M.r+M.αD)^2)
      + 1/2*(1+M.ahat k τ0^2+k^2)*M.y0 k Ω^2 + 1/2*((1+k^2)/(M.N-1)+M.ahat k τ0^2)*((M.N-2)^2/4)*M.y0 k Ω^2
      - M.r*M.A/(M.r+M.αD)*M.ahat k τ0*M.σD*(M.N/2)*M.y0 k Ω + M.ahat k τ0^2*((M.N-2)/2)*M.y0 k Ω^2

lemma Info.S_big (h : M.Info k Ω τ0 τ) : M.p k*M.y0 k Ω^2 < 4*M.S k Ω τ0 := by
  have h2 : (0:ℝ) < M.N-2 := by linarith [M.N3]
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hy := h.y0neg
  have := M.hr; have := M.hA; have := M.hαD; have := M.hσD
  have ha : 0 ≤ M.ahat k τ0 := by have := M.M0pos k; unfold ahat; rw [← M0]; positivity
  have hy2 : 0 < M.y0 k Ω^2 := sq_pos_iff.mpr hy.ne
  have t1 : 0 < M.r^2*M.A^2*M.σD^2/(2*(M.r+M.αD)^2) := by positivity
  have t2 : 0 ≤ M.r*M.A/(M.r+M.αD)*M.ahat k τ0*M.σD*(M.N/2)*(-M.y0 k Ω) :=
    mul_nonneg (by positivity) (by linarith)
  have t3 : 0 ≤ M.ahat k τ0^2*((M.N-2)/2)*M.y0 k Ω^2 := by positivity
  have t4 : 0 ≤ 1/2*((1+k^2)/(M.N-1)+M.ahat k τ0^2)*((M.N-2)^2/4)*M.y0 k Ω^2 := by positivity
  have t5 : 0 ≤ M.ahat k τ0^2*M.y0 k Ω^2 := by positivity
  have hp : M.p k ≤ 1+k^2 := by
    unfold p; rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (1+k^2)*(M.N-2) := by positivity
    nlinarith
  have t6 : M.p k*M.y0 k Ω^2 ≤ (1+k^2)*M.y0 k Ω^2 := mul_le_mul_of_nonneg_right hp hy2.le
  have t7 : 0 ≤ (1+k^2)*M.y0 k Ω^2 := by positivity
  unfold S; nlinarith

/-- From a root `x` of the quadratic to a solution of the five equations with `ψnn = x/p`. -/
lemma Info.build (h : M.Info k Ω τ0 τ) (h71 : M.C71 k Ω τ) {x : ℝ}
    (h1 : 0 < x*(x-(M.r/2+M.αG+τ))) (h2 : M.low k τ < x)
    (hq : (x-M.low k τ)*(x-M.low k τ+M.r/2)*(M.p k*M.y0 k Ω^2)
      = 4*M.S k Ω τ0*(x*(x-(M.r/2+M.αG+τ)))) :
    ∃ γP ψSS : ℝ, M.Eqs k Ω τ0 τ γP ψSS (M.y0 k Ω) (x/M.p k) ∧ 0 < γP ∧ 0 < M.γS γP ψSS := by
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hr := M.hr; have hA := M.hA; have hg := M.hαG; have hD := M.hαD; have hsG := M.hσG
  have hM := M.M0pos k; have hp := M.ppos k
  have hy := h.y0neg
  have hy2 : 0 < M.y0 k Ω^2 := sq_pos_iff.mpr hy.ne
  have hθ := h.theta
  have hΩ := Real.sqrt_pos.mpr h.hΩ; have hI := Real.sqrt_pos.mpr M.hτI; have hτ := h.τpos
  have hk := h.hk
  set β := M.r/2+M.αG+τ with hβ
  set q := 4*(x*(x-β))/(M.p k*M.y0 k Ω^2) with hqd
  have hq0 : 0 < q := by rw [hqd]; positivity
  have hqe : q*(M.p k*M.y0 k Ω^2) = 4*(x*(x-β)) := by
    rw [hqd]; exact div_mul_cancel₀ _ (mul_pos hp hy2).ne'
  set c := M.r*M.A/(M.r+M.αD)*M.σG*√Ω*√M.τI with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hyc : M.y0 k Ω*(M.N*(M.r+M.αG)) = -(2*c*M.M0 k) := by
    unfold y0; rw [hc]; field_simp
  have hM1 : (M.N-1)/(1+k^2) = M.M0 k - 1 := by unfold M0; rw [div_eq_mul_inv]; ring
  have e8 : M.r*M.A/(M.r+M.αD)*M.σG*√Ω*(M.N-1)*(√M.τI/(1+k^2)) = c*(M.M0 k-1) := by
    rw [← hM1, hc]; ring
  have hl : 2*M.M0 k*M.low k τ = 2*M.M0 k*(M.r+M.αG+τ) - (M.r+M.αG+τ)*M.N := by
    rw [M.low_eq]; field_simp
  have hM2 : 0 < 2*M.M0 k := by positivity
  have g1 : q*(M.r*M.A)/(M.N-1)*(M.N-1)/(M.r*M.A) = q := by field_simp
  have g2 : q*((x-M.low k τ)/q) = x-M.low k τ := by field_simp
  have pz : M.p k*(x/M.p k) = x := by field_simp
  have pz1 : M.N*(1+k^2)/(2*(M.N-1)) = M.p k := rfl
  have pz2 : (1+k^2)*(M.N/(2*(M.N-1))) = M.p k := by unfold p; ring
  -- (C67)
  have E7 : 0 = -(M.r+M.αG+τ)*M.y0 k Ω - q*((x-M.low k τ)/q)*M.y0 k Ω - c
      + M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.y0 k Ω + M.p k*(x/M.p k)*M.y0 k Ω := by
    rw [g2, pz]
    apply mul_left_cancel₀ hM2.ne'
    linear_combination -M.y0 k Ω*hl + hyc - M.N*M.y0 k Ω*hθ
  refine ⟨q*(M.r*M.A)/(M.N-1), (x-M.low k τ)/q, ⟨?_, ?_, ?_, ?_, ?_⟩, by positivity, ?_⟩
  · rw [g1]
    have hs : q*((x-M.low k τ)/q)^2 = (x-M.low k τ)*((x-M.low k τ)/q) := by rw [sq, ← mul_assoc, g2]
    have : (x-M.low k τ)*(x-M.low k τ+M.r/2) = q*M.S k Ω τ0 := by
      apply mul_right_cancel₀ (show M.p k*M.y0 k Ω^2 ≠ 0 by positivity)
      linear_combination hq - M.S k Ω τ0*hqe
    have h3 : ((x-M.low k τ)/q)*(x-M.low k τ+M.r/2) = M.S k Ω τ0 := by
      rw [div_mul_eq_mul_div, this]; field_simp
    have h6 : 0 = -(1/2)*M.r*((x-M.low k τ)/q) - q*((x-M.low k τ)/q)^2 + M.S k Ω τ0 := by
      rw [hs]; linear_combination h3
    rw [h6]; unfold S; ring
  · have h7 : M.r*M.A*M.πJ/k = c*(1+τ/(M.r+M.αG)) := by
      have e : M.πJ = k*(M.σG*√Ω*√M.τI*(1+τ/(M.r+M.αG)))/(M.r+M.αD) := by
        have : k*(M.σG*√Ω*√M.τI*(1+τ/(M.r+M.αG))) = (M.r+M.αD)*M.πJ := by
          have h0 := h71; unfold C71 at h0
          exact (eq_div_iff (by positivity)).mp h0
        rw [this]; field_simp
      rw [e, hc]; field_simp
    have h8 : c*(1+τ/(M.r+M.αG)) = c - M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.y0 k Ω := by
      have a1 : M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.y0 k Ω*(M.M0 k*(M.r+M.αG)) = -(c*M.M0 k*τ) := by
        linear_combination (M.N/2*M.y0 k Ω*(M.r+M.αG))*hθ + τ/2*hyc
      have a2 : M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*M.y0 k Ω = -(c*τ/(M.r+M.αG)) := by
        rw [eq_div_of_mul_eq (by positivity) a1]; field_simp
      rw [a2]; ring
    rw [g1, pz1, h7, h8]; linear_combination E7
  · rw [g1, pz2]; linear_combination E7
  · rw [g1, pz1, e8, hM1]
    linear_combination -E7 + 1/2*hyc - (M.N/2*M.y0 k Ω)*hθ
  · have a1 : q*(M.r*M.A)/(M.N-1)*(M.N-1)/(4*M.r*M.A) = q/4 := by field_simp
    have a2 : (1+k^2)/2*(M.N/(M.N-1)) = M.p k := by unfold p; field_simp
    rw [a1, a2]
    apply mul_left_cancel₀ hp.ne'
    have : x/M.p k = x/M.p k := rfl
    linear_combination 1/4*hqe + (M.r/2+M.αG+τ)*pz - (M.p k*(x/M.p k)+x)*pz
  · have : M.γS (q*(M.r*M.A)/(M.N-1)) ((x-M.low k τ)/q) = x-M.low k τ := by
      unfold γS; field_simp
    rw [this]; linarith

lemma quad_cont (M : Market) (k Ω τ0 τ : ℝ) : Continuous fun x : ℝ =>
    (x-M.low k τ)*(x-M.low k τ+M.r/2)*(M.p k*M.y0 k Ω^2) - 4*M.S k Ω τ0*(x*(x-(M.r/2+M.αG+τ))) := by
  fun_prop

/-- the five equations (C65)-(C69), γP > 0, γS > 0, and private signals do not have a negative value -/
def EqTrade (M : Market) (k Ω τ0 τ : ℝ) : Prop :=
  ∃ γP ψSS ψSn ψnn : ℝ, M.Eqs k Ω τ0 τ γP ψSS ψSn ψnn ∧ 0 < γP ∧ 0 < M.γS γP ψSS ∧ ψnn ≤ 0

/-- **Conjecture 2**, at the endogenous weight `k` of (C71). -/
theorem conjecture2 (h : M.Info k Ω τ0 τ) (h71 : M.C71 k Ω τ) :
    M.EqTrade k Ω τ0 τ ↔ (M.N:ℝ)/(M.N-2) < k^2 := by
  have hp := M.ppos k
  rw [← low_neg h]
  constructor
  · rintro ⟨γP, ψSS, ψSn, ψnn, hE, -, hS, hn⟩
    rw [(h.eqs_short hE).2] at hS
    have : M.p k*ψnn ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    linarith
  · intro hl
    have hy2 : 0 < M.y0 k Ω^2 := sq_pos_iff.mpr h.y0neg.ne
    have hS : 0 < 4*M.S k Ω τ0 := lt_trans (by positivity) h.S_big
    have hr := M.hr; have hg := M.hαG; have hτ := h.τpos
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo hl.le (M.quad_cont k Ω τ0 τ).continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from by
        constructor
        · have : 0 < M.low k τ*(M.low k τ-(M.r/2+M.αG+τ)) := mul_pos_of_neg_of_neg hl (by linarith)
          have := mul_pos hS this
          simp only [sub_self, zero_mul, zero_sub]; linarith
        · have : 0 < (0-M.low k τ)*(0-M.low k τ+M.r/2)*(M.p k*M.y0 k Ω^2) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
          simp only [zero_mul, mul_zero, sub_zero]; exact this)
    obtain ⟨γP, ψSS, hE, h1, h2⟩ := h.build h71 (x := x)
      (mul_pos_of_neg_of_neg hx2 (by linarith)) hx1 (by simp only at hx; linarith)
    exact ⟨γP, ψSS, _, _, hE, h1, h2, (div_neg_of_neg_of_pos hx2 hp).le⟩

/-- **The two signs alone never suffice.** Whatever `k` is, the five equations have a solution with
γP > 0 and γS > 0. In it ψnn > 0: a private signal of any size would make the trader worse off than never
trading. -/
theorem signs_alone_never_suffice (h : M.Info k Ω τ0 τ) (h71 : M.C71 k Ω τ) :
    ∃ γP ψSS ψSn ψnn : ℝ, M.Eqs k Ω τ0 τ γP ψSS ψSn ψnn ∧ 0 < γP ∧ 0 < M.γS γP ψSS ∧ 0 < ψnn := by
  have hp := M.ppos k
  have hy2 : 0 < M.y0 k Ω^2 := sq_pos_iff.mpr h.y0neg.ne
  have hr := M.hr; have hg := M.hαG; have hτ := h.τpos
  have h2 : (0:ℝ) < M.N-2 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hbig := h.S_big
  set P := M.p k*M.y0 k Ω^2 with hP
  have hP0 : 0 < P := by positivity
  set β := M.r/2+M.αG+τ with hβ
  have hβ0 : 0 < β := by positivity
  have hlow : M.low k τ < β := by
    have : M.low k τ ≤ (M.r+M.αG+τ)/2 := by
      unfold low; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ (M.r+M.αG+τ)*(((M.N:ℝ)-1)*k^2) := by
        have : (0:ℝ) < M.N-1 := by linarith
        positivity
      nlinarith
    rw [hβ]; linarith
  set l := M.low k τ with hl
  set D := 4*M.S k Ω τ0 - P with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  -- a large point where the quadratic is negative
  set K := 4*M.S k Ω τ0*β + P*(l^2+2*|l|+M.r+M.r*|l|+1) with hK
  have hK0 : 0 < K := by
    have : 0 < 4*M.S k Ω τ0 := by linarith
    rw [hK]; positivity
  set X := β + 1 + K/D with hX
  have hXβ : β < X := by rw [hX]; have : 0 < K/D := by positivity
                         linarith
  have hX1 : 1 ≤ X := by rw [hX]; have : 0 < K/D := by positivity
                         linarith
  have hDX : K < D*X := by
    have : D*(K/D) = K := by field_simp
    have : D*X = D*(β+1) + K := by rw [hX]; linear_combination this
    have : 0 < D*(β+1) := by positivity
    linarith
  have hneg : (X-l)*(X-l+M.r/2)*P - 4*M.S k Ω τ0*(X*(X-β)) < 0 := by
    have e : (X-l)*(X-l+M.r/2)*P - 4*M.S k Ω τ0*(X*(X-β))
        = -(D*X)*X + X*(4*M.S k Ω τ0*β) + P*(X*(M.r/2-2*l) + (l^2-l*M.r/2)) := by rw [hD]; ring
    rw [e]
    have a1 : X*(M.r/2-2*l) + (l^2-l*M.r/2) ≤ X*(l^2+2*|l|+M.r+M.r*|l|+1) := by
      have b1 : -l ≤ |l| := neg_le_abs l
      have b2 : 0 ≤ |l| := abs_nonneg l
      have b3 : l^2 ≤ X*l^2 := le_mul_of_one_le_left (sq_nonneg l) hX1
      have b4 : M.r*|l| ≤ X*(M.r*|l|) := le_mul_of_one_le_left (by positivity) hX1
      have b5 : M.r*(-l) ≤ M.r*|l| := mul_le_mul_of_nonneg_left b1 hr.le
      have b6 : X*(-l) ≤ X*|l| := mul_le_mul_of_nonneg_left b1 (by linarith)
      have b7 : 0 ≤ M.r*|l| := by positivity
      have b8 : 0 ≤ X*M.r := by positivity
      nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hP0.le
    have a3 : K*X < D*X*X := mul_lt_mul_of_pos_right hDX (by linarith)
    rw [hK] at a3; nlinarith
  have hpos : 0 < (β-l)*(β-l+M.r/2)*P - 4*M.S k Ω τ0*(β*(β-β)) := by
    rw [sub_self, mul_zero, mul_zero, sub_zero]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hP0
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' hXβ.le (M.quad_cont k Ω τ0 τ).continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hneg, hpos⟩)
  obtain ⟨γP, ψSS, hE, h1, h3⟩ := h.build h71 (x := x)
    (mul_pos (by linarith) (by linarith)) (by linarith) (by simp only at hx; linarith)
  exact ⟨γP, ψSS, _, _, hE, h1, h3, div_pos (by linarith) hp⟩

/-! ## The endogenous weight k -/

/-- `u = 1/Ω` solves a quadratic. -/
lemma Info.u_eq (h : M.Info k Ω τ0 τ) :
    Ω⁻¹*(Ω⁻¹ - (2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2))) = M.σG^2/M.σD^2 := by
  have hΩ := h.hΩ
  have e : Ω⁻¹ - (2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2)) = Ω*(M.σG^2/M.σD^2) := by
    rw [h.C10, h.C9, h.C4]; ring
  rw [e]; field_simp

lemma pos_of_mul_pos_of_pos_left' {a b c : ℝ} (h : a*b = c) (hc : 0 < c) (ha : 0 < a) : 0 < b := by
  rw [← h] at hc; exact (mul_pos_iff_of_pos_left ha).mp hc

set_option maxHeartbeats 1000000 in
/-- The heart of the monotonicity in `k`: `κ (u-α)²/u` increases, where `κ = k²`, `u = 1/Ω`. -/
lemma mono_core {a e m T κ1 κ2 u1 u2 α z : ℝ} (ha : 0 < a) (he : 0 < e) (hT : 0 < T)
    (hκ1 : 0 < κ1) (hκ : κ1 < κ2) (hα : α < a) (hz : 0 < z)
    (h1 : u1*(u1-(2*a+e+T/(1+κ1))) = z) (h2 : u2*(u2-(2*a+e+T/(1+κ2))) = z)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hm : m = T/(1+κ2)) :
    κ1*(u1-α)^2*u2 < κ2*(u2-α)^2*u1 := by
  have hκ2 : 0 < κ2 := hκ1.trans hκ
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (κ2-κ1)/(1+κ1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos (by linarith) (by linarith)
  have hms : T/(1+κ1) = m + m*s := by rw [hm, hs]; field_simp; ring
  rw [hms] at h1; rw [← hm] at h2
  have b1 : 0 < u1-(2*a+e+(m+m*s)) := pos_of_mul_pos_of_pos_left' h1 hz hu1
  have b2 : 0 < u2-(2*a+e+m) := pos_of_mul_pos_of_pos_left' h2 hz hu2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = u1-u2 := ⟨_, rfl⟩
  -- δ (u1 + u2 - b1) = m s u2
  have hd : δ*(u1+u2-(2*a+e+(m+m*s))) = m*s*u2 := by rw [hδ]; linear_combination h1 - h2
  have hA : 0 < u1+u2-(2*a+e+(m+m*s)) := by linarith
  have hms0 : 0 < m*s := by positivity
  have hδ0 : 0 < δ := by
    have : 0 < δ*(u1+u2-(2*a+e+(m+m*s))) := by rw [hd]; positivity
    exact (mul_pos_iff_of_pos_right hA).mp this
  have hδm : δ ≤ m*s := by
    have : δ*u2 ≤ m*s*u2 := by
      rw [← hd]; exact mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    exact le_of_mul_le_mul_right this hu2
  obtain ⟨q, hq⟩ : ∃ q, q = u2-α := ⟨_, rfl⟩
  have hqa : a+m < q := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  have hu2q : u2 < q+a := by rw [hq]; linarith
  have hrat : κ1*(1+s) < κ2 := by
    have : s*(1+κ1) = κ2-κ1 := by rw [hs]; field_simp
    nlinarith
  -- main: (1+s) q² u1 ≥ (q+δ)² u2
  have f1 : 0 < q^2 - m*u2 := by nlinarith [mul_pos hm0 ha]
  have main : (q+δ)^2*u2 ≤ (1+s)*q^2*u1 := by
    have e1 : u1 = u2+δ := by rw [hδ]; ring
    rw [e1]
    have g1 : δ*(δ*u2) ≤ m*s*(δ*u2) := mul_le_mul_of_nonneg_right hδm (by positivity)
    have g2 : 0 ≤ s*δ*(q^2-m*u2) := by positivity
    -- s q² u2 + δ q² - 2 q δ u2 ≥ 0 from δ ≤ m s
    have g3 : 0 ≤ s*q^2*u2 + δ*q^2 - 2*q*δ*u2 := by
      have k1 : δ*(q*u2) ≤ m*s*(q*u2) := mul_le_mul_of_nonneg_right hδm (by positivity)
      have k2 : 0 ≤ δ*(q*(q*u2 + m*q - 2*m*u2)) := by
        have : 0 < q*u2 + m*q - 2*m*u2 := by
          have : u2 < q+a := hu2q
          by_cases hc : 2*m ≤ q
          · have := mul_nonneg hu2.le (sub_nonneg.mpr hc)
            linarith [mul_pos hm0 hq0]
          · have w1 := mul_pos (sub_pos.mpr (not_le.mp hc)) (sub_pos.mpr this)
            have w2 := mul_pos hq0 (show 0 < q-a-m by linarith)
            have w3 := mul_pos ha (show 0 < q-m by linarith)
            linarith
        positivity
      have k3 : m*(s*q^2*u2 + δ*q^2 - 2*q*δ*u2) = q*(m*s*(q*u2) - δ*(q*u2)) + δ*(q*(q*u2 + m*q - 2*m*u2)) := by ring
      have k4 : 0 ≤ m*(s*q^2*u2 + δ*q^2 - 2*q*δ*u2) := by
        rw [k3]; exact add_nonneg (mul_nonneg hq0.le (by linarith)) k2
      exact (mul_nonneg_iff_of_pos_left hm0).mp k4
    have id : (1+s)*q^2*(u2+δ) - (q+δ)^2*u2 = (s*q^2*u2 + δ*q^2 - 2*q*δ*u2) + s*δ*(q^2-m*u2)
        + (m*s*(δ*u2) - δ*(δ*u2)) := by ring
    linarith
  have e2 : u1-α = q+δ := by rw [hq, hδ]; ring
  rw [e2, ← hq]
  calc κ1*(q+δ)^2*u2 = κ1*((q+δ)^2*u2) := by ring
    _ ≤ κ1*((1+s)*q^2*u1) := mul_le_mul_of_nonneg_left main hκ1.le
    _ = κ1*(1+s)*(q^2*u1) := by ring
    _ < κ2*(q^2*u1) := mul_lt_mul_of_pos_right hrat (by positivity)
    _ = κ2*q^2*u1 := by ring

/-- the right side of (C71), solved for πJ -/
noncomputable def H (M : Market) (k Ω τ : ℝ) : ℝ :=
  k*(M.σG*√Ω*√M.τI*(1+τ/(M.r+M.αG)))/(M.r+M.αD)

lemma Info.Hden (h : M.Info k Ω τ0 τ) : 0 < M.σG*√Ω*√M.τI*(1+τ/(M.r+M.αG)) := by
  have hΩ := Real.sqrt_pos.mpr h.hΩ; have hI := Real.sqrt_pos.mpr M.hτI; have hτ := h.τpos
  have := M.hr; have := M.hαG; have := M.hσG
  positivity

lemma Info.C71_iff (h : M.Info k Ω τ0 τ) : M.C71 k Ω τ ↔ M.πJ = M.H k Ω τ := by
  have h1 := h.Hden
  have h2 : 0 < M.r+M.αD := by have := M.hr; have := M.hαD; positivity
  unfold C71 H
  rw [eq_div_iff h1.ne', eq_div_iff h2.ne', mul_comm M.πJ]
  exact eq_comm

lemma Info.H_sq (h : M.Info k Ω τ0 τ) :
    M.H k Ω τ^2 = (M.σG^2*M.τI/((M.r+M.αG)^2*(M.r+M.αD)^2))*(k^2*(Ω⁻¹-(M.αG-M.r))^2/Ω⁻¹) := by
  have hΩ := h.hΩ; have := M.hr; have := M.hαG; have := M.hαD
  have e : 1+τ/(M.r+M.αG) = (Ω⁻¹-(M.αG-M.r))/(M.r+M.αG) := by
    rw [h.C10]; field_simp; ring
  have s1 := Real.sq_sqrt hΩ.le; have s2 := Real.sq_sqrt M.hτI.le
  unfold H; rw [e]
  have : (k*(M.σG*√Ω*√M.τI*((Ω⁻¹-(M.αG-M.r))/(M.r+M.αG)))/(M.r+M.αD))^2
      = (√Ω^2*√M.τI^2)*(M.σG^2*k^2*(Ω⁻¹-(M.αG-M.r))^2/((M.r+M.αG)^2*(M.r+M.αD)^2)) := by
    field_simp
  rw [this, s1, s2]; rw [div_inv_eq_mul]; ring

/-- (C71) gives a larger πJ for a larger `k`. -/
theorem H_strictMono {k' Ω' τ0' τ' : ℝ} (h : M.Info k Ω τ0 τ) (h' : M.Info k' Ω' τ0' τ') (hk : k < k') :
    M.H k Ω τ < M.H k' Ω' τ' := by
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have hr := M.hr; have hg := M.hαG; have hD := M.hαD; have hG := M.hσG; have hI := M.hτI
  have hsD := M.hσD
  have p1 : 0 < M.H k Ω τ := by have := h.Hden; have := h.hk; unfold H; positivity
  have p2 : 0 < M.H k' Ω' τ' := by have := h'.Hden; have := h'.hk; unfold H; positivity
  refine (sq_lt_sq₀ p1.le p2.le).mp ?_
  rw [h.H_sq, h'.H_sq]
  have u1 : 0 < Ω⁻¹ := inv_pos.mpr h.hΩ
  have u2 : 0 < Ω'⁻¹ := inv_pos.mpr h'.hΩ
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ u1 u2]
  exact mono_core (a := M.αG) (e := M.τI) (T := (M.N-1)*M.τI) (z := M.σG^2/M.σD^2)
    hg hI (by positivity) (pow_pos h.hk 2) (pow_lt_pow_left₀ hk h.hk.le (by norm_num)) (by linarith)
    (by positivity) h.u_eq h'.u_eq u1 u2 rfl

/-- (C66) and (C67) give (C71). -/
lemma Info.C71_of_eqs (h : M.Info k Ω τ0 τ) {γP ψSS ψSn ψnn : ℝ} (hE : M.Eqs k Ω τ0 τ γP ψSS ψSn ψnn) :
    M.C71 k Ω τ := by
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hr := M.hr; have hA := M.hA; have hg := M.hαG; have hD := M.hαD; have hsG := M.hσG
  have hM := M.M0pos k; have hθ := h.theta; have hk := h.hk
  have hd := h.Hden; have hτ := h.τpos
  obtain ⟨hy, -⟩ := h.eqs_short hE
  have E6 := hE.C66; have E7 := hE.C67
  have pz : M.N*(1+k^2)/(2*(M.N-1)) = (1+k^2)*(M.N/(2*(M.N-1))) := by ring
  rw [pz] at E6
  set c := M.r*M.A/(M.r+M.αD)*M.σG*√Ω*√M.τI with hc
  have hyc : ψSn*(M.N*(M.r+M.αG)) = -(2*c*M.M0 k) := by
    rw [hy]; unfold y0; rw [hc]; field_simp
  have a1 : M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*ψSn*(M.M0 k*(M.r+M.αG)) = -(c*M.M0 k*τ) := by
    linear_combination (M.N/2*ψSn*(M.r+M.αG))*hθ + τ/2*hyc
  have a2 : M.N/2*(√M.τI+M.ahat k τ0*√τ0)*√M.τI*ψSn = -(c*τ/(M.r+M.αG)) := by
    rw [eq_div_of_mul_eq (by positivity) a1]; field_simp
  have a3 : M.r*M.A*M.πJ/k = c*(1+τ/(M.r+M.αG)) := by
    have : c*(1+τ/(M.r+M.αG)) = c + c*τ/(M.r+M.αG) := by ring
    rw [this]; linear_combination E6 - E7 - a2
  unfold C71
  rw [eq_div_iff hd.ne']
  have hrA : 0 < M.r*M.A := by positivity
  have a4 : M.r*M.A*M.πJ = k*(c*(1+τ/(M.r+M.αG))) := by rw [← a3]; field_simp
  apply mul_left_cancel₀ hrA.ne'
  have a5 : c*(M.r+M.αD) = M.r*M.A*(M.σG*√Ω*√M.τI) := by rw [hc]; field_simp
  linear_combination -(M.r+M.αD)*a4 - k*(1+τ/(M.r+M.αG))*a5

/-- The solution of (C4), (C9), (C10) for Ω. -/
noncomputable def Om (M : Market) (k : ℝ) : ℝ :=
  2/((2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2)) + √((2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2))^2+4*(M.σG^2/M.σD^2)))

lemma bpos (M : Market) (k : ℝ) : 0 < 2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2) := by
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have := M.hαG; have := M.hτI; positivity

lemma info_Om (M : Market) {k : ℝ} (hk : 0 < k) :
    M.Info k (M.Om k) (M.Om k*M.σG^2/M.σD^2) ((M.Om k)⁻¹-2*M.αG) := by
  have hb := M.bpos k; have := M.hσG; have := M.hσD
  obtain ⟨b, hbd⟩ : ∃ b, b = 2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = M.σG^2/M.σD^2 := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  rw [← hbd] at hb
  have hR := Real.sq_sqrt (show 0 ≤ b^2+4*z by positivity)
  have hR0 := Real.sqrt_nonneg (b^2+4*z)
  have hO : M.Om k = 2/(b+√(b^2+4*z)) := by unfold Om; rw [hbd, hz]
  have hO0 : 0 < M.Om k := by rw [hO]; positivity
  refine ⟨hk, hO0, rfl, ?_, by ring⟩
  have : (M.Om k)⁻¹ = b + M.Om k*z := by
    rw [hO, inv_div]; field_simp; linear_combination hR
  rw [this, hbd, hz]; ring

lemma Info.eq_Om (h : M.Info k Ω τ0 τ) :
    Ω = M.Om k ∧ τ0 = M.Om k*M.σG^2/M.σD^2 ∧ τ = (M.Om k)⁻¹-2*M.αG := by
  have h' := M.info_Om h.hk
  have hb := M.bpos k
  have u1 : 0 < Ω⁻¹ := inv_pos.mpr h.hΩ
  have u2 : 0 < (M.Om k)⁻¹ := inv_pos.mpr h'.hΩ
  have e1 := h.u_eq; have e2 := h'.u_eq
  have hz : 0 < M.σG^2/M.σD^2 := by have := M.hσG; have := M.hσD; positivity
  have c1 : 0 < Ω⁻¹ - (2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2)) := by
    rw [← e1] at hz; exact (mul_pos_iff_of_pos_left u1).mp hz
  have hu : Ω⁻¹ = (M.Om k)⁻¹ := by
    have f : (Ω⁻¹-(M.Om k)⁻¹)*(Ω⁻¹ - (2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2)) + (M.Om k)⁻¹) = 0 := by
      linear_combination e1 - e2
    have := (mul_eq_zero.mp f).resolve_right (by positivity)
    linarith
  have hO : Ω = M.Om k := inv_injective hu
  exact ⟨hO, by rw [h.C4, hO], by have := h.C10; rw [hu] at this; linarith⟩

lemma Om_cont (M : Market) : Continuous M.Om := by
  unfold Om
  have hb := M.bpos
  have c1 : Continuous fun k : ℝ => 2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2) :=
    continuous_const.add (Continuous.div continuous_const (continuous_const.add (continuous_id.pow 2))
      (fun k => (show (0:ℝ) < 1+k^2 by positivity).ne'))
  refine continuous_const.div (c1.add (((c1.pow 2).add continuous_const).sqrt)) (fun k => ?_)
  exact (add_pos_of_pos_of_nonneg (hb k) (Real.sqrt_nonneg _)).ne'

/-- **The weight `k` exists and is unique** in every market. -/
theorem exists_unique_k (M : Market) :
    ∃! s : ℝ × ℝ × ℝ × ℝ, M.Info s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ M.C71 s.1 s.2.1 s.2.2.2 := by
  have hr := M.hr; have hg := M.hαG; have hD := M.hαD; have hG := M.hσG; have hI := M.hτI
  have hπ := M.hπJ
  have h4 : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have hO : ∀ k, 0 < M.Om k := fun k => by have := M.bpos k; unfold Om; positivity
  let F : ℝ → ℝ := fun k => M.H k (M.Om k) ((M.Om k)⁻¹-2*M.αG)
  have hF : Continuous F := by
    have c := M.Om_cont
    have c' : Continuous fun k => (M.Om k)⁻¹ := c.inv₀ (fun k => (hO k).ne')
    have c2 : Continuous fun k => √(M.Om k) := c.sqrt
    simp only [F, H]
    exact (continuous_id.mul (((continuous_const.mul c2).mul continuous_const).mul
      (continuous_const.add ((c'.sub continuous_const).div_const _)))).div_const _
  have F0 : F 0 = 0 := by simp [F, H]
  -- F is at least linear
  set c := M.σG*√(M.Om 0)*√M.τI/(M.r+M.αD) with hc
  have hc0 : 0 < c := by
    have := Real.sqrt_pos.mpr (hO 0); have := Real.sqrt_pos.mpr hI; rw [hc]; positivity
  have lower : ∀ k, 0 < k → c*k ≤ F k := by
    intro k hk
    have hi := M.info_Om hk
    have hle : M.Om 0 ≤ M.Om k := by
      have hb : 2*M.αG+M.τI+(M.N-1)*M.τI/(1+k^2) ≤ 2*M.αG+M.τI+(M.N-1)*M.τI/(1+0^2) := by
        have : (M.N-1)*M.τI/(1+k^2) ≤ (M.N-1)*M.τI/(1+0^2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith [sq_nonneg k])
        linarith
      have hb0 := M.bpos k
      unfold Om
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add hb (Real.sqrt_le_sqrt ?_))
      have := pow_le_pow_left₀ hb0.le hb 2
      linarith
    have hs := Real.sqrt_le_sqrt hle
    have ht := hi.τpos
    have h1 : 1 ≤ 1+((M.Om k)⁻¹-2*M.αG)/(M.r+M.αG) := by
      have : 0 < ((M.Om k)⁻¹-2*M.αG)/(M.r+M.αG) := by positivity
      linarith
    have hI' := Real.sqrt_pos.mpr hI
    calc c*k = k*(M.σG*√(M.Om 0)*√M.τI*1)/(M.r+M.αD) := by rw [hc]; ring
      _ ≤ F k := by simp only [F, H]; gcongr
  have hK : 0 < M.πJ/c + 1 := by positivity
  have FK : M.πJ < F (M.πJ/c+1) := by
    have := lower _ hK
    have e : c*(M.πJ/c+1) = M.πJ + c := by field_simp
    linarith
  obtain ⟨k, ⟨hk0, -⟩, hk⟩ := intermediate_value_Ioo hK.le hF.continuousOn
    (show M.πJ ∈ Set.Ioo (F 0) (F (M.πJ/c+1)) from ⟨by rw [F0]; exact hπ, FK⟩)
  have hi := M.info_Om hk0
  refine ⟨(k, M.Om k, M.Om k*M.σG^2/M.σD^2, (M.Om k)⁻¹-2*M.αG), ⟨hi, hi.C71_iff.mpr hk.symm⟩, ?_⟩
  rintro ⟨k', Ω', τ0', τ'⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have h3 := h1.C71_iff.mp h2
  have hkk : k' = k := by
    rcases lt_trichotomy k' k with hlt | heq | hgt
    · have := H_strictMono h1 hi hlt
      have e : M.H k (M.Om k) ((M.Om k)⁻¹-2*M.αG) = M.πJ := hk
      linarith
    · exact heq
    · have := H_strictMono hi h1 hgt
      have e : M.H k (M.Om k) ((M.Om k)⁻¹-2*M.αG) = M.πJ := hk
      linarith
  subst hkk
  obtain ⟨a, b, c⟩ := h1.eq_Om
  simp only [Prod.mk.injEq, true_and]; exact ⟨a, b, c⟩

/-! ## The condition in exogenous parameters -/

/-- (C46) -/
noncomputable def ΩC46 (M : Market) : ℝ :=
  M.σD^2/(2*M.σG^2)*(-(2*M.αG+M.N/2*M.τI) + √((2*M.αG+M.N/2*M.τI)^2 + 4*M.σG^2/M.σD^2))
/-- (C45), with τ = 1/Ω - 2αG by (C10) -/
noncomputable def boundC45 (M : Market) : ℝ :=
  √M.N*M.σG*√M.ΩC46*√M.τI/(√(M.N-2)*(M.r+M.αD))*(1+((M.ΩC46)⁻¹-2*M.αG)/(M.r+M.αG))

lemma bound_eq (M : Market) :
    M.boundC45 = M.H (√(M.N/(M.N-2))) (M.Om √(M.N/(M.N-2))) ((M.Om √(M.N/(M.N-2)))⁻¹-2*M.αG) := by
  have h2 : (0:ℝ) < M.N-2 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hsG := M.hσG; have hsD := M.hσD; have hg := M.hαG; have hI := M.hτI
  have hk2 : √((M.N:ℝ)/(M.N-2))^2 = M.N/(M.N-2) := Real.sq_sqrt (by positivity)
  have hO : M.ΩC46 = M.Om √(M.N/(M.N-2)) := by
    have hb : 2*M.αG+M.τI+(M.N-1)*M.τI/(1+√((M.N:ℝ)/(M.N-2))^2) = 2*M.αG+M.N/2*M.τI := by
      rw [hk2]
      have : (1:ℝ)+M.N/(M.N-2) = 2*(M.N-1)/(M.N-2) := by field_simp; ring
      have h4 : (0:ℝ) < M.N-1 := by linarith
      rw [this]; field_simp; ring
    unfold ΩC46 Om; rw [hb]
    set b := 2*M.αG+M.N/2*M.τI with hbd
    have hb0 : 0 < b := by positivity
    have e : 4*M.σG^2/M.σD^2 = 4*(M.σG^2/M.σD^2) := by ring
    rw [e]
    have hR := Real.sq_sqrt (show 0 ≤ b^2+4*(M.σG^2/M.σD^2) by positivity)
    have hR0 := Real.sqrt_nonneg (b^2+4*(M.σG^2/M.σD^2))
    set R := √(b^2+4*(M.σG^2/M.σD^2)) with hRd
    have hbR : b+R ≠ 0 := by positivity
    rw [eq_div_iff hbR]
    have : M.σD^2/(2*M.σG^2)*(-b+R)*(b+R) = M.σD^2/(2*M.σG^2)*(R^2-b^2) := by ring
    rw [this, hR]; field_simp; ring
  unfold boundC45 H; rw [← hO, Real.sqrt_div h5.le]
  have h6 := Real.sqrt_pos.mpr h2
  have := M.hr; have := M.hαD
  field_simp

/-- **Conjecture 2 in exogenous parameters**: an equilibrium with trade exists if and only if πJ exceeds
the bound (C45)-(C46). -/
theorem conjecture2_exogenous (M : Market) :
    (∃ k Ω τ0 τ : ℝ, M.Info k Ω τ0 τ ∧ M.EqTrade k Ω τ0 τ) ↔ M.boundC45 < M.πJ := by
  have h2 : (0:ℝ) < M.N-2 := by linarith [M.N3]
  have h5 : (0:ℝ) < M.N := by linarith [M.N3]
  have hs : 0 < √((M.N:ℝ)/(M.N-2)) := Real.sqrt_pos.mpr (by positivity)
  have hk2 : √((M.N:ℝ)/(M.N-2))^2 = M.N/(M.N-2) := Real.sq_sqrt (by positivity)
  have hi := M.info_Om hs
  rw [M.bound_eq]
  constructor
  · rintro ⟨k, Ω, τ0, τ, h, hT⟩
    have h71 : M.C71 k Ω τ := by
      obtain ⟨γP, ψSS, ψSn, ψnn, hE, -⟩ := hT
      exact h.C71_of_eqs hE
    have := (conjecture2 h h71).mp hT
    rw [← hk2] at this
    rw [h.C71_iff.mp h71]
    exact H_strictMono hi h (lt_of_pow_lt_pow_left₀ 2 h.hk.le this)
  · intro hlt
    obtain ⟨⟨k, Ω, τ0, τ⟩, ⟨h, h71⟩, -⟩ := M.exists_unique_k
    simp only at h h71
    refine ⟨k, Ω, τ0, τ, h, (conjecture2 h h71).mpr ?_⟩
    rw [h.C71_iff.mp h71] at hlt
    rw [← hk2]
    refine pow_lt_pow_left₀ ?_ hs.le (by norm_num)
    by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with hl | he
    · exact absurd (H_strictMono h hi hl) (not_lt.mpr hlt.le)
    · subst he
      obtain ⟨a, -, c⟩ := h.eq_Om
      rw [a, c] at hlt; exact lt_irrefl _ hlt
end Market
end KOWPrivate

#print axioms KOWPrivate.Market.exists_unique_k
#print axioms KOWPrivate.Market.conjecture2
#print axioms KOWPrivate.Market.conjecture2_exogenous
#print axioms KOWPrivate.Market.signs_alone_never_suffice
