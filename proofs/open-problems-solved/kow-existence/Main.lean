import Mathlib
/-!
# When does continuous trading among large traders who disagree have an equilibrium?

A. S. Kyle, A. A. Obizhaeva, Y. Wang, "Smooth Trading with Overconfidence and Market Power",
Review of Economic Studies 85(1), 2018, 611-662. Conjecture 1, p. 625:

  "A steady-state, Bayesian-perfect equilibrium with symmetric, linear flow-strategies exists if and
  only if ΔH := τH^{1/2}/τL^{1/2} - 2 - 2/(N-2) > 0. (38)"

Their Theorem 3 turns "equilibrium with positive trading volume" into: the six polynomial equations
(A57)-(A62) have a solution with γP > 0 and γS > 0.

**In this file:** `KOW.Market.existence_condition` at the end: the six equations, as printed, have a solution
with γP > 0, γS > 0 and a negative semidefinite information block Q if and only if ΔH > 0.
`existence_condition'` says the same with Q <= 0 replaced by "never trading is not better at any signals".
`signs_alone_do_not_suffice`: without that condition the six equations and the two signs also have a
solution at a market with ΔH < 0. `exists_market`: no parameter value is left out.

**On paper only, not in this file:** (i) from equilibrium to the six equations: the filtering, and that the
value function is C² and solves the Bellman equation (A38) of the paper (`VERIFICATION`, Section 5, then shows
the form (A37)); (ii) from a solution to an equilibrium: the comparison with every plan under the budget rule
(A20) (`VERIFICATION`, Sections 2 to 4; Lemma 1 of it is `growth` here); (iii) that never trading from now on is
open to every trader and has, at zero inventory, a value that does not depend on the signals.

Parts 1 to 5 prove a reduced form of the system. The statements to compare with the print are in Part 6.
-/

/-! ## Part 1: reduced constants -/
namespace KOW

/-- exogenous constants of the reduced system; `n = N-1`. -/
structure Par where
  n : ℝ
  tH : ℝ
  tL : ℝ
  t0 : ℝ
  r : ℝ
  g : ℝ   -- alpha_G
  hn : 2 ≤ n
  hH : 0 < tH
  hL : 0 < tL
  h0 : 0 < t0
  hr : 0 < r
  hg : 0 < g

namespace Par
variable (p : Par)
noncomputable def B : ℝ := p.tH + p.n * p.tL
noncomputable def a : ℝ := p.t0 / p.B
noncomputable def τ : ℝ := p.t0^2 + p.tH^2 + p.n * p.tL^2
noncomputable def ω : ℝ := p.r + 2*p.g + p.τ
noncomputable def C : ℝ := (p.ω + p.τ)/2
noncomputable def q : ℝ := 1/p.n
noncomputable def m : ℝ := (p.n-1)/2
noncomputable def θ1 : ℝ := p.tH + p.a*p.t0
noncomputable def θ2 : ℝ := p.tL + p.a*p.t0
noncomputable def Δ : ℝ := p.m*p.tH - p.n*p.tL
noncomputable def P : ℝ := p.tH + p.m*p.tL + p.a*p.t0*(p.n+1)/2
noncomputable def n0 : ℝ := 1/(1+p.a^2*(p.n+1))
noncomputable def E : ℝ := (p.n+1)*p.q/2

lemma npos : 0 < p.n := by linarith [p.hn]
lemma Bpos : 0 < p.B := by have := p.npos; have := p.hH; have := p.hL; unfold B; positivity
lemma aB : p.a * p.B = p.t0 := by unfold a; field_simp [p.Bpos.ne']
lemma apos : 0 < p.a := div_pos p.h0 p.Bpos
lemma qn : p.q * p.n = 1 := by unfold q; field_simp [p.npos.ne']
lemma qpos : 0 < p.q := by unfold q; exact one_div_pos.mpr p.npos
lemma τpos : 0 < p.τ := by have := p.npos; have := p.hH; have := p.hL; have := p.h0; unfold τ; positivity
lemma ωτ : p.τ < p.ω := by unfold ω; linarith [p.hr, p.hg]
lemma Cpos : 0 < p.C := by unfold C; linarith [p.τpos, p.ωτ]
lemma Csq : p.ω * p.τ < p.C^2 := by
  unfold C; nlinarith [sq_pos_of_pos (sub_pos.mpr p.ωτ)]
lemma mpos : 0 < p.m := by unfold m; linarith [p.hn]
lemma n0pos : 0 < p.n0 := by
  unfold n0; have := p.npos; have := p.apos; positivity
lemma n0eq : p.n0 * (1+p.a^2*(p.n+1)) = 1 := by
  unfold n0; have := p.npos; have := p.apos; field_simp
lemma Epos : 0 < p.E := by have := p.npos; have := p.qpos; unfold E; positivity
lemma Ppos : 0 < p.P := by
  have := p.npos; have := p.hH; have := p.hL; have := p.h0; have := p.apos; have := p.mpos
  unfold P; positivity
lemma wθ : p.tH*p.θ1 + p.n*p.tL*p.θ2 = p.τ := by
  have h := p.aB; unfold B at h; unfold θ1 θ2 τ; linear_combination p.t0*h

/-- the elementary inequality behind "only if" -/
lemma key (hΔ : p.Δ ≤ 0) : p.P*(p.n*(p.tH-p.tL)) ≤ 3*(p.n+1)/2*p.τ := by
  have hn := p.hn; have hnp := p.npos; have hH := p.hH; have hL := p.hL; have h0 := p.h0
  have hd : (p.n-1)/2*p.tH ≤ p.n*p.tL := by have := hΔ; unfold Δ m at this; linarith
  have h1 : (p.tH + p.m*p.tL)*(p.n*(p.tH-p.tL)) ≤ 3*(p.n+1)/2*(p.tH^2+p.n*p.tL^2) := by
    have e1 : p.n*p.tL*((p.n-1)/2*p.tH) ≤ p.n*p.tL*(p.n*p.tL) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have e2 : 0 ≤ p.n*p.tH*p.tL := by positivity
    have e3 : 0 ≤ p.n*(p.n-1)/2*p.tL^2 := by
      have : 0 ≤ p.n-1 := by linarith
      positivity
    unfold m
    nlinarith [sq_nonneg p.tH, sq_nonneg p.tL, mul_pos hnp (pow_pos hL 2)]
  have h2 : p.a*p.t0*(p.n+1)/2*(p.n*(p.tH-p.tL)) ≤ 3*(p.n+1)/2*p.t0^2 := by
    have h3 : p.n*(p.tH-p.tL) ≤ 3*p.B := by unfold B; nlinarith
    have h4 : 0 ≤ p.a*p.t0*(p.n+1)/2 := by have := p.apos; positivity
    calc _ ≤ p.a*p.t0*(p.n+1)/2*(3*p.B) := mul_le_mul_of_nonneg_left h3 h4
      _ = 3*(p.n+1)/2*p.t0*(p.a*p.B) := by ring
      _ = _ := by rw [p.aB]; ring
  unfold P τ; nlinarith

/-- trace and determinant of `K = C² - ω w θ' + κ v (Wv)'` -/
noncomputable def trK (κ : ℝ) : ℝ := 2*p.C^2 - p.ω*p.τ + κ*(1+p.q)
noncomputable def k11 (κ : ℝ) : ℝ := p.C^2 - p.ω*p.tH*p.θ1 + κ
noncomputable def k12 (κ : ℝ) : ℝ := -p.ω*p.tH*p.θ2 - κ*p.q
noncomputable def k21 (κ : ℝ) : ℝ := -p.ω*(p.n*p.tL)*p.θ1 - κ
noncomputable def k22 (κ : ℝ) : ℝ := p.C^2 - p.ω*(p.n*p.tL)*p.θ2 + κ*p.q
noncomputable def detK (κ : ℝ) : ℝ := p.k11 κ*p.k22 κ - p.k12 κ*p.k21 κ

lemma trK_eq (κ : ℝ) : p.k11 κ + p.k22 κ = p.trK κ := by
  unfold k11 k22 trK; linear_combination -p.ω*p.wθ

lemma detK_eq (κ : ℝ) : p.C^2*p.trK κ - p.C^4 - p.detK κ = p.ω*κ*p.B^2*(p.q*(1+p.a^2*(p.n+1))) := by
  have h := p.wθ; have hq := p.qn; have hB := p.aB
  have hθ : p.q*p.θ1 + p.θ2 = p.q*(1+p.a^2*(p.n+1))*p.B := by
    unfold θ1 θ2; rw [← hB]; unfold B
    linear_combination (-p.tL + p.a^2*p.tL*(-p.n) -p.a^2*p.tH) * hq
  unfold detK k11 k22 k12 k21 trK
  have : p.tH + p.n*p.tL = p.B := rfl
  linear_combination (p.C^2*p.ω)*h + p.ω*κ*p.B*hθ + (p.ω*κ*(p.q*p.θ1+p.θ2))*this

set_option maxHeartbeats 1000000 in
/-- "Only if", scalar form. -/
theorem neg_gamma (hΔ : p.Δ ≤ 0) {κ T d γ : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hd : 0 < d)
    (hT2 : T^2 = p.trK κ + 2*d) (hd2 : d^2 = p.detK κ)
    (hg : (p.C^2+d+p.r*T/2)*((p.C*T-p.C^2-d)*p.n0*(p.n+1)/2 - p.ω*p.B*p.Δ)
        - p.ω*p.P*(p.C*T-p.C^2-d)*p.n0*(p.n*(p.tH-p.tL))
        + (κ*p.E + T*γ)*((p.C*T-p.C^2-d)*p.n0*(p.n+1)+p.ω*p.B^2) = 0) : γ < 0 := by
  have hC := p.Cpos; have hCs := p.Csq; have hτ := p.τpos; have hω := lt_trans p.τpos p.ωτ
  have hn0 := p.n0pos; have hnp := p.npos; have hB := p.Bpos; have hE := p.Epos; have hq := p.qpos
  have hr := p.hr
  set e := p.C*T-p.C^2-d with he
  have hTC : p.C ≤ T := by
    have : p.C^2 ≤ T^2 := by
      rw [hT2]; unfold trK
      have : 0 ≤ κ*(1+p.q) := by positivity
      nlinarith
    exact (sq_le_sq₀ hC.le hT.le).mp this
  have hprod : e*(p.C^2+p.C*T+d) = p.ω*κ*p.B^2*(p.q*(1+p.a^2*(p.n+1))) := by
    rw [← p.detK_eq κ, ← hd2, he]; linear_combination p.C^2*hT2
  have hs : 0 < p.C^2+p.C*T+d := by positivity
  have hep : 0 < e := by
    have : 0 < e*(p.C^2+p.C*T+d) := by rw [hprod]; have := p.apos; positivity
    exact (mul_pos_iff_of_pos_right hs).mp this
  have hG : 0 < e*p.n0*(p.n+1)+p.ω*p.B^2 := by positivity
  -- κ E ω B² = (N/2) n0 e (C²+CT+d)
  have hk : κ*p.E*(p.ω*p.B^2) = (p.n+1)/2*p.n0*e*(p.C^2+p.C*T+d) := by
    have h1 := p.n0eq
    unfold E
    linear_combination (-(p.n+1)/2*p.n0)*hprod - (p.ω*κ*p.B^2*p.q*(p.n+1)/2)*h1
  have hkey := p.key hΔ
  by_contra hγ; rw [not_lt] at hγ
  have t1 : 0 ≤ (p.C^2+d+p.r*T/2)*(-(p.ω*p.B*p.Δ)) := by
    have : 0 ≤ -(p.ω*p.B*p.Δ) := by
      have := mul_nonneg (mul_pos hω hB).le (neg_nonneg.mpr hΔ); linarith
    positivity
  have t2 : 0 ≤ T*γ*(e*p.n0*(p.n+1)+p.ω*p.B^2) := by positivity
  have t3 : 0 ≤ κ*p.E*(e*p.n0*(p.n+1)) := by positivity
  have t4 : 0 ≤ p.r*T/2*(e*p.n0*(p.n+1)/2) := by positivity
  have hen : 0 < e*p.n0 := by positivity
  have t5 : e*p.n0*(p.ω*(p.P*(p.n*(p.tH-p.tL)))) ≤ e*p.n0*(p.ω*(3*(p.n+1)/2*p.τ)) := by gcongr
  have t6 : 3*(p.ω*p.τ) < 2*p.C^2+p.C*T+2*d := by nlinarith
  have t7 : e*p.n0*(p.n+1)/2*(3*(p.ω*p.τ)) < e*p.n0*(p.n+1)/2*(2*p.C^2+p.C*T+2*d) := by gcongr
  linarith [hg, hk, t1, t2, t3, t4, t5, t7]

noncomputable def W11 : ℝ := 1 + p.a^2
noncomputable def W12 : ℝ := p.a^2
noncomputable def W22 : ℝ := p.q + p.a^2
noncomputable def w2 : ℝ := p.n*p.tL
noncomputable def β : ℝ := p.g + p.τ

lemma θ1W : p.θ1 = p.W11*p.tH + p.W12*p.w2 := by
  have h := p.aB; unfold B at h; unfold θ1 W11 W12 w2; linear_combination -p.a*h
lemma θ2W : p.θ2 = p.W12*p.tH + p.W22*p.w2 := by
  have h := p.aB; have hq := p.qn; unfold B at h; unfold θ2 W22 W12 w2
  linear_combination -p.a*h - p.tL*hq
lemma θP : p.θ1 + p.m*p.θ2 = p.P := by unfold θ1 θ2 P m; ring
lemma Eq' : 1 - p.m*p.q = p.E := by
  have hq := p.qn; unfold m E; linear_combination -hq
lemma τW : p.θ1*p.tH + p.θ2*p.w2 = p.τ := by have := p.wθ; unfold w2; linarith

/-- The reduced system: `Q = [[nn,nx],[nx,xx]]`, `y,k,s` scaled `ψ_Sn, γ_P, ψ_SS`;
`k*s = γ_S`. -/
structure Sol (nn nx xx y k s : ℝ) : Prop where
  R11 : -(p.r+2*p.β)*nn + 2*(nn*p.θ1+nx*p.θ2)*p.tH
      + (nn^2*p.W11+2*nn*nx*p.W12+nx^2*p.W22) = k*y^2/2
  R12 : -(p.r+2*p.β)*nx + (nn*p.θ1+nx*p.θ2)*p.w2 + p.tH*(p.θ1*nx+p.θ2*xx)
      + (nn*nx*p.W11+(nn*xx+nx^2)*p.W12+nx*xx*p.W22) = -(k*y^2/2)
  R22 : -(p.r+2*p.β)*xx + 2*(nx*p.θ1+xx*p.θ2)*p.w2
      + (nx^2*p.W11+2*nx*xx*p.W12+xx^2*p.W22) = k*y^2/2
  L1 : y*(-(p.r+p.β) + p.tH*(p.θ1+p.m*p.θ2) + nn*(p.W11+p.m*p.W12) + nx*(p.W12+p.m*p.W22))
      - k*s*y = p.t0*p.tH + p.a*(nn+nx)
  L2 : y*(-(p.r+p.β)*p.m + p.w2*(p.θ1+p.m*p.θ2) + nx*(p.W11+p.m*p.W12) + xx*(p.W12+p.m*p.W22))
      + k*s*y = p.t0*p.w2 + p.a*(nx+xx)
  S : s*(p.r+2*(k*s)) = 1 + y^2*(p.W11+2*p.m*p.W12+p.m^2*p.W22) - 2*p.a*y*(1+p.m)

lemma sqZ {w1 w2 A1 A2 A3 nn nx xx C ω κ : ℝ}
    (hC : 2*C = ω + ((A1*w1+A2*w2)*w1+(A2*w1+A3*w2)*w2))
    (h1 : -(2*C)*nn + 2*(nn*(A1*w1+A2*w2)+nx*(A2*w1+A3*w2))*w1
      + (nn^2*A1+2*nn*nx*A2+nx^2*A3) = κ)
    (h2 : -(2*C)*nx + (nn*(A1*w1+A2*w2)+nx*(A2*w1+A3*w2))*w2
      + w1*((A1*w1+A2*w2)*nx+(A2*w1+A3*w2)*xx)
      + (nn*nx*A1+(nn*xx+nx^2)*A2+nx*xx*A3) = -κ)
    (h3 : -(2*C)*xx + 2*(nx*(A1*w1+A2*w2)+xx*(A2*w1+A3*w2))*w2
      + (nx^2*A1+2*nx*xx*A2+xx^2*A3) = κ) :
    let X11 := w1^2+nn; let X12 := w1*w2+nx; let X22 := w2^2+xx
    let z11 := C-(X11*A1+X12*A2); let z12 := -(X11*A2+X12*A3)
    let z21 := -(X12*A1+X22*A2); let z22 := C-(X12*A2+X22*A3)
    z11^2+z12*z21 = C^2-ω*w1*(A1*w1+A2*w2)+κ*(A1-A2) ∧
    z11*z12+z12*z22 = -ω*w1*(A2*w1+A3*w2)+κ*(A2-A3) ∧
    z21*z11+z22*z21 = -ω*w2*(A1*w1+A2*w2)-κ*(A1-A2) ∧
    z21*z12+z22^2 = C^2-ω*w2*(A2*w1+A3*w2)-κ*(A2-A3) := by
  have hω : ω = 2*C - ((A1*w1+A2*w2)*w1+(A2*w1+A3*w2)*w2) := by linarith
  subst hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination A1*h1 + A2*h2
  · linear_combination A2*h1 + A3*h2
  · linear_combination A1*h2 + A2*h3
  · linear_combination A2*h2 + A3*h3

/-- Negative semidefinite information block gives positive determinant and trace of `Z`. -/
lemma pos_of_nsd {nn nx xx : ℝ}
    (hQ : ∀ x y : ℝ, nn*x^2+2*nx*x*y+xx*y^2 ≤ 0) :
    let X11 := p.tH^2+nn; let X12 := p.tH*p.w2+nx; let X22 := p.w2^2+xx
    let z11 := p.C-(X11*p.W11+X12*p.W12); let z12 := -(X11*p.W12+X12*p.W22)
    let z21 := -(X12*p.W11+X22*p.W12); let z22 := p.C-(X12*p.W12+X22*p.W22)
    0 < z11+z22 ∧ 0 < z11*z22-z12*z21 := by
  intro X11 X12 X22 z11 z12 z21 z22
  have hq := p.qpos
  have hl : 0 < p.C - p.τ := by unfold C; linarith [p.ωτ]
  -- S = W Z, symmetric
  set S11 := p.W11*z11+p.W12*z21 with h11
  set S12 := p.W11*z12+p.W12*z22 with h12
  set S22 := p.W12*z12+p.W22*z22 with h22
  have hsym : p.W12*z11+p.W22*z21 = S12 := by simp only [h12, z11, z12, z21, z22]; ring
  have form : ∀ x y : ℝ, (p.C-p.τ)*(x^2+p.q*y^2) ≤ S11*x^2+2*S12*x*y+S22*y^2 := by
    intro x y
    have h1 := hQ (p.W11*x+p.W12*y) (p.W12*x+p.W22*y)
    have e : S11*x^2+2*S12*x*y+S22*y^2 = p.C*(p.W11*x^2+2*p.W12*x*y+p.W22*y^2)
        - (p.θ1*x+p.θ2*y)^2 - (nn*(p.W11*x+p.W12*y)^2
        + 2*nx*(p.W11*x+p.W12*y)*(p.W12*x+p.W22*y) + xx*(p.W12*x+p.W22*y)^2) := by
      simp only [h11, h12, h22, z11, z12, z21, z22, X11, X12, X22, p.θ1W, p.θ2W]; ring
    have cs : (p.θ1*x+p.θ2*y)^2 ≤ p.τ*(p.W11*x^2+2*p.W12*x*y+p.W22*y^2) := by
      have : p.τ*(p.W11*x^2+2*p.W12*x*y+p.W22*y^2) - (p.θ1*x+p.θ2*y)^2
          = (p.W11*p.W22-p.W12^2)*(p.tH*y-p.w2*x)^2 := by
        rw [← p.τW, p.θ1W, p.θ2W]; ring
      have hdet : 0 ≤ p.W11*p.W22-p.W12^2 := by
        have : p.W11*p.W22-p.W12^2 = p.q + p.a^2*p.q + p.a^2 := by unfold W11 W12 W22; ring
        rw [this]; positivity
      nlinarith [mul_nonneg hdet (sq_nonneg (p.tH*y-p.w2*x))]
    have low : x^2+p.q*y^2 ≤ p.W11*x^2+2*p.W12*x*y+p.W22*y^2 := by
      have : p.W11*x^2+2*p.W12*x*y+p.W22*y^2 = x^2+p.q*y^2 + p.a^2*(x+y)^2 := by
        unfold W11 W12 W22; ring
      rw [this]; have := mul_nonneg (sq_nonneg p.a) (sq_nonneg (x+y)); linarith
    have := mul_le_mul_of_nonneg_left low hl.le
    rw [e]; nlinarith
  have s11 : 0 < S11 := by have := form 1 0; norm_num at this; linarith
  have s22 : 0 < S22 := by
    have := form 0 1; norm_num at this; have := mul_pos hl hq; linarith
  have sdet : 0 < S11*S22-S12^2 := by
    have h := form (-S12) S11
    have h' : S11*(-S12)^2+2*S12*(-S12)*S11+S22*S11^2 = S11*(S11*S22-S12^2) := by ring
    rw [h'] at h
    have : 0 < (p.C-p.τ)*((-S12)^2+p.q*S11^2) := by positivity
    exact (mul_pos_iff_of_pos_left s11).mp (lt_of_lt_of_le this h)
  have dW : 0 < p.W11*p.W22-p.W12^2 := by
    have : p.W11*p.W22-p.W12^2 = p.q + p.a^2*p.q + p.a^2 := by unfold W11 W12 W22; ring
    rw [this]; positivity
  constructor
  · have h := form 1 (-1); norm_num at h
    have e : (p.W11*p.W22-p.W12^2)*(z11+z22)
        = p.q*S11 + S22 + p.a^2*(S11-2*S12+S22) := by
      have e0 : (p.W11*p.W22-p.W12^2)*(z11+z22) = p.W22*S11 - p.W12*S12 - p.W12*S12 + p.W11*S22 := by
        nth_rewrite 1 [← hsym]; simp only [h11, h12, h22]; ring
      rw [e0]; unfold W11 W12 W22; ring
    have : 0 ≤ p.a^2*(S11-2*S12+S22) := by
      have : 0 ≤ (p.C-p.τ)*(1+p.q) := by positivity
      apply mul_nonneg (sq_nonneg _); linarith
    have : 0 < (p.W11*p.W22-p.W12^2)*(z11+z22) := by rw [e]; have := mul_pos hq s11; linarith
    exact (mul_pos_iff_of_pos_left dW).mp this
  · have e : (p.W11*p.W22-p.W12^2)*(z11*z22-z12*z21) = S11*S22-S12^2 := by
      have : S12^2 = S12*(p.W12*z11+p.W22*z21) := by rw [hsym]; ring
      rw [this]; simp only [h11, h12, h22]; ring
    exact (mul_pos_iff_of_pos_left dW).mp (by rw [e]; exact sdet)

end Par
end KOW

/-! ## Part 2: only if, reduced form -/
namespace KOW
namespace Par
variable (p : Par)
set_option maxHeartbeats 1600000 in
/-- "Only if" for the reduced system. -/
theorem only_if {nn nx xx y k s : ℝ} (h : p.Sol nn nx xx y k s) (hk : 0 < k) (hγ : 0 < k*s)
    (hQ : ∀ x y : ℝ, nn*x^2+2*nx*x*y+xx*y^2 ≤ 0) : 0 < p.Δ := by
  by_contra hΔ
  rw [not_lt] at hΔ
  obtain ⟨hT, hd⟩ := p.pos_of_nsd hQ
  have hC2 : 2*p.C = p.ω + ((p.W11*p.tH+p.W12*p.w2)*p.tH+(p.W12*p.tH+p.W22*p.w2)*p.w2) := by
    rw [← p.θ1W, ← p.θ2W, p.τW]; unfold C; ring
  have hrβ : p.r+2*p.β = 2*p.C := by unfold β C ω; ring
  have R11 := h.R11; have R12 := h.R12; have R22 := h.R22
  rw [hrβ, p.θ1W, p.θ2W] at R11 R12 R22
  obtain ⟨Z1, Z2, Z3, Z4⟩ := sqZ hC2 R11 R12 R22
  have L1 := h.L1; have L2 := h.L2
  rw [p.θP] at L1 L2
  have hv1 : p.W11 - p.W12 = 1 := by unfold W11 W12; ring
  have hv2 : p.W12 - p.W22 = -p.q := by unfold W12 W22; ring
  rw [hv1, ← p.θ1W] at Z1 Z3
  rw [hv2, ← p.θ2W] at Z2 Z4
  set X11 := p.tH^2+nn with hX11
  set X12 := p.tH*p.w2+nx with hX12
  set X22 := p.w2^2+xx with hX22
  set z11 := p.C-(X11*p.W11+X12*p.W12) with h11
  set z12 := -(X11*p.W12+X12*p.W22) with h12
  set z21 := -(X12*p.W11+X22*p.W12) with h21
  set z22 := p.C-(X12*p.W12+X22*p.W22) with h22
  set T := z11+z22 with hTd
  set d := z11*z22-z12*z21 with hdd
  set κ := k*y^2/2 with hκd
  have K1 : T*z11 = p.k11 κ + d := by unfold k11; rw [hTd, hdd]; linear_combination Z1
  have K2 : T*z12 = p.k12 κ := by unfold k12; rw [hTd]; linear_combination Z2
  have K3 : T*z21 = p.k21 κ := by unfold k21; rw [hTd]; unfold w2 at Z3; linear_combination Z3
  have K4 : T*z22 = p.k22 κ + d := by unfold k22; rw [hTd, hdd]; unfold w2 at Z4; linear_combination Z4
  have hT2 : T^2 = p.trK κ + 2*d := by
    rw [← p.trK_eq]; linear_combination K1 + K4 + T*hTd
  have hd2 : d^2 = p.detK κ := by
    have e : T^2*d = (p.k11 κ + d)*(p.k22 κ + d) - p.k12 κ*p.k21 κ := by
      rw [← K1, ← K2, ← K3, ← K4, hdd]; ring
    unfold detK; rw [hT2, ← p.trK_eq] at e; linear_combination e
  have hC := p.Cpos; have hω := lt_trans p.τpos p.ωτ
  have hn0 := p.n0pos; have hnp := p.npos; have hB := p.Bpos; have ha := p.apos
  have hBd : p.tH + p.w2 = p.B := rfl
  have haB := p.aB
  have hκ0 : 0 ≤ κ := by rw [hκd]; positivity
  set e := p.C*T-p.C^2-d with he
  have hprod : e*(p.C^2+p.C*T+d) = p.ω*κ*p.B^2*(p.q*(1+p.a^2*(p.n+1))) := by
    rw [← p.detK_eq κ, ← hd2, he]; linear_combination p.C^2*hT2
  have hep : 0 ≤ e := by
    have hs : 0 < p.C^2+p.C*T+d := by positivity
    have : 0 ≤ e*(p.C^2+p.C*T+d) := by rw [hprod]; have := p.qpos; positivity
    exact (mul_nonneg_iff_of_pos_right hs).mp this
  have hθ : p.n0*(p.θ1 + p.n*p.θ2) = p.B := by
    have h1 : p.θ1 + p.n*p.θ2 = (1+p.a^2*(p.n+1))*p.B := by
      unfold θ1 θ2; rw [← haB]; unfold B; ring
    rw [h1, ← mul_assoc, p.n0eq, one_mul]
  have o1 : p.n0*(p.W11+p.n*p.W12) = 1 := by
    have := p.n0eq; unfold W11 W12; linear_combination this
  have o2 : p.n0*(p.W12+p.n*p.W22) = 1 := by
    have := p.n0eq; have hq := p.qn; unfold W22 W12; linear_combination this + p.n0*hq
  have c1 : X11+X12 = p.n0*((p.C-z11) - p.n*z12) := by
    rw [h11, h12]; linear_combination -X11*o1 - X12*o2
  have c2 : X12+X22 = p.n0*(-z21 + p.n*(p.C-z22)) := by
    rw [h21, h22]; linear_combination -X12*o1 - X22*o2
  have hq := p.qn
  have Q1 : T*(X11+X12) = e*p.n0 + p.ω*p.B*p.tH := by
    rw [c1]; unfold k11 at K1; unfold k12 at K2
    linear_combination -p.n0*K1 - p.n*p.n0*K2 + p.ω*p.tH*hθ + p.n0*κ*hq
  have Q2 : T*(X12+X22) = e*p.n0*p.n + p.ω*p.B*p.w2 := by
    rw [c2]; unfold k21 at K3; unfold k22 at K4; unfold w2
    linear_combination -p.n0*K3 - p.n*p.n0*K4 + p.ω*(p.n*p.tL)*hθ - p.n0*κ*hq
  have hG : 0 < e*p.n0*(p.n+1)+p.ω*p.B^2 := by positivity
  have hQQ : T*(X11+X12) + T*(X12+X22) = e*p.n0*(p.n+1)+p.ω*p.B^2 := by
    rw [Q1, Q2]; linear_combination p.ω*p.B*hBd
  have M1 : -y*(z11+p.m*z12+p.r/2+k*s) = p.a*(X11+X12) := by
    have hh : p.r+p.β = p.C+p.r/2 := by unfold β C ω; ring
    rw [h11, h12, hX11, hX12]; rw [← p.θP, p.θ1W, p.θ2W, hh] at L1
    linear_combination L1 - p.tH*haB - p.a*p.tH*hBd
  have M2 : -y*(z21+p.m*z22+p.m*(p.r/2)-k*s) = p.a*(X12+X22) := by
    have hh : p.r+p.β = p.C+p.r/2 := by unfold β C ω; ring
    rw [h21, h22, hX22, hX12]; rw [← p.θP, p.θ1W, p.θ2W, hh] at L2
    linear_combination L2 - p.w2*haB - p.a*p.w2*hBd
  have hy : y ≠ 0 := by
    rintro hy
    rw [hy] at M1 M2
    have h1 : X11+X12 = 0 := by
      have : p.a*(X11+X12) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha.ne'
    have h2 : X12+X22 = 0 := by
      have : p.a*(X12+X22) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha.ne'
    rw [h1, h2] at hQQ; linarith
  have hκ : 0 < κ := by rw [hκd]; positivity
  have cross : (z11+p.m*z12+p.r/2+k*s)*(X12+X22) - (z21+p.m*z22+p.m*(p.r/2)-k*s)*(X11+X12) = 0 := by
    have : y*((z11+p.m*z12+p.r/2+k*s)*(X12+X22) - (z21+p.m*z22+p.m*(p.r/2)-k*s)*(X11+X12)) = 0 := by
      linear_combination -(X12+X22)*M1 + (X11+X12)*M2
    exact (mul_eq_zero.mp this).resolve_left hy
  have hE := p.Eq'
  have p1 : T*(z11+p.m*z12+p.r/2) = (p.C^2+d+p.r*T/2) - p.ω*p.tH*p.P + κ*p.E := by
    rw [← hE, ← p.θP]; unfold k11 at K1; unfold k12 at K2; linear_combination K1 + p.m*K2
  have p2 : T*(z21+p.m*z22+p.m*(p.r/2)) = p.m*(p.C^2+d+p.r*T/2) - p.ω*p.w2*p.P - κ*p.E := by
    rw [← hE, ← p.θP]; unfold k21 at K3; unfold k22 at K4; unfold w2; linear_combination K3 + p.m*K4
  refine absurd (p.neg_gamma hΔ hκ hT hd hT2 hd2 (γ := k*s) ?_) (not_lt.mpr hγ.le)
  have big : (T*(z11+p.m*z12+p.r/2)+T*(k*s))*(T*(X12+X22))
      - (T*(z21+p.m*z22+p.m*(p.r/2))-T*(k*s))*(T*(X11+X12)) = 0 := by
    linear_combination T^2*cross
  rw [p1, p2, Q1, Q2] at big
  rw [← he]
  have hΔd : p.Δ = p.m*p.tH - p.w2 := rfl
  have hm : p.n - p.m = (p.n+1)/2 := by unfold m; ring
  rw [hΔd]
  have hw : p.w2 = p.n*p.tL := rfl
  linear_combination big - (p.C^2+d+p.r*T/2)*e*p.n0*hm - p.ω*p.P*e*p.n0*hw - (κ*p.E+T*(k*s))*p.ω*p.B*hBd
end Par
end KOW

/-! ## Part 3: from the two scalar facts to a solution -/
namespace KOW

lemma Dfacts {C l j δ b κ T d : ℝ} (hC : 0 < C) (hl : 0 < l) (hj : 0 < j) (hδ : 0 ≤ δ)
    (hb0 : 0 ≤ b) (hb : b = j*(C-l) - δ) (hκ : 0 ≤ κ) (hT : 0 < T) (hd : 0 < d)
    (hT2 : T^2 = C^2+l^2+κ*j+2*d) (hd2 : d^2 = C^2*l^2 + κ*(l^2*j+(C+l)*δ)) :
    C+l ≤ T ∧ 0 ≤ (d+C*l)*(T-(C+l)) - κ*(l*j+δ) := by
  set c1 := l^2*j+(C+l)*δ with hc1
  have hc : 0 < c1 := by have : 0 < l^2*j := by positivity
                         have : 0 ≤ (C+l)*δ := by positivity
                         linarith
  have hCl : 0 < C*l := by positivity
  have hD : 0 ≤ d - C*l := by
    have : (C*l)^2 ≤ d^2 := by rw [hd2]; have := mul_nonneg hκ hc.le; nlinarith
    linarith [(sq_le_sq₀ hCl.le hd.le).mp this]
  have hg : 0 ≤ l*j+δ := by positivity
  have sq : ((l*j+δ)*(d-C*l)+c1*(C+l))^2 ≤ (c1*T)^2 := by
    have : (c1*T)^2 - ((l*j+δ)*(d-C*l)+c1*(C+l))^2 = (d-C*l)^2*(δ*b) := by
      rw [hb, hc1]; linear_combination c1^2*hT2 - j*c1*hd2
    have : 0 ≤ (d-C*l)^2*(δ*b) := by positivity
    linarith
  have main : (l*j+δ)*(d-C*l)+c1*(C+l) ≤ c1*T :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp sq
  refine ⟨?_, ?_⟩
  · have : c1*(C+l) ≤ c1*T := by have := mul_nonneg hg hD; linarith
    exact le_of_mul_le_mul_left this hc
  · have h1 : c1*((d+C*l)*(T-(C+l)) - κ*(l*j+δ))
        = (d+C*l)*(c1*T - ((l*j+δ)*(d-C*l)+c1*(C+l))) := by
      linear_combination (l*j+δ)*hd2
    have h2 : 0 ≤ (d+C*l)*(c1*T - ((l*j+δ)*(d-C*l)+c1*(C+l))) :=
      mul_nonneg (by positivity) (by linarith)
    rw [← h1] at h2
    exact (mul_nonneg_iff_of_pos_left hc).mp h2

/-- a symmetric 2x2 form with nonnegative determinant and nonnegative `tr (R W)` is `≥ 0`. -/
lemma psd2 {R1 R2 R3 q a : ℝ} (hq : 0 < q) (hdet : 0 ≤ R1*R3-R2^2)
    (htr : 0 ≤ R1 + q*R3 + a^2*(R1+2*R2+R3)) (x y : ℝ) : 0 ≤ R1*x^2+2*R2*x*y+R3*y^2 := by
  by_cases h1 : 0 < R1
  · have : R1*(R1*x^2+2*R2*x*y+R3*y^2) = (R1*x+R2*y)^2+(R1*R3-R2^2)*y^2 := by ring
    have h2 : 0 ≤ R1*(R1*x^2+2*R2*x*y+R3*y^2) := by rw [this]; positivity
    exact (mul_nonneg_iff_of_pos_left h1).mp h2
  by_cases h3 : 0 < R3
  · have : R3*(R1*x^2+2*R2*x*y+R3*y^2) = (R2*x+R3*y)^2+(R1*R3-R2^2)*x^2 := by ring
    have h2 : 0 ≤ R3*(R1*x^2+2*R2*x*y+R3*y^2) := by rw [this]; positivity
    exact (mul_nonneg_iff_of_pos_left h3).mp h2
  rw [not_lt] at h1 h3
  have hs : R1+2*R2+R3 ≤ 0 := by nlinarith [sq_nonneg (R1-R3), sq_nonneg (R1+R3+2*R2), sq_nonneg (R1+R3-2*R2)]
  have h4 : a^2*(R1+2*R2+R3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hs
  have h5 : q*R3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le h3
  have e1 : R1 = 0 := by linarith
  have e3 : R3 = 0 := by
    have : q*R3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hq.ne'
  have e2 : R2 = 0 := by rw [e1, e3] at hdet; nlinarith [sq_nonneg R2]
  rw [e1, e2, e3]; simp

namespace Par
variable (p : Par)
noncomputable def i11 : ℝ := 1 - p.a^2*p.n0
noncomputable def i12 : ℝ := -p.a^2*p.n*p.n0
noncomputable def i22 : ℝ := p.n - p.a^2*p.n^2*p.n0
noncomputable def dW : ℝ := p.q*(1+p.a^2*(p.n+1))

lemma iW1 : p.i11*p.W11+p.i12*p.W12 = 1 := by
  unfold i11 i12 W11 W12; linear_combination -p.a^2*p.n0eq
lemma iW2 : p.i11*p.W12+p.i12*p.W22 = 0 := by
  unfold i11 i12 W12 W22; linear_combination -p.a^2*p.n0eq - p.a^2*p.n0*p.qn
lemma iW3 : p.i12*p.W11+p.i22*p.W12 = 0 := by
  unfold i12 i22 W11 W12; linear_combination -p.a^2*p.n*p.n0eq
lemma iW4 : p.i12*p.W12+p.i22*p.W22 = 1 := by
  unfold i12 i22 W12 W22; linear_combination -p.a^2*p.n*p.n0eq + (1-p.a^2*p.n*p.n0)*p.qn
lemma dW_eq : p.dW = p.W11*p.W22-p.W12^2 := by
  unfold dW W11 W12 W22; linear_combination p.a^2*p.qn
lemma dWpos : 0 < p.dW := by have := p.qpos; have := p.apos; have := p.npos; unfold dW; positivity
lemma di11 : p.dW*p.i11 = p.W22 := by
  rw [p.dW_eq]; linear_combination p.W22*p.iW1 - p.W12*p.iW2
lemma di12 : p.dW*p.i12 = -p.W12 := by
  rw [p.dW_eq]; linear_combination p.W22*p.iW3 - p.W12*p.iW4
lemma di22 : p.dW*p.i22 = p.W11 := by
  rw [p.dW_eq]; linear_combination p.W11*p.iW4 - p.W12*p.iW3
lemma lag : (1+p.q)*p.τ = p.B^2*p.dW + (p.tH-p.tL)^2 := by
  have hB := p.aB; have hq := p.qn
  have h1 : p.τ = (p.a*p.B)^2 + p.tH^2+p.n*p.tL^2 := by rw [hB]; rfl
  rw [h1]; unfold dW B
  linear_combination (p.tL^2 + p.a^2*(p.tH+p.n*p.tL)^2*(-1)+p.tL^2*0 - 2*p.tH*p.tL - p.n*p.tL^2)*hq

/-- information needed about `T = tr`, `d = det` for given `κ`. -/
structure TD (κ T d : ℝ) : Prop where
  T0 : 0 < T
  d0 : 0 < d
  T2 : T^2 = p.trK κ + 2*d
  d2 : d^2 = p.detK κ

noncomputable def e (T d : ℝ) : ℝ := p.C*T-p.C^2-d

lemma e_eq {κ T d : ℝ} (h : p.TD κ T d) :
    p.e T d*(p.C^2+p.C*T+d) = p.ω*κ*p.B^2*p.dW := by
  have := p.detK_eq κ; unfold e dW; rw [← this, ← h.d2]; linear_combination p.C^2*h.T2

lemma e_nonneg {κ T d : ℝ} (hκ : 0 ≤ κ) (h : p.TD κ T d) : 0 ≤ p.e T d := by
  have := h.T0; have := h.d0; have := p.Cpos; have := lt_trans p.τpos p.ωτ; have := p.dWpos
  have hs : 0 < p.C^2+p.C*T+d := by positivity
  have h1 : 0 ≤ p.e T d*(p.C^2+p.C*T+d) := by rw [p.e_eq h]; positivity
  exact (mul_nonneg_iff_of_pos_right hs).mp h1

noncomputable def nnv (κ T d : ℝ) : ℝ := (p.e T d*p.i11 + p.ω*p.tH^2 - κ)/T - p.tH^2
noncomputable def nxv (κ T d : ℝ) : ℝ := (p.e T d*p.i12 + p.ω*p.tH*p.w2 + κ)/T - p.tH*p.w2
noncomputable def xxv (κ T d : ℝ) : ℝ := (p.e T d*p.i22 + p.ω*p.w2^2 - κ)/T - p.w2^2

lemma nsd {κ T d : ℝ} (hκ : 0 ≤ κ) (h : p.TD κ T d) (x y : ℝ) :
    p.nnv κ T d*x^2+2*p.nxv κ T d*x*y+p.xxv κ T d*y^2 ≤ 0 := by
  have hT := h.T0
  set e := p.e T d with he
  have hed : e = p.C*T-p.C^2-d := rfl
  have hl : 0 < (p.ω-p.τ)/2 := by linarith [p.ωτ]
  have hCd : p.C = (p.ω+p.τ)/2 := rfl
  have hω : p.C + (p.ω-p.τ)/2 = p.ω := by rw [hCd]; ring
  have hτ : p.C - (p.ω-p.τ)/2 = p.τ := by rw [hCd]; ring
  have hlag := p.lag
  have hb0 : 0 ≤ p.B^2*p.dW := by have := p.dWpos; positivity
  have hdK := p.detK_eq κ
  have hdW : p.q*(1+p.a^2*(p.n+1)) = p.dW := rfl
  rw [hdW] at hdK
  have T2' : T^2 = p.C^2+((p.ω-p.τ)/2)^2+κ*(1+p.q)+2*d := by
    rw [h.T2]; unfold trK; rw [hCd]; ring
  have d2' : d^2 = p.C^2*((p.ω-p.τ)/2)^2 + κ*(((p.ω-p.τ)/2)^2*(1+p.q)+(p.C+(p.ω-p.τ)/2)*(p.tH-p.tL)^2) := by
    rw [h.d2]; unfold trK at hdK
    have : p.detK κ = p.C^2*(2*p.C^2 - p.ω*p.τ + κ*(1+p.q)) - p.C^4 - p.ω*κ*p.B^2*p.dW := by linarith
    rw [this, hω, hCd]; linear_combination (p.ω*κ)*hlag
  obtain ⟨g1, g2⟩ := Dfacts p.Cpos hl (by have := p.qpos; positivity) (sq_nonneg (p.tH-p.tL)) hb0
    (by rw [hτ]; linarith) hκ hT h.d0 T2' d2'
  rw [hω] at g1 g2
  -- R = -T Q
  set R1 := (T-p.ω)*p.tH^2+κ-e*p.i11 with hR1
  set R2 := (T-p.ω)*(p.tH*p.w2)-κ-e*p.i12 with hR2
  set R3 := (T-p.ω)*p.w2^2+κ-e*p.i22 with hR3
  have hq := p.qpos
  have hBd : p.tH+p.w2 = p.B := rfl
  have wW : p.W11*p.tH^2+2*p.W12*p.tH*p.w2+p.W22*p.w2^2 = p.τ := by
    have := p.τW; rw [p.θ1W, p.θ2W] at this; linear_combination this
  have vW : p.W11-2*p.W12+p.W22 = 1+p.q := by unfold W11 W12 W22; ring
  have iW : p.W11*p.i11+2*p.W12*p.i12+p.W22*p.i22 = 2 := by linear_combination p.iW1+p.iW4
  have htr : R1*p.W11+2*R2*p.W12+R3*p.W22 = T*(T-p.ω) := by
    have : R1*p.W11+2*R2*p.W12+R3*p.W22 = (T-p.ω)*p.τ+κ*(1+p.q)-2*e := by
      rw [hR1, hR2, hR3]; linear_combination (T-p.ω)*wW + κ*vW - e*iW
    rw [this, hed]; have := T2'; rw [hCd] at this ⊢; linear_combination -this
  have hdet : p.dW*(R1*R3-R2^2) = T*((d+p.C*((p.ω-p.τ)/2))*(T-p.ω) - κ*((p.ω-p.τ)/2*(1+p.q)+(p.tH-p.tL)^2)) := by
    have h1 : p.dW*(R1*R3-R2^2) = (T-p.ω)*κ*(p.B^2*p.dW) - e*((T-p.ω)*p.τ+κ*(1+p.q)) + e^2 := by
      have a1 : p.dW*(p.i11*p.i22-p.i12^2) = 1 := by
        linear_combination p.i22*p.di11 - p.i12*p.di12 + p.iW4
      rw [← hBd, ← wW, ← vW]
      have b1 := p.di11; have b2 := p.di12; have b3 := p.di22
      rw [hR1, hR2, hR3]
      linear_combination e^2*a1 - e*((T-p.ω)*p.w2^2+κ)*b1 - e*((T-p.ω)*p.tH^2+κ)*b3
        + 2*e*((T-p.ω)*(p.tH*p.w2)-κ)*b2
    rw [h1, hed]
    have hbb : p.B^2*p.dW = (1+p.q)*p.τ - (p.tH-p.tL)^2 := by linarith
    rw [hbb]; have t := T2'; have dd := d2'; rw [hω] at dd; rw [hCd] at t dd ⊢
    linear_combination -d*t - dd
  have hd0 : 0 ≤ R1*R3-R2^2 := by
    have : 0 ≤ p.dW*(R1*R3-R2^2) := by rw [hdet]; exact mul_nonneg hT.le g2
    exact (mul_nonneg_iff_of_pos_left p.dWpos).mp this
  have ht0 : 0 ≤ R1+p.q*R3+p.a^2*(R1+2*R2+R3) := by
    have : R1+p.q*R3+p.a^2*(R1+2*R2+R3) = T*(T-p.ω) := by
      rw [← htr]; unfold W11 W12 W22; ring
    rw [this]; exact mul_nonneg hT.le (by linarith)
  have := psd2 hq hd0 ht0 x y
  have e1 : p.nnv κ T d*x^2+2*p.nxv κ T d*x*y+p.xxv κ T d*y^2 = -(R1*x^2+2*R2*x*y+R3*y^2)/T := by
    unfold nnv nxv xxv; rw [← he, hR1, hR2, hR3]; field_simp; ring
  rw [e1]; apply div_nonpos_of_nonpos_of_nonneg _ hT.le; linarith
end Par
end KOW

/-! ## Part 4: the solution built -/
namespace KOW

/-- from the `X`-form back to the printed Riccati equations -/
lemma unsq {w1 w2 A1 A2 A3 X1 X2 X3 C ω κ : ℝ}
    (hC : 2*C = ω + ((A1*w1+A2*w2)*w1+(A2*w1+A3*w2)*w2))
    (h1 : X1^2*A1+2*X1*X2*A2+X2^2*A3 - 2*C*X1 + (ω*w1^2-κ) = 0)
    (h2 : X1*X2*A1+(X1*X3+X2^2)*A2+X2*X3*A3 - 2*C*X2 + (ω*w1*w2+κ) = 0)
    (h3 : X2^2*A1+2*X2*X3*A2+X3^2*A3 - 2*C*X3 + (ω*w2^2-κ) = 0) :
    let nn := X1-w1^2; let nx := X2-w1*w2; let xx := X3-w2^2
    (-(2*C)*nn + 2*(nn*(A1*w1+A2*w2)+nx*(A2*w1+A3*w2))*w1
      + (nn^2*A1+2*nn*nx*A2+nx^2*A3) = κ) ∧
    (-(2*C)*nx + (nn*(A1*w1+A2*w2)+nx*(A2*w1+A3*w2))*w2
      + w1*((A1*w1+A2*w2)*nx+(A2*w1+A3*w2)*xx)
      + (nn*nx*A1+(nn*xx+nx^2)*A2+nx*xx*A3) = -κ) ∧
    (-(2*C)*xx + 2*(nx*(A1*w1+A2*w2)+xx*(A2*w1+A3*w2))*w2
      + (nx^2*A1+2*nx*xx*A2+xx^2*A3) = κ) := by
  have hω : ω = 2*C - ((A1*w1+A2*w2)*w1+(A2*w1+A3*w2)*w2) := by linarith
  subst hω
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

namespace Par
variable (p : Par)

lemma ricc {κ T d : ℝ} (h : p.TD κ T d) :
    let X1 := (p.e T d*p.i11 + p.ω*p.tH^2 - κ)/T
    let X2 := (p.e T d*p.i12 + p.ω*p.tH*p.w2 + κ)/T
    let X3 := (p.e T d*p.i22 + p.ω*p.w2^2 - κ)/T
    X1^2*p.W11+2*X1*X2*p.W12+X2^2*p.W22 - 2*p.C*X1 + (p.ω*p.tH^2-κ) = 0 ∧
    X1*X2*p.W11+(X1*X3+X2^2)*p.W12+X2*X3*p.W22 - 2*p.C*X2 + (p.ω*p.tH*p.w2+κ) = 0 ∧
    X2^2*p.W11+2*X2*X3*p.W12+X3^2*p.W22 - 2*p.C*X3 + (p.ω*p.w2^2-κ) = 0 := by
  have hT := h.T0.ne'
  set e := p.e T d with he
  have hed : e = p.C*T-p.C^2-d := rfl
  have hBd : p.tH+p.w2 = p.B := rfl
  have wW : p.W11*p.tH^2+2*p.W12*p.tH*p.w2+p.W22*p.w2^2 = p.τ := by
    have := p.τW; rw [p.θ1W, p.θ2W] at this; linear_combination this
  have vW : p.W11-2*p.W12+p.W22 = 1+p.q := by unfold W11 W12 W22; ring
  have he2 : e*(e-2*p.C*T) = -(p.ω*κ*p.B^2*p.dW) := by
    rw [← p.e_eq h, ← he, hed]; ring
  obtain ⟨F1, hF1⟩ : ∃ F, F = p.ω*p.tH^2-κ := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F, F = p.ω*p.tH*p.w2+κ := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F, F = p.ω*p.w2^2-κ := ⟨_, rfl⟩
  have hdF : F1*F3-F2^2 = -(p.ω*κ*p.B^2) := by rw [hF1, hF2, hF3, ← hBd]; ring
  have hE2 : e*(e-2*p.C*T) = (F1*F3-F2^2)*p.dW := by rw [he2, hdF]; ring
  have ht : F1*p.W11+2*F2*p.W12+F3*p.W22 = p.ω*p.τ - κ*(1+p.q) := by
    rw [← wW, ← vW, hF1, hF2, hF3]; ring
  have hF : 2*e - 2*p.C*T + T^2 + (F1*p.W11+2*F2*p.W12+F3*p.W22) = 0 := by
    rw [ht, h.T2, hed]; unfold trK; ring
  have j1 := p.iW1; have j2 := p.iW2; have j3 := p.iW3; have j4 := p.iW4
  have d1 := p.di11; have d2 := p.di12; have d3 := p.di22
  intro X1 X2 X3
  have x1 : T*X1 = e*p.i11+F1 := by simp only [X1]; rw [hF1]; field_simp; ring
  have x2 : T*X2 = e*p.i12+F2 := by simp only [X2]; rw [hF2]; field_simp; ring
  have x3 : T*X3 = e*p.i22+F3 := by simp only [X3]; rw [hF3]; field_simp; ring
  rw [← hF1, ← hF2, ← hF3]
  have T2 : T^2 ≠ 0 := pow_ne_zero 2 hT
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_eq_zero.mp (?_ : T^2*_ = 0)).resolve_left T2
    have : T^2*(X1^2*p.W11+2*X1*X2*p.W12+X2^2*p.W22 - 2*p.C*X1 + F1)
      = (T*X1)^2*p.W11+2*(T*X1)*(T*X2)*p.W12+(T*X2)^2*p.W22-2*p.C*T*(T*X1)+T^2*F1 := by ring
    rw [this, x1, x2]
    linear_combination p.i11*hE2 + F1*hF + (F1*F3-F2^2)*d1
      + (e^2*p.i11+2*e*F1)*j1 + (e^2*p.i12+2*e*F2)*j2
  · apply (mul_eq_zero.mp (?_ : T^2*_ = 0)).resolve_left T2
    have : T^2*(X1*X2*p.W11+(X1*X3+X2^2)*p.W12+X2*X3*p.W22 - 2*p.C*X2 + F2)
      = (T*X1)*(T*X2)*p.W11+((T*X1)*(T*X3)+(T*X2)^2)*p.W12+(T*X2)*(T*X3)*p.W22
        -2*p.C*T*(T*X2)+T^2*F2 := by ring
    rw [this, x1, x2, x3]
    linear_combination p.i12*hE2 + F2*hF + (F1*F3-F2^2)*d2
      + (e^2*p.i12+e*F2)*j1 + (e^2*p.i22+e*F3)*j2 + e*F1*j3 + e*F2*j4
  · apply (mul_eq_zero.mp (?_ : T^2*_ = 0)).resolve_left T2
    have : T^2*(X2^2*p.W11+2*X2*X3*p.W12+X3^2*p.W22 - 2*p.C*X3 + F3)
      = (T*X2)^2*p.W11+2*(T*X2)*(T*X3)*p.W12+(T*X3)^2*p.W22-2*p.C*T*(T*X3)+T^2*F3 := by ring
    rw [this, x2, x3]
    linear_combination p.i22*hE2 + F3*hF + (F1*F3-F2^2)*d3
      + (e^2*p.i12+2*e*F2)*j3 + (e^2*p.i22+2*e*F3)*j4

noncomputable def G (T d : ℝ) : ℝ := p.e T d*p.n0*(p.n+1)+p.ω*p.B^2
noncomputable def SS (T d : ℝ) : ℝ := p.C^2+d+p.r*T/2
/-- `T * G * γ` -/
noncomputable def num (κ T d : ℝ) : ℝ :=
  -(p.SS T d*(p.e T d*p.n0*(p.n+1)/2 - p.ω*p.B*p.Δ)
    - p.ω*p.P*p.e T d*p.n0*(p.n*(p.tH-p.tL)) + κ*p.E*p.G T d)
noncomputable def DD (T d : ℝ) : ℝ := p.SS T d*(p.n+1)/2 - p.ω*p.P*p.B
noncomputable def U : ℝ := p.W11+2*p.m*p.W12+p.m^2*p.W22
/-- the scalar equation, free of denominators -/
noncomputable def Psi (γ κ T d : ℝ) : ℝ :=
  γ*(p.r+2*γ)*(p.a*p.G T d)^2
   - 2*κ*(p.DD T d^2 + (p.a*p.G T d)^2*p.U + 2*p.a*(p.a*p.G T d)*p.DD T d*(1+p.m))

lemma Gpos {κ T d : ℝ} (hκ : 0 ≤ κ) (h : p.TD κ T d) : 0 < p.G T d := by
  have := p.e_nonneg hκ h; have := p.n0pos; have := p.npos; have := p.Bpos
  have := lt_trans p.τpos p.ωτ; unfold G; positivity

lemma cross {κ T d γ : ℝ} (hg : T*p.G T d*γ = p.num κ T d) :
    (p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ)*(p.e T d*p.n0*p.n+p.ω*p.B*p.w2)
    = (p.m*p.SS T d - p.ω*p.w2*p.P - κ*p.E - T*γ)*(p.e T d*p.n0+p.ω*p.B*p.tH) := by
  have hBd : p.tH+p.w2 = p.B := rfl
  have hw : p.w2 = p.n*p.tL := rfl
  have hm : p.n - p.m = (p.n+1)/2 := by unfold m; ring
  have hΔd : p.Δ = p.m*p.tH - p.w2 := rfl
  unfold num G at hg; rw [hΔd] at hg
  linear_combination hg + p.SS T d*p.e T d*p.n0*hm + p.ω*p.P*p.e T d*p.n0*hw
    + (κ*p.E+T*γ)*p.ω*p.B*hBd

lemma Uq : p.τ*p.U - p.P^2 = p.dW*(p.m*p.tH-p.w2)^2 := by
  rw [← p.θP, ← p.τW, p.θ1W, p.θ2W, p.dW_eq]; unfold U; ring

lemma DDne {κ T d γ : ℝ} (hκ : 0 ≤ κ) (h : p.TD κ T d) (hγ : 0 ≤ γ)
    (hg : T*p.G T d*γ = p.num κ T d) : p.DD T d ≠ 0 := by
  intro h0
  have hG := p.Gpos hκ h
  have hc := p.cross hg
  have hBd : p.tH+p.w2 = p.B := rfl
  have hm : 1 + p.m = (p.n+1)/2 := by unfold m; ring
  set p1 := p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ with hp1
  set p2 := p.m*p.SS T d - p.ω*p.w2*p.P - κ*p.E - T*γ with hp2
  have hs : p1 + p2 = 0 := by
    rw [← h0, hp1, hp2]; unfold DD; linear_combination p.SS T d*hm - p.ω*p.P*hBd
  have hz : p1*p.G T d = 0 := by
    unfold G
    have : p2 = -p1 := by linarith
    rw [this] at hc; linear_combination hc - p1*p.ω*p.B*hBd
  have h1 : p1 = 0 := (mul_eq_zero.mp hz).resolve_right hG.ne'
  have h2 : p2 = 0 := by linarith
  have hquad : (p.W11+p.m*p.W12)*p1 + (p.W12+p.m*p.W22)*p2
      = p.SS T d*p.U - p.ω*p.P^2 + κ*p.E^2 + T*γ*p.E := by
    have hP : (p.W11+p.m*p.W12)*p.tH+(p.W12+p.m*p.W22)*p.w2 = p.P := by
      rw [← p.θP, p.θ1W, p.θ2W]; ring
    have hE : (p.W11+p.m*p.W12)-(p.W12+p.m*p.W22) = p.E := by
      rw [← p.Eq']; unfold W11 W12 W22; ring
    rw [hp1, hp2]; unfold U; linear_combination -p.ω*p.P*hP + (κ*p.E+T*γ)*hE
  rw [h1, h2] at hquad
  have hU : p.P^2 ≤ p.τ*p.U := by
    have := p.Uq; have := mul_nonneg p.dWpos.le (sq_nonneg (p.m*p.tH-p.w2)); linarith
  have hω := lt_trans p.τpos p.ωτ
  have hUp : 0 < p.U := by
    have h3 := pow_pos p.Ppos 2
    exact (mul_pos_iff_of_pos_left p.τpos).mp (lt_of_lt_of_le h3 hU)
  have hSS : p.ω*p.τ < p.SS T d := by
    unfold SS; have := p.Csq; have := h.d0; have := mul_pos p.hr h.T0; linarith
  have a1 : p.ω*p.P^2 ≤ p.ω*(p.τ*p.U) := mul_le_mul_of_nonneg_left hU hω.le
  have a2 : p.ω*p.τ*p.U < p.SS T d*p.U := mul_lt_mul_of_pos_right hSS hUp
  have a3 : 0 ≤ κ*p.E^2 := by positivity
  have a4 : 0 ≤ T*γ*p.E := by have := p.Epos; have := h.T0; positivity
  linarith

set_option maxHeartbeats 1000000 in
theorem build {κ T d γ : ℝ} (hκ : 0 < κ) (h : p.TD κ T d) (hγ : 0 < γ)
    (hg : T*p.G T d*γ = p.num κ T d) (hΨ : p.Psi γ κ T d = 0) :
    ∃ y k s : ℝ, 0 < k ∧ 0 < k*s ∧ p.Sol (p.nnv κ T d) (p.nxv κ T d) (p.xxv κ T d) y k s := by
  have hD := p.DDne hκ.le h hγ.le hg
  have hG := p.Gpos hκ.le h
  have hT := h.T0
  have hc := p.cross hg
  have hBd : p.tH+p.w2 = p.B := rfl
  have hm : 1 + p.m = (p.n+1)/2 := by unfold m; ring
  have hr := p.hr
  set y := -(p.a*p.G T d)/p.DD T d with hy
  have hyD : y*p.DD T d = -(p.a*p.G T d) := by rw [hy]; field_simp
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0] at hyD; have := mul_pos p.apos hG; linarith
  set ν := 1 + y^2*p.U - 2*p.a*y*(1+p.m) with hν
  have hνD : ν*p.DD T d^2 = p.DD T d^2 + (p.a*p.G T d)^2*p.U
      + 2*p.a*(p.a*p.G T d)*p.DD T d*(1+p.m) := by
    rw [hν]; linear_combination (p.U*(y*p.DD T d - p.a*p.G T d) - 2*p.a*(1+p.m)*p.DD T d)*hyD
  have hmain : γ*(p.r+2*γ)*y^2 = 2*κ*ν := by
    have : p.DD T d^2*(γ*(p.r+2*γ)*y^2 - 2*κ*ν) = 0 := by
      unfold Psi at hΨ
      linear_combination hΨ - 2*κ*hνD + γ*(p.r+2*γ)*(y*p.DD T d - p.a*p.G T d)*hyD
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hD); linarith
  have hrg : 0 < p.r+2*γ := by linarith
  have hνpos : 0 < ν := by
    have h1 : 0 < γ*(p.r+2*γ)*y^2 := by positivity
    rw [hmain] at h1
    exact (mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < 2*κ)).mp h1
  set s := ν/(p.r+2*γ) with hs
  have hspos : 0 < s := div_pos hνpos hrg
  have hks : γ/s*s = γ := by field_simp
  have hκy : γ/s*y^2/2 = κ := by
    have : s*(p.r+2*γ) = ν := by rw [hs]; field_simp
    have h2 : γ*y^2 = 2*κ*s := by
      have : (p.r+2*γ)*(γ*y^2 - 2*κ*s) = 0 := by linear_combination hmain - 2*κ*this
      have := (mul_eq_zero.mp this).resolve_left hrg.ne'; linarith
    field_simp; linarith
  refine ⟨y, γ/s, s, div_pos hγ hspos, by rw [hks]; exact hγ, ?_⟩
  -- the three Riccati equations
  have hC2 : 2*p.C = p.ω + ((p.W11*p.tH+p.W12*p.w2)*p.tH+(p.W12*p.tH+p.W22*p.w2)*p.w2) := by
    rw [← p.θ1W, ← p.θ2W, p.τW]; unfold C; ring
  have hrβ : p.r+2*p.β = 2*p.C := by unfold β C ω; ring
  obtain ⟨r1, r2, r3⟩ := p.ricc h
  obtain ⟨q1, q2, q3⟩ := unsq hC2 r1 r2 r3
  -- the two linear equations
  have hp : (p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ) + (p.m*p.SS T d - p.ω*p.w2*p.P - κ*p.E - T*γ)
      = p.DD T d := by unfold DD; linear_combination p.SS T d*hm - p.ω*p.P*hBd
  have hq : (p.e T d*p.n0+p.ω*p.B*p.tH)+(p.e T d*p.n0*p.n+p.ω*p.B*p.w2) = p.G T d := by
    unfold G; linear_combination p.ω*p.B*hBd
  have m1 : y*(p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ) = -(p.a*(p.e T d*p.n0+p.ω*p.B*p.tH)) := by
    have : p.G T d*(y*(p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ)
        + p.a*(p.e T d*p.n0+p.ω*p.B*p.tH)) = 0 := by
      linear_combination y*hc + (p.e T d*p.n0+p.ω*p.B*p.tH)*hyD
        + y*(p.e T d*p.n0+p.ω*p.B*p.tH)*hp - y*(p.SS T d - p.ω*p.tH*p.P + κ*p.E + T*γ)*hq
    have := (mul_eq_zero.mp this).resolve_left hG.ne'; linarith
  have m2 : y*(p.m*p.SS T d - p.ω*p.w2*p.P - κ*p.E - T*γ)
      = -(p.a*(p.e T d*p.n0*p.n+p.ω*p.B*p.w2)) := by
    linear_combination y*hp - m1 + hyD + p.a*hq
  have hh : p.r+p.β = p.C+p.r/2 := by unfold β C ω; ring
  have haB := p.aB
  have o1 : p.i11 + p.i12 = p.n0 := by have := p.n0eq; unfold i11 i12; linear_combination -this
  have o2 : p.i12 + p.i22 = p.n0*p.n := by have := p.n0eq; unfold i12 i22; linear_combination -p.n*this
  have hP : (p.W11+p.m*p.W12)*p.tH+(p.W12+p.m*p.W22)*p.w2 = p.P := by
    rw [← p.θP, p.θ1W, p.θ2W]; ring
  have hE : (p.W11+p.m*p.W12)-(p.W12+p.m*p.W22) = p.E := by
    rw [← p.Eq']; unfold W11 W12 W22; ring
  have hed : p.e T d = p.C*T-p.C^2-d := rfl
  have hSS : p.SS T d = p.C^2+d+p.r*T/2 := rfl
  have j1 := p.iW1; have j2 := p.iW2; have j3 := p.iW3; have j4 := p.iW4
  have x1 : T*p.nnv κ T d = p.e T d*p.i11+p.ω*p.tH^2-κ - T*p.tH^2 := by unfold nnv; field_simp
  have x2 : T*p.nxv κ T d = p.e T d*p.i12+p.ω*p.tH*p.w2+κ - T*(p.tH*p.w2) := by unfold nxv; field_simp
  have x3 : T*p.xxv κ T d = p.e T d*p.i22+p.ω*p.w2^2-κ - T*p.w2^2 := by unfold xxv; field_simp
  constructor
  · rw [hrβ, hκy, p.θ1W, p.θ2W]; exact q1
  · rw [hrβ, hκy, p.θ1W, p.θ2W]; exact q2
  · rw [hrβ, hκy, p.θ1W, p.θ2W]; exact q3
  · rw [hks, p.θP, hh]
    apply mul_left_cancel₀ hT.ne'
    linear_combination (y*(p.W11+p.m*p.W12)-p.a)*x1 + (y*(p.W12+p.m*p.W22)-p.a)*x2 - m1
      + y*p.e T d*(j1 + p.m*j2) - p.a*p.e T d*o1 + y*(p.ω-T)*p.tH*hP - y*κ*hE
      - p.a*(p.ω-T)*p.tH*hBd + T*p.tH*haB + y*hed + y*hSS
  · rw [hks, p.θP, hh]
    apply mul_left_cancel₀ hT.ne'
    linear_combination (y*(p.W11+p.m*p.W12)-p.a)*x2 + (y*(p.W12+p.m*p.W22)-p.a)*x3 - m2
      + y*p.e T d*(j3 + p.m*j4) - p.a*p.e T d*o2 + y*(p.ω-T)*p.w2*hP + y*κ*hE
      - p.a*(p.ω-T)*p.w2*hBd + T*p.w2*haB + y*p.m*hed + y*p.m*hSS
  · rw [hks]
    have : s*(p.r+2*γ) = ν := by rw [hs]; field_simp
    rw [this, hν]; rfl
end Par
end KOW

/-! ## Part 5: if, reduced form -/
namespace KOW
namespace Par
variable (p : Par)

lemma detK_form (κ : ℝ) : p.detK κ = p.C^2*((p.ω-p.τ)/2)^2
    + κ*(((p.ω-p.τ)/2)^2*(1+p.q)+p.ω*(p.tH-p.tL)^2) := by
  have hdK := p.detK_eq κ
  have hdW : p.q*(1+p.a^2*(p.n+1)) = p.dW := rfl
  rw [hdW] at hdK
  have hCd : p.C = (p.ω+p.τ)/2 := rfl
  have : p.detK κ = p.C^2*(2*p.C^2 - p.ω*p.τ + κ*(1+p.q)) - p.C^4 - p.ω*κ*p.B^2*p.dW := by
    unfold trK at hdK; linarith
  rw [this, hCd]; linear_combination (p.ω*κ)*p.lag

noncomputable def dK (κ : ℝ) : ℝ := √(p.detK κ)
noncomputable def TK (κ : ℝ) : ℝ := √(p.trK κ + 2*p.dK κ)

lemma td {κ : ℝ} (hκ : 0 ≤ κ) : p.TD κ (p.TK κ) (p.dK κ) := by
  have hl : 0 < (p.ω-p.τ)/2 := by linarith [p.ωτ]
  have hC := p.Cpos; have hq := p.qpos; have hω := lt_trans p.τpos p.ωτ
  have hd : 0 < p.detK κ := by rw [p.detK_form]; positivity
  have ht : 0 < p.trK κ := by
    unfold trK; have := p.Csq; have : 0 ≤ κ*(1+p.q) := by positivity
    nlinarith
  have hd' : 0 < p.dK κ := Real.sqrt_pos.mpr hd
  have h2 : 0 < p.trK κ + 2*p.dK κ := by linarith
  exact ⟨Real.sqrt_pos.mpr h2, hd', Real.sq_sqrt h2.le, Real.sq_sqrt hd.le⟩

lemma dK_cont : Continuous p.dK := by
  unfold dK detK k11 k12 k21 k22; fun_prop
lemma TK_cont : Continuous p.TK := by
  have := p.dK_cont; unfold TK trK; fun_prop

noncomputable def gam (κ : ℝ) : ℝ := p.num κ (p.TK κ) (p.dK κ)/(p.TK κ*p.G (p.TK κ) (p.dK κ))

lemma TG_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < p.TK κ*p.G (p.TK κ) (p.dK κ) :=
  mul_pos (p.td hκ).T0 (p.Gpos hκ (p.td hκ))
lemma gam_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    p.TK κ*p.G (p.TK κ) (p.dK κ)*p.gam κ = p.num κ (p.TK κ) (p.dK κ) := by
  unfold gam; exact mul_div_cancel₀ _ (p.TG_pos hκ).ne'
lemma num_cont : Continuous (fun κ => p.num κ (p.TK κ) (p.dK κ)) := by
  have := p.dK_cont; have := p.TK_cont; unfold num SS G e; fun_prop
lemma G_cont : Continuous (fun κ => p.G (p.TK κ) (p.dK κ)) := by
  have := p.dK_cont; have := p.TK_cont; unfold G e; fun_prop
lemma DD_cont : Continuous (fun κ => p.DD (p.TK κ) (p.dK κ)) := by
  have := p.dK_cont; have := p.TK_cont; unfold DD SS; fun_prop
lemma gam_cont : ContinuousOn p.gam (Set.Ici 0) := by
  unfold gam
  exact p.num_cont.continuousOn.div (p.TK_cont.mul p.G_cont).continuousOn
    (fun κ hκ => (p.TG_pos hκ).ne')
noncomputable def Ps (κ : ℝ) : ℝ := p.Psi (p.gam κ) κ (p.TK κ) (p.dK κ)
lemma Ps_cont : ContinuousOn p.Ps (Set.Ici 0) := by
  have h1 := p.gam_cont; have h2 := p.G_cont.continuousOn (s := Set.Ici 0)
  have h3 := p.DD_cont.continuousOn (s := Set.Ici 0)
  unfold Ps Psi
  refine ContinuousOn.sub ?_ ?_
  · exact (h1.mul (continuousOn_const.add (continuousOn_const.mul h1))).mul
      ((continuousOn_const.mul h2).pow 2)
  · exact (continuousOn_const.mul continuousOn_id).mul
      (((h3.pow 2).add (((continuousOn_const.mul h2).pow 2).mul continuousOn_const)).add
        (((continuousOn_const.mul (continuousOn_const.mul h2)).mul h3).mul continuousOn_const))

lemma gam_zero (hΔ : 0 < p.Δ) : 0 < p.gam 0 := by
  have h := p.td le_rfl
  have he : p.e (p.TK 0) (p.dK 0) = 0 := by
    have h1 := p.e_eq h
    have hs : 0 < p.C^2+p.C*p.TK 0+p.dK 0 := by
      have := h.T0; have := h.d0; have := p.Cpos; positivity
    have : p.e (p.TK 0) (p.dK 0)*(p.C^2+p.C*p.TK 0+p.dK 0) = 0 := by rw [h1]; ring
    exact (mul_eq_zero.mp this).resolve_right hs.ne'
  unfold gam
  apply div_pos _ (p.TG_pos le_rfl)
  unfold num; rw [he]
  have hω := lt_trans p.τpos p.ωτ; have hB := p.Bpos
  have hS : 0 < p.SS (p.TK 0) (p.dK 0) := by
    have := h.T0; have := h.d0; have := p.Cpos; have := p.hr; unfold SS; positivity
  have : 0 < p.SS (p.TK 0) (p.dK 0)*(p.ω*p.B*p.Δ) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
lemma num_neg (hΔ : 0 < p.Δ) : ∃ κ, 0 < κ ∧ p.num κ (p.TK κ) (p.dK κ) < 0 := by
  have hC := p.Cpos; have hω := lt_trans p.τpos p.ωτ; have hB := p.Bpos; have hP := p.Ppos
  have hr := p.hr; have hn0 := p.n0pos; have hn := p.npos; have hH := p.hH; have hL := p.hL
  have hE := p.Epos; have hq := p.qpos
  obtain ⟨A1, hA1⟩ : ∃ A, A = (p.C+p.r/2)*(p.ω*p.B*p.Δ)+p.ω*p.P*p.C*p.n0*(p.n*p.tH) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, A = p.E*(p.ω*p.B^2) := ⟨_, rfl⟩
  have a1 : 0 < A1 := by rw [hA1]; positivity
  have a2 : 0 < A2 := by rw [hA2]; positivity
  have hα : 0 < 2*p.C^2-p.ω*p.τ := by have := p.Csq; nlinarith
  set x := 2*p.C+(1+p.q)*(A1/A2)+1+(2*p.C^2-p.ω*p.τ) with hx
  have hρ : 0 < A1/A2 := div_pos a1 a2
  have hx1 : 1 ≤ x := by have : 0 < (1+p.q)*(A1/A2) := by positivity
                         linarith
  have hκ : 0 < x*(A1/A2) := by positivity
  refine ⟨x*(A1/A2), hκ, ?_⟩
  set κ := x*(A1/A2) with hκd
  have h := p.td hκ.le
  set T := p.TK κ
  set d := p.dK κ
  have hT := h.T0; have hd := h.d0
  have he := p.e_nonneg hκ.le h
  have hed : p.e T d = p.C*T-p.C^2-d := rfl
  have hSd : p.SS T d = p.C^2+d+p.r*T/2 := rfl
  have heC : p.e T d ≤ p.C*T := by rw [hed]; nlinarith
  by_contra hneg; rw [not_lt] at hneg
  have hkA : κ*A2 = x*A1 := by rw [hκd]; field_simp
  have b1 : p.SS T d*(p.ω*p.B*p.Δ) ≤ (p.C+p.r/2)*T*(p.ω*p.B*p.Δ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hSd]; linarith
  have b2 : p.ω*p.P*p.e T d*p.n0*(p.n*(p.tH-p.tL)) ≤ p.ω*p.P*(p.C*T)*p.n0*(p.n*p.tH) := by
    have c1 : p.ω*p.P*p.e T d*p.n0*(p.n*(p.tH-p.tL)) ≤ p.ω*p.P*p.e T d*p.n0*(p.n*p.tH) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have c2 : p.ω*p.P*p.e T d*p.n0*(p.n*p.tH) ≤ p.ω*p.P*(p.C*T)*p.n0*(p.n*p.tH) := by gcongr
    linarith
  have hS0 : 0 < p.SS T d := by rw [hSd]; positivity
  have b3 : 0 ≤ p.SS T d*(p.e T d*p.n0*(p.n+1)/2) := by positivity
  have b4 : 0 ≤ κ*p.E*(p.e T d*p.n0*(p.n+1)) := by positivity
  have hfin : κ*A2 ≤ T*A1 := by
    unfold num G at hneg; rw [hA1, hA2]; linarith
  rw [hkA] at hfin
  have hxT : x ≤ T := le_of_mul_le_mul_right hfin a1
  have t2 := h.T2; unfold trK at t2
  have c0 : T^2-2*p.C*T ≤ (2*p.C^2-p.ω*p.τ)+κ*(1+p.q) := by nlinarith
  have c1 : x*(x-2*p.C) ≤ T*(T-2*p.C) := by
    have : 0 ≤ x-2*p.C := by rw [hx]; have : 0 < (1+p.q)*(A1/A2) := by positivity
                             linarith
    exact mul_le_mul hxT (by linarith) this hT.le
  have c2 : x*(x-2*p.C) = κ*(1+p.q) + x + x*(2*p.C^2-p.ω*p.τ) := by rw [hκd]; rw [hx]; ring
  have c3 : (2*p.C^2-p.ω*p.τ) ≤ x*(2*p.C^2-p.ω*p.τ) := le_mul_of_one_le_left hα.le hx1
  nlinarith

lemma nu_pos (z D : ℝ) (hD : D ≠ 0) :
    0 < D^2 + z^2*p.U + 2*p.a*z*D*(1+p.m) := by
  have hn0 := p.n0pos; have hq := p.qpos
  have e : D^2 + z^2*p.U + 2*p.a*z*D*(1+p.m) = p.n0*D^2 + (z+p.a*p.n0*D)^2
      + p.q*(z*p.m+p.a*p.n*p.n0*D)^2 + p.a^2*(z*(1+p.m)+p.a*p.n0*(1+p.n)*D)^2 := by
    have h1 := p.n0eq; have h2 := p.qn
    unfold U W11 W12 W22
    linear_combination (-D^2 - 2*p.a*z*D*(1+p.m) - D^2*p.a^2*p.n0*(1+p.n))*h1
      - (2*z*p.m*p.a*p.n0*D + p.a^2*p.n*p.n0^2*D^2)*h2
  rw [e]
  have : 0 < p.n0*D^2 := by positivity
  positivity

theorem root (hΔ : 0 < p.Δ) : ∃ κ, 0 < κ ∧ 0 < p.gam κ ∧ p.Ps κ = 0 := by
  obtain ⟨κ2, hκ2, hneg⟩ := p.num_neg hΔ
  have g0 := p.gam_zero hΔ
  have g2 : p.gam κ2 < 0 := div_neg_of_neg_of_pos hneg (p.TG_pos hκ2.le)
  have sub : ∀ {b : ℝ}, Set.Icc 0 b ⊆ Set.Ici (0:ℝ) := fun hx => hx.1
  -- first zero of gam
  let Z := Set.Icc 0 κ2 ∩ p.gam ⁻¹' {0}
  have hZc : IsCompact Z := by
    have : IsClosed Z := (p.gam_cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact isCompact_Icc.of_isClosed_subset this Set.inter_subset_left
  have hZn : Z.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hκ2.le (p.gam_cont.mono sub) ⟨g2.le, g0.le⟩
    exact ⟨z, hz, hz0⟩
  obtain ⟨κs, ⟨hs, hs0⟩, hmin⟩ := hZc.exists_isLeast hZn
  have hs0' : p.gam κs = 0 := hs0
  have hspos : 0 < κs := by
    rcases hs.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hs0'; linarith
  have hgpos : ∀ x, 0 ≤ x → x < κs → 0 < p.gam x := by
    intro x hx0 hx
    by_contra hc; rw [not_lt] at hc
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx0 (p.gam_cont.mono sub) ⟨hc, g0.le⟩
    have := hmin ⟨⟨hz.1, by linarith [hz.2, hs.2]⟩, hz0⟩
    linarith [hz.2]
  have P0 : 0 < p.Ps 0 := by
    unfold Ps Psi
    have := p.apos; have := p.Gpos le_rfl (p.td le_rfl); have := p.hr
    have : 0 < p.gam 0*(p.r+2*p.gam 0)*(p.a*p.G (p.TK 0) (p.dK 0))^2 := by positivity
    linarith
  have Pneg : p.Ps κs < 0 := by
    have h := p.td hs.1
    have hD := p.DDne hs.1 h (γ := p.gam κs) hs0'.ge (p.gam_eq hs.1)
    have := p.nu_pos (p.a*p.G (p.TK κs) (p.dK κs)) _ hD
    unfold Ps Psi; rw [hs0']
    have := mul_pos hspos this
    linarith
  obtain ⟨κ, hκ, hκ0⟩ := intermediate_value_Icc' hs.1 (p.Ps_cont.mono sub) ⟨Pneg.le, P0.le⟩
  have hk0 : 0 < κ := by
    rcases hκ.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hκ0; linarith
  have hks : κ < κs := by
    rcases hκ.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hκ0; linarith
  exact ⟨κ, hk0, hgpos κ hk0.le hks, hκ0⟩

theorem exists_sol (hΔ : 0 < p.Δ) : ∃ nn nx xx y k s : ℝ, p.Sol nn nx xx y k s ∧ 0 < k ∧ 0 < k*s ∧
    ∀ x z : ℝ, nn*x^2+2*nx*x*z+xx*z^2 ≤ 0 := by
  obtain ⟨κ, hκ, hγ, hP⟩ := p.root hΔ
  obtain ⟨y, k, s, hk, hks, hS⟩ := p.build hκ (p.td hκ.le) hγ (p.gam_eq hκ.le) hP
  exact ⟨_, _, _, y, k, s, hS, hk, hks, p.nsd hκ.le (p.td hκ.le)⟩
end Par
end KOW

/-! ## Part 6: the market and the equations as printed -/
namespace KOW

structure Market where
  N : ℕ
  r : ℝ
  A : ℝ
  αD : ℝ
  σD : ℝ
  αG : ℝ
  σG : ℝ
  τH : ℝ
  τL : ℝ
  Ω : ℝ
  τ0 : ℝ
  τ : ℝ
  hN : 3 ≤ N
  hr : 0 < r
  hA : 0 < A
  hαD : 0 < αD
  hσD : 0 < σD
  hαG : 0 < αG
  hσG : 0 < σG
  hτH : 0 < τH
  hτL : 0 < τL
  hΩ : 0 < Ω
  /-- (24) -/
  eq24 : τ0 = Ω*σG^2/σD^2
  /-- (25), first part -/
  eq25a : τ = τ0 + τH + (N-1)*τL
  /-- (25), second part -/
  eq25b : Ω⁻¹ = 2*αG + τ

namespace Market
variable (M : Market)

/-- (29) -/
noncomputable def ahat : ℝ := √M.τ0/(√M.τH + (M.N-1)*√M.τL)
/-- (A56) -/
noncomputable def a1 : ℝ := -M.αG - M.τ + √M.τH*(√M.τH + M.ahat*√M.τ0)
noncomputable def a2 : ℝ := -M.αG - M.τ + (M.N-1)*√M.τL*(√M.τL + M.ahat*√M.τ0)
noncomputable def a3 : ℝ := (√M.τH + M.ahat*√M.τ0)*(M.N-1)*√M.τL
noncomputable def a4 : ℝ := (√M.τL + M.ahat*√M.τ0)*√M.τH

/-- The six equations (A57)-(A62) in the unknowns γP, ψSS, ψSn, ψnn, ψnx, ψxx. -/
structure Eqs (γP ψSS ψSn ψnn ψnx ψxx : ℝ) : Prop where
  A57 : 0 = -(1/2)*M.r*ψSS - γP*(M.N-1)/(M.r*M.A)*ψSS^2 + M.r^2*M.A^2*M.σD^2/(2*(M.r+M.αD)^2)
      + 1/2*(1+M.ahat^2)*ψSn^2 + 1/2*(1/(M.N-1)+M.ahat^2)*((M.N-2)^2/4)*ψSn^2
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(M.N/2)*ψSn + M.ahat^2*((M.N-2)/2)*ψSn^2
  A58 : 0 = -M.r*ψSn - γP*(M.N-1)/(M.r*M.A)*ψSS*ψSn
      - M.r*M.A/(M.r+M.αD)*M.σG*√M.Ω*√M.τH + M.a1*ψSn
      + (M.N-2)/2*M.a4*ψSn + (1+M.ahat^2)*ψnn*ψSn + (M.N-2)/2*(1/(M.N-1)+M.ahat^2)*ψnx*ψSn
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(ψnn+ψnx) + M.ahat^2*ψnx*ψSn
      + (M.N-2)/2*M.ahat^2*ψnn*ψSn
  A59 : 0 = -M.r*((M.N-2)/2)*ψSn + γP*(M.N-1)/(M.r*M.A)*ψSS*ψSn
      - M.r*M.A/(M.r+M.αD)*M.σG*√M.Ω*(M.N-1)*√M.τL
      + (M.a3+(M.N-2)/2*M.a2)*ψSn + (1+M.ahat^2)*ψSn*ψnx
      + (M.N-2)/2*(1/(M.N-1)+M.ahat^2)*ψxx*ψSn
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(ψxx+ψnx) + M.ahat^2*ψxx*ψSn
      + (M.N-2)/2*M.ahat^2*ψnx*ψSn
  A60 : 0 = -(M.r/2)*ψnn - γP*(M.N-1)/(4*M.r*M.A)*ψSn^2 + M.a1*ψnn + M.a4*ψnx
      + 1/2*(1+M.ahat^2)*ψnn^2 + 1/2*(1/(M.N-1)+M.ahat^2)*ψnx^2 + M.ahat^2*ψnn*ψnx
  A61 : 0 = -(M.r/2)*ψxx - γP*(M.N-1)/(4*M.r*M.A)*ψSn^2 + M.a2*ψxx + M.a3*ψnx
      + (1+M.ahat^2)/2*ψnx^2 + 1/2*(1/(M.N-1)+M.ahat^2)*ψxx^2 + M.ahat^2*ψxx*ψnx
  A62 : 0 = -M.r*ψnx + γP*(M.N-1)/(2*M.r*M.A)*ψSn^2 + M.a3*ψnn + M.a4*ψxx + (M.a1+M.a2)*ψnx
      + (1+M.ahat^2)*ψnn*ψnx + (1/(M.N-1)+M.ahat^2)*ψxx*ψnx + M.ahat^2*(ψnn*ψxx+ψnx^2)

/-- (A48) with (A53): the speed of trade. -/
noncomputable def γS (γP ψSS : ℝ) : ℝ := (M.N-1)*γP/(M.r*M.A)*ψSS
/-- (38) -/
noncomputable def ΔH : ℝ := √M.τH/√M.τL - 2 - 2/(M.N-2)

lemma N3 : (3:ℝ) ≤ M.N := by exact_mod_cast M.hN
lemma τ0pos : 0 < M.τ0 := by rw [M.eq24]; have := M.hΩ; have := M.hσG; have := M.hσD; positivity

noncomputable def par : Par where
  n := M.N-1
  tH := √M.τH
  tL := √M.τL
  t0 := √M.τ0
  r := M.r
  g := M.αG
  hn := by linarith [M.N3]
  hH := Real.sqrt_pos.mpr M.hτH
  hL := Real.sqrt_pos.mpr M.hτL
  h0 := Real.sqrt_pos.mpr M.τ0pos
  hr := M.hr
  hg := M.hαG

lemma par_τ : M.par.τ = M.τ := by
  unfold Par.τ par
  simp only [Real.sq_sqrt M.τ0pos.le, Real.sq_sqrt M.hτH.le, Real.sq_sqrt M.hτL.le]
  exact M.eq25a.symm
lemma par_a : M.par.a = M.ahat := rfl

/-- scale `λ = r A σ_D/(r+α_D)` -/
noncomputable def lam : ℝ := M.r*M.A/(M.r+M.αD)*M.σD
lemma lampos : 0 < M.lam := by
  have := M.hr; have := M.hA; have := M.hαD; have := M.hσD; unfold lam; positivity
lemma sG : M.σG*√M.Ω = √M.τ0*M.σD := by
  have h1 : M.τ0 = (√M.Ω*M.σG/M.σD)^2 := by
    rw [M.eq24, div_pow, mul_pow, Real.sq_sqrt M.hΩ.le]
  have h2 : 0 ≤ √M.Ω*M.σG/M.σD := by have := M.hσG; have := M.hσD; positivity
  have := M.hσD
  rw [h1, Real.sqrt_sq h2]; field_simp

theorem eqs_iff (y k s ψnn ψnx ψxx : ℝ) :
    M.Eqs (k*(M.r*M.A)/((M.N-1)*M.lam^2)) (s*M.lam^2) (y*M.lam) ψnn ψnx ψxx
      ↔ M.par.Sol ψnn ψnx ψxx y k s := by
  have hr := M.hr; have hA := M.hA; have hD := M.hαD; have hl := M.lampos
  have hn : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have hrD : 0 < M.r+M.αD := by linarith
  have hc : M.r*M.A/(M.r+M.αD)*M.σD = M.lam := rfl
  have hsG := M.sG
  have hc2 : M.r^2*M.A^2*M.σD^2/(2*(M.r+M.αD)^2) = M.lam^2/2 := by unfold lam; field_simp
  have k1 : k*(M.r*M.A)/((M.N-1)*M.lam^2)*(M.N-1)/(M.r*M.A) = k/M.lam^2 := by field_simp
  have k2 : k*(M.r*M.A)/((M.N-1)*M.lam^2)*(M.N-1)/(4*M.r*M.A) = k/M.lam^2/4 := by field_simp
  have k3 : k*(M.r*M.A)/((M.N-1)*M.lam^2)*(M.N-1)/(2*M.r*M.A) = k/M.lam^2/2 := by field_simp
  obtain ⟨K, hK⟩ : ∃ K, K = k/M.lam^2 := ⟨_, rfl⟩
  have hKk : k = K*M.lam^2 := by rw [hK]; field_simp
  have eτ := M.par_τ
  have er : M.par.r = M.r := rfl
  have eg : M.par.g = M.αG := rfl
  have eH : M.par.tH = √M.τH := rfl
  have eL : M.par.tL = √M.τL := rfl
  have e0 : M.par.t0 = √M.τ0 := rfl
  have en : M.par.n = M.N-1 := rfl
  have ea := M.par_a
  have hl0 := hl.ne'
  have F57 : -(1/2)*M.r*(s*M.lam^2) - K*(s*M.lam^2)^2 + M.lam^2/2
      + 1/2*(1+M.ahat^2)*(y*M.lam)^2 + 1/2*(1/(M.N-1)+M.ahat^2)*((M.N-2)^2/4)*(y*M.lam)^2
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(M.N/2)*(y*M.lam) + M.ahat^2*((M.N-2)/2)*(y*M.lam)^2
      = M.lam^2/2*(1 + y^2*(M.par.W11+2*M.par.m*M.par.W12+M.par.m^2*M.par.W22)
        - 2*M.par.a*y*(1+M.par.m) - s*(M.par.r+2*(k*s))) := by
    unfold Par.W11 Par.W12 Par.W22 Par.m Par.q; rw [er, ea, en, hKk]
    linear_combination (-M.ahat*(M.N/2)*(y*M.lam))*hc
  have F58 : -M.r*(y*M.lam) - K*(s*M.lam^2)*(y*M.lam)
      - M.r*M.A/(M.r+M.αD)*M.σG*√M.Ω*√M.τH + M.a1*(y*M.lam)
      + (M.N-2)/2*M.a4*(y*M.lam) + (1+M.ahat^2)*ψnn*(y*M.lam)
      + (M.N-2)/2*(1/(M.N-1)+M.ahat^2)*ψnx*(y*M.lam)
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(ψnn+ψnx) + M.ahat^2*ψnx*(y*M.lam)
      + (M.N-2)/2*M.ahat^2*ψnn*(y*M.lam)
      = M.lam*(y*(-(M.par.r+M.par.β) + M.par.tH*(M.par.θ1+M.par.m*M.par.θ2)
        + ψnn*(M.par.W11+M.par.m*M.par.W12) + ψnx*(M.par.W12+M.par.m*M.par.W22))
      - k*s*y - (M.par.t0*M.par.tH + M.par.a*(ψnn+ψnx))) := by
    unfold a1 a4 Par.W11 Par.W12 Par.W22 Par.m Par.q Par.θ1 Par.θ2 Par.β
    rw [er, ea, en, eτ, eg, eH, eL, e0, hKk]
    linear_combination (-M.r*M.A/(M.r+M.αD)*√M.τH)*hsG - (√M.τ0*√M.τH + M.ahat*(ψnn+ψnx))*hc
  have F59 : -M.r*((M.N-2)/2)*(y*M.lam) + K*(s*M.lam^2)*(y*M.lam)
      - M.r*M.A/(M.r+M.αD)*M.σG*√M.Ω*(M.N-1)*√M.τL
      + (M.a3+(M.N-2)/2*M.a2)*(y*M.lam) + (1+M.ahat^2)*(y*M.lam)*ψnx
      + (M.N-2)/2*(1/(M.N-1)+M.ahat^2)*ψxx*(y*M.lam)
      - M.r*M.A/(M.r+M.αD)*M.ahat*M.σD*(ψxx+ψnx) + M.ahat^2*ψxx*(y*M.lam)
      + (M.N-2)/2*M.ahat^2*ψnx*(y*M.lam)
      = M.lam*(y*(-(M.par.r+M.par.β)*M.par.m + M.par.w2*(M.par.θ1+M.par.m*M.par.θ2)
        + ψnx*(M.par.W11+M.par.m*M.par.W12) + ψxx*(M.par.W12+M.par.m*M.par.W22))
      + k*s*y - (M.par.t0*M.par.w2 + M.par.a*(ψnx+ψxx))) := by
    unfold a2 a3 Par.W11 Par.W12 Par.W22 Par.m Par.q Par.θ1 Par.θ2 Par.β Par.w2
    rw [er, ea, en, eτ, eg, eH, eL, e0, hKk]
    linear_combination (-M.r*M.A/(M.r+M.αD)*(M.N-1)*√M.τL)*hsG
      - (√M.τ0*((M.N-1)*√M.τL) + M.ahat*(ψnx+ψxx))*hc
  have F60 : -(M.r/2)*ψnn - K/4*(y*M.lam)^2 + M.a1*ψnn + M.a4*ψnx
      + 1/2*(1+M.ahat^2)*ψnn^2 + 1/2*(1/(M.N-1)+M.ahat^2)*ψnx^2 + M.ahat^2*ψnn*ψnx
      = 1/2*(-(M.par.r+2*M.par.β)*ψnn + 2*(ψnn*M.par.θ1+ψnx*M.par.θ2)*M.par.tH
      + (ψnn^2*M.par.W11+2*ψnn*ψnx*M.par.W12+ψnx^2*M.par.W22) - k*y^2/2) := by
    unfold a1 a4 Par.W11 Par.W12 Par.W22 Par.q Par.θ1 Par.θ2 Par.β
    rw [er, ea, en, eτ, eg, eH, eL, e0, hKk]; ring
  have F61 : -(M.r/2)*ψxx - K/4*(y*M.lam)^2 + M.a2*ψxx + M.a3*ψnx
      + (1+M.ahat^2)/2*ψnx^2 + 1/2*(1/(M.N-1)+M.ahat^2)*ψxx^2 + M.ahat^2*ψxx*ψnx
      = 1/2*(-(M.par.r+2*M.par.β)*ψxx + 2*(ψnx*M.par.θ1+ψxx*M.par.θ2)*M.par.w2
      + (ψnx^2*M.par.W11+2*ψnx*ψxx*M.par.W12+ψxx^2*M.par.W22) - k*y^2/2) := by
    unfold a2 a3 Par.W11 Par.W12 Par.W22 Par.q Par.θ1 Par.θ2 Par.β Par.w2
    rw [er, ea, en, eτ, eg, eL, e0, eH, hKk]; ring
  have F62 : -M.r*ψnx + K/2*(y*M.lam)^2 + M.a3*ψnn + M.a4*ψxx + (M.a1+M.a2)*ψnx
      + (1+M.ahat^2)*ψnn*ψnx + (1/(M.N-1)+M.ahat^2)*ψxx*ψnx + M.ahat^2*(ψnn*ψxx+ψnx^2)
      = -(M.par.r+2*M.par.β)*ψnx + (ψnn*M.par.θ1+ψnx*M.par.θ2)*M.par.w2
      + M.par.tH*(M.par.θ1*ψnx+M.par.θ2*ψxx)
      + (ψnn*ψnx*M.par.W11+(ψnn*ψxx+ψnx^2)*M.par.W12+ψnx*ψxx*M.par.W22) + k*y^2/2 := by
    unfold a1 a2 a3 a4 Par.W11 Par.W12 Par.W22 Par.q Par.θ1 Par.θ2 Par.β Par.w2
    rw [er, ea, en, eτ, eg, eH, eL, e0, hKk]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [k1, ← hK, hc2, F57] at h1
    rw [k1, ← hK, F58] at h2
    rw [k1, ← hK, F59] at h3
    rw [k2, ← hK, F60] at h4
    rw [k2, ← hK, F61] at h5
    rw [k3, ← hK, F62] at h6
    have g1 := (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
    have g2 := (mul_eq_zero.mp h2.symm).resolve_left hl0
    have g3 := (mul_eq_zero.mp h3.symm).resolve_left hl0
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k1, ← hK, hc2, F57, h6]; ring
    · rw [k1, ← hK, F58, h4]; ring
    · rw [k1, ← hK, F59, h5]; ring
    · rw [k2, ← hK, F60, h1]; ring
    · rw [k2, ← hK, F61, h3]; ring
    · rw [k3, ← hK, F62, h2]; ring

lemma ΔH_iff : 0 < M.ΔH ↔ 0 < M.par.Δ := by
  have h3 := M.N3
  have hL : 0 < √M.τL := Real.sqrt_pos.mpr M.hτL
  have h2 : (0:ℝ) < M.N-2 := by linarith
  have e : M.par.Δ = (M.N-2)/2*√M.τL*M.ΔH := by
    change ((M.N-1-1:ℝ)/2)*√M.τH - (M.N-1)*√M.τL = _
    unfold ΔH; field_simp; ring
  rw [e]; exact (mul_pos_iff_of_pos_left (by positivity)).symm

/-- **Existence condition.** The system (A57)-(A62) has a solution with γP > 0, γS > 0 and a negative
semidefinite information block `[[ψnn, ψnx], [ψnx, ψxx]]` if and only if ΔH > 0. -/
theorem existence_condition :
    (∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, M.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧ 0 < M.γS γP ψSS ∧
      ∀ x z : ℝ, ψnn*x^2 + 2*ψnx*x*z + ψxx*z^2 ≤ 0) ↔ 0 < M.ΔH := by
  have hr := M.hr; have hA := M.hA; have hl := M.lampos
  have hn : (0:ℝ) < M.N-1 := by linarith [M.N3]
  rw [M.ΔH_iff]
  constructor
  · rintro ⟨γP, ψSS, ψSn, ψnn, ψnx, ψxx, hE, hP, hS, hQ⟩
    have e1 : γP*(M.N-1)*M.lam^2/(M.r*M.A)*(M.r*M.A)/((M.N-1)*M.lam^2) = γP := by field_simp
    have e2 : ψSS/M.lam^2*M.lam^2 = ψSS := by field_simp
    have e3 : ψSn/M.lam*M.lam = ψSn := by field_simp
    have hE' := (M.eqs_iff (ψSn/M.lam) (γP*(M.N-1)*M.lam^2/(M.r*M.A)) (ψSS/M.lam^2) ψnn ψnx ψxx).mp
      (by rw [e1, e2, e3]; exact hE)
    refine M.par.only_if hE' (by positivity) ?_ hQ
    have : γP*(M.N-1)*M.lam^2/(M.r*M.A)*(ψSS/M.lam^2) = M.γS γP ψSS := by unfold γS; field_simp
    rw [this]; exact hS
  · intro h
    obtain ⟨nn, nx, xx, y, k, s, hS, hk, hks, hQ⟩ := M.par.exists_sol h
    refine ⟨_, _, _, nn, nx, xx, (M.eqs_iff y k s nn nx xx).mpr hS, by positivity, ?_, hQ⟩
    have : M.γS (k*(M.r*M.A)/((M.N-1)*M.lam^2)) (s*M.lam^2) = k*s := by unfold γS; field_simp
    rw [this]; exact hks
end Market
end KOW

namespace KOW
namespace Market
/-- For every choice of the exogenous parameters there is exactly the market the paper describes: the
derived constants Ω, τ0, τ of (24) and (25) exist. So `Market` leaves no parameter value out. -/
theorem exists_market (N : ℕ) (r A αD σD αG σG τH τL : ℝ) (hN : 3 ≤ N) (hr : 0 < r) (hA : 0 < A)
    (hαD : 0 < αD) (hσD : 0 < σD) (hαG : 0 < αG) (hσG : 0 < σG) (hτH : 0 < τH) (hτL : 0 < τL) :
    ∃ M : Market, M.N = N ∧ M.r = r ∧ M.A = A ∧ M.αD = αD ∧ M.σD = σD ∧ M.αG = αG ∧ M.σG = σG ∧
      M.τH = τH ∧ M.τL = τL := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨q, hq⟩ : ∃ q, q = 2*αG + τH + ((N:ℝ)-1)*τL := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = σG^2/σD^2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    have : 0 < ((N:ℝ)-1)*τL := mul_pos (by linarith) hτL
    rw [hq]; linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hR := Real.sq_sqrt (show 0 ≤ q^2+4*z by positivity)
  set R := √(q^2+4*z) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hd : 0 < q+R := by linarith
  have hinv : (2/(q+R))⁻¹ = q + 2/(q+R)*z := by
    rw [inv_div]; field_simp; linear_combination hR
  exact ⟨{ N := N, r := r, A := A, αD := αD, σD := σD, αG := αG, σG := σG, τH := τH, τL := τL,
           Ω := 2/(q+R), τ0 := 2/(q+R)*σG^2/σD^2,
           τ := 2/(q+R)*σG^2/σD^2 + τH + ((N:ℝ)-1)*τL,
           hN := hN, hr := hr, hA := hA, hαD := hαD, hσD := hσD, hαG := hαG, hσG := hσG,
           hτH := hτH, hτL := hτL, hΩ := by positivity, eq24 := rfl, eq25a := rfl,
           eq25b := by rw [hinv, hz, hq]; ring },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Market
end KOW

namespace KOW
namespace Market
variable (M : Market)

/-- In the direction of the signals alone, a value `-exp(q₀ + b₁x + b₂z + ½ h'Qh)` that is at least some
negative constant at every `h = (x,z)` has `Q` negative semidefinite. -/
theorem nsd_of_never_trade {q₀ b₁ b₂ nn nx xx c : ℝ}
    (h : ∀ x z : ℝ, -Real.exp c ≤ -Real.exp (q₀ + b₁*x + b₂*z + (nn*x^2 + 2*nx*x*z + xx*z^2)/2)) :
    ∀ x z : ℝ, nn*x^2 + 2*nx*x*z + xx*z^2 ≤ 0 := by
  have H : ∀ x z : ℝ, q₀ + b₁*x + b₂*z + (nn*x^2 + 2*nx*x*z + xx*z^2)/2 ≤ c := fun x z =>
    Real.exp_le_exp.mp (neg_le_neg_iff.mp (h x z))
  intro x z
  by_contra hp
  rw [not_le] at hp
  set p := nn*x^2 + 2*nx*x*z + xx*z^2 with hpdef
  -- average over `t h` and `-t h`: `q₀ + t² p/2 ≤ c` for all `t`
  have A : ∀ t : ℝ, q₀ + t^2*p/2 ≤ c := fun t => by
    have h1 := H (t*x) (t*z)
    have h2 := H (-t*x) (-t*z)
    rw [hpdef]; nlinarith
  have hpos : 0 ≤ 2*(|c - q₀| + 1)/p := by positivity
  have := A (√(2*(|c - q₀| + 1)/p))
  rw [Real.sq_sqrt hpos] at this
  have e : 2*(|c - q₀| + 1)/p*p/2 = |c - q₀| + 1 := by field_simp
  rw [e] at this
  linarith [le_abs_self (c - q₀)]

/-- The same condition, said through the choice of never trading: at zero inventory the value of the
candidate equilibrium is at no signals worse than some constant (the value of never trading, which does
not depend on the signals). -/
def NoRegretOfTrading (ψnn ψnx ψxx : ℝ) : Prop :=
  ∃ q₀ c : ℝ, ∀ x z : ℝ, -Real.exp c ≤ -Real.exp (q₀ + (ψnn*x^2 + 2*ψnx*x*z + ψxx*z^2)/2)

lemma noRegret_iff (ψnn ψnx ψxx : ℝ) :
    NoRegretOfTrading ψnn ψnx ψxx ↔ ∀ x z : ℝ, ψnn*x^2 + 2*ψnx*x*z + ψxx*z^2 ≤ 0 := by
  constructor
  · rintro ⟨q₀, c, h⟩
    exact nsd_of_never_trade (q₀ := q₀) (b₁ := 0) (b₂ := 0) (c := c) (by simpa using h)
  · intro h
    refine ⟨0, 0, fun x z => neg_le_neg (Real.exp_le_exp.mpr ?_)⟩
    linarith [h x z]

theorem existence_condition' :
    (∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, M.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧ 0 < M.γS γP ψSS ∧
      NoRegretOfTrading ψnn ψnx ψxx) ↔ 0 < M.ΔH := by
  simp only [noRegret_iff]; exact M.existence_condition

/-- A market with three traders and equal precisions, `ΔH = -3`. -/
noncomputable def ex : Market where
  N := 3
  r := 1
  A := 1
  αD := 1
  σD := 1
  αG := 9/8
  σG := 5/2
  τH := 1
  τL := 1
  Ω := 4/25
  τ0 := 1
  τ := 4
  hN := le_rfl
  hr := by norm_num
  hA := by norm_num
  hαD := by norm_num
  hσD := by norm_num
  hαG := by norm_num
  hσG := by norm_num
  hτH := by norm_num
  hτL := by norm_num
  hΩ := by norm_num
  eq24 := by norm_num
  eq25a := by norm_num
  eq25b := by norm_num

/-- **The two sign conditions alone do not suffice.** Here `ΔH < 0`, yet the six equations have a
solution with γP > 0 and γS > 0. Its information block is not negative semidefinite, so the trader
would do better never to trade. -/
theorem signs_alone_do_not_suffice :
    ex.ΔH < 0 ∧ ∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, ex.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧
      0 < ex.γS γP ψSS ∧ ¬ NoRegretOfTrading ψnn ψnx ψxx := by
  have hΩ : √(4/25:ℝ) = 2/5 := by
    rw [show (4/25:ℝ) = (2/5)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hah : ex.ahat = 1/3 := by simp only [ahat, ex, Real.sqrt_one]; norm_num
  refine ⟨by simp only [ΔH, ex, Real.sqrt_one]; norm_num, ?_⟩
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 1/2 < S ∧ S^2 = 1847289/52288 :=
    ⟨√(1847289/52288), Real.lt_sqrt_of_sq_lt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  refine ⟨580601/52288, 13072/580601*(S-1/2), -8/17, 2/3*(45/8+S), -(2/3*(45/8+S)), 2/3*(45/8+S),
    ?_, by norm_num, ?_, ?_⟩
  · constructor <;> simp only [a1, a2, a3, a4, hah] <;> simp only [ex, Real.sqrt_one, hΩ] <;>
      norm_num <;> nlinarith [hS]
  · simp only [γS, ex]; norm_num; linarith
  · rw [noRegret_iff]; intro h; have := h 1 0; nlinarith
end Market
end KOW

/-! ## Part 7: two lemmas behind the step from a solution to an equilibrium (`VERIFICATION`)
`growth` is Lemma 1 there, `form_case` the special case in Section 5. The step itself is on paper. -/
namespace KOW

/-- Routh-Hurwitz for a real cubic. -/
lemma hurwitz3 {a2 a1 a0 : ℝ} (h2 : 0 < a2) (h1 : 0 < a1) (h0 : 0 < a0) (h : a0 < a2*a1)
    {ν : ℂ} (hν : ν^3 + a2*ν^2 + a1*ν + a0 = 0) : ν.re < 0 := by
  obtain ⟨x, y⟩ := ν
  have hr := congrArg Complex.re hν
  have hi := congrArg Complex.im hν
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hi
  show x < 0
  by_contra hx
  rw [not_lt] at hx
  have hy : y*(3*x^2 - y^2 + 2*a2*x + a1) = 0 := by linear_combination hi
  rcases mul_eq_zero.mp hy with h3 | h3
  · subst h3
    have : 0 < x^3 + a2*x^2 + a1*x + a0 := by positivity
    linarith [show x^3 + a2*x^2 + a1*x + a0 = 0 by linear_combination hr]
  · have e : 8*x^3 + 8*a2*x^2 + (2*a2^2+2*a1)*x + (a2*a1 - a0) = 0 := by
      linear_combination -hr + (3*x + a2)*h3
    have : 0 ≤ 8*x^3 + 8*a2*x^2 + (2*a2^2+2*a1)*x := by positivity
    linarith

namespace Par
variable (p : Par)

/-- Drift matrix of (S*, Ĥₙ, Ĥ₋ₙ) after the change of measure of `VERIFICATION`, Lemma 1. `l` is the
scale of the unknowns. -/
noncomputable def drift (nn nx xx y k s l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(k*s), -(k*s*y/(2*s*l)), k*s*y/(2*s*l);
     l*(y*(p.W11+p.m*p.W12) - p.a),
       p.W11*(p.tH^2+nn)+p.W12*(p.tH*p.w2+nx) - p.β, p.W11*(p.tH*p.w2+nx)+p.W12*(p.w2^2+xx);
     l*(y*(p.W12+p.m*p.W22) - p.a),
       p.W12*(p.tH^2+nn)+p.W22*(p.tH*p.w2+nx), p.W12*(p.tH*p.w2+nx)+p.W22*(p.w2^2+xx) - p.β]

set_option maxHeartbeats 1600000 in
/-- **Growth.** At a solution with γ > 0 and Q ≤ 0 every eigenvalue of the drift matrix has real part
below r/2. -/
theorem growth {nn nx xx y k s l : ℝ} (h : p.Sol nn nx xx y k s) (hk : 0 < k) (hγ : 0 < k*s)
    (hl : 0 < l) (hQ : ∀ x y : ℝ, nn*x^2+2*nx*x*y+xx*y^2 ≤ 0) {μ : ℂ}
    (hμ : ((p.drift nn nx xx y k s l).map Complex.ofReal).charpoly.IsRoot μ) : μ.re < p.r/2 := by
  obtain ⟨hT, hd⟩ := p.pos_of_nsd hQ
  have hs : 0 < s := (pos_iff_pos_of_mul_pos hγ).mp hk
  have hC2 : 2*p.C = p.ω + ((p.W11*p.tH+p.W12*p.w2)*p.tH+(p.W12*p.tH+p.W22*p.w2)*p.w2) := by
    rw [← p.θ1W, ← p.θ2W, p.τW]; unfold C; ring
  have hrβ : p.r+2*p.β = 2*p.C := by unfold β C ω; ring
  have hCβ : p.C = p.β + p.r/2 := by linarith
  have R11 := h.R11; have R12 := h.R12; have R22 := h.R22
  rw [hrβ, p.θ1W, p.θ2W] at R11 R12 R22
  obtain ⟨Z1, Z2, Z3, Z4⟩ := sqZ hC2 R11 R12 R22
  have L1 := h.L1; have L2 := h.L2
  rw [p.θP] at L1 L2
  have hv1 : p.W11 - p.W12 = 1 := by unfold W11 W12; ring
  have hv2 : p.W12 - p.W22 = -p.q := by unfold W12 W22; ring
  have hqn := p.qn
  have hE := p.Eq'
  have hEp := p.Epos
  have haB := p.aB
  have hBd : p.tH + p.w2 = p.B := rfl
  set X11 := p.tH^2+nn with hX11
  set X12 := p.tH*p.w2+nx with hX12
  set X22 := p.w2^2+xx with hX22
  set z11 := p.C-(X11*p.W11+X12*p.W12) with h11
  set z12 := -(X11*p.W12+X12*p.W22) with h12
  set z21 := -(X12*p.W11+X22*p.W12) with h21
  set z22 := p.C-(X12*p.W12+X22*p.W22) with h22
  set T := z11+z22 with hTd
  set d := z11*z22-z12*z21 with hdd
  set κ := k*y^2/2 with hκd
  have hκ0 : 0 ≤ κ := by rw [hκd]; positivity
  have hh : p.r+p.β = p.C+p.r/2 := by unfold β C ω; ring
  have M1 : y*(z11+p.m*z12+p.r/2+k*s) = -(p.a*(X11+X12)) := by
    rw [h11, h12, hX11, hX12]; rw [← p.θP, p.θ1W, p.θ2W, hh] at L1
    linear_combination -L1 + p.tH*haB + p.a*p.tH*hBd
  have M2 : y*(z21+p.m*z22+p.m*(p.r/2)-k*s) = -(p.a*(X12+X22)) := by
    rw [h21, h22, hX22, hX12]; rw [← p.θP, p.θ1W, p.θ2W, hh] at L2
    linear_combination -L2 + p.w2*haB + p.a*p.w2*hBd
  -- v'Σπ
  have key : (y*(p.W11+p.m*p.W12)-p.a)*(z11-z12) + (y*(p.W12+p.m*p.W22)-p.a)*(z21-z22)
      = -(y*p.E*(p.r/2+2*(k*s))) := by
    have e2 : (1+p.q) = 2*p.E := by unfold E; linear_combination (-(1:ℝ))*hqn*1 
    have e3 : (y*(p.W11+p.m*p.W12)-p.a)*(z11-z12) + (y*(p.W12+p.m*p.W22)-p.a)*(z21-z22)
        = (p.W11-p.W12)*(y*(z11+p.m*z12) + p.a*(X11+X12))
          + (p.W12-p.W22)*(y*(z21+p.m*z22) + p.a*(X12+X22)) := by
      rw [h11, h12, h21, h22]; ring
    rw [e3, hv1, hv2]
    linear_combination M1 - p.q*M2 - y*(p.r/2)*hE - y*(k*s)*e2
  have hT2 : T^2 = p.trK κ + 2*d := by
    rw [← p.trK_eq]; unfold k11 k22
    rw [hv1, ← p.θ1W] at Z1; rw [hv2, ← p.θ2W] at Z4
    unfold w2 at Z4
    rw [hTd, hdd]; linear_combination Z1 + Z4
  have hTκ : 2*(κ*p.E) < T^2 := by
    have hc := p.Csq; have hc2 := p.Cpos
    have e2 : (1+p.q) = 2*p.E := by unfold E; linear_combination (-(1:ℝ))*hqn*1
    rw [hT2]; unfold trK; rw [e2]; linarith [sq_pos_of_pos hc2, mul_assoc κ 2 p.E, mul_left_comm κ 2 p.E]
  -- the characteristic polynomial
  have hroot := hμ
  have hm : p.drift nn nx xx y k s l = !![-(k*s), -(k*s*y/(2*s*l)), k*s*y/(2*s*l);
      l*(y*(p.W11+p.m*p.W12)-p.a), p.r/2 - z11, -z21;
      l*(y*(p.W12+p.m*p.W22)-p.a), -z12, p.r/2 - z22] := by
    have c11 : p.W11*X11+p.W12*X12 - p.β = p.r/2 - z11 := by rw [h11, hCβ]; ring
    have c12 : p.W11*X12+p.W12*X22 = -z21 := by rw [h21]; ring
    have c21 : p.W12*X11+p.W22*X12 = -z12 := by rw [h12]; ring
    have c22 : p.W12*X12+p.W22*X22 - p.β = p.r/2 - z22 := by rw [h22, hCβ]; ring
    unfold drift
    rw [← hX11, ← hX12, ← hX22, c11, c12, c21, c22]
  rw [hm] at hroot
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_three] at hroot
  have hg : 0 < k*s + p.r/2 := by linarith [p.hr]
  have hπ : (y*(p.W11+p.m*p.W12)-p.a) - (y*(p.W12+p.m*p.W22)-p.a) = y*p.E := by
    linear_combination y*hv1 + y*p.m*hv2 + y*hE
  set π1 := y*(p.W11+p.m*p.W12)-p.a with hp1
  set π2 := y*(p.W12+p.m*p.W22)-p.a with hp2
  have hη : k*s*y/(2*s*l)*l*(y*p.E) = κ*p.E := by rw [hκd]; field_simp
  generalize k*s*y/(2*s*l) = η at hroot hη
  have cubic : (μ - (p.r/2:ℝ))^3 + ((T+(k*s+p.r/2) : ℝ):ℂ)*(μ - (p.r/2:ℝ))^2
      + ((d+(k*s+p.r/2)*T+κ*p.E : ℝ):ℂ)*(μ - (p.r/2:ℝ))
      + (((k*s+p.r/2)*d+κ*p.E*(T+p.r/2+2*(k*s)) : ℝ):ℂ) = 0 := by
    have hπ' := congrArg Complex.ofReal hπ
    have key' := congrArg Complex.ofReal key
    have hη' := congrArg Complex.ofReal hη
    have hT' := congrArg Complex.ofReal hTd
    have hd' := congrArg Complex.ofReal hdd
    simp [Matrix.scalar_apply] at hroot
    push_cast at hπ' key' hη' hT' hd' ⊢
    rw [hT', hd']
    linear_combination hroot - η*l*(μ-p.r/2+z11+z22)*hπ' + η*l*key'
      - (μ - p.r/2 + z11+z22+p.r/2+2*(k*s))*hη'
  have fin := hurwitz3 (by linarith)
    (add_pos_of_pos_of_nonneg (add_pos hd (mul_pos hg hT)) (mul_nonneg hκ0 hEp.le))
    (add_pos_of_pos_of_nonneg (mul_pos hg hd)
      (mul_nonneg (mul_nonneg hκ0 hEp.le) (by linarith [p.hr]))) (by
    have hkE := mul_nonneg hκ0 hEp.le
    have a1 : κ*p.E*(k*s) ≤ T^2*(k*s) := mul_le_mul_of_nonneg_right (by linarith) hγ.le
    have a2 : 0 ≤ p.r/2*T^2 := by have := p.hr; positivity
    have a3 : 0 < T*d := mul_pos hT hd
    have a4 : 0 < (k*s+p.r/2)^2*T := by positivity
    have e : (T+(k*s+p.r/2))*(d+(k*s+p.r/2)*T+κ*p.E) - ((k*s+p.r/2)*d+κ*p.E*(T+p.r/2+2*(k*s)))
        = T*d + (k*s+p.r/2)^2*T + (T^2*(k*s) - κ*p.E*(k*s)) + p.r/2*T^2 := by ring
    linarith) cubic
  simpa using fin
end Par
end KOW

namespace KOW
namespace Par
variable (p : Par)

/-- `VERIFICATION`, Section 5, the case of dependence: with ϱ = (r+β)/γ and y = a n0 (2+ϱ), the second
derivative of the value exponent along `b` would be positive. -/
theorem form_case {G y : ℝ} (hG : 0 < G) (hy : y = p.a*p.n0*(2+(p.r+p.β)/G)) :
    0 < (p.r+p.β)*y*(y*(p.W11+2*p.m*p.W12+p.m^2*p.W22) - p.a*(p.n+1)/2) + G*p.E*y^2 - (y*p.P-p.t0)^2 := by
  have hn := p.hn; have hnp := p.npos; have ha := p.apos; have hn0 := p.n0pos; have hE := p.Epos
  have hq := p.qpos; have hqn := p.qn; have h1 := p.n0eq; have hτ := p.τpos; have haB := p.aB
  have hR : p.τ < p.r+p.β := by unfold β; linarith [p.hr, p.hg]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (p.r+p.β)/G := ⟨_, rfl⟩
  have hRG : p.r+p.β = G*ρ := by rw [hρ]; field_simp
  have hρ0 : 0 < ρ := by rw [hρ]; have : 0 < p.r+p.β := lt_trans hτ hR
                         positivity
  rw [← hρ] at hy
  obtain ⟨U, hU⟩ : ∃ U, U = p.W11+2*p.m*p.W12+p.m^2*p.W22 := ⟨_, rfl⟩
  have hU2 : U = (p.n+1)/2*(p.E+p.a^2*(p.n+1)/2) := by
    rw [hU]; unfold W11 W12 W22 m E; linear_combination -hqn
  rw [← hU, hRG]
  have hE2 : 2*p.E = 1+p.q := by unfold E; linear_combination hqn
  have hEN : p.E*(p.n+1) = p.E + (p.n+1)/2 := by
    unfold E; linear_combination ((p.n+1)/2 )*hqn
  have ht : p.t0 = p.a*p.B := haB.symm
  -- first two terms
  have f1 : G*ρ*y*(y*U - p.a*(p.n+1)/2) + G*p.E*y^2
      = G*p.a^2*p.n0^2*(2+ρ)*(ρ^2*U+2*p.E*ρ+2*p.E) := by
    have e : (p.n+1)/2 = p.n0*((p.n+1)/2*(1+p.a^2*(p.n+1))) := by linear_combination (-(p.n+1)/2)*h1
    have e2 : (p.n+1)/2*(1+p.a^2*(p.n+1)) = 2*U - p.E := by rw [hU2]; linear_combination -hEN
    rw [e2] at e
    rw [hy]; linear_combination (-(G*ρ*(p.a*p.n0*(2+ρ))*p.a))*e
  -- Cauchy-Schwarz with weights
  have cs : (y*p.P-p.t0)^2 ≤ p.τ*(p.a^2*(p.n0^2*(2+ρ)^2*U - p.n0*(2+ρ)*(p.n+1) + p.n0*(p.n+1))) := by
    have o1 : p.n0*(p.W11+p.n*p.W12) = 1 := by unfold W11 W12; linear_combination h1
    have o2 : p.n0*(p.W12+p.n*p.W22) = 1 := by unfold W12 W22; linear_combination h1 + p.n0*hqn
    have hP : p.P = (p.W11*p.tH+p.W12*p.w2) + p.m*(p.W12*p.tH+p.W22*p.w2) := by
      rw [← p.θP, p.θ1W, p.θ2W]
    have hBw : p.B = p.tH + p.w2 := rfl
    obtain ⟨c, hc⟩ : ∃ c, c = p.n0*(2+ρ) := ⟨_, rfl⟩
    have e1 : y*p.P - p.t0 = p.a*(c*p.P - p.B) := by rw [hy, ht, hc]; ring
    have hdW : 0 < p.W11*p.W22 - p.W12^2 := by
      have : p.W11*p.W22 - p.W12^2 = p.q + p.a^2 + p.a^2*p.q := by unfold W11 W12 W22; ring
      rw [this]; positivity
    have e2 : p.τ*(c^2*U - c*(p.n+1) + p.n0*(p.n+1)) - (c*p.P-p.B)^2
        = (p.W11*p.W22 - p.W12^2)*(p.tH*(c*p.m-p.n0*p.n) - p.w2*(c-p.n0))^2 := by
      have z1 : p.W11*(c-p.n0) + p.W12*(c*p.m-p.n0*p.n) = c*(p.W11+p.m*p.W12) - 1 := by
        linear_combination -o1
      have z2 : p.W12*(c-p.n0) + p.W22*(c*p.m-p.n0*p.n) = c*(p.W12+p.m*p.W22) - 1 := by
        linear_combination -o2
      have q1 : c*p.P - p.B = p.tH*(p.W11*(c-p.n0) + p.W12*(c*p.m-p.n0*p.n))
          + p.w2*(p.W12*(c-p.n0) + p.W22*(c*p.m-p.n0*p.n)) := by
        rw [z1, z2, hP, hBw]; ring
      have q2 : c^2*U - c*(p.n+1) + p.n0*(p.n+1)
          = (c-p.n0)*(p.W11*(c-p.n0) + p.W12*(c*p.m-p.n0*p.n))
          + (c*p.m-p.n0*p.n)*(p.W12*(c-p.n0) + p.W22*(c*p.m-p.n0*p.n)) := by
        have hm : p.m = (p.n-1)/2 := rfl
        have hmm : c*(1+p.m) = c*(p.n+1)/2 := by rw [hm]; ring
        rw [z1, z2, hU]
        linear_combination (-c)*o1*1 + (-c*p.m)*o2 - 2*hmm + c*o1 + c*p.m*o2 + c*o1 + c*p.m*o2 + 4*c*hm
      have hτ' : p.τ = p.tH*(p.W11*p.tH+p.W12*p.w2) + p.w2*(p.W12*p.tH+p.W22*p.w2) := by
        rw [← p.θ1W, ← p.θ2W]; linear_combination -p.τW
      rw [q1, q2, hτ']; ring
    have e3 : 0 ≤ (p.W11*p.W22 - p.W12^2)*(p.tH*(c*p.m-p.n0*p.n) - p.w2*(c-p.n0))^2 := by positivity
    rw [e1]
    have e4 : (c*p.P-p.B)^2 ≤ p.τ*(c^2*U - c*(p.n+1) + p.n0*(p.n+1)) := by linarith
    have e5 := mul_le_mul_of_nonneg_left e4 (sq_nonneg p.a)
    calc (p.a*(c*p.P-p.B))^2 = p.a^2*(c*p.P-p.B)^2 := by ring
      _ ≤ _ := e5
      _ = _ := by rw [hc]; ring
  rw [f1]
  obtain ⟨V, hV⟩ : ∃ V, V = p.n0^2*(2+ρ)^2*U - p.n0*(2+ρ)*(p.n+1) + p.n0*(p.n+1) := ⟨_, rfl⟩
  rw [← hV] at cs
  have hV0 : 0 ≤ V := by
    have h2 : 0 ≤ p.τ*(p.a^2*V) := (sq_nonneg _).trans cs
    have h3 := (mul_nonneg_iff_of_pos_left hτ).mp h2
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h3
  have cs2 : (y*p.P-p.t0)^2 ≤ G*ρ*(p.a^2*V) := by
    refine cs.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← hRG]; exact hR.le
  have hUn : p.n0*(2*U) = p.n0*p.E + (p.n+1)/2 := by
    have e2 : (p.n+1)/2*(1+p.a^2*(p.n+1)) = 2*U - p.E := by rw [hU2]; linear_combination -hEN
    linear_combination (-p.n0)*e2 + (p.n+1)/2*h1
  have fin : G*p.a^2*p.n0^2*(2+ρ)*(ρ^2*U+2*p.E*ρ+2*p.E) - G*ρ*(p.a^2*V)
      = G*p.a^2*p.n0*((p.n+1)*ρ^2/2 + (2+ρ)^2*p.n0*p.E) := by
    rw [hV]
    linear_combination (-(G*p.a^2*p.n0*ρ*(2+ρ)))*hUn
  have : 0 < G*p.a^2*p.n0*((p.n+1)*ρ^2/2 + (2+ρ)^2*p.n0*p.E) := by positivity
  linarith
end Par
end KOW


#print axioms KOW.Market.existence_condition
#print axioms KOW.Market.existence_condition'
#print axioms KOW.Market.signs_alone_do_not_suffice
#print axioms KOW.Market.exists_market
#print axioms KOW.Par.growth
#print axioms KOW.Par.form_case

/-! ## Part 8: the form of the value function (`VERIFICATION.tex`, Section 5) -/

/-!
The step on the signals (`VERIFICATION.tex`, Section 5): the Bellman equation leaves no value function
other than a quadratic form of the two signals plus a constant.

Letters: `p : KOW.Par` holds the constants of the market (`n = N-1` other traders). `W11, W12, W22` is the
covariance matrix `W` of the two signals `h = (h.1, h.2)`, `w = (tH, w2)`, `θ = W w = (θ1, θ2)`,
`β` the mean reversion, `u = (1, m)`, `v = (1, -1)`, `a = t0/(tH + w2)`. `l0, G, y` are the constants
of the value function (`l`, `γ` and `y` on paper).
-/
namespace KOW
namespace Par
variable (p : Par)

/-- partial derivative in the first signal -/
noncomputable def d1 (f : ℝ × ℝ → ℝ) (h : ℝ × ℝ) : ℝ := fderiv ℝ f h (1, 0)
/-- partial derivative in the second signal -/
noncomputable def d2 (f : ℝ × ℝ → ℝ) (h : ℝ × ℝ) : ℝ := fderiv ℝ f h (0, 1)

/-- the vector `b = l0 (y W u - a 1)` -/
noncomputable def bvec (l0 y : ℝ) : ℝ × ℝ :=
  (l0*(y*(p.W11+p.m*p.W12) - p.a), l0*(y*(p.W12+p.m*p.W22) - p.a))

/-- the vector `l = l0 (y ((r+β) u + G v) - (y P - t0) w)` -/
noncomputable def lvec (l0 G y : ℝ) : ℝ × ℝ :=
  (l0*(y*((p.r+p.β) + G) - (y*p.P-p.t0)*p.tH),
   l0*(y*((p.r+p.β)*p.m - G) - (y*p.P-p.t0)*p.w2))

/-- The statement: a `C³` function which is bounded above and solves both equations is a quadratic
form plus a constant. -/
def FormStatement : Prop :=
  ∀ (l0 G y : ℝ), 0 < l0 → 0 < G → y ≠ 0 →
  ∀ U : ℝ × ℝ → ℝ, ContDiff ℝ 3 U →
  -- (b1) `b · ∇U = l · h`
  (∀ h, (p.bvec l0 y).1 * d1 U h + (p.bvec l0 y).2 * d2 U h
      = (p.lvec l0 G y).1 * h.1 + (p.lvec l0 G y).2 * h.2) →
  -- (b2) the Bellman equation on the signals, with some quadratic form `k` and constant `k0`
  (∃ k11 k12 k22 k0 : ℝ, ∀ h, p.r * U h
      = 1/2 * (p.W11 * d1 U h ^ 2 + 2 * p.W12 * d1 U h * d2 U h + p.W22 * d2 U h ^ 2)
      + 1/2 * (p.W11 * d1 (d1 U) h + p.W12 * (d1 (d2 U) h + d2 (d1 U) h) + p.W22 * d2 (d2 U) h)
      + ((-p.β * h.1 + (h.1 * p.tH + h.2 * p.w2) * p.θ1) * d1 U h
        + (-p.β * h.2 + (h.1 * p.tH + h.2 * p.w2) * p.θ2) * d2 U h)
      + (k11 * h.1 ^ 2 + 2 * k12 * h.1 * h.2 + k22 * h.2 ^ 2) + k0) →
  -- (b3) bounded above
  BddAbove (Set.range U) →
  ∃ q11 q12 q22 c : ℝ, ∀ h : ℝ × ℝ,
    U h = 1/2 * (q11 * h.1 ^ 2 + 2 * q12 * h.1 * h.2 + q22 * h.2 ^ 2) + c

end Par
end KOW

namespace KOW
namespace Par
variable (p : Par)

lemma smooth_d1 {f : ℝ × ℝ → ℝ} {n m : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (d1 f) := (hf.fderiv_right h).clm_apply contDiff_const
lemma smooth_d2 {f : ℝ × ℝ → ℝ} {n m : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (d2 f) := (hf.fderiv_right h).clm_apply contDiff_const

/-- the two partial derivatives commute -/
lemma d_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ × ℝ) : d1 (d2 f) h = d2 (d1 f) h := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) h :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) h
  have key : ∀ v w : ℝ × ℝ, fderiv ℝ (fun x => fderiv ℝ f x v) h w = fderiv ℝ (fderiv ℝ f) h w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have sym : IsSymmSndFDerivAt ℝ f h := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun x => fderiv ℝ f x (0, 1)) h (1, 0)
      = fderiv ℝ (fun x => fderiv ℝ f x (1, 0)) h (0, 1)
  rw [key, key]
  exact sym _ _

/-- derivative along a line -/
lemma line {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (h v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (h + s • v))
      (v.1 * d1 f (h + t • v) + v.2 * d2 f (h + t • v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => h + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add h
  have h2 := (hf (h + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  have e : fderiv ℝ f (h + t • v) v = v.1 * d1 f (h + t • v) + v.2 * d2 f (h + t • v) := by
    have : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => arg 2; rw [this]
    rw [map_add, map_smul, map_smul]; rfl
  rwa [e] at h2

/-- if `v · ∇f` is linear along every ray, `f` is quadratic along it -/
lemma ray {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (v : ℝ × ℝ) (κ : ℝ)
    (hk : ∀ t : ℝ, v.1 * d1 f (t • v) + v.2 * d2 f (t • v) = t * κ) (t : ℝ) :
    f (t • v) = f 0 + t^2/2 * κ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (s • v) - s^2/2 * κ) 0 s := by
    intro s
    have h1 := line hf 0 v s
    simp only [zero_add] at h1
    rw [hk] at h1
    have h2 : HasDerivAt (fun s : ℝ => s^2/2 * κ) (s * κ) s := by
      have := ((hasDerivAt_pow 2 s).div_const 2).mul_const κ
      exact this.congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [zero_smul] at this
  linarith

set_option maxHeartbeats 1000000 in
theorem value_form : p.FormStatement := by
  intro l0 G y hl0 hG hy U hU h1 h2 h3
  obtain ⟨k11, k12, k22, k0, h2⟩ := h2
  obtain ⟨b1, hb1⟩ : ∃ x, x = (p.bvec l0 y).1 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ x, x = (p.bvec l0 y).2 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x, x = (p.lvec l0 G y).1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x, x = (p.lvec l0 G y).2 := ⟨_, rfl⟩
  rw [← hb1, ← hb2, ← he1, ← he2] at h1
  -- smoothness
  have s1 : ContDiff ℝ 2 (d1 U) := smooth_d1 hU (by norm_num)
  have s2 : ContDiff ℝ 2 (d2 U) := smooth_d2 hU (by norm_num)
  have s11 : ContDiff ℝ 1 (d1 (d1 U)) := smooth_d1 s1 (by norm_num)
  have s12 : ContDiff ℝ 1 (d1 (d2 U)) := smooth_d1 s2 (by norm_num)
  have s21 : ContDiff ℝ 1 (d2 (d1 U)) := smooth_d2 s1 (by norm_num)
  have s22 : ContDiff ℝ 1 (d2 (d2 U)) := smooth_d2 s2 (by norm_num)
  have D0 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have D1 : Differentiable ℝ (d1 U) := s1.differentiable (by norm_num)
  have D2 : Differentiable ℝ (d2 U) := s2.differentiable (by norm_num)
  have D11 : Differentiable ℝ (d1 (d1 U)) := s11.differentiable (by norm_num)
  have D12 : Differentiable ℝ (d1 (d2 U)) := s12.differentiable (by norm_num)
  have D21 : Differentiable ℝ (d2 (d1 U)) := s21.differentiable (by norm_num)
  have D22 : Differentiable ℝ (d2 (d2 U)) := s22.differentiable (by norm_num)
  have c12 : d1 (d2 U) = d2 (d1 U) := funext (d_comm (hU.of_le (by norm_num)))
  -- Hessian times `b` is `l`
  have lin : ∀ h v : ℝ × ℝ, HasDerivAt (fun s : ℝ => e1 * (h + s • v).1 + e2 * (h + s • v).2)
      (e1 * v.1 + e2 * v.2) 0 := by
    intro h v
    have a : HasDerivAt (fun s : ℝ => h.1 + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add h.1
    have b : HasDerivAt (fun s : ℝ => h.2 + s * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add h.2
    exact (a.const_mul e1).add (b.const_mul e2)
  have H : ∀ h v : ℝ × ℝ,
      b1 * (v.1 * d1 (d1 U) h + v.2 * d2 (d1 U) h) + b2 * (v.1 * d1 (d2 U) h + v.2 * d2 (d2 U) h)
        = e1 * v.1 + e2 * v.2 := by
    intro h v
    have a := line D1 h v 0
    have b := line D2 h v 0
    simp only [zero_smul, add_zero] at a b
    have c := (a.const_mul b1).add (b.const_mul b2)
    have e : (fun s : ℝ => b1 * d1 U (h + s • v) + b2 * d2 U (h + s • v))
        = fun s : ℝ => e1 * (h + s • v).1 + e2 * (h + s • v).2 := funext fun s => h1 _
    exact c.unique (by
      show HasDerivAt (fun s : ℝ => b1 * d1 U (h + s • v) + b2 * d2 U (h + s • v)) _ 0
      rw [e]; exact lin h v)
  have H1 : ∀ h, b1 * d1 (d1 U) h + b2 * d2 (d1 U) h = e1 := by
    intro h
    have := H h (1, 0)
    simp only [one_mul, zero_mul, add_zero, mul_one, mul_zero] at this
    rwa [c12] at this
  have H2 : ∀ h, b1 * d1 (d2 U) h + b2 * d2 (d2 U) h = e2 := by
    intro h
    have := H h (0, 1)
    simp only [one_mul, zero_mul, zero_add, mul_one, mul_zero] at this
    rwa [← c12] at this
  -- third derivatives along `b` vanish
  have cube : ∀ (f g : ℝ × ℝ → ℝ) (e : ℝ), Differentiable ℝ f → Differentiable ℝ g →
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → (∀ h, b1 * f h + b2 * g h = e) →
      ∀ h v : ℝ × ℝ, b1 * (v.1 * d1 f h + v.2 * d2 f h) + b2 * (v.1 * d1 g h + v.2 * d2 g h) = 0 := by
    intro f g e df dg _ _ hfg h v
    have a := line df h v 0
    have b := line dg h v 0
    simp only [zero_smul, add_zero] at a b
    have c := (a.const_mul b1).add (b.const_mul b2)
    have q : (fun s : ℝ => b1 * f (h + s • v) + b2 * g (h + s • v)) = fun _ => e :=
      funext fun s => hfg _
    exact c.unique (by
      show HasDerivAt (fun s : ℝ => b1 * f (h + s • v) + b2 * g (h + s • v)) 0 0
      rw [q]; exact hasDerivAt_const _ _)
  -- the third derivatives, with the order of differentiation exchanged
  have T : ∀ (j : ℝ × ℝ → ℝ), ContDiff ℝ 2 j → ∀ (e : ℝ),
      (∀ h, b1 * d1 j h + b2 * d2 j h = e) → ∀ h,
      (b1 * d1 (d1 j) h + b2 * d2 (d1 j) h = 0) ∧ (b1 * d1 (d2 j) h + b2 * d2 (d2 j) h = 0) := by
    intro j hj e he h
    have dj1 : Differentiable ℝ (d1 j) :=
      (smooth_d1 (m := 1) hj (by norm_num)).differentiable (by norm_num)
    have dj2 : Differentiable ℝ (d2 j) :=
      (smooth_d2 (m := 1) hj (by norm_num)).differentiable (by norm_num)
    have c : d1 (d2 j) h = d2 (d1 j) h := d_comm hj h
    have key : ∀ v : ℝ × ℝ,
        b1 * (v.1 * d1 (d1 j) h + v.2 * d2 (d1 j) h)
          + b2 * (v.1 * d1 (d2 j) h + v.2 * d2 (d2 j) h) = 0 := by
      intro v
      have a := line dj1 h v 0
      have b := line dj2 h v 0
      simp only [zero_smul, add_zero] at a b
      have c' := (a.const_mul b1).add (b.const_mul b2)
      have q : (fun s : ℝ => b1 * d1 j (h + s • v) + b2 * d2 j (h + s • v)) = fun _ => e :=
        funext fun s => he _
      exact c'.unique (by
        show HasDerivAt (fun s : ℝ => b1 * d1 j (h + s • v) + b2 * d2 j (h + s • v)) 0 0
        rw [q]; exact hasDerivAt_const _ _)
    have k1 := key (1, 0)
    have k2 := key (0, 1)
    simp only [one_mul, zero_mul, add_zero, zero_add] at k1 k2
    exact ⟨by rw [← c]; exact k1, by rw [c]; exact k2⟩
  have T1 := T (d1 U) s1 e1 H1
  have T2 := T (d2 U) s2 e2 (fun h => by rw [← c12] at *; exact H2 h)
  -- the equation differentiated along `b`
  obtain ⟨c1, hc1⟩ : ∃ x, x = p.W11*e1 + p.W12*e2 + (-p.β*b1 + (b1*p.tH + b2*p.w2)*p.θ1) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, x = p.W12*e1 + p.W22*e2 + (-p.β*b2 + (b1*p.tH + b2*p.w2)*p.θ2) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p.r*e1 - ((-p.β + p.tH*p.θ1)*e1 + p.tH*p.θ2*e2)
      - 2*(k11*b1 + k12*b2) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = p.r*e2 - (p.w2*p.θ1*e1 + (-p.β + p.w2*p.θ2)*e2)
      - 2*(k12*b1 + k22*b2) := ⟨_, rfl⟩
  have S : ∀ h : ℝ × ℝ, c1 * d1 U h + c2 * d2 U h = m1 * h.1 + m2 * h.2 := by
    intro h
    let v : ℝ × ℝ := (b1, b2)
    have along : ∀ f : ℝ × ℝ → ℝ, Differentiable ℝ f →
        HasDerivAt (fun s : ℝ => f (h + s • v)) (b1 * d1 f h + b2 * d2 f h) 0 := by
      intro f df
      have := line df h v 0
      simpa only [zero_smul, add_zero] using this
    have a0 := along U D0
    rw [h1 h] at a0
    have a1 := along _ D1
    rw [H1 h] at a1
    have a2 := along _ D2
    rw [H2 h] at a2
    have a11 := along _ D11
    rw [(T1 h).1] at a11
    have a12 := along _ D12
    rw [(T2 h).1] at a12
    have a21 := along _ D21
    rw [(T1 h).2] at a21
    have a22 := along _ D22
    rw [(T2 h).2] at a22
    have x : HasDerivAt (fun s : ℝ => (h + s • v).1) b1 0 := by
      have : HasDerivAt (fun s : ℝ => h.1 + s * b1) b1 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const b1).const_add h.1
      simpa [v] using this
    have z : HasDerivAt (fun s : ℝ => (h + s • v).2) b2 0 := by
      have : HasDerivAt (fun s : ℝ => h.2 + s * b2) b2 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const b2).const_add h.2
      simpa [v] using this
    have lhs := a0.const_mul p.r
    have quad := (((a1.pow 2).const_mul p.W11).add ((a1.const_mul (2*p.W12)).mul a2)).add
      ((a2.pow 2).const_mul p.W22)
    have tr := ((a11.const_mul p.W11).add ((a12.add a21).const_mul p.W12)).add (a22.const_mul p.W22)
    have s := (x.mul_const p.tH).add (z.mul_const p.w2)
    have dr := (((x.const_mul (-p.β)).add (s.mul_const p.θ1)).mul a1).add
      (((z.const_mul (-p.β)).add (s.mul_const p.θ2)).mul a2)
    have kq := (((x.pow 2).const_mul k11).add ((x.const_mul (2*k12)).mul z)).add
      ((z.pow 2).const_mul k22)
    have rhs := ((((quad.const_mul (1/2)).add (tr.const_mul (1/2))).add dr).add kq).add_const k0
    have q := congrArg (fun F : ℝ → ℝ => F) (funext fun s : ℝ => h2 (h + s • v))
    have rhs' := rhs.congr_of_eventuallyEq (f₁ := fun s : ℝ => p.r * U (h + s • v))
      (Filter.Eventually.of_forall fun s => by
        simpa only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] using h2 (h + s • v))
    have E := lhs.unique rhs'
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one] at E
    rw [hc1, hc2, hm1, hm2]
    linear_combination -E
  -- the two vectors
  have hb1' : b1 = l0*(y*(p.W11+p.m*p.W12) - p.a) := hb1
  have hb2' : b2 = l0*(y*(p.W12+p.m*p.W22) - p.a) := hb2
  have he1' : e1 = l0*(y*((p.r+p.β) + G) - (y*p.P-p.t0)*p.tH) := he1
  have he2' : e2 = l0*(y*((p.r+p.β)*p.m - G) - (y*p.P-p.t0)*p.w2) := he2
  have haB : p.a*(p.tH + p.w2) = p.t0 := p.aB
  have hP : p.P = p.θ1 + p.m*p.θ2 := p.θP.symm
  have t1 := p.θ1W
  have t2 := p.θ2W
  have o1 : p.n0*(p.W11+p.n*p.W12) = 1 := by unfold W11 W12; linear_combination p.n0eq
  have o2 : p.n0*(p.W12+p.n*p.W22) = 1 := by
    unfold W12 W22; linear_combination p.n0eq + p.n0*p.qn
  have hm : p.m = (p.n-1)/2 := rfl
  have wb : b1*p.tH + b2*p.w2 = l0*(y*p.P - p.t0) := by
    rw [hb1', hb2', hP]
    linear_combination (-(l0*y))*t1 - l0*y*p.m*t2 - l0*haB
  have hc1' : c1 = l0*(y*(p.r*(p.W11+p.m*p.W12) + G*(p.W11-p.W12)) + p.β*p.a) := by
    rw [hc1, wb, he1', he2', hb1']
    linear_combination (l0*(y*p.P-p.t0))*t1
  have hc2' : c2 = l0*(y*(p.r*(p.W12+p.m*p.W22) + G*(p.W12-p.W22)) + p.β*p.a) := by
    rw [hc2, wb, he1', he2', hb2']
    linear_combination (l0*(y*p.P-p.t0))*t2
  obtain ⟨Δ, hΔ⟩ : ∃ x, x = b1*c2 - b2*c1 := ⟨_, rfl⟩
  have det : Δ = l0^2*(p.W11*p.W22 - p.W12^2)*(y*(p.n+1)/2)*(p.a*p.n0*(p.r+p.β+2*G) - G*y) := by
    rw [hΔ, hc1', hc2', hb1', hb2']
    have key : ∀ X Z : ℝ, p.n0*(p.W11+p.n*p.W12) = X → p.n0*(p.W12+p.n*p.W22) = Z → X = 1 → Z = 1 →
      (l0*(y*(p.W11+p.m*p.W12) - p.a*X)) * (l0*(y*(p.r*(p.W12+p.m*p.W22) + G*(p.W12-p.W22)) + p.β*p.a*Z))
      - (l0*(y*(p.W12+p.m*p.W22) - p.a*Z)) * (l0*(y*(p.r*(p.W11+p.m*p.W12) + G*(p.W11-p.W12)) + p.β*p.a*X))
      = l0^2*(p.W11*p.W22 - p.W12^2)*(y*(p.n+1)/2)*(p.a*p.n0*(p.r+p.β+2*G) - G*y) := by
      intro X Z hX hZ _ _
      rw [← hX, ← hZ, hm]; ring
    have := key 1 1 o1 o2 rfl rfl
    simpa only [mul_one] using this
  have hdW : 0 < p.W11*p.W22 - p.W12^2 := by
    have : p.W11*p.W22 - p.W12^2 = p.q + p.a^2 + p.a^2*p.q := by unfold W11 W12 W22; ring
    rw [this]; have := p.qpos; have := p.apos; positivity
  by_cases h0 : Δ = 0
  · -- dependence: `U` would grow along `b`
    exfalso
    have hn1 : 0 < p.n + 1 := by linarith [p.npos]
    have fac : p.a*p.n0*(p.r+p.β+2*G) - G*y = 0 := by
      have hne : l0^2*(p.W11*p.W22 - p.W12^2)*(y*(p.n+1)/2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hl0.ne') hdW.ne')
          (div_ne_zero (mul_ne_zero hy hn1.ne') two_ne_zero)
      exact (mul_eq_zero.mp (det ▸ h0)).resolve_left hne
    have hy' : y = p.a*p.n0*(2+(p.r+p.β)/G) := by
      have : G*y = G*(p.a*p.n0*(2+(p.r+p.β)/G)) := by
        have e : G*(p.a*p.n0*(2+(p.r+p.β)/G)) = p.a*p.n0*(p.r+p.β+2*G) := by field_simp; ring
        rw [e]; linear_combination -fac
      exact mul_left_cancel₀ hG.ne' this
    have pos := p.form_case hG hy'
    have bl : e1*b1 + e2*b2
        = l0^2*((p.r+p.β)*y*(y*(p.W11+2*p.m*p.W12+p.m^2*p.W22) - p.a*(p.n+1)/2)
          + G*p.E*y^2 - (y*p.P-p.t0)^2) := by
      have hE : p.W11 - p.W12 + p.m*(p.W12 - p.W22) = p.E := by
        rw [← p.Eq']; unfold W11 W12 W22; ring
      have eb : e1*b1 + e2*b2 = l0*(y*((p.r+p.β)*(b1 + p.m*b2) + G*(b1-b2))
          - (y*p.P-p.t0)*(b1*p.tH + b2*p.w2)) := by rw [he1', he2']; ring
      rw [eb, wb, hb1', hb2', ← hE, hm]; ring
    have κpos : 0 < e1*b1 + e2*b2 := by rw [bl]; exact mul_pos (pow_pos hl0 2) pos
    have q : ∀ t : ℝ, U (t • (b1, b2)) = U 0 + t^2/2 * (e1*b1 + e2*b2) := by
      refine ray D0 (b1, b2) _ (fun t => ?_)
      rw [h1]; simp only [Prod.smul_mk, smul_eq_mul]; ring
    obtain ⟨M, hM⟩ := h3
    obtain ⟨κ, hκ⟩ : ∃ x, x = e1*b1 + e2*b2 := ⟨_, rfl⟩
    rw [← hκ] at κpos q
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2*(M - U 0)/κ < t :=
      ⟨max 1 (2*(M - U 0)/κ + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
    have le := hM (Set.mem_range_self (t • (b1, b2)))
    rw [q] at le
    rw [div_lt_iff₀ κpos] at ht2
    have htt : t ≤ t^2 := by
      have := mul_le_mul_of_nonneg_left ht1 (le_trans zero_le_one ht1)
      rwa [mul_one, ← pow_two] at this
    have : t * κ ≤ t^2 * κ := mul_le_mul_of_nonneg_right htt κpos.le
    linarith only [le, ht2, this]
  · -- independence: the gradient is linear
    have g1 : ∀ h : ℝ × ℝ, d1 U h = ((c2*e1 - b2*m1)/Δ)*h.1 + ((c2*e2 - b2*m2)/Δ)*h.2 := by
      intro h
      field_simp
      rw [hΔ]
      linear_combination c2 * h1 h - b2 * S h
    have g2 : ∀ h : ℝ × ℝ, d2 U h = ((b1*m1 - c1*e1)/Δ)*h.1 + ((b1*m2 - c1*e2)/Δ)*h.2 := by
      intro h
      field_simp
      rw [hΔ]
      linear_combination b1 * S h - c1 * h1 h
    obtain ⟨a11, ha11⟩ : ∃ x, x = (c2*e1 - b2*m1)/Δ := ⟨_, rfl⟩
    obtain ⟨a12, ha12⟩ : ∃ x, x = (c2*e2 - b2*m2)/Δ := ⟨_, rfl⟩
    obtain ⟨a21, ha21⟩ : ∃ x, x = (b1*m1 - c1*e1)/Δ := ⟨_, rfl⟩
    obtain ⟨a22, ha22⟩ : ∃ x, x = (b1*m2 - c1*e2)/Δ := ⟨_, rfl⟩
    rw [← ha11, ← ha12] at g1
    rw [← ha21, ← ha22] at g2
    refine ⟨a11, (a12+a21)/2, a22, U 0, fun h => ?_⟩
    have := ray D0 h (a11*h.1^2 + (a12+a21)*h.1*h.2 + a22*h.2^2) (fun t => by
      rw [g1, g2]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) 1
    rw [one_smul] at this
    rw [this]; ring

end Par
end KOW
#print axioms KOW.Par.value_form
