import Mathlib
/-!
# Why the price leans to too small a move: 0 < C_G < 1

A. S. Kyle, A. A. Obizhaeva, Y. Wang, "Smooth Trading with Overconfidence and Market Power",
Review of Economic Studies 85(1), 2018, 611-662. Section 4.3:

  "Since we always find CG < 1 in numerical calculations, we conjecture that 0 < CG < 1 in any
  equilibrium with trade."

`C_G` is the constant of their equation (A49), the weight of the average growth estimate in the price (35).
By their Theorem 3 an equilibrium with trade solves the six polynomial equations (A57)-(A62) with
γP > 0 and γS > 0.

**In this file:** `KOW.Market.price_dampening`: in every solution of the six equations, as printed, with
γP > 0, γS > 0 and a negative semidefinite information block Q, `0 < C_G < 1`.
`price_dampening'` says the same with Q <= 0 replaced by "never trading is not better at any signals".
`trade_and_dampening` adds that such solutions exist exactly when the trade condition (38) holds, so the statement is not empty.
`no_dampening_from_signs_alone`: without the condition on Q there is a solution with C_G = 1.

**On paper only, not in this file:** (i) the step from equilibrium to the six equations, which is their
Theorem 3; (ii) that never trading from now on is open to every trader and has, at zero inventory, a value
that does not depend on the signals.

Parts 1 to 6 are the file of the existence condition, with one change:
`τL = 0` is allowed, as in the paper (`τH > τL ≥ 0`), and the trade condition is `TradeCond`.
Part 7 is new. The statements to compare with the print are in Part 6 (the market and the equations) and at
the end of Part 7 (`ψM`, `CG`, the theorems).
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
  hL : 0 ≤ tL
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
    nlinarith [sq_nonneg p.tH, sq_nonneg p.tL, mul_nonneg hnp.le (sq_nonneg p.tL)]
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
  hτL : 0 ≤ τL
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
  hL := Real.sqrt_nonneg _
  h0 := Real.sqrt_pos.mpr M.τ0pos
  hr := M.hr
  hg := M.hαG

lemma par_τ : M.par.τ = M.τ := by
  unfold Par.τ par
  simp only [Real.sq_sqrt M.τ0pos.le, Real.sq_sqrt M.hτH.le, Real.sq_sqrt M.hτL]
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

/-- The trade condition (38) without division, so that it can be read at `τL = 0` as well (the paper allows
`τH > τL ≥ 0`): `√τH > (2 + 2/(N-2)) √τL`. -/
def TradeCond : Prop := (2 + 2/(M.N-2))*√M.τL < √M.τH

/-- For `τL > 0` it is exactly (38), `ΔH > 0`. -/
lemma tradeCond_iff_ΔH (hL : 0 < M.τL) : M.TradeCond ↔ 0 < M.ΔH := by
  have hL : 0 < √M.τL := Real.sqrt_pos.mpr hL
  unfold TradeCond ΔH
  rw [← lt_div_iff₀ hL]
  constructor <;> intro h <;> linarith

lemma Δ_iff : M.TradeCond ↔ 0 < M.par.Δ := by
  have h3 := M.N3
  have h2 : (0:ℝ) < M.N-2 := by linarith
  have e : M.par.Δ = (M.N-2)/2*(√M.τH - (2 + 2/(M.N-2))*√M.τL) := by
    change ((M.N-1-1:ℝ)/2)*√M.τH - (M.N-1)*√M.τL = _
    field_simp; ring
  rw [e, mul_pos_iff_of_pos_left (by positivity), sub_pos]; rfl

/-- **Existence condition.** The system (A57)-(A62) has a solution with γP > 0, γS > 0 and a negative
semidefinite information block `[[ψnn, ψnx], [ψnx, ψxx]]` if and only if the trade condition holds. -/
theorem existence_condition :
    (∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, M.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧ 0 < M.γS γP ψSS ∧
      ∀ x z : ℝ, ψnn*x^2 + 2*ψnx*x*z + ψxx*z^2 ≤ 0) ↔ M.TradeCond := by
  have hr := M.hr; have hA := M.hA; have hl := M.lampos
  have hn : (0:ℝ) < M.N-1 := by linarith [M.N3]
  rw [M.Δ_iff]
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
    (hαD : 0 < αD) (hσD : 0 < σD) (hαG : 0 < αG) (hσG : 0 < σG) (hτH : 0 < τH) (hτL : 0 ≤ τL) :
    ∃ M : Market, M.N = N ∧ M.r = r ∧ M.A = A ∧ M.αD = αD ∧ M.σD = σD ∧ M.αG = αG ∧ M.σG = σG ∧
      M.τH = τH ∧ M.τL = τL := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨q, hq⟩ : ∃ q, q = 2*αG + τH + ((N:ℝ)-1)*τL := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = σG^2/σD^2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    have : 0 ≤ ((N:ℝ)-1)*τL := mul_nonneg (by linarith) hτL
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
      NoRegretOfTrading ψnn ψnx ψxx) ↔ M.TradeCond := by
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


/-! ## Part 7: price dampening, 0 < C_G < 1 -/
namespace KOW
namespace Par
variable (p : Par)

/-- The two facts about trace and determinant: with `l = C - τ`, `d ≥ l D`, `T ≥ D + l` for `D = √(C²+jκ)`. -/
lemma TD_bounds {C l j h ω κ T d : ℝ} (hC : 0 < C) (hl : 0 < l) (hj : 0 < j) (hω : ω = C + l)
    (hκ : 0 ≤ κ) (hT : 0 < T) (hd : 0 < d)
    (hT2 : T^2 = C^2+l^2+κ*j+2*d) (hd2 : d^2 = C^2*l^2 + κ*(l^2*j+ω*h^2)) :
    j*ω*κ ≤ (C^2+C*T+d)*(T-ω) ∧ l*(j*ω*κ) ≤ (C^2+C*T+d)*(d-C*l) := by
  obtain ⟨D, hD0, hD2⟩ : ∃ D : ℝ, 0 ≤ D ∧ D^2 = C^2+j*κ :=
    ⟨√(C^2+j*κ), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hjκ : 0 ≤ j*κ := by positivity
  have hCD : C ≤ D := (sq_le_sq₀ hC.le hD0).mp (by rw [hD2]; linarith)
  have h1 : l*D ≤ d := by
    refine (sq_le_sq₀ (by positivity) hd.le).mp ?_
    have : 0 ≤ κ*(ω*h^2) := by positivity
    have e : (l*D)^2 = l^2*(C^2+j*κ) := by rw [mul_pow, hD2]
    rw [e, hd2]; nlinarith
  have h2 : D+l ≤ T := by
    refine (sq_le_sq₀ (by positivity) hT.le).mp ?_
    have e : (D+l)^2 = C^2+j*κ+2*(l*D)+l^2 := by rw [← hD2]; ring
    rw [e, hT2]; linarith
  have h3 : (C+D)*ω ≤ C^2+C*T+d := by
    have := mul_le_mul_of_nonneg_left h2 hC.le
    rw [hω]; nlinarith
  have h4 : 0 ≤ D-C := by linarith
  have h5 : 0 ≤ (C+D)*ω := by positivity
  constructor
  · calc j*ω*κ = (C+D)*ω*(D-C) := by linear_combination -ω*hD2
      _ ≤ (C^2+C*T+d)*(T-ω) := by
        apply mul_le_mul h3 (by rw [hω]; linarith) h4 (h5.trans h3)
  · calc l*(j*ω*κ) = (C+D)*ω*(l*(D-C)) := by linear_combination -l*ω*hD2
      _ ≤ (C^2+C*T+d)*(d-C*l) := by
        apply mul_le_mul h3 (by linarith) (by positivity) (h5.trans h3)

/-- numerator and denominator of the dampening factor -/
theorem damp_core (hΔ : 0 < p.Δ) {κ T d : ℝ} (hκ : 0 ≤ κ) (hT : 0 < T) (hd : 0 < d)
    (hT2 : T^2 = p.trK κ + 2*d) (hd2 : d^2 = p.detK κ) :
    (p.r+p.g)*(p.n+1)*((p.C*T-p.C^2-d)*p.n0*(p.n+1)+p.ω*p.B^2)
      < 2*p.B^2*((1+p.m)*(p.C^2+d+p.r*T/2) - p.ω*p.B*p.P) := by
  have hC := p.Cpos; have hτ := p.τpos; have hω := lt_trans p.τpos p.ωτ
  have hn0 := p.n0pos; have hnp := p.npos; have hB := p.Bpos; have hq := p.qpos
  have hr := p.hr; have hg := p.hg; have hL := p.hL; have hH := p.hH
  have hqn := p.qn; have hn1 := p.n0eq
  set e := p.C*T-p.C^2-d with he
  set l := p.r/2+p.g with hl
  have hl0 : 0 < l := by rw [hl]; positivity
  have hωl : p.ω = p.C+l := by rw [hl]; unfold C ω; ring
  have hτl : p.τ = p.C-l := by rw [hl]; unfold C ω; ring
  have hj : 0 < 1+p.q := by positivity
  have hprod : e*(p.C^2+p.C*T+d) = p.ω*κ*p.B^2*(p.q*(1+p.a^2*(p.n+1))) := by
    rw [← p.detK_eq κ, ← hd2, he]; linear_combination p.C^2*hT2
  have hs : 0 < p.C^2+p.C*T+d := by positivity
  -- det K written out
  have hBW : p.B^2*(p.q*(1+p.a^2*(p.n+1))) = (1+p.q)*p.τ - (p.tH-p.tL)^2 := by
    have haB := p.aB
    have : p.B^2*(p.q*(1+p.a^2*(p.n+1))) = p.q*p.B^2 + p.q*(p.n+1)*(p.a*p.B)^2 := by ring
    rw [this, haB]; unfold B τ
    linear_combination (p.t0^2 + 2*p.tH*p.tL + p.n*p.tL^2 - p.tL^2)*hqn
  have hd2' : d^2 = p.C^2*l^2 + κ*(l^2*(1+p.q)+p.ω*(p.tH-p.tL)^2) := by
    have h0 := p.detK_eq κ
    have : p.detK κ = p.C^2*p.trK κ - p.C^4 - p.ω*κ*(p.B^2*(p.q*(1+p.a^2*(p.n+1)))) := by
      linear_combination -h0
    rw [hd2, this, hBW]; unfold trK; rw [hωl, hτl]; ring
  have hT2' : T^2 = p.C^2+l^2+κ*(1+p.q)+2*d := by
    rw [hT2]; unfold trK; rw [hωl, hτl]; ring
  obtain ⟨b1, b2⟩ := TD_bounds hC hl0 hj hωl hκ hT hd hT2' hd2'
  -- the sum N τ - 2 P B
  have hPB : (p.n+1)*p.τ - 2*(p.P*p.B) = 2*(p.tH-p.tL)*p.Δ := by
    have haB := p.aB
    have : p.P*p.B = (p.tH+p.m*p.tL)*p.B + p.t0*(p.n+1)/2*(p.a*p.B) := by unfold P; ring
    rw [this, haB]; unfold τ B Δ m; ring
  have hh : 0 < p.tH-p.tL := by
    have := hΔ; unfold Δ m at this; have := p.hn; nlinarith
  have hpos : 0 < 2*p.ω*(p.tH-p.tL)*p.Δ := by positivity
  -- e n0 s = ω κ B² q
  have he0 : e*p.n0*(p.C^2+p.C*T+d) = p.ω*κ*p.B^2*p.q := by
    linear_combination p.n0*hprod + p.ω*κ*p.B^2*p.q*hn1
  -- multiply the claim by s
  have key : (p.C^2+p.C*T+d)*(2*p.B^2*((1+p.m)*(p.C^2+d+p.r*T/2) - p.ω*p.B*p.P)
        - (p.r+p.g)*(p.n+1)*(e*p.n0*(p.n+1)+p.ω*p.B^2))
      = p.B^2*((p.n+1)*((p.C^2+p.C*T+d)*(d-p.C*l) - l*((1+p.q)*p.ω*κ))
          + (p.n+1)*(p.r/2)*((p.C^2+p.C*T+d)*(T-p.ω) - (1+p.q)*p.ω*κ)
          + (p.C^2+p.C*T+d)*(2*p.ω*(p.tH-p.tL)*p.Δ)) := by
    have hm : 1+p.m = (p.n+1)/2 := by unfold m; ring
    have hrg : p.r+p.g = p.r/2+l := by rw [hl]; ring
    rw [hm, hrg]
    linear_combination -(p.r/2+l)*(p.n+1)^2*he0 + p.B^2*(p.C^2+p.C*T+d)*p.ω*hPB
      - (p.r/2+l)*(p.n+1)*p.B^2*p.ω*κ*hqn
      + (p.C^2+p.C*T+d)*p.B^2*(p.n+1)*(-p.C*hωl) - (p.C^2+p.C*T+d)*p.B^2*(p.n+1)*p.ω*hτl
  have hr0 : 0 < p.B^2*((p.n+1)*((p.C^2+p.C*T+d)*(d-p.C*l) - l*((1+p.q)*p.ω*κ))
          + (p.n+1)*(p.r/2)*((p.C^2+p.C*T+d)*(T-p.ω) - (1+p.q)*p.ω*κ)
          + (p.C^2+p.C*T+d)*(2*p.ω*(p.tH-p.tL)*p.Δ)) := by
    have x1 := sub_nonneg.mpr b1; have x2 := sub_nonneg.mpr b2
    have x3 : 0 < (p.C^2+p.C*T+d)*(2*p.ω*(p.tH-p.tL)*p.Δ) := mul_pos hs hpos
    have x4 : 0 ≤ (p.n+1)*((p.C^2+p.C*T+d)*(d-p.C*l) - l*((1+p.q)*p.ω*κ)) := mul_nonneg (by positivity) x2
    have x5 : 0 ≤ (p.n+1)*(p.r/2)*((p.C^2+p.C*T+d)*(T-p.ω) - (1+p.q)*p.ω*κ) := mul_nonneg (by positivity) x1
    exact mul_pos (by positivity) (by linarith)
  rw [← key] at hr0
  linarith [(mul_pos_iff_of_pos_left hs).mp hr0]

set_option maxHeartbeats 1600000 in
/-- Dampening in the reduced system. -/
theorem damp {nn nx xx y k s : ℝ} (h : p.Sol nn nx xx y k s) (hk : 0 < k) (hγ : 0 < k*s)
    (hQ : ∀ x y : ℝ, nn*x^2+2*nx*x*y+xx*y^2 ≤ 0) :
    0 < -y*((p.n+1)*(p.r+p.g))/(2*p.t0*p.B) ∧ -y*((p.n+1)*(p.r+p.g))/(2*p.t0*p.B) < 1 := by
  have hΔ := p.only_if h hk hγ hQ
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
  have hE := p.Eq'
  have p1 : T*(z11+p.m*z12+p.r/2) = (p.C^2+d+p.r*T/2) - p.ω*p.tH*p.P + κ*p.E := by
    rw [← hE, ← p.θP]; unfold k11 at K1; unfold k12 at K2; linear_combination K1 + p.m*K2
  have p2 : T*(z21+p.m*z22+p.m*(p.r/2)) = p.m*(p.C^2+d+p.r*T/2) - p.ω*p.w2*p.P - κ*p.E := by
    rw [← hE, ← p.θP]; unfold k21 at K3; unfold k22 at K4; unfold w2; linear_combination K3 + p.m*K4
  have core := p.damp_core hΔ hκ0 hT hd hT2 hd2
  rw [← he] at core
  have hmm : 1+p.m = (p.n+1)/2 := by unfold m; ring
  set Gt := e*p.n0*(p.n+1)+p.ω*p.B^2 with hGt
  set Dt := (1+p.m)*(p.C^2+d+p.r*T/2) - p.ω*p.B*p.P with hDt
  have sum : -y*Dt = p.a*Gt := by
    rw [hDt, ← hQQ]
    linear_combination T*M1 + T*M2 + y*p1 + y*p2 - y*p.ω*p.P*hBd
  have hrg : 0 < (p.r+p.g)*(p.n+1) := by have := p.hr; have := p.hg; positivity
  have hDp : 0 < Dt := by
    have h1 : 0 < 2*p.B^2*Dt := lt_trans (mul_pos hrg hG) core
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1
  have hy : -y = p.a*Gt/Dt := by field_simp; linarith
  have ht : p.t0 = p.a*p.B := haB.symm
  have ex : -y*((p.n+1)*(p.r+p.g))/(2*p.t0*p.B) = (p.r+p.g)*(p.n+1)*Gt/(2*p.B^2*Dt) := by
    rw [hy, ht]; field_simp
  rw [ex]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr core⟩
end Par

namespace Market
variable (M : Market)

/-- (A53) -/
noncomputable def ψM : ℝ := -(M.r*M.A)
/-- (A49): the constant `C_G` of the price (35),
`P(t) = D(t)/(r+α_D) + C_G * Gbar(t)/((r+α_D)(r+α_G))`. -/
noncomputable def CG (ψSn : ℝ) : ℝ :=
  ψSn/(2*M.ψM) * ((M.N*(M.r+M.αD)*(M.r+M.αG))/(M.σG*√M.Ω*(√M.τH+(M.N-1)*√M.τL)))

/-- **Price dampening.** In every solution of (A57)-(A62) with γP > 0, γS > 0 and a negative
semidefinite information block, `0 < C_G < 1`. -/
theorem price_dampening {γP ψSS ψSn ψnn ψnx ψxx : ℝ} (hE : M.Eqs γP ψSS ψSn ψnn ψnx ψxx)
    (hP : 0 < γP) (hS : 0 < M.γS γP ψSS)
    (hQ : ∀ x z : ℝ, ψnn*x^2 + 2*ψnx*x*z + ψxx*z^2 ≤ 0) : 0 < M.CG ψSn ∧ M.CG ψSn < 1 := by
  have hr := M.hr; have hA := M.hA; have hl := M.lampos
  have hn : (0:ℝ) < M.N-1 := by linarith [M.N3]
  have e1 : γP*(M.N-1)*M.lam^2/(M.r*M.A)*(M.r*M.A)/((M.N-1)*M.lam^2) = γP := by field_simp
  have e2 : ψSS/M.lam^2*M.lam^2 = ψSS := by field_simp
  have e3 : ψSn/M.lam*M.lam = ψSn := by field_simp
  have hE' := (M.eqs_iff (ψSn/M.lam) (γP*(M.N-1)*M.lam^2/(M.r*M.A)) (ψSS/M.lam^2) ψnn ψnx ψxx).mp
    (by rw [e1, e2, e3]; exact hE)
  have hg : γP*(M.N-1)*M.lam^2/(M.r*M.A)*(ψSS/M.lam^2) = M.γS γP ψSS := by unfold γS; field_simp
  have := M.par.damp hE' (by positivity) (by rw [hg]; exact hS) hQ
  have e : M.CG ψSn = -(ψSn/M.lam)*((M.par.n+1)*(M.par.r+M.par.g))/(2*M.par.t0*M.par.B) := by
    have ht : 0 < √M.τ0 := Real.sqrt_pos.mpr M.τ0pos
    have hB : 0 < √M.τH+(M.N-1)*√M.τL := M.par.Bpos
    have hD := M.hσD; have hαD := M.hαD
    unfold CG ψM; rw [M.sG]
    change _ = -(ψSn/M.lam)*((M.N-1+1)*(M.r+M.αG))/(2*√M.τ0*(√M.τH+(M.N-1)*√M.τL))
    unfold lam; field_simp; ring
  rw [e]; exact this

/-- The same with the condition in words: never trading is not better at any signals. -/
theorem price_dampening' {γP ψSS ψSn ψnn ψnx ψxx : ℝ} (hE : M.Eqs γP ψSS ψSn ψnn ψnx ψxx)
    (hP : 0 < γP) (hS : 0 < M.γS γP ψSS) (hQ : NoRegretOfTrading ψnn ψnx ψxx) :
    0 < M.CG ψSn ∧ M.CG ψSn < 1 :=
  M.price_dampening hE hP hS ((noRegret_iff ψnn ψnx ψxx).mp hQ)

/-- **Trade condition and dampening together.** The equilibrium conditions have a solution
exactly when the trade condition holds, and every solution dampens the price. -/
theorem trade_and_dampening :
    (M.TradeCond ↔ ∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, M.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧
      0 < M.γS γP ψSS ∧ NoRegretOfTrading ψnn ψnx ψxx) ∧
    (∀ γP ψSS ψSn ψnn ψnx ψxx : ℝ, M.Eqs γP ψSS ψSn ψnn ψnx ψxx → 0 < γP →
      0 < M.γS γP ψSS → NoRegretOfTrading ψnn ψnx ψxx → 0 < M.CG ψSn ∧ M.CG ψSn < 1) :=
  ⟨M.existence_condition'.symm, fun _ _ _ _ _ _ hE hP hS hQ => M.price_dampening' hE hP hS hQ⟩

/-- The two sign conditions alone do not give dampening: the market `ex` (ΔH < 0) has a solution of the
six equations with γP > 0, γS > 0 and `C_G = 1`. There the trader would do better never to trade. -/
theorem no_dampening_from_signs_alone :
    ∃ γP ψSS ψSn ψnn ψnx ψxx : ℝ, ex.Eqs γP ψSS ψSn ψnn ψnx ψxx ∧ 0 < γP ∧
      0 < ex.γS γP ψSS ∧ ¬ NoRegretOfTrading ψnn ψnx ψxx ∧ ex.CG ψSn = 1 := by
  have hΩ : √(4/25:ℝ) = 2/5 := by
    rw [show (4/25:ℝ) = (2/5)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hah : ex.ahat = 1/3 := by simp only [ahat, ex, Real.sqrt_one]; norm_num
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 1/2 < S ∧ S^2 = 1847289/52288 :=
    ⟨√(1847289/52288), Real.lt_sqrt_of_sq_lt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  refine ⟨580601/52288, 13072/580601*(S-1/2), -8/17, 2/3*(45/8+S), -(2/3*(45/8+S)), 2/3*(45/8+S),
    ?_, by norm_num, ?_, ?_, ?_⟩
  · constructor <;> simp only [a1, a2, a3, a4, hah] <;> simp only [ex, Real.sqrt_one, hΩ] <;>
      norm_num <;> nlinarith [hS]
  · simp only [γS, ex]; norm_num; linarith
  · rw [noRegret_iff]; intro h; have := h 1 0; nlinarith
  · simp only [CG, ψM, ex, Real.sqrt_one, hΩ]; norm_num
end Market
end KOW

#print axioms KOW.Market.trade_and_dampening
#print axioms KOW.Market.no_dampening_from_signs_alone
#print axioms KOW.Market.price_dampening
#print axioms KOW.Market.price_dampening'
#print axioms KOW.Market.existence_condition
