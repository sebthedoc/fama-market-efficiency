import KX.Energy

/-!
PROOF.md, Steps 1 and 2: the printed equations give `Core`.
-/

open Filter Topology Set XW

noncomputable section

namespace KX

variable {P : Par} {XA XB : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-! ### The Sharpe vector and the loadings -/

/-- The loadings of wealth divided by `W`. -/
def e1 (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := sAW P XA XB p/p.2
def e2 (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := sBW P XA XB p/p.2
def e3 (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := suW P XA XB p/p.2

/-- The two printed equations and a positive amplification factor. No boundary condition, and not
`1 ≤ A`: this part is common to the print's class and to the wide class. -/
structure Sol (P : Par) (XA XB : ℝ × ℝ → ℝ) : Prop where
  smoothA : ContDiffOn ℝ 2 XA pos
  smoothB : ContDiffOn ℝ 2 XB pos
  eqA : ∀ p ∈ pos, XA p = p.2/(1 - (corr P XA XB p)^2)
    *(mA P XA XB p/(volA P XA XB p)^2
      - corr P XA XB p*(mB P XA XB p/(volA P XA XB p*volB P XA XB p)))
  eqB : ∀ p ∈ pos, XB p = p.2/(1 - (corr P XA XB p)^2)
    *(mB P XA XB p/(volB P XA XB p)^2
      - corr P XA XB p*(mA P XA XB p/(volA P XA XB p*volB P XA XB p)))
  amp_pos : ∀ p ∈ pos, 0 < amp P XA XB p

lemma PrintEquilibrium.toSol (h : PrintEquilibrium P XA XB) : Sol P XA XB :=
  ⟨h.smoothA, h.smoothB, h.eqA, h.eqB, fun p hp => one_pos.trans_le (h.amp_ge p hp)⟩

lemma Sol.c2A (h : Sol P XA XB) (hp : p ∈ pos) : C2 XA p := h.smoothA.contDiffAt (pos_nhds hp)
lemma Sol.c2B (h : Sol P XA XB) (hp : p ∈ pos) : C2 XB p := h.smoothB.contDiffAt (pos_nhds hp)

/-- `1/A = 1 - H_W > 0`. -/
lemma Sol.den (h : Sol P XA XB) (hp : p ∈ pos) : DW (HH P XA XB) p < 1 ∧
    amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1 := by
  have h1 := h.amp_pos p hp
  rw [DW_HH (h.c2A hp) (h.c2B hp)]
  unfold amp at h1 ⊢
  set D := 1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p with hD
  have h2 : 0 < D := one_div_pos.mp h1
  exact ⟨by linarith, by field_simp⟩

/-- `A ≥ 1` means `H_W ≥ 0`. -/
lemma PrintEquilibrium.slope (h : PrintEquilibrium P XA XB) (hp : p ∈ pos) :
    0 ≤ DW (HH P XA XB) p := by
  have h1 := h.amp_ge p hp
  rw [DW_HH (h.toSol.c2A hp) (h.toSol.c2B hp)]
  unfold amp at h1
  set D := 1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p with hD
  have h2 : 0 < D := by
    by_contra hc
    have := one_div_nonpos.mpr (not_lt.mp hc)
    linarith
  have h3 : D ≤ 1 := by rwa [le_div_iff₀ h2, one_mul] at h1
  linarith

lemma sAW_eq (hA : amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1) :
    sAW P XA XB p = P.σF*XA p
      + (P.kA*XA p*DW XA p + P.kB*XB p*DW XB p)*sAW P XA XB p := by
  unfold sAW sAA sAB; linear_combination P.σF*XA p*hA
lemma sBW_eq (hA : amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1) :
    sBW P XA XB p = P.σF*XB p
      + (P.kA*XA p*DW XA p + P.kB*XB p*DW XB p)*sBW P XA XB p := by
  unfold sBW sBA sBB; linear_combination P.σF*XB p*hA
lemma suW_eq (hA : amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1) :
    suW P XA XB p = -(P.kA*P.σ*XA p) + P.σ*(P.kA*XA p*Dy XA p + P.kB*XB p*Dy XB p)
      + (P.kA*XA p*DW XA p + P.kB*XB p*DW XB p)*suW P XA XB p := by
  unfold suW suA suB
  linear_combination (-(P.kA*P.σ*XA p) + P.σ*(P.kA*XA p*Dy XA p + P.kB*XB p*Dy XB p))*hA

/-! ### The two equations: `Σ X = W μ` -/

/-- (C4) and (C5) solved for the drifts: linear algebra in the plane. `s`, `t` are the volatilities,
`q` the covariance. -/
lemma solve2 {s t q W a b x y : ℝ} (hs : 0 < s) (ht : 0 < t) (hq : q^2 < s^2*t^2)
    (h1 : x = W/(1-(1/(s*t)*q)^2)*(a/s^2 - 1/(s*t)*q*(b/(s*t))))
    (h2 : y = W/(1-(1/(s*t)*q)^2)*(b/t^2 - 1/(s*t)*q*(a/(s*t)))) :
    s^2*x + q*y = W*a ∧ q*x + t^2*y = W*b := by
  have hd : 0 < s^2*t^2 - q^2 := by linarith
  have e : 1-(1/(s*t)*q)^2 = (s^2*t^2-q^2)/(s^2*t^2) := by field_simp
  have k1 : x = W*(t^2*a - q*b)/(s^2*t^2-q^2) := by
    rw [h1, e]; field_simp
  have k2 : y = W*(s^2*b - q*a)/(s^2*t^2-q^2) := by
    rw [h2, e]; field_simp
  rw [eq_div_iff hd.ne'] at k1 k2
  constructor <;> refine mul_right_cancel₀ hd.ne' ?_
  · linear_combination s^2*k1 + q*k2
  · linear_combination q*k1 + t^2*k2

lemma lagrange (a b c x y z : ℝ) : (a*x+b*y+c*z)^2 + (a*y-b*x)^2 ≤ (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (a*z-c*x), sq_nonneg (b*z-c*y)]

/-- `X_A m_A + X_B m_B = W |η|²`. -/
lemma Sol.profit (hP : P.Admissible) (h : Sol P XA XB) (hp : p ∈ pos) :
    p.2*(XA p*mA P XA XB p + XB p*mB P XA XB p) = varW P XA XB p := by
  obtain ⟨-, hA⟩ := h.den hp
  have hA1 := h.amp_pos p hp
  have hF := hP.σF
  have det : sAA P XA XB p*sBB P XA XB p - sBA P XA XB p*sAB P XA XB p
      = P.σF^2*amp P XA XB p := by
    unfold sAA sBB sBA sAB; linear_combination P.σF^2*amp P XA XB p*hA
  have det0 : 0 < sAA P XA XB p*sBB P XA XB p - sBA P XA XB p*sAB P XA XB p := by
    rw [det]; positivity
  have lg := lagrange (sAA P XA XB p) (sBA P XA XB p) (suA P XA XB p)
    (sAB P XA XB p) (sBB P XA XB p) (suB P XA XB p)
  have sd := pow_pos det0 2
  have vA : volA P XA XB p^2 = (sAA P XA XB p)^2 + (sBA P XA XB p)^2 + (suA P XA XB p)^2 :=
    Real.sq_sqrt (by positivity)
  have vB : volB P XA XB p^2 = (sAB P XA XB p)^2 + (sBB P XA XB p)^2 + (suB P XA XB p)^2 :=
    Real.sq_sqrt (by positivity)
  have hq : (sAA P XA XB p*sAB P XA XB p + sBA P XA XB p*sBB P XA XB p
      + suA P XA XB p*suB P XA XB p)^2 < volA P XA XB p^2*volB P XA XB p^2 := by
    rw [vA, vB]; linarith
  have nA : 0 ≤ volA P XA XB p := Real.sqrt_nonneg _
  have nB : 0 ≤ volB P XA XB p := Real.sqrt_nonneg _
  have pp : 0 < volA P XA XB p^2*volB P XA XB p^2 := (sq_nonneg _).trans_lt hq
  have hs : 0 < volA P XA XB p := lt_of_le_of_ne nA fun h0 => by rw [← h0] at pp; simp at pp
  have ht : 0 < volB P XA XB p := lt_of_le_of_ne nB fun h0 => by rw [← h0] at pp; simp at pp
  obtain ⟨r1, r2⟩ := solve2 hs ht hq (h.eqA p hp) (h.eqB p hp)
  rw [vA] at r1
  rw [vB] at r2
  unfold varW sAW sBW suW
  linear_combination -XA p*r1 - XB p*r2

/-! ### The drifts: (A8), (A9), and (I1) -/

/-- The right sides of (A8) and (A9), drift part. -/
def rA (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  P.kA*P.lam*(p.1-P.θbar)*(1-Dy XA p) + P.kA*DW XA p*(P.r*p.2-P.ρ*p.2) + P.r*P.kA*(p.1-XA p)
    + P.kA*(P.σ^2/2*Dy (Dy XA) p + varW P XA XB p/2*DW (DW XA) p
      + P.σ*suW P XA XB p*DW (Dy XA) p)
def rB (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(P.kB*P.lam*(p.1-P.θbar)*Dy XB p) + P.kB*DW XB p*(P.r*p.2-P.ρ*p.2) + P.r*P.kB*(P.θB-XB p)
    + P.kB*(P.σ^2/2*Dy (Dy XB) p + varW P XA XB p/2*DW (DW XB) p
      + P.σ*suW P XA XB p*DW (Dy XB) p)

lemma mA_eq : mA P XA XB p = amp P XA XB p*((1-P.kB*XB p*DW XB p)*rA P XA XB p
    + P.kA*DW XA p*XB p*rB P XA XB p) := by
  unfold mA rA rB; ring
lemma mB_eq : mB P XA XB p = amp P XA XB p*((1-P.kA*XA p*DW XA p)*rB P XA XB p
    + P.kB*XA p*DW XB p*rA P XA XB p) := by
  unfold mB rA rB; ring

/-- (I1), multiplied by the slope of long-term demand, for the printed generator. -/
lemma gen_XA (hA : amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1) :
    P.kA*gen P XA XB XA p = mA P XA XB p - P.kA*fA P p + P.r*P.kA*XA p := by
  have h : mA P XA XB p = rA P XA XB p
      + P.kA*DW XA p*(XA p*mA P XA XB p + XB p*mB P XA XB p) := by
    rw [mA_eq, mB_eq]; linear_combination rA P XA XB p*hA
  unfold gen fA
  unfold rA at h
  linear_combination -h
lemma gen_XB (hA : amp P XA XB p*(1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p) = 1) :
    P.kB*gen P XA XB XB p = mB P XA XB p - P.kB*fB P + P.r*P.kB*XB p := by
  have h : mB P XA XB p = rB P XA XB p
      + P.kB*DW XB p*(XA p*mA P XA XB p + XB p*mB P XA XB p) := by
    rw [mA_eq, mB_eq]; linear_combination rB P XA XB p*hA
  unfold gen fB
  unfold rB at h
  linear_combination -h

/-- The generator of the print is the general one with the Sharpe vector `(e1, e2, e3)`. -/
lemma gen_eq (hP : P.Admissible) (h : Sol P XA XB) (hp : p ∈ pos) (f : ℝ × ℝ → ℝ) :
    gen P XA XB f p = (P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).L f p := by
  have hW : 0 < p.2 := hp
  have hv : varW P XA XB p = p.2^2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
    change _ = p.2^2*((sAW P XA XB p/p.2)^2 + (sBW P XA XB p/p.2)^2 + (suW P XA XB p/p.2)^2)
    unfold varW; field_simp
  have hu : suW P XA XB p = p.2*e3 P XA XB p := by unfold e3; field_simp
  have pr := h.profit hP hp
  have hm : XA p*mA P XA XB p + XB p*mB P XA XB p
      = p.2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
    rw [hv] at pr
    refine mul_left_cancel₀ hW.ne' (pr.trans ?_); ring
  unfold gen Gen.L
  rw [hm, hv, hu]
  change _ = -(P.lam*(p.1-P.θbar))*_ + p.2*(_ - (P.ρ-P.r))*_ + P.σ^2/2*_ + _ + P.σ*(p.2*e3 P XA XB p)*_
  ring

/-! ### Step 2 for the class of the print -/

/-- `H` does not fall in `W`. -/
lemma PrintEquilibrium.mono (h : PrintEquilibrium P XA XB) (θ : ℝ) :
    MonotoneOn (fun W => HH P XA XB (θ, W)) (Ioi 0) := by
  have hd : ∀ W ∈ Ioi (0:ℝ), HasDerivAt (fun W => HH P XA XB (θ, W))
      (DW (HH P XA XB) (θ, W)) W := by
    intro W hW
    have hp : (θ, W) ∈ pos := hW
    exact (C2_HH' (P := P) (h.toSol.c2A hp) (h.toSol.c2B hp)).diff.hasFDerivAt.comp_hasDerivAt W
      ((hasDerivAt_const W θ).prodMk (hasDerivAt_id W))
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun W hW => (hd W hW).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun W hW => (hd W hW).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro W hW
    rw [(hd W hW).deriv]
    exact h.slope (p := (θ, W)) hW

lemma PrintEquilibrium.bd (hP : P.Admissible) (h : PrintEquilibrium P XA XB) (hp : p ∈ pos) :
    HH P XA XB p ≤ P.kA*(p.1-P.θbar)^2 + (P.kA*P.θbar^2 + P.kB*P.θB^2/2) := by
  obtain ⟨θ, W⟩ := p
  have hW : 0 < W := hp
  have lim : Tendsto (fun W => HH P XA XB (θ, W)) atTop
      (𝓝 ((P.kA*(θ*θ) + P.kB*(P.θB*P.θB))/2)) :=
    ((((h.infinityA θ).mul (h.infinityA θ)).const_mul _).add
      (((h.infinityB θ).mul (h.infinityB θ)).const_mul _)).div_const 2
  have h1 : HH P XA XB (θ, W) ≤ (P.kA*(θ*θ) + P.kB*(P.θB*P.θB))/2 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop W] with V hV
    exact h.mono θ hW (hW.trans_le hV) hV
  have h2 := mul_nonneg hP.kA.le (sq_nonneg (θ - 2*P.θbar))
  simp only
  linarith

/-- `H → 0` as `W → 0`, locally uniformly in `θ` (Dini). -/
lemma PrintEquilibrium.zero (h : PrintEquilibrium P XA XB) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → HH P XA XB p < ε := by
  have key : ∃ δ > 0, ∀ θ ∈ Icc (-R) R, ∀ W, 0 < W → W < δ → HH P XA XB (θ, W) < ε := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ δ > (0:ℝ), ∀ θ ∈ s, ∀ W, 0 < W → W < δ →
      HH P XA XB (θ, W) < ε) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨δ, hδ, k⟩; exact ⟨δ, hδ, fun θ hθ => k θ (hst hθ)⟩
    · rintro s t ⟨δ1, h1, k1⟩ ⟨δ2, h2, k2⟩
      refine ⟨min δ1 δ2, lt_min h1 h2, fun θ hθ W h3 h4 => ?_⟩
      rcases hθ with hθ | hθ
      · exact k1 θ hθ W h3 (h4.trans_le (min_le_left _ _))
      · exact k2 θ hθ W h3 (h4.trans_le (min_le_right _ _))
    · intro θ _
      have lim : Tendsto (fun W => HH P XA XB (θ, W)) (𝓝[>] 0) (𝓝 0) := by
        have := ((((h.zeroA θ).mul (h.zeroA θ)).const_mul P.kA).add
          (((h.zeroB θ).mul (h.zeroB θ)).const_mul P.kB)).div_const 2
        rw [show (P.kA*(0*0) + P.kB*(0*0))/2 = 0 by ring] at this
        exact this
      obtain ⟨V, hV, hV0⟩ := ((lim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
      have hV0' : 0 < V := hV0
      have hc : ContinuousAt (fun q : ℝ => HH P XA XB (q, V)) θ := by
        have hp : (θ, V) ∈ pos := hV0'
        have c := (C2_HH' (P := P) (h.toSol.c2A hp) (h.toSol.c2B hp)).continuousAt
        exact ContinuousAt.comp (f := fun q : ℝ => (q, V)) (x := θ) c (by fun_prop)
      refine ⟨{q | HH P XA XB (q, V) < ε}, mem_nhdsWithin_of_mem_nhds
        (hc.eventually (gt_mem_nhds hV)), V, hV0', fun q hq W h3 h4 => ?_⟩
      exact (h.mono q h3 hV0' h4.le).trans_lt hq
  obtain ⟨δ, hδ, k⟩ := key
  exact ⟨δ, hδ, fun p hp h1 h2 => k p.1 (abs_le.mp h1) p.2 hp h2⟩

/-! ### The join -/

lemma cont_div {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f pos) :
    ContinuousOn (fun p => f p/p.2) pos :=
  hf.div continuousOn_snd fun _ hp => ne_of_gt hp

/-- `Core` from the equations and what Step 2 delivers, with any `α` and `c`. -/
theorem Sol.core (hP : P.Admissible) (h : Sol P XA XB) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (bd : ∀ p ∈ pos, HH P XA XB p ≤ α*(p.1 - P.θbar)^2 + c)
    (zero : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → HH P XA XB p < ε) :
    Core P (e1 P XA XB) (e2 P XA XB) (e3 P XA XB) XA XB α c := by
  have cA : ContinuousOn XA pos := h.smoothA.continuousOn
  have cB : ContinuousOn XB pos := h.smoothB.continuousOn
  have cH : ∀ p ∈ pos, ContDiffAt ℝ 1 (HH P XA XB) p := fun p hp =>
    (C2_HH' (h.c2A hp) (h.c2B hp)).of_le (by norm_num)
  have cW : ContinuousOn (DW (HH P XA XB)) pos := fun p hp =>
    (contAt_DW (cH p hp)).continuousWithinAt
  have cy : ContinuousOn (Dy (HH P XA XB)) pos := fun p hp =>
    (contAt_Dy (cH p hp)).continuousWithinAt
  have nz : ∀ p ∈ pos, 1 - DW (HH P XA XB) p ≠ 0 := fun p hp => by
    have := (h.den hp).1; exact (by linarith : 0 < 1 - DW (HH P XA XB) p).ne'
  have w1 : ∀ p ∈ pos, sAW P XA XB p = P.σF*XA p/(1 - DW (HH P XA XB) p) := fun p hp => by
    rw [eq_div_iff (nz p hp), DW_HH (h.c2A hp) (h.c2B hp)]
    linear_combination sAW_eq (h.den hp).2
  have w2 : ∀ p ∈ pos, sBW P XA XB p = P.σF*XB p/(1 - DW (HH P XA XB) p) := fun p hp => by
    rw [eq_div_iff (nz p hp), DW_HH (h.c2A hp) (h.c2B hp)]
    linear_combination sBW_eq (h.den hp).2
  have w3 : ∀ p ∈ pos, suW P XA XB p
      = (-(P.kA*P.σ*XA p) + P.σ*Dy (HH P XA XB) p)/(1 - DW (HH P XA XB) p) := fun p hp => by
    rw [eq_div_iff (nz p hp), DW_HH (h.c2A hp) (h.c2B hp), Dy_HH (h.c2A hp) (h.c2B hp)]
    linear_combination suW_eq (h.den hp).2
  have c1 : ContinuousOn (sAW P XA XB) pos :=
    ((continuousOn_const.mul cA).div (continuousOn_const.sub cW) nz).congr w1
  have c2 : ContinuousOn (sBW P XA XB) pos :=
    ((continuousOn_const.mul cB).div (continuousOn_const.sub cW) nz).congr w2
  have c3 : ContinuousOn (suW P XA XB) pos :=
    (((continuousOn_const.mul cA).neg.add (continuousOn_const.mul cy)).div
      (continuousOn_const.sub cW) nz).congr w3
  have m1 : ∀ p ∈ pos, p.2*e1 P XA XB p = sAW P XA XB p := fun p hp => by
    have : 0 < p.2 := hp
    unfold e1; field_simp
  have m2 : ∀ p ∈ pos, p.2*e2 P XA XB p = sBW P XA XB p := fun p hp => by
    have : 0 < p.2 := hp
    unfold e2; field_simp
  have m3 : ∀ p ∈ pos, p.2*e3 P XA XB p = suW P XA XB p := fun p hp => by
    have : 0 < p.2 := hp
    unfold e3; field_simp
  refine ⟨hP, hα, hc, fun p hp => h.c2A hp, fun p hp => h.c2B hp,
    cont_div c1, cont_div c2, cont_div c3, fun p hp => (h.den hp).1, ?_, ?_, ?_, ?_,
    bd, zero⟩
  · intro p hp
    change _ = _ + DW (HH P XA XB) p*(p.2*e1 P XA XB p)
    rw [m1 p hp, DW_HH (h.c2A hp) (h.c2B hp)]
    exact sAW_eq (h.den hp).2
  · intro p hp
    change _ = _ + DW (HH P XA XB) p*(p.2*e2 P XA XB p)
    rw [m2 p hp, DW_HH (h.c2A hp) (h.c2B hp)]
    exact sBW_eq (h.den hp).2
  · intro p hp
    change _ = _ + (P.σ*Dy (HH P XA XB) p + DW (HH P XA XB) p*(p.2*e3 P XA XB p))
    rw [m3 p hp, DW_HH (h.c2A hp) (h.c2B hp), Dy_HH (h.c2A hp) (h.c2B hp), ← add_assoc]
    exact suW_eq (h.den hp).2
  · intro p hp
    have hW : 0 < p.2 := hp
    have gA := gen_XA (h.den hp).2
    have gB := gen_XB (h.den hp).2
    have pr := h.profit hP hp
    rw [gen_eq hP h hp] at gA gB
    have hv : varW P XA XB p = p.2^2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
      change _ = p.2^2*((sAW P XA XB p/p.2)^2 + (sBW P XA XB p/p.2)^2 + (suW P XA XB p/p.2)^2)
      unfold varW; field_simp
    have hm : XA p*mA P XA XB p + XB p*mB P XA XB p
        = p.2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
      rw [hv] at pr
      refine mul_left_cancel₀ hW.ne' (pr.trans ?_); ring
    rw [L_HH (h.c2A hp) (h.c2B hp), ← hm]
    have eH : HH P XA XB p = (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))/2 := rfl
    rw [eH]
    linear_combination XA p*gA + XB p*gB

theorem PrintEquilibrium.core (hP : P.Admissible) (h : PrintEquilibrium P XA XB) :
    Core P (e1 P XA XB) (e2 P XA XB) (e3 P XA XB) XA XB P.kA (P.kA*P.θbar^2 + P.kB*P.θB^2/2) :=
  h.toSol.core hP hP.kA.le (by have := hP.kA; have := hP.kB; positivity)
    (fun _ hp => h.bd hP hp) h.zero

/-- The stationary law of the print is one for the general generator. -/
lemma Stationary.toInvariant {μ : MeasureTheory.Measure (ℝ × ℝ)} (hP : P.Admissible)
    (h : Sol P XA XB) (S : Stationary P XA XB μ) :
    MeasureTheory.IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, p ∈ pos) ∧
      ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ pos →
        ∫ p, (P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).L f p ∂μ = 0 := by
  refine ⟨S.prob, S.positive, fun f h1 h2 h3 => ?_⟩
  rw [← S.invariant f h1 h2 h3]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [S.positive] with p hp using (gen_eq hP h hp f).symm

end KX
#print axioms KX.PrintEquilibrium.core
#print axioms KX.Stationary.toInvariant
