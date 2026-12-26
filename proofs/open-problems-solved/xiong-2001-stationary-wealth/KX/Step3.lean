import KX.Step3Max

/-!
PROOF.md, Step 3: `√(k_A X_A² + k_B X_B²)/W ≤ a √(y² + c²)`, `y = θ - θbar`, with constants free of
`ρ`. See Step3Max.lean for the idea: the square root is never differentiated.
-/

open Filter Topology Set XW

namespace KX

variable {P : Par} {η1 η2 η3 XA XB : ℝ × ℝ → ℝ} {α c : ℝ}

/-- `g ≤ 0` outside a compact part of the states. `R2` is `2H`. -/
lemma s3_outside {R2 y W a n κ ε α c : ℝ} (hW : 0 < W) (ha : 0 < a) (hn : 0 < n) (hκ : 0 < κ)
    (hε : 0 < ε) (hα : 0 ≤ α) (hc : 0 ≤ c) (hbd : R2 ≤ 2*(α*y^2+c))
    (h : (2*α+2*c)/ε^2 + 1 < |y| ∨ √R2 ≤ ε*κ ∨ 1 + (2*α+2*c/n^2)/a^2 < W) :
    √R2 ≤ W*s3_psi a n y + ε*(κ+y^2) := by
  have hψ : 0 < s3_psi a n y := mul_pos ha (s3_root_pos hn y)
  have h0 : 0 < W*s3_psi a n y := by positivity
  rcases h with h | h | h
  · have h1 : 0 ≤ (2*α+2*c)/ε^2 := by positivity
    have h2 : 1 ≤ |y| := by linarith
    have h3 : |y| ≤ y^2 := by rw [← sq_abs]; nlinarith
    have h4 : 2*α+2*c ≤ ε^2*y^2 := by
      have : (2*α+2*c)/ε^2 ≤ y^2 := by linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have h5 : √R2 ≤ ε*y^2 := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
      have h7 : c*1 ≤ c*y^2 := mul_le_mul_of_nonneg_left (by linarith) hc
      nlinarith
    have : 0 < ε*κ := by positivity
    linarith
  · have : 0 ≤ ε*y^2 := by positivity
    linarith
  · have h1 : 0 ≤ (2*α+2*c/n^2)/a^2 := by positivity
    have h2 : (2*α+2*c/n^2)/a^2 ≤ W^2 := by nlinarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : √R2 ≤ W*s3_psi a n y := by
      apply Real.sqrt_le_iff.mpr ⟨h0.le, ?_⟩
      have e : (W*s3_psi a n y)^2 = W^2*a^2*(y^2+n^2) := by
        unfold s3_psi; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have f := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ y^2+n^2)
      have f' : (2*α+2*c/n^2)*(y^2+n^2) = 2*α*y^2 + 2*c + (2*α*n^2 + 2*c/n^2*y^2) := by
        field_simp; ring
      have f'' : 0 ≤ 2*α*n^2 + 2*c/n^2*y^2 := by positivity
      rw [e]; linarith
    have : 0 < ε*(κ+y^2) := by positivity
    linarith

/-- The drift of supply is absorbed. -/
lemma s3_supply {kA kB xA xB fa fb R S : ℝ} (hA : 0 < kA) (hB : 0 < kB) (hR : 0 < R) (hS : 0 ≤ S)
    (hR2 : R^2 = kA*xA^2 + kB*xB^2) (hf : kA*fa^2 + kB*fb^2 ≤ S^2) :
    (kA*(xA*fa) + kB*(xB*fb))/R ≤ S := by
  rw [div_le_iff₀ hR]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := mul_le_mul_of_nonneg_left hf (sq_nonneg R)
  have h2 : 0 ≤ kA*kB*(xA*fb-xB*fa)^2 := by positivity
  have h3 : R^2*(kA*fa^2+kB*fb^2) = (kA*(xA*fa) + kB*(xB*fb))^2 + kA*kB*(xA*fb-xB*fa)^2 := by
    rw [hR2]; ring
  nlinarith

/-- The linear function that touches the root from below. -/
lemma s3_touch {kA kB xA xB a b R : ℝ} (hA : 0 < kA) (hB : 0 < kB) (hR : 0 < R)
    (hR2 : R^2 = kA*xA^2 + kB*xB^2) :
    kA*xA/R*a + kB*xB/R*b ≤ √(kA*a^2+kB*b^2) := by
  apply Real.le_sqrt_of_sq_le
  have e : kA*xA/R*a + kB*xB/R*b = (kA*xA*a + kB*xB*b)/R := by field_simp
  rw [e, div_pow, div_le_iff₀ (by positivity), hR2]
  have : 0 ≤ kA*kB*(xA*b-xB*a)^2 := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
theorem s3_main (K : Core P η1 η2 η3 XA XB α c) {γ a n : ℝ} (hγ : 0 < γ)
    (hγA : γ*P.kA ≤ P.σF^2) (hγB : γ*P.kB ≤ P.σF^2) (ha : 0 < a) (hn : 0 < n)
    (hn1 : P.σ^2 ≤ 2*P.r*n^2) (h3 : 2*P.σ^2 ≤ 27*a^2*γ*n^4)
    (hS : ∀ p : ℝ × ℝ, P.kA*(fA P p)^2 + P.kB*(fB P)^2 ≤ (γ/2*s3_psi a n (p.1-P.θbar))^2) :
    ∀ p ∈ pos, √(2*HH P XA XB p) ≤ p.2*s3_psi a n (p.1-P.θbar) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, h0, hlt⟩ := hcon
  have hσ := K.adm.σ
  have hr := K.adm.r
  have hkA := K.adm.kA
  have hkB := K.adm.kB
  have hl := K.adm.lam
  have hδ : 0 < P.ρ - P.r := by linarith [K.adm.ρ]
  have hF := K.adm.σF
  have hW0 : 0 < p₀.2 := h0
  set κ := P.σ^2/P.r with hκ
  have hκ0 : 0 < κ := by positivity
  have hrκ : P.r*κ = P.σ^2 := by rw [hκ]; field_simp
  have hHH : ∀ q, 2*HH P XA XB q = P.kA*(XA q)^2 + P.kB*(XB q)^2 := fun q => by unfold HH; ring
  have hH0 : ∀ q, 0 ≤ 2*HH P XA XB q := fun q => by rw [hHH]; positivity
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, p₀.2*s3_psi a n (p₀.1-P.θbar) + ε*(κ+(p₀.1-P.θbar)^2)
      < √(2*HH P XA XB p₀) := by
    have a1 : 0 < √(2*HH P XA XB p₀) - p₀.2*s3_psi a n (p₀.1-P.θbar) := by linarith
    have a2 : 0 < κ+(p₀.1-P.θbar)^2 := by positivity
    refine ⟨(√(2*HH P XA XB p₀) - p₀.2*s3_psi a n (p₀.1-P.θbar))/(2*(κ+(p₀.1-P.θbar)^2)),
      by positivity, ?_⟩
    generalize κ+(p₀.1-P.θbar)^2 = z at *
    generalize √(2*HH P XA XB p₀) = u at *
    have : (u - p₀.2*s3_psi a n (p₀.1-P.θbar))/(2*z)*z = (u - p₀.2*s3_psi a n (p₀.1-P.θbar))/2 := by
      field_simp
    rw [this]; linarith
  have cψ : ContDiff ℝ 2 (fun q : ℝ × ℝ => s3_psi a n (q.1-P.θbar)) := by
    unfold s3_psi
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ => √((q.1-P.θbar)^2+n^2)) :=
      ContDiff.sqrt (by fun_prop) (fun q => by positivity)
    fun_prop
  have ch : ContDiff ℝ 2 (fun q : ℝ × ℝ => κ+(q.1-P.θbar)^2) := by fun_prop
  have d1 : ∀ y, HasDerivAt (fun y => s3_psi a n (y-P.θbar))
      ((fun y => a*((y-P.θbar)/√((y-P.θbar)^2+n^2))) y) y := fun y =>
    (s3_psi_deriv a hn (y-P.θbar)).comp_sub_const y P.θbar
  have d2 : ∀ y, HasDerivAt (fun y => a*((y-P.θbar)/√((y-P.θbar)^2+n^2)))
      ((fun y => a*(n^2/√((y-P.θbar)^2+n^2)^3)) y) y := fun y =>
    (s3_psi_deriv2 a hn (y-P.θbar)).comp_sub_const y P.θbar
  have e1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => κ+(y-P.θbar)^2) ((fun y => 2*(y-P.θbar)) y) y :=
    fun y => by simpa using (((hasDerivAt_id y).sub_const P.θbar).pow 2).const_add κ
  have e2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2*(y-P.θbar)) ((fun _ => (2:ℝ)) y) y := fun y => by
    simpa using ((hasDerivAt_id y).sub_const P.θbar).const_mul (2:ℝ)
  set g : ℝ × ℝ → ℝ := fun q => √(2*HH P XA XB q)*q.2⁻¹
    + ((-1)*s3_psi a n (q.1-P.θbar) + (-ε)*((κ+(q.1-P.θbar)^2)*q.2⁻¹)) with hg
  have g_iff : ∀ q ∈ pos, g q
      = (√(2*HH P XA XB q) - (q.2*s3_psi a n (q.1-P.θbar) + ε*(κ+(q.1-P.θbar)^2)))*q.2⁻¹ := by
    intro q hq
    have hW : 0 < q.2 := hq
    simp only [hg]; field_simp; ring
  have cinv : ContinuousOn (fun q : ℝ × ℝ => q.2⁻¹) pos :=
    continuous_snd.continuousOn.inv₀ (fun q hq => ne_of_gt hq)
  have contA : ContinuousOn XA pos := fun q hq => (K.smoothA q hq).continuousAt.continuousWithinAt
  have contB : ContinuousOn XB pos := fun q hq => (K.smoothB q hq).continuousAt.continuousWithinAt
  have contH : ContinuousOn (fun q => √(2*HH P XA XB q)) pos := by
    simp only [hHH]
    exact ((continuousOn_const.mul (contA.pow 2)).add (continuousOn_const.mul (contB.pow 2))).sqrt
  have cont : ContinuousOn g pos :=
    (contH.mul cinv).add ((continuousOn_const.mul cψ.continuous.continuousOn).add
        (continuousOn_const.mul (ch.continuous.continuousOn.mul cinv)))
  set B := (2*α+2*c)/ε^2 + 1 with hB
  have hα := K.α0
  have hc := K.c0
  obtain ⟨w₁, hw₁, hz⟩ := K.zero (|P.θbar| + B) ((ε*κ)^2/2) (by positivity)
  obtain ⟨p, hp, hgp, hmax⟩ := exists_max (g := g) cont hw₁ (R := |P.θbar| + B)
    (M := 1 + (2*α+2*c/n^2)/a^2) (by
    intro q hq hcase
    have hW : 0 < q.2 := hq
    rw [g_iff q hq]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [sub_nonpos]
    refine s3_outside hW ha hn hκ0 hε hα hc (by linarith [K.bd q hq]) ?_
    by_cases hqR : |P.θbar| + B < |q.1|
    · left
      have := abs_sub_abs_le_abs_sub q.1 P.θbar
      linarith
    · rcases hcase with h | h | h
      · exact absurd h hqR
      · right; left
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        linarith [hz q hq (not_lt.mp hqR) h]
      · right; right; exact h) h0 (by
    rw [g_iff p₀ h0]
    exact mul_pos (by linarith) (by positivity))
  have hW : 0 < p.2 := hp
  have hbig : p.2*s3_psi a n (p.1-P.θbar) + ε*(κ+(p.1-P.θbar)^2) < √(2*HH P XA XB p) := by
    rw [g_iff p hp] at hgp
    have := (pos_iff_pos_of_mul_pos hgp).mpr (by positivity)
    linarith
  obtain ⟨p1, p2, p3, p4⟩ := s3_psi_facts ha hn hr hγ hn1 h3 (p.1-P.θbar)
  have hεh : 0 < ε*(κ+(p.1-P.θbar)^2) := by positivity
  have hWψ : 0 < p.2*s3_psi a n (p.1-P.θbar) := by positivity
  obtain ⟨R, hRdef⟩ : ∃ R, R = √(2*HH P XA XB p) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; linarith
  have hR2 : R^2 = P.kA*(XA p)^2 + P.kB*(XB p)^2 := by
    rw [hRdef, Real.sq_sqrt (hH0 p), hHH]
  have hA := K.smoothA p hp
  have hBB := K.smoothB p hp
  set N : ℝ × ℝ → ℝ := fun q => P.kA*XA p/R*XA q + P.kB*XB p/R*XB q with hNdef
  have nA : C2 (fun q => P.kA*XA p/R*XA q) p := contDiffAt_const.mul hA
  have nB : C2 (fun q => P.kB*XB p/R*XB q) p := contDiffAt_const.mul hBB
  have hN : C2 N p := nA.add nB
  have hNp : N p = R := by
    simp only [hNdef]; field_simp; linear_combination -hR2
  have hmax' : IsLocalMax (fun q => N q*q.2⁻¹ + ((-1)*s3_psi a n (q.1-P.θbar)
      + (-ε)*((κ+(q.1-P.θbar)^2)*q.2⁻¹))) p := by
    filter_upwards [hmax, pos_nhds hp] with q hq hqp
    have hWq : 0 < q.2 := hqp
    have t := s3_touch (a := XA q) (b := XB q) hkA hkB hR hR2
    rw [← hHH] at t
    have t' : N q*q.2⁻¹ ≤ √(2*HH P XA XB q)*q.2⁻¹ :=
      mul_le_mul_of_nonneg_right t (by positivity)
    simp only [hg] at hq
    rw [hNp, hRdef]
    linarith
  obtain ⟨fW, fθ, gen⟩ := s3_at_max (P.G η1 η2 η3) hN hp d1 d2 e1 e2 cψ.contDiffAt ch.contDiffAt hmax'
  rw [hNp] at fW gen
  obtain ⟨j1, j2, j3⟩ := s3_HH_facts (P := P) (P.G η1 η2 η3) hA hBB
  have n1 : R*DW N p = DW (HH P XA XB) p := by
    rw [j1, DW_add nA.diff nB.diff, DW_mul (differentiableAt_const _) hA.diff,
      DW_mul (differentiableAt_const _) hBB.diff, DW_const, DW_const]
    field_simp; ring
  have n2 : R*Dy N p = Dy (HH P XA XB) p := by
    rw [j2, Dy_add nA.diff nB.diff, Dy_mul (differentiableAt_const _) hA.diff,
      Dy_mul (differentiableAt_const _) hBB.diff, Dy_const, Dy_const]
    field_simp; ring
  have n3 : R*(P.G η1 η2 η3).L N p = P.r*R^2
      - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P)) + p.2*(P.G η1 η2 η3).sq p := by
    have k1 := K.genH p hp
    rw [j3] at k1
    have k2 : R*(P.G η1 η2 η3).L N p
        = P.kA*XA p*(P.G η1 η2 η3).L XA p + P.kB*XB p*(P.G η1 η2 η3).L XB p := by
      rw [Gen.L_add nA nB, Gen.L_cmul _ hA, Gen.L_cmul _ hBB]
      field_simp
    rw [k2, hR2, ← hHH]; linarith
  have hQ0 : 0 < p.2 - R*(R - ε*(κ+(p.1-P.θbar)^2)) := by
    have k1 := K.den p hp
    rw [← n1] at k1
    have := mul_lt_mul_of_pos_left k1 hW
    rw [← fW]; linarith
  have x1 := K.eta1 p hp
  have x2 := K.eta2 p hp
  have x3 := K.eta3 p hp
  unfold Gen.v1 at x1
  unfold Gen.v2 at x2
  unfold Gen.v3 at x3
  rw [← n1] at x1 x2 x3
  rw [← n2, fθ] at x3
  change p.2*η1 p = P.σF*XA p + R*DW N p*(p.2*η1 p) at x1
  change p.2*η2 p = P.σF*XB p + R*DW N p*(p.2*η2 p) at x2
  change p.2*η3 p = -(P.kA*P.σ*XA p) + (P.σ*(R*(p.2*(a*((p.1-P.θbar)/√((p.1-P.θbar)^2+n^2)))
    + ε*(2*(p.1-P.θbar)))) + R*DW N p*(p.2*η3 p)) at x3
  change (P.ρ-P.r)*(R - ε*(κ+(p.1-P.θbar)^2)) + (P.G η1 η2 η3).L N p
    - (R - ε*(κ+(p.1-P.θbar)^2))*(P.G η1 η2 η3).sq p
    - p.2*(P.σ*(a*((p.1-P.θbar)/√((p.1-P.θbar)^2+n^2))))*η3 p
    - p.2*(-(P.lam*(p.1-P.θbar))*(a*((p.1-P.θbar)/√((p.1-P.θbar)^2+n^2)))
        + P.σ^2/2*(a*(n^2/√((p.1-P.θbar)^2+n^2)^3)))
    - ε*(-(P.lam*(p.1-P.θbar))*(2*(p.1-P.θbar)) + P.σ^2/2*2) ≤ 0 at gen
  have hsq : (P.G η1 η2 η3).sq p = (η1 p)^2 + (η2 p)^2 + (η3 p)^2 := rfl
  have hT0 : p.2*s3_psi a n (p.1-P.θbar) < R - ε*(κ+(p.1-P.θbar)^2) := by
    rw [hRdef]; linarith
  have hR1 : p.2*s3_psi a n (p.1-P.θbar) < R := by linarith
  have hbig' : p.2*s3_psi a n (p.1-P.θbar) + ε*(κ+(p.1-P.θbar)^2) < R := by linarith
  have hsup := s3_supply (fa := fA P p) (fb := fB P) hkA hkB hR (S := γ/2*s3_psi a n (p.1-P.θbar))
    (by positivity) hR2 (hS p)
  have hh : -(P.lam*(p.1-P.θbar))*(2*(p.1-P.θbar)) + P.σ^2/2*2 ≤ P.r*(κ+(p.1-P.θbar)^2) := by
    have h1 : 0 ≤ (2*P.lam+P.r)*(p.1-P.θbar)^2 := by positivity
    have h2 : P.r*(κ+(p.1-P.θbar)^2) = P.σ^2 + P.r*(p.1-P.θbar)^2 := by rw [mul_add, hrκ]
    rw [h2]; linarith
  have hψL : -(P.lam*(p.1-P.θbar))*(a*((p.1-P.θbar)/√((p.1-P.θbar)^2+n^2)))
      + P.σ^2/2*(a*(n^2/√((p.1-P.θbar)^2+n^2)^3)) ≤ P.r*s3_psi a n (p.1-P.θbar) := by
    have := mul_nonneg hl.le p3
    linarith
  rw [hsq] at gen n3
  clear hmax hmax' hgp cont contH g_iff hg hz hlt hε1 j1 j2 j3 n1 n2 hN nA nB hNp
  generalize a*((p.1-P.θbar)/√((p.1-P.θbar)^2+n^2)) = ψ1 at *
  generalize a*(n^2/√((p.1-P.θbar)^2+n^2)^3) = ψ2 at *
  generalize s3_psi a n (p.1-P.θbar) = ψ at *
  generalize κ+(p.1-P.θbar)^2 = h at *
  generalize (P.G η1 η2 η3).L N p = LN at *
  generalize DW N p = NW at *
  obtain ⟨T, hT⟩ : ∃ T, T = R - ε*h := ⟨_, rfl⟩
  rw [← hT] at gen fW hQ0 hT0
  have y1 : η1 p*(p.2-R*T) = P.σF*XA p := by linear_combination x1 + R*η1 p*fW
  have y2 : η2 p*(p.2-R*T) = P.σF*XB p := by linear_combination x2 + R*η2 p*fW
  have y3 : η3 p*(p.2-R*T) = -(P.kA*P.σ*XA p) + P.σ*(R*(p.2*ψ1 + ε*(2*(p.1-P.θbar)))) := by
    linear_combination x3 + R*η3 p*fW
  have hx2 : γ*R^2 ≤ P.σF^2*((XA p)^2+(XB p)^2) := by
    rw [hR2]
    have h1 := mul_le_mul_of_nonneg_right hγA (sq_nonneg (XA p))
    have h2 := mul_le_mul_of_nonneg_right hγB (sq_nonneg (XB p))
    linarith
  have hcore := s3_core (Q := p.2-R*T) (T := T) (u := P.σ*ψ1)
    (τ := -(P.kA*P.σ*XA p) + P.σ*(R*(p.2*ψ1 + ε*(2*(p.1-P.θbar)))))
    hW p1 hγ hx2 hR1 hT0 rfl hQ0 p2 hsup
  refine s3_fin_ineq hW hR rfl hQ0 (q := (η1 p)^2+(η2 p)^2+(η3 p)^2) ?_ y3 ?_ hcore
    (mul_pos hδ (hWψ.trans hT0)) hr hbig' hψL hh hε gen
  · rw [← y3]
    have a1 : (η1 p*(p.2-R*T))^2 = (P.σF*XA p)^2 := by rw [y1]
    have a2 : (η2 p*(p.2-R*T))^2 = (P.σF*XB p)^2 := by rw [y2]
    linear_combination a1 + a2
  · rw [n3]; field_simp

/-- Step 3, as in INTERFACE.md. No condition contains `ρ`. -/
theorem step3 (K : Core P η1 η2 η3 XA XB α c) {γ a2 m : ℝ} (hγ : 0 < γ)
    (hγA : γ*P.kA ≤ P.σF^2) (hγB : γ*P.kB ≤ P.σF^2)
    (hm : 0 < m) (hm1 : P.σ^2 ≤ 2*P.r*m) (ha : 0 < a2)
    (h1 : 4*s2 P ≤ a2*γ^2) (h2 : 4*s0 P ≤ a2*γ^2*m) (h3 : 2*P.σ^2 ≤ 27*a2*γ*m^2) :
    ∀ p ∈ pos, 2*HH P XA XB p ≤ a2*((p.1 - P.θbar)^2 + m)*p.2^2 := by
  intro p hp
  have ea : √a2^2 = a2 := Real.sq_sqrt ha.le
  have em : √m^2 = m := Real.sq_sqrt hm.le
  have em4 : √m^4 = m^2 := by rw [show 4 = 2*2 from rfl, pow_mul, em]
  have eψ : ∀ y, (s3_psi (√a2) (√m) y)^2 = a2*(y^2+m) := fun y => by
    unfold s3_psi; rw [mul_pow, ea, em, Real.sq_sqrt (by positivity)]
  have hkA := K.adm.kA
  have h := s3_main K (a := √a2) (n := √m) hγ hγA hγB (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hm)
    (by rw [em]; exact hm1) (by rw [ea, em4]; exact h3) (fun q => by
      rw [mul_pow, eψ]
      have k1 : P.kA*(fA P q)^2 + P.kB*(fB P)^2 ≤ s2 P*(q.1-P.θbar)^2 + s0 P := by
        have : 0 ≤ P.kA*((P.lam+P.r)*(q.1-P.θbar) - P.r*P.θbar)^2 := by positivity
        unfold fA fB s2 s0; linarith
      have k2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (q.1-P.θbar))
      linarith) p hp
  have hH : 0 ≤ 2*HH P XA XB p := by
    have := K.adm.kB
    have e : 2*HH P XA XB p = P.kA*(XA p)^2 + P.kB*(XB p)^2 := by unfold HH; ring
    rw [e]; positivity
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hH, mul_pow, eψ] at h4
  linarith

end KX
#print axioms KX.step3
