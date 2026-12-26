import KX.Gen

/-! The energy `H`: its loadings, the Cauchy inequalities, and (I2) without `X_A`, `X_B`. -/

open Filter Topology XW

noncomputable section

namespace KX

variable {P : Par} {η1 η2 η3 XA XB : ℝ × ℝ → ℝ} {α c : ℝ} {p : ℝ × ℝ} {G : Gen}

lemma C2_HH' (hA : C2 XA p) (hB : C2 XB p) : C2 (HH P XA XB) p :=
  ((contDiffAt_const.mul (hA.mul hA)).add (contDiffAt_const.mul (hB.mul hB))).div_const 2

lemma C2_HH (K : Core P η1 η2 η3 XA XB α c) (hp : p ∈ pos) : C2 (HH P XA XB) p :=
  C2_HH' (K.smoothA p hp) (K.smoothB p hp)

lemma HH_nonneg (K : Core P η1 η2 η3 XA XB α c) : 0 ≤ HH P XA XB p := by
  have h1 := K.adm.kA
  have h2 := K.adm.kB
  unfold HH; nlinarith [mul_nonneg h1.le (mul_self_nonneg (XA p)),
    mul_nonneg h2.le (mul_self_nonneg (XB p))]

lemma HH_eq : HH P XA XB = fun q => P.kA/2*(XA q*XA q) + P.kB/2*(XB q*XB q) := by
  funext q; unfold HH; ring

lemma Dy_HH (hA : C2 XA p) (hB : C2 XB p) :
    Dy (HH P XA XB) p = P.kA*XA p*Dy XA p + P.kB*XB p*Dy XB p := by
  have a := hA.diff.fun_mul hA.diff
  have b := hB.diff.fun_mul hB.diff
  rw [HH_eq, Dy_add ((differentiableAt_const _).fun_mul a) ((differentiableAt_const _).fun_mul b),
    Dy_mul (differentiableAt_const _) a, Dy_mul (differentiableAt_const _) b,
    Dy_mul hA.diff hA.diff, Dy_mul hB.diff hB.diff, Dy_const, Dy_const]
  ring

/-- `k_A X_A X_{A,W} + k_B X_B X_{B,W} = H_W`. -/
lemma DW_HH (hA : C2 XA p) (hB : C2 XB p) :
    DW (HH P XA XB) p = P.kA*XA p*DW XA p + P.kB*XB p*DW XB p := by
  have a := hA.diff.fun_mul hA.diff
  have b := hB.diff.fun_mul hB.diff
  rw [HH_eq, DW_add ((differentiableAt_const _).fun_mul a) ((differentiableAt_const _).fun_mul b),
    DW_mul (differentiableAt_const _) a, DW_mul (differentiableAt_const _) b,
    DW_mul hA.diff hA.diff, DW_mul hB.diff hB.diff, DW_const, DW_const]
  ring

lemma v1_HH (hA : C2 XA p) (hB : C2 XB p) :
    G.v1 (HH P XA XB) p = P.kA*XA p*G.v1 XA p + P.kB*XB p*G.v1 XB p := by
  unfold Gen.v1; rw [DW_HH hA hB]; ring
lemma v2_HH (hA : C2 XA p) (hB : C2 XB p) :
    G.v2 (HH P XA XB) p = P.kA*XA p*G.v2 XA p + P.kB*XB p*G.v2 XB p := by
  unfold Gen.v2; rw [DW_HH hA hB]; ring
lemma v3_HH (hA : C2 XA p) (hB : C2 XB p) :
    G.v3 (HH P XA XB) p = P.kA*XA p*G.v3 XA p + P.kB*XB p*G.v3 XB p := by
  unfold Gen.v3; rw [DW_HH hA hB, Dy_HH hA hB]; ring

/-- `L H` by the product rule. -/
lemma L_HH (hA : C2 XA p) (hB : C2 XB p) : G.L (HH P XA XB) p =
    P.kA*XA p*G.L XA p + P.kB*XB p*G.L XB p + (P.kA*G.vsq XA p + P.kB*G.vsq XB p)/2 := by
  rw [HH_eq, Gen.L_add (contDiffAt_const.mul (hA.mul hA)) (contDiffAt_const.mul (hB.mul hB)),
    Gen.L_cmul _ (hA.mul hA), Gen.L_cmul _ (hB.mul hB), Gen.L_mul hA hA, Gen.L_mul hB hB]
  unfold Gen.vsq; ring

/-- Cauchy with weights. -/
lemma cs {a b x y u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a*x*u + b*y*v)^2 ≤ (a*(x*x) + b*(y*y))*(a*u^2 + b*v^2) := by
  have := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x*v - y*u))
  nlinarith

/-- `|loadings of H|² ≤ 2 H (k_A |V_A|² + k_B |V_B|²)`. -/
lemma vsq_HH_le (hkA : 0 < P.kA) (hkB : 0 < P.kB) (hA : C2 XA p) (hB : C2 XB p) :
    G.vsq (HH P XA XB) p ≤ 2*HH P XA XB p*(P.kA*G.vsq XA p + P.kB*G.vsq XB p) := by
  have a1 := cs (x := XA p) (y := XB p) (u := G.v1 XA p) (v := G.v1 XB p) hkA hkB
  have a2 := cs (x := XA p) (y := XB p) (u := G.v2 XA p) (v := G.v2 XB p) hkA hkB
  have a3 := cs (x := XA p) (y := XB p) (u := G.v3 XA p) (v := G.v3 XB p) hkA hkB
  have e : G.vsq (HH P XA XB) p = (G.v1 (HH P XA XB) p)^2 + (G.v2 (HH P XA XB) p)^2
      + (G.v3 (HH P XA XB) p)^2 := rfl
  rw [e, v1_HH hA hB, v2_HH hA hB, v3_HH hA hB]
  have e2 : 2*HH P XA XB p*(P.kA*G.vsq XA p + P.kB*G.vsq XB p)
      = (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))*(P.kA*(G.v1 XA p)^2 + P.kB*(G.v1 XB p)^2)
      + (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))*(P.kA*(G.v2 XA p)^2 + P.kB*(G.v2 XB p)^2)
      + (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))*(P.kA*(G.v3 XA p)^2 + P.kB*(G.v3 XB p)^2) := by
    unfold HH Gen.vsq; ring
  rw [e2]; linarith

/-- `k_A f_A² + k_B f_B² ≤ s2 (θ-θbar)² + s0`. -/
lemma supply_le (hkA : 0 < P.kA) : P.kA*(fA P p)^2 + P.kB*(fB P)^2 ≤ s2 P*(p.1-P.θbar)^2 + s0 P := by
  have := mul_nonneg hkA.le (sq_nonneg ((P.lam+P.r)*(p.1-P.θbar) - P.r*P.θbar))
  unfold fA fB s2 s0; nlinarith

/-- (I2) with the Cauchy inequality, free of `X_A` and `X_B`. -/
lemma LH_ge (K : Core P η1 η2 η3 XA XB α c) (hp : p ∈ pos) :
    (P.G η1 η2 η3).vsq (HH P XA XB) p ≤ 4*HH P XA XB p*((P.G η1 η2 η3).L (HH P XA XB) p
      - 2*P.r*HH P XA XB p + √(2*HH P XA XB p)*√(s2 P*(p.1 - P.θbar)^2 + s0 P)
      - p.2*(P.G η1 η2 η3).sq p) := by
  have hkA := K.adm.kA
  have hkB := K.adm.kB
  have h := vsq_HH_le (G := P.G η1 η2 η3) hkA hkB (K.smoothA p hp) (K.smoothB p hp)
  have hH : 0 ≤ HH P XA XB p := HH_nonneg K
  have c0 := cs (x := XA p) (y := XB p) (u := fA P p) (v := fB P) hkA hkB
  have c1 := supply_le (p := p) hkA
  have e : P.kA*(XA p*XA p) + P.kB*(XB p*XB p) = 2*HH P XA XB p := by unfold HH; ring
  rw [e] at c0
  have c2 : P.kA*(XA p*fA P p) + P.kB*(XB p*fB P)
      ≤ √(2*HH P XA XB p)*√(s2 P*(p.1 - P.θbar)^2 + s0 P) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 2*HH P XA XB p)
    have e3 : P.kA*(XA p*fA P p) + P.kB*(XB p*fB P) = P.kA*XA p*fA P p + P.kB*XB p*fB P := by ring
    rw [e3]; exact c0.trans this
  have g := K.genH p hp
  have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 4*HH P XA XB p)
  rw [g]; linarith

end KX
#print axioms KX.LH_ge
