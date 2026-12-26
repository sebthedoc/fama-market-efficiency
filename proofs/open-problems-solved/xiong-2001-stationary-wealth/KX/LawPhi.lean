import KX.Energy
import KX.Law

/-! PROOF.md, Step 4: the function `Φ` with `|η|²/2 + L Φ ≤ C1`, `C1` free of `ρ`. -/

open Filter Topology XW

noncomputable section

namespace KX

section const
variable (P : Par) (α c a2 m : ℝ)
/-- The numbers of Step 4. -/
def B0 : ℝ := P.σF^2/P.kA + P.σF^2/P.kB + P.kA*P.σ^2
def KK : ℝ := 4*a2
def q4 : ℝ := KK a2*(s2 P/(4*P.r) + 2*P.lam*α)
def q2 : ℝ := a2*B0 P + KK a2*((s0 P + s2 P*m)/(4*P.r) + 2*P.lam*c + 14*P.σ^2*α)
def q0 : ℝ := a2*B0 P*m + KK a2*(s0 P*m/(4*P.r) + 8*P.σ^2*c + P.σ^2*(α*m + c))
def M2 : ℝ := q4 P α a2/(4*P.lam)
def M1 : ℝ := (q2 P α c a2 m + 6*P.σ^2*M2 P α a2)/(2*P.lam)
/-- The bound for `ρ - r`. It does not contain `ρ`. -/
def C1 : ℝ := q0 P α c a2 m + P.σ^2*M1 P α c a2 m
end const

/-- `Φ = K (φ w - H w) + M1 y² + M2 y⁴`, `φ = α y² + c`, `w = y² + m`, `y = θ - θbar`. -/
def Phi (P : Par) (XA XB : ℝ × ℝ → ℝ) (α c a2 m : ℝ) (q : ℝ × ℝ) : ℝ :=
  ((KK a2*α + M2 P α a2)*(q.1-P.θbar)^4 + (KK a2*(α*m + c) + M1 P α c a2 m)*(q.1-P.θbar)^2
    + KK a2*(c*m)) + (-KK a2)*(HH P XA XB q*(0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m))

variable {P : Par} {η1 η2 η3 XA XB : ℝ × ℝ → ℝ} {α c a2 m : ℝ} {p : ℝ × ℝ}

lemma sq_split {k x v : ℝ} (hk : 0 < k) : k*(x/k + v)^2 ≤ 2*(x^2/k) + 2*(k*v^2) := by
  have e : 2*(x^2/k) + 2*(k*v^2) - k*(x/k + v)^2 = k*(x/k - v)^2 := by field_simp; ring
  have : 0 ≤ k*(x/k - v)^2 := by positivity
  linarith

/-- `W² |η|² ≤ 2 H (2 B0 + 2 (k_A |V_A|² + k_B |V_B|²))`. -/
lemma sharpe_le (K : Core P η1 η2 η3 XA XB α c) (hp : p ∈ pos) :
    p.2^2*(P.G η1 η2 η3).sq p ≤ 2*HH P XA XB p*(2*B0 P
      + 2*(P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p)) := by
  have hkA := K.adm.kA
  have hkB := K.adm.kB
  have hA := K.smoothA p hp
  have hB := K.smoothB p hp
  have e1 := K.eta1 p hp
  have e2 := K.eta2 p hp
  have e3 := K.eta3 p hp
  rw [v1_HH hA hB] at e1
  rw [v2_HH hA hB] at e2
  rw [v3_HH hA hB] at e3
  have hH : 0 ≤ 2*HH P XA XB p := by have := HH_nonneg K (p := p); positivity
  have eH : P.kA*(XA p*XA p) + P.kB*(XB p*XB p) = 2*HH P XA XB p := by unfold HH; ring
  set G := P.G η1 η2 η3
  have el : p.2^2*G.sq p = (p.2*η1 p)^2 + (p.2*η2 p)^2 + (p.2*η3 p)^2 := by
    change p.2^2*((η1 p)^2 + (η2 p)^2 + (η3 p)^2) = _; ring
  have i1 : p.2*η1 p = P.kA*XA p*(P.σF/P.kA + G.v1 XA p) + P.kB*XB p*G.v1 XB p := by
    rw [e1]; field_simp; ring
  have i2 : p.2*η2 p = P.kA*XA p*G.v2 XA p + P.kB*XB p*(P.σF/P.kB + G.v2 XB p) := by
    rw [e2]; field_simp; ring
  have i3 : p.2*η3 p = P.kA*XA p*(-P.σ + G.v3 XA p) + P.kB*XB p*G.v3 XB p := by
    rw [e3]; ring
  have c1 := cs (x := XA p) (y := XB p) (u := P.σF/P.kA + G.v1 XA p) (v := G.v1 XB p) hkA hkB
  have c2 := cs (x := XA p) (y := XB p) (u := G.v2 XA p) (v := P.σF/P.kB + G.v2 XB p) hkA hkB
  have c3 := cs (x := XA p) (y := XB p) (u := -P.σ + G.v3 XA p) (v := G.v3 XB p) hkA hkB
  rw [eH] at c1 c2 c3
  rw [el, i1, i2, i3]
  have s1 := sq_split (x := P.σF) (v := G.v1 XA p) hkA
  have s2' := sq_split (x := P.σF) (v := G.v2 XB p) hkB
  have s3 : P.kA*(-P.σ + G.v3 XA p)^2 ≤ 2*(P.kA*P.σ^2) + 2*(P.kA*(G.v3 XA p)^2) := by
    have := mul_nonneg hkA.le (sq_nonneg (P.σ + G.v3 XA p)); linarith
  have n1 : 0 ≤ P.kB*(G.v1 XB p)^2 := by positivity
  have n2 : 0 ≤ P.kA*(G.v2 XA p)^2 := by positivity
  have n3 : 0 ≤ P.kB*(G.v3 XB p)^2 := by positivity
  have t : (P.kA*(P.σF/P.kA + G.v1 XA p)^2 + P.kB*(G.v1 XB p)^2)
      + (P.kA*(G.v2 XA p)^2 + P.kB*(P.σF/P.kB + G.v2 XB p)^2)
      + (P.kA*(-P.σ + G.v3 XA p)^2 + P.kB*(G.v3 XB p)^2)
      ≤ 2*B0 P + 2*(P.kA*G.vsq XA p + P.kB*G.vsq XB p) := by
    unfold B0 Gen.vsq; linarith
  have t2 := mul_le_mul_of_nonneg_left t hH
  linarith

lemma C2_Hw (h : C2 (HH P XA XB) p) :
    C2 (fun q => HH P XA XB q*(0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m)) p :=
  h.mul (Gen.C2_poly _ _ _ _)

lemma C2_Phi (h : C2 (HH P XA XB) p) : C2 (Phi P XA XB α c a2 m) p :=
  (Gen.C2_poly _ _ _ _).add (contDiffAt_const.mul (C2_Hw h))

/-- `L (H w)`. -/
lemma L_Hw (h : C2 (HH P XA XB) p) :
    (P.G η1 η2 η3).L (fun q => HH P XA XB q*(0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m)) p =
    HH P XA XB p*(P.σ^2 - 2*P.lam*(p.1-P.θbar)^2)
      + ((p.1-P.θbar)^2+m)*(P.G η1 η2 η3).L (HH P XA XB) p
      + (P.G η1 η2 η3).v3 (HH P XA XB) p*(P.σ*(2*(p.1-P.θbar))) := by
  have hd : HasDerivAt (fun y : ℝ => 0*(y-P.θbar)^4 + 1*(y-P.θbar)^2 + m) (2*(p.1-P.θbar)) p.1 := by
    have h := (hasDerivAt_id p.1).sub_const P.θbar
    have := (((h.pow 4).const_mul 0).add ((h.pow 2).const_mul 1)).add_const m
    refine this.congr_deriv ?_; simp
  have g := Gen.L_poly (G := P.G η1 η2 η3) (p := p) 0 1 m
  rw [Gen.L_mul h (Gen.C2_poly _ _ _ _)]
  change _*((P.G η1 η2 η3).L (fun q => 0*(q.1-(P.G η1 η2 η3).m)^4 + 1*(q.1-(P.G η1 η2 η3).m)^2 + m) p)
    + _ + _ = _
  rw [g]
  have e1 : (P.G η1 η2 η3).v1 (fun q => 0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m) p = 0 := by
    unfold Gen.v1; rw [DW_fst hd]; ring
  have e2 : (P.G η1 η2 η3).v2 (fun q => 0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m) p = 0 := by
    unfold Gen.v2; rw [DW_fst hd]; ring
  have e3 : (P.G η1 η2 η3).v3 (fun q => 0*(q.1-P.θbar)^4 + 1*(q.1-P.θbar)^2 + m) p
      = P.σ*(2*(p.1-P.θbar)) := by
    unfold Gen.v3; rw [DW_fst hd, Dy_fst hd]; change P.σ*_ + _ = _; ring
  rw [e1, e2, e3]
  change _*(-(P.lam*(p.1-P.θbar))*_ + P.σ^2/2*_) + _ + _ = _
  change HH P XA XB p*(-(P.lam*(p.1-P.θbar))*(4*0*(p.1-P.θbar)^3 + 2*1*(p.1-P.θbar))
    + P.σ^2/2*(12*0*(p.1-P.θbar)^2 + 2*1)) + _ + _ = _
  ring

/-- The numbers are nonnegative. -/
lemma const_nonneg (hP : P.Admissible) (hα : 0 ≤ α) (hc : 0 ≤ c) (ha : 0 ≤ a2) (hm : 0 ≤ m) :
    0 ≤ B0 P ∧ 0 ≤ KK a2 ∧ 0 ≤ M2 P α a2 ∧ 0 ≤ M1 P α c a2 m := by
  have h1 := hP.lam
  have h2 := hP.r
  have h3 := hP.kA
  have h4 := hP.kB
  have b : 0 ≤ B0 P := by unfold B0; positivity
  have k : 0 ≤ KK a2 := by unfold KK; positivity
  have m2 : 0 ≤ M2 P α a2 := by unfold M2 q4 s2; positivity
  refine ⟨b, k, m2, ?_⟩
  unfold M1 q2 s0 s2; positivity

lemma Phi_nonneg (K : Core P η1 η2 η3 XA XB α c) (ha : 0 ≤ a2) (hm : 0 ≤ m) (hp : p ∈ pos) :
    0 ≤ Phi P XA XB α c a2 m p := by
  obtain ⟨-, k, m2, m1⟩ := const_nonneg K.adm K.α0 K.c0 ha hm
  have a := mul_nonneg k (mul_nonneg (sub_nonneg.mpr (K.bd p hp))
    (show 0 ≤ (p.1-P.θbar)^2+m by positivity))
  have b : 0 ≤ M2 P α a2*(p.1-P.θbar)^4 + M1 P α c a2 m*(p.1-P.θbar)^2 := by positivity
  unfold Phi; linarith

/-- The algebra of Step 4 at one point. `F` is the term of the supplies, `D = L H`. -/
lemma alg {r lam σ α c a2 m y H v t θ F D S2 S0 B q4 q2 M2 M1 : ℝ} (hr : 0 < r) (hl : 0 < lam)
    (hα : 0 ≤ α) (hc : 0 ≤ c) (ha : 0 ≤ a2) (hm : 0 ≤ m) (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hF : -((S2*y^2+S0)/(4*r)) ≤ 2*r*H - F) (hD : 2*r*H - F + v/2 ≤ D)
    (ht : t^2 ≤ 2*H*v) (hbd : H ≤ α*y^2 + c) (hθ : θ ≤ a2*(y^2+m)*(2*B + 2*v))
    (h4 : 4*lam*M2 = q4) (h2 : 2*lam*M1 = q2 + 6*σ^2*M2)
    (e4 : q4 = 4*a2*(S2/(4*r) + 2*lam*α))
    (e2 : q2 = a2*B + 4*a2*((S0+S2*m)/(4*r) + 2*lam*c + 14*σ^2*α)) :
    θ/2 + ((-(lam*y)*(4*(4*a2*α+M2)*y^3 + 2*(4*a2*(α*m+c)+M1)*y)
        + σ^2/2*(12*(4*a2*α+M2)*y^2 + 2*(4*a2*(α*m+c)+M1)))
      + (-(4*a2))*(H*(σ^2-2*lam*y^2) + (y^2+m)*D + t*(σ*(2*y))))
      ≤ a2*B*m + 4*a2*(S0*m/(4*r) + 8*σ^2*c + σ^2*(α*m+c)) + σ^2*M1 := by
  have hw : 0 ≤ y^2+m := by positivity
  have t1 : -((y^2+m)*v/4 + 8*σ^2*H) ≤ t*(σ*(2*y)) := by
    have a1 : (t*(σ*(2*y)))^2 ≤ ((y^2+m)*v/4 + 8*σ^2*H)^2 := by
      have b1 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*σ^2*y^2)
      have b2 : 0 ≤ 8*σ^2*(m*(H*v)) := by positivity
      have b3 := sq_nonneg ((y^2+m)*v/4 - 8*σ^2*H)
      linarith
    exact (abs_le.mp (abs_le_of_sq_le_sq a1 (by positivity))).1
  have t2 := mul_le_mul_of_nonneg_left hD hw
  have t3 := mul_le_mul_of_nonneg_left hF hw
  have t4 := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2*lam*y^2 + 8*σ^2)
  have t5 : 0 ≤ σ^2*H := by positivity
  -- `-L(H w)`
  have key : -(H*(σ^2-2*lam*y^2) + (y^2+m)*D + t*(σ*(2*y))) ≤
      -((y^2+m)*v/4) + (y^2+m)*((S2*y^2+S0)/(4*r)) + (2*lam*y^2+8*σ^2)*(α*y^2+c) := by
    linarith
  have key2 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 4*a2)
  have dr : 0 ≤ 4*a2*(4*lam*α*y^4 + 2*lam*(α*m+c)*y^2) := by positivity
  have h4' := congrArg (fun t => t*y^4) h4
  have h2' := congrArg (fun t => t*y^2) h2
  have es : (S2*y^2+S0)/(4*r) = S2/(4*r)*y^2 + S0/(4*r) := by ring
  have es2 : (S0+S2*m)/(4*r) = S0/(4*r) + S2/(4*r)*m := by ring
  have es3 : S0*m/(4*r) = S0/(4*r)*m := by ring
  rw [es] at key2
  rw [e4] at h4'
  rw [e2, es2] at h2'
  rw [es3]
  generalize S2/(4*r) = u2 at *
  generalize S0/(4*r) = u0 at *
  linarith

/-- **(A)**: `|η|²/2 + L Φ ≤ C1` at every point. -/
lemma main_ineq (K : Core P η1 η2 η3 XA XB α c) (ha : 0 ≤ a2) (hm : 0 ≤ m)
    (hn : ∀ p ∈ pos, 2*HH P XA XB p ≤ a2*((p.1-P.θbar)^2+m)*p.2^2) (hp : p ∈ pos) :
    (P.G η1 η2 η3).sq p/2 + (P.G η1 η2 η3).L (Phi P XA XB α c a2 m) p ≤ C1 P α c a2 m := by
  have hW : 0 < p.2 := hp
  have hkA := K.adm.kA
  have hkB := K.adm.kB
  have hr := K.adm.r
  have hl := K.adm.lam
  have hA := K.smoothA p hp
  have hB := K.smoothB p hp
  have h2 := C2_HH K hp
  have e : (P.G η1 η2 η3).L (Phi P XA XB α c a2 m) p = _ :=
    Gen.L_add (Gen.C2_poly _ _ _ _) (contDiffAt_const.mul (C2_Hw (m := m) h2))
  have g := Gen.L_poly (G := P.G η1 η2 η3) (p := p) (KK a2*α + M2 P α a2)
    (KK a2*(α*m + c) + M1 P α c a2 m) (KK a2*(c*m))
  have g' : (P.G η1 η2 η3).L (fun q => (KK a2*α + M2 P α a2)*(q.1-P.θbar)^4
      + (KK a2*(α*m + c) + M1 P α c a2 m)*(q.1-P.θbar)^2 + KK a2*(c*m)) p = _ := g
  rw [e, g', Gen.L_cmul _ (C2_Hw h2), L_Hw h2]
  have sh := sharpe_le K hp
  have hθ : (P.G η1 η2 η3).sq p ≤ a2*((p.1-P.θbar)^2+m)*(2*B0 P
      + 2*(P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p)) := by
    have hb := (const_nonneg (c := c) (a2 := a2) (m := m) K.adm K.α0 K.c0 ha hm).1
    have v1 := Gen.vsq_nonneg (G := P.G η1 η2 η3) (f := XA) (p := p)
    have v2 := Gen.vsq_nonneg (G := P.G η1 η2 η3) (f := XB) (p := p)
    have := sh.trans (mul_le_mul_of_nonneg_right (hn p hp) (by positivity))
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (by positivity : 0 < p.2^2)
    ring
  have sup := supply_le (p := p) hkA
  have hF : -((s2 P*(p.1-P.θbar)^2+s0 P)/(4*P.r)) ≤ 2*P.r*HH P XA XB p
      - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P)) := by
    rw [neg_le_iff_add_nonneg, ← sub_le_iff_le_add', zero_sub, neg_le_iff_add_nonneg]
    have a1 := mul_nonneg hkA.le (sq_nonneg (2*P.r*XA p - fA P p))
    have a2 := mul_nonneg hkB.le (sq_nonneg (2*P.r*XB p - fB P))
    have : 0 ≤ (4*P.r*(2*P.r*HH P XA XB p - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P)))
        + (s2 P*(p.1-P.θbar)^2+s0 P))/(4*P.r) := by
      apply div_nonneg _ (by positivity)
      unfold HH; linarith
    refine this.trans_eq ?_
    field_simp; ring
  have hv : 0 ≤ P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p :=
    add_nonneg (mul_nonneg hkA.le Gen.vsq_nonneg) (mul_nonneg hkB.le Gen.vsq_nonneg)
  have hs0 := Gen.sq_nonneg' (G := P.G η1 η2 η3) (p := p)
  have hD : 2*P.r*HH P XA XB p - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P))
      + (P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p)/2
      ≤ (P.G η1 η2 η3).L (HH P XA XB) p := by
    rw [K.genH p hp]
    have := mul_nonneg hW.le hs0
    linarith
  have ht : ((P.G η1 η2 η3).v3 (HH P XA XB) p)^2 ≤ 2*HH P XA XB p*
      (P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p) := by
    refine le_trans ?_ (vsq_HH_le hkA hkB hA hB)
    unfold Gen.vsq
    linarith [sq_nonneg ((P.G η1 η2 η3).v1 (HH P XA XB) p),
      sq_nonneg ((P.G η1 η2 η3).v2 (HH P XA XB) p)]
  have h4 : 4*P.lam*M2 P α a2 = q4 P α a2 := by unfold M2; field_simp
  have h2' : 2*P.lam*M1 P α c a2 m = q2 P α c a2 m + 6*P.σ^2*M2 P α a2 := by
    unfold M1; field_simp
  exact alg hr hl K.α0 K.c0 ha hm (HH_nonneg K) hv hF hD ht (K.bd p hp) hθ h4 h2' rfl rfl

/-- **Steps 4 and 5**, with the bound of Step 3 as a hypothesis. -/
theorem law_bound (K : Core P η1 η2 η3 XA XB α c) (ha : 0 ≤ a2) (hm : 0 ≤ m)
    (hn : ∀ p ∈ pos, 2*HH P XA XB p ≤ a2*((p.1-P.θbar)^2+m)*p.2^2)
    {μ : MeasureTheory.Measure (ℝ × ℝ)} (I : (P.G η1 η2 η3).Invariant μ) :
    P.ρ - P.r ≤ C1 P α c a2 m :=
  Gen.bound (G := P.G η1 η2 η3) K.adm.lam.le (sub_nonneg.mpr K.adm.ρ.le) ⟨K.cη1, K.cη2, K.cη3⟩
    ⟨fun _ hp => C2_Phi (C2_HH K hp), fun _ hp => Phi_nonneg K ha hm hp,
      fun _ hp => main_ineq K ha hm hn hp⟩ I

end KX
#print axioms KX.law_bound
