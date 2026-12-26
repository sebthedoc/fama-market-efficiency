import XW.LawTrunc

/-! STEPS45.md, Steps A and B: the inequalities at one point. -/

open Filter Topology

noncomputable section

namespace XW

/-- What Steps 1 to 3 of PROOF.md give. -/
structure Bounds (P : Par) (X : ℝ × ℝ → ℝ) (c2 N0 : ℝ) : Prop where
  smooth : ∀ p ∈ pos, C2 X p
  amp_ne : ∀ p ∈ pos, 1 - P.k*X p*DW X p ≠ 0
  genX : ∀ p ∈ pos, gen P X X p =
    -(P.lam+P.r)*p.1 + P.r*X p + X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k
  loadD : ∀ p ∈ pos, sD P X p = P.σF + P.k*vD P X X p
  loady : ∀ p ∈ pos, sy P X p = -(P.k*P.σy) + P.k*vy P X X p
  bdX : ∀ p ∈ pos, (X p)^2 ≤ 2*p.1^2 + 2*c2
  bdn : ∀ p ∈ pos, (X p)^2 ≤ N0*(p.1^2 + 2*c2)*(p.2)^2

section const
variable (P : Par) (c2 N0 : ℝ)
/-- The numbers of Step A. -/
def KK : ℝ := 2*N0*P.k^2
def q4 : ℝ := KK P N0*((P.lam+P.r)^2/(2*P.r) + 4*P.lam)
def q2 : ℝ := N0*(P.σF^2+P.k^2*P.σy^2)
  + KK P N0*(2*c2*((P.lam+P.r)^2/(2*P.r)) + 28*P.σy^2 + 4*P.lam*c2)
def q0 : ℝ := 2*c2*N0*(P.σF^2+P.k^2*P.σy^2) + 22*KK P N0*P.σy^2*c2
def M2 : ℝ := q4 P N0/(4*P.lam)
def M1 : ℝ := (q2 P c2 N0 + 6*P.σy^2*M2 P N0)/(2*P.lam)
/-- The bound for `ρ - r`. It does not contain `ρ`. -/
def C1 : ℝ := q0 P c2 N0 + P.σy^2*M1 P c2 N0
end const

/-- `Φ = K (P(y) - X² w) + M1 y² + M2 y⁴`. -/
def Phi (P : Par) (X : ℝ × ℝ → ℝ) (c2 N0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((2*KK P N0 + M2 P N0)*p.1^4 + (6*KK P N0*c2 + M1 P c2 N0)*p.1^2 + 4*KK P N0*c2^2)
    + (-KK P N0)*((X p*X p)*(p.1^2 + 2*c2))

variable {P : Par} {X : ℝ × ℝ → ℝ} {c2 N0 : ℝ} {p : ℝ × ℝ}

lemma gen_poly (a b c : ℝ) : gen P X (fun q => a*q.1^4 + b*q.1^2 + c) p =
    -(P.lam*p.1)*(4*a*p.1^3 + 2*b*p.1) + P.σy^2/2*(12*a*p.1^2 + 2*b) := by
  refine gen_fst P X (h := fun y => a*y^4 + b*y^2 + c) (h' := fun y => 4*a*y^3 + 2*b*y)
    (h'' := fun y => 12*a*y^2 + 2*b) (fun y => ?_) (fun y => ?_)
  · have := (((hasDerivAt_pow 4 y).const_mul a).add ((hasDerivAt_pow 2 y).const_mul b)).add_const c
    refine this.congr_deriv ?_; norm_num; ring
  · have := ((hasDerivAt_pow 3 y).const_mul (4*a)).add ((hasDerivAt_id y).const_mul (2*b))
    refine this.congr_deriv ?_; norm_num; ring

lemma C2_poly (a b c : ℝ) : C2 (fun q : ℝ × ℝ => a*q.1^4 + b*q.1^2 + c) p := by
  unfold C2; fun_prop

lemma C2_Xw (hX : C2 X p) : C2 (fun q => (X q*X q)*(q.1^2+2*c2)) p := by
  unfold C2 at *; exact (hX.mul hX).mul (by fun_prop)

lemma C2_Phi (hX : C2 X p) : C2 (Phi P X c2 N0) p :=
  (C2_poly _ _ _).add (contDiffAt_const.mul (C2_Xw hX))

/-- `L(X² w)`. -/
lemma gen_Xw (hX : C2 X p) : gen P X (fun q => (X q*X q)*(q.1^2+2*c2)) p =
    (p.1^2+2*c2)*(2*X p*gen P X X p + ((vD P X X p)^2 + (vy P X X p)^2))
      + (X p)^2*(P.σy^2 - 2*P.lam*p.1^2) + 4*X p*p.1*P.σy*vy P X X p := by
  have hw : C2 (fun q : ℝ × ℝ => q.1^2+2*c2) p := by unfold C2; fun_prop
  have hd : HasDerivAt (fun y : ℝ => y^2+2*c2) (2*p.1) p.1 := by
    simpa using (hasDerivAt_pow 2 p.1).add_const (2*c2)
  have g : gen P X (fun q => q.1^2+2*c2) p = -(P.lam*p.1)*(2*p.1) + P.σy^2/2*2 := by
    refine gen_fst P X (h := fun y => y^2+2*c2) (h' := fun y => 2*y) (h'' := fun _ => 2)
      (fun y => ?_) (fun y => ?_)
    · simpa using (hasDerivAt_pow 2 y).add_const (2*c2)
    · simpa using (hasDerivAt_id y).const_mul 2
  rw [gen_mul P X (hX.mul hX) hw, gen_mul P X hX hX, g]
  unfold vD vy
  rw [DW_mul hX.diff hX.diff, Dy_mul hX.diff hX.diff, Dy_fst hd, DW_fst hd]
  ring

/-- `Φ ≥ 0`. -/
lemma Phi_nonneg (hl : 0 < P.lam) (hr : 0 < P.r) (hc : 0 ≤ c2) (hN : 0 ≤ N0)
    (B : Bounds P X c2 N0) (hp : p ∈ pos) : 0 ≤ Phi P X c2 N0 p := by
  have K0 : 0 ≤ KK P N0 := by unfold KK; positivity
  have h4 : 0 ≤ M2 P N0 := by unfold M2 q4; positivity
  have h2 : 0 ≤ M1 P c2 N0 := by unfold M1 q2; positivity
  have a := mul_nonneg K0 (mul_nonneg (sub_nonneg.mpr (B.bdX p hp))
    (show 0 ≤ p.1^2+2*c2 by positivity))
  have b : 0 ≤ M2 P N0*p.1^4 + M1 P c2 N0*p.1^2 := by positivity
  unfold Phi; linarith

/-- **(A)**: `θ²/2 + L Φ ≤ C1` at every point. -/
lemma main_ineq (hl : 0 < P.lam) (hr : 0 < P.r) (hk : 0 < P.k) (hc : 0 ≤ c2) (hN : 0 ≤ N0)
    (B : Bounds P X c2 N0) (hp : p ∈ pos) :
    sharpe2 P X p/2 + gen P X (Phi P X c2 N0) p ≤ C1 P c2 N0 := by
  have hX := B.smooth p hp
  have hW : 0 < p.2 := hp
  have e : gen P X (Phi P X c2 N0) p = _ :=
    gen_add P X (C2_poly _ _ _) (contDiffAt_const.mul (C2_Xw (c2 := c2) hX))
  rw [e, gen_poly, gen_cmul P X _ (C2_Xw hX), gen_Xw hX, B.genX p hp]
  have K0 : 0 ≤ KK P N0 := by unfold KK; positivity
  have hS : sharpe2 P X p = (X p)^2/(p.2)^2*((sD P X p)^2 + (sy P X p)^2) := by
    unfold sharpe2; rw [div_pow]
  have eD := B.loadD p hp
  have ey := B.loady p hp
  have hbX := B.bdX p hp
  have hbn : (X p)^2/(p.2)^2 ≤ N0*(p.1^2+2*c2) := (div_le_iff₀ (by positivity)).mpr (B.bdn p hp)
  -- the term with `S` in `L X` helps
  have hS0 : 0 ≤ X p*(X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k) := by
    have : X p*(X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k)
        = (X p)^2/p.2*((sD P X p)^2+(sy P X p)^2)/P.k := by ring
    rw [this]; positivity
  rw [hS]
  generalize X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k = Q at hS0 ⊢
  have hS1 : (sD P X p)^2+(sy P X p)^2 ≤ 2*(P.σF^2+P.k^2*P.σy^2)
      + 2*P.k^2*((vD P X X p)^2 + (vy P X X p)^2) := by
    rw [eD, ey]
    nlinarith [sq_nonneg (P.σF - P.k*vD P X X p), sq_nonneg (P.k*P.σy + P.k*vy P X X p)]
  have hw : 0 ≤ p.1^2+2*c2 := by positivity
  have t1 : (X p)^2/(p.2)^2*((sD P X p)^2 + (sy P X p)^2) ≤ N0*(p.1^2+2*c2)*
      (2*(P.σF^2+P.k^2*P.σy^2) + 2*P.k^2*((vD P X X p)^2 + (vy P X X p)^2)) :=
    mul_le_mul hbn hS1 (by positivity) (by positivity)
  generalize (X p)^2/(p.2)^2*((sD P X p)^2 + (sy P X p)^2) = θ at t1 ⊢
  generalize vD P X X p = v at *
  generalize vy P X X p = u at *
  generalize X p = x at *
  generalize p.1 = y at *
  -- the cross terms
  obtain ⟨q, hq⟩ : ∃ q, q = (P.lam+P.r)^2/(2*P.r) := ⟨_, rfl⟩
  have t2 : -(q*y^2) ≤ 2*x*(-(P.lam+P.r)*y + P.r*x) := by
    have : 0 ≤ (2*P.r*x - (P.lam+P.r)*y)^2/(2*P.r) := by positivity
    have e : (2*P.r*x - (P.lam+P.r)*y)^2/(2*P.r)
        = 2*x*(-(P.lam+P.r)*y + P.r*x) + q*y^2 := by rw [hq]; field_simp; ring
    linarith
  have t3 : -((y^2+2*c2)*u^2/2) - 8*P.σy^2*x^2 ≤ 4*x*y*P.σy*u := by
    have a1 : 0 ≤ (y*u + 4*P.σy*x)^2 := sq_nonneg _
    have a2 : 0 ≤ c2*u^2 := by positivity
    linarith
  have t4 := mul_le_mul_of_nonneg_left t2 hw
  have t5 := mul_le_mul_of_nonneg_left hbX (show 0 ≤ 2*P.lam*y^2 + 8*P.σy^2 by positivity)
  have t6 : 0 ≤ (y^2+2*c2)*(x*Q) := mul_nonneg hw hS0
  have t7 : 0 ≤ (y^2+2*c2)*v^2 := by positivity
  have t8 : 0 ≤ P.σy^2*x^2 := by positivity
  -- `-L(X² w)`
  have key : -((y^2+2*c2)*(2*x*(-(P.lam+P.r)*y + P.r*x + Q) + (v^2+u^2))
      + x^2*(P.σy^2 - 2*P.lam*y^2) + 4*x*y*P.σy*u) ≤
      -((y^2+2*c2)*(v^2+u^2)/2) + (y^2+2*c2)*(q*y^2)
        + (2*P.lam*y^2 + 8*P.σy^2)*(2*y^2+2*c2) := by
    linarith
  have key2 := mul_le_mul_of_nonneg_left key K0
  have dr : 0 ≤ KK P N0*(P.lam*(8*y^4 + 12*c2*y^2)) := by positivity
  -- the choice of `M1`, `M2`
  have m2 : 4*P.lam*M2 P N0 = KK P N0*(q + 4*P.lam) := by unfold M2 q4; rw [hq]; field_simp
  have m1 : 2*P.lam*M1 P c2 N0 = N0*(P.σF^2+P.k^2*P.σy^2)
      + KK P N0*(2*c2*q + 28*P.σy^2 + 4*P.lam*c2) + 6*P.σy^2*M2 P N0 := by
    unfold M1 q2; rw [hq]; field_simp
  have hC : C1 P c2 N0 = 2*c2*N0*(P.σF^2+P.k^2*P.σy^2) + 22*KK P N0*P.σy^2*c2
      + P.σy^2*M1 P c2 N0 := rfl
  have hK : KK P N0 = 2*N0*P.k^2 := rfl
  rw [hC]
  have t1' : θ/2 ≤ N0*(y^2+2*c2)*(P.σF^2+P.k^2*P.σy^2)
      + KK P N0*((y^2+2*c2)*(v^2+u^2)/2) := by rw [hK]; linarith
  have m2' := congrArg (fun t => t*y^4) m2
  have m1' := congrArg (fun t => t*y^2) m1
  linarith

/-- `L (2 log(1+W) - log W) ≤ θ²/2 + (ρ - r)`. -/
lemma gen_logs (hp : p ∈ pos) (hδ : 0 ≤ P.ρ - P.r) :
    gen P X (fun q => 2*Real.log (1+q.2) - Real.log q.2) p ≤ sharpe2 P X p/2 + (P.ρ - P.r) := by
  have hW : 0 < p.2 := hp
  have g := gen_snd P X (p := p) (h := fun w => 2*Real.log (1+w) - Real.log w)
    (h' := fun w => 2*(1/(1+w)) - 1/w) (h'' := 2*(-1/(1+p.2)^2) - (-1/p.2^2)) (by
      filter_upwards [lt_mem_nhds hW] with w hw
      have h1 : HasDerivAt (fun w : ℝ => 1+w) 1 w := (hasDerivAt_id w).const_add 1
      exact (((h1.log (by positivity)).const_mul 2).sub ((hasDerivAt_id w).log hw.ne')).congr_deriv
        (by simp))
    (by
      have h1 : HasDerivAt (fun w : ℝ => 1+w) 1 p.2 := (hasDerivAt_id p.2).const_add 1
      have a := (h1.fun_inv (by positivity)).const_mul 2
      have b := hasDerivAt_inv hW.ne'
      simp only [one_div]
      refine (a.sub b).congr_deriv ?_
      ring)
  rw [g]
  have hs : (X p*sD P X p)^2 + (X p*sy P X p)^2 = p.2^2*sharpe2 P X p := by
    unfold sharpe2; field_simp
  have h0 : 0 ≤ sharpe2 P X p := by unfold sharpe2; positivity
  rw [hs]
  generalize sharpe2 P X p = θ at h0 ⊢
  generalize p.2 = w at hW ⊢
  have e : w*(P.r-P.ρ+θ)*(2*(1/(1+w)) - 1/w) + w^2*θ/2*(2*(-1/(1+w)^2) - (-1/w^2))
      = θ/2 + (P.ρ-P.r) - θ*(1/(1+w))^2 - 2*(P.ρ-P.r)*(w/(1+w)) := by field_simp; ring
  rw [e]
  have a1 : 0 ≤ θ*(1/(1+w))^2 := by positivity
  have a2 : 0 ≤ 2*(P.ρ-P.r)*(w/(1+w)) := by positivity
  linarith

/-- `L log(W+d) ≤ θ²/2 - (ρ - r) W/(W+d)`. -/
lemma gen_logd {d : ℝ} (hd : 0 < d) (hp : p ∈ pos) :
    gen P X (fun q => Real.log (q.2+d)) p ≤ sharpe2 P X p/2 - (P.ρ - P.r)*(p.2/(p.2+d)) := by
  have hW : 0 < p.2 := hp
  have g := gen_snd P X (p := p) (h := fun w => Real.log (w+d))
    (h' := fun w => 1/(w+d)) (h'' := -1/(p.2+d)^2) (by
      filter_upwards [lt_mem_nhds hW] with w hw
      exact ((hasDerivAt_id w).add_const d).log (by simp; positivity))
    (by
      simp only [one_div]
      exact ((hasDerivAt_id p.2).add_const d).fun_inv (by simp; positivity))
  rw [g]
  have hs : (X p*sD P X p)^2 + (X p*sy P X p)^2 = p.2^2*sharpe2 P X p := by
    unfold sharpe2; field_simp
  have h0 : 0 ≤ sharpe2 P X p := by unfold sharpe2; positivity
  rw [hs]
  generalize sharpe2 P X p = θ at h0 ⊢
  generalize p.2 = w at hW ⊢
  have e : w*(P.r-P.ρ+θ)*(1/(w+d)) + w^2*θ/2*(-1/(w+d)^2)
      = θ/2 - (P.ρ-P.r)*(w/(w+d)) - θ/2*(d/(w+d))^2 := by field_simp; ring
  rw [e]
  have : 0 ≤ θ/2*(d/(w+d))^2 := by positivity
  linarith

end XW
#print axioms XW.main_ineq
#print axioms XW.gen_logs
#print axioms XW.gen_logd
