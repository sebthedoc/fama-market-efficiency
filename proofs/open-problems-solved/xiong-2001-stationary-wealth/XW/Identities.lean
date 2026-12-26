import XW.Calc

/-!
PROOF.md, Step 1: the identities (I1), (I2), (I3).
-/

open Filter Topology

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma Equilibrium.c2 (hX : Equilibrium P X) (hp : p ∈ pos) : C2 X p :=
  hX.smooth.contDiffAt (pos_nhds hp)

lemma Equilibrium.amp (hX : Equilibrium P X) (hp : p ∈ pos) :
    0 < amp P X p ∧ amp P X p*(1 - P.k*X p*DW X p) = 1 := by
  have h := hX.amp_pos p hp
  unfold XW.amp
  exact ⟨by positivity, by field_simp⟩

/-- (I1). -/
theorem gen_X (hP : P.Admissible) (hX : Equilibrium P X) (hp : p ∈ pos) :
    gen P X X p = -((P.lam+P.r)*p.1) + P.r*X p
      + X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k := by
  have hW : 0 < p.2 := hp
  have hk := hP.k
  have h := hX.eq p hp
  obtain ⟨hA, hA1⟩ := hX.amp hp
  have hD := hX.amp_pos p hp
  have e : ∀ z : ℝ, z/(1 - P.k*X p*DW X p) = z*XW.amp P X p := fun z => by
    unfold XW.amp; rw [mul_one_div]
  have e2 : ∀ z : ℝ, z/(1 - P.k*X p*DW X p)^2 = z*(XW.amp P X p)^2 := fun z => by
    unfold XW.amp; rw [div_pow, one_pow, mul_one_div]
  unfold C4 at h
  rw [e2, e, e] at h
  unfold gen sharpe2 sD sy
  set A := XW.amp P X p
  have hne := hW.ne'
  have hkne := hk.ne'
  set Xy := Dy X p
  set XW' := DW X p
  set x := X p
  generalize p.2 = W at *
  have hA2 : A^2 = A + P.k*x*XW'*A^2 := by linear_combination A*hA1
  have hS : (P.σF^2 + P.k^2*P.σy^2*(1-Xy)^2)*A^2
      = (P.σF^2 + P.k^2*P.σy^2*(1-Xy)^2)*A + (P.σF^2 + P.k^2*P.σy^2*(1-Xy)^2)*(P.k*x*XW'*A^2) := by
    linear_combination (P.σF^2 + P.k^2*P.σy^2*(1-Xy)^2)*hA2
  field_simp
  field_simp at h
  linear_combination h - 2*x*hS

theorem sD_eq (_hP : P.Admissible) (hX : Equilibrium P X) (hp : p ∈ pos) :
    sD P X p = P.σF + P.k*vD P X X p := by
  obtain ⟨-, hA1⟩ := hX.amp hp
  unfold vD sD; linear_combination P.σF*hA1

theorem sy_eq (_hP : P.Admissible) (hX : Equilibrium P X) (hp : p ∈ pos) :
    sy P X p = -(P.k*P.σy) + P.k*vy P X X p := by
  obtain ⟨-, hA1⟩ := hX.amp hp
  unfold vy sy; linear_combination -(P.k*P.σy*(1-Dy X p))*hA1

lemma inv_ev (hp : p ∈ pos) : ∀ᶠ w in 𝓝 p.2, HasDerivAt (fun w : ℝ => w⁻¹) (-(w^2)⁻¹) w := by
  have hW : 0 < p.2 := hp
  filter_upwards [lt_mem_nhds hW] with w hw using hasDerivAt_inv hw.ne'

lemma inv_two (hp : p ∈ pos) :
    HasDerivAt (fun w : ℝ => -(w^2)⁻¹) (2*(p.2^3)⁻¹) p.2 := by
  have hW : 0 < p.2 := hp
  have h := ((hasDerivAt_pow 2 p.2).inv (by positivity)).neg
  refine h.congr_deriv ?_
  norm_num; field_simp

lemma inv_c2 (hp : p ∈ pos) : C2 (fun q : ℝ × ℝ => q.2⁻¹) p :=
  contDiffAt_snd.inv (ne_of_gt hp)

/-- `L(1/W) = (ρ - r)/W`: the marginal utility of the traders. -/
lemma gen_inv (hp : p ∈ pos) : gen P X (fun q => q.2⁻¹) p = (P.ρ - P.r)*p.2⁻¹ := by
  have hW : 0 < p.2 := hp
  rw [gen_snd P X (inv_ev hp) (inv_two hp)]
  unfold sharpe2; field_simp; ring

lemma DW_inv (hp : p ∈ pos) : DW (fun q : ℝ × ℝ => q.2⁻¹) p = -(p.2^2)⁻¹ :=
  DW_snd (inv_ev hp).self_of_nhds
lemma Dy_inv (hp : p ∈ pos) : Dy (fun q : ℝ × ℝ => q.2⁻¹) p = 0 :=
  Dy_snd (inv_ev hp).self_of_nhds

/-- `s · b` of PROOF.md. -/
noncomputable def sb (P : Par) (X : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  P.σF*sD P X p - P.k*P.σy*sy P X p

/-- (I2): no gradient of `n = X/W` is left. -/
theorem gen_n (hP : P.Admissible) (hX : Equilibrium P X) (hp : p ∈ pos) :
    gen P X (fun q => X q*q.2⁻¹) p
      = P.ρ*(X p/p.2) + (X p/p.2*sb P X p/P.k - (P.lam+P.r)*p.1)/p.2 := by
  have hW : 0 < p.2 := hp
  have hk := hP.k
  rw [gen_mul P X (hX.c2 hp) (inv_c2 hp), gen_inv hp, gen_X hP hX hp]
  have e1 := sD_eq hP hX hp
  have e2 := sy_eq hP hX hp
  have f1 : vD P X (fun q => q.2⁻¹) p = -(p.2^2)⁻¹*(X p*sD P X p) := by
    unfold vD; rw [DW_inv hp]
  have f2 : vy P X (fun q => q.2⁻¹) p = -(p.2^2)⁻¹*(X p*sy P X p) := by
    unfold vy; rw [DW_inv hp, Dy_inv hp]; ring
  have g1 : vD P X X p = (sD P X p - P.σF)/P.k := by rw [e1]; field_simp; ring
  have g2 : vy P X X p = (sy P X p + P.k*P.σy)/P.k := by rw [e2]; field_simp; ring
  rw [f1, f2, g1, g2]
  unfold sb
  field_simp
  ring

/-- (I3). -/
theorem gen_h_div {h h' h'' : ℝ → ℝ} (H : ∀ y, HasDerivAt h (h' y) y)
    (H' : ∀ y, HasDerivAt h' (h'' y) y) (hc : C2 (fun q : ℝ × ℝ => h q.1) p) (hp : p ∈ pos) :
    gen P X (fun q => h q.1*q.2⁻¹) p
      = ((P.ρ-P.r)*h p.1 - P.lam*p.1*h' p.1 + P.σy^2/2*h'' p.1
          - P.σy*(X p/p.2)*sy P X p*h' p.1)/p.2 := by
  have hW : 0 < p.2 := hp
  rw [gen_mul P X hc (inv_c2 hp), gen_inv hp, gen_fst P X H H']
  unfold vD vy
  rw [DW_inv hp, Dy_inv hp, Dy_fst (H p.1), DW_fst (H p.1)]
  field_simp
  ring

end XW
