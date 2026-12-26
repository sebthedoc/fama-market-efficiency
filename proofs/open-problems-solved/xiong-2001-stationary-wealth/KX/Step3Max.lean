import XW.Step2
import KX.Gen
import KX.Step3Core

/-!
PROOF.md, Step 3: `√(k_A X_A² + k_B X_B²)/W ≤ a √(y² + m²)`, `y = θ - θbar`, with `a`, `m` free of `ρ`.
The square root is not differentiated: at the maximum point it is replaced by the linear function
`N = c_A X_A + c_B X_B` that touches it from below there.
-/

open Filter Topology Set XW

namespace KX

/-- The end of the argument, in real numbers. -/
lemma s3_fin_ineq {W R T Q δ r F q η3 τ x2 u LN Lψ Lh ψ h ε : ℝ} (hW : 0 < W) (hR : 0 < R)
    (hQ : Q = W - R*T) (hQ0 : 0 < Q) (hq : q*Q^2 = x2 + τ^2) (hη : η3*Q = τ)
    (hLN : R*LN = r*R^2 - R*F + W*q) (hc : F ≤ (x2+τ^2)/(R*Q) - W*u*τ/Q)
    (hδT : 0 < δ*T) (hr : 0 < r) (hbig : W*ψ + ε*h < R) (hψ : Lψ ≤ r*ψ) (hh : Lh ≤ r*h) (hε : 0 < ε)
    (g : δ*T + LN - T*q - W*u*η3 - W*Lψ - ε*Lh ≤ 0) : False := by
  have e1 : (x2+τ^2)/(R*Q) = q*Q/R := by rw [← hq]; field_simp
  have e2 : W*u*τ/Q = W*u*η3 := by rw [← hη]; field_simp
  have e3 : LN = r*R - F + W*q/R := by field_simp; linear_combination hLN
  have e4 : q*Q/R = W*q/R - T*q := by rw [hQ]; field_simp
  rw [e1, e2, e4] at hc
  have h1 := mul_le_mul_of_nonneg_left hψ hW.le
  have h2 := mul_le_mul_of_nonneg_left hh hε.le
  have h3 := mul_lt_mul_of_pos_left hbig hr
  linarith

section
variable {P : Par} {η1 η2 η3 XA XB : ℝ × ℝ → ℝ} {α c : ℝ} {p : ℝ × ℝ}

lemma s3_HH_eq (P : Par) (XA XB : ℝ × ℝ → ℝ) :
    HH P XA XB = fun q => (P.kA/2)*(XA q*XA q) + (P.kB/2)*(XB q*XB q) := by
  funext q; unfold HH; ring

lemma s3_HH_facts (G : Gen) (hA : C2 XA p) (hB : C2 XB p) :
    DW (HH P XA XB) p = P.kA*XA p*DW XA p + P.kB*XB p*DW XB p ∧
    Dy (HH P XA XB) p = P.kA*XA p*Dy XA p + P.kB*XB p*Dy XB p ∧
    G.L (HH P XA XB) p = P.kA*XA p*G.L XA p + P.kB*XB p*G.L XB p
      + (P.kA*G.vsq XA p + P.kB*G.vsq XB p)/2 := by
  have cA : C2 (fun q => XA q*XA q) p := hA.mul hA
  have cB : C2 (fun q => XB q*XB q) p := hB.mul hB
  have cA' : C2 (fun q => (P.kA/2)*(XA q*XA q)) p := contDiffAt_const.mul cA
  have cB' : C2 (fun q => (P.kB/2)*(XB q*XB q)) p := contDiffAt_const.mul cB
  rw [s3_HH_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [DW_add cA'.diff cB'.diff, DW_mul (differentiableAt_const _) cA.diff,
      DW_mul (differentiableAt_const _) cB.diff, DW_mul hA.diff hA.diff, DW_mul hB.diff hB.diff,
      DW_const, DW_const]
    ring
  · rw [Dy_add cA'.diff cB'.diff, Dy_mul (differentiableAt_const _) cA.diff,
      Dy_mul (differentiableAt_const _) cB.diff, Dy_mul hA.diff hA.diff, Dy_mul hB.diff hB.diff,
      Dy_const, Dy_const]
    ring
  · rw [Gen.L_add cA' cB', Gen.L_cmul _ cA, Gen.L_cmul _ cB, Gen.L_mul hA hA, Gen.L_mul hB hB]
    unfold Gen.vsq; ring

lemma s3_L_inv (G : Gen) (hp : p ∈ pos) : G.L (fun q => q.2⁻¹) p = G.δ/p.2 := by
  have hW : 0 < p.2 := hp
  rw [Gen.L_snd (inv_ev hp) (inv_two hp)]
  field_simp; ring

/-- What a maximum of `N/W - ψ - ε h/W` says: two first-order conditions and the generator. -/
lemma s3_at_max (G : Gen) {N : ℝ × ℝ → ℝ} (hN : C2 N p) (hp : p ∈ pos) {ψ ψ' ψ'' h h' h'' : ℝ → ℝ} {ε : ℝ}
    (d1 : ∀ y, HasDerivAt ψ (ψ' y) y) (d2 : ∀ y, HasDerivAt ψ' (ψ'' y) y)
    (e1 : ∀ y, HasDerivAt h (h' y) y) (e2 : ∀ y, HasDerivAt h' (h'' y) y)
    (cψ : C2 (fun q : ℝ × ℝ => ψ q.1) p) (ch : C2 (fun q : ℝ × ℝ => h q.1) p)
    (hm : IsLocalMax (fun q => N q*q.2⁻¹ + ((-1)*ψ q.1 + (-ε)*(h q.1*q.2⁻¹))) p) :
    p.2*DW N p = N p - ε*h p.1 ∧ Dy N p = p.2*ψ' p.1 + ε*h' p.1 ∧
    G.δ*(N p - ε*h p.1) + G.L N p - (N p - ε*h p.1)*G.sq p - p.2*(G.σ*ψ' p.1)*G.η3 p
      - p.2*(-(G.lam*(p.1 - G.m))*ψ' p.1 + G.σ^2/2*ψ'' p.1)
      - ε*(-(G.lam*(p.1 - G.m))*h' p.1 + G.σ^2/2*h'' p.1) ≤ 0 := by
  have hW : 0 < p.2 := hp
  have ci := inv_c2 hp
  have c1 : C2 (fun q => N q*q.2⁻¹) p := hN.mul ci
  have c2 : C2 (fun q : ℝ × ℝ => (-1)*ψ q.1) p := contDiffAt_const.mul cψ
  have c3 : C2 (fun q : ℝ × ℝ => h q.1*q.2⁻¹) p := ch.mul ci
  have c4 : C2 (fun q : ℝ × ℝ => (-ε)*(h q.1*q.2⁻¹)) p := contDiffAt_const.mul c3
  have c5 : C2 (fun q : ℝ × ℝ => (-1)*ψ q.1 + (-ε)*(h q.1*q.2⁻¹)) p := c2.add c4
  have cg := c1.add c5
  have g1 := G.L_le_zero_of_max cg hm
  obtain ⟨o1, o2, -⟩ := second_order_max cg hm
  have o1' : N p*0 + p.2⁻¹*Dy N p + ((-1)*ψ' p.1 + ψ p.1*0
      + ((-ε)*(h p.1*0 + p.2⁻¹*h' p.1) + (h p.1*p.2⁻¹)*0)) = 0 := by
    refine Eq.trans ?_ o1
    rw [Dy_add c1.diff c5.diff, Dy_add c2.diff c4.diff, Dy_mul (differentiableAt_const _) cψ.diff,
      Dy_mul (differentiableAt_const _) c3.diff, Dy_mul hN.diff ci.diff, Dy_mul ch.diff ci.diff,
      Dy_inv hp, Dy_fst (d1 p.1), Dy_fst (e1 p.1), Dy_const, Dy_const]
  have o2' : N p*(-(p.2^2)⁻¹) + p.2⁻¹*DW N p + ((-1)*0 + ψ p.1*0
      + ((-ε)*(h p.1*(-(p.2^2)⁻¹) + p.2⁻¹*0) + (h p.1*p.2⁻¹)*0)) = 0 := by
    refine Eq.trans ?_ o2
    rw [DW_add c1.diff c5.diff, DW_add c2.diff c4.diff, DW_mul (differentiableAt_const _) cψ.diff,
      DW_mul (differentiableAt_const _) c3.diff, DW_mul hN.diff ci.diff, DW_mul ch.diff ci.diff,
      DW_inv hp, DW_fst (d1 p.1), DW_fst (e1 p.1), DW_const, DW_const]
  have f1 : Dy N p = p.2*ψ' p.1 + ε*h' p.1 := by
    field_simp at o1'; linear_combination o1'
  have f2 : p.2*DW N p = N p - ε*h p.1 := by
    field_simp at o2'; linear_combination o2'
  refine ⟨f2, f1, ?_⟩
  rw [Gen.L_add c1 c5, Gen.L_add c2 c4, Gen.L_cmul _ cψ, Gen.L_cmul _ c3, Gen.L_mul hN ci,
    Gen.L_mul ch ci, s3_L_inv G hp, Gen.L_fst d1 d2, Gen.L_fst e1 e2] at g1
  unfold Gen.v1 Gen.v2 Gen.v3 at g1
  rw [Dy_inv hp, DW_inv hp, Dy_fst (e1 p.1), DW_fst (e1 p.1), f1] at g1
  have f3 : DW N p = (N p - ε*h p.1)/p.2 := by field_simp; linear_combination f2
  rw [f3] at g1
  have g2 := mul_le_mul_of_nonneg_left g1 hW.le
  refine (le_of_eq ?_).trans (g2.trans_eq (mul_zero _))
  unfold Gen.sq
  generalize Gen.L G N p = LN
  field_simp
  ring

end

end KX
