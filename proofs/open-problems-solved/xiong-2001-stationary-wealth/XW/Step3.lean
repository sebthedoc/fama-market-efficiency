import XW.Step2

/-!
PROOF.md, Step 3: `|X/W| ≤ a (√(y²+c²)+c)` with `a = 2k(λ+r)/σ_F²`, for all wealth, also near zero.
The penalty is `ε (σ_y²/r + y²)/W`.
-/

open Filter Topology Set

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ}

/-- The majorant of the position per unit of wealth. -/
noncomputable def psi (a c y : ℝ) : ℝ := a*(√(y^2+c^2)+c)

lemma psi_deriv (a : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (psi a c) (a*(y/√(y^2+c^2))) y :=
  ((root_deriv hc y).add_const c).const_mul a

lemma psi_deriv2 (a : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun y => a*(y/√(y^2+c^2))) (a*(c^2/√(y^2+c^2)^3)) y :=
  (root_deriv2 hc y).const_mul a

lemma psi_facts {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    a*(|y|+c) ≤ psi a c y ∧ 2*a*c ≤ psi a c y ∧ |a*(y/√(y^2+c^2))| ≤ a ∧
      0 ≤ y*(a*(y/√(y^2+c^2))) ∧ a*(c^2/√(y^2+c^2)^3) ≤ a/c := by
  have hq0 := root_pos hc y
  have hqy : |y| ≤ √(y^2+c^2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hqc : c ≤ √(y^2+c^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  unfold psi
  generalize √(y^2+c^2) = q at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · nlinarith
  · rw [abs_mul, abs_of_pos ha, abs_div, abs_of_pos hq0]
    exact mul_le_of_le_one_right ha.le ((div_le_one hq0).mpr hqy)
  · have : y*(a*(y/q)) = a*(y^2/q) := by ring
    rw [this]; positivity
  · rw [div_eq_mul_inv a c]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hc]
    have : c^3 ≤ q^3 := pow_le_pow_left₀ hc.le hqc 3
    linarith

/-- The amplified diffusion term beats the drift of supply. `n` is `s X/W`, `w = W ψ'`, `t = ε h'`. -/
lemma core {k sF sy' lr n A v w t : ℝ} (hk : 0 < k) (hF : 0 < sF)
    (hs : k^2*sy'^2 ≤ 2*sF^2) (hn : 0 < n) (hA : 1 ≤ A) (hw : |w| ≤ 1)
    (hv : lr*v ≤ n*sF^2/(2*k)) :
    0 ≤ n*(A/k)*(sF^2 + k^2*sy'^2*((1-t-w)*(1-t))) - lr*v := by
  have h1 : -(1/4) ≤ (1-t-w)*(1-t) := by
    have : w^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg w) hw
    nlinarith [sq_nonneg (1-t-w/2)]
  have h2 : sF^2/2 ≤ sF^2 + k^2*sy'^2*((1-t-w)*(1-t)) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ k^2*sy'^2)
    linarith
  have h3 : n*sF^2/(2*k) ≤ n*(A/k)*(sF^2/2) := by
    have e : n*(A/k)*(sF^2/2) = n*sF^2/(2*k)*A := by field_simp
    rw [e]; exact le_mul_of_one_le_right (by positivity) hA
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ n*(A/k))
  linarith

/-- What the first-order conditions give at the maximum. -/
lemma foc {s x xy xw W e h h' z : ℝ} (hW : 0 < W) (hs : s^2 = 1)
    (h1 : s*(x*0 + W⁻¹*xy) + (-1*z + -e*(h*0 + W⁻¹*h')) = 0)
    (h2 : s*(x*(-(W^2)⁻¹) + W⁻¹*xw) + (-1*0 + -e*(h*(-(W^2)⁻¹) + W⁻¹*0)) = 0) :
    xy = s*(W*z + e*h') ∧ x*xw = (s*x)*((s*x) - e*h)/W := by
  constructor
  · field_simp at h1
    linear_combination s*h1 - xy*hs
  · field_simp at h2 ⊢
    linear_combination (s*x)*h2 - (x*W*xw)*hs

set_option maxHeartbeats 1000000 in
/-- Step 3, on both sides at once: `s = 1` or `s = -1`. -/
theorem step3_side (hP : P.Admissible) (hX : Equilibrium P X) {c a s : ℝ} (hc : 0 < c)
    (hc1 : P.σy^2 ≤ 4*P.r*c^2) (hsig : P.k^2*P.σy^2 ≤ 2*P.σF^2)
    (ha : a = 2*P.k*(P.lam+P.r)/P.σF^2)
    (hb : ∀ p ∈ pos, |X p| ≤ |p.1| + c) (hs : s^2 = 1) :
    ∀ p ∈ pos, s*(X p*p.2⁻¹) ≤ psi a c p.1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, h0, hlt⟩ := hcon
  have hl := hP.lam
  have hr := hP.r
  have hσ := hP.σy
  have hk := hP.k
  have hF := hP.σF
  have hρ := hP.ρ
  have ha0 : 0 < a := by rw [ha]; positivity
  have hsa : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have sX : ∀ q, s*X q ≤ |X q| := fun q => by
    calc s*X q ≤ |s*X q| := le_abs_self _
      _ = |X q| := by rw [abs_mul, hsa, one_mul]
  set K := P.σy^2/P.r with hK
  have hK0 : 0 < K := by positivity
  have hW0 : 0 < p₀.2 := h0
  have hh0 : 0 < K + p₀.1^2 := by positivity
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0,
      ε*((K+p₀.1^2)*p₀.2⁻¹) < s*(X p₀*p₀.2⁻¹) - psi a c p₀.1 := by
    have a1 : 0 < s*(X p₀*p₀.2⁻¹) - psi a c p₀.1 := by linarith
    refine ⟨(s*(X p₀*p₀.2⁻¹) - psi a c p₀.1)/(2*((K+p₀.1^2)*p₀.2⁻¹)), by positivity, ?_⟩
    have a2 : 0 < (K+p₀.1^2)*p₀.2⁻¹ := by positivity
    generalize (K+p₀.1^2)*p₀.2⁻¹ = z at *
    generalize s*(X p₀*p₀.2⁻¹) - psi a c p₀.1 = u at *
    have : u/(2*z)*z = u/2 := by field_simp
    rw [this]; linarith
  have cpsi : ContDiff ℝ 2 (fun q : ℝ × ℝ => psi a c q.1) := by
    unfold psi
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ => √(q.1^2+c^2)) :=
      ContDiff.sqrt (by fun_prop) (fun q => by positivity)
    fun_prop
  have ch : ContDiff ℝ 2 (fun q : ℝ × ℝ => K+q.1^2) := by fun_prop
  have hd1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => K+y^2) (2*y) y := fun y => by
    simpa using (hasDerivAt_pow 2 y).const_add K
  have hd2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2*y) ((fun _ => (2:ℝ)) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (2:ℝ)
  have cinv : ContinuousOn (fun q : ℝ × ℝ => q.2⁻¹) pos :=
    continuous_snd.continuousOn.inv₀ (fun q hq => ne_of_gt hq)
  set g : ℝ × ℝ → ℝ := fun q => s*(X q*q.2⁻¹) + ((-1)*psi a c q.1 + (-ε)*((K+q.1^2)*q.2⁻¹)) with hg
  have cont : ContinuousOn g pos :=
    (continuousOn_const.mul (hX.smooth.continuousOn.mul cinv)).add
      ((continuousOn_const.mul cpsi.continuous.continuousOn).add
        (continuousOn_const.mul (ch.continuous.continuousOn.mul cinv)))
  -- `g ≤ 0` as soon as `s X ≤ W ψ + ε h`
  have small : ∀ q ∈ pos, s*X q ≤ q.2*psi a c q.1 + ε*(K+q.1^2) → g q ≤ 0 := by
    intro q hq h
    have hW : 0 < q.2 := hq
    have e : g q = (s*X q - (q.2*psi a c q.1 + ε*(K+q.1^2)))*q.2⁻¹ := by
      simp only [hg]; field_simp; ring
    rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have psi0 : ∀ y, 0 < psi a c y := fun y =>
    lt_of_lt_of_le (by positivity) (psi_facts ha0 hc y).2.1
  have large : ∀ q ∈ pos, 1/a ≤ q.2 → g q ≤ 0 := by
    intro q hq h
    apply small q hq
    have h1 := (sX q).trans (hb q hq)
    have h2 := mul_le_mul h (psi_facts ha0 hc q.1).1 (by positivity) (le_of_lt hq)
    have h3 : 1/a*(a*(|q.1|+c)) = |q.1|+c := by field_simp
    have h4 : 0 < ε*(K+q.1^2) := by positivity
    linarith
  set R := (1+c)/ε + 1 with hR
  obtain ⟨w₁, hw₁, hz⟩ := hX.zero R (ε*K) (by positivity)
  obtain ⟨p, hp, hgp, hmax⟩ := exists_max (g := g) cont hw₁ (R := R) (M := 1/a) (by
    intro q hq hcase
    have hWp := mul_pos (show 0 < q.2 from hq) (psi0 q.1)
    by_cases hqR : R < |q.1|
    · apply small q hq
      have h1 := (sX q).trans (hb q hq)
      have h0' : 0 ≤ (1+c)/ε := by positivity
      have h2 : 1 ≤ |q.1| := by linarith
      have h3 : 1+c ≤ ε*|q.1| := by
        have : (1+c)/ε ≤ |q.1| := by linarith
        rw [div_le_iff₀ hε] at this; linarith
      have h4 : (1+c)*|q.1| ≤ ε*q.1^2 := by
        rw [← sq_abs]; nlinarith
      have h5 : 0 < ε*K := by positivity
      nlinarith
    · rcases hcase with h | h | h
      · exact absurd h hqR
      · apply small q hq
        have := (sX q).trans (hz q hq (not_lt.mp hqR) h).le
        have h5 : 0 ≤ ε*q.1^2 := by positivity
        linarith
      · exact large q hq h.le) h0 (by simp only [hg]; linarith)
  have hW : 0 < p.2 := hp
  have hWa : p.2 < 1/a := by
    by_contra h; exact absurd (large p hp (not_lt.mp h)) (not_le.mpr hgp)
  have cX := hX.c2 hp
  have cn := cX.mul (inv_c2 hp)
  have chd := (ch.contDiffAt (x := p)).mul (inv_c2 hp)
  have cps := cpsi.contDiffAt (x := p)
  have c1 : C2 (fun q => s*(X q*q.2⁻¹)) p := contDiffAt_const.mul cn
  have c2' : C2 (fun q : ℝ × ℝ => (-1)*psi a c q.1) p := contDiffAt_const.mul cps
  have c3 : C2 (fun q : ℝ × ℝ => (-ε)*((K+q.1^2)*q.2⁻¹)) p := contDiffAt_const.mul chd
  have c23 : C2 (fun q : ℝ × ℝ => (-1)*psi a c q.1 + (-ε)*((K+q.1^2)*q.2⁻¹)) p := c2'.add c3
  have cg : C2 g p := c1.add c23
  have g1 := gen_le_zero_of_max P X cg hmax
  obtain ⟨o1, o2, -⟩ := second_order_max cg hmax
  have g1' : gen P X g p = s*gen P X (fun q => X q*q.2⁻¹) p
      + ((-1)*gen P X (fun q => psi a c q.1) p
        + (-ε)*gen P X (fun q => (K+q.1^2)*q.2⁻¹) p) := by
    simp only [hg]
    rw [gen_add P X c1 c23, gen_add P X c2' c3, gen_cmul P X s cn,
      gen_cmul P X (-1) cps, gen_cmul P X (-ε) chd]
  have Dcm : ∀ (b : ℝ) {f : ℝ × ℝ → ℝ}, C2 f p → Dy (fun q => b*f q) p = b*Dy f p := by
    intro b f hf
    rw [Dy_mul (differentiableAt_const b) hf.diff, Dy_const]; ring
  have Wcm : ∀ (b : ℝ) {f : ℝ × ℝ → ℝ}, C2 f p → DW (fun q => b*f q) p = b*DW f p := by
    intro b f hf
    rw [DW_mul (differentiableAt_const b) hf.diff, DW_const]; ring
  have o1' : s*(X p*0 + p.2⁻¹*Dy X p) + (-1*(a*(p.1/√(p.1^2+c^2)))
      + -ε*((K+p.1^2)*0 + p.2⁻¹*(2*p.1))) = 0 := by
    refine Eq.trans ?_ o1; simp only [hg]
    rw [Dy_add c1.diff c23.diff, Dy_add c2'.diff c3.diff, Dcm s cn, Dcm (-1) cps,
      Dcm (-ε) chd, Dy_mul cX.diff (inv_c2 hp).diff, Dy_mul (ch.contDiffAt.differentiableAt
      (by norm_num)) (inv_c2 hp).diff, Dy_inv hp, Dy_fst (psi_deriv a hc p.1), Dy_fst (hd1 p.1)]
  have o2' : s*(X p*(-(p.2^2)⁻¹) + p.2⁻¹*DW X p) + (-1*0
      + -ε*((K+p.1^2)*(-(p.2^2)⁻¹) + p.2⁻¹*0)) = 0 := by
    refine Eq.trans ?_ o2; simp only [hg]
    rw [DW_add c1.diff c23.diff, DW_add c2'.diff c3.diff, Wcm s cn, Wcm (-1) cps,
      Wcm (-ε) chd, DW_mul cX.diff (inv_c2 hp).diff, DW_mul (ch.contDiffAt.differentiableAt
      (by norm_num)) (inv_c2 hp).diff, DW_inv hp, DW_fst (psi_deriv a hc p.1), DW_fst (hd1 p.1)]
  obtain ⟨hXy, hXW⟩ := foc hW hs o1' o2'
  rw [g1', gen_n hP hX hp, gen_fst P X (psi_deriv a hc) (psi_deriv2 a hc),
    gen_h_div hd1 hd2 ch.contDiffAt hp] at g1
  obtain ⟨p1, p2, p3, p4, p5⟩ := psi_facts ha0 hc p.1
  have hψ0 := psi0 p.1
  obtain ⟨hA0, hA1⟩ := hX.amp hp
  have hn : psi a c p.1 + ε*(K+p.1^2)/p.2 < s*X p/p.2 := by
    have : g p = s*X p/p.2 - (psi a c p.1 + ε*(K+p.1^2)/p.2) := by
      simp only [hg]; field_simp; ring
    linarith
  have hεh : 0 < ε*(K+p.1^2)/p.2 := by positivity
  have hxe : 0 < s*X p - ε*(K+p.1^2) := by
    have e : (s*X p - ε*(K+p.1^2))/p.2 = s*X p/p.2 - ε*(K+p.1^2)/p.2 := by ring
    have : 0 < (s*X p - ε*(K+p.1^2))/p.2 := by rw [e]; linarith
    exact (div_pos_iff_of_pos_right hW).mp this
  have hx0 : 0 < s*X p := by
    have : 0 < ε*(K+p.1^2) := by positivity
    linarith
  have hA : 1 ≤ XW.amp P X p := by
    have h1 : 0 ≤ X p*DW X p := by rw [hXW]; positivity
    have h2 : 0 ≤ XW.amp P X p*(P.k*(X p*DW X p)) := by positivity
    linarith
  have hsyv : sy P X p = -(P.k*P.σy*(1 - Dy X p)*XW.amp P X p) := rfl
  have hsbv : sb P X p = XW.amp P X p*(P.σF^2 + P.k^2*P.σy^2*(1 - Dy X p)) := by
    unfold sb; rw [hsyv]; unfold sD; ring
  have hw : |s*(p.2*(a*(p.1/√(p.1^2+c^2))))| ≤ 1 := by
    rw [abs_mul, hsa, one_mul, abs_mul, abs_of_pos hW]
    calc _ ≤ p.2*a := mul_le_mul_of_nonneg_left p3 hW.le
      _ ≤ 1/a*a := mul_le_mul_of_nonneg_right hWa.le ha0.le
      _ = 1 := by field_simp
  have hdrift : (P.lam+P.r)*(s*p.1) ≤ (s*X p/p.2)*P.σF^2/(2*P.k) := by
    have h1 : s*p.1 ≤ |p.1|+c := by
      calc s*p.1 ≤ |s*p.1| := le_abs_self _
        _ = |p.1| := by rw [abs_mul, hsa, one_mul]
        _ ≤ _ := by linarith
    have h2 : a*(|p.1|+c) ≤ s*X p/p.2 := by linarith
    have h3 : (P.lam+P.r)*(|p.1|+c) = a*(|p.1|+c)*P.σF^2/(2*P.k) := by
      rw [ha]; field_simp
    calc _ ≤ (P.lam+P.r)*(|p.1|+c) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a*(|p.1|+c)*P.σF^2/(2*P.k) := h3
      _ ≤ _ := by gcongr
  have hcore := core (t := s*(ε*(2*p.1))) (w := s*(p.2*(a*(p.1/√(p.1^2+c^2)))))
    hk hF hsig (div_pos hx0 hW) hA hw hdrift
  have hU : 1 - s*(ε*(2*p.1)) - s*(p.2*(a*(p.1/√(p.1^2+c^2)))) = 1 - Dy X p := by
    rw [hXy]; ring
  rw [hU] at hcore
  -- the rest is positive
  have r1 : P.σy^2/2*(a*(c^2/√(p.1^2+c^2)^3)) ≤ 2*a*c*P.r := by
    calc _ ≤ P.σy^2/2*(a/c) := mul_le_mul_of_nonneg_left p5 (by positivity)
      _ ≤ (4*P.r*c^2)/2*(a/c) := by gcongr
      _ = _ := by field_simp; ring
  have r2 : 2*a*c*P.r < P.ρ*psi a c p.1 := by
    have h1 : 2*a*c*P.r ≤ psi a c p.1*P.r := mul_le_mul_of_nonneg_right p2 hr.le
    nlinarith
  have r3 := mul_lt_mul_of_pos_left hn (hr.trans hρ)
  have r4 : P.r*K = P.σy^2 := by rw [hK]; field_simp
  have r5 : 0 ≤ ε*((P.r+2*P.lam)*p.1^2)/p.2 := by positivity
  have r6 := mul_nonneg hl.le p4
  have key : s*(P.ρ*(X p/p.2) + (X p/p.2*sb P X p/P.k - (P.lam+P.r)*p.1)/p.2)
      + ((-1)*(-(P.lam*p.1)*(a*(p.1/√(p.1^2+c^2))) + P.σy^2/2*(a*(c^2/√(p.1^2+c^2)^3)))
        + (-ε)*(((P.ρ-P.r)*(K+p.1^2) - P.lam*p.1*(2*p.1) + P.σy^2/2*2
          - P.σy*(X p/p.2)*sy P X p*(2*p.1))/p.2))
      = (s*X p/p.2*(XW.amp P X p/P.k)*(P.σF^2 + P.k^2*P.σy^2*((1 - Dy X p)*(1 - s*(ε*(2*p.1)))))
          - (P.lam+P.r)*(s*p.1))/p.2
        + (P.ρ*(s*X p/p.2) - P.ρ*(ε*(K+p.1^2)/p.2)
          + P.lam*(p.1*(a*(p.1/√(p.1^2+c^2)))) - P.σy^2/2*(a*(c^2/√(p.1^2+c^2)^3))
          + ε*((P.r+2*P.lam)*p.1^2)/p.2) := by
    rw [hsbv, hsyv]
    generalize p.1/√(p.1^2+c^2) = z1
    generalize c^2/√(p.1^2+c^2)^3 = z2
    generalize Dy X p = xy
    generalize XW.amp P X p = A
    linear_combination (norm := (field_simp; ring)) (ε/p.2)*r4
      + (X p/p.2*A*P.k*P.σy^2*(1-xy)*(2*ε*p.1)/p.2)*hs
  have hq : 0 ≤ (s*X p/p.2*(XW.amp P X p/P.k)*(P.σF^2 + P.k^2*P.σy^2*((1 - Dy X p)
      *(1 - s*(ε*(2*p.1))))) - (P.lam+P.r)*(s*p.1))/p.2 := div_nonneg hcore hW.le
  simp only [key] at g1
  linarith

/-- Step 3. -/
theorem step3 (hP : P.Admissible) (hX : Equilibrium P X) {c : ℝ} (hc : 0 < c)
    (hc1 : P.σy^2 ≤ 4*P.r*c^2) (hs : P.k^2*P.σy^2 ≤ 2*P.σF^2)
    (hb : ∀ p ∈ pos, |X p| ≤ |p.1| + c) :
    ∀ p ∈ pos, |X p/p.2| ≤ 2*P.k*(P.lam+P.r)/P.σF^2*(√(p.1^2+c^2)+c) := by
  intro p hp
  have h1 := step3_side hP hX hc hc1 hs rfl hb (s := 1) (by norm_num) p hp
  have h2 := step3_side hP hX hc hc1 hs rfl hb (s := -1) (by norm_num) p hp
  unfold psi at h1 h2
  rw [div_eq_mul_inv, abs_le]; constructor <;> linarith

end XW
