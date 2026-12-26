import XW.Identities

/-!
PROOF.md, Step 2: `|X| ≤ |y| + c`, with a smooth majorant of `y⁺`.
-/

open Filter Topology Set

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ}

/-- A function that is not positive near the edge and positive somewhere has a positive local
maximum. -/
lemma exists_max {g : ℝ × ℝ → ℝ} (hc : ContinuousOn g pos) {R δ M : ℝ} (hδ : 0 < δ)
    (hout : ∀ p ∈ pos, (R < |p.1| ∨ p.2 < δ ∨ M < p.2) → g p ≤ 0)
    {p₀ : ℝ × ℝ} (h0 : p₀ ∈ pos) (hg : 0 < g p₀) :
    ∃ p ∈ pos, 0 < g p ∧ IsLocalMax g p := by
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc δ M with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKp : K ⊆ pos := fun p hp => hδ.trans_le hp.2.1
  have hin : ∀ p ∈ pos, p ∉ K → g p ≤ 0 := by
    intro p hp hpK
    apply hout p hp
    by_contra hh
    push Not at hh
    obtain ⟨a, b, c⟩ := hh
    exact hpK ⟨abs_le.mp a, b, c⟩
  have h0K : p₀ ∈ K := by by_contra h; linarith [hin p₀ h0 h]
  obtain ⟨p, hpK, hmax⟩ := hKc.exists_isMaxOn ⟨p₀, h0K⟩ (hc.mono hKp)
  have hgp : 0 < g p := hg.trans_le (hmax h0K)
  refine ⟨p, hKp hpK, hgp, ?_⟩
  filter_upwards [pos_nhds (hKp hpK)] with q hq
  by_cases hqK : q ∈ K
  · exact hmax hqK
  · exact (hin q hq hqK).trans hgp.le

/-- The penalty `(1 + y²)^(m+1)`. -/
lemma pen_deriv (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (1+y^2)^(m+1)) (2*(m+1)*y*(1+y^2)^m) y := by
  have h := (((hasDerivAt_pow 2 y).const_add 1).pow (m+1))
  refine h.congr_deriv ?_
  push_cast; simp; ring

lemma pen_deriv2 (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2*(m+1)*y*(1+y^2)^m)
      (2*(m+1)*(1+y^2)^m + 2*(m+1)*y*(m*(1+y^2)^(m-1)*(2*y))) y := by
  have h := (((hasDerivAt_id y).const_mul (2*((m:ℝ)+1))).mul
    (((hasDerivAt_pow 2 y).const_add 1).pow m))
  refine h.congr_deriv ?_
  simp

/-- The generator on the penalty is bounded above. -/
lemma pen_bound (m : ℕ) {l s : ℝ} (hl : 0 < l) (hs : 0 < s) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ,
    -(l*y)*(2*(m+1)*y*(1+y^2)^m)
      + s^2/2*(2*(m+1)*(1+y^2)^m + 2*(m+1)*y*(m*(1+y^2)^(m-1)*(2*y))) ≤ K := by
  set B := s^2*(1+2*m)/(2*l) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(m+1)*(s^2*(1+2*m))*(1+B)^m, by positivity, fun y => ?_⟩
  have ht : 0 < 1+y^2 := by positivity
  have h1 : (m:ℝ)*(y^2*(1+y^2)^(m-1)) ≤ m*(1+y^2)^m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Nat.add_sub_cancel, pow_succ (1+y^2) j]
      nlinarith [pow_pos ht j]
  have h2 : -(l*y)*(2*(m+1)*y*(1+y^2)^m)
      + s^2/2*(2*(m+1)*(1+y^2)^m + 2*(m+1)*y*(m*(1+y^2)^(m-1)*(2*y)))
      ≤ (m+1)*(1+y^2)^m*(s^2*(1+2*m) - 2*l*y^2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*s^2*((m:ℝ)+1))
    nlinarith
  refine h2.trans ?_
  have h3 : 2*l*B = s^2*(1+2*m) := by rw [hB]; field_simp
  rcases le_or_gt B (y^2) with h | h
  · have : s^2*(1+2*m) - 2*l*y^2 ≤ 0 := by
      rw [← h3]; nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*l)]
    have h4 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ ((m:ℝ)+1)*(1+y^2)^m) this
    exact h4.trans (by positivity)
  · have h4 : (1+y^2)^m ≤ (1+B)^m := pow_le_pow_left₀ ht.le (by linarith) m
    have h5 : s^2*(1+2*m) - 2*l*y^2 ≤ s^2*(1+2*m) := by
      have : 0 ≤ 2*l*y^2 := by positivity
      linarith
    calc _ ≤ ((m:ℝ)+1)*(1+y^2)^m*(s^2*(1+2*m)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = ((m:ℝ)+1)*(s^2*(1+2*m))*(1+y^2)^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The smooth majorant of `y⁺`. -/
noncomputable def phi (m d y : ℝ) : ℝ := (y+√(y^2+m^2))/2 + d

lemma root_pos {m : ℝ} (hm : 0 < m) (y : ℝ) : 0 < √(y^2+m^2) := Real.sqrt_pos.mpr (by positivity)

lemma root_deriv {m : ℝ} (hm : 0 < m) (y : ℝ) :
    HasDerivAt (fun y => √(y^2+m^2)) (y/√(y^2+m^2)) y := by
  have h := ((hasDerivAt_pow 2 y).add_const (m^2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := root_pos hm y
  norm_num; field_simp

lemma root_deriv2 {m : ℝ} (hm : 0 < m) (y : ℝ) :
    HasDerivAt (fun y => y/√(y^2+m^2)) (m^2/√(y^2+m^2)^3) y := by
  have hq := root_pos hm y
  have h := (hasDerivAt_id y).div (root_deriv hm y) hq.ne'
  refine h.congr_deriv ?_
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ y^2+m^2)
  simp only [id]
  field_simp
  rw [h2]; ring

/-- The inequality that makes `phi` a majorant. -/
lemma phi_ineq {l r σ m d Y x : ℝ} (hl : 0 < l) (hr : 0 < r) (hm : 0 < m) (hbig : phi m d Y < x) :
    r*d - (l*m/2 + σ^2/(4*m)) ≤ -((l+r)*Y) + r*x + l*Y*((1+Y/√(Y^2+m^2))/2)
      - σ^2/2*(m^2/√(Y^2+m^2)^3/2) := by
  have hqY' : |Y| ≤ √(Y^2+m^2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  unfold phi at hbig
  have hq0 : 0 < √(Y^2+m^2) := root_pos hm Y
  have hq2 : √(Y^2+m^2)^2 = Y^2+m^2 := Real.sq_sqrt (by positivity)
  have hqm : m ≤ √(Y^2+m^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Y])
  have hqY := abs_le.mp hqY'
  generalize √(Y^2+m^2) = q at *
  have f1 : m^2/q^3/2 ≤ 1/(2*m) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : m^3 ≤ q^3 := pow_le_pow_left₀ hm.le hqm 3
    nlinarith
  have f2 : Y*(1-Y/q) ≤ m := by
    have e : Y*(1-Y/q) = Y*(q-Y)/q := by field_simp
    rw [e, div_le_iff₀ hq0]
    rcases le_or_gt Y 0 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ q-Y)
      have := mul_pos hm hq0
      linarith
    · have h1 : (q-Y)*(q+Y) = m^2 := by linear_combination hq2
      have h2 : q-Y ≤ m := by nlinarith
      nlinarith
  have f3 : σ^2/2*(m^2/q^3/2) ≤ σ^2/(4*m) := by
    calc _ ≤ σ^2/2*(1/(2*m)) := mul_le_mul_of_nonneg_left f1 (by positivity)
      _ = _ := by field_simp; ring
  have f6 := mul_le_mul_of_nonneg_left (by linarith [hqY.2] : Y + d ≤ x) hr.le
  have f7 := mul_le_mul_of_nonneg_left f2 hl.le
  have e1 : l*Y*((1+Y/q)/2) = l*Y - l*(Y*(1-Y/q))/2 := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- Step 2, on both sides at once: `s = 1` or `s = -1`. -/
theorem step2_side (hP : P.Admissible) (hX : Equilibrium P X) {m d s : ℝ} (hm : 0 < m)
    (hd : P.lam*m/2 + P.σy^2/(4*m) < P.r*d) (hs : s^2 = 1) :
    ∀ p ∈ pos, s*X p ≤ phi m d (s*p.1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, h0, hlt⟩ := hcon
  have hl := hP.lam
  have hr := hP.r
  have hσ := hP.σy
  have hk := hP.k
  have hsa : |s| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hd0 : 0 < d := by
    have : 0 < P.r*d := lt_trans (by positivity) hd
    exact (pos_iff_pos_of_mul_pos this).mp hr
  have habs : ∀ y : ℝ, |y| ≤ √(y^2+m^2) := fun y => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hphi : ∀ y, y ≤ phi m d y ∧ 0 < phi m d y := fun y => by
    have h1 := abs_le.mp (habs y)
    unfold phi; constructor <;> linarith [h1.1, h1.2]
  obtain ⟨C, N, hG⟩ := hX.growth
  obtain ⟨K, hK0, hK⟩ := pen_bound N hl hσ
  set μ := P.r*d - (P.lam*m/2 + P.σy^2/(4*m)) with hμ
  have hμ0 : 0 < μ := by linarith
  have ht0 : 0 < (1+p₀.1^2)^(N+1) := by positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ*K < μ ∧
      δ*(1+p₀.1^2)^(N+1) < s*X p₀ - phi m d (s*p₀.1) := by
    have a1 : 0 < s*X p₀ - phi m d (s*p₀.1) := by linarith
    refine ⟨min (μ/(2*(K+1))) ((s*X p₀ - phi m d (s*p₀.1))/(2*(1+p₀.1^2)^(N+1))),
      by positivity, ?_, ?_⟩
    · calc _ ≤ μ/(2*(K+1))*K := mul_le_mul_of_nonneg_right (min_le_left _ _) hK0
        _ < μ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    · calc _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
        _ = (s*X p₀ - phi m d (s*p₀.1))/2 := by field_simp
        _ < _ := by linarith
  have ph1 : ∀ y, HasDerivAt (fun y => phi m d (s*y)) (s*((1+s*y/√((s*y)^2+m^2))/2)) y := by
    intro y
    have h1 : HasDerivAt (fun y => s*y) s y := by simpa using (hasDerivAt_id y).const_mul s
    have h2 : HasDerivAt (phi m d) ((1+s*y/√((s*y)^2+m^2))/2) (s*y) :=
      (((hasDerivAt_id (s*y)).add (root_deriv hm (s*y))).div_const 2).add_const d
    exact (h2.comp y h1).congr_deriv (by ring)
  have ph2 : ∀ y, HasDerivAt (fun y => s*((1+s*y/√((s*y)^2+m^2))/2))
      (m^2/√((s*y)^2+m^2)^3/2) y := by
    intro y
    have h1 : HasDerivAt (fun y => s*y) s y := by simpa using (hasDerivAt_id y).const_mul s
    have h2 := (((root_deriv2 hm (s*y)).const_add 1).div_const 2).const_mul s
    refine (h2.comp y h1).congr_deriv ?_
    linear_combination (m^2/√((s*y)^2+m^2)^3/2)*hs
  have cphi : ContDiff ℝ 2 (fun q : ℝ × ℝ => phi m d (s*q.1)) := by
    unfold phi
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ => √((s*q.1)^2+m^2)) :=
      ContDiff.sqrt (by fun_prop) (fun q => by positivity)
    fun_prop
  have cpen : ContDiff ℝ 2 (fun q : ℝ × ℝ => (1+q.1^2)^(N+1)) := by fun_prop
  set g : ℝ × ℝ → ℝ := fun q => s*X q + ((-1)*phi m d (s*q.1) + (-δ)*(1+q.1^2)^(N+1)) with hg
  have cont : ContinuousOn g pos :=
    (hX.smooth.continuousOn.const_smul s).add
      ((cphi.continuous.const_smul (-1:ℝ)).add
        (cpen.continuous.const_smul (-δ))).continuousOn
  set R := |C|/δ + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; have : 0 ≤ |C|/δ := by positivity
                         linarith
  obtain ⟨w₁, hw₁, hz⟩ := hX.zero R δ hδ
  obtain ⟨M, hinf⟩ := hX.infinity R δ hδ
  have one_le : ∀ y : ℝ, 1 ≤ (1+y^2)^(N+1) := fun y => one_le_pow₀ (by nlinarith [sq_nonneg y])
  have sX : ∀ q, s*X q ≤ |X q| := fun q => by
    calc s*X q ≤ |s*X q| := le_abs_self _
      _ = |X q| := by rw [abs_mul, hsa, one_mul]
  obtain ⟨p, hp, hgp, hmax⟩ := exists_max (g := g) cont hw₁ (R := R) (M := M) (by
    intro q hq hcase
    have hph := hphi (s*q.1)
    have h1 := mul_le_mul_of_nonneg_left (one_le q.1) hδ.le
    simp only [hg]
    by_cases hqR : R < |q.1|
    · have h2 := (sX q).trans (hG q hq)
      have h3 : |C| ≤ δ*(1+q.1^2) := by
        have : |C|/δ ≤ q.1^2 := by
          rw [← sq_abs]; nlinarith
        rw [div_le_iff₀ hδ] at this; linarith
      have h4 : C*(1+q.1^2)^N ≤ δ*(1+q.1^2)^(N+1) := by
        rw [pow_succ (1+q.1^2) N]
        have := mul_le_mul_of_nonneg_right ((le_abs_self C).trans h3)
          (by positivity : 0 ≤ (1+q.1^2)^N)
        linarith
      linarith [hph.2]
    · have hqR' := not_lt.mp hqR
      rcases hcase with h | h | h
      · exact absurd h hqR
      · have := (sX q).trans (hz q hq hqR' h).le
        linarith [hph.2]
      · have h5 := hinf q hq hqR' h
        have h6 : s*(X q - q.1) ≤ |X q - q.1| := by
          calc s*(X q - q.1) ≤ |s*(X q - q.1)| := le_abs_self _
            _ = _ := by rw [abs_mul, hsa, one_mul]
        linarith [hph.1]) h0 (by simp only [hg]; linarith)
  have cX := hX.c2 hp
  have g1 := gen_le_zero_of_max P X
    ((contDiffAt_const.mul cX).add ((contDiffAt_const.mul cphi.contDiffAt).add
      (contDiffAt_const.mul cpen.contDiffAt))) hmax
  rw [gen_add P X (contDiffAt_const.mul cX) ((contDiffAt_const.mul cphi.contDiffAt).add
      (contDiffAt_const.mul cpen.contDiffAt)),
    gen_add P X (contDiffAt_const.mul cphi.contDiffAt) (contDiffAt_const.mul cpen.contDiffAt),
    gen_cmul P X s cX, gen_cmul P X (-1) cphi.contDiffAt, gen_cmul P X (-δ) cpen.contDiffAt,
    gen_X hP hX hp, gen_fst P X ph1 ph2,
    gen_fst P X (pen_deriv N) (pen_deriv2 N)] at g1
  have hKp := mul_le_mul_of_nonneg_left (hK p.1) hδ.le
  have hW : 0 < p.2 := hp
  -- the position is on the side `s`
  have hpen : 0 < δ*(1+p.1^2)^(N+1) := by positivity
  have hbig : phi m d (s*p.1) < s*X p := by simp only [hg] at hgp; linarith
  have hxpos : 0 < s*X p := (hphi _).2.trans hbig
  have hprof : 0 ≤ s*(X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k) := by
    have : s*(X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k)
        = s*X p/p.2*((sD P X p)^2+(sy P X p)^2)/P.k := by ring
    rw [this]; positivity
  have f := phi_ineq (σ := P.σy) hl hr hm hbig
  have e1 : P.lam*p.1*(s*((1+s*p.1/√((s*p.1)^2+m^2))/2))
      = P.lam*(s*p.1)*((1+s*p.1/√((s*p.1)^2+m^2))/2) := by ring
  linarith

/-- Step 2, with `c = m/2 + d`. -/
theorem step2 (hP : P.Admissible) (hX : Equilibrium P X) {m d : ℝ} (hm : 0 < m)
    (hd : P.lam*m/2 + P.σy^2/(4*m) < P.r*d) : ∀ p ∈ pos, |X p| ≤ |p.1| + (m/2+d) := by
  intro p hp
  have hb : ∀ y : ℝ, phi m d y ≤ |y| + (m/2+d) := by
    intro y
    have : √(y^2+m^2) ≤ |y|+m := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs y, abs_nonneg y, mul_nonneg (abs_nonneg y) hm.le]
    unfold phi; linarith [le_abs_self y]
  have h1 := (step2_side hP hX hm hd (s := 1) (by norm_num) p hp).trans (hb _)
  have h2 := (step2_side hP hX hm hd (s := -1) (by norm_num) p hp).trans (hb _)
  rw [abs_mul] at h1 h2
  norm_num at h1 h2
  rw [abs_le]; constructor <;> linarith

end XW
