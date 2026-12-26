import MV.T3TwoLift
import MV.T3TwoCont
import MV.T3TwoNum

/-!
Medrano and Vives (2001), market orders, three rounds: the linear equilibrium is not unique.
With `τθ = 1/576`, `τu = τε = 1`, `ρ = 1/4`, `μ = 1/2`, `γ = 1/50` there are at least three.
Here `e = 576` and `N = 48 < 2√(1+e)`: with two rounds these parameters give exactly one
equilibrium for every `γ` in `(0,1)`.
-/

open Set

namespace MVT2

/-- The first round is `t = 1/10`: the residual is positive. -/
lemma Psi_p : 0 < Psi 48 576 (1/50) (1/10) := by
  have hN : (0:ℝ) ≤ 48 := by norm_num
  have he : (0:ℝ) < 576 := by norm_num
  have hD : (48:ℝ)^2 ≤ 4*576 := by norm_num
  have hγ : (0:ℝ) < 1/50 := by norm_num
  have hγ1 : (1:ℝ)/50 < 1 := by norm_num
  have ht : (1:ℝ)/10 < 1 := by norm_num
  obtain ⟨s1, s2⟩ := yy_sign hN he hD hγ hγ1 ht
  obtain ⟨y0, y1, -, -, -⟩ := yy_spec hN he hD hγ hγ1 ht
  have hN2 := Nn_nonneg hN (1/10)
  have he2 := En_pos he ht
  have hS : (Nn 48 (1/10))^2 = 10368/5 := by rw [Nn_sq ht]; norm_num
  have hE : En 576 (1/10) = 2592/5 := by unfold En; norm_num
  set y := yy 48 576 (1/50) (1/10)
  have b1 : 1/440 ≤ y := by
    by_contra hh
    have := s2 (1/440) (not_le.mp hh) (by norm_num)
    have := Phi_pos_of (g := 1/50/(1-1/50)) (c₀ := 9955/10000) (z₀ := 5404/10000)
      (H₀ := 2021/100000) hN2 he2 (y := 1/440) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hS, hE]; norm_num) (by rw [hS, hE]; norm_num) (by norm_num) (by norm_num)
    linarith
  have b2 : y ≤ 1/425 := by
    by_contra hh
    have := s1 (1/425) (by norm_num) (not_le.mp hh)
    have := Phi_neg_of (g := 1/50/(1-1/50)) (c₀ := 994/1000) (z₀ := 5405/10000)
      (H₀ := 2055/100000) hN2 he2 (y := 1/425) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hS, hE]; norm_num) (by rw [hS, hE]; norm_num) (by norm_num) (by norm_num)
    linarith
  have c2 : cc (Nn 48 (1/10)) (En 576 (1/10)) y ≤ 9956/10000 := by
    refine cc_le_of hN2 he2 y0 y1 (by norm_num) ?_
    rw [hS, hE]
    nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr b1)]
  have c1 : cc 48 576 (1/10) ≤ 25/100 :=
    cc_le_of hN he (by norm_num) ht (by norm_num) (by norm_num)
  have r1 : (316/1000:ℝ) ≤ √(1/10) := Real.le_sqrt_of_sq_le (by norm_num)
  have r2 : (998/1000:ℝ) ≤ √(1-y) := Real.le_sqrt_of_sq_le (by linarith)
  have r3 : √y ≤ 486/10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have r4 := Real.sqrt_nonneg y
  have c10 := cc_nonneg hN he (show (0:ℝ) < 1/10 by norm_num)
  have m1 : (44/10000*(998/1000):ℝ) ≤ (1-cc (Nn 48 (1/10)) (En 576 (1/10)) y)*√(1-y) :=
    mul_le_mul (by linarith) r2 (by norm_num) (by linarith)
  have m2 : (316/1000*(1-1/10)*(44/10000*(998/1000)):ℝ) ≤
      √(1/10)*(1-1/10)*((1-cc (Nn 48 (1/10)) (En 576 (1/10)) y)*√(1-y)) :=
    mul_le_mul (by linarith) m1 (by norm_num) (by positivity)
  have m3 : √y*(1+cc 48 576 (1/10)-2*(1/10)) ≤ 486/10000*(1+25/100-2*(1/10)) :=
    mul_le_mul r3 (by linarith) (by linarith) (by norm_num)
  unfold Psi
  linarith

/-- The first round is `t = 1/4`: the residual is negative. -/
lemma Psi_q : Psi 48 576 (1/50) (1/4) < 0 := by
  have hN : (0:ℝ) ≤ 48 := by norm_num
  have he : (0:ℝ) < 576 := by norm_num
  have hD : (48:ℝ)^2 ≤ 4*576 := by norm_num
  have hγ : (0:ℝ) < 1/50 := by norm_num
  have hγ1 : (1:ℝ)/50 < 1 := by norm_num
  have ht : (1:ℝ)/4 < 1 := by norm_num
  obtain ⟨s1, s2⟩ := yy_sign hN he hD hγ hγ1 ht
  obtain ⟨y0, y1, -, cl, -⟩ := yy_spec hN he hD hγ hγ1 ht
  have hN2 := Nn_nonneg hN (1/4)
  have he2 := En_pos he ht
  have hS : (Nn 48 (1/4))^2 = 1728 := by rw [Nn_sq ht]; norm_num
  have hE : En 576 (1/4) = 432 := by unfold En; norm_num
  set y := yy 48 576 (1/50) (1/4)
  have b1 : 1/425 ≤ y := by
    by_contra hh
    have := s2 (1/425) (not_le.mp hh) (by norm_num)
    have := Phi_pos_of (g := 1/50/(1-1/50)) (c₀ := 9987/10000) (z₀ := 5439/10000)
      (H₀ := 2027/100000) hN2 he2 (y := 1/425) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hS, hE]; norm_num) (by rw [hS, hE]; norm_num) (by norm_num) (by norm_num)
    linarith
  have b2 : y ≤ 1/410 := by
    by_contra hh
    have := s1 (1/410) (by norm_num) (not_le.mp hh)
    have := Phi_neg_of (g := 1/50/(1-1/50)) (c₀ := 9985/10000) (z₀ := 5440/10000)
      (H₀ := 206/10000) hN2 he2 (y := 1/410) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hS, hE]; norm_num) (by rw [hS, hE]; norm_num) (by norm_num) (by norm_num)
    linarith
  have c2 : 9984/10000 ≤ cc (Nn 48 (1/4)) (En 576 (1/4)) y := by
    refine le_cc_of hN2 he2 y0 y1 (by norm_num) ?_
    rw [hS, hE]
    nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr b2)]
  have c1 : 14/100 ≤ cc 48 576 (1/4) :=
    le_cc_of hN he (by norm_num) ht (by norm_num) (by norm_num)
  have r1 : √(1/4:ℝ) ≤ 1/2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have r2 : √(1-y) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have r3 : 485/10000 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
  have m1 : (1-cc (Nn 48 (1/4)) (En 576 (1/4)) y)*√(1-y) ≤ 16/10000*1 :=
    mul_le_mul (by linarith) r2 (Real.sqrt_nonneg _) (by norm_num)
  have m2 : √(1/4)*(1-1/4)*((1-cc (Nn 48 (1/4)) (En 576 (1/4)) y)*√(1-y)) ≤
      1/2*(1-1/4)*(16/10000*1) :=
    mul_le_mul (by linarith) m1
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
  have m3 : 485/10000*(1+14/100-2*(1/4)) ≤ √y*(1+cc 48 576 (1/4)-2*(1/4)) :=
    mul_le_mul r3 (by linarith) (by norm_num) (Real.sqrt_nonneg _)
  unfold Psi
  linarith

/-- **Three rounds, market orders: three linear equilibria for the same parameters.** They
differ in `lam 1 * A 1`, the share of the first round in the precision. -/
theorem three_equilibria :
    ∃ E₁ E₂ E₃ : LinearEquilibrium 3 (1/576) 1 1 (1/4) (1/2) (1/50),
      E₁.lam 1*E₁.A 1 < 1/10 ∧
      (1/10 < E₂.lam 1*E₂.A 1 ∧ E₂.lam 1*E₂.A 1 < 1/4) ∧
      1/4 < E₃.lam 1*E₃.A 1 ∧
      ¬ E₁.Same E₂ ∧ ¬ E₁.Same E₃ ∧ ¬ E₂.Same E₃ := by
  have hN : (0:ℝ) ≤ 48 := by norm_num
  have he : (0:ℝ) < 576 := by norm_num
  have hD : (48:ℝ)^2 ≤ 4*576 := by norm_num
  have hγ : (0:ℝ) < 1/50 := by norm_num
  have hγ1 : (1:ℝ)/50 < 1 := by norm_num
  obtain ⟨E, E0, E1, hE⟩ := exists_end hN he
  have p0 := Psi_zero hN he hD hγ hγ1
  have p1 := Psi_p
  have p2 := Psi_q
  have p3 := Psi_end hN he hD hγ hγ1 E0 E1 hE
  have hqE : 1/4 < E := by
    by_contra hh
    have := cc_nonneg hN he E0
    linarith [not_lt.mp hh]
  have hc := Psi_cont hN he hD hγ hγ1 E1
  obtain ⟨u, u1, u2⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/10 by norm_num)
    (hc.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨p0.le, p1.le⟩
  obtain ⟨v, v1, v2⟩ := intermediate_value_Icc' (show (1:ℝ)/10 ≤ 1/4 by norm_num)
    (hc.mono (Icc_subset_Icc (by norm_num) hqE.le)) ⟨p2.le, p1.le⟩
  obtain ⟨w, w1, w2⟩ := intermediate_value_Icc hqE.le
    (hc.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨p2.le, p3.le⟩
  have u0 : 0 < u := lt_of_le_of_ne u1.1 (by rintro rfl; linarith)
  have u3 : u < 1/10 := lt_of_le_of_ne u1.2 (by rintro rfl; linarith)
  have v0 : 1/10 < v := lt_of_le_of_ne v1.1 (by rintro rfl; linarith)
  have v3 : v < 1/4 := lt_of_le_of_ne v1.2 (by rintro rfl; linarith)
  have w0 : 1/4 < w := lt_of_le_of_ne w1.1 (by rintro rfl; linarith)
  have w3 : w < 1 := w1.2.trans_lt E1
  have hNp : nOf (1/576) 1 1 (1/4) (1/2) = 48 := by
    unfold nOf
    rw [show (1:ℝ)/(1/576) = 24^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hep : eOf (1/576) 1 = 576 := by unfold eOf; norm_num
  have lift : ∀ t, 0 < t → t < 1 → Psi 48 576 (1/50) t = 0 →
      ∃ F : LinearEquilibrium 3 (1/576) 1 1 (1/4) (1/2) (1/50), F.lam 1*F.A 1 = t := by
    intro t t0 t1 ht
    have hd := Psi_dom hN he hD hγ hγ1 t0 t1 ht
    have hc1 : cc 48 576 t < 1 := by
      rw [cc_lt_one hN he t0 t1]; nlinarith [sq_nonneg (1-576*t)]
    refine lift_pt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hγ hγ1 hNp hep t0 t1 hc1 hd (yy_spec hN he hD hγ hγ1 t1) ?_
    unfold Psi Nn En at ht
    linarith
  obtain ⟨F₁, h1⟩ := lift u u0 (by linarith) u2
  obtain ⟨F₂, h2⟩ := lift v (by linarith) (by linarith) v2
  obtain ⟨F₃, h3⟩ := lift w (by linarith) w3 w2
  have diff : ∀ F G : LinearEquilibrium 3 (1/576) 1 1 (1/4) (1/2) (1/50),
      F.lam 1*F.A 1 < G.lam 1*G.A 1 → ¬ F.Same G := by
    intro F G h hS
    obtain ⟨a, -, -, b, -⟩ := hS.2 1 le_rfl (by norm_num)
    rw [a, b] at h; exact lt_irrefl _ h
  exact ⟨F₁, F₂, F₃, by linarith, ⟨by linarith, by linarith⟩, by linarith,
    diff _ _ (by linarith), diff _ _ (by linarith), diff _ _ (by linarith)⟩

/-- The uniqueness half of the conjecture fails with three rounds. -/
theorem not_unique_three :
    ∃ E F : LinearEquilibrium 3 (1/576) 1 1 (1/4) (1/2) (1/50), ¬ E.Same F := by
  obtain ⟨E, F, -, -, -, -, h, -, -⟩ := three_equilibria
  exact ⟨E, F, h⟩

end MVT2

#print axioms MVT2.three_equilibria
#print axioms MVT2.not_unique_three
