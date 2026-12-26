import Mathlib
/-! Goldstein and Yang (2022), scalar part. -/
open Real Filter Topology Set
namespace GoldsteinYang

/-- The threshold for `1 - rho^2`. -/
noncomputable def c0 : ℝ := (359 - 35 * √105) / 128

lemma sq105 : √105 * √105 = 105 := by norm_num
lemma r105_lo : (10.2469 : ℝ) < √105 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma r105_hi : √105 < (10.247 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma c0_pos : 0 < c0 := by unfold c0; nlinarith [r105_hi]
lemma c0_lt : c0 < 1 := by unfold c0; nlinarith [r105_lo]

/-- The number where the bound is attained. -/
noncomputable def s0 : ℝ := (11 + √105) / 2
lemma s0_eq : s0 ^ 2 = 11 * s0 - 4 := by unfold s0; nlinarith [sq105]
lemma s0_lo : (10.6 : ℝ) < s0 := by unfold s0; nlinarith [r105_lo]
lemma s0_attained : s0 - 7 = c0 * ((s0 + 1) ^ 2 * (s0 - 1)) := by
  unfold s0 c0
  have h := sq105
  have h3 : √105 ^ 3 = 105 * √105 := by rw [pow_succ, pow_two, h]
  have h4 : √105 ^ 4 = 105 * 105 := by nlinarith
  ring_nf
  have h2 : √105 ^ 2 = 105 := by rw [pow_two, h]
  rw [h2, h3, h4]; ring

/-- Condition (*) of the proof. -/
lemma star {a s : ℝ} (ha : c0 ≤ a) (hs : 1 < s) : s - 7 ≤ a * ((s + 1) ^ 2 * (s - 1)) := by
  have h1 : 0 < (s + 1) ^ 2 * (s - 1) := by have : 0 < s - 1 := by linarith
                                            positivity
  have h2 : s - 7 ≤ c0 * ((s + 1) ^ 2 * (s - 1)) := by
    have e : c0 * ((s + 1) ^ 2 * (s - 1)) - (s - 7) =
        c0 * (s - s0) ^ 2 * (s + 1 + 2 * s0) := by
      have k1 := s0_attained
      have k2 := s0_eq
      have hc := c0_pos
      -- tangency
      have k3 : c0 * (3 * s0 ^ 2 + 2 * s0 - 1) = 1 := by
        unfold s0 c0; have h := sq105
        have h3 : √105 ^ 3 = 105 * √105 := by rw [pow_succ, pow_two, h]
        have h2 : √105 ^ 2 = 105 := by rw [pow_two, h]
        ring_nf; rw [h2, h3]; ring
      linear_combination (-1 : ℝ) * k1 + (s - s0) * k3
    have : 0 ≤ c0 * (s - s0) ^ 2 * (s + 1 + 2 * s0) := by
      have := s0_lo; have := c0_pos
      have h5 : 0 < s + 1 + 2 * s0 := by linarith
      positivity
    linarith
  nlinarith

/-- The heart of the uniqueness proof: `H' > 0`, cleared of denominators. -/
lemma core {T q x E s : ℝ} (hT : 0 < T) (hq : 0 < q) (hx : 0 < x) (hs : 1 < s)
    (hsN : 3 * q + T = T * s ^ 2) (hE : (E - 1) * (s - 1) < 6) :
    0 < T * (x + q) ^ 2 + x * q * (3 * x + q - E * q) := by
  have h1 : 3 * q = T * (s - 1) * (s + 1) := by linarith [show T * (s-1)*(s+1) = T * s^2 - T by ring]
  have h2 : (E - 1) * q < 2 * T * (1 + s) := by
    have : 3 * ((E - 1) * q) = T * (s + 1) * ((E - 1) * (s - 1)) := by
      linear_combination (E - 1) * h1
    have h3 : T * (s + 1) * ((E - 1) * (s - 1)) < T * (s + 1) * 6 :=
      mul_lt_mul_of_pos_left hE (by positivity)
    linarith
  have h4 : 0 < x * q * (2 * T * (1 + s) - (E - 1) * q) := by
    apply mul_pos (by positivity); linarith
  have h5 : T * (x + q) ^ 2 + x * q * (3 * x + q - E * q)
      = T * (x * s - q) ^ 2 + x * q * (2 * T * (1 + s) - (E - 1) * q) := by
    linear_combination x ^ 2 * hsN
  rw [h5]; positivity

/-- The bound on the elasticity. -/
lemma elast_bound {a tth tdel T q s : ℝ} (ha : c0 ≤ a) (hth : 0 < tth) (hd : 0 < tdel)
    (hT : tth + tdel < T) (hq : 0 < q) (hs : 1 < s) (hsN : 3 * q + T = T * s ^ 2) :
    (4 * q / ((tth + q) * (1 + a * (tth + q) / tdel)) - 2 - 1) * (s - 1) < 6 := by
  have ha0 : 0 < a := lt_of_lt_of_le c0_pos ha
  have hT0 : 0 < T := by linarith
  have hs1 : 0 < s - 1 := by linarith
  set N := (s ^ 2 - 1) / 3 with hN
  have hN0 : 0 < N := by rw [hN]; nlinarith
  have hqN : q = N * T := by rw [hN]; linarith
  have h1 : 1 + a * N < 1 + a * (tth + q) / tdel := by
    have : N < (tth + q) / tdel := by
      rw [lt_div_iff₀ hd, hqN]; nlinarith
    have := mul_lt_mul_of_pos_left this ha0
    rw [mul_div_assoc]; linarith
  have h2 : 4 * q / ((tth + q) * (1 + a * (tth + q) / tdel)) < 4 / (1 + a * N) := by
    have p1 : 0 < 1 + a * N := by positivity
    rw [div_lt_div_iff₀ (by positivity) p1]
    have : q * (1 + a * N) < (tth + q) * (1 + a * (tth + q) / tdel) := by
      apply mul_lt_mul'' (by linarith) h1 hq.le p1.le
    linarith
  have h3 : 4 / (1 + a * N) * (s - 1) ≤ 3 * (s + 1) := by
    have p1 : 0 < 1 + a * N := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ p1]
    have := star ha hs
    rw [hN]; nlinarith
  nlinarith [mul_lt_mul_of_pos_right h2 hs1]


/-! ## Two facts about `(m - L) (T + t m) = A` -/

/-- A solution always exists. -/
lemma sol_exists_gen (t : ℝ → ℝ) (hp : ∀ m, 0 < m → 0 < t m)
    (ht : ContinuousOn t (Ioi 0)) {T : ℝ} (hT : 0 < T) {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    ∃ m, L < m ∧ (m - L) * (T + t m) = A := by
  have hle : L ≤ L + A / T := by have : 0 < A / T := by positivity
                                 linarith
  have hcont : ContinuousOn (fun m => (m - L) * (T + t m))
      (Icc L (L + A / T)) := by
    have h2 : ContinuousOn t (Icc L (L + A / T)) :=
      ht.mono fun z hz => mem_Ioi.2 (hL.trans_le hz.1)
    fun_prop
  have := intermediate_value_Icc hle hcont
  obtain ⟨m, hm, h⟩ := this (show A ∈ _ by
    constructor
    · simp [hA.le]
    · have := hp _ (hL.trans_le hle)
      have h1 : A = A / T * T := by field_simp
      have h2 : 0 < A / T * t (L + A / T) := by positivity
      simp only [add_sub_cancel_left]; nlinarith)
  refine ⟨m, lt_of_le_of_ne hm.1 ?_, h⟩
  rintro rfl
  simp at h; linarith

/-- If `H` falls somewhere, suitable `L` and `A` give three solutions. -/
lemma three_gen (t : ℝ → ℝ) (hp : ∀ m, 0 < m → 0 < t m)
    (ht : ContinuousOn t (Ioi 0)) {T : ℝ} (hT : 0 < T) {m1 m2 : ℝ} (h1 : 0 < m1) (h12 : m1 < m2)
    (hf : m2 * (T + t m2) < m1 * (T + t m1)) :
    ∃ L A x y z : ℝ, 0 < L ∧ 0 < A ∧ L < x ∧ x < y ∧ y < z ∧
      ∀ w ∈ ({x, y, z} : Set ℝ), (w - L) * (T + t w) = A := by
  have h2 := h1.trans h12
  have p1 := hp _ h1
  have p2 := hp _ h2
  set f := fun L m => (m - L) * (T + t m) with hfdef
  obtain ⟨L, hL, hL1, hLf⟩ : ∃ L, 0 < L ∧ L < m1 ∧ f L m2 < f L m1 := by
    have t1 : Tendsto (fun L => f L m1 - f L m2) (𝓝[>] 0) (𝓝 (f 0 m1 - f 0 m2)) := by
      have : Continuous (fun L => f L m1 - f L m2) := by simp only [hfdef]; fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : 0 < f 0 m1 - f 0 m2 := by simp only [hfdef, sub_zero]; linarith
    have e1 := t1.eventually (lt_mem_nhds t2)
    have e2 : ∀ᶠ L in 𝓝[>] (0:ℝ), L < m1 := (gt_mem_nhds h1).filter_mono nhdsWithin_le_nhds
    obtain ⟨L, ⟨h, h'⟩, h''⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨L, h'', h', by linarith⟩
  set A := (f L m1 + f L m2) / 2 with hA
  have hf2 : 0 < f L m2 := by simp only [hfdef]; have : 0 < m2 - L := by linarith
                              positivity
  have hA0 : 0 < A := by linarith
  have hcont : ContinuousOn (f L) (Ici L) := by
    have h2 : ContinuousOn t (Ici L) := ht.mono fun z hz => mem_Ioi.2 (hL.trans_le hz)
    simp only [hfdef]; fun_prop
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo hL1.le (hcont.mono Icc_subset_Ici_self)
    (show A ∈ Ioo (f L L) (f L m1) from ⟨by simp only [hfdef, sub_self, zero_mul]; exact hA0, by linarith⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' h12.le
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hL1.le)))
    (show A ∈ Ioo (f L m2) (f L m1) from ⟨by linarith, by linarith⟩)
  have hAT : 0 < A / T := by positivity
  have p3 := hp _ (show 0 < m2 + A / T by positivity)
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo (show m2 ≤ m2 + A / T by linarith)
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (hL1.trans h12).le)))
    (show A ∈ Ioo (f L m2) (f L (m2 + A / T)) from ⟨by linarith, by
      simp only [hfdef]
      have q1 : A = A / T * T := by field_simp
      have q2 : 0 < m2 - L := by linarith
      have q3 : 0 < (m2 - L) * T := by positivity
      have q4 : 0 < (m2 + A / T - L) * t (m2 + A / T) := by
        apply mul_pos (by linarith) p3
      nlinarith⟩)
  refine ⟨L, A, x, y, z, hL, hA0, hx.1, hx.2.trans hy.1, hy.2.trans hz.1, ?_⟩
  rintro w (rfl | rfl | rfl)
  · exact ex
  · exact ey
  · exact ez

/-! ## The scalar functions -/
section scalar
variable (a tth tdel txi lamH c T : ℝ)

noncomputable def Wf (m : ℝ) : ℝ := tth + txi * m ^ 2
noncomputable def Vf (m : ℝ) : ℝ := a / tdel + 1 / Wf tth txi m
noncomputable def Mf (m : ℝ) : ℝ :=
  m * Vf a tth tdel txi m / lamH + txi * m ^ 2 / Wf tth txi m
/-- Price informativeness as a function of `m`. -/
noncomputable def tpf (m : ℝ) : ℝ :=
  txi * m ^ 2 * Mf a tth tdel txi lamH m ^ 2 /
    (c * (txi * m ^ 2) + Mf a tth tdel txi lamH m ^ 2)
noncomputable def Hf (m : ℝ) : ℝ := m * (T + tpf a tth tdel txi lamH c m)

variable {a tth tdel txi lamH c T}
variable (ha : 0 < a) (hth : 0 < tth) (hd : 0 < tdel) (hxi : 0 < txi) (hl : 0 < lamH) (hc : 0 ≤ c)
include hth hxi

lemma Wf_pos (m : ℝ) : 0 < Wf tth txi m := by unfold Wf; positivity

include ha hd
lemma Vf_pos (m : ℝ) : 0 < Vf a tth tdel txi m := by
  have := Wf_pos hth hxi m
  unfold Vf; positivity

include hl
lemma Mf_pos {m : ℝ} (hm : 0 < m) : 0 < Mf a tth tdel txi lamH m := by
  have := Wf_pos hth hxi m
  have := Vf_pos ha hth hd hxi m
  unfold Mf; positivity

include hc
lemma tpf_pos {m : ℝ} (hm : 0 < m) : 0 < tpf a tth tdel txi lamH c m := by
  have := Mf_pos ha hth hd hxi hl hm
  unfold tpf; positivity

omit hc in
lemma hasDerivAt_Mf {m : ℝ} (hm : 0 < m) :
    HasDerivAt (Mf a tth tdel txi lamH)
      ((Vf a tth tdel txi m - 2 * (txi * m ^ 2) / Wf tth txi m ^ 2) / lamH
        + 2 * txi * m * tth / Wf tth txi m ^ 2) m := by
  have hW := Wf_pos hth hxi m
  have dW : HasDerivAt (Wf tth txi) (2 * txi * m) m := by
    have := ((hasDerivAt_pow 2 m).const_mul txi).const_add tth
    refine this.congr_deriv ?_
    simp; ring
  have dV : HasDerivAt (Vf a tth tdel txi) (-(2 * txi * m) / Wf tth txi m ^ 2) m := by
    have := (dW.inv hW.ne').const_add (a / tdel)
    refine (this.congr_of_eventuallyEq ?_)
    filter_upwards with z; simp [Vf, one_div]
  have d1 := ((hasDerivAt_id m).mul dV).div_const lamH
  have d2 := (((hasDerivAt_pow 2 m).const_mul txi).div dW hW.ne')
  refine ((d1.add d2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with z; simp [Mf]
  · simp only [id]
    have e : Wf tth txi m = tth + txi * m ^ 2 := rfl
    field_simp
    rw [e]; push_cast; ring

/-- `H' > 0` above the threshold. -/
lemma Hf_deriv_pos (hac : c0 ≤ a) (hT : tth + tdel < T) {m : ℝ} (hm : 0 < m) :
    ∃ H', HasDerivAt (Hf a tth tdel txi lamH c T) H' m ∧ 0 < H' := by
  have hW := Wf_pos hth hxi m
  have hV := Vf_pos ha hth hd hxi m
  have hM := Mf_pos ha hth hd hxi hl hm
  have dM := hasDerivAt_Mf ha hth hd hxi hl hm
  have hT0 : 0 < T := by linarith
  set M' := (Vf a tth tdel txi m - 2 * (txi * m ^ 2) / Wf tth txi m ^ 2) / lamH
        + 2 * txi * m * tth / Wf tth txi m ^ 2 with hM'
  set M := Mf a tth tdel txi lamH m with hMdef
  set q := txi * m ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hD : 0 < c * q + M ^ 2 := by positivity
  have dq : HasDerivAt (fun z => txi * z ^ 2) (2 * txi * m) m := by
    refine ((hasDerivAt_pow 2 m).const_mul txi).congr_deriv ?_
    simp; ring
  have dt := (dq.mul (dM.pow 2)).div ((dq.const_mul c).add (dM.pow 2)) hD.ne'
  have dH := (hasDerivAt_id m).mul (dt.const_add T)
  refine ⟨T + q * M ^ 2 / (c * q + M ^ 2)
      + (2 * q * M ^ 4 + 2 * c * q ^ 2 * M * (m * M')) / (c * q + M ^ 2) ^ 2, ?_, ?_⟩
  · refine (dH.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with z; simp [Hf, tpf]
    · simp only [id, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.div_apply, ← hMdef, ← hq]
      field_simp
      rw [hq]; push_cast; ring
  · -- bound on m M'
    set P := m * Vf a tth tdel txi m / lamH with hP
    have hP0 : 0 < P := by positivity
    have hPM : P ≤ M := by
      have : 0 ≤ q / Wf tth txi m := by positivity
      have : M = P + q / Wf tth txi m := rfl
      linarith
    set E := 4 * q / ((tth + q) * (1 + a * (tth + q) / tdel)) - 2 with hE
    have eW : Wf tth txi m = tth + q := rfl
    have key : -2 * (m * M') ≤ P * E := by
      have h0 : 0 ≤ 2 * txi * m * tth / Wf tth txi m ^ 2 * m := by positivity
      have h1 : P * E = -2 * (m * ((Vf a tth tdel txi m - 2 * q / Wf tth txi m ^ 2) / lamH)) := by
        have eV : Vf a tth tdel txi m = (1 + a * (tth + q) / tdel) / (tth + q) := by
          rw [Vf, eW]; field_simp; ring
        have hz : 0 < tth + q := by positivity
        have hy : 0 < 1 + a * (tth + q) / tdel := by positivity
        rw [hP, hE, eV, eW]
        generalize 1 + a * (tth + q) / tdel = Y at *
        field_simp; ring
      rw [h1, hM']; nlinarith
    -- s
    set s := √(3 * q / T + 1) with hs
    have hs1 : 1 < s := by
      rw [hs, Real.lt_sqrt (by norm_num)]
      have : 0 < 3 * q / T := by positivity
      linarith
    have hsN : 3 * q + T = T * s ^ 2 := by
      rw [hs, Real.sq_sqrt (by positivity)]; field_simp
    have hEb := elast_bound (a := a) (tth := tth) (tdel := tdel) hac hth hd hT hq0 hs1 hsN
    rw [← hE] at hEb
    have main : 0 < T * (c * q + M ^ 2) ^ 2 + q * M ^ 2 * (c * q + M ^ 2)
        + (2 * q * M ^ 4 + 2 * c * q ^ 2 * M * (m * M')) := by
      rcases hc.eq_or_lt with h0 | hc0
      · rw [← h0]; simp only [zero_mul, zero_add, mul_zero, add_zero]; positivity
      · have hx : 0 < M ^ 2 / c := by positivity
        have hE' : (-2 * (m * M') / M - 1) * (s - 1) < 6 := by
          have hs' : 0 < s - 1 := by linarith
          rcases le_or_gt E 0 with h | h
          · have : -2 * (m * M') / M ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ hM.le
              nlinarith
            nlinarith
          · have : -2 * (m * M') / M ≤ E := by
              rw [div_le_iff₀ hM]; nlinarith
            nlinarith
        have := core hT0 hq0 hx hs1 hsN hE'
        have e : T * (c * q + M ^ 2) ^ 2 + q * M ^ 2 * (c * q + M ^ 2)
            + (2 * q * M ^ 4 + 2 * c * q ^ 2 * M * (m * M'))
            = c ^ 2 * (T * (M ^ 2 / c + q) ^ 2 + M ^ 2 / c * q *
              (3 * (M ^ 2 / c) + q - -2 * (m * M') / M * q)) := by
          field_simp; ring
        rw [e]; positivity
    have e2 : T + q * M ^ 2 / (c * q + M ^ 2)
      + (2 * q * M ^ 4 + 2 * c * q ^ 2 * M * (m * M')) / (c * q + M ^ 2) ^ 2
      = (T * (c * q + M ^ 2) ^ 2 + q * M ^ 2 * (c * q + M ^ 2)
        + (2 * q * M ^ 4 + 2 * c * q ^ 2 * M * (m * M'))) / (c * q + M ^ 2) ^ 2 := by
      field_simp
    rw [e2]; positivity

lemma Hf_strictMono (hac : c0 ≤ a) (hT : tth + tdel < T) :
    StrictMonoOn (Hf a tth tdel txi lamH c T) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro m hm
    obtain ⟨_, h, _⟩ := Hf_deriv_pos ha hth hd hxi hl hc hac hT hm
    exact h.continuousAt.continuousWithinAt
  · intro m hm
    rw [interior_Ioi] at hm
    obtain ⟨_, h, h'⟩ := Hf_deriv_pos ha hth hd hxi hl hc hac hT hm
    rwa [h.deriv]

lemma continuousOn_tpf : ContinuousOn (tpf a tth tdel txi lamH c) (Ioi 0) := by
  intro m hm
  have hM := Mf_pos ha hth hd hxi hl hm
  have dM := (hasDerivAt_Mf ha hth hd hxi hl hm).continuousAt
  have hm' : (0:ℝ) < m := hm
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun z => txi * z ^ 2) m := by fun_prop
  exact (h1.mul (dM.pow 2)).div ((continuousAt_const.mul h1).add (dM.pow 2))
    (show c * (txi * m ^ 2) + Mf a tth tdel txi lamH m ^ 2 ≠ 0 by positivity)

/-- At most one solution above the threshold. -/
lemma sol_unique (hac : c0 ≤ a) (hT : tth + tdel < T) {L A m n : ℝ} (hL : 0 < L)
    (hm : L < m) (hn : L < n)
    (e1 : (m - L) * (T + tpf a tth tdel txi lamH c m) = A)
    (e2 : (n - L) * (T + tpf a tth tdel txi lamH c n) = A) : m = n := by
  have key : ∀ m n, L < m → m < n → (m - L) * (T + tpf a tth tdel txi lamH c m) <
      (n - L) * (T + tpf a tth tdel txi lamH c n) := by
    intro m n hm hmn
    have m0 : 0 < m := hL.trans hm
    have n0 : 0 < n := m0.trans hmn
    have h := Hf_strictMono ha hth hd hxi hl hc hac hT (mem_Ioi.2 m0) (mem_Ioi.2 n0) hmn
    have r : ∀ z, 0 < z → (z - L) * (T + tpf a tth tdel txi lamH c z) =
        (1 - L / z) * Hf a tth tdel txi lamH c T z := by
      intro z hz; unfold Hf; field_simp
    rw [r m m0, r n n0]
    have p1 : 0 < 1 - L / m := by rw [sub_pos, div_lt_one m0]; exact hm
    have p2 : L / n < L / m := div_lt_div_of_pos_left hL m0 hmn
    have p3 : 0 < Hf a tth tdel txi lamH c T m := by
      have := tpf_pos ha hth hd hxi hl hc m0
      unfold Hf; have : 0 < T := by linarith
      positivity
    apply mul_lt_mul'' (by linarith) h p1.le p3.le
  rcases lt_trichotomy m n with h | h | h
  · have := key m n hm h; linarith
  · exact h
  · have := key n m hn h; linarith

/-- A solution always exists. -/
lemma sol_exists (hT : 0 < T) {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    ∃ m, L < m ∧ (m - L) * (T + tpf a tth tdel txi lamH c m) = A :=
  sol_exists_gen _ (fun _ h => tpf_pos ha hth hd hxi hl hc h)
    (continuousOn_tpf ha hth hd hxi hl hc) hT hL hA

/-- If `H` falls somewhere, suitable `L` and `A` give three solutions. -/
lemma three_of_fall (hT : 0 < T) {m1 m2 : ℝ} (h1 : 0 < m1) (h12 : m1 < m2)
    (hf : Hf a tth tdel txi lamH c T m2 < Hf a tth tdel txi lamH c T m1) :
    ∃ L A x y z : ℝ, 0 < L ∧ 0 < A ∧ L < x ∧ x < y ∧ y < z ∧
      ∀ w ∈ ({x, y, z} : Set ℝ), (w - L) * (T + tpf a tth tdel txi lamH c w) = A :=
  three_gen _ (fun _ h => tpf_pos ha hth hd hxi hl hc h)
    (continuousOn_tpf ha hth hd hxi hl hc) hT h1 h12 hf
end scalar

/-! ## Below the threshold the function falls somewhere -/

/-- The limit of `e * Mf` for the family of economies used below. -/
noncomputable def Me (a e y : ℝ) : ℝ := y * (a + 1 / (e + y ^ 2)) + e * y ^ 2 / (e + y ^ 2)
noncomputable def He (a k e y : ℝ) : ℝ :=
  y * (1 + 2 * e + k * y ^ 2 * Me a e y ^ 2 / (y ^ 2 + k * Me a e y ^ 2))

lemma Hf_family {a k e y : ℝ} (hk : 0 < k) (he : 0 < e) (ha : 0 < a) (hy : 0 < y) :
    e * Hf a 1 (1 / e) (1 / e) (e ^ 2) (1 / (k * e)) (1 + 1 + 1 / e) y = He a k e y := by
  have hM : Mf a 1 (1 / e) (1 / e) (e ^ 2) y = Me a e y / e := by
    unfold Mf Vf Wf Me; field_simp
  have hMe : 0 < Me a e y := by unfold Me; positivity
  unfold Hf tpf He
  rw [hM]
  generalize Me a e y = M at *
  field_simp
  ring

lemma fall_limit {a : ℝ} (ha : 0 < a) (hac : a < c0) :
    ∃ k y1 y2 : ℝ, 0 < k ∧ 0 < y1 ∧ y1 < y2 ∧ He a k 0 y2 < He a k 0 y1 := by
  have hs := s0_lo
  have hsq := s0_eq
  set s := s0 with hsdef
  have hN : 0 < (s ^ 2 - 1) / 3 := by nlinarith
  set y := √((s ^ 2 - 1) / 3) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hN
  have hy2 : y ^ 2 = (s ^ 2 - 1) / 3 := Real.sq_sqrt hN.le
  set k := (y ^ 2 / s) / (a * y + 1 / y) ^ 2 with hk
  have hu : 0 < a * y + 1 / y := by positivity
  have hs0 : 0 < s := by linarith
  have hk0 : 0 < k := by positivity
  -- the derivative at y
  have dMe : HasDerivAt (fun z => a * z + 1 / z) (a - 1 / y ^ 2) y := by
    have := ((hasDerivAt_id y).const_mul a).add (hasDerivAt_inv hy0.ne')
    refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with z; simp
    · simp; ring
  have d2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hD : 0 < y ^ 2 + k * (a * y + 1 / y) ^ 2 := by positivity
  have dX := (dMe.pow 2).const_mul k
  have dH := (hasDerivAt_id y).mul (((d2.mul dX).div (d2.add dX) hD.ne').const_add 1)
  set F := fun z => He a k 0 z with hF
  obtain ⟨F', dF, hF'⟩ : ∃ F', HasDerivAt F F' y ∧ F' < 0 := by
    refine ⟨_, dH.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds hy0] with z hz
      simp only [hF, He, Me, Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, id]
      have : z * (a + 1 / (0 + z ^ 2)) + 0 * z ^ 2 / (0 + z ^ 2) = a * z + 1 / z := by
        field_simp; ring
      rw [this]; ring
    · simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, id]
      have hu2 : k = (y ^ 2 / s) / (a * y + 1 / y) ^ 2 := hk
      have hr : y * (a - 1 / y ^ 2) / (a * y + 1 / y) = 1 - 2 / (1 + a * y ^ 2) := by
        field_simp; ring
      have hval : ∀ u d : ℝ, 0 < u → k = (y ^ 2 / s) / u ^ 2 →
          1 * (1 + y ^ 2 * (k * u ^ 2) / (y ^ 2 + k * u ^ 2)) +
          y * ((2 * y * (k * u ^ 2) + y ^ 2 * (k * (2 * u * d))) * (y ^ 2 + k * u ^ 2)
            - y ^ 2 * (k * u ^ 2) * (2 * y + k * (2 * u * d))) / (y ^ 2 + k * u ^ 2) ^ 2
          = 1 + y ^ 2 / (s + 1) + 2 * y ^ 2 / (s + 1) ^ 2
            + 2 * y ^ 2 * s * (y * d / u) / (s + 1) ^ 2 := by
        intro u d hu hk'
        rw [hk']; field_simp; ring
      have h1 := hval _ (a - 1 / y ^ 2) hu hu2
      rw [hr, hy2] at h1
      have h4 : 3 * (s + 1) / (s - 1) < 4 / (1 + a * ((s ^ 2 - 1) / 3)) := by
        have q1 : 0 < s - 1 := by linarith
        have q2 : 0 < 1 + a * ((s ^ 2 - 1) / 3) := by positivity
        rw [div_lt_div_iff₀ q1 q2]
        have q3 := s0_attained
        rw [← hsdef] at q3
        have q4 : 0 < (s + 1) ^ 2 * (s - 1) := by positivity
        have q5 := mul_lt_mul_of_pos_right hac q4
        nlinarith
      have h5 : 1 + (s ^ 2 - 1) / 3 / (s + 1) + 2 * ((s ^ 2 - 1) / 3) / (s + 1) ^ 2
            + 2 * ((s ^ 2 - 1) / 3) * s * (1 - 2 / (1 + a * ((s ^ 2 - 1) / 3))) / (s + 1) ^ 2
          = s * (s - 1) / (3 * (s + 1)) *
            (3 * (s + 1) / (s - 1) - 4 / (1 + a * ((s ^ 2 - 1) / 3))) := by
        have q1 : s - 1 ≠ 0 := by linarith
        have q2 : (4:ℝ) / (1 + a * ((s ^ 2 - 1) / 3)) = 2 * (2 / (1 + a * ((s ^ 2 - 1) / 3))) := by
          ring
        rw [q2]
        generalize 2 / (1 + a * ((s ^ 2 - 1) / 3)) = Z
        field_simp; ring
      have h6 : s * (s - 1) / (3 * (s + 1)) *
            (3 * (s + 1) / (s - 1) - 4 / (1 + a * ((s ^ 2 - 1) / 3))) < 0 := by
        have q1 : 0 < s - 1 := by linarith
        apply mul_neg_of_pos_of_neg (by positivity); linarith
      rw [← h5, ← h1] at h6
      refine lt_of_eq_of_lt ?_ h6
      push_cast
      rw [hy2.symm] 
      ring
  -- a fall next to y
  have hslope := hasDerivAt_iff_tendsto_slope.1 dF
  have h1 : ∀ᶠ z in 𝓝[>] y, slope F y z < 0 :=
    (hslope.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))).eventually (gt_mem_nhds hF')
  obtain ⟨z, hz, hz'⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨k, y, z, hk0, hy0, hz', ?_⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hz')] at hz
  simp only [hF] at hz; linarith

lemma continuousAt_He {a k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    ContinuousAt (fun e => He a k e y) 0 := by
  have h1 : ContinuousAt (fun e => Me a e y) 0 := by
    unfold Me
    have : (0:ℝ) + y ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  unfold He
  have : y ^ 2 + k * Me a 0 y ^ 2 ≠ 0 := by positivity
  fun_prop (disch := assumption)

/-- Below the threshold: a small `e` for which `H` falls. -/
lemma fall_exists {a : ℝ} (ha : 0 < a) (hac : a < c0) :
    ∃ k e y1 y2 : ℝ, 0 < k ∧ 0 < e ∧ 0 < y1 ∧ y1 < y2 ∧
      Hf a 1 (1 / e) (1 / e) (e ^ 2) (1 / (k * e)) (1 + 1 + 1 / e) y2 <
      Hf a 1 (1 / e) (1 / e) (e ^ 2) (1 / (k * e)) (1 + 1 + 1 / e) y1 := by
  obtain ⟨k, y1, y2, hk, h1, h12, hf⟩ := fall_limit ha hac
  have h2 := h1.trans h12
  have := ((continuousAt_He (a := a) hk h2).eventually_lt (continuousAt_He (a := a) hk h1) hf)
  obtain ⟨e, he, he0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have he0 : 0 < e := he0
  refine ⟨k, e, y1, y2, hk, he0, h1, h12, ?_⟩
  rw [← Hf_family hk he0 ha h1, ← Hf_family hk he0 ha h2] at he
  exact lt_of_mul_lt_mul_left he he0.le

/-! ## The economy and its linear equilibria (Definition 1 with the price (15)) -/
open MeasureTheory ProbabilityTheory

/-- The parameters of the article. `LamS, LamH` are the masses of the financial traders,
`gamS, gamH` their risk aversions; `t..` are precisions. -/
structure Economy where
  (LamS gamS LamH gamH beta h tth tdel teps txi tal teta tc : ℝ)
  (thbar cbar albar rho : ℝ)
  LamS_pos : 0 < LamS
  gamS_pos : 0 < gamS
  LamH_pos : 0 < LamH
  gamH_pos : 0 < gamH
  beta_pos : 0 < beta
  h_pos : 0 < h
  tth_pos : 0 < tth
  tdel_pos : 0 < tdel
  teps_pos : 0 < teps
  txi_pos : 0 < txi
  tal_pos : 0 < tal
  teta_pos : 0 < teta
  tc_pos : 0 < tc
  rho_sq : rho ^ 2 < 1

/-- The coefficients of `p = B0 + Bc c + Bth θ + Bal α + Bxi ξ`, equation (15). -/
@[ext] structure Price where
  (B0 Bc Bth Bal Bxi : ℝ)

/-- Expected CARA utility of a normally distributed wealth. -/
noncomputable def EU (g mean var : ℝ) : ℝ :=
  ∫ w, -Real.exp (-g * w) ∂(gaussianReal mean var.toNNReal)

lemma EU_eq (g mean : ℝ) {var : ℝ} (hv : 0 ≤ var) :
    EU g mean var = -Real.exp (-g * (mean - g * var / 2)) := by
  have h := congrFun (mgf_id_gaussianReal (μ := mean) (v := var.toNNReal)) (-g)
  simp only [mgf, id] at h
  rw [EU, integral_neg, h, Real.coe_toNNReal _ hv]
  congr 2; ring

lemma EU_le {g m1 v1 m2 v2 : ℝ} (hg : 0 < g) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    EU g m1 v1 ≤ EU g m2 v2 ↔ m1 - g * v1 / 2 ≤ m2 - g * v2 / 2 := by
  rw [EU_eq _ _ h1, EU_eq _ _ h2, neg_le_neg_iff, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

namespace Economy
variable (e : Economy)

noncomputable def lamS : ℝ := e.LamS / e.gamS
noncomputable def lamH : ℝ := e.LamH / e.gamH

/-- Spot price, equation (14) (Lemma 1 of the article). -/
def spot (θ δ c p : ℝ) : ℝ := θ + δ + e.h * c - e.h * p

/-- The futures price at a state of the world. -/
def price (B : Price) (θ α c ξ : ℝ) : ℝ :=
  B.B0 + B.Bc * c + B.Bth * θ + B.Bal * α + B.Bxi * ξ

/-- Bayes' rule for a producer: the mean of `θ` given her signal `s` and the price is
`k0 + ks s + kp (p - B0 - Bc c)` and the variance is `V`. The error has mean zero and is
uncorrelated with `s` and with the price; for normal variables this is the conditional law. -/
structure ProducerBelief (B : Price) (k0 ks kp V : ℝ) : Prop where
  mean : k0 + ks * e.thbar + kp * (B.Bth * e.thbar + B.Bal * e.albar) = e.thbar
  cov_s : 1 / e.tth - ks * (1 / e.tth + 1 / e.teps) - kp * (B.Bth / e.tth) = 0
  cov_p : B.Bth / e.tth - ks * (B.Bth / e.tth)
    - kp * (B.Bth ^ 2 / e.tth + B.Bal ^ 2 / e.tal + B.Bxi ^ 2 / e.txi) = 0
  var : V = 1 / e.tth - ks / e.tth - kp * (B.Bth / e.tth)

/-- Bayes' rule for a hedger, who knows `α` and the price: mean
`k0 + ka α + kp (p - B0 - Bc c)`, variance `V`. -/
structure HedgerBelief (B : Price) (k0 ka kp V : ℝ) : Prop where
  mean : k0 + ka * e.albar + kp * (B.Bth * e.thbar + B.Bal * e.albar) = e.thbar
  cov_a : ka / e.tal + kp * (B.Bal / e.tal) = 0
  cov_p : B.Bth / e.tth - ka * (B.Bal / e.tal)
    - kp * (B.Bth ^ 2 / e.tth + B.Bal ^ 2 / e.tal + B.Bxi ^ 2 / e.txi) = 0
  var : V = 1 / e.tth - kp * (B.Bth / e.tth)

/-- Definition 1 with a linear futures price. Producers choose production `x` and futures `dP`
((4), (5), cost (2)); speculators know `θ` (6); hedgers choose futures `dH` and the private
technology `ZH` (7); both markets clear, (8) and (9). The aggregate over producers is the mean
over the signal noise `ε`, as in the article. -/
def IsLinearEquilibrium (B : Price) : Prop :=
  ∃ (x dP dS dH ZH : ℝ → ℝ → ℝ → ℝ) (k0 ks kp V j0 ja jp U : ℝ),
    e.ProducerBelief B k0 ks kp V ∧ e.HedgerBelief B j0 ja jp U ∧
    -- (8) the spot market clears
    (∀ θ δ c p, θ + δ - e.spot θ δ c p =
      ∫ ε, x (θ + ε) c p ∂(gaussianReal 0 (1 / e.teps).toNNReal)) ∧
    -- (4), (5) producers
    (∀ s c p x' d',
      let μ := k0 + ks * s + kp * (p - B.B0 - B.Bc * c) + e.h * c - e.h * p
      EU e.beta (μ * x' - (c * x' + x' ^ 2 / (2 * e.h)) + (μ - p) * d')
          ((x' + d') ^ 2 * (V + 1 / e.tdel)) ≤
        EU e.beta (μ * x s c p - (c * x s c p + x s c p ^ 2 / (2 * e.h)) + (μ - p) * dP s c p)
          ((x s c p + dP s c p) ^ 2 * (V + 1 / e.tdel))) ∧
    -- (6) speculators
    (∀ θ c p d',
      let μ := θ + e.h * c - e.h * p
      EU e.gamS ((μ - p) * d') (d' ^ 2 * (1 / e.tdel)) ≤
        EU e.gamS ((μ - p) * dS θ c p) (dS θ c p ^ 2 * (1 / e.tdel))) ∧
    -- (7) hedgers; the covariance of `δ` and `η` is `ρ / √(τδ τη)`
    (∀ α c p d' z',
      let μ := j0 + ja * α + jp * (p - B.B0 - B.Bc * c) + e.h * c - e.h * p
      let var := fun d z : ℝ => d ^ 2 * (U + 1 / e.tdel)
        + 2 * d * z * (e.rho / (√e.tdel * √e.teta)) + z ^ 2 * (1 / e.teta)
      EU e.gamH ((μ - p) * d' + α * z') (var d' z') ≤
        EU e.gamH ((μ - p) * dH α c p + α * ZH α c p) (var (dH α c p) (ZH α c p))) ∧
    -- (9) the futures market clears
    (∀ᵐ w : ℝ × ℝ × ℝ × ℝ,
      let p := price B w.1 w.2.1 w.2.2.1 w.2.2.2
      (∫ ε, dP (w.1 + ε) w.2.2.1 p ∂(gaussianReal 0 (1 / e.teps).toNNReal))
        + e.LamS * dS w.1 w.2.2.1 p + e.LamH * dH w.2.1 w.2.2.1 p + w.2.2.2 = 0)

end Economy

/-! ## The optimal demands -/

lemma quad_max {A K y0 : ℝ} (hK : 0 < K) :
    (∀ y, A * y - K * y ^ 2 / 2 ≤ A * y0 - K * y0 ^ 2 / 2) ↔ y0 = A / K := by
  constructor
  · intro h
    have h1 := h (A / K)
    have h2 : A * (A / K) - K * (A / K) ^ 2 / 2 - (A * y0 - K * y0 ^ 2 / 2)
        = K / 2 * (y0 - A / K) ^ 2 := by field_simp; ring
    have h3 : (y0 - A / K) ^ 2 ≤ 0 := by
      by_contra h4; push Not at h4
      have : 0 < K / 2 * (y0 - A / K) ^ 2 := by positivity
      linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  · rintro rfl y
    have h2 : A * (A / K) - K * (A / K) ^ 2 / 2 - (A * y - K * y ^ 2 / 2)
        = K / 2 * (y - A / K) ^ 2 := by field_simp; ring
    have : 0 ≤ K / 2 * (y - A / K) ^ 2 := by positivity
    linarith

/-- (11), (12): the producer's problem. -/
lemma producer_opt {b h μ p c V x0 d0 : ℝ} (hb : 0 < b) (hh : 0 < h) (hV : 0 < V) :
    (∀ x d, EU b (μ * x - (c * x + x ^ 2 / (2 * h)) + (μ - p) * d) ((x + d) ^ 2 * V) ≤
      EU b (μ * x0 - (c * x0 + x0 ^ 2 / (2 * h)) + (μ - p) * d0) ((x0 + d0) ^ 2 * V)) ↔
    x0 = h * (p - c) ∧ d0 = (μ - p) / (b * V) - h * (p - c) := by
  have hbV : 0 < b * V := by positivity
  have hh' : 0 < 1 / h := by positivity
  have key : ∀ x d, μ * x - (c * x + x ^ 2 / (2 * h)) + (μ - p) * d - b * ((x + d) ^ 2 * V) / 2
      = ((μ - p) * (x + d) - (b * V) * (x + d) ^ 2 / 2) + ((p - c) * x - (1 / h) * x ^ 2 / 2) := by
    intro x d; field_simp; ring
  have e1 : ∀ x d, EU b (μ * x - (c * x + x ^ 2 / (2 * h)) + (μ - p) * d) ((x + d) ^ 2 * V) ≤
      EU b (μ * x0 - (c * x0 + x0 ^ 2 / (2 * h)) + (μ - p) * d0) ((x0 + d0) ^ 2 * V) ↔ _ :=
    fun x d => EU_le hb (by positivity) (by positivity)
  simp only [e1, key]
  constructor
  · intro H
    have h1 : x0 = (p - c) / (1 / h) := (quad_max hh').1 fun y => by
      have := H y (x0 + d0 - y); rw [show y + (x0 + d0 - y) = x0 + d0 by ring] at this; linarith
    have h2 : x0 + d0 = (μ - p) / (b * V) := (quad_max hbV).1 fun y => by
      have := H x0 (y - x0); rw [show x0 + (y - x0) = y by ring] at this; linarith
    have h3 : x0 = h * (p - c) := by rw [h1]; field_simp
    exact ⟨h3, by linarith⟩
  · rintro ⟨h1, h2⟩ x d
    have h3 : x0 = (p - c) / (1 / h) := by rw [h1]; field_simp
    have h4 : x0 + d0 = (μ - p) / (b * V) := by rw [h2, h1]; ring
    exact add_le_add ((quad_max hbV).2 h4 _) ((quad_max hh').2 h3 _)

/-- (21): the speculator's problem. -/
lemma spec_opt {g A V d0 : ℝ} (hg : 0 < g) (hV : 0 < V) :
    (∀ d, EU g (A * d) (d ^ 2 * V) ≤ EU g (A * d0) (d0 ^ 2 * V)) ↔ d0 = A / (g * V) := by
  rw [← quad_max (by positivity : 0 < g * V)]
  refine forall_congr' fun d => ?_
  rw [EU_le hg (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- (22): the hedger's problem, two assets with covariance `C`. -/
lemma hedger_opt {g A α V C t d0 z0 : ℝ} (hg : 0 < g) (ht : 0 < t) (hdet : 0 < V - C ^ 2 * t) :
    (∀ d z, EU g (A * d + α * z) (d ^ 2 * V + 2 * d * z * C + z ^ 2 * (1 / t)) ≤
      EU g (A * d0 + α * z0) (d0 ^ 2 * V + 2 * d0 * z0 * C + z0 ^ 2 * (1 / t))) ↔
    d0 = (A - C * t * α) / (g * (V - C ^ 2 * t)) ∧ z0 = t * (α / g - d0 * C) := by
  have hq : ∀ d z : ℝ, d ^ 2 * V + 2 * d * z * C + z ^ 2 * (1 / t)
      = d ^ 2 * (V - C ^ 2 * t) + (z + t * C * d) ^ 2 / t := by
    intro d z; field_simp; ring
  have hv : ∀ d z : ℝ, 0 ≤ d ^ 2 * V + 2 * d * z * C + z ^ 2 * (1 / t) := by
    intro d z; rw [hq]; positivity
  have e1 : ∀ d z, _ ↔ _ := fun d z => EU_le (m1 := A * d + α * z) (m2 := A * d0 + α * z0)
    hg (hv d z) (hv d0 z0)
  have hK1 : 0 < g * (V - C ^ 2 * t) := by positivity
  have hK2 : 0 < g / t := by positivity
  have key : ∀ d z, A * d + α * z - g * (d ^ 2 * V + 2 * d * z * C + z ^ 2 * (1 / t)) / 2
      = ((A - C * t * α) * d - g * (V - C ^ 2 * t) * d ^ 2 / 2)
        + (α * (z + t * C * d) - g / t * (z + t * C * d) ^ 2 / 2) := by
    intro d z; rw [hq]; field_simp; ring
  simp only [e1, key]
  constructor
  · intro H
    have h1 : d0 = (A - C * t * α) / (g * (V - C ^ 2 * t)) := (quad_max hK1).1 fun y => by
      have := H y (z0 + t * C * d0 - t * C * y)
      rw [show z0 + t * C * d0 - t * C * y + t * C * y = z0 + t * C * d0 by ring] at this
      linarith
    have h2 : z0 + t * C * d0 = α / (g / t) := (quad_max hK2).1 fun y => by
      have := H d0 (y - t * C * d0)
      rw [show y - t * C * d0 + t * C * d0 = y by ring] at this
      linarith
    refine ⟨h1, ?_⟩
    have : α / (g / t) = t * (α / g) := by field_simp
    linarith
  · rintro ⟨h1, h2⟩ d z
    have h3 : z0 + t * C * d0 = α / (g / t) := by rw [h2]; field_simp; ring
    exact add_le_add ((quad_max hK1).2 h1 _) ((quad_max hK2).2 h3 _)

/-- An affine function has its mean as average over normal noise. -/
lemma integral_affine (a b : ℝ) (v : NNReal) (θ : ℝ) :
    ∫ ε, (a * (θ + ε) + b) ∂(gaussianReal 0 v) = a * θ + b := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have : (fun ε => a * (θ + ε) + b) = fun ε => a * ε + (a * θ + b) := by ext; ring
  rw [this, integral_add (hi.const_mul a) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal]
  simp

/-- An affine function of the state that vanishes almost everywhere has zero coefficients. -/
lemma affine_ae_zero {a b c d k : ℝ}
    (H : ∀ᵐ w : ℝ × ℝ × ℝ × ℝ, k + a * w.1 + b * w.2.1 + c * w.2.2.1 + d * w.2.2.2 = 0) :
    k = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 : (fun w : ℝ × ℝ × ℝ × ℝ => k + a * w.1 + b * w.2.1 + c * w.2.2.1 + d * w.2.2.2)
      = fun _ => 0 := by
    apply (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 H
  have h := fun w => congrFun h1 w
  have a0 := h (0, 0, 0, 0)
  have a1 := h (1, 0, 0, 0)
  have a2 := h (0, 1, 0, 0)
  have a3 := h (0, 0, 1, 0)
  have a4 := h (0, 0, 0, 1)
  simp at a0 a1 a2 a3 a4
  refine ⟨a0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## From equilibria to one equation -/
namespace Economy
variable (e : Economy)

lemma lamS_pos : 0 < e.lamS := div_pos e.LamS_pos e.gamS_pos
lemma lamH_pos : 0 < e.lamH := div_pos e.LamH_pos e.gamH_pos

/-- `a = 1 - ρ²`. -/
noncomputable def a : ℝ := 1 - e.rho ^ 2
lemma a_pos : 0 < e.a := by have := e.rho_sq; unfold a; linarith
noncomputable def R : ℝ := e.rho * √e.teta / √e.tdel
noncomputable def cc : ℝ := e.R ^ 2 / e.tal
lemma cc_nonneg : 0 ≤ e.cc := div_nonneg (sq_nonneg _) e.tal_pos.le

noncomputable def V (m : ℝ) : ℝ := Vf e.a e.tth e.tdel e.txi m
noncomputable def M (m : ℝ) : ℝ := Mf e.a e.tth e.tdel e.txi e.lamH m
/-- Price informativeness (19) with (A9) put in. -/
noncomputable def tp (m : ℝ) : ℝ := tpf e.a e.tth e.tdel e.txi e.lamH e.cc m
/-- Equation (26). -/
def Eq26 (m : ℝ) : Prop :=
  m = e.teps / e.beta * (e.tdel / (e.tth + e.teps + e.tp m + e.tdel)) + e.lamS * e.tdel

lemma V_pos (m : ℝ) : 0 < e.V m := Vf_pos e.a_pos e.tth_pos e.tdel_pos e.txi_pos m
lemma M_pos {m : ℝ} (hm : 0 < m) : 0 < e.M m :=
  Mf_pos e.a_pos e.tth_pos e.tdel_pos e.txi_pos e.lamH_pos hm
lemma tp_pos {m : ℝ} (hm : 0 < m) : 0 < e.tp m :=
  tpf_pos e.a_pos e.tth_pos e.tdel_pos e.txi_pos e.lamH_pos e.cc_nonneg hm

/-- (19) as printed, with (A9) as printed, when `ρ ≠ 0`. -/
lemma tp_printed (hr : e.rho ≠ 0) {m : ℝ} (hm : 0 < m) :
    let mal := -(m / e.lamH + (m ^ 2 * e.txi / (e.tth + m ^ 2 * e.txi)) /
        ((1 - e.rho ^ 2) / e.tdel + 1 / (e.tth + m ^ 2 * e.txi))) *
      (((1 - e.rho ^ 2) / e.tdel + 1 / (e.tth + m ^ 2 * e.txi)) * √e.tdel / (e.rho * √e.teta))
    e.tp m = ((mal ^ 2)⁻¹ * e.tal⁻¹ + (m ^ 2)⁻¹ * e.txi⁻¹)⁻¹ := by
  intro mal
  have hM := e.M_pos hm
  have hV := e.V_pos m
  have h1 := e.tal_pos
  have h2 := e.txi_pos
  have h3 : 0 < √e.tdel := Real.sqrt_pos.2 e.tdel_pos
  have h4 : 0 < √e.teta := Real.sqrt_pos.2 e.teta_pos
  have hR : e.R ≠ 0 := by unfold R; positivity
  have h5 : mal = -(e.M m) / e.R := by
    have eV : (1 - e.rho ^ 2) / e.tdel + 1 / (e.tth + m ^ 2 * e.txi) = e.V m := by
      unfold V Vf Wf a; rw [mul_comm e.txi]
    have eM : e.M m = m * e.V m / e.lamH + m ^ 2 * e.txi / (e.tth + m ^ 2 * e.txi) := by
      unfold M Mf V Wf; rw [mul_comm e.txi]
    simp only [mal]
    rw [eV, eM]
    generalize m ^ 2 * e.txi / (e.tth + m ^ 2 * e.txi) = Q
    have := e.lamH_pos
    unfold R; field_simp
  rw [h5]
  change e.txi * m ^ 2 * e.M m ^ 2 / (e.cc * (e.txi * m ^ 2) + e.M m ^ 2) = _
  unfold cc
  field_simp

/-- The conditions that the market-clearing identity puts on the coefficients. -/
structure Coef (B : Price) (k0 ks kp V j0 ja jp U : ℝ) : Prop where
  cxi : 1 + B.Bxi * (kp * (1 / (e.beta * (V + 1 / e.tdel)))
      + e.lamH / (U + e.a / e.tdel) * jp
      - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
        + e.lamH / (U + e.a / e.tdel) * (e.h + 1))) = 0
  cth : ks * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamS * e.tdel
      + B.Bth * (kp * (1 / (e.beta * (V + 1 / e.tdel)))
      + e.lamH / (U + e.a / e.tdel) * jp
      - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
        + e.lamH / (U + e.a / e.tdel) * (e.h + 1))) = 0
  cal : e.lamH / (U + e.a / e.tdel) * (ja - e.R)
      + B.Bal * (kp * (1 / (e.beta * (V + 1 / e.tdel)))
      + e.lamH / (U + e.a / e.tdel) * jp
      - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
        + e.lamH / (U + e.a / e.tdel) * (e.h + 1))) = 0
  cc : e.h * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * e.h
        + e.lamH / (U + e.a / e.tdel) * e.h
      - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
        + e.lamH / (U + e.a / e.tdel) * (e.h + 1)) * B.Bc = 0
  c1 : k0 * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamH / (U + e.a / e.tdel) * j0
      - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
        + e.lamH / (U + e.a / e.tdel) * (e.h + 1)) * B.B0 = 0

lemma ProducerBelief.V_nonneg {e : Economy} {B : Price} {k0 ks kp V : ℝ}
    (H : e.ProducerBelief B k0 ks kp V) : 0 ≤ V := by
  have h1 := e.tth_pos; have h2 := e.teps_pos; have h3 := e.tal_pos; have h4 := e.txi_pos
  have : V = (1 - ks - kp * B.Bth) ^ 2 / e.tth + ks ^ 2 / e.teps
      + kp ^ 2 * (B.Bal ^ 2 / e.tal + B.Bxi ^ 2 / e.txi) := by
    linear_combination H.var + ks * H.cov_s + kp * H.cov_p
  rw [this]; positivity

lemma HedgerBelief.U_nonneg {e : Economy} {B : Price} {k0 ka kp U : ℝ}
    (H : e.HedgerBelief B k0 ka kp U) : 0 ≤ U := by
  have h1 := e.tth_pos; have h3 := e.tal_pos; have h4 := e.txi_pos
  have : U = (1 - kp * B.Bth) ^ 2 / e.tth + (ka + kp * B.Bal) ^ 2 / e.tal
      + kp ^ 2 * (B.Bxi ^ 2 / e.txi) := by
    linear_combination H.var + kp * H.cov_p - ka * H.cov_a
  rw [this]; positivity

/-- Total demand at the optimal strategies is this affine function of the state. -/
lemma total_demand (B : Price) (k0 ks kp V j0 ja jp U θ α c ξ : ℝ)
    (hVp : 0 < V + 1 / e.tdel) (hUp : 0 < U + e.a / e.tdel) :
    (∫ ε, ((k0 + ks * (θ + ε) + kp * (price B θ α c ξ - B.B0 - B.Bc * c)
          + e.h * c - e.h * price B θ α c ξ - price B θ α c ξ) / (e.beta * (V + 1 / e.tdel))
          - e.h * (price B θ α c ξ - c)) ∂(gaussianReal 0 (1 / e.teps).toNNReal))
      + e.LamS * ((θ + e.h * c - e.h * price B θ α c ξ - price B θ α c ξ)
          / (e.gamS * (1 / e.tdel)))
      + e.LamH * ((j0 + ja * α + jp * (price B θ α c ξ - B.B0 - B.Bc * c)
          + e.h * c - e.h * price B θ α c ξ - price B θ α c ξ - e.R * α)
          / (e.gamH * (U + e.a / e.tdel))) + ξ =
    (k0 * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamH / (U + e.a / e.tdel) * j0
          - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
          + e.lamH / (U + e.a / e.tdel) * (e.h + 1)) * B.B0)
      + (ks * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamS * e.tdel + B.Bth * (kp * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamH / (U + e.a / e.tdel) * jp
          - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
          + e.lamH / (U + e.a / e.tdel) * (e.h + 1)))) * θ
      + (e.lamH / (U + e.a / e.tdel) * (ja - e.R) + B.Bal * (kp * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamH / (U + e.a / e.tdel) * jp
          - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
          + e.lamH / (U + e.a / e.tdel) * (e.h + 1)))) * α
      + (e.h * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * e.h
          + e.lamH / (U + e.a / e.tdel) * e.h
          - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
          + e.lamH / (U + e.a / e.tdel) * (e.h + 1)) * B.Bc) * c
      + (1 + B.Bxi * (kp * (1 / (e.beta * (V + 1 / e.tdel))) + e.lamH / (U + e.a / e.tdel) * jp
          - ((e.h + 1) * (1 / (e.beta * (V + 1 / e.tdel))) + e.h + e.lamS * e.tdel * (e.h + 1)
          + e.lamH / (U + e.a / e.tdel) * (e.h + 1)))) * ξ := by
  have hb := e.beta_pos
  have h1 := e.gamS_pos
  have h2 := e.gamH_pos
  have h3 := e.tdel_pos
  have e1 : ∀ ε : ℝ, (k0 + ks * (θ + ε) + kp * (price B θ α c ξ - B.B0 - B.Bc * c)
          + e.h * c - e.h * price B θ α c ξ - price B θ α c ξ) / (e.beta * (V + 1 / e.tdel))
          - e.h * (price B θ α c ξ - c)
      = (ks * (1 / (e.beta * (V + 1 / e.tdel)))) * (θ + ε)
        + ((k0 + kp * (price B θ α c ξ - B.B0 - B.Bc * c)
          + e.h * c - e.h * price B θ α c ξ - price B θ α c ξ) * (1 / (e.beta * (V + 1 / e.tdel)))
          - e.h * (price B θ α c ξ - c)) := by intro ε; ring
  have e2 : ∀ X : ℝ, e.LamS * (X / (e.gamS * (1 / e.tdel))) = e.lamS * e.tdel * X := by
    intro X; unfold lamS; field_simp
  have e3 : ∀ X : ℝ, e.LamH * (X / (e.gamH * (U + e.a / e.tdel)))
      = e.lamH / (U + e.a / e.tdel) * X := by
    intro X; unfold lamH
    generalize U + e.a / e.tdel = Y at *
    field_simp
  simp only [e1]
  rw [integral_affine, e2, e3]
  generalize 1 / (e.beta * (V + 1 / e.tdel)) = b
  generalize e.lamH / (U + e.a / e.tdel) = g
  generalize e.lamS * e.tdel = l
  unfold price; ring

lemma equilibrium_iff_coef (B : Price) : e.IsLinearEquilibrium B ↔
    ∃ k0 ks kp V j0 ja jp U : ℝ, e.ProducerBelief B k0 ks kp V ∧
      e.HedgerBelief B j0 ja jp U ∧ e.Coef B k0 ks kp V j0 ja jp U := by
  have hd := e.tdel_pos
  have ht := e.teta_pos
  have hb := e.beta_pos
  have hgS := e.gamS_pos
  have hgH := e.gamH_pos
  have ha := e.a_pos
  have s1 : 0 < √e.tdel := Real.sqrt_pos.2 hd
  have s2 : 0 < √e.teta := Real.sqrt_pos.2 ht
  have s1' : √e.tdel ^ 2 = e.tdel := Real.sq_sqrt hd.le
  have s2' : √e.teta ^ 2 = e.teta := Real.sq_sqrt ht.le
  have hC2 : (e.rho / (√e.tdel * √e.teta)) ^ 2 * e.teta = e.rho ^ 2 / e.tdel := by
    rw [div_pow, mul_pow, s1', s2']; field_simp
  have hC1 : e.rho / (√e.tdel * √e.teta) * e.teta = e.R := by
    unfold R; nth_rewrite 2 [← s2']; field_simp
  have hU : ∀ U : ℝ, U + 1 / e.tdel - (e.rho / (√e.tdel * √e.teta)) ^ 2 * e.teta
      = U + e.a / e.tdel := by intro U; rw [hC2]; unfold a; ring
  constructor
  · rintro ⟨x, dP, dS, dH, ZH, k0, ks, kp, V, j0, ja, jp, U, hP, hH, -, oP, oS, oH, cl⟩
    refine ⟨k0, ks, kp, V, j0, ja, jp, U, hP, hH, ?_⟩
    have hV0 := hP.V_nonneg
    have hU0 := hH.U_nonneg
    have hVp : 0 < V + 1 / e.tdel := by positivity
    have hUp : 0 < U + e.a / e.tdel := by positivity
    have fP := fun s c p => ((producer_opt hb e.h_pos hVp).1 (oP s c p)).2
    have fS := fun θ c p => (spec_opt hgS (by positivity : 0 < 1 / e.tdel)).1 (oS θ c p)
    have fH := fun α c p => ((hedger_opt hgH ht (by rw [hU]; exact hUp)).1 (oH α c p)).1
    simp only [hU, hC1] at fH
    have key := affine_ae_zero (by
      filter_upwards [cl] with w hw
      rw [← hw]
      simp only [fS, fH, fP]
      exact (e.total_demand B k0 ks kp V j0 ja jp U w.1 w.2.1 w.2.2.1 w.2.2.2 hVp hUp).symm)
    exact ⟨key.2.2.2.2, key.2.1, key.2.2.1, key.2.2.2.1, key.1⟩
  · rintro ⟨k0, ks, kp, V, j0, ja, jp, U, hP, hH, hC⟩
    have hV0 := hP.V_nonneg
    have hU0 := hH.U_nonneg
    have hVp : 0 < V + 1 / e.tdel := by positivity
    have hUp : 0 < U + e.a / e.tdel := by positivity
    set dH : ℝ → ℝ → ℝ → ℝ := fun α c p =>
      (j0 + ja * α + jp * (p - B.B0 - B.Bc * c) + e.h * c - e.h * p - p - e.R * α)
        / (e.gamH * (U + e.a / e.tdel)) with hdH
    refine ⟨fun _ c p => e.h * (p - c),
      fun s c p => (k0 + ks * s + kp * (p - B.B0 - B.Bc * c) + e.h * c - e.h * p - p)
        / (e.beta * (V + 1 / e.tdel)) - e.h * (p - c),
      fun θ c p => (θ + e.h * c - e.h * p - p) / (e.gamS * (1 / e.tdel)), dH,
      fun α c p => e.teta * (α / e.gamH - dH α c p * (e.rho / (√e.tdel * √e.teta))),
      k0, ks, kp, V, j0, ja, jp, U, hP, hH, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ δ c p; simp [spot]; ring
    · intro s c p; exact (producer_opt hb e.h_pos hVp).2 ⟨rfl, rfl⟩
    · intro θ c p; exact (spec_opt hgS (by positivity : 0 < 1 / e.tdel)).2 rfl
    · intro α c p
      refine (hedger_opt hgH ht (by rw [hU]; exact hUp)).2 ⟨?_, rfl⟩
      rw [hU, hC1]
    · refine Filter.Eventually.of_forall fun w => ?_
      refine (e.total_demand B k0 ks kp V j0 ja jp U w.1 w.2.1 w.2.2.1 w.2.2.2 hVp hUp).trans ?_
      rw [hC.cxi, hC.cth, hC.cal, hC.cc, hC.c1]; ring

end Economy

namespace Economy
variable (e : Economy)

/-! ## Beliefs in closed form -/

lemma producerBelief_iff {B : Price} (hx : B.Bxi ≠ 0) {k0 ks kp V n : ℝ}
    (hn : n = B.Bal ^ 2 / e.tal + B.Bxi ^ 2 / e.txi) :
    e.ProducerBelief B k0 ks kp V ↔
      ks = e.teps / (e.tth + e.teps + B.Bth ^ 2 / n) ∧
      kp = B.Bth / (n * (e.tth + e.teps + B.Bth ^ 2 / n)) ∧
      V = 1 / (e.tth + e.teps + B.Bth ^ 2 / n) ∧
      k0 = e.thbar - ks * e.thbar - kp * (B.Bth * e.thbar + B.Bal * e.albar) := by
  have h1 := e.tth_pos; have h2 := e.teps_pos; have h3 := e.tal_pos; have h4 := e.txi_pos
  have hn0 : 0 < n := by rw [hn]; positivity
  have hP : 0 < e.tth + e.teps + B.Bth ^ 2 / n := by positivity
  have hv : B.Bth ^ 2 / e.tth + B.Bal ^ 2 / e.tal + B.Bxi ^ 2 / e.txi
      = B.Bth ^ 2 / e.tth + n := by rw [hn]; ring
  constructor
  · intro H
    have c1 := H.cov_s
    have c2 := H.cov_p
    rw [hv] at c2
    have k1 : kp * n = B.Bth * ks / e.teps := by
      linear_combination B.Bth * c1 - c2
    have k1' : kp = B.Bth * ks / e.teps / n := by rw [← k1]; field_simp
    have k2 : ks = e.teps / (e.tth + e.teps + B.Bth ^ 2 / n) := by
      rw [k1'] at c1
      rw [eq_div_iff hP.ne']
      field_simp at c1 ⊢
      linear_combination -c1
    have k3 : V = ks / e.teps := by
      linear_combination H.var + c1
    refine ⟨k2, ?_, ?_, ?_⟩
    · rw [k1', k2]; field_simp
    · rw [k3, k2]; field_simp
    · linear_combination H.mean
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by ring, ?_, ?_, ?_⟩
    · field_simp; ring
    · rw [hv]; field_simp; ring
    · field_simp; ring

lemma hedgerBelief_iff {B : Price} (hx : B.Bxi ≠ 0) {k0 ka kp U : ℝ} :
    e.HedgerBelief B k0 ka kp U ↔
      kp = B.Bth * e.txi / B.Bxi ^ 2 / (e.tth + B.Bth ^ 2 * e.txi / B.Bxi ^ 2) ∧
      ka = -kp * B.Bal ∧
      U = 1 / (e.tth + B.Bth ^ 2 * e.txi / B.Bxi ^ 2) ∧
      k0 = e.thbar - ka * e.albar - kp * (B.Bth * e.thbar + B.Bal * e.albar) := by
  have h1 := e.tth_pos; have h3 := e.tal_pos; have h4 := e.txi_pos
  have hx2 : 0 < B.Bxi ^ 2 := by positivity
  have hW : 0 < e.tth + B.Bth ^ 2 * e.txi / B.Bxi ^ 2 := by positivity
  constructor
  · intro H
    have a1 : ka = -kp * B.Bal := by
      have := H.cov_a; field_simp at this; linarith
    have c2 := H.cov_p
    have a2 : kp = B.Bth * e.txi / B.Bxi ^ 2 / (e.tth + B.Bth ^ 2 * e.txi / B.Bxi ^ 2) := by
      rw [a1] at c2
      have c3 : B.Bth / e.tth - kp * (B.Bth ^ 2 / e.tth + B.Bxi ^ 2 / e.txi) = 0 := by
        linear_combination c2
      rw [eq_div_iff hW.ne']
      field_simp at c3 ⊢
      linear_combination -c3
    refine ⟨a2, a1, ?_, by linear_combination H.mean⟩
    rw [H.var, a2]; field_simp; ring
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring

/-! ## The price that belongs to a solution of (26) -/

noncomputable def Pi1 (m : ℝ) : ℝ := e.tth + e.teps + e.tp m
noncomputable def b (m : ℝ) : ℝ := 1 / (e.beta * (1 / e.Pi1 m + 1 / e.tdel))
noncomputable def g (m : ℝ) : ℝ := e.lamH / e.V m
noncomputable def W (m : ℝ) : ℝ := e.tth + e.txi * m ^ 2
noncomputable def S0 (m : ℝ) : ℝ :=
  (e.h + 1) * e.b m + e.h + e.lamS * e.tdel * (e.h + 1) + e.g m * (e.h + 1)
noncomputable def G (m : ℝ) : ℝ :=
  (e.tp m / e.Pi1 m * e.b m + e.g m * (e.txi * m ^ 2 / e.W m)) / m

/-- The coefficients of the price that belongs to `m = Bth/Bxi`. -/
noncomputable def priceOf (m : ℝ) : Price where
  Bxi := (1 + e.G m) / e.S0 m
  Bth := m * ((1 + e.G m) / e.S0 m)
  Bal := -(e.R / e.M m) * (m * ((1 + e.G m) / e.S0 m))
  Bc := (e.h * e.b m + e.h + e.lamS * e.tdel * e.h + e.g m * e.h) / e.S0 m
  B0 := ((e.thbar - e.teps / e.Pi1 m * e.thbar
      - e.tp m / e.Pi1 m * (e.thbar - e.R / e.M m * e.albar)) * e.b m
      + e.g m * (e.thbar - e.txi * m ^ 2 / e.W m * e.thbar)) / e.S0 m

section
variable {m : ℝ} (hm : 0 < m)
include hm
lemma Pi1_pos : 0 < e.Pi1 m := by
  have := e.tp_pos hm; have := e.tth_pos; have := e.teps_pos; unfold Pi1; positivity
lemma b_pos : 0 < e.b m := by
  have := e.Pi1_pos hm; have := e.beta_pos; have := e.tdel_pos; unfold b; positivity
omit hm in
lemma g_pos : 0 < e.g m := div_pos e.lamH_pos (e.V_pos m)
omit hm in
lemma W_pos : 0 < e.W m := by have := e.tth_pos; have := e.txi_pos; unfold W; positivity
lemma S0_pos : 0 < e.S0 m := by
  have := e.b_pos hm; have := e.g_pos (m := m); have := e.h_pos; have := e.lamS_pos
  have := e.tdel_pos; unfold S0; positivity
lemma G_pos : 0 < e.G m := by
  have := e.b_pos hm; have := e.g_pos (m := m); have := e.W_pos (m := m)
  have := e.Pi1_pos hm; have := e.tp_pos hm; have := e.txi_pos; unfold G; positivity
lemma Bxi_pos : 0 < (e.priceOf m).Bxi := by
  have := e.S0_pos hm; have := e.G_pos hm; simp only [priceOf]; positivity

lemma M_eq : e.M m = m / e.g m + e.txi * m ^ 2 / e.W m := by
  have h := e.V_pos m; have := e.lamH_pos
  change m * e.V m / e.lamH + e.txi * m ^ 2 / e.W m = _
  unfold g; field_simp

/-- Price informativeness of a price with `Bth = m Bxi`, `Bal = -(R/M) Bth`. -/
lemma tp_of_ratio {x : ℝ} (hx : x ≠ 0) :
    (m * x) ^ 2 / ((-(e.R / e.M m) * (m * x)) ^ 2 / e.tal + x ^ 2 / e.txi) = e.tp m := by
  have h1 := e.tal_pos; have h2 := e.txi_pos; have hM := e.M_pos hm
  have hc := e.cc_nonneg
  change _ = e.txi * m ^ 2 * e.M m ^ 2 / (e.cc * (e.txi * m ^ 2) + e.M m ^ 2)
  have h3 : 0 < e.cc * (e.txi * m ^ 2) + e.M m ^ 2 := by positivity
  have h4 : (-(e.R / e.M m) * (m * x)) ^ 2 / e.tal + x ^ 2 / e.txi
      = x ^ 2 * (e.cc * (e.txi * m ^ 2) + e.M m ^ 2) / (e.txi * e.M m ^ 2) := by
    unfold cc; field_simp
  rw [h4]; field_simp

/-- (26) is the ratio condition `m = τε/Π · b + λS τδ`, that is (A7). -/
lemma eq26_iff : e.Eq26 m ↔ m = e.teps / e.Pi1 m * e.b m + e.lamS * e.tdel := by
  have h1 := e.Pi1_pos hm; have h2 := e.beta_pos; have h3 := e.tdel_pos
  have : e.teps / e.beta * (e.tdel / (e.tth + e.teps + e.tp m + e.tdel))
      = e.teps / e.Pi1 m * e.b m := by
    change e.teps / e.beta * (e.tdel / (e.Pi1 m + e.tdel)) = _
    unfold b; field_simp; ring
  unfold Eq26; rw [this]
end

lemma V_eq (m : ℝ) : 1 / (e.tth + e.txi * m ^ 2) + e.a / e.tdel = e.V m := by
  unfold V Vf Wf; ring

/-- Every solution of (26) gives a linear equilibrium. -/
theorem equilibrium_of_eq26 {m : ℝ} (hm : 0 < m) (H : e.Eq26 m) :
    e.IsLinearEquilibrium (e.priceOf m) := by
  rw [equilibrium_iff_coef]
  have hx := e.Bxi_pos hm
  set x := (e.priceOf m).Bxi with hxdef
  have eth : (e.priceOf m).Bth = m * x := rfl
  have eal : (e.priceOf m).Bal = -(e.R / e.M m) * (m * x) := rfl
  have h1 := e.tth_pos; have h2 := e.teps_pos; have h3 := e.tdel_pos; have h4 := e.txi_pos
  have hP := e.Pi1_pos hm; have hS := e.S0_pos hm; have hG := e.G_pos hm
  have hM := e.M_pos hm; have hV := e.V_pos m; have hW := e.W_pos (m := m)
  have hgp := e.g_pos (m := m)
  have etp := e.tp_of_ratio hm hx.ne'
  have etq : (m * x) ^ 2 * e.txi / x ^ 2 = e.txi * m ^ 2 := by field_simp
  refine ⟨_, _, _, _, _, _, _, _, (e.producerBelief_iff hx.ne' rfl).2 ⟨rfl, rfl, rfl, rfl⟩,
    (e.hedgerBelief_iff hx.ne').2 ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [← hxdef, eth, eal, etp, etq]
  set n := (-(e.R / e.M m) * (m * x)) ^ 2 / e.tal + x ^ 2 / e.txi with hn
  have hn0 : 0 < n := by have := e.tal_pos; positivity
  have ekp : m * x / (n * (e.tth + e.teps + e.tp m)) = e.tp m / e.Pi1 m / (m * x) := by
    rw [← etp]; change _ / (n * (e.tth + e.teps + _)) = _
    unfold Pi1; rw [← etp]; field_simp
  have ejp : m * x * e.txi / x ^ 2 / (e.tth + e.txi * m ^ 2)
      = e.txi * m ^ 2 / e.W m / (m * x) := by unfold W; field_simp
  have eb : 1 / (e.beta * (1 / (e.tth + e.teps + e.tp m) + 1 / e.tdel)) = e.b m := rfl
  have eg : e.lamH / (1 / (e.tth + e.txi * m ^ 2) + e.a / e.tdel) = e.g m := by
    rw [V_eq]; rfl
  have eks : e.teps / (e.tth + e.teps + e.tp m) = e.teps / e.Pi1 m := rfl
  have eS : (e.h + 1) * e.b m + e.h + e.lamS * e.tdel * (e.h + 1) + e.g m * (e.h + 1)
      = e.S0 m := rfl
  rw [ekp, ejp, eks]
  have hxS : x * e.S0 m = 1 + e.G m := by
    rw [hxdef]; simp only [priceOf]; field_simp
  have hGm : e.G m * m = e.tp m / e.Pi1 m * e.b m + e.g m * (e.txi * m ^ 2 / e.W m) := by
    unfold G; field_simp
  have hmx : m * x ≠ 0 := by positivity
  -- the slope of demand
  have hSl : e.tp m / e.Pi1 m / (m * x) * e.b m + e.g m * (e.txi * m ^ 2 / e.W m / (m * x))
      - e.S0 m = -1 / x := by
    have : e.tp m / e.Pi1 m / (m * x) * e.b m + e.g m * (e.txi * m ^ 2 / e.W m / (m * x))
        = e.G m / x := by
      rw [show e.G m = e.G m * m / m by field_simp, hGm]; field_simp
    rw [this]; field_simp; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eb, eg, eS, hSl]; field_simp; ring
  · rw [eb, eg, eS, hSl]
    have := (e.eq26_iff hm).1 H
    rw [← this]
    have t : m * x * (-1 / x) = -m := by field_simp
    rw [eth, t]; ring
  · rw [eb, eg, eS, hSl]
    have hMe := e.M_eq hm
    generalize e.txi * m ^ 2 / e.W m = Q at *
    have : e.R / e.M m * e.M m = e.R := by field_simp
    generalize e.R / e.M m = u at *
    rw [← this, hMe]
    have t1 : -(Q / (m * x)) * (-u * (m * x)) = Q * u := by field_simp
    have t2 : -u * (m * x) * (-1 / x) = u * m := by field_simp
    have t3 : e.g m * (m / e.g m) = m := by field_simp
    rw [eal, t1, t2]; linear_combination -u * t3
  · rw [eb, eg, eS]; simp only [priceOf]; field_simp; ring
  · rw [eb, eg, eS]; simp only [priceOf]
    generalize e.txi * m ^ 2 / e.W m = Q at *
    generalize e.tp m / e.Pi1 m = Q' at *
    generalize e.R / e.M m = u at *
    generalize e.teps / e.Pi1 m = Q'' at *
    field_simp; ring

/-- Every linear equilibrium comes from a solution of (26). -/
theorem eq26_of_equilibrium {B : Price} (H : e.IsLinearEquilibrium B) :
    ∃ m, 0 < m ∧ e.Eq26 m ∧ B = e.priceOf m := by
  rw [equilibrium_iff_coef] at H
  obtain ⟨k0, ks, kp, V, j0, ja, jp, U, hP, hH, hC⟩ := H
  have h1 := e.tth_pos; have h2 := e.teps_pos; have h3 := e.tdel_pos; have h4 := e.txi_pos
  have h5 := e.tal_pos; have h6 := e.beta_pos
  have hx : B.Bxi ≠ 0 := by
    intro h; have := hC.cxi; rw [h] at this; simp at this
  obtain ⟨pks, pkp, pV, pk0⟩ := (e.producerBelief_iff hx rfl).1 hP
  obtain ⟨pjp, pja, pU, pj0⟩ := (e.hedgerBelief_iff hx).1 hH
  have hV0 := hP.V_nonneg
  have hU0 := hH.U_nonneg
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  set bb := 1 / (e.beta * (V + 1 / e.tdel)) with hbb
  set gg := e.lamH / (U + e.a / e.tdel) with hgg
  set SS := (e.h + 1) * bb + e.h + e.lamS * e.tdel * (e.h + 1) + gg * (e.h + 1) with hSS
  set Sl := kp * bb + gg * jp - SS with hSl
  have hbb0 : 0 < bb := by positivity
  have hks0 : 0 < ks := by rw [pks]; positivity
  -- the ratio
  set m := B.Bth / B.Bxi with hm
  have eth : B.Bth = m * B.Bxi := by rw [hm]; field_simp
  have em : m = ks * bb + e.lamS * e.tdel := by
    rw [eth] at c2; linear_combination m * c1 - c2
  have hl := e.lamS_pos
  have hm0 : 0 < m := by rw [em]; positivity
  have hM := e.M_pos hm0; have hV := e.V_pos m; have hW := e.W_pos (m := m)
  have hgp := e.g_pos (m := m)
  have etq : (m * B.Bxi) ^ 2 * e.txi / B.Bxi ^ 2 = e.txi * m ^ 2 := by field_simp
  have egg : gg = e.g m := by
    rw [hgg, pU, eth, etq, V_eq]; rfl
  have ejp : jp * (m * B.Bxi) = e.txi * m ^ 2 / e.W m := by
    rw [pjp, eth, etq]; unfold W; field_simp
  have eal : B.Bal = -(e.R / e.M m) * (m * B.Bxi) := by
    have hMe := e.M_eq hm0
    have t1 : B.Bal * (e.g m * (e.txi * m ^ 2 / e.W m) + m) = - (e.g m * e.R * (m * B.Bxi)) := by
      rw [egg, pja] at c3
      rw [← ejp]
      linear_combination (- m * B.Bxi) * c3 + m * B.Bal * c1
    have t2 : e.g m * (e.txi * m ^ 2 / e.W m) + m = e.g m * e.M m := by
      rw [hMe]; field_simp; ring
    rw [t2] at t1
    have t3 : e.g m * (B.Bal * e.M m + e.R * (m * B.Bxi)) = 0 := by linear_combination t1
    have t4 := (mul_eq_zero.1 t3).resolve_left hgp.ne'
    field_simp; linarith
  have etp := e.tp_of_ratio hm0 hx
  rw [eth, eal, etp] at pks pkp pV
  have ebb : bb = e.b m := by rw [hbb, pV]; rfl
  have hP1 := e.Pi1_pos hm0
  have eks : ks = e.teps / e.Pi1 m := pks
  have H26 : e.Eq26 m := by rw [e.eq26_iff hm0, ← eks, ← ebb]; exact em
  have ekp : kp * (m * B.Bxi) = e.tp m / e.Pi1 m := by
    rw [pkp]; change _ = e.tp m / (e.tth + e.teps + e.tp m)
    have hn : 0 < (-(e.R / e.M m) * (m * B.Bxi)) ^ 2 / e.tal + B.Bxi ^ 2 / e.txi := by positivity
    have h7 : 0 < e.tth + e.teps + e.tp m := hP1
    nth_rewrite 2 [← etp]
    generalize (-(e.R / e.M m) * (m * B.Bxi)) ^ 2 / e.tal + B.Bxi ^ 2 / e.txi = n at *
    field_simp
  have eSS : SS = e.S0 m := by rw [hSS, ebb, egg]; rfl
  have hS := e.S0_pos hm0
  have exi : B.Bxi = (1 + e.G m) / e.S0 m := by
    rw [eq_div_iff hS.ne', ← eSS]
    have : e.G m = B.Bxi * (kp * bb + gg * jp) := by
      unfold G; rw [← ekp, ← ejp, ebb, egg]; field_simp
    rw [this]; linear_combination -c1
  refine ⟨m, hm0, H26, ?_⟩
  ext
  · change B.B0 = _ / e.S0 m
    rw [eq_div_iff hS.ne', ← eSS, ← ebb, ← egg, ← eks, ← ekp, ← ejp]
    have t : e.R / e.M m * (m * B.Bxi) = -B.Bal := by rw [eal]; ring
    rw [pk0, pj0, pja, eth] at c5
    linear_combination -c5 - kp * bb * e.albar * t
  · change B.Bc = _ / e.S0 m
    rw [eq_div_iff hS.ne', ← eSS, ← ebb, ← egg]
    linear_combination -c4
  · change B.Bth = m * _; rw [← exi]; exact eth
  · change B.Bal = _ * (m * _); rw [← exi]; exact eal
  · exact exi

/-- Different solutions give different prices. -/
lemma priceOf_inj {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : e.priceOf m = e.priceOf n) :
    m = n := by
  have h1 := e.Bxi_pos hm
  have h2 : (e.priceOf m).Bth = m * (e.priceOf m).Bxi := rfl
  have h3 : (e.priceOf n).Bth = n * (e.priceOf n).Bxi := rfl
  rw [← h, h2] at h3
  exact mul_right_cancel₀ h1.ne' h3

end Economy

/-! ## The theorems -/
namespace Economy
variable (e : Economy)

/-- **Linear equilibria are exactly the solutions of (26).** -/
theorem equilibrium_iff (B : Price) :
    e.IsLinearEquilibrium B ↔ ∃ m, 0 < m ∧ e.Eq26 m ∧ B = e.priceOf m :=
  ⟨e.eq26_of_equilibrium, by rintro ⟨m, hm, H, rfl⟩; exact e.equilibrium_of_eq26 hm H⟩

/-- (26) in the form used above. -/
lemma eq26_iff' {m : ℝ} (hm : 0 < m) : e.Eq26 m ↔
    (m - e.lamS * e.tdel) * ((e.tth + e.teps + e.tdel) +
      tpf e.a e.tth e.tdel e.txi e.lamH e.cc m) = e.teps * e.tdel / e.beta := by
  have h1 := e.tp_pos hm; have h2 := e.tth_pos; have h3 := e.teps_pos
  have h4 := e.tdel_pos; have h5 := e.beta_pos
  change _ ↔ _ * ((e.tth + e.teps + e.tdel) + e.tp m) = _
  have h6 : 0 < e.tth + e.teps + e.tdel + e.tp m := by positivity
  have h7 : e.teps / e.beta * (e.tdel / (e.tth + e.teps + e.tp m + e.tdel))
      = e.teps * e.tdel / e.beta / (e.tth + e.teps + e.tdel + e.tp m) := by
    rw [show e.tth + e.teps + e.tp m + e.tdel = e.tth + e.teps + e.tdel + e.tp m by ring,
      div_mul_div_comm, div_div]
  unfold Eq26
  rw [h7, ← eq_div_iff h6.ne', sub_eq_iff_eq_add]

/-- A linear equilibrium exists (Proposition 1, first part). -/
theorem exists_equilibrium : ∃ B, e.IsLinearEquilibrium B := by
  have hL : 0 < e.lamS * e.tdel := mul_pos e.lamS_pos e.tdel_pos
  have hT : 0 < e.tth + e.teps + e.tdel := by
    have := e.tth_pos; have := e.teps_pos; have := e.tdel_pos; positivity
  obtain ⟨m, hm, h⟩ := sol_exists e.a_pos e.tth_pos e.tdel_pos e.txi_pos e.lamH_pos e.cc_nonneg
    hT hL (div_pos (mul_pos e.teps_pos e.tdel_pos) e.beta_pos)
  have hm0 := hL.trans hm
  exact ⟨_, e.equilibrium_of_eq26 hm0 ((e.eq26_iff' hm0).2 h)⟩

/-- **Uniqueness when `1 - ρ² ≥ c0`**, whatever the other parameters. -/
theorem existsUnique_equilibrium (h : c0 ≤ 1 - e.rho ^ 2) : ∃! B, e.IsLinearEquilibrium B := by
  obtain ⟨B, hB⟩ := e.exists_equilibrium
  refine ⟨B, hB, fun B' hB' => ?_⟩
  obtain ⟨m, hm, Hm, rfl⟩ := e.eq26_of_equilibrium hB
  obtain ⟨n, hn, Hn, rfl⟩ := e.eq26_of_equilibrium hB'
  have hL : 0 < e.lamS * e.tdel := mul_pos e.lamS_pos e.tdel_pos
  have big : ∀ m, 0 < m → e.Eq26 m → e.lamS * e.tdel < m := by
    intro m hm H
    have := e.tp_pos hm; have := e.tth_pos; have := e.teps_pos; have := e.tdel_pos
    have := e.beta_pos
    have h1 : 0 < e.teps / e.beta * (e.tdel / (e.tth + e.teps + e.tp m + e.tdel)) := by positivity
    unfold Eq26 at H; linarith
  have : n = m := sol_unique e.a_pos e.tth_pos e.tdel_pos e.txi_pos e.lamH_pos e.cc_nonneg
    (T := e.tth + e.teps + e.tdel) h (by linarith [e.teps_pos]) hL (big n hn Hn) (big m hm Hm)
    ((e.eq26_iff' hn).1 Hn) ((e.eq26_iff' hm).1 Hm)
  rw [this]
end Economy

/-- **Three equilibria when `1 - ρ² < c0`**, for suitable other parameters. -/
theorem three_equilibria {ρ : ℝ} (h1 : ρ ^ 2 < 1) (h : 1 - ρ ^ 2 < c0) :
    ∃ e : Economy, e.rho = ρ ∧ ∃ B1 B2 B3 : Price, B1 ≠ B2 ∧ B1 ≠ B3 ∧ B2 ≠ B3 ∧
      e.IsLinearEquilibrium B1 ∧ e.IsLinearEquilibrium B2 ∧ e.IsLinearEquilibrium B3 := by
  have ha : 0 < 1 - ρ ^ 2 := by linarith
  have hr2 : 0 < ρ ^ 2 := by have := c0_lt; linarith
  obtain ⟨k, ε, y1, y2, hk, hε, hy1, hy12, hf⟩ := fall_exists ha h
  have he' : 0 < 1 / ε := by positivity
  obtain ⟨L, A, x, y, z, hL, hA, hLx, hxy, hyz, hs⟩ :=
    three_of_fall ha one_pos he' he' (by positivity : 0 < ε ^ 2)
      (by positivity : 0 ≤ 1 / (k * ε)) (by positivity : (0:ℝ) < 1 + 1 + 1 / ε) hy1 hy12 hf
  let e : Economy :=
    { LamS := L * ε, gamS := 1, LamH := ε ^ 2, gamH := 1, beta := 1 / (ε * A), h := 1,
      tth := 1, tdel := 1 / ε, teps := 1, txi := 1 / ε, tal := k * ρ ^ 2 * ε ^ 2, teta := 1,
      tc := 1, thbar := 0, cbar := 0, albar := 0, rho := ρ,
      LamS_pos := by positivity
      gamS_pos := one_pos
      LamH_pos := by positivity
      gamH_pos := one_pos
      beta_pos := by positivity
      h_pos := one_pos
      tth_pos := one_pos
      tdel_pos := he'
      teps_pos := one_pos
      txi_pos := he'
      tal_pos := by positivity
      teta_pos := one_pos
      tc_pos := one_pos
      rho_sq := h1 }
  have hcc : e.cc = 1 / (k * ε) := by
    change (ρ * √1 / √(1 / ε)) ^ 2 / (k * ρ ^ 2 * ε ^ 2) = _
    rw [Real.sqrt_one, mul_one, div_pow, Real.sq_sqrt he'.le]
    generalize ρ ^ 2 = r at hr2
    field_simp
  have hlS : e.lamS * e.tdel = L := by
    change L * ε / 1 * (1 / ε) = L; field_simp
  have hlH : e.lamH = ε ^ 2 := by change ε ^ 2 / 1 = _; simp
  have hAA : e.teps * e.tdel / e.beta = A := by
    change 1 * (1 / ε) / (1 / (ε * A)) = A; field_simp
  have sol : ∀ w ∈ ({x, y, z} : Set ℝ), 0 < w → e.Eq26 w := by
    intro w hw hw0
    rw [e.eq26_iff' hw0, hcc, hlS, hlH, hAA]
    exact hs w hw
  have hx0 := hL.trans hLx
  have hy0 := hx0.trans hxy
  have hz0 := hy0.trans hyz
  refine ⟨e, rfl, e.priceOf x, e.priceOf y, e.priceOf z, ?_, ?_, ?_,
    e.equilibrium_of_eq26 hx0 (sol x (by simp) hx0),
    e.equilibrium_of_eq26 hy0 (sol y (by simp) hy0),
    e.equilibrium_of_eq26 hz0 (sol z (by simp) hz0)⟩
  · exact fun h => hxy.ne (e.priceOf_inj hx0 hy0 h)
  · exact fun h => (hxy.trans hyz).ne (e.priceOf_inj hx0 hz0 h)
  · exact fun h => hyz.ne (e.priceOf_inj hy0 hz0 h)

/-- **The exact answer.** For a given correlation `ρ`, the linear futures equilibrium is unique
for all values of the other parameters if and only if `1 - ρ² ≥ (359 - 35 √105) / 128`. -/
theorem unique_iff {ρ : ℝ} (h1 : ρ ^ 2 < 1) :
    (∀ e : Economy, e.rho = ρ → ∃! B, e.IsLinearEquilibrium B) ↔
      (359 - 35 * √105) / 128 ≤ 1 - ρ ^ 2 := by
  constructor
  · intro H
    by_contra h; push Not at h
    obtain ⟨e, he, B1, B2, _, h12, -, -, e1, e2, -⟩ := three_equilibria h1 h
    exact h12 ((H e he).unique e1 e2)
  · rintro h e rfl
    exact e.existsUnique_equilibrium h

/-- **Uniqueness is false in general.** -/
theorem not_always_unique : ¬ ∀ e : Economy, ∃! B, e.IsLinearEquilibrium B := by
  intro H
  have hc := c0_pos; have hc1 := c0_lt
  have h2 : √(1 - c0 / 2) ^ 2 = 1 - c0 / 2 := Real.sq_sqrt (by linarith)
  have h1 : √(1 - c0 / 2) ^ 2 < 1 := by rw [h2]; linarith
  have := (unique_iff h1).1 fun e _ => H e
  rw [h2] at this
  change c0 ≤ _ at this
  linarith

end GoldsteinYang

#print axioms GoldsteinYang.Economy.equilibrium_iff
#print axioms GoldsteinYang.unique_iff
#print axioms GoldsteinYang.three_equilibria
#print axioms GoldsteinYang.not_always_unique
#print axioms GoldsteinYang.Economy.tp_printed
