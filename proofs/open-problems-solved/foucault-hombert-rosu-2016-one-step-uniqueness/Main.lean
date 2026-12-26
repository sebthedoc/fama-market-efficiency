import Mathlib

/-!
Foucault, Hombert and Rosu, "News Trading and Speed", Journal of Finance 71(1), 2016,
Internet Appendix (25 March 2015), p. 9: the solution of the one-step system is unique
under the second-order condition (IA.8), conjectured there for all parameter values.
-/

namespace FHR

set_option maxHeartbeats 1000000 in
/-- The positivity behind uniqueness (section 4 of PROOF.md). -/
theorem key {p M t W Sg N : ℝ} (hp : 0 < p) (hM : 0 < M) (ht : 0 < t) (ht2 : t < 1/2)
    (hx : p + M = 1 - t) (hW : 0 < W) (hSg : M ≤ Sg) (hNd : N = Sg * (W - 1) + p * M)
    (hN : 0 < N) (hs : 0 < W - 1 + p) (hu : 0 < W - M) (ha : 0 < W * (1 - 2*t) - M)
    (hE : N * (W * (1 - 2*t) - M) = p * t * W * (W - M)) :
    0 < Sg / N + (1 - 2*t) / (W * (1 - 2*t) - M) - 1 / W - 1 / (W - M) ∧
    0 < (Sg / N + 2 / W - 1 / (W - 1 + p)) *
        (2 * (p*M/N) + W / (W * (1 - 2*t) - M) + (1-t)/t + M / (W - M)) -
      (2 * (p*M/N) - (1-t)/t - p / (W - 1 + p)) *
        (Sg / N + (1 - 2*t) / (W * (1 - 2*t) - M) - 1 / W - 1 / (W - M)) := by
  obtain ⟨s, hsd⟩ : ∃ s, W - 1 + p = s := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u, W - M = u := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, 1 - 2*t = k := ⟨_, rfl⟩
  rw [hkd] at ha hE ⊢
  obtain ⟨a, had⟩ : ∃ a, W * k - M = a := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = 1 - W := ⟨_, rfl⟩
  rw [had, hud] at hE ⊢
  rw [hsd] at hs ⊢
  rw [had] at ha
  rw [hud] at hu
  have hk : 0 < k := by linarith
  have hk1 : k < 1 := by linarith
  have hut : u = s + t := by linarith
  have hsu : s < u := by linarith
  have haku : a = k * u - 2 * t * M := by rw [← had, ← hud, ← hkd]; ring
  have haku' : a < k * u := by nlinarith [mul_pos ht hM]
  have hMWk : M < W * k := by linarith
  -- y, q
  obtain ⟨y, hy⟩ : ∃ y, y = Sg / N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p * M / N := ⟨_, rfl⟩
  have hqy : q = 1 + v * y := by
    rw [hq, hy, hvd]; field_simp; rw [hNd]; ring
  have hys : 1 / s ≤ y := by
    rw [hy, div_le_div_iff₀ hs hN, hNd, ← hsd]; nlinarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hsu' : 1 / u < 1 / s := one_div_lt_one_div_of_lt hs hsu
  have hka : 1 / W < k / a := by
    rw [div_lt_div_iff₀ hW ha]; linarith
  rw [← hy, ← hq]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y - 1 / s := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / s - 1 / u + k / a - 1 / W := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hZ0 : 0 < Z := by linarith
  refine ⟨by linarith, ?_⟩
  have hPv : p / s = 1 + v / s := by
    field_simp; linarith
  -- the identity
  have hid : (y + 2 / W - 1 / s) * (2 * q + W / a + (1-t)/t + M / u) -
      (2 * q - (1-t)/t - p / s) * (y + k / a - 1 / W - 1 / u) =
      (Y + 2 / W) * (W / a + (1-t)/t + M / u) + ((1-t)/t + p/s) * Y + ((1-t)/t - p/s) * Z
        + 4 * q / W - 2 * v * Y * Z := by
    have e1 : y = Y + 1 / s := by linarith
    have e2 : k / a = Z - 1/s + 1/u + 1/W := by linarith
    have e3 : q = p / s + v * Y := by rw [hqy, hPv, e1]; ring
    rw [e2, e3, e1]; ring
  rw [hid]
  have hX1 : 1 < (1-t)/t := by rw [lt_div_iff₀ ht]; linarith
  have hWa : 0 < W / a := div_pos hW ha
  have hMu : 0 < M / u := div_pos hM hu
  have h2W : 0 < 2 / W := by positivity
  have hqW : 0 < 4 * q / W := by positivity
  have hPp : 0 < p / s := div_pos hp hs
  rcases le_or_gt v 0 with hv | hv
  · have hP1 : p / s ≤ 1 := by rw [div_le_one hs]; linarith
    have h1 : 0 ≤ -(v * Y * Z) := by
      have := mul_nonneg (mul_nonneg (neg_nonneg.2 hv) hY0) hZ0.le
      linarith
    have h2 : 0 < (Y + 2 / W) * (W / a + (1-t)/t + M / u) := by positivity
    have h3 : 0 ≤ ((1-t)/t + p/s) * Y := by positivity
    have h4 : 0 ≤ ((1-t)/t - p/s) * Z := mul_nonneg (by linarith) hZ0.le
    linarith
  · have hvp : v < p := by linarith
    -- q s ≥ p
    have hqs : p ≤ q * s := by
      have : 1 ≤ y * s := by rwa [div_le_iff₀ hs] at hys
      have e : q * s = s + v * (y * s) := by rw [hqy]; ring
      have := mul_le_mul_of_nonneg_left this hv.le
      rw [e]; linarith
    -- p t W u ≤ M a s
    have h5 : p * t * W * u ≤ M * a * s := by
      have : q * (p * t * W * u) = p * (M * a) := by
        rw [← hE, hq]; field_simp
      have h6 : p * (p * t * W * u) ≤ (q * s) * (p * t * W * u) :=
        mul_le_mul_of_nonneg_right hqs (by positivity)
      have h7 : p * (p * t * W * u) ≤ p * (M * a * s) := by
        calc _ ≤ _ := h6
          _ = p * (M * a * s) := by linear_combination s * this
      exact le_of_mul_le_mul_left h7 hp
    have h8 : p * t * u < k * a * s := by
      have : W * (p * t * u) < W * (k * a * s) := by
        have := mul_lt_mul_of_pos_right hMWk (mul_pos ha hs)
        linarith [this, h5, (by ring : W * (p * t * u) = p * t * W * u), (by ring : W * (k * a * s) = W * k * (a * s)), (by ring : M * a * s = M * (a * s))]
      exact lt_of_mul_lt_mul_left this hW.le
    have h9 : p * t < k^2 * s := by
      have : u * (p * t) < u * (k^2 * s) := by
        have := mul_lt_mul_of_pos_right haku' (mul_pos hk hs)
        linarith [this, h8, (by ring : u * (p * t) = p * t * u), (by ring : u * (k^2 * s) = k * u * (k * s)), (by ring : k * a * s = a * (k * s))]
      exact lt_of_mul_lt_mul_left this hu.le
    have hkk : k^2 < 1 - t := by
      have : 0 < k * (1 - k) := mul_pos hk (sub_pos.2 hk1)
      linarith [(by ring : k * (1 - k) = k - k^2)]
    have hPX : p / s < (1-t)/t := by
      rw [div_lt_div_iff₀ hs ht]
      exact h9.trans (mul_lt_mul_of_pos_right hkk hs)
    -- the bracket
    have h10 : v * k / a ≤ k^2 * s / (u * t) := by
      rw [div_le_div_iff₀ ha (mul_pos hu ht)]
      have : v * t * u ≤ p * t * u := by
        have := mul_le_mul_of_nonneg_right hvp.le (mul_pos ht hu).le
        linarith [(by ring : v * (t * u) = v * t * u), (by ring : p * (t * u) = p * t * u)]
      have h := mul_le_mul_of_nonneg_left (this.trans h8.le) hk.le
      linarith [(by ring : k * (v * t * u) = v * k * (u * t)), (by ring : k * (k * a * s) = k^2 * s * a)]
    have h11 : v / s + 2 * (k^2 * s / (u * t)) ≤ 2 * ((1-t)/t) := by
      have e : v * t / s = (t / u) * (v + v * t / s) := by
        field_simp; rw [hut]
      have h12 : v * t / s ≤ k^2 := by
        rw [div_le_iff₀ hs]
        exact (mul_le_mul_of_nonneg_right hvp.le ht.le).trans h9.le
      have hr0 : 0 < t / u := div_pos ht hu
      have hr1 : t / u < 1 := by rw [div_lt_one hu]; linarith
      have h13 : v * t / s ≤ (t/u) * (v + k^2) := by
        rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
      have hvx : v < 1 - t := by linarith
      have h14 : (t/u) * (v - k^2) ≤ 2 * ((1-t) - k^2) := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith : v - k^2 ≤ (1-t) - k^2) hr0.le
        have h2 := mul_le_mul_of_nonneg_right hr1.le (by linarith : (0:ℝ) ≤ (1-t) - k^2)
        linarith
      have h15 : k^2 * s / u = k^2 * (1 - t/u) := by
        field_simp; rw [hut]; ring
      have h16 : v * t / s + 2 * (k^2 * s / u) ≤ 2 * (1-t) := by rw [h15]; nlinarith
      have h17 := div_le_div_of_nonneg_right h16 ht.le
      calc _ = (v * t / s + 2 * (k^2 * s / u)) / t := by field_simp
        _ ≤ _ := h17
        _ = _ := by ring
    have hbr : 0 < W / a + 2 * ((1-t)/t) + M / u + p / s - 2 * v * Z := by
      have e : 2 * v * Z = 2 * (v / s) - 2 * (v * (1/u)) + 2 * (v * k / a) - 2 * (v * (1 / W)) := by
        rw [hZ]; ring
      have : 0 < v * (1/u) := by positivity
      have : 0 < v * (1/W) := by positivity
      rw [e, hPv]; linarith
    have h2 : 0 < 2 / W * (W / a + (1-t)/t + M / u) := by positivity
    have h4 : 0 < ((1-t)/t - p/s) * Z := mul_pos (by linarith) hZ0
    have h18 := mul_nonneg hY0 hbr.le
    linarith [h18, h2, h4, hqW, (by ring : (Y + 2 / W) * (W / a + (1-t)/t + M / u) + ((1-t)/t + p/s) * Y + ((1-t)/t - p/s) * Z + 4 * q / W - 2 * v * Y * Z = Y * (W / a + 2 * ((1-t)/t) + M / u + p / s - 2 * v * Z) + 2 / W * (W / a + (1-t)/t + M / u) + ((1-t)/t - p/s) * Z + 4 * q / W)]

end FHR

namespace FHR

/-- `1 - f M`, with `f = 1 + φ`. -/
noncomputable def tt (φ M : ℝ) : ℝ := 1 - (1 + φ) * M
noncomputable def NN (φ Sg M W : ℝ) : ℝ := Sg * (W - 1) + φ * M * M
noncomputable def aa (φ M W : ℝ) : ℝ := W * (1 - 2 * tt φ M) - M

/-- Points of the curve (E). -/
structure Reg (φ Sg M W : ℝ) : Prop where
  hM : 0 < M
  ht : 0 < tt φ M
  ht2 : tt φ M < 1/2
  hSg : M ≤ Sg
  hW : 0 < W
  hu : 0 < W - M
  hN : 0 < NN φ Sg M W
  ha : 0 < aa φ M W
  hE : NN φ Sg M W * aa φ M W = φ * M * tt φ M * W * (W - M)

/-- The second equation (G). -/
noncomputable def GG (φ Sg M W : ℝ) : ℝ :=
  Real.log (tt φ M) + Real.log (NN φ Sg M W) + 2 * Real.log W - Real.log (W - 1 + φ * M)

theorem Reg.hs {φ Sg M W : ℝ} (hφ : 0 < φ) (h : Reg φ Sg M W) : 0 < W - 1 + φ * M := by
  have hN := h.hN
  unfold NN at hN
  have hp := mul_pos hφ h.hM
  have hS : 0 < Sg := lt_of_lt_of_le h.hM h.hSg
  by_contra hc
  push Not at hc
  have h1 := mul_le_mul_of_nonneg_left hc hS.le
  have h2 := mul_le_mul_of_nonneg_left h.hSg hp.le
  linarith [(by ring : Sg * (W - 1 + φ * M) = Sg * (W - 1) + φ * M * Sg)]

/-- `key` at a point of the curve. -/
theorem Reg.key {φ Sg M W : ℝ} (hφ : 0 < φ) (h : Reg φ Sg M W) :
    0 < Sg / NN φ Sg M (W) + (1 - 2 * tt φ M) / aa φ M (W)
      - 1 / W - 1 / (W - M) ∧
    0 < (Sg / NN φ Sg M (W) + 2 / W - 1 / (W - 1 + φ * M)) *
        (2 * (φ * M * M / NN φ Sg M (W)) + W / aa φ M (W)
          + (1 - tt φ M) / tt φ M + M / (W - M)) -
      (2 * (φ * M * M / NN φ Sg M (W)) - (1 - tt φ M) / tt φ M
          - φ * M / (W - 1 + φ * M)) *
        (Sg / NN φ Sg M (W) + (1 - 2 * tt φ M) / aa φ M (W)
          - 1 / W - 1 / (W - M)) :=
  FHR.key (p := φ * M) (M := M) (t := tt φ M) (W := W) (Sg := Sg) (N := NN φ Sg M W)
    (mul_pos hφ h.hM) h.hM h.ht h.ht2 (by unfold tt; ring) h.hW h.hSg rfl h.hN (h.hs hφ) h.hu
    h.ha h.hE

noncomputable def a2 (φ Sg M : ℝ) : ℝ := Sg * (1 - 2 * tt φ M) - φ * M * tt φ M
noncomputable def a1 (φ Sg M : ℝ) : ℝ :=
  -Sg * M + (1 - 2 * tt φ M) * (φ * M * M - Sg) + φ * M * tt φ M * M
noncomputable def a0 (φ Sg M : ℝ) : ℝ := M * (Sg - φ * M * M)
noncomputable def disc (φ Sg M : ℝ) : ℝ := (a1 φ Sg M)^2 - 4 * a2 φ Sg M * a0 φ Sg M
noncomputable def root (φ Sg M : ℝ) : ℝ :=
  (-(a1 φ Sg M) + Real.sqrt (disc φ Sg M)) / (2 * a2 φ Sg M)

theorem quad_eq (φ Sg M W : ℝ) : a2 φ Sg M * W^2 + a1 φ Sg M * W + a0 φ Sg M =
    NN φ Sg M W * aa φ M W - φ * M * tt φ M * W * (W - M) := by
  unfold a2 a1 a0 NN aa; ring

/-- The leading coefficient is positive on the curve. -/
theorem Reg.a2_pos {φ Sg M W : ℝ} (hφ : 0 < φ) (h : Reg φ Sg M W) : 0 < a2 φ Sg M := by
  have hp := mul_pos hφ h.hM
  have hk : 0 < 1 - 2 * tt φ M := by linarith [h.ht2]
  have hMp : φ * M < 1 := by
    have := h.ht; unfold tt at this; linarith [h.hM, (by ring : (1 + φ) * M = M + φ * M)]
  have hNS : NN φ Sg M W < Sg * W := by
    have h1 : φ * M * M < 1 * M := mul_lt_mul_of_pos_right hMp h.hM
    unfold NN; linarith [h.hSg]
  have hau : aa φ M W < (1 - 2 * tt φ M) * (W - M) := by
    have := mul_pos h.ht h.hM
    unfold aa; linarith [(by ring : (1 - 2 * tt φ M) * (W - M) =
      W * (1 - 2 * tt φ M) - M + 2 * (tt φ M * M))]
  have h1 : NN φ Sg M W * aa φ M W < (Sg * W) * ((1 - 2 * tt φ M) * (W - M)) :=
    mul_lt_mul hNS hau.le h.ha (hNS.le.trans' h.hN.le)
  rw [h.hE] at h1
  have h2 : 0 < (W * (W - M)) * a2 φ Sg M := by
    unfold a2; linarith [(by ring : (W * (W - M)) * (Sg * (1 - 2 * tt φ M) - φ * M * tt φ M) =
      (Sg * W) * ((1 - 2 * tt φ M) * (W - M)) - φ * M * tt φ M * W * (W - M))]
  exact pos_of_mul_pos_of_pos_left' h2 (mul_pos h.hW h.hu)
where
  pos_of_mul_pos_of_pos_left' {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b :=
    (mul_pos_iff_of_pos_left ha).1 h

/-- On the curve, `W` is the larger root. -/
theorem Reg.eq_root {φ Sg M W : ℝ} (hφ : 0 < φ) (h : Reg φ Sg M W) :
    0 < disc φ Sg M ∧ W = root φ Sg M := by
  have h2 := h.a2_pos hφ
  have hq := quad_eq φ Sg M W
  rw [h.hE, sub_self] at hq
  have hk := (h.key hφ).1
  have hpos : 0 < 2 * a2 φ Sg M * W + a1 φ Sg M := by
    have e : 2 * a2 φ Sg M * W + a1 φ Sg M = NN φ Sg M W * aa φ M W *
        (Sg / NN φ Sg M W + (1 - 2 * tt φ M) / aa φ M W - 1 / W - 1 / (W - M)) := by
      have hN := h.hN.ne'
      have ha := h.ha.ne'
      have hW := h.hW.ne'
      have hu := h.hu.ne'
      have e1 : NN φ Sg M W * aa φ M W * (Sg / NN φ Sg M W + (1 - 2 * tt φ M) / aa φ M W
          - 1 / W - 1 / (W - M)) = Sg * aa φ M W + (1 - 2 * tt φ M) * NN φ Sg M W
          - (NN φ Sg M W * aa φ M W) / W - (NN φ Sg M W * aa φ M W) / (W - M) := by
        field_simp
      rw [e1, h.hE]
      have e2 : φ * M * tt φ M * W * (W - M) / W = φ * M * tt φ M * (W - M) := by field_simp
      have e3 : φ * M * tt φ M * W * (W - M) / (W - M) = φ * M * tt φ M * W := by field_simp
      rw [e2, e3]; unfold a2 a1 NN aa; ring
    rw [e]
    exact mul_pos (mul_pos h.hN h.ha) hk
  have hd : disc φ Sg M = (2 * a2 φ Sg M * W + a1 φ Sg M)^2 := by
    unfold disc; linear_combination (-4 * a2 φ Sg M) * hq
  refine ⟨by rw [hd]; positivity, ?_⟩
  unfold root
  rw [hd, Real.sqrt_sq hpos.le]; field_simp; ring

/-- The larger root gives a point of the curve as soon as the leading coefficient is positive. -/
theorem reg_root {φ Sg M : ℝ} (hφ : 0 < φ) (hM : 0 < M) (ht : 0 < tt φ M) (ht2 : tt φ M < 1/2)
    (hSg : M ≤ Sg) (h2 : 0 < a2 φ Sg M) : Reg φ Sg M (root φ Sg M) := by
  have hk : 0 < 1 - 2 * tt φ M := by linarith
  have hk1 : 1 - 2 * tt φ M < 1 := by linarith
  have hp := mul_pos hφ hM
  obtain ⟨l, hl⟩ : ∃ l, l = M / (1 - 2 * tt φ M) := ⟨_, rfl⟩
  have hlM : M < l := by rw [hl, lt_div_iff₀ hk]; nlinarith
  have hl0 : 0 < l := hM.trans hlM
  have hla : aa φ M l = 0 := by unfold aa; rw [hl]; field_simp; ring
  have hql : a2 φ Sg M * l^2 + a1 φ Sg M * l + a0 φ Sg M < 0 := by
    rw [quad_eq, hla]
    have : 0 < φ * M * tt φ M * l * (l - M) :=
      mul_pos (mul_pos (mul_pos hp ht) hl0) (sub_pos.2 hlM)
    linarith
  have hdl : (2 * a2 φ Sg M * l + a1 φ Sg M)^2 < disc φ Sg M := by
    have := mul_neg_of_pos_of_neg h2 hql
    unfold disc; linarith [(by ring : (2 * a2 φ Sg M * l + a1 φ Sg M)^2 =
      (a1 φ Sg M)^2 - 4 * a2 φ Sg M * a0 φ Sg M +
      4 * (a2 φ Sg M * (a2 φ Sg M * l^2 + a1 φ Sg M * l + a0 φ Sg M)))]
  have hd0 : 0 < disc φ Sg M := lt_of_le_of_lt (sq_nonneg _) hdl
  have hlr : l < root φ Sg M := by
    have := Real.lt_sqrt_of_sq_lt hdl
    unfold root
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hqr : a2 φ Sg M * (root φ Sg M)^2 + a1 φ Sg M * root φ Sg M + a0 φ Sg M = 0 := by
    have hs := Real.sq_sqrt hd0.le
    have e : 2 * a2 φ Sg M * root φ Sg M + a1 φ Sg M = Real.sqrt (disc φ Sg M) := by
      unfold root; field_simp; ring
    rw [← e] at hs
    have : 4 * a2 φ Sg M * (a2 φ Sg M * (root φ Sg M)^2 + a1 φ Sg M * root φ Sg M + a0 φ Sg M)
        = 0 := by unfold disc at hs; linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hE := quad_eq φ Sg M (root φ Sg M)
  rw [hqr] at hE
  have hW : 0 < root φ Sg M := hl0.trans hlr
  have hu : 0 < root φ Sg M - M := by linarith
  have ha : 0 < aa φ M (root φ Sg M) := by
    have := mul_lt_mul_of_pos_right hlr hk
    unfold aa at hla ⊢; linarith
  have hE' : NN φ Sg M (root φ Sg M) * aa φ M (root φ Sg M) =
      φ * M * tt φ M * root φ Sg M * (root φ Sg M - M) := by linarith
  have hN : 0 < NN φ Sg M (root φ Sg M) := by
    have : 0 < NN φ Sg M (root φ Sg M) * aa φ M (root φ Sg M) := by
      rw [hE']; exact mul_pos (mul_pos (mul_pos hp ht) hW) hu
    exact (mul_pos_iff_of_pos_right ha).1 this
  exact ⟨hM, ht, ht2, hSg, hW, hu, hN, ha, hE'⟩

/-- The admissible `M` form an interval. -/
theorem a2_mono {φ Sg M M' : ℝ} (hφ : 0 < φ) (hS : 0 < Sg) (ht2 : tt φ M < 1/2)
    (h : M ≤ M') (h2 : 0 < a2 φ Sg M) : 0 < a2 φ Sg M' := by
  have e : a2 φ Sg M' = a2 φ Sg M + 2 * Sg * (1 + φ) * (M' - M)
      + φ * (M' - M) * ((1 + φ) * M + (1 + φ) * M' - 1) := by unfold a2 tt; ring
  have h1 : 1 / 2 < (1 + φ) * M := by unfold tt at ht2; linarith
  have h3 : (1 + φ) * M ≤ (1 + φ) * M' := mul_le_mul_of_nonneg_left h (by linarith)
  have h4 : 0 ≤ M' - M := by linarith
  have h5 : 0 ≤ (1 + φ) * M + (1 + φ) * M' - 1 := by linarith
  rw [e]; positivity

theorem root_diff {φ Sg M : ℝ} (h2 : 0 < a2 φ Sg M) (hd : 0 < disc φ Sg M) :
    DifferentiableAt ℝ (root φ Sg) M := by
  have dt : Differentiable ℝ (tt φ) := by unfold tt; fun_prop
  have d2 : Differentiable ℝ (a2 φ Sg) := by unfold a2; fun_prop
  have d1 : Differentiable ℝ (a1 φ Sg) := by unfold a1; fun_prop
  have d0 : Differentiable ℝ (a0 φ Sg) := by unfold a0; fun_prop
  have dd : Differentiable ℝ (disc φ Sg) := by unfold disc; fun_prop
  have h := ((d1 M).neg.add ((dd M).sqrt hd.ne')).div ((d2 M).const_mul 2)
    (by positivity : (2 * a2 φ Sg M) ≠ 0)
  exact h

/-- Along the curve the second equation falls strictly. -/
theorem G_deriv {φ Sg M : ℝ} (hφ : 0 < φ)
    (hnb : ∀ᶠ m in nhds M, Reg φ Sg m (root φ Sg m)) :
    ∃ g', g' < 0 ∧ HasDerivAt (fun m => GG φ Sg m (root φ Sg m)) g' M := by
  have h := hnb.self_of_nhds
  have hd := (h.eq_root hφ).1
  obtain ⟨D, hD⟩ : ∃ D, HasDerivAt (root φ Sg) D M :=
    ⟨_, (root_diff (h.a2_pos hφ) hd).hasDerivAt⟩
  have key := h.key hφ
  have hs := h.hs hφ
  have hid := hasDerivAt_id' M
  have dt : HasDerivAt (tt φ) (-(1 + φ)) M := by
    have := (hid.const_mul (1 + φ)).const_sub 1
    rw [mul_one] at this
    exact this
  have dN : HasDerivAt (fun m => NN φ Sg m (root φ Sg m)) (Sg * D + 2 * φ * M) M := by
    have := ((hD.sub_const 1).const_mul Sg).add ((hid.const_mul φ).mul hid)
    refine this.congr_deriv ?_
    ring
  have da : HasDerivAt (fun m => aa φ m (root φ Sg m))
      (D * (1 - 2 * tt φ M) + root φ Sg M * (2 * (1 + φ)) - 1) M := by
    have := (hD.mul ((dt.const_mul 2).const_sub 1)).sub hid
    refine this.congr_deriv ?_
    ring
  have ds : HasDerivAt (fun m => root φ Sg m - 1 + φ * m) (D + φ) M := by
    have := (hD.sub_const 1).add (hid.const_mul φ)
    refine this.congr_deriv ?_
    ring
  have du : HasDerivAt (fun m => root φ Sg m - m) (D - 1) M := hD.sub hid
  have hG := (((dt.log h.ht.ne').add (dN.log h.hN.ne')).add ((hD.log h.hW.ne').const_mul 2)).sub
    (ds.log hs.ne')
  have hL := (((((dN.log h.hN.ne').add (da.log h.ha.ne')).sub (hid.log h.hM.ne')).sub
    (dt.log h.ht.ne')).sub (hD.log h.hW.ne')).sub (du.log h.hu.ne')
  have hL0 := (hasDerivAt_const M (Real.log φ)).congr_of_eventuallyEq
    (f₁ := fun m => Real.log (NN φ Sg m (root φ Sg m)) + Real.log (aa φ m (root φ Sg m))
      - Real.log m - Real.log (tt φ m) - Real.log (root φ Sg m) - Real.log (root φ Sg m - m)) (by
      filter_upwards [hnb] with m hm
      have e := congrArg Real.log hm.hE
      rw [Real.log_mul hm.hN.ne' hm.ha.ne',
        Real.log_mul (mul_pos (mul_pos (mul_pos hφ hm.hM) hm.ht) hm.hW).ne' hm.hu.ne',
        Real.log_mul (mul_pos (mul_pos hφ hm.hM) hm.ht).ne' hm.hW.ne',
        Real.log_mul (mul_pos hφ hm.hM).ne' hm.ht.ne', Real.log_mul hφ.ne' hm.hM.ne'] at e
      linarith)
  have hz := hL.unique hL0
  refine ⟨_, ?_, hG⟩
  have hM := h.hM
  have ht := h.ht
  have hW := h.hW
  have hu := h.hu
  have hN := h.hN
  have ha := h.ha
  have hp : (1 + φ) * M = 1 - tt φ M := by unfold tt; ring
  have hadef : aa φ M (root φ Sg M) = root φ Sg M * (1 - 2 * tt φ M) - M := rfl
  generalize NN φ Sg M (root φ Sg M) = N at *
  generalize aa φ M (root φ Sg M) = a at *
  generalize root φ Sg M = W at *
  generalize tt φ M = t at *
  obtain ⟨k1, k2⟩ := key
  generalize hFW : Sg / N + (1 - 2 * t) / a - 1 / W - 1 / (W - M) = FW at *
  generalize hGW : Sg / N + 2 / W - 1 / (W - 1 + φ * M) = GW at *
  have e1 : 2 * (φ * M * M / N) + W / a + (1 - t) / t + M / (W - M) = -(M * D * FW) := by
    have e2 : W / a = (2 * (1 - t) * W - M) / a - 1 := by
      field_simp; rw [hadef]; ring
    have e3 : M * ((Sg * D + 2 * φ * M) / N + (D * (1 - 2 * t) + W * (2 * (1 + φ)) - 1) / a
        - 1 / M - -(1 + φ) / t - D / W - (D - 1) / (W - M)) = 0 := by rw [hz, mul_zero]
    have e4 : M * (1 / M) = 1 := by field_simp
    rw [e2, ← hFW, ← hp]
    linear_combination e3 + e4
  have e5 : 2 * (φ * M * M / N) - (1 - t) / t - φ * M / (W - 1 + φ * M) =
      M * (-(1 + φ) / t + (Sg * D + 2 * φ * M) / N + 2 * (D / W) - (D + φ) / (W - 1 + φ * M))
        - M * D * GW := by
    rw [← hGW, ← hp]; ring
  rw [e1, e5] at k2
  generalize -(1 + φ) / t + (Sg * D + 2 * φ * M) / N + 2 * (D / W)
    - (D + φ) / (W - 1 + φ * M) = g at *
  by_contra hc
  push Not at hc
  have := mul_nonneg (mul_nonneg hM.le hc) k1.le
  linarith [(by ring : GW * -(M * D * FW) - (M * g - M * D * GW) * FW = -(M * g * FW))]

/-- Two points of the curve (E) with the same value in (G) coincide. -/
theorem curve_unique {φ Sg M W M' W' : ℝ} (hφ : 0 < φ) (h : Reg φ Sg M W) (h' : Reg φ Sg M' W')
    (hG : GG φ Sg M W = GG φ Sg M' W') : M = M' ∧ W = W' := by
  have main : ∀ {M W M' W' : ℝ}, Reg φ Sg M W → Reg φ Sg M' W' → M < M' →
      GG φ Sg M' W' < GG φ Sg M W := by
    intro M W M' W' h h' hlt
    have hr : ∀ m, M ≤ m → m ≤ M' → Reg φ Sg m (root φ Sg m) := by
      intro m h1 h2
      have hm : (1 + φ) * M ≤ (1 + φ) * m := mul_le_mul_of_nonneg_left h1 (by linarith)
      have hm' : (1 + φ) * m ≤ (1 + φ) * M' := mul_le_mul_of_nonneg_left h2 (by linarith)
      have t1 := h.ht2
      have t2 := h'.ht
      unfold tt at t1 t2
      exact reg_root hφ (h.hM.trans_le h1) (by unfold tt; linarith) (by unfold tt; linarith)
        (h2.trans h'.hSg)
        (a2_mono hφ (h.hM.trans_le h.hSg) h.ht2 h1 (h.a2_pos hφ))
    have hc : ContinuousOn (fun m => GG φ Sg m (root φ Sg m)) (Set.Icc M M') := by
      intro m hm
      have r := hr m hm.1 hm.2
      have cr := (root_diff (r.a2_pos hφ) (r.eq_root hφ).1).continuousAt
      have ct : ContinuousAt (tt φ) m := by unfold tt; fun_prop
      have cN : ContinuousAt (fun m => NN φ Sg m (root φ Sg m)) m := by unfold NN; fun_prop
      have cs : ContinuousAt (fun m => root φ Sg m - 1 + φ * m) m := by fun_prop
      exact ((((ct.log r.ht.ne').add (cN.log r.hN.ne')).add
        ((cr.log r.hW.ne').const_mul 2)).sub (cs.log (r.hs hφ).ne')).continuousWithinAt
    have ha := strictAntiOn_of_deriv_neg (convex_Icc M M') hc (by
      intro m hm
      rw [interior_Icc] at hm
      obtain ⟨g', hg, hd⟩ := G_deriv (φ := φ) (Sg := Sg) (M := m) hφ (by
        filter_upwards [isOpen_Ioo.mem_nhds hm] with n hn
        exact hr n hn.1.le hn.2.le)
      rw [hd.deriv]; exact hg)
    have := ha (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
    simp only at this
    rwa [← (h.eq_root hφ).2, ← (h'.eq_root hφ).2] at this
  rcases lt_trichotomy M M' with hl | hl | hl
  · exact absurd hG (main h h' hl).ne'
  · subst hl
    exact ⟨rfl, (h.eq_root hφ).2.trans (h'.eq_root hφ).2.symm⟩
  · exact absurd hG (main h' h hl).ne

end FHR

namespace FHR

/-- One step in units where `σ_v = σ_u = Δt = 1`, `φ = 1/σ_e²`. -/
structure NSol (φ α Sg B g S l L p : ℝ) : Prop where
  hS : 0 ≤ S
  hl : l * (1 + g^2 + S*B^2) = B*S + g
  hL : L * (1 + φ + g^2 + (1+φ)*S*B^2) = (1+φ)*B*S + g
  hp : p * (1 + φ + g^2 + (1+φ)*S*B^2) = φ * (1 - B*S*(g-B))
  hSg : Sg * (1 + φ + g^2 + (1+φ)*S*B^2) = 1 + S*((g-B)^2 + 1 + φ)
  soc : 0 < l - α * L^2
  hB : 2 * B * (l - α * L^2) = 1 - 2 * α * L
  hh : (g - B) * (l - α * L^2) = α * L * p

theorem NSol.toReg {φ α Sg B g S l L p : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (H : NSol φ α Sg B g S l L p) :
    0 < L ∧ 0 < p ∧ 0 < g - B ∧ Reg φ Sg (p/φ) (1/(2*α*L)) ∧
    GG φ Sg (p/φ) (1/(2*α*L)) = 2 * Real.log (1/(2*α)) ∧
    (g - B) * NN φ Sg (p/φ) (1/(2*α*L)) = L * p ∧
    B * p = (g - B) * (1/(2*α*L) - 1) ∧
    (B*S+g) * (g-B) * (1/(2*α*L)) = p := by
  obtain ⟨hS, hl, hL, hp, hSg, soc, hB, hh⟩ := H
  obtain ⟨h, hhd⟩ : ∃ h, h = g - B := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = B*S + g := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = l - α * L^2 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = 1 + g^2 + S*B^2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + φ + g^2 + (1+φ)*S*B^2 := ⟨_, rfl⟩
  rw [← hκ] at soc hB hh
  rw [← hhd] at hh hSg hp ⊢
  rw [← hcd] at hl ⊢
  rw [← hd1] at hl
  rw [← hd] at hL hp hSg
  have hd1p : 0 < d1 := by rw [hd1]; positivity
  have hdp : 0 < d := by rw [hd]; positivity
  have hlp : 0 < l := by have : 0 ≤ α * L^2 := by positivity
                         linarith
  have hc : 0 < c := by rw [← hl]; positivity
  have hLp : 0 < L := by
    by_contra hn
    push Not at hn
    have h1 : 0 < 2 * B * κ := by rw [hB]; nlinarith
    have hBp : 0 < B := by
      have := (mul_pos_iff_of_pos_right soc).1 h1; linarith
    have h2 : 0 < L * d := by
      have : 0 ≤ φ * (B * S) := by positivity
      rw [hL]; linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hdp.le]
  have hpp : 0 < p := by
    by_contra hn
    push Not at hn
    have h1 : h * κ ≤ 0 := by
      rw [hh]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hα hLp).le hn
    have h2 : h ≤ 0 := by
      by_contra h'; push Not at h'; linarith [mul_pos h' soc]
    have h3 : φ * (1 - B*S*h) ≤ 0 := by
      rw [← hp]; exact mul_nonpos_of_nonpos_of_nonneg hn hdp.le
    have h4 : 1 ≤ B*S*h := by
      by_contra h'; push Not at h'; linarith [mul_pos hφ (sub_pos.2 h')]
    have h5 : B * S < 0 := by
      by_contra h'; push Not at h'
      linarith [mul_nonpos_of_nonneg_of_nonpos h' h2]
    have h6 : B < 0 := by
      by_contra h'; push Not at h'; linarith [mul_nonneg h' hS]
    linarith
  have hhp : 0 < h := by
    have : 0 < h * κ := by rw [hh]; positivity
    exact (mul_pos_iff_of_pos_right soc).1 this
  have hgp : 0 < g := by
    rcases le_or_gt 0 B with h' | h'
    · linarith
    · linarith [mul_nonpos_of_nonpos_of_nonneg h'.le hS]
  obtain ⟨W, hW⟩ : ∃ W, W = 1/(2*α*L) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = p/φ := ⟨_, rfl⟩
  rw [← hW, ← hM]
  have hWp : 0 < W := by rw [hW]; positivity
  have hMp : 0 < M := by rw [hM]; positivity
  have hW1 : 2*α*L*W = 1 := by rw [hW]; field_simp
  have hpM : φ * M = p := by rw [hM]; field_simp
  have hMd : M * d = 1 - B*S*h := by
    apply mul_left_cancel₀ hφ.ne'; rw [← hp, ← hpM]; ring
  have hg : g = B + h := by linarith
  -- t = g L
  have ht : tt φ M = g * L := by
    apply mul_right_cancel₀ hdp.ne'
    have : (1 - (1+φ)*M) * d = g * L * d := by
      rw [mul_assoc g L d, hL]
      have : (1 - (1+φ)*M) * d = d - (1+φ)*(M*d) := by ring
      rw [this, hMd, hd, hg]; ring
    exact this
  have htp : 0 < tt φ M := by rw [ht]; positivity
  have hBp : B * p = h * (W - 1) := by
    have : B * p * (2*α*L*W) = h * (W * (2*B*κ) - 0) := by linear_combination (-2*B*W) * hh
    rw [hW1, hB] at this
    linear_combination this + (-h) * hW1
  have hLid : L = B * Sg + h * M := by
    apply mul_right_cancel₀ hdp.ne'
    have : (B * Sg + h * M) * d = B * (Sg * d) + h * (M * d) := by ring
    rw [this, hSg, hMd, hL, hg]; ring
  have hN : h * NN φ Sg M W = L * p := by
    unfold NN; rw [hpM]
    linear_combination (-Sg) * hBp - p * hLid
  have hNp : 0 < NN φ Sg M W := by
    have : 0 < h * NN φ Sg M W := by rw [hN]; positivity
    exact (mul_pos_iff_of_pos_left hhp).1 this
  have hd1L : d1 * L = c - g * p := by
    apply mul_right_cancel₀ hdp.ne'
    have : (c - g*p) * d = c * d - g * (p * d) := by ring
    rw [this, hp, mul_assoc, hL, hd1, hd, hcd, hg]; ring
  have hcW : c * h * W = p := by
    have e1 : 2*W*h*l = p + h*L := by
      have : h * l = α*L*(p + h*L) := by rw [← sub_eq_zero]; rw [hκ] at hh; linear_combination hh
      linear_combination (2*W)*this + (p+h*L)*hW1
    have e2 : 2*W*h*c = p*d1 + h*(c - g*p) := by
      linear_combination d1 * e1 - (2*W*h) * hl + h * hd1L
    have e3 : d1 = 1 + B*c + h*g := by rw [hd1, hcd, hg]; ring
    rw [e3] at e2
    have e4 : h * W = h + B * p := by linarith
    linear_combination e2 - c * e4
  have hs1 : h * (W - 1 + p) = p * g := by rw [hg]; linear_combination -hBp
  have hs : 0 < W - 1 + p := by
    have : 0 < h * (W - 1 + p) := by rw [hs1]; positivity
    exact (mul_pos_iff_of_pos_left hhp).1 this
  have hLs : L^2 * (W - 1 + p) = tt φ M * NN φ Sg M W := by
    apply mul_left_cancel₀ hhp.ne'
    rw [ht]; linear_combination L^2 * hs1 - g*L * hN
  have hu : 0 < W - M := by
    have : W - M = (W - 1 + p) + tt φ M := by unfold tt; linear_combination hpM
    linarith
  have hE : NN φ Sg M W * aa φ M W = φ * M * tt φ M * W * (W - M) := by
    have hx : (1+φ)*M = 1 - tt φ M := by unfold tt; ring
    have hut : W - M = (W - 1 + p) + tt φ M := by unfold tt; linear_combination hpM
    have haa : aa φ M W = W * (1 - 2 * tt φ M) - (1 - tt φ M - p) := by
      unfold aa; linear_combination hpM - hx
    generalize NN φ Sg M W = N at *
    generalize tt φ M = t at *
    -- eliminate S
    have f1 : L * (1 - (c - g)*h) = M * ((1+φ)*c - φ*g) := by
      have e : (1+φ)*c - φ*g = L*d := by rw [hL, hcd]; ring
      have e' : 1 - (c-g)*h = M*d := by rw [hMd, hcd]; ring
      rw [e, e']; ring
    have f2 : h*W*(L + L*g*h + p*g) = p*((1 - t) + L*h) := by
      linear_combination (h*W)*f1 + (L*h + (1+φ)*M)*hcW + p*hx - h*W*g*hpM
    have f3 : W*(L^2*N + t*L^2*p + p*t*N) = N*((1-t)*N + L^2*p) := by
      have : (L*p)*(W*(L^2*N + t*L^2*p + p*t*N)) = (L*p)*(N*((1-t)*N + L^2*p)) := by
        rw [← hN, ht]
        have h3 : L * p = h * N := hN.symm
        have q1 : L^2 * p = L * (h * N) := by rw [← h3]; ring
        rw [mul_assoc (g*L) (L^2) p, q1]
        rw [ht] at f2
        linear_combination (L * N^2 * h * 0 + N^3 * 0 + L*N^2) * f2 + (N^2*(1 - g*L)+ N^2*L*h) * h3 * 0
          + ((1 - g*L)*N^2 + L*h*N^2) * h3
      exact mul_left_cancel₀ (mul_pos hLp hpp).ne' this
    have f4 : W*t*(N + p*t + p*(W-1+p)) = N*((1-t)*(W-1+p) + t*p) := by
      apply mul_left_cancel₀ hNp.ne'
      linear_combination (W-1+p)*f3 - (W*(N + t*p) - N*p)*hLs
    rw [haa, hut, hpM]
    linear_combination -f4
  have ha : 0 < aa φ M W := by
    have : 0 < NN φ Sg M W * aa φ M W := by
      rw [hE, hpM]; exact mul_pos (mul_pos (mul_pos hpp htp) hWp) hu
    exact (mul_pos_iff_of_pos_left hNp).1 this
  have ht2 : tt φ M < 1/2 := by
    have : 0 < W * (1 - 2*tt φ M) := by unfold aa at ha; linarith
    linarith [(mul_pos_iff_of_pos_left hWp).1 this]
  have hSgM : M ≤ Sg := by
    have h1 : M * d ≤ Sg * d := by
      rw [hMd, hSg]
      have : 0 ≤ S * (g*h + 1 + φ) := by positivity
      linarith [(by rw [hg]; ring : S * (g*h + 1 + φ) = S*(h^2+1+φ) + B*S*h)]
    exact le_of_mul_le_mul_right h1 hdp
  refine ⟨hLp, hpp, hhp, ⟨hMp, htp, ht2, hSgM, hWp, hu, hNp, ha, hE⟩, ?_, hN, hBp, hcW⟩
  unfold GG
  rw [hpM]
  have e := congrArg Real.log hLs
  rw [Real.log_mul (by positivity) hs.ne', Real.log_mul htp.ne' hNp.ne', Real.log_pow] at e
  have e2 : 1/(2*α) = L * W := by field_simp; linarith
  rw [e2, Real.log_mul hLp.ne' hWp.ne']
  push_cast at e
  linarith

theorem NSol.unique_pos {φ α Sg B g S l L p B' g' S' l' L' p' : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (H : NSol φ α Sg B g S l L p) (H' : NSol φ α Sg B' g' S' l' L' p') :
    B = B' ∧ g = g' ∧ S = S' := by
  obtain ⟨hL, hp, hh, R, hG, hN, hB, hc⟩ := H.toReg hφ hα
  obtain ⟨hL', hp', hh', R', hG', hN', hB', hc'⟩ := H'.toReg hφ hα
  obtain ⟨e1, e2⟩ := curve_unique hφ R R' (hG.trans hG'.symm)
  have ep : p = p' := by field_simp at e1; exact e1
  have eL : L = L' := by
    have := hL.ne'; have := hL'.ne'; have := hα.ne'
    field_simp at e2; linarith
  subst ep eL
  have eh : g - B = g' - B' := mul_right_cancel₀ R.hN.ne' (hN.trans hN'.symm)
  have eB : B = B' := by
    rw [← eh, ← hB] at hB'; exact (mul_right_cancel₀ hp.ne' hB').symm
  subst eB
  have eg : g = g' := by linarith
  subst eg
  refine ⟨rfl, rfl, ?_⟩
  have ec : B*S+g = B*S'+g :=
    mul_right_cancel₀ (mul_pos hh R.hW).ne' (by linarith [hc, hc'])
  by_cases hB0 : B = 0
  · subst hB0
    have a := H.hSg
    have b := H'.hSg
    have : (S - S') * ((g-0)^2 + 1 + φ) = 0 := by linear_combination b - a
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · have : 0 < (g-0)^2 + 1 + φ := by positivity
      linarith
  · exact mul_left_cancel₀ hB0 (by linarith)

theorem NSol.unique_zero {φ Sg B g S l L p B' g' S' l' L' p' : ℝ} (hφ : 0 < φ)
    (H : NSol φ 0 Sg B g S l L p) (H' : NSol φ 0 Sg B' g' S' l' L' p') :
    B = B' ∧ g = g' ∧ S = S' := by
  have aux : ∀ {B g S l L p : ℝ}, NSol φ 0 Sg B g S l L p →
      0 < B ∧ g = B ∧ 0 ≤ S ∧ B^2*(1+S) = 1 ∧
      Sg * ((1+φ)*(1+S) + 1 + (1+φ)*S) = (1+(1+φ)*S)*(1+S) := by
    intro B g S l L p H
    obtain ⟨hS, hl, hL, hp, hSg, soc, hB, hh⟩ := H
    have e0 : l - 0 * L^2 = l := by ring
    rw [e0] at soc hB hh
    have eg : g = B := by
      have : (g - B) * l = 0 := by rw [hh]; ring
      rcases mul_eq_zero.1 this with h | h <;> linarith
    subst eg
    have hBp : 0 < g := by
      have : 0 < 2 * g * l := by rw [hB]; norm_num
      linarith [(mul_pos_iff_of_pos_right soc).1 this]
    have h1 : g^2*(1+S) = 1 := by linear_combination (-2*g)*hl + (1+g^2+S*g^2)*hB
    refine ⟨hBp, rfl, hS, h1, ?_⟩
    linear_combination (1+S)*hSg - Sg*(1+(1+φ)*S)*h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := aux H
  obtain ⟨c1, c2, c3, c4, c5⟩ := aux H'
  have eS : S = S' := by
    have : (S - S') * ((1+φ)^2*((1+S)*(1+S')) + (1+(1+φ)*S)*(1+(1+φ)*S')) = 0 := by
      linear_combination (-((1+φ)*(1+S') + 1 + (1+φ)*S'))*b5 + ((1+φ)*(1+S) + 1 + (1+φ)*S)*c5
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · have : 0 < (1+φ)^2*((1+S)*(1+S')) + (1+(1+φ)*S)*(1+(1+φ)*S') := by positivity
      linarith
  subst eS
  have eB : B = B' := by
    have : B^2 = B'^2 := mul_right_cancel₀ (by positivity : (1+S) ≠ 0) (b4.trans c4.symm)
    exact (sq_eq_sq₀ b1.le c1.le).1 this
  exact ⟨eB, by rw [b2, c2, eB], rfl⟩

theorem NSol.unique {φ α Sg B g S l L p B' g' S' l' L' p' : ℝ} (hφ : 0 < φ) (hα : 0 ≤ α)
    (H : NSol φ α Sg B g S l L p) (H' : NSol φ α Sg B' g' S' l' L' p') :
    B = B' ∧ g = g' ∧ S = S' := by
  rcases hα.eq_or_lt with h | h
  · subst h; exact H.unique_zero hφ H'
  · exact H.unique_pos hφ h H'

end FHR

namespace FHR

/-- One step with exact news, `σ_e = 0`, in units where `σ_v = σ_u = Δt = 1`
(proof by the second lead of readings, SIGMA_E_ZERO.md). -/
structure ZSol (α Sg B g S l L p : ℝ) : Prop where
  hS : 0 ≤ S
  hl : l * (1 + g^2 + S*B^2) = B*S + g
  hL : L * (1 + S*B^2) = B*S
  hp : p * (1 + S*B^2) = 1 - B*S*(g-B)
  hSg : Sg * (1 + S*B^2) = S
  soc : 0 < l - α * L^2
  hB : 2 * B * (l - α * L^2) = 1 - 2 * α * L
  hh : (g - B) * (l - α * L^2) = α * L * p

/-- When `α L = 0` the speculator treats old and new information alike. -/
theorem ZSol.flat {α Sg B g S l L p : ℝ} (H : ZSol α Sg B g S l L p) (h0 : α * L = 0) :
    0 < B ∧ g = B ∧ B^2*(1+S) = 1 ∧ Sg * (1 + 2*S) = S*(1+S) := by
  obtain ⟨hS, hl, hL, hp, hSg, soc, hB, hh⟩ := H
  have e0 : l - α * L^2 = l := by linear_combination (-L)*h0
  rw [e0] at soc hB hh
  have eg : g = B := by
    have : (g - B) * l = 0 := by rw [hh, h0, zero_mul]
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst eg
  have hB' : 2 * g * l = 1 := by linear_combination hB - 2*h0
  have hBp : 0 < g := by
    have : 0 < 2 * g * l := by rw [hB']; norm_num
    linarith [(mul_pos_iff_of_pos_right soc).1 this]
  have h1 : g^2*(1+S) = 1 := by linear_combination (-2*g)*hl + (1+g^2+S*g^2)*hB'
  exact ⟨hBp, rfl, h1, by linear_combination (1+S)*hSg - Sg*S*h1⟩

theorem ZSol.flat_unique {α Sg B g S l L p B' g' S' l' L' p' : ℝ}
    (H : ZSol α Sg B g S l L p) (H' : ZSol α Sg B' g' S' l' L' p')
    (h0 : α * L = 0) (h0' : α * L' = 0) : B = B' ∧ g = g' ∧ S = S' := by
  obtain ⟨b1, b2, b3, b4⟩ := H.flat h0
  obtain ⟨c1, c2, c3, c4⟩ := H'.flat h0'
  have hS := H.hS
  have hS' := H'.hS
  have eS : S = S' := by
    have : (S - S') * (1 + S + S' + 2*(S*S')) = 0 := by
      linear_combination (1+2*S)*c4 - (1+2*S')*b4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · have : 0 < 1 + S + S' + 2*(S*S') := by positivity
      linarith
  subst eS
  have eB : B = B' := by
    have : B^2 = B'^2 := mul_right_cancel₀ (by positivity : (1+S) ≠ 0) (b3.trans c3.symm)
    exact (sq_eq_sq₀ b1.le c1.le).1 this
  exact ⟨eB, by rw [b2, c2, eB], rfl⟩

/-- For `α > 0`, `Σ > 0`: the two equations in `p = μ` and `w = 1/(2αL) - 1`. -/
theorem ZSol.coords {α Sg B g S l L p : ℝ} (hα : 0 < α) (hSg0 : 0 < Sg)
    (H : ZSol α Sg B g S l L p) :
    ∃ w, 0 < w ∧ 0 < p ∧ p < 1 ∧ 0 < B ∧ Sg * w * (2*p-1) = p*(1-p)*(1+w) ∧
      4*α^2 * (Sg * (1-p) * (1+w)^2 * w) = w + p ∧ B^2 * Sg * (w+p) = (1-p)*w ∧
      B * p = (g-B) * w := by
  obtain ⟨hS, hl, hL, hp, hSg, soc, hB, hh⟩ := H
  obtain ⟨h, hhd⟩ : ∃ h, h = g - B := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = l - α * L^2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + S*B^2 := ⟨_, rfl⟩
  have hg : g = B + h := by linarith
  rw [← hκ] at soc hB hh
  rw [← hhd] at hh hp ⊢
  rw [← hd] at hL hp hSg
  have hdp : 0 < d := by rw [hd]; positivity
  have hSp : 0 < S := by rw [← hSg]; positivity
  have hLid : L = B * Sg := by
    apply mul_right_cancel₀ hdp.ne'; rw [hL, mul_assoc, hSg]
  have hBp : 0 < B := by
    by_contra hn
    push Not at hn
    have hL0 : L ≤ 0 := by rw [hLid]; exact mul_nonpos_of_nonpos_of_nonneg hn hSg0.le
    have h1 := mul_nonpos_of_nonneg_of_nonpos hα.le hL0
    have h2 := mul_nonpos_of_nonpos_of_nonneg hn soc.le
    linarith
  have hLp : 0 < L := by rw [hLid]; positivity
  have hpp : 0 < p := by
    by_contra hn
    push Not at hn
    have h1 : h * κ ≤ 0 := by
      rw [hh]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hα hLp).le hn
    have h2 : h ≤ 0 := by
      by_contra h'; push Not at h'; linarith [mul_pos h' soc]
    have h3 := mul_nonpos_of_nonpos_of_nonneg hn hdp.le
    have h4 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hBp hSp).le h2
    linarith
  have hhp : 0 < h := by
    have : 0 < h * κ := by rw [hh]; positivity
    exact (mul_pos_iff_of_pos_right soc).1 this
  have ht : 1 - p = g * L := by
    apply mul_right_cancel₀ hdp.ne'
    have : (1 - p) * d = d - p * d := by ring
    rw [this, hp, mul_assoc g L d, hL, hd, hg]; ring
  have hgp : 0 < g := by linarith
  have htp : 0 < 1 - p := by rw [ht]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = B * p / h := ⟨_, rfl⟩
  have hwp : 0 < w := by rw [hw]; positivity
  have hBpw : B * p = h * w := by rw [hw]; field_simp
  have hW1 : 2*α*L*(1+w) = 1 := by
    apply mul_right_cancel₀ (mul_pos hhp soc).ne'
    linear_combination (2*α*L*κ)*hBpw*(-1) + (2*α*L*B)*hh*(-1) + (h*κ)*hB*0
      + (2*α*L*B)*hh + (2*B*κ)*hh*(-1) + (h*κ)*hB
  have hs1 : h * (w + p) = p * g := by rw [hg]; linear_combination -hBpw
  have hs1' : g * w = B * (w + p) := by rw [hg]; linear_combination -hBpw
  have e1 : B^2 * Sg * (w+p) = (1-p)*w := by
    rw [ht, hLid]; linear_combination (-B*Sg)*hs1'
  have hsp : 0 < w + p := by positivity
  have hdinv : d * (1 - B^2*Sg) = 1 := by
    rw [hd] at hSg ⊢; linear_combination (-B^2)*hSg
  have hds : d * (p * (1+w)) = w + p := by
    linear_combination (w+p)*hdinv + d*e1
  have e2 : 2*(1+w)*B*l = w + B^2*Sg := by
    have a1 : 2*(1+w)*B*κ = w := by linear_combination (1+w)*hB - hW1
    have a2 : 2*(1+w)*(α*L^2) = L := by linear_combination L*hW1
    have : l = κ + α*L^2 := by linarith
    rw [this]; linear_combination a1 + B*a2 + B*hLid
  have e3 : Sg * w * (2*p-1) = p*(1-p)*(1+w) := by
    have b1 : (w + B^2*Sg) * (d + g^2) = 2*(1+w)*B*(B*S+g) := by
      rw [← hl, hd]; linear_combination (-(1 + S*B^2 + g^2))*e2
    have b2 : S = Sg * d := hSg.symm
    rw [b2] at b1
    -- multiply out: everything through e1, hs1', hds
    have c1 : g^2 * w^2 = B^2 * (w+p)^2 := by linear_combination (g*w + B*(w+p))*hs1'
    have c2 : (w + B^2*Sg)*(w+p) = w*(1+w) := by linear_combination e1
    have c3 : Sg*(w+p)*(p*(1+w))*w^2*((w + B^2*Sg) * (d + g^2)) =
        Sg*(w+p)*(p*(1+w))*w^2*(2*(1+w)*B*(B*(Sg*d)+g)) := by rw [b1]
    have c4 : Sg*(w+p)*(p*(1+w))*w^2*((w + B^2*Sg) * (d + g^2)) =
        w*(1+w)*(w+p)*(Sg*w^2 + p*(1+w)*((1-p)*w)) := by
      have : Sg*(w+p)*(p*(1+w))*w^2*((w + B^2*Sg) * (d + g^2)) =
        ((w + B^2*Sg)*(w+p)) * (Sg*w^2*(d*(p*(1+w))) + Sg*(p*(1+w))*(g^2*w^2)) := by ring
      rw [this, c2, hds, c1]
      linear_combination (w*(1+w)*(p*(1+w))*(w+p))*e1
    have c5 : Sg*(w+p)*(p*(1+w))*w^2*(2*(1+w)*B*(B*(Sg*d)+g)) =
        2*(1+w)*w*(w+p)*(Sg*((1-p)*w)*w + (p*(1+w))*((1-p)*w)) := by
      have : Sg*(w+p)*(p*(1+w))*w^2*(2*(1+w)*B*(B*(Sg*d)+g)) =
        2*(1+w)*w*(Sg*w*(B^2*Sg*(w+p))*(d*(p*(1+w)))
          + (p*(1+w))*(B*Sg*(w+p))*(g*w)) := by ring
      rw [this, hds, hs1', e1]
      linear_combination (2*(1+w)*w*(p*(1+w))*(w+p))*e1
    rw [c4, c5] at c3
    have hne : w*w*(1+w)*(w+p) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linear_combination c3
  refine ⟨w, hwp, hpp, by linarith, hBp, e3, ?_, e1, hBpw⟩
  have h5 : 4*α^2*(B^2*Sg^2)*(1+w)^2 = 1 := by
    rw [hLid] at hW1; linear_combination (2*α*(B*Sg)*(1+w) + 1)*hW1
  linear_combination (w+p)*h5 - (4*α^2*Sg*(1+w)^2)*e1

theorem ZSol.unique {α Sg B g S l L p B' g' S' l' L' p' : ℝ} (hα : 0 ≤ α)
    (H : ZSol α Sg B g S l L p) (H' : ZSol α Sg B' g' S' l' L' p') :
    B = B' ∧ g = g' ∧ S = S' := by
  have zero : ∀ {B g S l L p : ℝ}, Sg = 0 → ZSol α Sg B g S l L p → α * L = 0 := by
    intro B g S l L p h0 H
    have hS : S = 0 := by rw [← H.hSg, h0, zero_mul]
    have hL := H.hL
    rw [hS] at hL
    have : L = 0 := by linear_combination hL
    rw [this, mul_zero]
  rcases hα.eq_or_lt with h | hα
  · subst h; exact H.flat_unique H' (zero_mul _) (zero_mul _)
  have hSg0 : 0 ≤ Sg := by
    by_contra hn
    push Not at hn
    have hS := H.hS
    have := mul_neg_of_neg_of_pos hn (by positivity : 0 < 1 + S*B^2)
    linarith [H.hSg]
  rcases hSg0.eq_or_lt with h | hSg0
  · exact H.flat_unique H' (zero h.symm H) (zero h.symm H')
  obtain ⟨w, hw, hp, hp1, hB, e2, e3, e1, eh⟩ := H.coords hα hSg0
  obtain ⟨w', hw', hp', hp1', hB', e2', e3', e1', eh'⟩ := H'.coords hα hSg0
  -- if p < p' then w' < w, and the second equation falls
  have main : ∀ {p w p' w' : ℝ}, 0 < w → 0 < p → p < 1 → 0 < w' → p' < 1 → p < p' →
      Sg * w * (2*p-1) = p*(1-p)*(1+w) → Sg * w' * (2*p'-1) = p'*(1-p')*(1+w') →
      4*α^2 * (Sg * (1-p) * (1+w)^2 * w) = w + p →
      4*α^2 * (Sg * (1-p') * (1+w')^2 * w') = w' + p' → False := by
    intro p w p' w' hw hp hp1 hw' hp1' hlt a a' b b'
    have hk : 0 < 2*p-1 := by
      have : 0 < Sg * w * (2*p-1) := by
        rw [a]; exact mul_pos (mul_pos hp (by linarith)) (by linarith)
      exact (mul_pos_iff_of_pos_left (mul_pos hSg0 hw)).1 this
    have hpt : p'*(1-p') < p*(1-p) := by
      have := mul_pos (sub_pos.2 hlt) (by linarith : 0 < p + p' - 1)
      linarith [(by ring : (p'-p)*(p+p'-1) = p*(1-p) - p'*(1-p'))]
    have hww : w' < w := by
      by_contra hn
      push Not at hn
      -- cross-multiplied: Sg k' w w' = p't'(1+w') w ≤ p't'(1+w) w' < pt(1+w) w' = Sg k w w'
      have q1 : p'*(1-p')*((1+w')*w) ≤ p'*(1-p')*((1+w)*w') :=
        mul_le_mul_of_nonneg_left (by linarith [(by ring : (1+w')*w = w + w*w'),
          (by ring : (1+w)*w' = w' + w*w')]) (mul_pos (by linarith) (by linarith)).le
      have q2 : p'*(1-p')*((1+w)*w') < p*(1-p)*((1+w)*w') :=
        mul_lt_mul_of_pos_right hpt (mul_pos (by linarith) hw')
      have q3 : 0 < Sg*(w*w')*(2*p' - 2*p) :=
        mul_pos (mul_pos hSg0 (mul_pos hw hw')) (by linarith)
      have r1 : Sg*(w*w')*(2*p'-1) = p'*(1-p')*((1+w')*w) := by linear_combination w*a'
      have r2 : Sg*(w*w')*(2*p-1) = p*(1-p)*((1+w)*w') := by linear_combination w'*a
      linarith [(by ring : Sg*(w*w')*(2*p' - 2*p) = Sg*(w*w')*(2*p'-1) - Sg*(w*w')*(2*p-1))]
    -- (1-p')(1+w')² < (1-p)(1+w)², and w'/(w'+p') < w/(w+p)
    have s1 : (1-p')*(1+w')^2 < (1-p)*(1+w)^2 := by
      have : (1+w')^2 < (1+w)^2 := by
        apply pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      exact mul_lt_mul (by linarith) this.le (by positivity) (by linarith)
    have s2 : w'*(w+p) < w*(w'+p') := by
      have := mul_lt_mul hww hlt.le hp hw.le
      linarith [(by ring : w'*(w+p) = w*w' + w'*p), (by ring : w*(w'+p') = w*w' + w*p')]
    have s3 : ((1-p')*(1+w')^2)*(w'*(w+p)) < ((1-p)*(1+w)^2)*(w*(w'+p')) :=
      mul_lt_mul s1 s2.le (mul_pos hw' (by linarith))
        (mul_pos (by linarith) (by positivity)).le
    have s4 : 4*α^2*Sg*(((1-p')*(1+w')^2)*(w'*(w+p)))
        = 4*α^2*Sg*(((1-p)*(1+w)^2)*(w*(w'+p'))) := by
      linear_combination (w+p)*b' - (w'+p')*b
    exact (mul_lt_mul_of_pos_left s3 (by positivity : 0 < 4*α^2*Sg)).ne s4
  have ep : p = p' := by
    rcases lt_trichotomy p p' with h | h | h
    · exact (main hw hp hp1 hw' hp1' h e2 e2' e3 e3').elim
    · exact h
    · exact (main hw' hp' hp1' hw hp1 h e2' e2 e3' e3).elim
  subst ep
  have ht : 0 < 1 - p := by linarith
  have ew : w = w' := by
    have : (p*(1-p)) * w = (p*(1-p)) * w' := by linear_combination w'*e2 - w*e2'
    exact mul_left_cancel₀ (mul_pos hp ht).ne' this
  subst ew
  have eB : B = B' := by
    have : B^2 = B'^2 := by
      apply mul_right_cancel₀ (mul_pos hSg0 (by positivity : 0 < w + p)).ne'
      linear_combination e1 - e1'
    exact (sq_eq_sq₀ hB.le hB'.le).1 this
  subst eB
  have eg : g = g' := by
    have : (g - B) = (g' - B) := mul_right_cancel₀ hw.ne' (eh.symm.trans eh')
    linarith
  refine ⟨rfl, eg, ?_⟩
  have h6 : (S - S') * (1 - Sg*B^2) = 0 := by linear_combination H'.hSg - H.hSg
  rcases mul_eq_zero.1 h6 with h | h
  · linarith
  · have a := H.hSg
    exfalso
    have : Sg = 0 := by linear_combination a + S*h
    linarith

end FHR

namespace FHR

/-- One date of the equilibrium of Theorem IA.1 as printed: all of (IA.4), all of (IA.6) and
(IA.8). `α₁, α₁', α₁'', δ₁, S₁` belong to date `t-1`, `α, α', α'', δ, Sg` to date `t`.
Only `0 ≤ S₁` (a variance) is added. -/
structure Step (σv σu σe Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁ : ℝ) :
    Prop where
  var : 0 ≤ S₁
  lam_eq : lam = (β*S₁ + γ*σv^2) / (β^2*S₁*Δ + γ^2*σv^2 + σu^2)
  mu_eq : mu = ((σu^2 + β^2*S₁*Δ - β*γ*S₁)*σv^2) /
    ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2)
  Lam_eq : Lam = lam - rho*mu
  Lam_eq' : Lam = (β*S₁*(σv^2 + σe^2) + γ*σv^2*σe^2) /
    ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2)
  rho_eq : rho = γ*σv^2 / (β^2*S₁*Δ + γ^2*σv^2 + σu^2)
  Om_eq : Om = S₁ + σv^2*Δ - (β^2*S₁^2 + 2*β*γ*S₁*σv^2 + γ^2*σv^4) /
    (β^2*S₁*Δ + γ^2*σv^2 + σu^2) * Δ
  Sg_eq : Sg = S₁ + σv^2*Δ - (β^2*S₁^2*(σv^2 + σe^2) + β^2*S₁*Δ*σv^4 + σv^4*σu^2
      + γ^2*σv^4*σe^2 + 2*β*γ*S₁*σv^2*σe^2) /
    ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2) * Δ
  beta_eq : β*Δ = (1 - 2*α*Lam) / (2*(lam - α*Lam^2))
  gamma_eq : γ = (1 - 2*α*Lam*(1 - mu)) / (2*(lam - α*Lam^2))
  a_eq : α₁ = β*Δ*(1 - lam*(β*Δ)) + α*(1 - Lam*(β*Δ))^2
  a'_eq : α₁' = α*(1 - mu - Lam*γ)^2 + γ*(1 - lam*γ)
  a''_eq : α₁'' = β*Δ + γ*(1 - 2*lam*(β*Δ)) + 2*α*(1 - Lam*(β*Δ))*(1 - mu - Lam*γ)
  d_eq : δ₁ = α*(Lam^2*σu^2 + mu^2*σe^2)*Δ + α'*σv^2*Δ + δ
  soc : 0 < lam - α*Lam^2

section
variable {σv σu σe Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁ : ℝ}

/-- `α` never falls backwards in time, so `α_t ≥ 0` follows from `α_T = 0`. -/
theorem Step.alpha_le
    (h : Step σv σu σe Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁) : α ≤ α₁ := by
  have hb := h.beta_eq
  have hs := h.soc
  rw [eq_div_iff (by positivity)] at hb
  have : α₁ = α + (lam - α*Lam^2) * (β*Δ)^2 := by
    rw [h.a_eq]; linear_combination (-(β*Δ))*hb
  rw [this]
  linarith [mul_nonneg hs.le (sq_nonneg (β*Δ))]

theorem Step.normalize (hv : 0 < σv) (hu : 0 < σu) (he : 0 < σe) (hΔ : 0 < Δ)
    (h : Step σv σu σe Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁) :
    NSol (σv^2/σe^2) (α*σv/σu) (Sg/(σv^2*Δ)) (β*Δ*σv/σu) (γ*σv/σu) (S₁/(σv^2*Δ))
      (lam*σu/σv) (Lam*σu/σv) mu := by
  obtain ⟨hS, e1, e2, -, e3, -, -, e4, e5, e6, -, -, -, -, soc⟩ := h
  have hD1 : 0 < β^2*S₁*Δ + γ^2*σv^2 + σu^2 := by positivity
  have hD : 0 < (β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2 := by positivity
  have hk : 0 < 2*(lam - α*Lam^2) := by linarith
  rw [eq_div_iff hD1.ne'] at e1
  rw [eq_div_iff hD.ne'] at e2 e3
  rw [eq_div_iff hk.ne'] at e5 e6
  have e4' : Sg * ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2) =
      (S₁ + σv^2*Δ) * ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2)
      - (β^2*S₁^2*(σv^2 + σe^2) + β^2*S₁*Δ*σv^4 + σv^4*σu^2
      + γ^2*σv^4*σe^2 + 2*β*γ*S₁*σv^2*σe^2) * Δ := by
    rw [e4, sub_mul]; congr 1; field_simp
  have hk2 : lam*σu/σv - α*σv/σu*(Lam*σu/σv)^2 = (lam - α*Lam^2)*σu/σv := by field_simp
  constructor
  · positivity
  · field_simp; linear_combination e1
  · field_simp; linear_combination e3
  · field_simp; linear_combination e2
  · field_simp; linear_combination e4'
  · rw [hk2]; positivity
  · rw [hk2]; field_simp; linear_combination e5
  · rw [hk2]; field_simp; linear_combination (e6 - e5)/2

theorem Step.normalize_zero (hv : 0 < σv) (hu : 0 < σu) (hΔ : 0 < Δ)
    (h : Step σv σu 0 Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁) :
    ZSol (α*σv/σu) (Sg/(σv^2*Δ)) (β*Δ*σv/σu) (γ*σv/σu) (S₁/(σv^2*Δ))
      (lam*σu/σv) (Lam*σu/σv) mu := by
  obtain ⟨hS, e1, e2, -, e3, -, -, e4, e5, e6, -, -, -, -, soc⟩ := h
  have hD1 : 0 < β^2*S₁*Δ + γ^2*σv^2 + σu^2 := by positivity
  have hD0 : 0 < β^2*S₁*Δ + σu^2 := by positivity
  have z : (β^2*S₁*Δ + γ^2*σv^2 + σu^2)*(0:ℝ)^2 + (β^2*S₁*Δ + σu^2)*σv^2 =
      (β^2*S₁*Δ + σu^2)*σv^2 := by ring
  have hD : 0 < (β^2*S₁*Δ + σu^2)*σv^2 := by positivity
  have hk : 0 < 2*(lam - α*Lam^2) := by linarith
  rw [z] at e2 e3 e4
  rw [eq_div_iff hD1.ne'] at e1
  rw [eq_div_iff hD.ne'] at e2 e3
  rw [eq_div_iff hk.ne'] at e5 e6
  have e2' : mu * (β^2*S₁*Δ + σu^2) = σu^2 + β^2*S₁*Δ - β*γ*S₁ :=
    mul_right_cancel₀ (by positivity : σv^2 ≠ 0) (by linear_combination e2)
  have e3' : Lam * (β^2*S₁*Δ + σu^2) = β*S₁ :=
    mul_right_cancel₀ (by positivity : σv^2 ≠ 0) (by linear_combination e3)
  have e4' : Sg * (β^2*S₁*Δ + σu^2) = S₁ * σu^2 := by
    apply mul_right_cancel₀ (by positivity : σv^2 ≠ 0)
    rw [e4]; field_simp; ring
  have hk2 : lam*σu/σv - α*σv/σu*(Lam*σu/σv)^2 = (lam - α*Lam^2)*σu/σv := by field_simp
  constructor
  · positivity
  · field_simp; linear_combination e1
  · field_simp; linear_combination e3'
  · field_simp; linear_combination e2'
  · field_simp; linear_combination e4'
  · rw [hk2]; positivity
  · rw [hk2]; field_simp; linear_combination e5
  · rw [hk2]; field_simp; linear_combination (e6 - e5)/2

/-- **The conjecture of p. 9.** For all `σ_v, σ_u, Δt > 0`, `σ_e ≥ 0`, `α_t ≥ 0` and `Σ_t`, the system
(IA.4), (IA.6) has at most one solution with the second-order condition (IA.8). -/
theorem one_step_unique (hv : 0 < σv) (hu : 0 < σu) (he : 0 ≤ σe) (hΔ : 0 < Δ) (hα : 0 ≤ α)
    {β₂ γ₂ lam₂ mu₂ Lam₂ rho₂ Om₂ S₂ α₂ α₂' α₂'' δ₂ : ℝ}
    (h : Step σv σu σe Δ α α' α'' δ Sg β γ lam mu Lam rho Om S₁ α₁ α₁' α₁'' δ₁)
    (k : Step σv σu σe Δ α α' α'' δ Sg β₂ γ₂ lam₂ mu₂ Lam₂ rho₂ Om₂ S₂ α₂ α₂' α₂'' δ₂) :
    (lam = lam₂ ∧ mu = mu₂ ∧ Lam = Lam₂) ∧ β = β₂ ∧ γ = γ₂ ∧ S₁ = S₂ ∧ rho = rho₂ ∧ Om = Om₂ ∧
      α₁ = α₂ ∧ α₁' = α₂' ∧ α₁'' = α₂'' ∧ δ₁ = δ₂ := by
  obtain ⟨i1, i2, i3⟩ : β*Δ*σv/σu = β₂*Δ*σv/σu ∧ γ*σv/σu = γ₂*σv/σu ∧
      S₁/(σv^2*Δ) = S₂/(σv^2*Δ) := by
    rcases he.eq_or_lt with h0 | he
    · subst h0
      exact (h.normalize_zero hv hu hΔ).unique (by positivity) (k.normalize_zero hv hu hΔ)
    · exact (h.normalize hv hu he hΔ).unique (by positivity) (by positivity)
        (k.normalize hv hu he hΔ)
  have j1 : β = β₂ := by field_simp at i1; exact i1
  have j2 : γ = γ₂ := by field_simp at i2; exact i2
  have j3 : S₁ = S₂ := by field_simp at i3; exact i3
  subst j1 j2 j3
  have l1 : lam = lam₂ := h.lam_eq.trans k.lam_eq.symm
  have l2 : mu = mu₂ := h.mu_eq.trans k.mu_eq.symm
  have l3 : Lam = Lam₂ := h.Lam_eq'.trans k.Lam_eq'.symm
  subst l1 l2 l3
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, h.rho_eq.trans k.rho_eq.symm, h.Om_eq.trans k.Om_eq.symm,
    h.a_eq.trans k.a_eq.symm, h.a'_eq.trans k.a'_eq.symm, h.a''_eq.trans k.a''_eq.symm,
    h.d_eq.trans k.d_eq.symm⟩

end

/-- The whole system (IA.4), (IA.6), (IA.7), (IA.8) for `t = 1, …, T`. -/
structure System (σv σu σe Δ : ℝ) (T : ℕ)
    (α α' α'' δ β γ lam mu Lam rho Om Sg : ℕ → ℝ) : Prop where
  step : ∀ t < T, Step σv σu σe Δ (α (t+1)) (α' (t+1)) (α'' (t+1)) (δ (t+1)) (Sg (t+1))
    (β (t+1)) (γ (t+1)) (lam (t+1)) (mu (t+1)) (Lam (t+1)) (rho (t+1)) (Om (t+1))
    (Sg t) (α t) (α' t) (α'' t) (δ t)
  terminal : α T = 0 ∧ α' T = 0 ∧ α'' T = 0 ∧ δ T = 0

theorem System.alpha_nonneg {σv σu σe Δ : ℝ} {T : ℕ}
    {α α' α'' δ β γ lam mu Lam rho Om Sg : ℕ → ℝ}
    (h : System σv σu σe Δ T α α' α'' δ β γ lam mu Lam rho Om Sg) :
    ∀ n t, t + n = T → 0 ≤ α t := by
  intro n
  induction n with
  | zero => intro t ht; have : t = T := by omega
            rw [this, h.terminal.1]
  | succ n ih => intro t ht
                 exact (ih (t+1) (by omega)).trans (h.step t (by omega)).alpha_le

/-- For each terminal variance `Σ_T` the backward recursion has at most one path. -/
theorem system_unique {σv σu σe Δ : ℝ} (hv : 0 < σv) (hu : 0 < σu) (he : 0 ≤ σe) (hΔ : 0 < Δ)
    {T : ℕ} {α α' α'' δ β γ lam mu Lam rho Om Sg a a' a'' d b g l m L r O S : ℕ → ℝ}
    (h : System σv σu σe Δ T α α' α'' δ β γ lam mu Lam rho Om Sg)
    (k : System σv σu σe Δ T a a' a'' d b g l m L r O S) (hT : Sg T = S T) :
    (∀ t ≤ T, α t = a t ∧ α' t = a' t ∧ α'' t = a'' t ∧ δ t = d t ∧ Sg t = S t) ∧
    (∀ t < T, β (t+1) = b (t+1) ∧ γ (t+1) = g (t+1) ∧ lam (t+1) = l (t+1) ∧
      mu (t+1) = m (t+1) ∧ Lam (t+1) = L (t+1) ∧ rho (t+1) = r (t+1) ∧ Om (t+1) = O (t+1)) := by
  have A : ∀ n t, t + n = T →
      α t = a t ∧ α' t = a' t ∧ α'' t = a'' t ∧ δ t = d t ∧ Sg t = S t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : t = T := by omega
      subst this
      obtain ⟨h1, h2, h3, h4⟩ := h.terminal
      obtain ⟨k1, k2, k3, k4⟩ := k.terminal
      exact ⟨h1.trans k1.symm, h2.trans k2.symm, h3.trans k3.symm, h4.trans k4.symm, hT⟩
    | succ n ih =>
      intro t ht
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (t+1) (by omega)
      have s := k.step t (by omega)
      rw [← i1, ← i2, ← i3, ← i4, ← i5] at s
      obtain ⟨-, -, -, q, -, -, q1, q2, q3, q4⟩ := one_step_unique hv hu he hΔ
        (h.alpha_nonneg n (t+1) (by omega)) (h.step t (by omega)) s
      exact ⟨q1, q2, q3, q4, q⟩
  refine ⟨fun t ht => A (T - t) t (by omega), fun t ht => ?_⟩
  obtain ⟨i1, i2, i3, i4, i5⟩ := A (T - (t+1)) (t+1) (by omega)
  have s := k.step t ht
  rw [← i1, ← i2, ← i3, ← i4, ← i5] at s
  obtain ⟨⟨q1, q2, q3⟩, q4, q5, -, q6, q7, -⟩ := one_step_unique hv hu he hΔ
    (h.alpha_nonneg (T - (t+1)) (t+1) (by omega)) (h.step t ht) s
  exact ⟨q4, q5, q1, q2, q3, q6, q7⟩

/-- The two printed forms of `Λ_t` in (IA.4) agree, so `Step` asks nothing twice. -/
theorem Lam_forms {σv σu σe Δ β γ S₁ : ℝ} (hv : 0 < σv) (hu : 0 < σu) (hΔ : 0 < Δ)
    (hS : 0 ≤ S₁) :
    (β*S₁ + γ*σv^2) / (β^2*S₁*Δ + γ^2*σv^2 + σu^2) -
      γ*σv^2 / (β^2*S₁*Δ + γ^2*σv^2 + σu^2) * (((σu^2 + β^2*S₁*Δ - β*γ*S₁)*σv^2) /
        ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2)) =
    (β*S₁*(σv^2 + σe^2) + γ*σv^2*σe^2) /
      ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2) := by
  have hD1 : (β^2*S₁*Δ + γ^2*σv^2 + σu^2) ≠ 0 := by positivity
  have hD : ((β^2*S₁*Δ + γ^2*σv^2 + σu^2)*σe^2 + (β^2*S₁*Δ + σu^2)*σv^2) ≠ 0 := by positivity
  rw [div_mul_div_comm, div_sub_div _ _ hD1 (mul_ne_zero hD1 hD),
    div_eq_div_iff (mul_ne_zero hD1 (mul_ne_zero hD1 hD)) hD]
  ring

/-- The system has solutions, so the statement is not empty: an exact one for `t = T`. -/
theorem step_example : Step 1 1 1 1 0 0 0 0 (28/15) (1/2) (1/2) 1 (4/15) (14/15) (1/4) 2 3
    (1/4) (1/4) (1/2) 0 := by
  constructor <;> norm_num

/-- An exact solution with exact news, `σ_e = 0`. -/
theorem step_example_zero : Step 1 1 0 1 0 0 0 0 (12/7) (1/2) (1/2) 1 (4/7) (6/7) (1/4) 2 3
    (1/4) (1/4) (1/2) 0 := by
  constructor <;> norm_num

/-- Without `0 ≤ Σ_{t-1}` the claim is false: at the last date the printed equations have a second
solution with (IA.8), and with a negative `Σ_{t-1}` (found by the second lead of readings). -/
theorem second_root_negative : ∃ b l m L r : ℝ,
    l = (b*(-23/30) + b) / (b^2*(-23/30) + b^2 + 1) ∧
    m = (1 + b^2*(-23/30) - b*b*(-23/30)) / ((b^2*(-23/30) + b^2 + 1) + (b^2*(-23/30) + 1)) ∧
    L = l - r*m ∧ r = b / (b^2*(-23/30) + b^2 + 1) ∧
    (28/15 : ℝ) = -23/30 + 1 - (b^2*(-23/30)^2*(1+1) + b^2*(-23/30) + 1 + b^2 + 2*b*b*(-23/30)) /
      ((b^2*(-23/30) + b^2 + 1) + (b^2*(-23/30) + 1)) ∧
    b = (1 - 2*0*L) / (2*(l - 0*L^2)) ∧ 0 < l - 0*L^2 := by
  have h : Real.sqrt (30/7) ^ 2 = 30/7 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (30/7) := Real.sqrt_pos.2 (by norm_num)
  generalize Real.sqrt (30/7) = b at h hp
  have hb : b * b = 30/7 := by rw [← h]; ring
  refine ⟨b, b*(7/60), -7/2, b*(7/60) - b/2*(-7/2), b/2, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h]; field_simp; norm_num
  · rw [h, hb]; norm_num
  · rw [h]; norm_num
  · rw [h, show 2*b*b*(-23/30:ℝ) = 2*(b*b)*(-23/30) by ring, hb]; norm_num
  · have hne : 2*(b*(7/60) - 0*(b*(7/60) - b/2*(-7/2))^2) ≠ 0 := by
      have : 0 < b*(7/60) := by positivity
      rw [zero_mul, sub_zero]; positivity
    rw [eq_div_iff hne]; linear_combination (7/30)*h
  · have : 0 < b*(7/60) := by positivity
    linarith

end FHR

#print axioms FHR.one_step_unique
#print axioms FHR.system_unique
#print axioms FHR.Lam_forms
#print axioms FHR.step_example
#print axioms FHR.step_example_zero
#print axioms FHR.second_root_negative
