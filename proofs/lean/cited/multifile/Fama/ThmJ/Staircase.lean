import Fama.ThmJ.Base

/-!
# Theorem J (d): E2 profit-on-envelope and E4 free-entry staircase  (a > 0; a = 0 closed forms of E5)
-/
namespace Fama.ThmJ

noncomputable section

open Set

/-! ## (1) E2: per-insider profit is `Φ(V)/N` -/

/-- E2, algebra over ℝ. `V > 2k`, `c = cfun`, `b = c/V`, `β = c/(N V)`, `T = β √(V/2k)`,
`u = √(V/2k)`: profit `(β − β²/(2T)) V − k T = β V (1 − 1/u) = Φ(V)/N`. -/
theorem E2_profit_stair (Sig a sz k V N : ℝ) (hk : 0 < k) (hV : 2 * k < V) (hN : 0 < N) :
    let c := cfun Sig a sz V
    let β := c / (N * V)
    let u := Real.sqrt (V / (2 * k))
    let T := β * u
    (β - β ^ 2 / (2 * T)) * V - k * T = β * V * (1 - 1 / u) ∧
      β * V * (1 - 1 / u) = Phi Sig a sz k V / N := by
  intro c β u T
  have hV0 : 0 < V := by linarith
  have hu2 : u ^ 2 = V / (2 * k) := Real.sq_sqrt (by positivity)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hVu : V = 2 * k * u ^ 2 := by rw [hu2]; field_simp
  have hinv : Real.sqrt (2 * k / V) = 1 / u := by
    have : 2 * k / V = (1 / u) ^ 2 := by rw [one_div, inv_pow, hu2]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  constructor
  · by_cases hb : β = 0
    · simp [T, hb]
    · have : T = β * u := rfl
      rw [this, hVu]
      field_simp
      ring
  · have hc : c = N * β * V := by simp only [β]; field_simp
    unfold Phi
    rw [hinv]
    show β * V * (1 - 1 / u) = c * (1 - 1 / u) / N
    rw [hc]; field_simp


/-! ## (2) Calculus of `Φ` via `w = √V` -/

/-- `ψ(w) = Φ(w²)`: `ψ(w) = σ_z √(Σ − 2a w²) (1 − √(2k)/w)`. -/
def psi (Sig a sz k w : ℝ) : ℝ := sz * Real.sqrt (Sig - 2 * a * w ^ 2) * (1 - Real.sqrt (2 * k) / w)

theorem Phi_eq_psi (Sig a sz k V : ℝ) (hV : 0 < V) :
    Phi Sig a sz k V = psi Sig a sz k (Real.sqrt V) := by
  unfold Phi psi cfun
  rw [Real.sq_sqrt hV.le, Real.sqrt_div' _ hV.le]

/-- `ψ'(w) = σ_z (Σ√(2k) − 2a w³)/(√A w²)`, `A = Σ − 2a w²`. -/
theorem psi_hasDerivAt (Sig a sz k w : ℝ) (hw : 0 < w) (hA : 0 < Sig - 2 * a * w ^ 2) :
    HasDerivAt (psi Sig a sz k)
      (sz * (Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3) /
        (Real.sqrt (Sig - 2 * a * w ^ 2) * w ^ 2)) w := by
  have hA' : Real.sqrt (Sig - 2 * a * w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have h1 : HasDerivAt (fun w : ℝ => Sig - 2 * a * w ^ 2) (-(2 * a * (2 * w))) w := by
    have := ((hasDerivAt_pow 2 w).const_mul (2 * a)).const_sub Sig
    simpa using this
  have h2 := h1.sqrt hA.ne'
  have h3 : HasDerivAt (fun w : ℝ => 1 - Real.sqrt (2 * k) / w)
      (-((0 * w - Real.sqrt (2 * k) * 1) / w ^ 2)) w := by
    have := ((hasDerivAt_const w (Real.sqrt (2 * k))).div (hasDerivAt_id w) hw.ne').const_sub 1
    simpa using this
  have h4 := (h2.const_mul sz).mul h3
  unfold psi
  convert h4 using 1
  have hs : Real.sqrt (Sig - 2 * a * w ^ 2) ^ 2 = Sig - 2 * a * w ^ 2 := Real.sq_sqrt hA.le
  field_simp
  rw [hs]; ring

/-- Standing parameter assumptions (informative regime `Σ > 4ak`, `a > 0`). -/
structure Par (Sig a sz k : ℝ) : Prop where
  ha : 0 < a
  hsz : 0 < sz
  hk : 0 < k
  hSig : 4 * a * k < Sig

/-- `w_c = (Σ √(2k) /(2a))^{1/3}`, `v_crit = w_c²`: the point `2a V^{3/2} = Σ √(2k)`. -/
def wcrit (Sig a k : ℝ) : ℝ := (Sig * Real.sqrt (2 * k) / (2 * a)) ^ ((1 : ℝ) / 3)

/-- `v_crit` of the paper. -/
def vcrit (Sig a k : ℝ) : ℝ := wcrit Sig a k ^ 2

section calc_Phi
variable {Sig a sz k : ℝ}

theorem wcrit_pos (h : Par Sig a sz k) : 0 < wcrit Sig a k := by
  have := h.ha; have := h.hk; have := h.hSig
  unfold wcrit
  apply Real.rpow_pos_of_pos
  have : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < Sig := by nlinarith [mul_pos h.ha h.hk]
  positivity

theorem wcrit_cube (h : Par Sig a sz k) : wcrit Sig a k ^ 3 = Sig * Real.sqrt (2 * k) / (2 * a) := by
  have hpos : 0 < Sig * Real.sqrt (2 * k) / (2 * a) := by
    have := h.ha; have := h.hk; have := h.hSig
    have : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
    have : 0 < Sig := by nlinarith [mul_pos h.ha h.hk]
    positivity
  unfold wcrit
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num

/-- `r = √(2k) < w_c`, i.e. `2k < v_crit`. -/
theorem sqrt2k_lt_wcrit (h : Par Sig a sz k) : Real.sqrt (2 * k) < wcrit Sig a k := by
  have ha := h.ha; have hk := h.hk; have hS := h.hSig
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have hw := wcrit_pos h
  have hc := wcrit_cube h
  by_contra hcon
  push Not at hcon
  have h3 : wcrit Sig a k ^ 3 ≤ Real.sqrt (2 * k) ^ 3 := pow_le_pow_left₀ hw.le hcon 3
  rw [hc] at h3
  have : Sig * Real.sqrt (2 * k) / (2 * a) = Real.sqrt (2 * k) * (Sig / (2 * a)) := by ring
  rw [this] at h3
  have h4 : Real.sqrt (2 * k) ^ 3 = Real.sqrt (2 * k) * (2 * k) := by rw [pow_succ, hr2]; ring
  rw [h4] at h3
  have h5 : Sig / (2 * a) ≤ 2 * k := le_of_mul_le_mul_left h3 hr
  rw [div_le_iff₀ (by positivity)] at h5
  nlinarith

/-- `v_crit < Σ/(2a)` (inside the informative region). -/
theorem vcrit_lt (h : Par Sig a sz k) : 2 * a * wcrit Sig a k ^ 2 < Sig := by
  have ha := h.ha; have hk := h.hk; have hS := h.hSig
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have hw := wcrit_pos h
  have hc := wcrit_cube h
  have hr' := sqrt2k_lt_wcrit h
  by_contra hcon
  push Not at hcon
  -- 2a w² ≥ Σ and 2a w³ = Σ r  ⇒  w ≤ r
  have h1 : 2 * a * wcrit Sig a k ^ 3 = Sig * Real.sqrt (2 * k) := by
    rw [hc]; field_simp
  have : Sig * wcrit Sig a k ≤ 2 * a * wcrit Sig a k ^ 3 := by nlinarith
  rw [h1] at this
  have := le_of_mul_le_mul_left (by linarith : Sig * wcrit Sig a k ≤ Sig * Real.sqrt (2 * k))
    (by nlinarith : 0 < Sig)
  linarith

theorem A_pos_of_le (h : Par Sig a sz k) {w : ℝ} (hw : w ≤ wcrit Sig a k) (hw0 : 0 ≤ w) :
    0 < Sig - 2 * a * w ^ 2 := by
  have := vcrit_lt h
  have := h.ha
  have : w ^ 2 ≤ wcrit Sig a k ^ 2 := pow_le_pow_left₀ hw0 hw 2
  nlinarith

theorem psi_strictMonoOn (h : Par Sig a sz k) :
    StrictMonoOn (psi Sig a sz k) (Icc (Real.sqrt (2 * k)) (wcrit Sig a k)) := by
  have hr' := sqrt2k_lt_wcrit h
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith [h.hk])
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le hr hw.1
    exact (psi_hasDerivAt Sig a sz k w hw0 (A_pos_of_le h hw.2 hw0.le)).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    have hw0 : 0 < w := lt_trans hr hw.1
    have hA := A_pos_of_le h hw.2.le hw0.le
    rw [(psi_hasDerivAt Sig a sz k w hw0 hA).deriv]
    have hc := wcrit_cube h
    have hcub : w ^ 3 < wcrit Sig a k ^ 3 := pow_lt_pow_left₀ hw.2 hw0.le (by norm_num)
    have : 0 < Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3 := by
      have h2 : 2 * a * wcrit Sig a k ^ 3 = Sig * Real.sqrt (2 * k) := by rw [hc]; field_simp [h.ha.ne']
      nlinarith [h.ha]
    have := h.hsz
    have := Real.sqrt_pos.mpr hA
    positivity

end calc_Phi

section calc_Phi2
variable {Sig a sz k : ℝ}

theorem vcrit_pos (h : Par Sig a sz k) : 0 < vcrit Sig a k := by
  have := wcrit_pos h; unfold vcrit; positivity

theorem two_k_lt_vcrit (h : Par Sig a sz k) : 2 * k < vcrit Sig a k := by
  have hr := sqrt2k_lt_wcrit h
  have hr0 : 0 ≤ Real.sqrt (2 * k) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith [h.hk])
  unfold vcrit
  rw [← hr2]
  exact pow_lt_pow_left₀ hr hr0 (by norm_num)

/-- **E3 (other half / E4 ingredient):** `Φ` is strictly increasing on `[2k, v_crit]`. -/
theorem Phi_strictMonoOn (h : Par Sig a sz k) :
    StrictMonoOn (Phi Sig a sz k) (Icc (2 * k) (vcrit Sig a k)) := by
  have hk := h.hk
  intro V1 hV1 V2 hV2 hlt
  have hp1 : 0 < V1 := by linarith [hV1.1]
  have hp2 : 0 < V2 := by linarith [hV2.1]
  rw [Phi_eq_psi _ _ _ _ _ hp1, Phi_eq_psi _ _ _ _ _ hp2]
  have hwc : Real.sqrt (vcrit Sig a k) = wcrit Sig a k := by
    unfold vcrit; exact Real.sqrt_sq (wcrit_pos h).le
  apply psi_strictMonoOn h
  · exact ⟨Real.sqrt_le_sqrt hV1.1, by rw [← hwc]; exact Real.sqrt_le_sqrt hV1.2⟩
  · exact ⟨Real.sqrt_le_sqrt hV2.1, by rw [← hwc]; exact Real.sqrt_le_sqrt hV2.2⟩
  · exact Real.sqrt_lt_sqrt hp1.le hlt

theorem psi_strictAntiOn (h : Par Sig a sz k) {w2 : ℝ} (hw2 : 2 * a * w2 ^ 2 < Sig) :
    StrictAntiOn (psi Sig a sz k) (Icc (wcrit Sig a k) w2) := by
  have ha := h.ha
  have hw0 := wcrit_pos h
  have hc := wcrit_cube h
  have h2 : 2 * a * wcrit Sig a k ^ 3 = Sig * Real.sqrt (2 * k) := by rw [hc]; field_simp
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro w hw
    have hw0' : 0 < w := lt_of_lt_of_le hw0 hw.1
    have : w ^ 2 ≤ w2 ^ 2 := pow_le_pow_left₀ hw0'.le hw.2 2
    exact (psi_hasDerivAt Sig a sz k w hw0' (by nlinarith)).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    have hw0' : 0 < w := lt_trans hw0 hw.1
    have : w ^ 2 ≤ w2 ^ 2 := pow_le_pow_left₀ hw0'.le hw.2.le 2
    have hA : 0 < Sig - 2 * a * w ^ 2 := by nlinarith
    rw [(psi_hasDerivAt Sig a sz k w hw0' hA).deriv]
    have hcub : wcrit Sig a k ^ 3 < w ^ 3 := pow_lt_pow_left₀ hw.1 hw0.le (by norm_num)
    have : Sig * Real.sqrt (2 * k) - 2 * a * w ^ 3 < 0 := by nlinarith
    have := h.hsz
    have := Real.sqrt_pos.mpr hA
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg h.hsz (by assumption)
    · positivity

/-- `Φ` is strictly decreasing on `[v_crit, V₂]` for any `V₂ < Σ/(2a)`. -/
theorem Phi_strictAntiOn (h : Par Sig a sz k) {V2 : ℝ} (hV2 : 2 * a * V2 < Sig) :
    StrictAntiOn (Phi Sig a sz k) (Icc (vcrit Sig a k) V2) := by
  have hvp := vcrit_pos h
  intro V1 hV1 V3 hV3 hlt
  have hp1 : 0 < V1 := by linarith [hV1.1]
  have hp3 : 0 < V3 := by linarith [hV3.1]
  have hV2p : 0 < V2 := by linarith [hV3.2]
  rw [Phi_eq_psi _ _ _ _ _ hp1, Phi_eq_psi _ _ _ _ _ hp3]
  have hwc : Real.sqrt (vcrit Sig a k) = wcrit Sig a k := by
    unfold vcrit; exact Real.sqrt_sq (wcrit_pos h).le
  have hs2 : Real.sqrt V2 ^ 2 = V2 := Real.sq_sqrt hV2p.le
  apply psi_strictAntiOn h (w2 := Real.sqrt V2) (by rw [hs2]; exact hV2)
  · exact ⟨by rw [← hwc]; exact Real.sqrt_le_sqrt hV1.1, Real.sqrt_le_sqrt hV1.2⟩
  · exact ⟨by rw [← hwc]; exact Real.sqrt_le_sqrt hV3.1, Real.sqrt_le_sqrt hV3.2⟩
  · exact Real.sqrt_lt_sqrt hp1.le hlt

/-- `Φ(V) ≤ F_c := Φ(v_crit)` for all `V ∈ [2k, Σ/(2a))`. -/
theorem Phi_le_Fc (h : Par Sig a sz k) {V : ℝ} (hV : 2 * k ≤ V) (hV2 : 2 * a * V < Sig) :
    Phi Sig a sz k V ≤ Phi Sig a sz k (vcrit Sig a k) := by
  rcases le_total V (vcrit Sig a k) with hle | hle
  · exact (Phi_strictMonoOn h).monotoneOn ⟨hV, hle⟩ ⟨(two_k_lt_vcrit h).le, le_rfl⟩ hle
  · exact (Phi_strictAntiOn h hV2).antitoneOn ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- `Φ > 0` on `(2k, Σ/(2a))`. -/
theorem Phi_pos (h : Par Sig a sz k) {V : ℝ} (hV : 2 * k < V) (hV2 : 2 * a * V < Sig) :
    0 < Phi Sig a sz k V := by
  have hk := h.hk
  have hV0 : 0 < V := by linarith
  unfold Phi cfun
  have h1 : 0 < Real.sqrt (Sig - 2 * a * V) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.sqrt (2 * k / V) < 1 := by
    rw [Real.sqrt_lt' one_pos]; rw [div_lt_iff₀ hV0]; linarith
  have := h.hsz
  have : 0 < 1 - Real.sqrt (2 * k / V) := by linarith
  positivity

theorem Phi_continuousOn (Sig a sz k : ℝ) : ContinuousOn (Phi Sig a sz k) (Ioi 0) := by
  unfold Phi cfun
  apply ContinuousOn.mul
  · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
  · exact continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)))

end calc_Phi2

/-! ## (3)–(4) the floor `v*` and the gap -/

/-- `v*(F) = min {V ≥ 2k : Φ(V) = F}` (as an infimum; attained, see below). -/
def vstar (Sig a sz k F : ℝ) : ℝ := sInf {V | 2 * k ≤ V ∧ Phi Sig a sz k V = F}

theorem vstar_eq {Sig a sz k F W : ℝ} (hW : 2 * k ≤ W) (hF : Phi Sig a sz k W = F)
    (hmin : ∀ V, 2 * k ≤ V → Phi Sig a sz k V = F → W ≤ V) : vstar Sig a sz k F = W := by
  apply IsLeast.csInf_eq
  exact ⟨⟨hW, hF⟩, fun V hV => hmin V hV.1 hV.2⟩

section floor
variable {Sig a sz k : ℝ}

/-- On the increasing branch the floor is the (unique) preimage: `v*(Φ(W)) = W`, `W ∈ [2k, v_crit]`. -/
theorem vstar_of_branch (h : Par Sig a sz k) {W : ℝ} (hW : W ∈ Icc (2 * k) (vcrit Sig a k)) :
    vstar Sig a sz k (Phi Sig a sz k W) = W := by
  apply vstar_eq hW.1 rfl
  intro V hV hVF
  by_contra hlt
  push Not at hlt
  have := Phi_strictMonoOn h ⟨hV, by linarith [hW.2]⟩ hW hlt
  linarith

/-- Existence of the floor point below an envelope value: for `0 < F ≤ Φ(W)`, `W ∈ (2k, v_crit]`,
there is `W' ∈ [2k, W]` with `Φ(W') = F` and `v*(F) = W'`. -/
theorem exists_floor_point (h : Par Sig a sz k) {W F : ℝ} (hW : W ∈ Icc (2 * k) (vcrit Sig a k))
    (hF0 : 0 < F) (hF : F ≤ Phi Sig a sz k W) :
    ∃ W', W' ∈ Icc (2 * k) W ∧ Phi Sig a sz k W' = F ∧ vstar Sig a sz k F = W' := by
  have hk := h.hk
  have hP2k : Phi Sig a sz k (2 * k) = 0 := by
    unfold Phi
    have : 2 * k / (2 * k) = 1 := div_self (by positivity)
    rw [this]; simp
  have hcont : ContinuousOn (Phi Sig a sz k) (Icc (2 * k) W) :=
    (Phi_continuousOn Sig a sz k).mono (fun x hx => by
      simp only [mem_Ioi]; linarith [hx.1])
  obtain ⟨W', hW', hPW'⟩ := intermediate_value_Icc hW.1 hcont ⟨by rw [hP2k]; exact hF0.le, hF⟩
  refine ⟨W', hW', hPW', ?_⟩
  apply vstar_eq hW'.1 hPW'
  intro V hV hVF
  by_contra hlt
  push Not at hlt
  have := Phi_strictMonoOn h ⟨hV, by linarith [hW.2, hW'.2]⟩ ⟨hW'.1, by linarith [hW.2, hW'.2]⟩ hlt
  linarith

/-- **Gap (one cell).** For `W ∈ (2k, v_crit]` and `0 < F ≤ Φ(W)`: `W − v*(F) ≥ 0`, and
`W = v*(F) ↔ F = Φ(W)`. -/
theorem gap_nonneg_iff (h : Par Sig a sz k) {W F : ℝ} (hW : W ∈ Icc (2 * k) (vcrit Sig a k))
    (hF0 : 0 < F) (hF : F ≤ Phi Sig a sz k W) :
    0 ≤ W - vstar Sig a sz k F ∧ (W - vstar Sig a sz k F = 0 ↔ F = Phi Sig a sz k W) := by
  obtain ⟨W', hW', hP, hv⟩ := exists_floor_point h hW hF0 hF
  rw [hv]
  refine ⟨by linarith [hW'.2], ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have : W' = W := by linarith
    rw [← hP, this]
  · have hmem : W' ∈ Icc (2 * k) (vcrit Sig a k) := ⟨hW'.1, by linarith [hW.2, hW'.2]⟩
    have : W' = W := by
      by_contra hne
      have hlt : W' < W := lt_of_le_of_ne hW'.2 hne
      have := Phi_strictMonoOn h hmem hW hlt
      linarith
    linarith

end floor

/-! ## (5) The roots `V_N` of `h_N`: monotonicity in `V` and in `N`, `V_1 = v_crit`, `V_{N+1} < V_N` -/

section hNlemmas
variable {Sig a sz k : ℝ}

private theorem g_mono_q {a N q1 q2 : ℝ} (ha : 0 < a) (hN1 : 1 ≤ N) (h1 : 0 ≤ q1) (h12 : q1 ≤ q2) :
    q1 / (2 * (N * a + (N - 1) * q1)) ≤ q2 / (2 * (N * a + (N - 1) * q2)) := by
  have hNa : 0 < N * a := by positivity
  have d1 : 0 < N * a + (N - 1) * q1 := by nlinarith
  have d2 : 0 < N * a + (N - 1) * q2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hN1) (sub_nonneg.2 h12), mul_nonneg h1 (sub_nonneg.2 h12)]

/-- `h_N` is strictly increasing in `V` on `(0, Σ/(2a)]` (for real `N ≥ 1`, `a > 0`). -/
theorem hN_strictMono_V (h : Par Sig a sz k) {N V1 V2 : ℝ} (hN1 : 1 ≤ N) (hV1 : 0 < V1)
    (hlt : V1 < V2) (hV2 : 2 * a * V2 ≤ Sig) : hN Sig a k N V1 < hN Sig a k N V2 := by
  have ha := h.ha; have hk := h.hk
  have hV20 : 0 < V2 := by linarith
  unfold Fama.ThmJ.hN
  have hs : Real.sqrt (V1 / (2 * k)) < Real.sqrt (V2 / (2 * k)) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hq : qfun Sig a V2 ≤ qfun Sig a V1 := by
    unfold qfun
    rw [div_le_div_iff₀ hV20 hV1]
    have hS : 0 < Sig := by nlinarith [h.hSig, mul_pos ha hk]
    nlinarith [mul_pos hS (sub_pos.2 hlt)]
  have hq2 : 0 ≤ qfun Sig a V2 := by
    unfold qfun; apply div_nonneg <;> linarith
  have := g_mono_q (N := N) ha hN1 hq2 hq
  linarith

/-- `h_N(V)` is strictly increasing in `N` at a point `V` with `q(V) > 0`. -/
theorem hN_strictMono_N_stair (h : Par Sig a sz k) {N1 N2 V : ℝ} (hN1 : 1 ≤ N1) (hlt : N1 < N2)
    (hV : 0 < V) (hV2 : 2 * a * V < Sig) : hN Sig a k N1 V < hN Sig a k N2 V := by
  have ha := h.ha
  have hq : 0 < qfun Sig a V := by unfold qfun; apply div_pos <;> linarith
  unfold Fama.ThmJ.hN
  have d1 : 0 < N1 * a + (N1 - 1) * qfun Sig a V := by nlinarith
  have d2 : 0 < N2 * a + (N2 - 1) * qfun Sig a V := by nlinarith
  have : qfun Sig a V / (2 * (N2 * a + (N2 - 1) * qfun Sig a V)) <
      qfun Sig a V / (2 * (N1 * a + (N1 - 1) * qfun Sig a V)) := by
    apply div_lt_div_of_pos_left hq (by positivity)
    nlinarith
  linarith

/-- `h_1(V) = 0 ⇒ 2aV^{3/2} = Σ√(2k)` (E3); hence `V = v_crit`. -/
theorem root_one_eq_vcrit (h : Par Sig a sz k) {V : ℝ} (hV : 0 < V)
    (hroot : hN Sig a k 1 V = 0) : V = vcrit Sig a k := by
  have ha := h.ha; have hk := h.hk
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by linarith)
  have hw : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hVw : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  unfold Fama.ThmJ.hN qfun at hroot
  rw [Real.sqrt_div hV.le] at hroot
  have hroot' : Real.sqrt V / Real.sqrt (2 * k) = 1 + (Sig - 2 * a * V) / (V * (2 * a)) := by
    have : (Sig - 2 * a * V) / V / (2 * (1 * a + (1 - 1) * ((Sig - 2 * a * V) / V))) =
        (Sig - 2 * a * V) / (V * (2 * a)) := by
      field_simp; ring
    linarith
  have h3 : 2 * a * Real.sqrt V ^ 3 = Sig * Real.sqrt (2 * k) := by
    set w := Real.sqrt V
    set r := Real.sqrt (2 * k)
    rw [← hVw] at hroot'
    field_simp at hroot'
    nlinarith [hroot']
  have hc := wcrit_cube h
  have h4 : Real.sqrt V ^ 3 = wcrit Sig a k ^ 3 := by
    rw [hc]; field_simp; linarith
  have h5 : Real.sqrt V = wcrit Sig a k :=
    (pow_left_inj₀ hw.le (wcrit_pos h).le (by norm_num)).1 h4
  unfold vcrit
  rw [← h5, hVw]

end hNlemmas

/-! ## (6) E4: the profit sequence `π_N`, the staircase `V_eq(f)`, and the gap -/

/-- The data of the symmetric equilibria with `N = 1, 2, …` insiders: `V N` is a root of `h_N`
inside `(2k, Σ/(2a))` (existence/uniqueness of the root is E1, proved elsewhere). -/
structure Roots (Sig a sz k : ℝ) (V : ℕ → ℝ) : Prop where
  par : Par Sig a sz k
  root : ∀ N : ℕ, 1 ≤ N → hN Sig a k (N : ℝ) (V N) = 0
  dom : ∀ N : ℕ, 1 ≤ N → 2 * k < V N ∧ V N < Sig / (2 * a)

/-- `π_N = Φ(V_N)/N`: per-insider equilibrium profit with `N` insiders. -/
def piN (Sig a sz k : ℝ) (V : ℕ → ℝ) (N : ℕ) : ℝ := Phi Sig a sz k (V N) / N

section stair
variable {Sig a sz k : ℝ} {V : ℕ → ℝ}

theorem Roots.aV_lt (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) : 2 * a * V N < Sig := by
  have := (R.dom N hN1).2
  have ha := R.par.ha
  rw [lt_div_iff₀ (by positivity)] at this
  linarith

theorem Roots.V_pos (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) : 0 < V N := by
  have := (R.dom N hN1).1; have := R.par.hk; linarith

/-- `V_1 = v_crit` (monopolist at the peak of `Φ`; E3). -/
theorem Roots.V_one (R : Roots Sig a sz k V) : V 1 = vcrit Sig a k := by
  apply root_one_eq_vcrit R.par (R.V_pos le_rfl)
  simpa using R.root 1 le_rfl

/-- `V_{N+1} < V_N` (monotonicity of `V_N` in `N`). -/
theorem Roots.V_succ_lt (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) : V (N + 1) < V N := by
  have hN1' : 1 ≤ N + 1 := by omega
  have hR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 := hN_strictMono_N_stair R.par hR hlt (R.V_pos hN1) (R.aV_lt hN1)
  rw [R.root N hN1] at h1
  by_contra hcon
  push Not at hcon
  have hR' : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  rcases hcon.lt_or_eq with hlt2 | heq
  · have := hN_strictMono_V R.par hR' (R.V_pos hN1) hlt2 (R.aV_lt hN1').le
    rw [R.root (N + 1) hN1'] at this
    linarith
  · rw [heq, R.root (N + 1) hN1'] at h1
    linarith

theorem Roots.V_strictAnti (R : Roots Sig a sz k V) {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    V N < V M := by
  induction N, hMN using Nat.le_induction with
  | base => exact R.V_succ_lt hM
  | succ n hn ih => exact lt_trans (R.V_succ_lt (by omega)) ih

theorem Roots.V_le_vcrit (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) : V N ≤ vcrit Sig a k := by
  rcases hN1.lt_or_eq with hlt | heq
  · rw [← R.V_one]; exact (R.V_strictAnti le_rfl hlt).le
  · rw [← heq, R.V_one]

theorem Roots.V_mem (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) :
    V N ∈ Icc (2 * k) (vcrit Sig a k) := ⟨(R.dom N hN1).1.le, R.V_le_vcrit hN1⟩

theorem Roots.Phi_pos (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) :
    0 < Phi Sig a sz k (V N) := Fama.ThmJ.Phi_pos R.par (R.dom N hN1).1 (R.aV_lt hN1)

/-- `π_1 = F_c = Φ(v_crit)`. -/
theorem Roots.pi_one (R : Roots Sig a sz k V) :
    piN Sig a sz k V 1 = Phi Sig a sz k (vcrit Sig a k) := by
  unfold piN; rw [R.V_one]; simp

theorem Roots.pi_pos (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) : 0 < piN Sig a sz k V N := by
  unfold piN
  have : (0 : ℝ) < N := by exact_mod_cast hN1
  exact div_pos (R.Phi_pos hN1) this

/-- `π_1 = F_c > π_2 > π_3 > …` -/
theorem Roots.pi_succ_lt (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) :
    piN Sig a sz k V (N + 1) < piN Sig a sz k V N := by
  have hN1' : 1 ≤ N + 1 := by omega
  have hP : Phi Sig a sz k (V (N + 1)) < Phi Sig a sz k (V N) :=
    Phi_strictMonoOn R.par (R.V_mem hN1') (R.V_mem hN1) (R.V_succ_lt hN1)
  have hp := R.Phi_pos hN1'
  have hR : (0 : ℝ) < N := by exact_mod_cast hN1
  unfold piN
  push_cast
  calc Phi Sig a sz k (V (N + 1)) / ((N : ℝ) + 1) < Phi Sig a sz k (V (N + 1)) / N :=
        div_lt_div_of_pos_left hp hR (by linarith)
    _ < Phi Sig a sz k (V N) / N := by gcongr

theorem Roots.pi_strictAnti (R : Roots Sig a sz k V) {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    piN Sig a sz k V N < piN Sig a sz k V M := by
  induction N, hMN using Nat.le_induction with
  | base => exact R.pi_succ_lt hM
  | succ n hn ih => exact lt_trans (R.pi_succ_lt (by omega)) ih

theorem Roots.pi_le_Fc_div (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) :
    piN Sig a sz k V N ≤ Phi Sig a sz k (vcrit Sig a k) / N := by
  unfold piN
  have hR : (0 : ℝ) < N := by exact_mod_cast hN1
  apply div_le_div_of_nonneg_right _ hR.le
  exact (Phi_strictMonoOn R.par).monotoneOn (R.V_mem hN1)
    ⟨(two_k_lt_vcrit R.par).le, le_rfl⟩ (R.V_le_vcrit hN1)

/-- The entry set `{N ≥ 1 : π_N ≥ f}`. -/
def entrySet (Sig a sz k : ℝ) (V : ℕ → ℝ) (f : ℝ) : Set ℕ := {N | 1 ≤ N ∧ f ≤ piN Sig a sz k V N}

/-- Free-entry number of insiders `N*(f)` = largest `N` with `π_N ≥ f`. -/
def Nstar (Sig a sz k : ℝ) (V : ℕ → ℝ) (f : ℝ) : ℕ := sSup (entrySet Sig a sz k V f)

/-- Free-entry equilibrium error `V_eq(f) = V_{N*(f)}`. -/
def Veq (Sig a sz k : ℝ) (V : ℕ → ℝ) (f : ℝ) : ℝ := V (Nstar Sig a sz k V f)

theorem Roots.entry_bdd (R : Roots Sig a sz k V) {f : ℝ} (hf : 0 < f) :
    BddAbove (entrySet Sig a sz k V f) := by
  refine ⟨⌈Phi Sig a sz k (vcrit Sig a k) / f⌉₊, fun N hN => ?_⟩
  obtain ⟨hN1, hfN⟩ := hN
  have hR : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := R.pi_le_Fc_div hN1
  have h2 : f ≤ Phi Sig a sz k (vcrit Sig a k) / N := hfN.trans h1
  rw [le_div_iff₀ hR] at h2
  have : (N : ℝ) ≤ Phi Sig a sz k (vcrit Sig a k) / f := by
    rw [le_div_iff₀ hf]; linarith
  have h3 := this.trans (Nat.le_ceil _)
  exact_mod_cast h3

end stair

section stair2
variable {Sig a sz k : ℝ} {V : ℕ → ℝ}

theorem Roots.pi_le_Fc (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) :
    piN Sig a sz k V N ≤ Phi Sig a sz k (vcrit Sig a k) := by
  rcases hN1.lt_or_eq with hlt | heq
  · rw [← R.pi_one]; exact (R.pi_strictAnti le_rfl hlt).le
  · rw [← heq, R.pi_one]

theorem Roots.Fc_pos (R : Roots Sig a sz k V) : 0 < Phi Sig a sz k (vcrit Sig a k) := by
  rw [← R.pi_one]; exact R.pi_pos le_rfl

/-- **E4, well-definedness:** for `0 < f ≤ F_c`, `N*(f)` is the largest `N ≥ 1` with `π_N ≥ f`
(existence). -/
theorem Roots.Nstar_isGreatest (R : Roots Sig a sz k V) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ Phi Sig a sz k (vcrit Sig a k)) :
    IsGreatest (entrySet Sig a sz k V f) (Nstar Sig a sz k V f) := by
  have hne : (entrySet Sig a sz k V f).Nonempty := ⟨1, le_rfl, by rw [R.pi_one]; exact hfc⟩
  have hb := R.entry_bdd hf
  exact ⟨Nat.sSup_mem hne hb, fun M hM => le_csSup hb hM⟩

/-- **E4, uniqueness:** exactly one `N` is the largest with `π_N ≥ f`. -/
theorem Roots.existsUnique_Nstar (R : Roots Sig a sz k V) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ Phi Sig a sz k (vcrit Sig a k)) :
    ∃! N : ℕ, IsGreatest (entrySet Sig a sz k V f) N :=
  ⟨_, R.Nstar_isGreatest hf hfc, fun _ hN => hN.unique (R.Nstar_isGreatest hf hfc)⟩

/-- Cell characterisation: `N*(f) = N ⇔ π_{N+1} < f ≤ π_N`. -/
theorem Roots.Nstar_eq_of_cell (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) {f : ℝ}
    (h1 : piN Sig a sz k V (N + 1) < f) (h2 : f ≤ piN Sig a sz k V N) :
    Nstar Sig a sz k V f = N := by
  have hf : 0 < f := lt_trans (R.pi_pos (by omega)) h1
  have hfc : f ≤ Phi Sig a sz k (vcrit Sig a k) := h2.trans (R.pi_le_Fc hN1)
  have hG := R.Nstar_isGreatest hf hfc
  have hmem : N ∈ entrySet Sig a sz k V f := ⟨hN1, h2⟩
  have hgr : IsGreatest (entrySet Sig a sz k V f) N := by
    refine ⟨hmem, fun M hM => ?_⟩
    by_contra hlt
    push Not at hlt
    have : piN Sig a sz k V M ≤ piN Sig a sz k V (N + 1) := by
      rcases (show N + 1 ≤ M by omega).lt_or_eq with h | h
      · exact (R.pi_strictAnti (by omega) h).le
      · rw [h]
    linarith [hM.2]
  exact hG.unique hgr

theorem Roots.cell_of_Nstar (R : Roots Sig a sz k V) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ Phi Sig a sz k (vcrit Sig a k)) :
    1 ≤ Nstar Sig a sz k V f ∧ piN Sig a sz k V (Nstar Sig a sz k V f + 1) < f ∧
      f ≤ piN Sig a sz k V (Nstar Sig a sz k V f) := by
  have hG := R.Nstar_isGreatest hf hfc
  refine ⟨hG.1.1, ?_, hG.1.2⟩
  by_contra hcon
  push Not at hcon
  have := hG.2 (⟨by omega, hcon⟩ : Nstar Sig a sz k V f + 1 ∈ entrySet Sig a sz k V f)
  omega

/-- **Staircase:** `V_eq` is constant (`= V_N`) on the cell `(π_{N+1}, π_N]`. -/
theorem Roots.Veq_cell (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) {f : ℝ}
    (h1 : piN Sig a sz k V (N + 1) < f) (h2 : f ≤ piN Sig a sz k V N) :
    Veq Sig a sz k V f = V N := by
  unfold Veq; rw [R.Nstar_eq_of_cell hN1 h1 h2]

theorem Roots.Veq_cell_const (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) {f g : ℝ}
    (hf1 : piN Sig a sz k V (N + 1) < f) (hf2 : f ≤ piN Sig a sz k V N)
    (hg1 : piN Sig a sz k V (N + 1) < g) (hg2 : g ≤ piN Sig a sz k V N) :
    Veq Sig a sz k V f = Veq Sig a sz k V g := by
  rw [R.Veq_cell hN1 hf1 hf2, R.Veq_cell hN1 hg1 hg2]

/-- **Jump at every `π_{N+1}`:** `V_eq(π_{N+1}) = V_{N+1} < V_N = V_eq(f)` for all `f` in the cell
just above, `f ∈ (π_{N+1}, π_N]`. -/
theorem Roots.Veq_jump (R : Roots Sig a sz k V) {N : ℕ} (hN1 : 1 ≤ N) {f : ℝ}
    (h1 : piN Sig a sz k V (N + 1) < f) (h2 : f ≤ piN Sig a sz k V N) :
    Veq Sig a sz k V (piN Sig a sz k V (N + 1)) = V (N + 1) ∧
      V (N + 1) < V N ∧ Veq Sig a sz k V f = V N := by
  refine ⟨?_, R.V_succ_lt hN1, R.Veq_cell hN1 h1 h2⟩
  exact R.Veq_cell (by omega) (R.pi_succ_lt (by omega)) le_rfl

/-- `V_eq` is nondecreasing in `f` on `(0, F_c]`. -/
theorem Roots.Veq_mono (R : Roots Sig a sz k V) {f g : ℝ} (hf : 0 < f) (hfg : f ≤ g)
    (hgc : g ≤ Phi Sig a sz k (vcrit Sig a k)) :
    Veq Sig a sz k V f ≤ Veq Sig a sz k V g := by
  have hg : 0 < g := lt_of_lt_of_le hf hfg
  have hfc : f ≤ Phi Sig a sz k (vcrit Sig a k) := hfg.trans hgc
  have hGf := R.Nstar_isGreatest hf hfc
  have hGg := R.Nstar_isGreatest hg hgc
  have hle : Nstar Sig a sz k V g ≤ Nstar Sig a sz k V f :=
    hGf.2 ⟨hGg.1.1, hfg.trans hGg.1.2⟩
  unfold Veq
  rcases hle.lt_or_eq with hlt | heq
  · exact (R.V_strictAnti hGg.1.1 hlt).le
  · rw [heq]

/-- **E4 gap.** With `N = N*(f)` and total cost `F = N f`:
`V_eq(f) − v*(N f) ≥ 0`, with equality iff `f = π_N`. -/
theorem Roots.Veq_gap (R : Roots Sig a sz k V) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ Phi Sig a sz k (vcrit Sig a k)) :
    0 ≤ Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) ∧
      (Veq Sig a sz k V f - vstar Sig a sz k (Nstar Sig a sz k V f * f) = 0 ↔
        f = piN Sig a sz k V (Nstar Sig a sz k V f)) := by
  obtain ⟨hN1, -, hfN⟩ := R.cell_of_Nstar hf hfc
  set N := Nstar Sig a sz k V f
  have hR : (0 : ℝ) < N := by exact_mod_cast hN1
  have hF0 : 0 < (N : ℝ) * f := by positivity
  have hF : (N : ℝ) * f ≤ Phi Sig a sz k (V N) := by
    unfold piN at hfN
    rw [le_div_iff₀ hR] at hfN; linarith
  have key := gap_nonneg_iff R.par (R.V_mem hN1) hF0 hF
  have hiff : (N : ℝ) * f = Phi Sig a sz k (V N) ↔ f = piN Sig a sz k V N := by
    unfold piN
    rw [eq_div_iff hR.ne']; constructor <;> intro h <;> linarith
  exact ⟨key.1, key.2.trans hiff⟩

end stair2

/-! ## (7) E5 (`a = 0`): closed forms -/

section aZero
variable {Sig sz k : ℝ}

/-- `a = 0`, `N ≥ 2`: the root of `h_N` is `V_N = 2k (1 + 1/(2N−2))²`. -/
theorem a0_root (hSig : 0 < Sig) (hk : 0 < k) {N V : ℝ} (hN2 : 2 ≤ N) (hV : 0 < V)
    (hroot : hN Sig 0 k N V = 0) : V = 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 := by
  unfold hN qfun at hroot
  have hq : 0 < (Sig - 2 * 0 * V) / V := by simpa using div_pos hSig hV
  have hN1 : 0 < N - 1 := by linarith
  have h1 : (Sig - 2 * 0 * V) / V / (2 * (N * 0 + (N - 1) * ((Sig - 2 * 0 * V) / V))) =
      1 / (2 * N - 2) := by
    field_simp; ring
  rw [h1] at hroot
  have hs : Real.sqrt (V / (2 * k)) = 1 + 1 / (2 * N - 2) := by linarith
  have h2 : V / (2 * k) = (1 + 1 / (2 * N - 2)) ^ 2 := by
    rw [← hs, Real.sq_sqrt (by positivity)]
  field_simp at h2 ⊢
  linarith

/-- `a = 0`: `Φ(V_N) = σ_z√Σ /(2N−1)`, hence `π_N = σ_z√Σ /(N(2N−1))`. -/
theorem a0_Phi (hSig : 0 < Sig) (hk : 0 < k) {N : ℝ} (hN2 : 2 ≤ N) :
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) = sz * Real.sqrt Sig / (2 * N - 1) := by
  have hN1 : 0 < 2 * N - 2 := by linarith
  set u : ℝ := 1 + 1 / (2 * N - 2) with hu
  have hu0 : 0 < u := by positivity
  have hinv : Real.sqrt (2 * k / (2 * k * u ^ 2)) = 1 / u := by
    have : 2 * k / (2 * k * u ^ 2) = (1 / u) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  unfold Phi cfun
  rw [hinv]
  have hne1 : 2 * N - 2 ≠ 0 := hN1.ne'
  have hne2 : 2 * N - 1 ≠ 0 := by linarith
  have hu' : u = (2 * N - 1) / (2 * N - 2) := by rw [hu, one_div, eq_div_iff hne1, add_mul, inv_mul_cancel₀ hne1]; ring
  have : 1 - 1 / u = 1 / (2 * N - 1) := by
    rw [hu']; field_simp; ring
  simp only [mul_zero, zero_mul, sub_zero]
  rw [this]; ring

theorem a0_pi (hSig : 0 < Sig) (hk : 0 < k) {N : ℝ} (hN2 : 2 ≤ N) :
    Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N = sz * Real.sqrt Sig / (N * (2 * N - 1)) := by
  rw [a0_Phi hSig hk hN2]
  have : 2 * N - 1 ≠ 0 := by linarith
  have : N ≠ 0 := by linarith
  field_simp

theorem a0_Phi_strictMonoOn (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) :
    StrictMonoOn (Phi Sig 0 sz k) (Ici (2 * k)) := by
  intro V1 hV1 V2 hV2 hlt
  have h1 : 0 < V1 := by have := hV1.out; linarith
  have h2 : 0 < V2 := by linarith
  unfold Phi cfun
  simp only [mul_zero, zero_mul, sub_zero]
  have hc : 0 < sz * Real.sqrt Sig := mul_pos hsz (Real.sqrt_pos.mpr hSig)
  have : Real.sqrt (2 * k / V2) < Real.sqrt (2 * k / V1) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  nlinarith

/-- `a = 0`, `F_N = Nπ_N = σ_z√Σ/(2N−1)`: `v*(F_N) = V_N` exactly, and
`V_N = 2k/(1 − F_N/(σ_z√Σ))²`. -/
theorem a0_vstar (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) {N : ℝ} (hN2 : 2 ≤ N) :
    vstar Sig 0 sz k (N * (Phi Sig 0 sz k (2 * k * (1 + 1 / (2 * N - 2)) ^ 2) / N)) =
        2 * k * (1 + 1 / (2 * N - 2)) ^ 2 ∧
      2 * k * (1 + 1 / (2 * N - 2)) ^ 2 =
        2 * k / (1 - (sz * Real.sqrt Sig / (2 * N - 1)) / (sz * Real.sqrt Sig)) ^ 2 := by
  have hN0 : N ≠ 0 := by linarith
  have hN1 : 0 < 2 * N - 2 := by linarith
  have hcs : 0 < sz * Real.sqrt Sig := mul_pos hsz (Real.sqrt_pos.mpr hSig)
  have hu0 : 0 < 1 + 1 / (2 * N - 2) := by positivity
  have hW : 2 * k ≤ 2 * k * (1 + 1 / (2 * N - 2)) ^ 2 := by
    have : 1 ≤ 1 + 1 / (2 * N - 2) := by
      have : 0 < 1 / (2 * N - 2) := by positivity
      linarith
    nlinarith [one_le_pow₀ (n := 2) this]
  constructor
  · rw [mul_div_cancel₀ _ hN0]
    apply vstar_eq hW rfl
    intro V hV hVF
    by_contra hlt
    push Not at hlt
    have := a0_Phi_strictMonoOn hSig hsz hk (show V ∈ Ici (2 * k) from hV) hW hlt
    linarith
  · have h1 : (sz * Real.sqrt Sig / (2 * N - 1)) / (sz * Real.sqrt Sig) = 1 / (2 * N - 1) := by
      have : 2 * N - 1 ≠ 0 := by linarith
      field_simp
    rw [h1]
    have : 2 * N - 1 ≠ 0 := by linarith
    have h2 : 1 - 1 / (2 * N - 1) = (2 * N - 2) / (2 * N - 1) := by field_simp; ring
    rw [h2]
    have hne1 : 2 * N - 2 ≠ 0 := hN1.ne'
    have hu' : 1 + 1 / (2 * N - 2) = (2 * N - 1) / (2 * N - 2) := by rw [one_div, eq_div_iff hne1, add_mul, inv_mul_cancel₀ hne1]; ring
    rw [hu']
    field_simp

end aZero

end
end Fama.ThmJ
