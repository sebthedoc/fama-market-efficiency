import Fama.ThmJ.Base

/-!
# Theorem J, part (c): Theorem E1 (existence, uniqueness, comparative statics) and E3

Scope: `a > 0`, `k > 0`, `sz > 0`, `Sig > 4 a k`, `N ≥ 1` (real; natural numbers are the
special case `N = (n : ℝ)`).
-/
namespace Fama.ThmJ

open Set

noncomputable section

section part1

variable {Sig a k sz : ℝ}

lemma qfun_eq {V : ℝ} (hV : 0 < V) : qfun Sig a V = Sig / V - 2 * a := by
  unfold qfun; field_simp

lemma two_a_vmax (ha : 0 < a) : 2 * a * (Sig / (2 * a)) = Sig := by
  field_simp

/-- (1a) `q` is strictly decreasing on `(0, Σ/2a]` (indeed on `(0,∞)`). -/
theorem qfun_strictAntiOn (hS : 0 < Sig) :
    StrictAntiOn (qfun Sig a) (Ioc 0 (Sig / (2 * a))) := by
  intro x hx y hy hxy
  rw [qfun_eq hx.1, qfun_eq hy.1]
  have : Sig / y < Sig / x := div_lt_div_of_pos_left hS hx.1 hxy
  linarith

/-- (1b) `q` is continuous on `(0, ∞)`, in particular on `(0, Σ/2a]`. -/
theorem qfun_continuousOn : ContinuousOn (qfun Sig a) (Ioi 0) := by
  unfold qfun
  exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
    continuousOn_id (fun x hx => ne_of_gt hx)

/-- (1c) `q(Σ/2a) = 0`. -/
theorem qfun_vmax (ha : 0 < a) : qfun Sig a (Sig / (2 * a)) = 0 := by
  unfold qfun; rw [two_a_vmax ha]; simp

lemma qfun_nonneg (ha : 0 < a) {V : ℝ} (hV : V ∈ Ioc 0 (Sig / (2 * a))) :
    0 ≤ qfun Sig a V := by
  unfold qfun
  apply div_nonneg _ hV.1.le
  have : 2 * a * V ≤ 2 * a * (Sig / (2 * a)) := by
    apply mul_le_mul_of_nonneg_left hV.2; linarith
  rw [two_a_vmax ha] at this; linarith

lemma qfun_pos (ha : 0 < a) {V : ℝ} (hV : V ∈ Ioo 0 (Sig / (2 * a))) :
    0 < qfun Sig a V := by
  unfold qfun
  apply div_pos _ hV.1
  have : 2 * a * V < 2 * a * (Sig / (2 * a)) := by
    apply mul_lt_mul_of_pos_left hV.2; linarith
  rw [two_a_vmax ha] at this; linarith

/-- denominator of the last term of `h_N`. -/
lemma den_pos (ha : 0 < a) {N q : ℝ} (hN1 : 1 ≤ N) (hq : 0 ≤ q) :
    0 < 2 * (N * a + (N - 1) * q) := by
  have h1 : 0 < N * a := mul_pos (by linarith) ha
  have h2 : 0 ≤ (N - 1) * q := mul_nonneg (by linarith) hq
  linarith

/-- the last term of `h_N` is strictly increasing in `q ≥ 0`. -/
lemma term_lt (ha : 0 < a) {N q₁ q₂ : ℝ} (hN1 : 1 ≤ N) (h1 : 0 ≤ q₁) (h12 : q₁ < q₂) :
    q₁ / (2 * (N * a + (N - 1) * q₁)) < q₂ / (2 * (N * a + (N - 1) * q₂)) := by
  have d1 := den_pos ha hN1 h1
  have d2 := den_pos ha hN1 (h1.trans h12.le)
  rw [div_lt_div_iff₀ d1 d2]
  have hNa : 0 < N * a := mul_pos (by linarith) ha
  nlinarith [mul_pos hNa (sub_pos.2 h12)]

end part1

section part2

variable {Sig a k sz : ℝ}

/-- (2a) `h_N` is strictly increasing in `V` on `(0, Σ/2a]` (hence on `[2k, Σ/2a]`). -/
theorem hN_strictMonoOn (ha : 0 < a) (hk : 0 < k) (hS : 0 < Sig) {N : ℝ} (hN1 : 1 ≤ N) :
    StrictMonoOn (hN Sig a k N) (Ioc 0 (Sig / (2 * a))) := by
  intro x hx y hy hxy
  unfold hN
  have hq : qfun Sig a y < qfun Sig a x := qfun_strictAntiOn hS hx hy hxy
  have hqy := qfun_nonneg ha hy
  have ht := term_lt ha hN1 hqy hq
  have hs : Real.sqrt (x / (2 * k)) < Real.sqrt (y / (2 * k)) := by
    apply Real.sqrt_lt_sqrt (div_nonneg hx.1.le (by linarith))
    exact div_lt_div_of_pos_right hxy (by linarith)
  linarith

/-- (2b) `h_N` is continuous on `[2k, Σ/2a]` (indeed on `(0, Σ/2a]`). -/
theorem hN_continuousOn (ha : 0 < a) (hk : 0 < k) {N : ℝ} (hN1 : 1 ≤ N) :
    ContinuousOn (hN Sig a k N) (Ioc 0 (Sig / (2 * a))) := by
  unfold hN
  have hq : ContinuousOn (qfun Sig a) (Ioc 0 (Sig / (2 * a))) :=
    qfun_continuousOn.mono (fun x hx => hx.1)
  have h1 : ContinuousOn (fun V : ℝ => Real.sqrt (V / (2 * k))) (Ioc 0 (Sig / (2 * a))) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.div_const _))
  have h2 : ContinuousOn (fun V => 2 * (N * a + (N - 1) * qfun Sig a V))
      (Ioc 0 (Sig / (2 * a))) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hq))
  exact (h1.sub continuousOn_const).sub
    (hq.div h2 (fun V hV => (den_pos ha hN1 (qfun_nonneg ha hV)).ne'))

lemma vmax_gt (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) : 2 * k < Sig / (2 * a) := by
  rw [lt_div_iff₀ (by linarith)]; nlinarith

lemma mem_Ioc_of (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {V : ℝ}
    (hV : V ∈ Icc (2 * k) (Sig / (2 * a))) : V ∈ Ioc 0 (Sig / (2 * a)) :=
  ⟨by linarith [hV.1], hV.2⟩

/-- (2c) `h_N(2k) < 0` (for `Σ > 4ak`; uses `q(2k) > 0`). -/
theorem hN_at_2k_neg (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {N : ℝ} (hN1 : 1 ≤ N) :
    hN Sig a k N (2 * k) < 0 := by
  unfold hN
  have hq : 0 < qfun Sig a (2 * k) := by
    rw [qfun_eq (by linarith)]
    rw [sub_pos, lt_div_iff₀ (by linarith)]; nlinarith
  have hd := den_pos ha hN1 hq.le
  have : Real.sqrt (2 * k / (2 * k)) = 1 := by
    rw [div_self (by linarith)]; simp
  rw [this]
  have := div_pos hq hd
  linarith

/-- (2d) `h_N(Σ/2a) = √(Σ/(4ak)) − 1`. -/
theorem hN_at_vmax (ha : 0 < a) (hk : 0 < k) {N : ℝ} (hN1 : 1 ≤ N) :
    hN Sig a k N (Sig / (2 * a)) = Real.sqrt (Sig / (4 * a * k)) - 1 := by
  unfold hN
  rw [qfun_vmax ha]
  have : Sig / (2 * a) / (2 * k) = Sig / (4 * a * k) := by field_simp; ring
  rw [this]; simp

/-- (2e) `h_N(Σ/2a) > 0 ⇔ Σ > 4ak`. -/
theorem hN_at_vmax_pos_iff (ha : 0 < a) (hk : 0 < k) {N : ℝ} (hN1 : 1 ≤ N) :
    0 < hN Sig a k N (Sig / (2 * a)) ↔ 4 * a * k < Sig := by
  rw [hN_at_vmax ha hk hN1, sub_pos, Real.lt_sqrt zero_le_one, one_pow,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end part2

section part3

variable {Sig a k sz : ℝ}

/-- (3) **Theorem E1 (existence and uniqueness).**  For `Σ > 4ak`, `N ≥ 1` there is exactly
one `V ∈ (2k, Σ/2a)` with `h_N(V) = 0`; moreover it is the unique root on `(0, Σ/2a]`. -/
theorem E1_existsUnique (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {N : ℝ}
    (hN1 : 1 ≤ N) :
    ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0 := by
  have hS : 0 < Sig := by nlinarith
  have hle := (vmax_gt ha hk hSig).le
  have hcont : ContinuousOn (hN Sig a k N) (Icc (2 * k) (Sig / (2 * a))) :=
    (hN_continuousOn ha hk hN1).mono (fun V hV => mem_Ioc_of ha hk hSig hV)
  have hlo := hN_at_2k_neg ha hk hSig hN1
  have hhi := (hN_at_vmax_pos_iff ha hk hN1).2 hSig
  obtain ⟨V, hV, h0⟩ := intermediate_value_Icc hle hcont ⟨hlo.le, hhi.le⟩
  have hmono := hN_strictMonoOn ha hk hS hN1
  have hV1 : V ≠ 2 * k := by rintro rfl; linarith
  have hV2 : V ≠ Sig / (2 * a) := by rintro rfl; linarith
  refine ⟨V, ⟨⟨lt_of_le_of_ne hV.1 (Ne.symm hV1), lt_of_le_of_ne hV.2 hV2⟩, h0⟩, ?_⟩
  rintro W ⟨hW, hW0⟩
  exact hmono.injOn (mem_Ioc_of ha hk hSig ⟨hW.1.le, hW.2.le⟩)
    (mem_Ioc_of ha hk hSig hV) (hW0.trans h0.symm)

/-- (3, uniqueness on the whole admissible range) any root of `h_N` in `(0, Σ/2a]` lies in
`(2k, Σ/2a)` (if `Σ > 4ak`). -/
theorem E1_root_localised (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {N : ℝ}
    (hN1 : 1 ≤ N) {V : ℝ} (hV : V ∈ Ioc 0 (Sig / (2 * a))) (h0 : hN Sig a k N V = 0) :
    V ∈ Ioo (2 * k) (Sig / (2 * a)) := by
  have hS : 0 < Sig := by nlinarith
  have hmono := hN_strictMonoOn ha hk hS hN1
  have hlo := hN_at_2k_neg ha hk hSig hN1
  have hhi := (hN_at_vmax_pos_iff ha hk hN1).2 hSig
  have h2k : 2 * k ∈ Ioc 0 (Sig / (2 * a)) :=
    ⟨by linarith, (vmax_gt ha hk hSig).le⟩
  have hmax : Sig / (2 * a) ∈ Ioc 0 (Sig / (2 * a)) :=
    ⟨by positivity, le_refl _⟩
  constructor
  · by_contra hc
    push_neg at hc
    have : hN Sig a k N V ≤ hN Sig a k N (2 * k) := hmono.monotoneOn hV h2k hc
    linarith
  · rcases lt_or_eq_of_le hV.2 with h | h
    · exact h
    · rw [h] at h0; linarith

/-- (3, converse) If `Σ ≤ 4ak` there is no informative equilibrium: `h_N < 0` on
`(0, Σ/2a)`, and also at `Σ/2a` when `Σ < 4ak`.  (At `Σ = 4ak` the interval degenerates:
`Σ/2a = 2k`, `h_N(Σ/2a) = 0`, the boundary/uninformative point.) -/
theorem E1_converse_neg (ha : 0 < a) (hk : 0 < k) (hSig : Sig ≤ 4 * a * k) {N : ℝ}
    (hN1 : 1 ≤ N) {V : ℝ} (hV : V ∈ Ioo 0 (Sig / (2 * a))) : hN Sig a k N V < 0 := by
  unfold hN
  have hq := qfun_pos ha hV
  have hd := den_pos ha hN1 hq.le
  have hle : V ≤ 2 * k := by
    have : Sig / (2 * a) ≤ 2 * k := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [hV.2]
  have hs : Real.sqrt (V / (2 * k)) ≤ 1 := by
    calc Real.sqrt (V / (2 * k)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by rw [div_le_one (by linarith)]; exact hle)
      _ = 1 := Real.sqrt_one
  have := div_pos hq hd
  linarith

/-- (3, converse, endpoint) If `Σ < 4ak` then also `h_N(Σ/2a) < 0`: `h_N < 0` on all of
`(0, Σ/2a]`. -/
theorem E1_converse_neg_vmax (ha : 0 < a) (hk : 0 < k) (hSig : Sig < 4 * a * k) {N : ℝ}
    (hN1 : 1 ≤ N) : hN Sig a k N (Sig / (2 * a)) < 0 := by
  rw [hN_at_vmax ha hk hN1, sub_neg]
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
  exact hSig

end part3


section part4

variable {Sig a k sz : ℝ}

/-- (4a) `h_N(V)` is strictly increasing in `N` for `V ∈ (0, Σ/2a)`. -/
theorem hN_strictMono_N (ha : 0 < a) {V : ℝ} (hV : V ∈ Ioo 0 (Sig / (2 * a)))
    {N₁ N₂ : ℝ} (h1 : 1 ≤ N₁) (h12 : N₁ < N₂) :
    hN Sig a k N₁ V < hN Sig a k N₂ V := by
  unfold hN
  have hq := qfun_pos ha hV
  have d1 := den_pos ha h1 hq.le
  have d2 : 0 < 2 * (N₂ * a + (N₂ - 1) * qfun Sig a V) := den_pos ha (by linarith) hq.le
  have hlt : 2 * (N₁ * a + (N₁ - 1) * qfun Sig a V) < 2 * (N₂ * a + (N₂ - 1) * qfun Sig a V) := by
    nlinarith [mul_pos (sub_pos.2 h12) (add_pos ha hq)]
  have := div_lt_div_of_pos_left hq d1 hlt
  linarith

/-- (4b) **Monotonicity in N.**  If `V₁` is the root for `N₁` and `V₂` the root for `N₂`
(`1 ≤ N₁ < N₂`, `Σ > 4ak`) then `2k < V₂ < V₁ < Σ/2a`.  In particular
`V_{n+1} < V_n` and `V_n > 2k` for natural `n ≥ 1`. -/
theorem E1_V_strictAnti_N (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig)
    {N₁ N₂ : ℝ} (h1 : 1 ≤ N₁) (h12 : N₁ < N₂) {V₁ V₂ : ℝ}
    (hV₁ : V₁ ∈ Ioo (2 * k) (Sig / (2 * a))) (h₁ : hN Sig a k N₁ V₁ = 0)
    (hV₂ : V₂ ∈ Ioo (2 * k) (Sig / (2 * a))) (h₂ : hN Sig a k N₂ V₂ = 0) :
    V₂ < V₁ := by
  have hS : 0 < Sig := by nlinarith
  have hm := hN_strictMonoOn ha hk hS (N := N₂) (by linarith)
  have hI : ∀ V, V ∈ Ioo (2 * k) (Sig / (2 * a)) → V ∈ Ioc 0 (Sig / (2 * a)) :=
    fun V hV => ⟨by linarith [hV.1], hV.2.le⟩
  by_contra hc
  push_neg at hc
  have a1 : hN Sig a k N₂ V₁ ≤ hN Sig a k N₂ V₂ := hm.monotoneOn (hI _ hV₁) (hI _ hV₂) hc
  have a2 := hN_strictMono_N (k := k) ha ⟨by linarith [hV₁.1], hV₁.2⟩ h1 h12
  linarith

/-- (4c) uniform version: the root exceeds `2k`. -/
theorem E1_V_gt_2k (hV : ∃ V, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N V = 0) :
    ∃ V, 2 * k < V ∧ V < Sig / (2 * a) ∧ hN Sig a k N V = 0 := by
  obtain ⟨V, hV, h⟩ := hV; exact ⟨V, hV.1, hV.2, h⟩

end part4

section part5

variable {Sig a k sz : ℝ}

/-- aggregate slope `b = c/V`. -/
def bfun (Sig a sz V : ℝ) : ℝ := cfun Sig a sz V / V
/-- individual slope `β = c/(N V)`. -/
def betafun (Sig a sz N V : ℝ) : ℝ := cfun Sig a sz V / (N * V)
/-- price impact `λ = c/σ_z²`. -/
def lamfun (Sig a sz V : ℝ) : ℝ := cfun Sig a sz V / sz ^ 2
/-- capacity `T = β √(V/2k)`. -/
def Tfun (Sig a sz k N V : ℝ) : ℝ := betafun Sig a sz N V * Real.sqrt (V / (2 * k))

lemma cfun_sq (hV : V ≤ Sig / (2 * a)) (ha : 0 < a) :
    cfun Sig a sz V ^ 2 = sz ^ 2 * (Sig - 2 * a * V) := by
  unfold cfun
  have : 0 ≤ Sig - 2 * a * V := by
    have : 2 * a * V ≤ 2 * a * (Sig / (2 * a)) := mul_le_mul_of_nonneg_left hV (by linarith)
    rw [two_a_vmax ha] at this; linarith
  rw [mul_pow, Real.sq_sqrt this]

lemma cfun_pos (ha : 0 < a) (hsz : 0 < sz) (hV : V < Sig / (2 * a)) :
    0 < cfun Sig a sz V := by
  unfold cfun
  apply mul_pos hsz (Real.sqrt_pos.2 _)
  have : 2 * a * V < 2 * a * (Sig / (2 * a)) := mul_lt_mul_of_pos_left hV (by linarith)
  rw [two_a_vmax ha] at this; linarith

/-- (5, Lemma 1) MM side: `bV = c(V)`, `λ = bV/σ_z²`, `b = Nβ`, and the Riccati/consistency
identity `Σ − 2aV − b²V²/σ_z² = 0`. -/
theorem lemma1_mm (ha : 0 < a) (hsz : 0 < sz) {N V : ℝ} (hN0 : N ≠ 0)
    (hV : V ∈ Ioo 0 (Sig / (2 * a))) :
    bfun Sig a sz V * V = cfun Sig a sz V ∧
    lamfun Sig a sz V = bfun Sig a sz V * V / sz ^ 2 ∧
    bfun Sig a sz V = N * betafun Sig a sz N V ∧
    Sig - 2 * a * V - (bfun Sig a sz V) ^ 2 * V ^ 2 / sz ^ 2 = 0 := by
  have hV0 : V ≠ 0 := hV.1.ne'
  have hsz2 : sz ^ 2 ≠ 0 := by positivity
  have h1 : bfun Sig a sz V * V = cfun Sig a sz V := by unfold bfun; field_simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · unfold lamfun; rw [h1]
  · unfold bfun betafun; field_simp
  · have : (bfun Sig a sz V) ^ 2 * V ^ 2 = cfun Sig a sz V ^ 2 := by rw [← h1]; ring
    rw [this, cfun_sq hV.2.le ha]; field_simp; ring

/-- (5, Lemma 3 / E1) `u := T/β = √(V/2k)`, and `u > 1` for `V > 2k`. -/
theorem lemma3_u (ha : 0 < a) (hsz : 0 < sz) (hk : 0 < k) {N V : ℝ} (hN1 : 1 ≤ N)
    (hV : V ∈ Ioo (2 * k) (Sig / (2 * a))) :
    Tfun Sig a sz k N V / betafun Sig a sz N V = Real.sqrt (V / (2 * k)) ∧
    1 < Real.sqrt (V / (2 * k)) := by
  have hV0 : 0 < V := by linarith [hV.1]
  have hc := cfun_pos ha hsz hV.2
  have hb : 0 < betafun Sig a sz N V := div_pos hc (mul_pos (by linarith) hV0)
  refine ⟨?_, ?_⟩
  · unfold Tfun; field_simp
  · rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by linarith)]; linarith [hV.1]

/-- (5) `λβ = q/N` and `a' = a + (N−1)λβ = a + (N−1)q/N`. -/
theorem lam_beta_eq (ha : 0 < a) (hsz : 0 < sz) {N V : ℝ} (hN1 : 1 ≤ N)
    (hV : V ∈ Ioo 0 (Sig / (2 * a))) :
    lamfun Sig a sz V * betafun Sig a sz N V = qfun Sig a V / N := by
  have hV0 : V ≠ 0 := hV.1.ne'
  have hN0 : N ≠ 0 := by linarith
  have hsz2 : sz ^ 2 ≠ 0 := by positivity
  have : lamfun Sig a sz V * betafun Sig a sz N V
      = cfun Sig a sz V ^ 2 / (sz ^ 2 * (N * V)) := by
    unfold lamfun betafun; field_simp
  rw [this, cfun_sq hV.2.le ha]; unfold qfun; field_simp

/-- (5) **Lemma 2 / Lemma 3 identity**: if `h_N(V) = 0` (`V ∈ (2k, Σ/2a)`), then
`u = √(V/2k) = 1 + λβ/(2a')` with `a' = a + (N−1)λβ`, and equivalently
`T = β + λβ²/(2a')`. -/
theorem E1_u_identity (ha : 0 < a) (hsz : 0 < sz) (hk : 0 < k) {N V : ℝ} (hN1 : 1 ≤ N)
    (hV : V ∈ Ioo (2 * k) (Sig / (2 * a))) (h0 : hN Sig a k N V = 0) :
    Real.sqrt (V / (2 * k)) =
      1 + lamfun Sig a sz V * betafun Sig a sz N V /
        (2 * (a + (N - 1) * (lamfun Sig a sz V * betafun Sig a sz N V))) ∧
    Tfun Sig a sz k N V =
      betafun Sig a sz N V + lamfun Sig a sz V * betafun Sig a sz N V ^ 2 /
        (2 * (a + (N - 1) * (lamfun Sig a sz V * betafun Sig a sz N V))) := by
  have hV' : V ∈ Ioo 0 (Sig / (2 * a)) := ⟨by linarith [hV.1], hV.2⟩
  have hN0 : N ≠ 0 := by linarith
  have hq := qfun_pos ha hV'
  have hlb := lam_beta_eq (sz := sz) ha hsz hN1 hV'
  have hd := den_pos ha hN1 hq.le
  have key : lamfun Sig a sz V * betafun Sig a sz N V /
        (2 * (a + (N - 1) * (lamfun Sig a sz V * betafun Sig a sz N V)))
      = qfun Sig a V / (2 * (N * a + (N - 1) * qfun Sig a V)) := by
    rw [hlb]
    have : 2 * (N * a + (N - 1) * qfun Sig a V) ≠ 0 := hd.ne'
    have h2 : 2 * (a + (N - 1) * (qfun Sig a V / N)) ≠ 0 := by
      have : 2 * (a + (N - 1) * (qfun Sig a V / N)) = (2 * (N * a + (N - 1) * qfun Sig a V)) / N := by
        field_simp
      rw [this]; exact div_ne_zero hd.ne' hN0
    field_simp
  have hu : Real.sqrt (V / (2 * k)) = 1 + qfun Sig a V / (2 * (N * a + (N - 1) * qfun Sig a V)) := by
    unfold hN at h0; linarith
  refine ⟨by rw [key]; exact hu, ?_⟩
  have hb : betafun Sig a sz N V ≠ 0 := by
    have := cfun_pos ha hsz hV.2
    exact (div_pos this (mul_pos (by linarith) hV'.1)).ne'
  have e1 : Tfun Sig a sz k N V = betafun Sig a sz N V * Real.sqrt (V / (2 * k)) := rfl
  rw [e1, hu, ← key]; ring

/-- (5, E2, bonus) Per-insider profit `(β − β²/2T)V − kT = Φ(V)/N` (using `T = β√(V/2k)`;
no use of `h_N`). -/
theorem E2_profit (ha : 0 < a) (hsz : 0 < sz) (hk : 0 < k) {N V : ℝ} (hN1 : 1 ≤ N)
    (hV : V ∈ Ioo (2 * k) (Sig / (2 * a))) :
    (betafun Sig a sz N V - betafun Sig a sz N V ^ 2 / (2 * Tfun Sig a sz k N V)) * V
        - k * Tfun Sig a sz k N V = Phi Sig a sz k V / N := by
  have hV0 : 0 < V := by linarith [hV.1]
  have hN0 : N ≠ 0 := by linarith
  have hc := cfun_pos ha hsz hV.2
  have hb : 0 < betafun Sig a sz N V := div_pos hc (mul_pos (by linarith) hV0)
  have hu0 : 0 < Real.sqrt (V / (2 * k)) := Real.sqrt_pos.2 (div_pos hV0 (by linarith))
  have hu2 : Real.sqrt (V / (2 * k)) ^ 2 = V / (2 * k) := Real.sq_sqrt (div_pos hV0 (by linarith)).le
  have hinv : Real.sqrt (2 * k / V) = 1 / Real.sqrt (V / (2 * k)) := by
    rw [show 2 * k / V = (V / (2 * k))⁻¹ by field_simp, Real.sqrt_inv, one_div]
  have hV2 : V = 2 * k * Real.sqrt (V / (2 * k)) ^ 2 := by rw [hu2]; field_simp
  have hbV : betafun Sig a sz N V * (N * V) = cfun Sig a sz V := by
    unfold betafun; field_simp
  unfold Tfun Phi
  rw [hinv]
  set u := Real.sqrt (V / (2 * k))
  set β := betafun Sig a sz N V
  have hcN : cfun Sig a sz V / N = β * V := by
    rw [← hbV]; field_simp
  rw [mul_div_right_comm, hcN]
  have : V = 2 * k * u ^ 2 := hV2
  field_simp
  nlinarith [this]

end part5

section part6

variable {Sig a k sz : ℝ}

/-- (6, E3) For `N = 1`: `h_1(V) = 0 ⇔ V √V = Σ √(2k)/(2a)` (`V > 0`), i.e. `V^{3/2} = …`. -/
theorem E3_h1_iff (ha : 0 < a) (hk : 0 < k) {V : ℝ} (hV : 0 < V) :
    hN Sig a k 1 V = 0 ↔ V * Real.sqrt V = Sig * Real.sqrt (2 * k) / (2 * a) := by
  unfold hN qfun
  have hk2 : 0 < 2 * k := by linarith
  have hs : Real.sqrt (V / (2 * k)) = Real.sqrt V / Real.sqrt (2 * k) := Real.sqrt_div hV.le _
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.2 hk2
  rw [hs]
  simp only [sub_self, zero_mul, add_zero, one_mul]
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ V = s ^ 2 := ⟨Real.sqrt V, Real.sqrt_pos.2 hV,
    (Real.sq_sqrt hV.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  generalize Real.sqrt (2 * k) = r at hr ⊢
  constructor
  · intro h
    field_simp at h
    field_simp
    nlinarith [h]
  · intro h
    field_simp at h ⊢
    nlinarith [h]

/-- (6, E3, rpow form) `h_1(V)=0 ⇔ V^{3/2} = Σ√(2k)/(2a)`. -/
theorem E3_h1_iff_rpow (ha : 0 < a) (hk : 0 < k) {V : ℝ} (hV : 0 < V) :
    hN Sig a k 1 V = 0 ↔ V ^ ((3 : ℝ) / 2) = Sig * Real.sqrt (2 * k) / (2 * a) := by
  rw [E3_h1_iff ha hk hV]
  have : V ^ ((3 : ℝ) / 2) = V * Real.sqrt V := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hV.le (by norm_num)]; norm_num
  rw [this]

end part6


section part7

variable {Sig a k sz : ℝ}

/-- derivative of `Φ`: `Φ'(V) = σ_z (Σ √(2k/V) − 2aV) / (2 √(Σ−2aV) V)`. -/
theorem Phi_hasDerivAt (ha : 0 < a) (hk : 0 < k) {V : ℝ} (hV : V ∈ Ioo 0 (Sig / (2 * a))) :
    HasDerivAt (Phi Sig a sz k)
      (sz * (Sig * Real.sqrt (2 * k / V) - 2 * a * V) / (2 * Real.sqrt (Sig - 2 * a * V) * V)) V := by
  have hV0 : 0 < V := hV.1
  have hpos : 0 < Sig - 2 * a * V := by
    have : 2 * a * V < 2 * a * (Sig / (2 * a)) := mul_lt_mul_of_pos_left hV.2 (by linarith)
    rw [two_a_vmax ha] at this; linarith
  have h1 : HasDerivAt (fun V : ℝ => Sig - 2 * a * V) (-(2 * a)) V := by
    simpa using ((hasDerivAt_id V).const_mul (2 * a)).const_sub Sig
  have hc : HasDerivAt (cfun Sig a sz) (sz * (-(2 * a) / (2 * Real.sqrt (Sig - 2 * a * V)))) V :=
    (h1.sqrt hpos.ne').const_mul sz
  have h2 : HasDerivAt (fun V : ℝ => 2 * k / V) (-(2 * k) / V ^ 2) V := by
    exact ((hasDerivAt_const V (2 * k)).div (hasDerivAt_id V) hV0.ne').congr_deriv (by simp)
  have h3 : HasDerivAt (fun V : ℝ => Real.sqrt (2 * k / V))
      ((-(2 * k) / V ^ 2) / (2 * Real.sqrt (2 * k / V))) V :=
    h2.sqrt (div_pos (by linarith) hV0).ne'
  have hP : HasDerivAt (Phi Sig a sz k) _ V := hc.mul (h3.const_sub 1)
  refine hP.congr_deriv ?_
  have hA : Real.sqrt (Sig - 2 * a * V) ^ 2 = Sig - 2 * a * V := Real.sq_sqrt hpos.le
  have hApos : 0 < Real.sqrt (Sig - 2 * a * V) := Real.sqrt_pos.2 hpos
  have hs2 : Real.sqrt (2 * k / V) ^ 2 = 2 * k / V := Real.sq_sqrt (div_pos (by linarith) hV0).le
  have hspos : 0 < Real.sqrt (2 * k / V) := Real.sqrt_pos.2 (div_pos (by linarith) hV0)
  have hk' : 2 * k = Real.sqrt (2 * k / V) ^ 2 * V := by rw [hs2]; field_simp
  unfold cfun
  generalize Real.sqrt (Sig - 2 * a * V) = A at *
  generalize Real.sqrt (2 * k / V) = s at *
  field_simp
  linear_combination (2 * sz * k) * hA + (sz * (Sig - 2 * a * V)) * hk'

/-- (6) critical points of `Φ`: for `V ∈ (0, Σ/2a)`, `Φ'(V) = 0 ⇔ V√V = Σ√(2k)/(2a)`
(i.e. `Σ√(2k) = 2aV^{3/2}`). -/
theorem Phi_crit_iff (ha : 0 < a) (hk : 0 < k) (hsz : 0 < sz) {V : ℝ}
    (hV : V ∈ Ioo 0 (Sig / (2 * a))) :
    sz * (Sig * Real.sqrt (2 * k / V) - 2 * a * V) / (2 * Real.sqrt (Sig - 2 * a * V) * V) = 0 ↔
      V * Real.sqrt V = Sig * Real.sqrt (2 * k) / (2 * a) := by
  have hV0 : 0 < V := hV.1
  have hpos : 0 < Sig - 2 * a * V := by
    have : 2 * a * V < 2 * a * (Sig / (2 * a)) := mul_lt_mul_of_pos_left hV.2 (by linarith)
    rw [two_a_vmax ha] at this; linarith
  have hA : 0 < Real.sqrt (Sig - 2 * a * V) := Real.sqrt_pos.2 hpos
  have hs : Real.sqrt (2 * k / V) = Real.sqrt (2 * k) / Real.sqrt V := Real.sqrt_div (by linarith) _
  have hr : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.2 (by linarith)
  have hsV : 0 < Real.sqrt V := Real.sqrt_pos.2 hV0
  have hVV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV0.le
  rw [div_eq_zero_iff, hs]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hsz.ne'
      · field_simp at h
        rw [eq_div_iff (by positivity)]
        linear_combination (-1 : ℝ) * h
    · exfalso; exact (mul_pos (by positivity) hV0).ne' h
  · intro h
    left
    apply mul_eq_zero_of_right
    rw [eq_div_iff (by positivity)] at h
    field_simp
    linear_combination (-1 : ℝ) * h

/-- (6, E3) **`V₁` is the unique critical point of `Φ` on `(2k, Σ/2a)`** (for `Σ > 4ak`):
the `N = 1` equilibrium error `V₁` satisfies `Φ'(V₁) = 0`, and every `V ∈ (0, Σ/2a)` with
`Φ'(V)=0` equals `V₁`. -/
theorem E3_V1_unique_critical (ha : 0 < a) (hk : 0 < k) (hsz : 0 < sz) (hSig : 4 * a * k < Sig) :
    ∃! V : ℝ, V ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k 1 V = 0 ∧
      HasDerivAt (Phi Sig a sz k) 0 V := by
  obtain ⟨V, ⟨hV, h0⟩, huniq⟩ := E1_existsUnique ha hk hSig (N := 1) le_rfl
  have hV' : V ∈ Ioo 0 (Sig / (2 * a)) := ⟨by linarith [hV.1], hV.2⟩
  have hcrit : ∀ W ∈ Ioo 0 (Sig / (2 * a)),
      (hN Sig a k 1 W = 0 ↔ HasDerivAt (Phi Sig a sz k) 0 W) := by
    intro W hW
    rw [E3_h1_iff ha hk hW.1, ← Phi_crit_iff (sz := sz) ha hk hsz hW]
    constructor
    · intro h
      exact (Phi_hasDerivAt ha hk hW).congr_deriv h
    · intro h
      exact ((Phi_hasDerivAt ha hk hW).unique h).symm ▸ rfl
  refine ⟨V, ⟨hV, h0, (hcrit V hV').1 h0⟩, ?_⟩
  rintro W ⟨hW, _, hd⟩
  exact huniq W ⟨hW, (hcrit W ⟨by linarith [hW.1], hW.2⟩).2 hd⟩

end part7

end

end Fama.ThmJ
