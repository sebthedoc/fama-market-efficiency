import Fama.ThmJ.Base

/-!
# Theorem J (non-stationary floor), part (a): concavity of `Φ`, tangent point, floor `v**`
Hypotheses everywhere: `0 ≤ a`, `0 < k`, `0 < sz`, `4 a k < Sig`.
-/
namespace Fama.ThmJ

noncomputable section

/-- Informative region `(2k, V_max)`: `2k < V` and `2aV < Σ` (`V_max = ∞` if `a = 0`). -/
def Dom (Sig a k : ℝ) : Set ℝ := {V | 2 * k < V ∧ 2 * a * V < Sig}

/-- Extended region `{V > 0, 2aV < Σ}` on which the formulas are analytic. -/
def Dom0 (Sig a : ℝ) : Set ℝ := {V | 0 < V ∧ 2 * a * V < Sig}

/-- Closed form of `Φ'(V)`:
`Φ' = σ_z ( −a(1−x)/√w + √w · x/(2V) )`, `w = Σ − 2aV`, `x = √(2k/V)`. -/
def Dphi (Sig a sz k V : ℝ) : ℝ :=
  sz * (-(a * (1 - Real.sqrt (2 * k / V)) / Real.sqrt (Sig - 2 * a * V))
    + Real.sqrt (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (2 * V))

/-- `h(V) = V Φ'(V) − Φ(V)`. -/
def hfun (Sig a sz k V : ℝ) : ℝ := V * Dphi Sig a sz k V - Phi Sig a sz k V

/-- Frontier `U(V) = max{0,Φ(V)}` for `V > 2k` (there `Φ ≥ 0`), `U := 0` for `V ≤ 2k`;
beyond `V_max` Lean's `√(negative) = 0` gives `Φ = 0`, so `U = 0` there too. -/
def Ufun (Sig a sz k V : ℝ) : ℝ := if 2 * k < V then Phi Sig a sz k V else 0

theorem phi_hasDerivAt {Sig a sz k V : ℝ} (hk : 0 < k) (hV : 0 < V) (hw : 2 * a * V < Sig) :
    HasDerivAt (Phi Sig a sz k) (Dphi Sig a sz k V) V := by
  have hw' : 0 < Sig - 2 * a * V := by linarith
  have hx : 0 < 2 * k / V := by positivity
  have h1 : HasDerivAt (fun V : ℝ => Sig - 2 * a * V) (-(2 * a)) V := by
    have := ((hasDerivAt_id V).const_mul (2 * a)).const_sub Sig
    simpa using this
  have h2 := h1.sqrt hw'.ne'
  have h3 : HasDerivAt (fun V : ℝ => 2 * k / V) (-(2 * k) / V ^ 2) V := by
    have h := (hasDerivAt_const V (2 * k)).div (hasDerivAt_id' V) hV.ne'
    convert h using 1
    simp
  have h4 := h3.sqrt hx.ne'
  have h5 := (h2.const_mul sz).mul (h4.const_sub 1)
  have hfun : Phi Sig a sz k = fun V => sz * Real.sqrt (Sig - 2 * a * V) * (1 - Real.sqrt (2 * k / V)) := by
    funext V; simp [Phi, cfun]
  rw [hfun]
  convert h5 using 1
  set x := Real.sqrt (2 * k / V) with hxdef
  set sw := Real.sqrt (Sig - 2 * a * V) with hsw
  have hx2 : x ^ 2 = 2 * k / V := Real.sq_sqrt hx.le
  have hxpos : 0 < x := Real.sqrt_pos.mpr hx
  have hswpos : 0 < sw := Real.sqrt_pos.mpr hw'
  have hk2 : 2 * k = x ^ 2 * V := by rw [hx2]; field_simp
  unfold Dphi
  rw [← hxdef, ← hsw]
  have : k = x ^ 2 * V / 2 := by linarith
  rw [this]
  field_simp

section Basic
variable {Sig a sz k : ℝ}

theorem Dom_sub_Dom0 (hk : 0 < k) : Dom Sig a k ⊆ Dom0 Sig a := fun _ h => ⟨by linarith [h.1], h.2⟩

theorem mem_Dom_of_between (ha : 0 ≤ a) {x y z : ℝ} (hx : x ∈ Dom Sig a k) (hy : y ∈ Dom Sig a k)
    (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ Dom Sig a k := by
  refine ⟨by linarith [hx.1], ?_⟩
  have : 2 * a * z ≤ 2 * a * y := by nlinarith [hy.1]
  linarith [hy.2]

theorem Dom_convex (ha : 0 ≤ a) : Convex ℝ (Dom Sig a k) := by
  intro x hx y hy p q hp hq hpq
  simp only [smul_eq_mul]
  rcases hp.eq_or_lt with h0 | h0
  · subst h0
    have : q = 1 := by linarith
    subst this
    simpa using hy
  · obtain rfl : q = 1 - p := by linarith
    refine ⟨?_, ?_⟩
    · have h1 := mul_pos h0 (sub_pos.2 hx.1)
      have h2 := mul_nonneg hq (sub_pos.2 hy.1).le
      linarith
    · have h1 := mul_pos h0 (sub_pos.2 hx.2)
      have h2 := mul_nonneg hq (sub_pos.2 hy.2).le
      nlinarith [mul_nonneg ha h1.le, mul_nonneg ha h2]

/-- Facts about `x = √(2k/V)`, `w = Σ − 2aV` on `Dom`. -/
theorem Dom_facts (hk : 0 < k) {V : ℝ} (hV : V ∈ Dom Sig a k) :
    0 < V ∧ 0 < Sig - 2 * a * V ∧ 0 < Real.sqrt (2 * k / V) ∧ Real.sqrt (2 * k / V) < 1
      ∧ 0 < Real.sqrt (Sig - 2 * a * V) := by
  have hV0 : 0 < V := by linarith [hV.1]
  have hw : 0 < Sig - 2 * a * V := by linarith [hV.2]
  refine ⟨hV0, hw, Real.sqrt_pos.mpr (by positivity), ?_, Real.sqrt_pos.mpr hw⟩
  have : 2 * k / V < 1 := by rw [div_lt_one hV0]; linarith [hV.1]
  calc Real.sqrt (2 * k / V) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) this
    _ = 1 := Real.sqrt_one

theorem dphi_strictAntiOn (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) :
    StrictAntiOn (Dphi Sig a sz k) (Dom Sig a k) := by
  intro V1 h1 V2 h2 hlt
  obtain ⟨hV1, hw1, hx1, hx1', hs1⟩ := Dom_facts (a := a) hk h1
  obtain ⟨hV2, hw2, hx2, hx2', hs2⟩ := Dom_facts (a := a) hk h2
  have hxx : Real.sqrt (2 * k / V2) < Real.sqrt (2 * k / V1) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left (by positivity) hV1 hlt)
  have hss : Real.sqrt (Sig - 2 * a * V2) ≤ Real.sqrt (Sig - 2 * a * V1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  set x1 := Real.sqrt (2 * k / V1)
  set x2 := Real.sqrt (2 * k / V2)
  set s1 := Real.sqrt (Sig - 2 * a * V1)
  set s2 := Real.sqrt (Sig - 2 * a * V2)
  have hA : a * (1 - x1) / s1 ≤ a * (1 - x2) / s2 := by
    have e1 : a * (1 - x1) / s1 ≤ a * (1 - x2) / s1 := by
      apply div_le_div_of_nonneg_right _ hs1.le
      nlinarith
    have e2 : a * (1 - x2) / s1 ≤ a * (1 - x2) / s2 := by
      apply div_le_div_of_nonneg_left _ hs2 hss
      exact mul_nonneg ha (by linarith)
    exact e1.trans e2
  have hB : s2 * x2 / (2 * V2) < s1 * x1 / (2 * V1) := by
    have n1 : s2 * x2 < s1 * x1 := by nlinarith
    calc s2 * x2 / (2 * V2) < s1 * x1 / (2 * V2) := by
          apply div_lt_div_of_pos_right n1 (by positivity)
      _ < s1 * x1 / (2 * V1) := by
          apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  unfold Dphi
  apply mul_lt_mul_of_pos_left _ hs
  linarith

/-- Strict tangent inequality: `Φ(y) < Φ(x) + Φ'(x)(y−x)` for `x ≠ y` in `Dom`. -/
theorem phi_strict_tangent (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {x y : ℝ}
    (hx : x ∈ Dom Sig a k) (hy : y ∈ Dom Sig a k) (hne : x ≠ y) :
    Phi Sig a sz k y < Phi Sig a sz k x + Dphi Sig a sz k x * (y - x) := by
  have key : ∀ {u v : ℝ}, u ∈ Dom Sig a k → v ∈ Dom Sig a k → u < v →
      ∃ ξ ∈ Set.Ioo u v, Dphi Sig a sz k ξ = (Phi Sig a sz k v - Phi Sig a sz k u) / (v - u) := by
    intro u v hu hv huv
    have hder : ∀ z ∈ Set.Icc u v, HasDerivAt (Phi Sig a sz k) (Dphi Sig a sz k z) z := by
      intro z hz
      have hzD := mem_Dom_of_between ha hu hv hz.1 hz.2
      exact phi_hasDerivAt hk (Dom_facts (a := a) hk hzD).1 hzD.2
    exact exists_hasDerivAt_eq_slope (Phi Sig a sz k) (Dphi Sig a sz k) huv
      (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
      (fun z hz => hder z (Set.Ioo_subset_Icc_self hz))
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ξ, hξ, hξe⟩ := key hx hy h
    have hξD := mem_Dom_of_between ha hx hy hξ.1.le hξ.2.le
    have hlt := dphi_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs hx hξD hξ.1
    rw [eq_div_iff (by linarith)] at hξe
    nlinarith
  · obtain ⟨ξ, hξ, hξe⟩ := key hy hx h
    have hξD := mem_Dom_of_between ha hy hx hξ.1.le hξ.2.le
    have hlt := dphi_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs hξD hx hξ.2
    rw [eq_div_iff (by linarith)] at hξe
    nlinarith

theorem phi_tangent (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {x y : ℝ}
    (hx : x ∈ Dom Sig a k) (hy : y ∈ Dom Sig a k) :
    Phi Sig a sz k y ≤ Phi Sig a sz k x + Dphi Sig a sz k x * (y - x) := by
  by_cases h : x = y
  · subst h; simp
  · exact (phi_strict_tangent ha hk hs hx hy h).le

/-- **(1a) `Φ` is strictly concave on `(2k, V_max)`** (its derivative is strictly decreasing,
so `Φ'' < 0` in the sense of strict monotonicity of `Φ'`). -/
theorem phi_strictConcaveOn (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) :
    StrictConcaveOn ℝ (Dom Sig a k) (Phi Sig a sz k) := by
  refine ⟨Dom_convex ha, ?_⟩
  intro x hx y hy hne p q hp hq hpq
  have hz : p • x + q • y ∈ Dom Sig a k := Dom_convex ha hx hy hp.le hq.le hpq
  simp only [smul_eq_mul] at hz ⊢
  obtain rfl : p = 1 - q := by linarith
  have hz1 : (1 - q) * x + q * y ≠ x := by
    intro h; have : q * (y - x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hne (by linarith)
  have hz2 : (1 - q) * x + q * y ≠ y := by
    intro h; have : (1 - q) * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hne (by linarith)
  have t1 := phi_strict_tangent ha hk hs hz hx hz1
  have t2 := phi_strict_tangent ha hk hs hz hy hz2
  have m1 := mul_lt_mul_of_pos_left t1 hp
  have m2 := mul_lt_mul_of_pos_left t2 hq
  set z := (1 - q) * x + q * y
  have e : Dphi Sig a sz k z * ((1 - q) * (x - z) + q * (y - z)) = 0 := by
    have : (1 - q) * (x - z) + q * (y - z) = 0 := by simp only [z]; ring
    rw [this]; ring
  nlinarith [e]

theorem phi_pos (hk : 0 < k) (hs : 0 < sz) {V : ℝ} (hV : V ∈ Dom Sig a k) : 0 < Phi Sig a sz k V := by
  obtain ⟨_, _, _, h1, h2⟩ := Dom_facts (a := a) hk hV
  unfold Phi cfun
  have : 0 < 1 - Real.sqrt (2 * k / V) := by linarith
  positivity

theorem phi_eq_zero_of_ge {V : ℝ} (hV : Sig ≤ 2 * a * V) : Phi Sig a sz k V = 0 := by
  unfold Phi cfun
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; simp

theorem Ufun_eq_Phi {V : ℝ} (hV : 2 * k < V) : Ufun Sig a sz k V = Phi Sig a sz k V := by
  simp [Ufun, hV]

theorem Ufun_eq_zero {V : ℝ} (hV : V ≤ 2 * k) : Ufun Sig a sz k V = 0 := by
  simp [Ufun, not_lt.mpr hV]

theorem Ufun_nonneg (hk : 0 < k) (hs : 0 < sz) (V : ℝ) : 0 ≤ Ufun Sig a sz k V := by
  by_cases h : 2 * k < V
  · rw [Ufun_eq_Phi h]
    by_cases hw : 2 * a * V < Sig
    · exact (phi_pos hk hs ⟨h, hw⟩).le
    · rw [phi_eq_zero_of_ge (by linarith)]
  · rw [Ufun_eq_zero (not_lt.mp h)]

/-- On `V > 2k`, `U = max{0, Φ}` (the paper's definition). -/
theorem Ufun_eq_max (hk : 0 < k) (hs : 0 < sz) {V : ℝ} (hV : 2 * k < V) :
    Ufun Sig a sz k V = max 0 (Phi Sig a sz k V) := by
  have := Ufun_nonneg (Sig := Sig) (a := a) hk hs V
  rw [Ufun_eq_Phi hV] at this ⊢
  exact (max_eq_right this).symm

theorem Ufun_eq_zero_of_ge {V : ℝ} (hV : Sig ≤ 2 * a * V) : Ufun Sig a sz k V = 0 := by
  unfold Ufun; split_ifs
  · exact phi_eq_zero_of_ge hV
  · rfl

/-- `Φ(2k) = 0`. -/
theorem phi_at_2k (hk : 0 < k) : Phi Sig a sz k (2 * k) = 0 := by
  unfold Phi
  have : 2 * k / (2 * k) = 1 := by field_simp
  rw [this]; simp

/-- **(1b) `Φ'(2k⁺) = σ_z √(Σ − 4ak) / (4k) > 0`**: closed form, derivative of `Φ` at `2k`
(`Φ` is analytic there), and the right-limit of `Φ'` from inside `(2k, V_max)`. -/
theorem dphi_at_2k (hk : 0 < k) : Dphi Sig a sz k (2 * k) = sz * Real.sqrt (Sig - 4 * a * k) / (4 * k) := by
  unfold Dphi
  have h1 : 2 * k / (2 * k) = 1 := by field_simp
  have h2 : Sig - 2 * a * (2 * k) = Sig - 4 * a * k := by ring
  rw [h1, h2]
  simp
  field_simp
  ring

theorem dphi_at_2k_pos (hk : 0 < k) (hs : 0 < sz) (hS : 4 * a * k < Sig) :
    0 < Dphi Sig a sz k (2 * k) := by
  rw [dphi_at_2k hk]
  have : 0 < Real.sqrt (Sig - 4 * a * k) := Real.sqrt_pos.mpr (by linarith)
  positivity

theorem phi_hasDerivAt_2k (hk : 0 < k) (hs : 0 < sz) (hS : 4 * a * k < Sig) :
    HasDerivAt (Phi Sig a sz k) (sz * Real.sqrt (Sig - 4 * a * k) / (4 * k)) (2 * k) := by
  have := phi_hasDerivAt (Sig := Sig) (a := a) (sz := sz) hk (V := 2 * k) (by linarith) (by linarith)
  rwa [dphi_at_2k hk] at this

theorem Dom0_isOpen : IsOpen (Dom0 Sig a) := by
  have : Dom0 Sig a = {V : ℝ | 0 < V} ∩ {V : ℝ | 2 * a * V < Sig} := by
    ext V; simp [Dom0]
  rw [this]
  exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt (by fun_prop) continuous_const)

theorem dphi_continuousOn (hk : 0 < k) : ContinuousOn (Dphi Sig a sz k) (Dom0 Sig a) := by
  intro V hV
  have hV0 : 0 < V := hV.1
  have hw : Sig - 2 * a * V ≠ 0 := by have := hV.2; intro h; linarith
  have hw' : Real.sqrt (Sig - 2 * a * V) ≠ 0 := by
    have : 0 < Sig - 2 * a * V := by linarith [hV.2]
    exact (Real.sqrt_pos.mpr this).ne'
  have h2V : 2 * V ≠ 0 := by positivity
  unfold Dphi
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | exact hV0.ne' | exact hw' | exact hw | exact h2V)

/-- Right limit `Φ'(2k⁺)` as a limit of `Φ'` from inside the informative region. -/
theorem dphi_tendsto_2k (hk : 0 < k) (hS : 4 * a * k < Sig) :
    Filter.Tendsto (Dphi Sig a sz k) (nhdsWithin (2 * k) (Set.Ioi (2 * k)))
      (nhds (sz * Real.sqrt (Sig - 4 * a * k) / (4 * k))) := by
  rw [← dphi_at_2k hk]
  have hc : ContinuousAt (Dphi Sig a sz k) (2 * k) := by
    have := dphi_continuousOn (Sig := Sig) (a := a) (sz := sz) hk (2 * k) ⟨by linarith, by linarith⟩
    refine this.continuousAt ?_
    exact Dom0_isOpen.mem_nhds ⟨by linarith, by linarith⟩
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem hfun_strictAntiOn (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) :
    StrictAntiOn (hfun Sig a sz k) (Dom Sig a k) := by
  intro V1 h1 V2 h2 hlt
  have hD := dphi_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs h1 h2 hlt
  have ht := phi_tangent ha hk hs h2 h1
  have hV1 : 0 < V1 := (Dom_facts (a := a) hk h1).1
  unfold hfun
  nlinarith [mul_pos hV1 (sub_pos.2 hD)]

theorem hfun_at_2k_pos (hk : 0 < k) (hs : 0 < sz) (hS : 4 * a * k < Sig) :
    0 < hfun Sig a sz k (2 * k) := by
  unfold hfun
  rw [phi_at_2k hk]
  have := dphi_at_2k_pos (a := a) hk hs hS
  nlinarith

/-- Numerator of `Φ'`: `Φ' = σ_z E / √w`. -/
def Efun (Sig a k V : ℝ) : ℝ :=
  (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (2 * V) - a * (1 - Real.sqrt (2 * k / V))

theorem dphi_eq_E (hk : 0 < k) {V : ℝ} (hV : V ∈ Dom0 Sig a) :
    Dphi Sig a sz k V = sz * Efun Sig a k V / Real.sqrt (Sig - 2 * a * V) := by
  have hw : 0 < Sig - 2 * a * V := by linarith [hV.2]
  have hsw : 0 < Real.sqrt (Sig - 2 * a * V) := Real.sqrt_pos.mpr hw
  have hsq : Real.sqrt (Sig - 2 * a * V) ^ 2 = Sig - 2 * a * V := Real.sq_sqrt hw.le
  have hV0 := hV.1
  unfold Dphi Efun
  set sw := Real.sqrt (Sig - 2 * a * V)
  set x := Real.sqrt (2 * k / V)
  rw [← hsq]
  field_simp
  ring

theorem Efun_continuousOn (hk : 0 < k) : ContinuousOn (Efun Sig a k) (Set.Ioi 0) := by
  intro V hV
  have hV0 : 0 < V := hV
  have h2V : 2 * V ≠ 0 := by positivity
  unfold Efun
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | exact hV0.ne' | exact h2V)

theorem phi_continuousOn (hk : 0 < k) : ContinuousOn (Phi Sig a sz k) (Dom0 Sig a) :=
  fun _ hV => (phi_hasDerivAt hk hV.1 hV.2).continuousAt.continuousWithinAt

/-- **(2a) Existence of the tangent point, `a > 0`**: a unique critical point `v_crit ∈ (2k,V_max)`
(`Φ'(v_crit) = 0`, the maximiser of `Φ`) and `τ ∈ (2k, v_crit)` with `τ Φ'(τ) = Φ(τ)`. -/
theorem exists_tangent_pos (ha : 0 < a) (hk : 0 < k) (hs : 0 < sz) (hS : 4 * a * k < Sig) :
    ∃ vc τ : ℝ, vc ∈ Dom Sig a k ∧ Dphi Sig a sz k vc = 0 ∧ τ ∈ Dom Sig a k ∧ τ < vc ∧
      hfun Sig a sz k τ = 0 := by
  set Vm := Sig / (2 * a) with hVm
  have hVm2 : 2 * k < Vm := by rw [hVm, lt_div_iff₀ (by positivity)]; nlinarith
  have hVmeq : 2 * a * Vm = Sig := by rw [hVm]; field_simp
  have hE0 : 0 < Efun Sig a k (2 * k) := by
    unfold Efun
    have h1 : 2 * k / (2 * k) = 1 := by field_simp
    rw [h1]; simp
    have : 0 < Sig - 2 * a * (2 * k) := by linarith
    positivity
  have hE1 : Efun Sig a k Vm < 0 := by
    unfold Efun
    have hx : Real.sqrt (2 * k / Vm) < 1 := by
      have : 2 * k / Vm < 1 := by rw [div_lt_one (by linarith)]; exact hVm2
      calc Real.sqrt (2 * k / Vm) < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) this
        _ = 1 := Real.sqrt_one
    have : Sig - 2 * a * Vm = 0 := by linarith
    rw [this]; simp
    nlinarith
  have hcont : ContinuousOn (Efun Sig a k) (Set.Icc (2 * k) Vm) :=
    (Efun_continuousOn hk).mono (fun V hV => by
      show 0 < V; linarith [hV.1])
  obtain ⟨vc, hvc, hvce⟩ := intermediate_value_Icc' (by linarith : 2 * k ≤ Vm) hcont
    (show (0 : ℝ) ∈ Set.Icc (Efun Sig a k Vm) (Efun Sig a k (2 * k)) from ⟨hE1.le, hE0.le⟩)
  have hvc1 : 2 * k < vc := lt_of_le_of_ne hvc.1 (by rintro rfl; linarith)
  have hvc2 : vc < Vm := lt_of_le_of_ne hvc.2 (by rintro rfl; linarith)
  have hvcD : vc ∈ Dom Sig a k := ⟨hvc1, by nlinarith⟩
  have hD0 : Dphi Sig a sz k vc = 0 := by
    rw [dphi_eq_E hk (Dom_sub_Dom0 hk hvcD), hvce]; simp
  -- τ by IVT on h over [2k, vc]
  have hsub : Set.Icc (2 * k) vc ⊆ Dom0 Sig a := fun V hV =>
    ⟨by linarith [hV.1], by nlinarith [hvcD.2, hV.2]⟩
  have hhc : ContinuousOn (hfun Sig a sz k) (Set.Icc (2 * k) vc) := by
    unfold hfun
    exact (continuousOn_id.mul ((dphi_continuousOn hk).mono hsub)).sub ((phi_continuousOn hk).mono hsub)
  have hhvc : hfun Sig a sz k vc < 0 := by
    unfold hfun; rw [hD0]; have := phi_pos hk hs hvcD; linarith
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' hvc1.le hhc
    (show (0 : ℝ) ∈ Set.Icc (hfun Sig a sz k vc) (hfun Sig a sz k (2 * k)) from
      ⟨hhvc.le, (hfun_at_2k_pos hk hs hS).le⟩)
  have hτ1 : 2 * k < τ := lt_of_le_of_ne hτ.1 (by
    rintro rfl; have := hfun_at_2k_pos (a := a) (sz := sz) hk hs hS; linarith)
  have hτ2 : τ < vc := lt_of_le_of_ne hτ.2 (by rintro rfl; linarith)
  have hτD : τ ∈ Dom Sig a k := ⟨hτ1, by nlinarith [hvcD.2, hτ2, ha]⟩
  exact ⟨vc, τ, hvcD, hD0, hτD, hτ2, hτe⟩

/-- **(2a) Tangent point, `a = 0`**: `τ = 9k/2` (closed form). -/
theorem tangent_zero (hk : 0 < k) (hs : 0 < sz) (hS : 0 < Sig) :
    (9 * k / 2) ∈ Dom Sig 0 k ∧ hfun Sig 0 sz k (9 * k / 2) = 0 := by
  refine ⟨⟨by linarith, by simpa using hS⟩, ?_⟩
  have h1 : 2 * k / (9 * k / 2) = (2 / 3) ^ 2 := by field_simp; ring
  have h2 : Real.sqrt (2 * k / (9 * k / 2)) = 2 / 3 := by
    rw [h1]; exact Real.sqrt_sq (by norm_num)
  unfold hfun Dphi Phi cfun
  rw [h2]
  simp
  field_simp
  ring

/-- Uniqueness of the tangent point: `h` is strictly decreasing on `Dom`. -/
theorem tangent_unique (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ τ' : ℝ}
    (h1 : τ ∈ Dom Sig a k) (h2 : τ' ∈ Dom Sig a k) (e1 : hfun Sig a sz k τ = 0)
    (e2 : hfun Sig a sz k τ' = 0) : τ = τ' :=
  (hfun_strictAntiOn ha hk hs).injOn h1 h2 (by rw [e1, e2])

end Basic

section Floor
variable {Sig a sz k : ℝ}

/-- `κ = Φ(τ)/τ = Φ'(τ)`. -/
theorem dphi_tau (hk : 0 < k) {τ : ℝ} (hτ : τ ∈ Dom Sig a k) (hτe : hfun Sig a sz k τ = 0) :
    Dphi Sig a sz k τ = Phi Sig a sz k τ / τ := by
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  rw [eq_div_iff hτ0.ne']
  unfold hfun at hτe; linarith [mul_comm τ (Dphi Sig a sz k τ)]

theorem kappa_pos (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k) :
    0 < Phi Sig a sz k τ / τ :=
  div_pos (phi_pos hk hs hτ) (Dom_facts (a := a) hk hτ).1

/-- Tangent line at `v` (with `Φ'(v) ≥ 0`, `h(v) ≤ 0`) dominates the frontier `U` on all of `[0,∞)`. -/
theorem U_le_line (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {v : ℝ} (hv : v ∈ Dom Sig a k)
    (hD : 0 ≤ Dphi Sig a sz k v) (hh : hfun Sig a sz k v ≤ 0) {V : ℝ} (hV : 0 ≤ V) :
    Ufun Sig a sz k V ≤ Phi Sig a sz k v + Dphi Sig a sz k v * (V - v) := by
  by_cases h1 : 2 * k < V
  · rw [Ufun_eq_Phi h1]
    by_cases h2 : 2 * a * V < Sig
    · exact phi_tangent ha hk hs hv ⟨h1, h2⟩
    · rw [phi_eq_zero_of_ge (not_lt.mp h2)]
      have hvV : v ≤ V := by
        by_contra hc; rw [not_le] at hc
        nlinarith [hv.2, not_lt.mp h2, mul_nonneg ha (sub_nonneg.2 hc.le)]
      have := phi_pos hk hs hv
      nlinarith [mul_nonneg hD (sub_nonneg.2 hvV)]
  · rw [Ufun_eq_zero (not_lt.mp h1)]
    unfold hfun at hh
    nlinarith [mul_nonneg hD hV]

/-- **(2b)** `U(V) ≤ κ V` for all `V ≥ 0`, `κ = Φ(τ)/τ`. -/
theorem U_le_kappa (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {V : ℝ} (hV : 0 ≤ V) :
    Ufun Sig a sz k V ≤ Phi Sig a sz k τ / τ * V := by
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  have hD := dphi_tau hk hτ hτe (sz := sz)
  have := U_le_line ha hk hs hτ (by rw [hD]; exact (kappa_pos hk hs hτ).le) hτe.le hV
  rw [hD] at this
  have e : Phi Sig a sz k τ + Phi Sig a sz k τ / τ * (V - τ) = Phi Sig a sz k τ / τ * V := by
    field_simp; ring
  linarith

theorem phi_le_kappa (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {V : ℝ} (hV : 2 * k < V) :
    Phi Sig a sz k V ≤ Phi Sig a sz k τ / τ * V := by
  have := U_le_kappa ha hk hs hτ hτe (by linarith : 0 ≤ V)
  rwa [Ufun_eq_Phi hV] at this

theorem phi_lt_kappa (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {V : ℝ} (hV : V ∈ Dom Sig a k) (hne : V ≠ τ) :
    Phi Sig a sz k V < Phi Sig a sz k τ / τ * V := by
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  have hD := dphi_tau hk hτ hτe (sz := sz)
  have := phi_strict_tangent ha hk hs hτ hV (Ne.symm hne)
  rw [hD] at this
  have e : Phi Sig a sz k τ + Phi Sig a sz k τ / τ * (V - τ) = Phi Sig a sz k τ / τ * V := by
    field_simp; ring
  linarith

/-- **(2c)** `κ = sup_{V>2k} Φ(V)/V`, attained at `τ`. -/
theorem kappa_isGreatest (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) :
    IsGreatest {r : ℝ | ∃ V, 2 * k < V ∧ r = Phi Sig a sz k V / V} (Phi Sig a sz k τ / τ) := by
  refine ⟨⟨τ, hτ.1, rfl⟩, ?_⟩
  rintro r ⟨V, hV, rfl⟩
  have hV0 : 0 < V := by linarith
  rw [div_le_iff₀ hV0]
  have := phi_le_kappa ha hk hs hτ hτe hV
  linarith

section Sums
variable {ι : Type*}

/-- **(3a)** floor `v** = F/κ`: for any finite weighted family. -/
theorem floor_low (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (s : Finset ι) (w V : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hV : ∀ i ∈ s, 0 ≤ V i) {F : ℝ} (hF : F ≤ ∑ i ∈ s, w i * Ufun Sig a sz k (V i)) :
    F / (Phi Sig a sz k τ / τ) ≤ ∑ i ∈ s, w i * V i := by
  have h1 : ∑ i ∈ s, w i * Ufun Sig a sz k (V i) ≤ ∑ i ∈ s, w i * (Phi Sig a sz k τ / τ * V i) :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (U_le_kappa ha hk hs hτ hτe (hV i hi)) (hw i hi)
  have h2 : ∑ i ∈ s, w i * (Phi Sig a sz k τ / τ * V i) = Phi Sig a sz k τ / τ * ∑ i ∈ s, w i * V i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [div_le_iff₀ (kappa_pos hk hs hτ)]
  linarith

/-- **(3b)** floor `v*` for `F ≥ F_τ`: `v` on the increasing branch (`τ ≤ v`, `Φ'(v) > 0`) with
`Φ(v) = F`; every weighted family with `F ≤ Σ w_i U(V_i)` has mean `≥ v`. -/
theorem floor_high (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {v : ℝ} (hv : v ∈ Dom Sig a k) (hτv : τ ≤ v)
    (hDv : 0 < Dphi Sig a sz k v) (s : Finset ι) (w V : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hV : ∀ i ∈ s, 0 ≤ V i) {F : ℝ} (hFv : Phi Sig a sz k v = F)
    (hF : F ≤ ∑ i ∈ s, w i * Ufun Sig a sz k (V i)) : v ≤ ∑ i ∈ s, w i * V i := by
  have hhv : hfun Sig a sz k v ≤ 0 := by
    have := (hfun_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs).antitoneOn hτ hv hτv
    linarith
  set A := Phi Sig a sz k v
  set D := Dphi Sig a sz k v
  have h1 : ∑ i ∈ s, w i * Ufun Sig a sz k (V i) ≤ ∑ i ∈ s, w i * (A + D * (V i - v)) :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (U_le_line ha hk hs hv hDv.le hhv (hV i hi)) (hw i hi)
  have h2 : ∑ i ∈ s, w i * (A + D * (V i - v)) = A * ∑ i ∈ s, w i + D * ∑ i ∈ s, w i * V i
      - D * v * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h2
  have : D * v ≤ D * ∑ i ∈ s, w i * V i := by nlinarith
  exact le_of_mul_le_mul_left this hDv

end Sums

theorem dphi_pos_of_lt (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {v vc : ℝ} (hv : v ∈ Dom Sig a k)
    (hvc : vc ∈ Dom Sig a k) (hD0 : Dphi Sig a sz k vc = 0) (hlt : v < vc) :
    0 < Dphi Sig a sz k v := by
  have := dphi_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs hv hvc hlt
  rwa [hD0] at this

theorem dphi_pos_a0 (hk : 0 < k) (hs : 0 < sz) {V : ℝ} (hV : V ∈ Dom Sig 0 k) :
    0 < Dphi Sig 0 sz k V := by
  obtain ⟨hV0, hw, hx, hx1, hsw⟩ := Dom_facts (a := 0) hk hV
  have hSig : 0 < Sig := by simpa using hw
  unfold Dphi
  simp
  have : 0 < Real.sqrt (2 * k / V) := hx
  positivity

/-- Characterisation of `v*(F)`: the smallest `V ≥ 2k` with `Φ(V) = F` is the solution on the
increasing branch (`Φ'(v) > 0`). -/
theorem isLeast_of_incr (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {v F : ℝ} (hv : v ∈ Dom Sig a k)
    (hDv : 0 < Dphi Sig a sz k v) (hFv : Phi Sig a sz k v = F) (hF : 0 < F) :
    IsLeast {V | 2 * k ≤ V ∧ Phi Sig a sz k V = F} v := by
  refine ⟨⟨hv.1.le, hFv⟩, ?_⟩
  rintro V ⟨h1, h2⟩
  by_contra hlt
  rw [not_le] at hlt
  have hV1 : 2 * k < V := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · rw [← h, phi_at_2k hk] at h2; linarith
  have hV2 : 2 * a * V < Sig := by
    by_contra hc
    rw [phi_eq_zero_of_ge (not_lt.mp hc)] at h2; linarith
  have := phi_strict_tangent ha hk hs hv ⟨hV1, hV2⟩ (ne_of_gt hlt)
  nlinarith [mul_pos hDv (sub_pos.2 hlt)]

theorem tau_le_of_phi_ge (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ v : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hv : v ∈ Dom Sig a k)
    (h : Phi Sig a sz k τ ≤ Phi Sig a sz k v) : τ ≤ v := by
  by_contra hlt; rw [not_le] at hlt
  have hD := dphi_tau hk hτ hτe (sz := sz)
  have := phi_strict_tangent ha hk hs hτ hv (ne_of_gt hlt)
  rw [hD] at this
  nlinarith [mul_pos (kappa_pos hk hs hτ) (sub_pos.2 hlt)]

/-- **(3c)** Existence of `v*(F)` for `0 < F < F_c` (`a > 0`, `F_c = Φ(v_crit)`), on the increasing
branch, with the min-characterisation. -/
theorem exists_vstar_pos (ha : 0 < a) (hk : 0 < k) (hs : 0 < sz) {vc : ℝ} (hvc : vc ∈ Dom Sig a k)
    (hD0 : Dphi Sig a sz k vc = 0) {F : ℝ} (hF0 : 0 < F) (hF : F < Phi Sig a sz k vc) :
    ∃ v ∈ Dom Sig a k, v < vc ∧ 0 < Dphi Sig a sz k v ∧ Phi Sig a sz k v = F ∧
      IsLeast {V | 2 * k ≤ V ∧ Phi Sig a sz k V = F} v := by
  have hsub : Set.Icc (2 * k) vc ⊆ Dom0 Sig a := fun V hV =>
    ⟨by linarith [hV.1], by nlinarith [hvc.2, hV.2, ha]⟩
  have hc : ContinuousOn (Phi Sig a sz k) (Set.Icc (2 * k) vc) := (phi_continuousOn hk).mono hsub
  obtain ⟨v, hv, hve⟩ := intermediate_value_Icc hvc.1.le hc
    (show F ∈ Set.Icc (Phi Sig a sz k (2 * k)) (Phi Sig a sz k vc) from
      ⟨by rw [phi_at_2k hk]; exact hF0.le, hF.le⟩)
  have hv1 : 2 * k < v := lt_of_le_of_ne hv.1 (by
    rintro rfl; rw [phi_at_2k hk] at hve; linarith)
  have hv2 : v < vc := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
  have hvD : v ∈ Dom Sig a k := ⟨hv1, by nlinarith [hvc.2, hv2, ha]⟩
  have hDv := dphi_pos_of_lt ha.le hk hs hvD hvc hD0 hv2
  exact ⟨v, hvD, hv2, hDv, hve, isLeast_of_incr ha.le hk hs hvD hDv hve hF0⟩

/-- **(4a)** `v** ≤ v*` for every `F>0`, strict for `F < F_τ`: any `V > 2k` with `Φ(V) = F`
satisfies `F/κ ≤ V`, and `F/κ < V` when `F < Φ(τ)`. -/
theorem kappa_floor_le (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {V F : ℝ} (hV : 2 * k < V) (hF : Phi Sig a sz k V = F) :
    F / (Phi Sig a sz k τ / τ) ≤ V := by
  rw [div_le_iff₀ (kappa_pos hk hs hτ), mul_comm]
  have := phi_le_kappa ha hk hs hτ hτe hV
  linarith

theorem kappa_floor_lt (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) {V F : ℝ} (hV : 2 * k < V) (hF : Phi Sig a sz k V = F)
    (hFτ : F < Phi Sig a sz k τ) : F / (Phi Sig a sz k τ / τ) < V := by
  by_cases hw : 2 * a * V < Sig
  swap
  · rw [phi_eq_zero_of_ge (not_lt.mp hw)] at hF
    rw [← hF]; simp; linarith
  have hVD : V ∈ Dom Sig a k := ⟨hV, hw⟩
  have hne : V ≠ τ := by rintro rfl; linarith
  have := phi_lt_kappa ha hk hs hτ hτe hVD hne
  rw [div_lt_iff₀ (kappa_pos hk hs hτ), mul_comm]
  linarith

/-- **(4b)** Two-point structure attaining `F/κ`: weights `1 − F/F_τ` at `0`, `F/F_τ` at `τ`
(`0 < F ≤ F_τ`): a probability vector with `Σ w_i U(V_i) = F` and `Σ w_i V_i = F/κ`. -/
theorem two_point (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k) {F : ℝ}
    (hF0 : 0 < F) (hFτ : F ≤ Phi Sig a sz k τ) :
    ∃ w V : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, 0 ≤ V i) ∧
      ∑ i, w i * Ufun Sig a sz k (V i) = F ∧
      ∑ i, w i * V i = F / (Phi Sig a sz k τ / τ) := by
  have hP := phi_pos hk hs hτ
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  refine ⟨![1 - F / Phi Sig a sz k τ, F / Phi Sig a sz k τ], ![0, τ], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simp; rw [div_le_one hP]; exact hFτ
    · simp; positivity
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i
    · simp
    · simp; exact hτ0.le
  · simp [Fin.sum_univ_two, Ufun_eq_zero (by linarith : (0 : ℝ) ≤ 2 * k), Ufun_eq_Phi hτ.1]
    field_simp
  · simp [Fin.sum_univ_two]
    field_simp

/-- **(3, D2)** Least concave majorant on `[0,∞)` (`a > 0`):
`κ V` on `[0,τ]`, `Φ` on `[τ,v_crit]`, `F_c = Φ(v_crit)` beyond. -/
def Ubar (Sig a sz k τ vc V : ℝ) : ℝ :=
  if V ≤ τ then Phi Sig a sz k τ / τ * V else if V ≤ vc then Phi Sig a sz k V else Phi Sig a sz k vc

theorem concaveOn_of_supports {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, ∃ m : ℝ, ∀ y ∈ s, f y ≤ f z + m * (y - z)) : ConcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy p q hp hq hpq => ?_⟩
  have hz := hs hx hy hp hq hpq
  simp only [smul_eq_mul] at hz ⊢
  obtain ⟨m, hm⟩ := h _ hz
  have h1 := mul_le_mul_of_nonneg_left (hm x hx) hp
  have h2 := mul_le_mul_of_nonneg_left (hm y hy) hq
  obtain rfl : q = 1 - p := by linarith
  nlinarith

section Majorant

variable {Sig a sz k : ℝ}

theorem Ubar_of_le_tau {τ vc V : ℝ} (h : V ≤ τ) :
    Ubar Sig a sz k τ vc V = Phi Sig a sz k τ / τ * V := by simp [Ubar, h]

theorem Ubar_of_mid {τ vc V : ℝ} (h1 : τ < V) (h2 : V ≤ vc) :
    Ubar Sig a sz k τ vc V = Phi Sig a sz k V := by simp [Ubar, not_le.mpr h1, h2]

theorem Ubar_of_ge {τ vc V : ℝ} (h1 : τ < V) (h2 : vc < V) :
    Ubar Sig a sz k τ vc V = Phi Sig a sz k vc := by simp [Ubar, not_le.mpr h1, not_le.mpr h2]

/-- Setting for the majorant: `a ≥ 0`, tangent point `τ`, critical point `vc` with `τ < vc`,
`Φ'(vc) = 0`. -/
theorem Ubar_le_kappa (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k) (hτvc : τ < vc) {y : ℝ} (hy : 0 ≤ y) :
    Ubar Sig a sz k τ vc y ≤ Phi Sig a sz k τ / τ * y := by
  have hκ := kappa_pos hk hs hτ
  by_cases h1 : y ≤ τ
  · rw [Ubar_of_le_tau h1]
  · rw [not_le] at h1
    by_cases h2 : y ≤ vc
    · rw [Ubar_of_mid h1 h2]
      exact phi_le_kappa ha hk hs hτ hτe (by linarith [hτ.1])
    · rw [not_le] at h2
      rw [Ubar_of_ge h1 h2]
      have := phi_le_kappa ha hk hs hτ hτe hvc.1
      nlinarith [mul_le_mul_of_nonneg_left h2.le hκ.le]

theorem Ubar_le_max (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k) (hτvc : τ < vc)
    (hD0 : Dphi Sig a sz k vc = 0) {y : ℝ} (hy : 0 ≤ y) :
    Ubar Sig a sz k τ vc y ≤ Phi Sig a sz k vc := by
  have hκ := kappa_pos hk hs hτ
  have hmax : ∀ u ∈ Dom Sig a k, Phi Sig a sz k u ≤ Phi Sig a sz k vc := fun u hu => by
    have := phi_tangent ha hk hs hvc hu; rwa [hD0, zero_mul, add_zero] at this
  by_cases h1 : y ≤ τ
  · rw [Ubar_of_le_tau h1]
    have hΦτ : Phi Sig a sz k τ = Phi Sig a sz k τ / τ * τ := by
      have := (Dom_facts (a := a) hk hτ).1; field_simp
    nlinarith [hmax τ hτ, mul_le_mul_of_nonneg_left h1 hκ.le]
  · rw [not_le] at h1
    by_cases h2 : y ≤ vc
    · rw [Ubar_of_mid h1 h2]
      exact hmax y (mem_Dom_of_between ha hτ hvc h1.le h2)
    · rw [not_le] at h2
      rw [Ubar_of_ge h1 h2]

/-- **(3, D2)** The majorant `Ū_∞` is concave on `[0,∞)`. -/
theorem Ubar_concaveOn (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k) (hτvc : τ < vc)
    (hD0 : Dphi Sig a sz k vc = 0) :
    ConcaveOn ℝ (Set.Ici 0) (Ubar Sig a sz k τ vc) := by
  have hκ := kappa_pos hk hs hτ
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  have hΦτ : Phi Sig a sz k τ = Phi Sig a sz k τ / τ * τ := by field_simp
  apply concaveOn_of_supports (convex_Ici 0)
  intro z hz
  have hz0 : 0 ≤ z := hz
  by_cases hz1 : z ≤ τ
  · refine ⟨Phi Sig a sz k τ / τ, fun y hy => ?_⟩
    rw [Ubar_of_le_tau hz1]
    have := Ubar_le_kappa ha hk hs hτ hτe hvc hτvc (show (0:ℝ) ≤ y from hy)
    linarith
  · rw [not_le] at hz1
    by_cases hz2 : z ≤ vc
    · have hzD : z ∈ Dom Sig a k := mem_Dom_of_between ha hτ hvc hz1.le hz2
      have hDz : 0 ≤ Dphi Sig a sz k z := by
        have := (dphi_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs).antitoneOn hzD hvc hz2
        linarith
      have hhz : hfun Sig a sz k z ≤ 0 := by
        have := (hfun_strictAntiOn (Sig := Sig) (sz := sz) ha hk hs).antitoneOn hτ hzD hz1.le
        linarith
      refine ⟨Dphi Sig a sz k z, fun y hy => ?_⟩
      have hy0 : 0 ≤ y := hy
      rw [Ubar_of_mid hz1 hz2]
      by_cases h1 : y ≤ τ
      · rw [Ubar_of_le_tau h1]
        have ht := phi_tangent ha hk hs hzD hτ
        unfold hfun at hhz
        have hc1 : 0 ≤ Phi Sig a sz k z - z * Dphi Sig a sz k z := by linarith
        by_cases hc : 0 ≤ Dphi Sig a sz k z - Phi Sig a sz k τ / τ
        · nlinarith [mul_nonneg hc hy0]
        · rw [not_le] at hc
          nlinarith [mul_nonneg (neg_nonneg.2 hc.le) (sub_nonneg.2 h1)]
      · rw [not_le] at h1
        by_cases h2 : y ≤ vc
        · rw [Ubar_of_mid h1 h2]
          exact phi_tangent ha hk hs hzD (mem_Dom_of_between ha hτ hvc h1.le h2)
        · rw [not_le] at h2
          rw [Ubar_of_ge h1 h2]
          have := phi_tangent ha hk hs hzD hvc
          nlinarith [mul_nonneg hDz (sub_nonneg.2 h2.le)]
    · rw [not_le] at hz2
      refine ⟨0, fun y hy => ?_⟩
      rw [Ubar_of_ge hz1 hz2]
      have := Ubar_le_max ha hk hs hτ hτe hvc hτvc hD0 (show (0:ℝ) ≤ y from hy)
      linarith

/-- The majorant dominates the frontier `U` on `[0,∞)`. -/
theorem U_le_Ubar (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k) (hτvc : τ < vc)
    (hD0 : Dphi Sig a sz k vc = 0) {V : ℝ} (hV : 0 ≤ V) :
    Ufun Sig a sz k V ≤ Ubar Sig a sz k τ vc V := by
  have hκ := kappa_pos hk hs hτ
  have hmax := fun (u : ℝ) (hu : u ∈ Dom Sig a k) => by
    have := phi_tangent ha hk hs hvc hu; rwa [hD0, zero_mul, add_zero] at this
  by_cases h1 : V ≤ τ
  · rw [Ubar_of_le_tau h1]
    exact U_le_kappa ha hk hs hτ hτe hV
  · rw [not_le] at h1
    have hV2 : 2 * k < V := by linarith [hτ.1]
    rw [Ufun_eq_Phi hV2]
    by_cases h2 : V ≤ vc
    · rw [Ubar_of_mid h1 h2]
    · rw [not_le] at h2
      rw [Ubar_of_ge h1 h2]
      by_cases hw : 2 * a * V < Sig
      · exact hmax V ⟨hV2, hw⟩
      · rw [phi_eq_zero_of_ge (not_lt.mp hw)]; exact (phi_pos hk hs hvc).le

/-- **Least concave majorant**: any concave `G ≥ U` on `[0,∞)` dominates `Ū_∞`. -/
theorem Ubar_least (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k) (hτvc : τ < vc)
    {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Set.Ici 0) G) (hGU : ∀ V, 0 ≤ V → Ufun Sig a sz k V ≤ G V)
    {V : ℝ} (hV : 0 ≤ V) : Ubar Sig a sz k τ vc V ≤ G V := by
  have hκ := kappa_pos hk hs hτ
  have hτ0 : 0 < τ := (Dom_facts (a := a) hk hτ).1
  have hΦτ : Phi Sig a sz k τ = Phi Sig a sz k τ / τ * τ := by field_simp
  by_cases h1 : V ≤ τ
  · rw [Ubar_of_le_tau h1]
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hτm : τ ∈ Set.Ici (0 : ℝ) := hτ0.le
    have := hG.2 h0 hτm (show 0 ≤ 1 - V / τ by rw [sub_nonneg, div_le_one hτ0]; exact h1)
      (show 0 ≤ V / τ by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    have e : V / τ * τ = V := by field_simp
    rw [e] at this
    have g0 : 0 ≤ G 0 := by
      have := hGU 0 (le_refl _); rwa [Ufun_eq_zero (by linarith : (0:ℝ) ≤ 2 * k)] at this
    have gτ : Phi Sig a sz k τ ≤ G τ := by
      have := hGU τ hτ0.le; rwa [Ufun_eq_Phi hτ.1] at this
    have : V / τ * Phi Sig a sz k τ ≤ V / τ * G τ := mul_le_mul_of_nonneg_left gτ (by positivity)
    have e2 : V / τ * Phi Sig a sz k τ = Phi Sig a sz k τ / τ * V := by field_simp
    nlinarith [mul_nonneg (show 0 ≤ 1 - V / τ by rw [sub_nonneg, div_le_one hτ0]; exact h1) g0]
  · rw [not_le] at h1
    have hV2 : 2 * k < V := by linarith [hτ.1]
    by_cases h2 : V ≤ vc
    · rw [Ubar_of_mid h1 h2]
      have := hGU V hV; rwa [Ufun_eq_Phi hV2] at this
    · rw [not_le] at h2
      rw [Ubar_of_ge h1 h2]
      have hGvc : Phi Sig a sz k vc ≤ G vc := by
        have := hGU vc (by linarith); rwa [Ufun_eq_Phi hvc.1] at this
      have hpos := phi_pos hk hs hvc
      by_contra hlt
      rw [not_le] at hlt
      set d := G vc - G V with hd
      have hdpos : 0 < d := by linarith
      have hGv : 0 < G vc := by linarith
      set ε := d / (2 * (G vc + d)) with hε
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
      set z := vc + (V - vc) / ε with hz
      have hz0 : 0 ≤ z := by
        have : 0 ≤ (V - vc) / ε := by apply div_nonneg <;> linarith
        linarith
      have key := hG.2 (show vc ∈ Set.Ici (0:ℝ) by show (0:ℝ) ≤ vc; linarith)
        (show z ∈ Set.Ici (0:ℝ) from hz0) (show 0 ≤ 1 - ε by linarith) hε0.le (by ring)
      have hVeq : (1 - ε) • vc + ε • z = V := by
        simp only [smul_eq_mul, hz]; field_simp; ring
      rw [hVeq] at key
      simp only [smul_eq_mul] at key
      have hGz : 0 ≤ G z := (Ufun_nonneg hk hs z).trans (hGU z hz0)
      have h3 : ε * G vc < d := by
        rw [hε]
        have : d / (2 * (G vc + d)) * G vc = d * G vc / (2 * (G vc + d)) := by ring
        rw [this, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_nonneg hε0.le hGz]

/-- Jensen form of the floor through the majorant: `F ≤ Σ w U(V_i)` implies `F ≤ Ū(V̄)`. -/
theorem floor_Ubar {ι : Type*} (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ}
    (hτ : τ ∈ Dom Sig a k) (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k)
    (hτvc : τ < vc) (hD0 : Dphi Sig a sz k vc = 0) (s : Finset ι) (w V : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hV : ∀ i ∈ s, 0 ≤ V i) {F : ℝ}
    (hF : F ≤ ∑ i ∈ s, w i * Ufun Sig a sz k (V i)) :
    F ≤ Ubar Sig a sz k τ vc (∑ i ∈ s, w i * V i) := by
  have hc := Ubar_concaveOn ha hk hs hτ hτe hvc hτvc hD0
  have := hc.le_map_sum hw hsum (fun i hi => (show (0:ℝ) ≤ V i from hV i hi))
  simp only [smul_eq_mul] at this
  refine hF.trans (le_trans ?_ this)
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (U_le_Ubar ha hk hs hτ hτe hvc hτvc hD0 (hV i hi)) (hw i hi)

end Majorant

end Floor

section SecondDeriv
variable {Sig a sz k : ℝ}

/-- Closed form of `Φ''(V)` : `−σ_z ( a x /(V √w) + a²(1−x)/√w³ + 3 √w x /(4V²) )`. -/
def D2phi (Sig a sz k V : ℝ) : ℝ :=
  -sz * (a * Real.sqrt (2 * k / V) / (V * Real.sqrt (Sig - 2 * a * V))
    + a ^ 2 * (1 - Real.sqrt (2 * k / V)) / Real.sqrt (Sig - 2 * a * V) ^ 3
    + 3 * Real.sqrt (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (4 * V ^ 2))

theorem dphi_hasDerivAt {V : ℝ} (hk : 0 < k) (hV : 0 < V) (hw : 2 * a * V < Sig) :
    HasDerivAt (Dphi Sig a sz k) (D2phi Sig a sz k V) V := by
  have hw' : 0 < Sig - 2 * a * V := by linarith
  have hx : 0 < 2 * k / V := by positivity
  have hxpos : 0 < Real.sqrt (2 * k / V) := Real.sqrt_pos.mpr hx
  have hswpos : 0 < Real.sqrt (Sig - 2 * a * V) := Real.sqrt_pos.mpr hw'
  have hx2 : Real.sqrt (2 * k / V) ^ 2 = 2 * k / V := Real.sq_sqrt hx.le
  have h1 : HasDerivAt (fun V : ℝ => Sig - 2 * a * V) (-(2 * a)) V := by
    have := ((hasDerivAt_id V).const_mul (2 * a)).const_sub Sig
    simpa using this
  have h2 := h1.sqrt hw'.ne'
  have h3 : HasDerivAt (fun V : ℝ => 2 * k / V) (-(2 * k) / V ^ 2) V := by
    have h := (hasDerivAt_const V (2 * k)).div (hasDerivAt_id' V) hV.ne'
    convert h using 1
    simp
  have h4 := h3.sqrt hx.ne'
  set x := Real.sqrt (2 * k / V) with hxdef
  set sw := Real.sqrt (Sig - 2 * a * V) with hsw
  have hk2 : 2 * k = x ^ 2 * V := by rw [hx2]; field_simp
  have hx' : HasDerivAt (fun V : ℝ => Real.sqrt (2 * k / V)) (-x / (2 * V)) V := by
    convert h4 using 1
    rw [hk2]; field_simp
  have hsw' : HasDerivAt (fun V : ℝ => Real.sqrt (Sig - 2 * a * V)) (-a / sw) V := by
    convert h2 using 1
    field_simp
  have hA := ((hx'.const_sub 1).const_mul a).div hsw' hswpos.ne'
  have hB := (hsw'.mul hx').div ((hasDerivAt_id' V).const_mul 2) (by positivity)
  have hD := ((hA.neg).add hB).const_mul sz
  have hfun : Dphi Sig a sz k = fun V => sz * (-(a * (1 - Real.sqrt (2 * k / V)) / Real.sqrt (Sig - 2 * a * V))
      + Real.sqrt (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (2 * V)) := by
    funext V; rfl
  rw [hfun]
  convert hD using 1
  unfold D2phi
  simp only [Pi.mul_apply, ← hsw, ← hxdef]
  field_simp
  ring

theorem D2phi_neg (hk : 0 < k) (hs : 0 < sz) (ha : 0 ≤ a) {V : ℝ} (hV : V ∈ Dom Sig a k) :
    D2phi Sig a sz k V < 0 := by
  obtain ⟨hV0, hw, hx, hx1, hsw⟩ := Dom_facts (a := a) hk hV
  unfold D2phi
  have h1 : 0 < 1 - Real.sqrt (2 * k / V) := by linarith
  have : 0 < a * Real.sqrt (2 * k / V) / (V * Real.sqrt (Sig - 2 * a * V))
    + a ^ 2 * (1 - Real.sqrt (2 * k / V)) / Real.sqrt (Sig - 2 * a * V) ^ 3
    + 3 * Real.sqrt (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (4 * V ^ 2) := by
    have e1 : 0 ≤ a * Real.sqrt (2 * k / V) / (V * Real.sqrt (Sig - 2 * a * V)) := by positivity
    have e2 : 0 ≤ a ^ 2 * (1 - Real.sqrt (2 * k / V)) / Real.sqrt (Sig - 2 * a * V) ^ 3 := by positivity
    have e3 : 0 < 3 * Real.sqrt (Sig - 2 * a * V) * Real.sqrt (2 * k / V) / (4 * V ^ 2) := by positivity
    linarith
  nlinarith

/-- **(1a, literal form)** `Φ'' < 0` on `(2k, V_max)`: `Φ' ` has derivative `D2phi < 0`. -/
theorem phi_deriv2_neg (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {V : ℝ} (hV : V ∈ Dom Sig a k) :
    HasDerivAt (Dphi Sig a sz k) (D2phi Sig a sz k V) V ∧ D2phi Sig a sz k V < 0 :=
  ⟨dphi_hasDerivAt hk (Dom_facts (a := a) hk hV).1 hV.2, D2phi_neg hk hs ha hV⟩

end SecondDeriv

section Closed
variable {Sig sz k : ℝ}

/-- **(2d)** unique tangent point for `a > 0`. -/
theorem exists_unique_tangent_pos {a : ℝ} (ha : 0 < a) (hk : 0 < k) (hs : 0 < sz) (hS : 4 * a * k < Sig) :
    ∃! τ : ℝ, τ ∈ Dom Sig a k ∧ τ * Dphi Sig a sz k τ = Phi Sig a sz k τ := by
  obtain ⟨vc, τ, _, _, hτ, _, hτe⟩ := exists_tangent_pos (sz := sz) ha hk hs hS
  refine ⟨τ, ⟨hτ, by unfold hfun at hτe; linarith⟩, ?_⟩
  rintro τ' ⟨h1, h2⟩
  exact tangent_unique ha.le hk hs h1 hτ (by unfold hfun; linarith) hτe

/-- **(2d)** unique tangent point for `a = 0`: `τ = 9k/2`. -/
theorem exists_unique_tangent_zero (hk : 0 < k) (hs : 0 < sz) (hS : 0 < Sig) :
    ∃! τ : ℝ, τ ∈ Dom Sig 0 k ∧ τ * Dphi Sig 0 sz k τ = Phi Sig 0 sz k τ := by
  obtain ⟨h1, h2⟩ := tangent_zero (Sig := Sig) (sz := sz) hk hs hS
  refine ⟨9 * k / 2, ⟨h1, by unfold hfun at h2; linarith⟩, ?_⟩
  rintro τ' ⟨h3, h4⟩
  exact tangent_unique le_rfl hk hs h3 h1 (by unfold hfun; linarith) h2

theorem phi_a0 (V : ℝ) : Phi Sig 0 sz k V = sz * Real.sqrt Sig * (1 - Real.sqrt (2 * k / V)) := by
  simp [Phi, cfun, mul_assoc]

/-- **Closed form, `a = 0`**, with `s = σ_z √Σ`: `τ = 9k/2`, `F_τ = Φ(τ) = s/3`, `κ = 2s/(27k)`,
`v** = F/κ = 27kF/(2s)`. -/
theorem closed_form_a0 (hk : 0 < k) (hs : 0 < sz) (hS : 0 < Sig) :
    (9 * k / 2) ∈ Dom Sig 0 k ∧ hfun Sig 0 sz k (9 * k / 2) = 0 ∧
    Phi Sig 0 sz k (9 * k / 2) = sz * Real.sqrt Sig / 3 ∧
    Phi Sig 0 sz k (9 * k / 2) / (9 * k / 2) = 2 * (sz * Real.sqrt Sig) / (27 * k) ∧
    ∀ F : ℝ, F / (Phi Sig 0 sz k (9 * k / 2) / (9 * k / 2)) = 27 * k * F / (2 * (sz * Real.sqrt Sig)) := by
  obtain ⟨h1, h2⟩ := tangent_zero (Sig := Sig) (sz := sz) hk hs hS
  have hq : 2 * k / (9 * k / 2) = (2 / 3) ^ 2 := by field_simp; ring
  have hΦ : Phi Sig 0 sz k (9 * k / 2) = sz * Real.sqrt Sig / 3 := by
    rw [phi_a0, hq, Real.sqrt_sq (by norm_num)]; ring
  have hsq : 0 < Real.sqrt Sig := Real.sqrt_pos.mpr hS
  have hκ : Phi Sig 0 sz k (9 * k / 2) / (9 * k / 2) = 2 * (sz * Real.sqrt Sig) / (27 * k) := by
    rw [hΦ]; field_simp; ring
  refine ⟨h1, h2, hΦ, hκ, fun F => ?_⟩
  rw [hκ]; field_simp

/-- **Closed form, `a = 0`, `v*`**: for `s/3 ≤ F < s`, `v*(F) = 2k/(1−F/s)²` is the least `V ≥ 2k`
with `Φ(V) = F`, lies on the increasing branch (`Φ' > 0`), and `v* ≥ τ = 9k/2`. -/
theorem closed_form_vstar_a0 (hk : 0 < k) (hs : 0 < sz) (hS : 0 < Sig) {F : ℝ}
    (hF1 : sz * Real.sqrt Sig / 3 ≤ F) (hF2 : F < sz * Real.sqrt Sig) :
    ∃ v ∈ Dom Sig 0 k, v = 2 * k / (1 - F / (sz * Real.sqrt Sig)) ^ 2 ∧ 0 < Dphi Sig 0 sz k v ∧
      Phi Sig 0 sz k v = F ∧ 9 * k / 2 ≤ v ∧
      IsLeast {V | 2 * k ≤ V ∧ Phi Sig 0 sz k V = F} v := by
  obtain ⟨h1, h2⟩ := tangent_zero (Sig := Sig) (sz := sz) hk hs hS
  have hsq : 0 < Real.sqrt Sig := Real.sqrt_pos.mpr hS
  have hs' : 0 < sz * Real.sqrt Sig := by positivity
  set s' := sz * Real.sqrt Sig with hs'def
  set x := 1 - F / s' with hx
  have hFpos : 0 < F := by linarith
  have hx0 : 0 < x := by rw [hx, sub_pos, div_lt_one hs']; exact hF2
  have hx1 : x < 1 := by rw [hx]; have : 0 < F / s' := by positivity
                         linarith
  set v := 2 * k / x ^ 2 with hv
  have hvx : Real.sqrt (2 * k / v) = x := by
    have : 2 * k / v = x ^ 2 := by rw [hv]; field_simp
    rw [this]; exact Real.sqrt_sq hx0.le
  have hvD : v ∈ Dom Sig 0 k := by
    refine ⟨?_, by simpa using hS⟩
    rw [hv, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hk (show 0 < 1 - x ^ 2 by nlinarith)]
  have hΦv : Phi Sig 0 sz k v = F := by
    rw [phi_a0, hvx, hx]; field_simp; ring
  have hDv := dphi_pos_a0 hk hs hvD
  have hτv := tau_le_of_phi_ge (sz := sz) le_rfl hk hs h1 h2 hvD (by
    rw [hΦv, show Phi Sig 0 sz k (9 * k / 2) = sz * Real.sqrt Sig / 3 from by
      rw [phi_a0, show 2 * k / (9 * k / 2) = (2 / 3) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by norm_num)]; ring]; exact hF1)
  exact ⟨v, hvD, rfl, hDv, hΦv, hτv, isLeast_of_incr le_rfl hk hs hvD hDv hΦv hFpos⟩

end Closed

section Final
variable {Sig a sz k : ℝ}

/-- At `F = F_τ` the two floors meet: `v*(F_τ) = τ` (continuity of `v**`/`v*`). -/
theorem vstar_at_Ftau (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < sz) {τ : ℝ} (hτ : τ ∈ Dom Sig a k)
    (hτe : hfun Sig a sz k τ = 0) :
    IsLeast {V | 2 * k ≤ V ∧ Phi Sig a sz k V = Phi Sig a sz k τ} τ ∧
      Phi Sig a sz k τ / (Phi Sig a sz k τ / τ) = τ := by
  have hκ := kappa_pos hk hs hτ
  have hD : 0 < Dphi Sig a sz k τ := by rw [dphi_tau hk hτ hτe]; exact hκ
  refine ⟨isLeast_of_incr ha hk hs hτ hD rfl (phi_pos hk hs hτ), ?_⟩
  have := (Dom_facts (a := a) hk hτ).1
  have hP := (phi_pos hk hs hτ).ne'
  field_simp

/-- **Theorem J(a), `a > 0`, the whole floor.** For `τ` (tangent point), `v_c` (critical point),
every `0 < F < F_c = Φ(v_c)` and every finite weighted family with `F ≤ Σ w_i U(V_i)`:
`Σ w_i V_i ≥ F/κ`, and if `F ≥ F_τ`, `Σ w_i V_i ≥ v*(F)` where `v*(F)` is the least `V ≥ 2k` with
`Φ(V) = F` (it exists, lies in `[τ, v_c)`). -/
theorem floor_full_pos {ι : Type*} (ha : 0 < a) (hk : 0 < k) (hs : 0 < sz) {τ vc : ℝ}
    (hτ : τ ∈ Dom Sig a k) (hτe : hfun Sig a sz k τ = 0) (hvc : vc ∈ Dom Sig a k)
    (hD0 : Dphi Sig a sz k vc = 0) {F : ℝ} (hF0 : 0 < F) (hF : F < Phi Sig a sz k vc)
    (s : Finset ι) (w V : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hV : ∀ i ∈ s, 0 ≤ V i) (hcons : F ≤ ∑ i ∈ s, w i * Ufun Sig a sz k (V i)) :
    F / (Phi Sig a sz k τ / τ) ≤ ∑ i ∈ s, w i * V i ∧
    (Phi Sig a sz k τ ≤ F → ∃ v ∈ Dom Sig a k, τ ≤ v ∧ v < vc ∧ Phi Sig a sz k v = F ∧
      IsLeast {V | 2 * k ≤ V ∧ Phi Sig a sz k V = F} v ∧ v ≤ ∑ i ∈ s, w i * V i) := by
  refine ⟨floor_low ha.le hk hs hτ hτe s w V hw hV hcons, fun hFτ => ?_⟩
  obtain ⟨v, hvD, hvlt, hDv, hΦv, hleast⟩ := exists_vstar_pos ha hk hs hvc hD0 hF0 hF
  have hτv := tau_le_of_phi_ge ha.le hk hs hτ hτe hvD (by rw [hΦv]; exact hFτ)
  exact ⟨v, hvD, hτv, hvlt, hΦv, hleast,
    floor_high ha.le hk hs hτ hτe hvD hτv hDv s w V hw hsum hV hΦv hcons⟩

end Final

end
end Fama.ThmJ
