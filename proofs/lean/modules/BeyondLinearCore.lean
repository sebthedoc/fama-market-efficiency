/-
Core algebraic theorems for the monograph chapter
"Beyond the linear class in Law III".

1. First-order rigidity spectrum (`μ_k ≤ n/(n+1) < 1` and no polynomial deformation).
2. One-insider error with correlated signals, `1 - 2ρ/3` in the continuous-trading limit.
3. One-shot binary auction, `a_n = s/√n` and strict profit descent.

What is assumed rather than proved is stated as an explicit hypothesis.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Real Polynomial
open scoped Topology NNReal

namespace BeyondLinear

/-! ## 1. First-order rigidity spectrum -/

section Rigidity

/-- The diagonal entry `μ_k = (n/(n+1))^(k-1) (n² - k²)/(n+1)²`.
The exponent is an integer, so the formula is also right at `k = 0`. -/
noncomputable def mu (n k : ℕ) : ℝ :=
  ((n : ℝ) / (n + 1)) ^ ((k : ℤ) - 1) * (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2)

/-- For `k ≥ 1` the exponent is the natural number `k - 1`. -/
theorem mu_eq_pow (n k : ℕ) (hk : 1 ≤ k) :
    mu n k = ((n : ℝ) / (n + 1)) ^ (k - 1) *
      (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2) := by
  unfold mu
  rw [← zpow_natCast ((n : ℝ) / (n + 1)) (k - 1), Nat.cast_sub hk, Nat.cast_one]

theorem mu_zero (n : ℕ) (hn : 1 ≤ n) : mu n 0 = (n : ℝ) / (n + 1) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mu
  rw [Nat.cast_zero, Nat.cast_zero, zero_sub, zpow_neg_one]
  field_simp
  ring

/-- `μ_k ≤ n/(n+1)` for all `n ≥ 1`, `k ≥ 0`. -/
theorem mu_le (n k : ℕ) (hn : 1 ≤ n) : mu n k ≤ (n : ℝ) / (n + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (mu_zero n hn).le
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ (n : ℝ) / (n + 1) := by positivity
  have hx1 : (n : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb : ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      mul_pos h (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rw [mu_eq_pow n k hk]
  calc ((n : ℝ) / (n + 1)) ^ (k - 1) * (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2)
      ≤ ((n : ℝ) / (n + 1)) ^ (k - 1) * ((n : ℝ) / (n + 1)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hx0 _)
    _ ≤ 1 * ((n : ℝ) / (n + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1) hx0
    _ = _ := one_mul _

theorem mu_lt_one (n k : ℕ) (hn : 1 ≤ n) : mu n k < 1 := by
  refine lt_of_le_of_lt (mu_le n k hn) ?_
  rw [div_lt_one (by positivity)]; linarith

/-- Main statement (1). -/
theorem rigidity_spectrum (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    mu n k = ((n : ℝ) / (n + 1)) ^ (k - 1) *
        (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2) ∧
      mu n k ≤ (n : ℝ) / (n + 1) ∧ (n : ℝ) / (n + 1) < 1 := by
  refine ⟨mu_eq_pow n k hk, mu_le n k hn, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

/-- The algebra that produces `μ_k`: with `β = 1/√n`, `λ = √n/(n+1)` and `c_k`
the leading coefficient of the price response `ψ`, the leading coefficient of
`M g` equals `μ_k`. -/
theorem mu_from_price_response (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let β : ℝ := 1 / √n
    let lam : ℝ := √n / (n + 1)
    let c : ℝ := n / ((n : ℝ) + 1) ^ 2 * k * lam ^ (k - 1)
      - (n : ℝ) ^ 2 * β / (n + 1) * lam ^ k
    c = lam ^ (k - 1) * (n * ((k : ℝ) - n) / ((n : ℝ) + 1) ^ 2) ∧
      -(c * ((n * β) ^ k + k * β * (n * β) ^ (k - 1))) / (((n : ℝ) + 1) * lam) = mu n k := by
  intro β lam c
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 h
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt h.le
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hnβ : (n : ℝ) * β = √n := by
    simp only [β]; rw [mul_one_div, div_eq_iff hs.ne', ← sq, hs2]
  have hc : c = lam ^ (j + 1 - 1) *
      (n * (((j + 1 : ℕ) : ℝ) - n) / ((n : ℝ) + 1) ^ 2) := by
    have h1 : (n : ℝ) ^ 2 * β / (n + 1) * lam = (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      simp only [β, lam]; field_simp
    simp only [c, Nat.add_sub_cancel, pow_succ]
    linear_combination (-(lam ^ j)) * h1
  refine ⟨hc, ?_⟩
  have hprod : lam * √n = (n : ℝ) / (n + 1) := by
    simp only [lam]; rw [div_mul_eq_mul_div, ← sq, hs2]
  rw [mu_eq_pow n (j + 1) hk, hc, hnβ, ← hprod]
  simp only [Nat.add_sub_cancel]
  rw [mul_pow, pow_succ (√(n : ℝ)) j]
  simp only [β, lam]
  generalize (√(n : ℝ) / (n + 1)) ^ j = P
  generalize √(n : ℝ) ^ j = Q
  field_simp
  push_cast
  rw [hs2]
  ring

/-- Rigidity: an operator on polynomials that does not raise the degree and
multiplies the leading coefficient of degree `k` by `μ_k` has no nonzero fixed
point. That the linearized equilibrium operator of the auction has these two
properties (Stein's identity and Gaussian averaging) is a hypothesis here. -/
theorem rigidity_no_deformation (n : ℕ) (hn : 1 ≤ n) (M : ℝ[X] → ℝ[X])
    (hlead : ∀ g : ℝ[X], (M g).coeff g.natDegree = mu n g.natDegree * g.leadingCoeff)
    (g : ℝ[X]) (hfix : g - M g = 0) : g = 0 := by
  have h := hlead g
  rw [← sub_eq_zero.1 hfix, coeff_natDegree] at h
  have h' : (1 - mu n g.natDegree) * g.leadingCoeff = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd h1 (sub_pos.2 (mu_lt_one n _ hn)).ne'
  · exact leadingCoeff_eq_zero.1 h1

end Rigidity

/-! ## 2. One-insider error with correlated signals -/

section Correlated

/-- The error `V̄/Σ₀` of one insider in the continuous-trading limit. -/
noncomputable def err (ρ : ℝ) : ℝ := 1 - 2 * ρ / 3

theorem err_strictAnti : StrictAnti err := fun a b h => by
  unfold err; linarith

theorem err_strictAntiOn : StrictAntiOn err (Set.Icc 0 1) :=
  err_strictAnti.strictAntiOn _

theorem err_one : err 1 = 1 / 3 := by norm_num [err]

theorem one_third_lt_err {ρ : ℝ} (h : ρ < 1) : 1 / 3 < err ρ := by
  unfold err; linarith

/-- Main statement (2). -/
theorem correlated_one_insider :
    StrictAntiOn err (Set.Icc 0 1) ∧ err 1 = 1 / 3 ∧ ∀ ρ < 1, 1 / 3 < err ρ :=
  ⟨err_strictAntiOn, err_one, fun _ h => one_third_lt_err h⟩

/-! ### Where `1 - 2ρ/3` comes from

With one insider, `r` is the root in `(1/2, 1)` of `2r - 1 = q r^(3/2)`
(stationary root equation with `n = 1`), `f₁(q) = (1-q)/(1-qr)`, and
`V̄/Σ₀ = (1-ρ) + ρ f₁(q)`. We write `a = √r`. -/

/-- The root exists for every `q ∈ (0,1)`. -/
theorem root_exists {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, 2 * r - 1 = q * (√r) ^ 3 := by
  set f : ℝ → ℝ := fun r => 2 * r - 1 - q * (√r) ^ 3 with hf
  have hc : ContinuousOn f (Set.Icc (1 / 2) 1) := by
    apply Continuous.continuousOn; fun_prop
  have h1 : f (1 / 2) < 0 := by
    have : 0 < q * (√(1 / 2)) ^ 3 :=
      mul_pos hq0 (pow_pos (Real.sqrt_pos.2 (by norm_num)) 3)
    simp only [hf]; linarith
  have h2 : 0 < f 1 := by simp only [hf, Real.sqrt_one]; linarith
  obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hc ⟨h1, h2⟩
  refine ⟨r, hr, ?_⟩
  simp only [hf] at h0; linarith

/-- The root in `(1/2, 1)` is unique. -/
theorem root_unique {q r r' : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hr' : r' ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (h : 2 * r - 1 = q * (√r) ^ 3) (h' : 2 * r' - 1 = q * (√r') ^ 3) : r = r' := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hr0' : 0 ≤ r' := by linarith [hr'.1]
  set a := √r with ha
  set b := √r' with hb
  have e1 : r = a ^ 2 := (Real.sq_sqrt hr0).symm
  have e2 : r' = b ^ 2 := (Real.sq_sqrt hr0').symm
  have a0 : 0 < a := Real.sqrt_pos.2 (by linarith [hr.1])
  have b0 : 0 < b := Real.sqrt_pos.2 (by linarith [hr'.1])
  have a1 : a ^ 2 < 1 := e1 ▸ hr.2
  have b1 : b ^ 2 < 1 := e2 ▸ hr'.2
  rw [e1] at h; rw [e2] at h'
  have key : (a - b) * (2 * a ^ 2 * b ^ 2 - a ^ 2 - a * b - b ^ 2) = 0 := by
    linear_combination a ^ 3 * h' - b ^ 3 * h
  have neg : 2 * a ^ 2 * b ^ 2 - a ^ 2 - a * b - b ^ 2 < 0 := by
    nlinarith [mul_pos a0 b0, mul_nonneg (sq_nonneg a) (sub_nonneg.2 b1.le),
      mul_nonneg (sq_nonneg b) (sub_nonneg.2 a1.le)]
  rcases mul_eq_zero.1 key with hz | hz
  · rw [e1, e2, sub_eq_zero.1 hz]
  · exact absurd hz neg.ne

/-- On the root, `f₁` is an explicit function of `a = √r`, and `q ≤ a`. -/
theorem monopoly_identity {q r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (h : 2 * r - 1 = q * (√r) ^ 3) :
    (1 - q) / (1 - q * r) = (1 + √r - (√r) ^ 2) / ((√r) ^ 2 * (1 + 2 * √r)) ∧ q ≤ √r := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  set a := √r with ha
  have e : r = a ^ 2 := (Real.sq_sqrt hr0).symm
  have a0 : 0 < a := Real.sqrt_pos.2 (by linarith [hr.1])
  have a1 : a < 1 := by
    rw [ha, Real.sqrt_lt' one_pos, one_pow]; exact hr.2
  rw [e] at h ⊢
  have hq : q = (2 * a ^ 2 - 1) / a ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 a0.ne'), h]
  have n1 : 1 - q = (1 - a) * (1 + a - a ^ 2) / a ^ 3 := by
    rw [hq]; field_simp; ring
  have n2 : 1 - q * a ^ 2 = (1 - a) * (1 + 2 * a) / a := by
    rw [hq]; field_simp; ring
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) - a ≠ 0 := (sub_pos.2 a1).ne'
    have h2 : (1 : ℝ) + 2 * a ≠ 0 := by positivity
    rw [n1, n2]; field_simp
  · have : 1 - a ≤ 1 - q := by
      rw [n1, le_div_iff₀ (pow_pos a0 3)]
      apply mul_le_mul_of_nonneg_left _ (sub_pos.2 a1).le
      have : a ^ 3 ≤ 1 := pow_le_one₀ a0.le a1.le
      nlinarith [mul_nonneg a0.le (sub_nonneg.2 a1.le)]
    linarith

/-- Trading becomes continuous (`q → 1⁻`): the one-insider error
`(1-ρ) + ρ f₁(q)` tends to `1 - 2ρ/3`, for any selection `r` of the root. -/
theorem one_insider_limit (ρ : ℝ) (r : ℝ → ℝ)
    (hr : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      r q ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ 2 * r q - 1 = q * (√(r q)) ^ 3) :
    Tendsto (fun q => (1 - ρ) + ρ * ((1 - q) / (1 - q * r q))) (𝓝[<] 1) (𝓝 (err ρ)) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  have ha : Tendsto (fun q => √(r q)) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun q : ℝ => q)
      (h := fun _ => (1 : ℝ)) (tendsto_id.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hmem] with q hq
      exact (monopoly_identity (hr q hq).1 (hr q hq).2).2
    · filter_upwards [hmem] with q hq
      exact Real.sqrt_le_one.2 (hr q hq).1.2.le
  have hnum : Continuous (fun a : ℝ => 1 + a - a ^ 2) :=
    (continuous_const.add continuous_id).sub (continuous_id.pow 2)
  have hden : Continuous (fun a : ℝ => a ^ 2 * (1 + 2 * a)) :=
    (continuous_id.pow 2).mul (continuous_const.add (continuous_const.mul continuous_id))
  have h0 : (1 : ℝ) ^ 2 * (1 + 2 * 1) ≠ 0 := by norm_num
  have hF : ContinuousAt (fun a : ℝ => (1 + a - a ^ 2) / (a ^ 2 * (1 + 2 * a))) 1 :=
    hnum.continuousAt.div hden.continuousAt h0
  have hf : Tendsto (fun q => (1 - q) / (1 - q * r q)) (𝓝[<] 1) (𝓝 (1 / 3)) := by
    have := hF.tendsto.comp ha
    rw [show (1 + (1 : ℝ) - 1 ^ 2) / (1 ^ 2 * (1 + 2 * 1)) = 1 / 3 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [hmem] with q hq
    exact (monopoly_identity (hr q hq).1 (hr q hq).2).1.symm
  have := (hf.const_mul ρ).const_add (1 - ρ)
  rwa [show (1 - ρ) + ρ * (1 / 3) = err ρ by unfold err; ring] at this

end Correlated

/-! ## 3. One-shot binary auction

`v = ±1`, noise `u ~ N(0, s²)`, `n` insiders trading `±a`. The price is
`tanh(n a y / s²)`. -/

section Binary

theorem continuous_tanh' : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  have hc := (Real.cosh_pos x).ne'
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  rw [h]
  refine hd.congr_deriv ?_
  dsimp only
  field_simp

theorem abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le

theorem integrable_tanh_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (k : ℕ) : Integrable (fun x => Real.tanh (f x) ^ k) μ := by
  refine Integrable.of_bound ((continuous_tanh'.comp hf).pow k).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_tanh_le _)

theorem integrable_tanh {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun x => Real.tanh (f x)) μ :=
  (integrable_tanh_pow hf 1).congr (ae_of_all _ fun _ => pow_one _)

/-- For `ℓ ~ N(t,t)`: `E tanh ℓ = E tanh² ℓ`. -/
theorem integral_tanh_eq_sq (t : ℝ≥0) (ht : t ≠ 0) :
    ∫ l, Real.tanh l ∂gaussianReal t t = ∫ l, Real.tanh l ^ 2 ∂gaussianReal t t := by
  have i1 : Integrable (fun l => Real.tanh l) (gaussianReal (t : ℝ) t) :=
    integrable_tanh continuous_id
  have i2 : Integrable (fun l => Real.tanh l ^ 2) (gaussianReal (t : ℝ) t) :=
    integrable_tanh_pow continuous_id 2
  rw [← sub_eq_zero, ← integral_sub i1 i2, integral_gaussianReal_eq_integral_smul ht]
  set h : ℝ → ℝ := fun l => gaussianPDFReal t t l • (Real.tanh l - Real.tanh l ^ 2) with hh
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have odd : ∀ l, h (-l) = -h l := by
    intro l
    have hp : gaussianPDFReal t t (-l) = gaussianPDFReal t t l * Real.exp (-(2 * l)) := by
      simp only [gaussianPDFReal]
      rw [mul_assoc (√(2 * π * (t : ℝ)))⁻¹, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have he : Real.exp (-(2 * l)) = Real.exp (-l) / Real.exp l := by
      rw [← Real.exp_sub]; congr 1; ring
    have key : Real.exp (-(2 * l)) * (-Real.tanh l - Real.tanh l ^ 2)
        = -(Real.tanh l - Real.tanh l ^ 2) := by
      have hE : Real.exp l ≠ 0 := (Real.exp_pos l).ne'
      have hS : Real.exp l + Real.exp (-l) ≠ 0 :=
        (add_pos (Real.exp_pos l) (Real.exp_pos (-l))).ne'
      rw [he, Real.tanh_eq]
      field_simp
      ring
    simp only [hh, smul_eq_mul, Real.tanh_neg, neg_sq, hp]
    linear_combination gaussianPDFReal t t l * key
  have e := integral_neg_eq_self h volume
  simp only [odd, integral_neg] at e
  linarith

/-- `mmse(t) = 1 - E tanh(t + √t Z)`, `Z ~ N(0,1)`. -/
noncomputable def mmse (t : ℝ) : ℝ := 1 - ∫ z, Real.tanh (t + √t * z) ∂gaussianReal 0 1

theorem mmse_pos (t : ℝ) : 0 < mmse t := by
  have i : Integrable (fun z => Real.tanh (t + √t * z)) (gaussianReal 0 1) :=
    integrable_tanh (by fun_prop)
  have e : mmse t = ∫ z, (1 - Real.tanh (t + √t * z)) ∂gaussianReal 0 1 := by
    rw [integral_sub (integrable_const _) i]; simp [mmse]
  rw [e]
  have pos : ∀ z, 0 < 1 - Real.tanh (t + √t * z) :=
    fun z => sub_pos.2 (Real.tanh_lt_one _)
  rw [integral_pos_iff_support_of_nonneg (fun z => (pos z).le)
    ((integrable_const _).sub i)]
  have : Function.support (fun z => 1 - Real.tanh (t + √t * z)) = Set.univ :=
    Set.eq_univ_of_forall fun z => (pos z).ne'
  rw [this]; simp

theorem mmse_eq_integral (t : ℝ≥0) :
    mmse t = 1 - ∫ l, Real.tanh l ∂gaussianReal t t := by
  have hmap : (gaussianReal 0 1).map (fun z => (t : ℝ) + √t * z) = gaussianReal t t := by
    have h1 : (fun z => (t : ℝ) + √t * z) = (fun y => (t : ℝ) + y) ∘ (fun z => √t * z) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; push_cast; rw [Real.sq_sqrt t.coe_nonneg, mul_one]
  unfold mmse
  rw [← hmap, integral_map (by fun_prop) continuous_tanh'.aestronglyMeasurable]

/-- Expected margin `G(x) = E[1 - tanh(n a (x + (n-1)a + u)/s²)]` of an insider of
type `+1` who orders `x` while the `n-1` rivals order `a`. His profit is `x G(x)`. -/
noncomputable def G (n : ℕ) (s a x : ℝ) : ℝ :=
  ∫ u, (1 - Real.tanh (n * a / s ^ 2 * (x + (n - 1) * a + u)))
    ∂gaussianReal 0 (Real.toNNReal (s ^ 2))

/-- Signal-to-noise ratio `t = n² a² / s²`. -/
noncomputable def snr (n : ℕ) (s a : ℝ) : ℝ≥0 := Real.toNNReal ((n : ℝ) ^ 2 * a ^ 2 / s ^ 2)

theorem coe_snr (n : ℕ) (s a : ℝ) : (snr n s a : ℝ) = (n : ℝ) ^ 2 * a ^ 2 / s ^ 2 :=
  Real.coe_toNNReal _ (by positivity)

/-- On the equilibrium path the argument of `tanh` has the law `N(t,t)`. -/
theorem map_arg (n : ℕ) (s a : ℝ) (hs : s ≠ 0) :
    (gaussianReal 0 (Real.toNNReal (s ^ 2))).map
        (fun u => n * a / s ^ 2 * (a + (n - 1) * a + u))
      = gaussianReal (snr n s a) (snr n s a) := by
  have h1 : (fun u => n * a / s ^ 2 * (a + (n - 1) * a + u))
      = (fun y => n * a / s ^ 2 * y) ∘ (fun u => (a + (n - 1) * a) + u) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_add, gaussianReal_map_const_mul]
  congr 1
  · rw [coe_snr]; ring
  · ext
    push_cast
    rw [coe_snr, Real.coe_toNNReal _ (sq_nonneg s)]
    field_simp

theorem G_on_path (n : ℕ) (s a : ℝ) (hs : s ≠ 0) :
    G n s a a = 1 - ∫ l, Real.tanh l ∂gaussianReal (snr n s a) (snr n s a) := by
  have i : Integrable (fun u => Real.tanh (n * a / s ^ 2 * (a + (n - 1) * a + u)))
      (gaussianReal 0 (Real.toNNReal (s ^ 2))) :=
    integrable_tanh (by fun_prop)
  unfold G
  rw [integral_sub (integrable_const _) i, ← map_arg n s a hs,
    integral_map (by fun_prop) continuous_tanh'.aestronglyMeasurable]
  simp

/-- Differentiation of `G` under the integral sign. -/
theorem hasDerivAt_G (n : ℕ) (s a x : ℝ) :
    HasDerivAt (G n s a)
      (∫ u, -(n * a / s ^ 2) *
          (1 - Real.tanh (n * a / s ^ 2 * (x + (n - 1) * a + u)) ^ 2)
        ∂gaussianReal 0 (Real.toNNReal (s ^ 2))) x := by
  set c : ℝ := n * a / s ^ 2 with hc
  set μ := gaussianReal 0 (Real.toNNReal (s ^ 2))
  have cont : ∀ y, Continuous fun u => Real.tanh (c * (y + (n - 1) * a + u)) :=
    fun y => continuous_tanh'.comp (by fun_prop)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := x) (s := Set.univ) (bound := fun _ => |c|)
    (F := fun y u => 1 - Real.tanh (c * (y + (n - 1) * a + u)))
    (F' := fun y u => -c * (1 - Real.tanh (c * (y + (n - 1) * a + u)) ^ 2))
    univ_mem
    (Eventually.of_forall fun y => (continuous_const.sub (cont y)).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).sub
      (integrable_tanh (μ := μ) (f := fun u => c * (x + (n - 1) * a + u)) (by fun_prop)))
    (continuous_const.mul (continuous_const.sub ((cont x).pow 2))).aestronglyMeasurable
    (ae_of_all _ fun u y _ => by
      have h1 : Real.tanh (c * (y + (n - 1) * a + u)) ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).2 (abs_tanh_le _)
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith
      · linarith [sq_nonneg (Real.tanh (c * (y + (n - 1) * a + u)))])
    (integrable_const _)
    (ae_of_all _ fun u y _ => by
      have inner : HasDerivAt (fun z => c * (z + (n - 1) * a + u)) c y := by
        simpa using (((hasDerivAt_id y).add_const ((n - 1) * a)).add_const u).const_mul c
      have outer : HasDerivAt (fun z => Real.tanh (c * (z + (n - 1) * a + u)))
          ((1 - Real.tanh (c * (y + (n - 1) * a + u)) ^ 2) * c) y :=
        HasDerivAt.comp (h₂ := Real.tanh) (h := fun z => c * (z + (n - 1) * a + u)) y
          (hasDerivAt_tanh' _) inner
      exact (outer.const_sub 1).congr_deriv (by ring))
  exact key.2

/-- First-order condition of the profit `x G(x)` at the symmetric order `x = a`:
`(1 - E tanh ℓ)(1 - n a²/s²)`. -/
theorem foc_on_path (n : ℕ) (hn : 1 ≤ n) (s a : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) :
    HasDerivAt (fun x => x * G n s a x)
      (mmse (snr n s a) * (1 - n * a ^ 2 / s ^ 2)) a := by
  have hnR : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have ht : snr n s a ≠ 0 := by
    intro h
    have : (snr n s a : ℝ) = 0 := by simp [h]
    rw [coe_snr] at this
    simp [hnR, hs, ha] at this
  have i2 : Integrable (fun u => Real.tanh (n * a / s ^ 2 * (a + (n - 1) * a + u)) ^ 2)
      (gaussianReal 0 (Real.toNNReal (s ^ 2))) :=
    integrable_tanh_pow (by fun_prop) 2
  have hder : (∫ u, -(n * a / s ^ 2) *
          (1 - Real.tanh (n * a / s ^ 2 * (a + (n - 1) * a + u)) ^ 2)
        ∂gaussianReal 0 (Real.toNNReal (s ^ 2)))
      = -(n * a / s ^ 2) * mmse (snr n s a) := by
    rw [integral_const_mul, integral_sub (integrable_const _) i2, mmse_eq_integral,
      integral_tanh_eq_sq _ ht, ← map_arg n s a hs]
    have hm := integral_map (μ := gaussianReal 0 (Real.toNNReal (s ^ 2)))
      (φ := fun u => n * a / s ^ 2 * (a + (n - 1) * a + u))
      (f := fun l => Real.tanh l ^ 2) (Measurable.aemeasurable (by fun_prop))
      (continuous_tanh'.pow 2).aestronglyMeasurable
    rw [hm]
    simp
  have hG : G n s a a = mmse (snr n s a) := by rw [G_on_path n s a hs, mmse_eq_integral]
  have h := (hasDerivAt_id a).mul (hasDerivAt_G n s a a)
  rw [hder, hG] at h
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- The equilibrium intensity. -/
noncomputable def aStar (n : ℕ) (s : ℝ) : ℝ := s / √n

/-- Among `a > 0` the symmetric first-order condition holds exactly at `a = s/√n`. -/
theorem symmetric_equilibrium (n : ℕ) (hn : 1 ≤ n) (s a : ℝ) (hs : 0 < s) (ha : 0 < a) :
    deriv (fun x => x * G n s a x) a = 0 ↔ a = aStar n s := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < √n := Real.sqrt_pos.2 hnR
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
  have hstar : (aStar n s) ^ 2 = s ^ 2 / n := by rw [aStar, div_pow, hr2]
  have hstar0 : 0 ≤ aStar n s := by unfold aStar; positivity
  rw [(foc_on_path n hn s a hs.ne' ha.ne').deriv, mul_eq_zero,
    or_iff_right (mmse_pos _).ne', sub_eq_zero, eq_comm,
    div_eq_one_iff_eq (pow_ne_zero 2 hs.ne'), ← sq_eq_sq₀ ha.le hstar0, hstar,
    eq_div_iff hnR.ne', mul_comm]

theorem snr_aStar (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : s ≠ 0) :
    (snr n s (aStar n s) : ℝ) = n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [coe_snr, aStar, div_pow, Real.sq_sqrt hnR.le]
  field_simp

/-- Equilibrium profit per insider. -/
noncomputable def profit (s : ℝ) (m : ℝ → ℝ) (n : ℕ) : ℝ := s / √n * m n

/-- The profit `a G(a)` at the equilibrium order is `(s/√n) mmse(n)`. -/
theorem profit_eq (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : s ≠ 0) :
    aStar n s * G n s (aStar n s) (aStar n s) = profit s mmse n := by
  rw [G_on_path n s _ hs, ← mmse_eq_integral, snr_aStar n hn s hs]
  rfl

/-- Profit descends strictly for any positive, strictly decreasing `m`. -/
theorem profit_strict_descent (s : ℝ) (hs : 0 < s) (m : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpos : 0 ≤ m (n + 1 : ℕ)) (hdec : m (n + 1 : ℕ) < m n) :
    profit s m (n + 1) < profit s m n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < √n := Real.sqrt_pos.2 hnR
  have hle : s / √((n + 1 : ℕ) : ℝ) ≤ s / √n :=
    div_le_div_of_nonneg_left hs.le hr (Real.sqrt_le_sqrt (by push_cast; linarith))
  unfold profit
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hpos)
    (mul_lt_mul_of_pos_left hdec (div_pos hs hr))

/-- Main statement (3). Strict monotonicity of `mmse` (the I-MMSE relation) is
assumed; positivity, the first-order condition and the profit formula are proved. -/
theorem binary_one_shot (s : ℝ) (hs : 0 < s) (hmmse : StrictAntiOn mmse (Set.Ici 1))
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ a, 0 < a → (deriv (fun x => x * G n s a x) a = 0 ↔ a = s / √n)) ∧
      aStar n s * G n s (aStar n s) (aStar n s) = profit s mmse n ∧
      profit s mmse (n + 1) < profit s mmse n := by
  refine ⟨fun a ha => symmetric_equilibrium n hn s a hs ha, profit_eq n hn s hs.ne',
    profit_strict_descent s hs mmse n hn (mmse_pos _).le ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact hmmse h1 (h1.trans h2.le) h2

end Binary

end BeyondLinear

#print axioms BeyondLinear.rigidity_spectrum
#print axioms BeyondLinear.mu_from_price_response
#print axioms BeyondLinear.rigidity_no_deformation
#print axioms BeyondLinear.correlated_one_insider
#print axioms BeyondLinear.root_exists
#print axioms BeyondLinear.root_unique
#print axioms BeyondLinear.one_insider_limit
#print axioms BeyondLinear.binary_one_shot
