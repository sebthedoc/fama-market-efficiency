import Mathlib

set_option autoImplicit false

namespace InvisibleRentCore

/-!
# Invisible Rent Instability Core (`D01-D03`)

Standalone Lean 4 formalization of:
1. Stationary payoff `c(V)` and `J_T(V)`, optimal committed capacity `Tstar(V)`,
   optimal value `Phi(V)`, and AM-GM optimality.
2. Exact envelope derivative on the lower branch (`J_{Tstar(v)}'(v) = Phi'(v)`),
   closed form of `Phi'(V)`, positivity on the lower branch `2 a^2 V^3 < Sig^2 k`,
   and strict local improvement (invisible rent instability).
3. Witness 5 (`Sig = 1, a = 3/10, σz = 1, k = 1/20, f = 1/5`) exact rational
   brackets and lower-vs-upper comparison without floating point.
4. `D02` stability identity, quadratic deficit algebra (Cauchy-Schwarz and
   Pythagorean closeness), and global strong concavity bound for `F_red''`.
-/

section StationaryPayoff

/-- Stationary payoff `c(V) = σz * √(Sig - 2 * a * V)`. -/
noncomputable def c (Sig a σz V : ℝ) : ℝ :=
  σz * Real.sqrt (Sig - 2 * a * V)

/-- Committed-capacity objective `J_T(V) = c(V) - c(V)^2 / (2 * T * V) - k * T`. -/
noncomputable def J (Sig a σz k T V : ℝ) : ℝ :=
  c Sig a σz V - c Sig a σz V ^ 2 / (2 * T * V) - k * T

/-- Optimal committed capacity `Tstar(V) = c(V) / √(2 * k * V)`. -/
noncomputable def Tstar (Sig a σz k V : ℝ) : ℝ :=
  c Sig a σz V / Real.sqrt (2 * k * V)

/-- Envelope value `Phi(V) = c(V) * (1 - √(2 * k / V))`. -/
noncomputable def Phi (Sig a σz k V : ℝ) : ℝ :=
  c Sig a σz V * (1 - Real.sqrt (2 * k / V))

lemma c_pos {Sig a σz V : ℝ} (hσ : 0 < σz) (hSig : 0 < Sig - 2 * a * V) :
    0 < c Sig a σz V := by
  unfold c
  exact mul_pos hσ (Real.sqrt_pos.mpr hSig)

lemma c_sq {Sig a σz V : ℝ} (hSig : 0 ≤ Sig - 2 * a * V) :
    c Sig a σz V ^ 2 = σz ^ 2 * (Sig - 2 * a * V) := by
  unfold c
  rw [mul_pow, Real.sq_sqrt hSig]

lemma Tstar_pos {Sig a σz k V : ℝ} (hk : 0 < k) (hV : 0 < V) (hc : 0 < c Sig a σz V) :
    0 < Tstar Sig a σz k V := by
  unfold Tstar
  exact div_pos hc (Real.sqrt_pos.mpr (by positivity))

/-- Exact square gap between the envelope `Phi(V)` and `J_T(V)`. -/
theorem Phi_sub_J_eq_sq {Sig a σz k T V : ℝ}
    (hk : 0 < k) (hV : 0 < V) (hT : 0 < T) (_hc : 0 < c Sig a σz V) :
    Phi Sig a σz k V - J Sig a σz k T V =
      (c Sig a σz V / Real.sqrt (2 * T * V) - Real.sqrt (k * T)) ^ 2 := by
  unfold Phi J
  have h2TV_pos : 0 < 2 * T * V := by positivity
  have hkT_pos : 0 < k * T := by positivity
  have hsq1 : Real.sqrt (2 * T * V) ^ 2 = 2 * T * V := Real.sq_sqrt h2TV_pos.le
  have hsq2 : Real.sqrt (k * T) ^ 2 = k * T := Real.sq_sqrt hkT_pos.le
  have hprod : Real.sqrt (2 * T * V) * Real.sqrt (k * T) =
      T * Real.sqrt (2 * k * V) := by
    rw [← Real.sqrt_mul h2TV_pos.le]
    have : 2 * T * V * (k * T) = T ^ 2 * (2 * k * V) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
  have hratio : Real.sqrt (2 * k * V) / V = Real.sqrt (2 * k / V) := by
    have : 2 * k * V / V ^ 2 = 2 * k / V := by field_simp
    rw [← this, Real.sqrt_div (by positivity : 0 ≤ 2 * k * V), Real.sqrt_sq hV.le]
  have hcross : 2 * (c Sig a σz V / Real.sqrt (2 * T * V)) * Real.sqrt (k * T) =
      c Sig a σz V * Real.sqrt (2 * k / V) := by
    have hsqrt_ne : Real.sqrt (2 * T * V) ≠ 0 := (Real.sqrt_pos.mpr h2TV_pos).ne'
    have hmul_eq : 2 * (c Sig a σz V / Real.sqrt (2 * T * V)) * Real.sqrt (k * T) =
        c Sig a σz V * (2 * Real.sqrt (k * T) / Real.sqrt (2 * T * V)) := by ring
    rw [hmul_eq]
    congr 1
    rw [div_eq_iff hsqrt_ne]
    rw [show Real.sqrt (2 * k / V) * Real.sqrt (2 * T * V) =
          Real.sqrt (2 * k / V * (2 * T * V)) by rw [← Real.sqrt_mul (by positivity)]]
    rw [show 2 * k / V * (2 * T * V) = 4 * (k * T) by field_simp; ring]
    rw [show (4 : ℝ) * (k * T) = 2 ^ 2 * (k * T) by ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    c Sig a σz V * (1 - Real.sqrt (2 * k / V)) -
        (c Sig a σz V - c Sig a σz V ^ 2 / (2 * T * V) - k * T)
      = c Sig a σz V ^ 2 / (2 * T * V) -
          c Sig a σz V * Real.sqrt (2 * k / V) + k * T := by ring
    _ = (c Sig a σz V / Real.sqrt (2 * T * V)) ^ 2 -
          2 * (c Sig a σz V / Real.sqrt (2 * T * V)) * Real.sqrt (k * T) +
          Real.sqrt (k * T) ^ 2 := by
        rw [div_pow, hsq1, hsq2, hcross]
    _ = (c Sig a σz V / Real.sqrt (2 * T * V) - Real.sqrt (k * T)) ^ 2 := by ring

/-- AM-GM upper bound: `J_T(V) ≤ Phi(V)` for all `T > 0`. -/
theorem J_le_Phi {Sig a σz k T V : ℝ}
    (hk : 0 < k) (hV : 0 < V) (hT : 0 < T) (hc : 0 < c Sig a σz V) :
    J Sig a σz k T V ≤ Phi Sig a σz k V := by
  have h := Phi_sub_J_eq_sq hk hV hT hc
  linarith [sq_nonneg (c Sig a σz V / Real.sqrt (2 * T * V) - Real.sqrt (k * T))]

/-- AM-GM attainment: `J_{Tstar(V)}(V) = Phi(V)`. -/
theorem J_Tstar_eq_Phi {Sig a σz k V : ℝ}
    (hk : 0 < k) (hV : 0 < V) (hc : 0 < c Sig a σz V) :
    J Sig a σz k (Tstar Sig a σz k V) V = Phi Sig a σz k V := by
  have hT : 0 < Tstar Sig a σz k V := Tstar_pos hk hV hc
  have hgap := Phi_sub_J_eq_sq hk hV hT hc
  suffices hzero : c Sig a σz V / Real.sqrt (2 * Tstar Sig a σz k V * V) =
      Real.sqrt (k * Tstar Sig a σz k V) by
    rw [hzero, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hgap
    linarith
  have h1 : 0 < Real.sqrt (2 * Tstar Sig a σz k V * V) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_iff h1.ne']
  rw [← Real.sqrt_mul (by positivity : 0 ≤ k * Tstar Sig a σz k V)]
  have hprod : k * Tstar Sig a σz k V * (2 * Tstar Sig a σz k V * V) =
      2 * k * V * Tstar Sig a σz k V ^ 2 := by ring
  rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ 2 * k * V), Real.sqrt_sq hT.le]
  unfold Tstar
  have h2kV : Real.sqrt (2 * k * V) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * k * V)).ne'
  field_simp [h2kV]

/-- Exact equality characterization: `J_T(V) = Phi(V)` if and only if `T = Tstar(V)`. -/
theorem J_eq_Phi_iff {Sig a σz k T V : ℝ}
    (hk : 0 < k) (hV : 0 < V) (hT : 0 < T) (hc : 0 < c Sig a σz V) :
    J Sig a σz k T V = Phi Sig a σz k V ↔ T = Tstar Sig a σz k V := by
  constructor
  · intro heq
    have hgap := Phi_sub_J_eq_sq hk hV hT hc
    rw [heq, sub_self] at hgap
    have hsq0 : c Sig a σz V / Real.sqrt (2 * T * V) = Real.sqrt (k * T) := by
      have : (c Sig a σz V / Real.sqrt (2 * T * V) - Real.sqrt (k * T)) = 0 :=
        sq_eq_zero_iff.mp hgap.symm
      linarith
    have h1 : 0 < Real.sqrt (2 * T * V) := Real.sqrt_pos.mpr (by positivity)
    rw [div_eq_iff h1.ne', ← Real.sqrt_mul (by positivity : 0 ≤ k * T)] at hsq0
    have hprod : k * T * (2 * T * V) = 2 * k * V * T ^ 2 := by ring
    rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ 2 * k * V), Real.sqrt_sq hT.le] at hsq0
    unfold Tstar
    have h2kV : Real.sqrt (2 * k * V) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * k * V)).ne'
    rw [eq_div_iff h2kV]
    linarith
  · intro hTeq
    rw [hTeq]
    exact J_Tstar_eq_Phi hk hV hc

end StationaryPayoff

section EnvelopeDerivative

/-- Closed form of `Phi'(V)`. -/
noncomputable def PhiDeriv (Sig a σz k V : ℝ) : ℝ :=
  (σz / Real.sqrt (Sig - 2 * a * V)) *
    (Sig * Real.sqrt k / (Real.sqrt 2 * V * Real.sqrt V) - a)

/-- Derivative of `c(V)` with respect to `V`. -/
theorem hasDerivAt_c {Sig a σz V : ℝ} (hSig : 0 < Sig - 2 * a * V) :
    HasDerivAt (fun v => c Sig a σz v) (-a * σz / Real.sqrt (Sig - 2 * a * V)) V := by
  unfold c
  have hlin : HasDerivAt (fun v => Sig - 2 * a * v) (-2 * a) V := by
    have h := (hasDerivAt_const V Sig).sub ((hasDerivAt_id V).const_mul (2 * a))
    have h' : HasDerivAt (fun v => Sig - 2 * a * v) (0 - 2 * a * 1) V := h
    convert h' using 1; ring
  have hsqrt : HasDerivAt (fun v => Real.sqrt (Sig - 2 * a * v))
      ((1 / (2 * Real.sqrt (Sig - 2 * a * V))) * (-2 * a)) V :=
    (Real.hasDerivAt_sqrt hSig.ne').comp V hlin
  have hmul := hsqrt.const_mul σz
  convert hmul using 1
  field_simp

/-- Derivative of `J_T(V)` with respect to `V` at fixed capacity `T`. -/
theorem hasDerivAt_J {Sig a σz k T V : ℝ}
    (hSig : 0 < Sig - 2 * a * V) (hV : V ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun v => J Sig a σz k T v)
      (-a * σz / Real.sqrt (Sig - 2 * a * V) + σz ^ 2 * Sig / (2 * T * V ^ 2)) V := by
  have hc_d := hasDerivAt_c (Sig := Sig) (a := a) (σz := σz) (V := V) hSig
  have hlin : HasDerivAt (fun v => Sig - 2 * a * v) (-2 * a) V := by
    have h := (hasDerivAt_const V Sig).sub ((hasDerivAt_id V).const_mul (2 * a))
    have h' : HasDerivAt (fun v => Sig - 2 * a * v) (0 - 2 * a * 1) V := h
    convert h' using 1; ring
  have hdenom : HasDerivAt (fun v => 2 * T * v) (2 * T) V := by
    simpa using (hasDerivAt_id V).const_mul (2 * T)
  have h2TV_ne : 2 * T * V ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hT) hV
  have hquot : HasDerivAt (fun v => σz ^ 2 * (Sig - 2 * a * v) / (2 * T * v))
      ((-2 * a * σz ^ 2 * (2 * T * V) - σz ^ 2 * (Sig - 2 * a * V) * (2 * T)) / (2 * T * V) ^ 2) V := by
    have hnum := hlin.const_mul (σz ^ 2)
    convert hnum.div hdenom h2TV_ne using 1
    ring
  have hsub := (hc_d.sub hquot).sub (hasDerivAt_const V (k * T))
  have heq : (fun v => c Sig a σz v - σz ^ 2 * (Sig - 2 * a * v) / (2 * T * v) - k * T) =ᶠ[nhds V]
      (fun v => J Sig a σz k T v) := by
    have hopen : ∀ᶠ v in nhds V, 0 < Sig - 2 * a * v := by
      have hcont : Continuous (fun v => Sig - 2 * a * v) := by fun_prop
      exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hSig)
    filter_upwards [hopen] with v hv
    unfold J
    rw [c_sq hv.le]
  have hderiv_eq :
      -a * σz / Real.sqrt (Sig - 2 * a * V) -
          (-2 * a * σz ^ 2 * (2 * T * V) - σz ^ 2 * (Sig - 2 * a * V) * (2 * T)) /
            (2 * T * V) ^ 2 - 0 =
        -a * σz / Real.sqrt (Sig - 2 * a * V) + σz ^ 2 * Sig / (2 * T * V ^ 2) := by
    field_simp
    ring
  rw [← hderiv_eq]
  exact hsub.congr_of_eventuallyEq heq.symm

/-- Exact derivative of the envelope `Phi(V)` with respect to `V`. -/
theorem hasDerivAt_Phi {Sig a σz k V : ℝ}
    (hSig : 0 < Sig - 2 * a * V) (hV : 0 < V) (hk : 0 < k) :
    HasDerivAt (fun v => Phi Sig a σz k v) (PhiDeriv Sig a σz k V) V := by
  have hc_d := hasDerivAt_c (Sig := Sig) (a := a) (σz := σz) (V := V) hSig
  have hfrac : HasDerivAt (fun v => 2 * k / v) (-(2 * k) / V ^ 2) V := by
    have h : HasDerivAt (fun v => 2 * k * v⁻¹) (2 * k * (-(V ^ 2)⁻¹)) V :=
      (hasDerivAt_inv hV.ne').const_mul (2 * k)
    convert h using 1
    · funext v; ring
    · ring
  have hsqrt_arg_pos : 0 < 2 * k / V := by positivity
  have hsqrt : HasDerivAt (fun v => Real.sqrt (2 * k / v))
      ((1 / (2 * Real.sqrt (2 * k / V))) * (-(2 * k) / V ^ 2)) V :=
    (Real.hasDerivAt_sqrt hsqrt_arg_pos.ne').comp V hfrac
  have hfactor : HasDerivAt (fun v => 1 - Real.sqrt (2 * k / v))
      (-((1 / (2 * Real.sqrt (2 * k / V))) * (-(2 * k) / V ^ 2))) V := by
    have h : HasDerivAt (fun v => 1 - Real.sqrt (2 * k / v))
        (0 - (1 / (2 * Real.sqrt (2 * k / V))) * (-(2 * k) / V ^ 2)) V :=
      (hasDerivAt_const V (1 : ℝ)).sub hsqrt
    simpa using h
  have hprod : HasDerivAt (fun v => Phi Sig a σz k v)
      ((-a * σz / Real.sqrt (Sig - 2 * a * V)) * (1 - Real.sqrt (2 * k / V)) +
        c Sig a σz V * -((1 / (2 * Real.sqrt (2 * k / V))) * (-(2 * k) / V ^ 2))) V :=
    hc_d.mul hfactor
  convert hprod using 1
  unfold PhiDeriv c
  have hsqrtSig_ne : Real.sqrt (Sig - 2 * a * V) ≠ 0 := (Real.sqrt_pos.mpr hSig).ne'
  have hsqrtV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrtk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsqrt_rewrite : Real.sqrt (2 * k / V) = Real.sqrt 2 * Real.sqrt k / Real.sqrt V := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 * k), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt_rewrite]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  have hsqSig : Real.sqrt (Sig - 2 * a * V) ^ 2 = Sig - 2 * a * V := Real.sq_sqrt hSig.le
  field_simp [hsqrtSig_ne, hsqrtV_ne, hsqrt2_ne, hsqrtk_ne, hV.ne']
  rw [hsqSig, hsqV]
  calc
    σz * V * Real.sqrt k * (Sig * Real.sqrt k - a * V * Real.sqrt 2 * Real.sqrt V)
      = σz * V * Sig * Real.sqrt k ^ 2 -
          σz * a * V ^ 2 * Real.sqrt k * Real.sqrt 2 * Real.sqrt V := by ring
    _ = σz * V * Sig * k - σz * a * V ^ 2 * Real.sqrt k * Real.sqrt 2 * Real.sqrt V := by
        rw [hsqk]
    _ = σz * (-(a * V ^ 2 * Real.sqrt k * Real.sqrt 2 * Real.sqrt V) +
          a * V ^ 2 * Real.sqrt k ^ 2 * Real.sqrt 2 ^ 2 +
          (Sig - 2 * a * V) * V * k) := by
        rw [hsqk, hsq2]; ring
    _ = σz * (-(a * V ^ 2 * Real.sqrt k * Real.sqrt 2 * (Real.sqrt V - Real.sqrt k * Real.sqrt 2)) +
          (Sig - 2 * a * V) * V * k) := by ring

/-- Exact envelope identity: at `T = Tstar(v)`, `J_T` has derivative `PhiDeriv` at `v`. -/
theorem hasDerivAt_J_at_Tstar_eq_Phi_deriv {Sig a σz k v : ℝ}
    (hSig : 0 < Sig - 2 * a * v) (hv : 0 < v) (hk : 0 < k) (hσ : 0 < σz) :
    HasDerivAt (fun V => J Sig a σz k (Tstar Sig a σz k v) V) (PhiDeriv Sig a σz k v) v := by
  have hc : 0 < c Sig a σz v := c_pos hσ hSig
  have hT : 0 < Tstar Sig a σz k v := Tstar_pos hk hv hc
  have hd := hasDerivAt_J (Sig := Sig) (a := a) (σz := σz) (k := k)
    (T := Tstar Sig a σz k v) (V := v) hSig hv.ne' hT.ne'
  convert hd using 1
  unfold PhiDeriv Tstar c
  have hsqrtSig_ne : Real.sqrt (Sig - 2 * a * v) ≠ 0 := (Real.sqrt_pos.mpr hSig).ne'
  have hsqrtv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt_rewrite : Real.sqrt (2 * k * v) = Real.sqrt 2 * Real.sqrt k * Real.sqrt v := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * k), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt_rewrite]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  field_simp [hsqrtSig_ne, hsqrtv_ne, hsqrt2_ne, hσ.ne', hv.ne']
  calc
    2 * v * (Sig * Real.sqrt k - a * v * Real.sqrt 2 * Real.sqrt v)
      = 2 * v * Sig * Real.sqrt k - 2 * a * v ^ 2 * Real.sqrt 2 * Real.sqrt v := by ring
    _ = Sig * Real.sqrt k * (Real.sqrt 2 * Real.sqrt v) ^ 2 -
          2 * a * v ^ 2 * Real.sqrt 2 * Real.sqrt v := by
        have hmul : (Real.sqrt 2 * Real.sqrt v) ^ 2 = 2 * v := by
          rw [mul_pow, hsq2, hsqv]
        rw [hmul]; ring
    _ = Real.sqrt 2 * Real.sqrt v * (-(2 * a * v ^ 2) + Sig * Real.sqrt k * Real.sqrt 2 * Real.sqrt v) := by
        ring

/-- Exact envelope theorem in `deriv` form. -/
theorem deriv_J_at_Tstar_eq_deriv_Phi {Sig a σz k v : ℝ}
    (hSig : 0 < Sig - 2 * a * v) (hv : 0 < v) (hk : 0 < k) (hσ : 0 < σz) :
    deriv (fun V => J Sig a σz k (Tstar Sig a σz k v) V) v =
      deriv (fun V => Phi Sig a σz k V) v := by
  rw [(hasDerivAt_J_at_Tstar_eq_Phi_deriv hSig hv hk hσ).deriv,
      (hasDerivAt_Phi hSig hv hk).deriv]

/-- On the lower branch `2 * a^2 * V^3 < Sig^2 * k`, the envelope slope `Phi'(V)` is strictly positive. -/
theorem Phi_deriv_pos_of_lower_branch {Sig a σz k V : ℝ}
    (hV : 0 < V) (hSigV : 0 < Sig - 2 * a * V) (hk : 0 < k) (hσ : 0 < σz) (ha : 0 < a)
    (hlower : 2 * a ^ 2 * V ^ 3 < Sig ^ 2 * k) :
    0 < PhiDeriv Sig a σz k V := by
  unfold PhiDeriv
  have hSig : 0 < Sig := by nlinarith
  have hpre : 0 < σz / Real.sqrt (Sig - 2 * a * V) :=
    div_pos hσ (Real.sqrt_pos.mpr hSigV)
  have hden : 0 < Real.sqrt 2 * V * Real.sqrt V := by positivity
  suffices hsub : a < Sig * Real.sqrt k / (Real.sqrt 2 * V * Real.sqrt V) by
    exact mul_pos hpre (sub_pos.mpr hsub)
  rw [lt_div_iff₀ hden]
  have hsq_lhs : (a * (Real.sqrt 2 * V * Real.sqrt V)) ^ 2 = 2 * a ^ 2 * V ^ 3 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
    calc
      (a * (Real.sqrt 2 * V * Real.sqrt V)) ^ 2
        = a ^ 2 * Real.sqrt 2 ^ 2 * V ^ 2 * Real.sqrt V ^ 2 := by ring
      _ = 2 * a ^ 2 * V ^ 3 := by rw [hsq2, hsqV]; ring
  have hsq_rhs : (Sig * Real.sqrt k) ^ 2 = Sig ^ 2 * k := by
    rw [mul_pow, Real.sq_sqrt hk.le]
  have h_rhs_nonneg : 0 ≤ Sig * Real.sqrt k := by positivity
  nlinarith

/-- On the lower branch, the fixed-capacity objective has strictly positive slope at `v`. -/
theorem J_Tstar_deriv_pos_on_lower_branch {Sig a σz k v : ℝ}
    (hv : 0 < v) (hSigv : 0 < Sig - 2 * a * v) (hk : 0 < k) (hσ : 0 < σz) (ha : 0 < a)
    (hlower : 2 * a ^ 2 * v ^ 3 < Sig ^ 2 * k) :
    0 < deriv (fun V => J Sig a σz k (Tstar Sig a σz k v) V) v := by
  rw [(hasDerivAt_J_at_Tstar_eq_Phi_deriv hSigv hv hk hσ).deriv]
  exact Phi_deriv_pos_of_lower_branch hv hSigv hk hσ ha hlower

/-- Invisible rent instability: on the lower branch, there exists `V > v` strictly improving
the payoff at the committed capacity `Tstar(v)`. -/
theorem exists_strict_improvement_on_lower_branch {Sig a σz k v : ℝ}
    (hv : 0 < v) (hSigv : 0 < Sig - 2 * a * v) (hk : 0 < k) (hσ : 0 < σz) (ha : 0 < a)
    (hlower : 2 * a ^ 2 * v ^ 3 < Sig ^ 2 * k) :
    ∃ V, v < V ∧ J Sig a σz k (Tstar Sig a σz k v) v < J Sig a σz k (Tstar Sig a σz k v) V := by
  have hderiv := hasDerivAt_J_at_Tstar_eq_Phi_deriv hSigv hv hk hσ
  have hpos : 0 < PhiDeriv Sig a σz k v :=
    Phi_deriv_pos_of_lower_branch hv hSigv hk hσ ha hlower
  have hslope := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t⁻¹ • (J Sig a σz k (Tstar Sig a σz k v) (v + t) - J Sig a σz k (Tstar Sig a σz k v) v) :=
    hslope.eventually (isOpen_Ioi.mem_nhds hpos)
  have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t ∧
        0 < t⁻¹ * (J Sig a σz k (Tstar Sig a σz k v) (v + t) - J Sig a σz k (Tstar Sig a σz k v) v) := by
    filter_upwards [self_mem_nhdsWithin, hev] with t ht hgt
    exact ⟨ht, by simpa [smul_eq_mul] using hgt⟩
  obtain ⟨t, ht, hgt⟩ := hev_pos.exists
  refine ⟨v + t, by linarith, ?_⟩
  have hdiff : 0 < J Sig a σz k (Tstar Sig a σz k v) (v + t) - J Sig a σz k (Tstar Sig a σz k v) v := by
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    nlinarith
  linarith

end EnvelopeDerivative

section Witness5

noncomputable def w5Sig : ℝ := 1
noncomputable def w5a : ℝ := 3 / 10
noncomputable def w5σz : ℝ := 1
noncomputable def w5k : ℝ := 1 / 20
noncomputable def w5f : ℝ := 1 / 5

/-- Witness 5: `161/1000` is strictly on the lower branch. -/
theorem witness5_lower_branch_at_161 :
    2 * w5a ^ 2 * ((161 / 1000 : ℝ) ^ 3) < w5Sig ^ 2 * w5k := by
  norm_num [w5a, w5Sig, w5k]

/-- Witness 5: `1` is strictly on the upper branch. -/
theorem witness5_upper_branch_at_1 :
    w5Sig ^ 2 * w5k < 2 * w5a ^ 2 * ((1 : ℝ) ^ 3) := by
  norm_num [w5a, w5Sig, w5k]

/-- Witness 5: positive slope of `Phi` and `J_{Tstar(v)}` at every `v ∈ (0, 161/1000]`. -/
theorem witness5_lower_branch_positive_slope {v : ℝ}
    (hv_pos : 0 < v) (hv_le : v ≤ 161 / 1000) :
    0 < PhiDeriv w5Sig w5a w5σz w5k v ∧
      0 < deriv (fun V => J w5Sig w5a w5σz w5k (Tstar w5Sig w5a w5σz w5k v) V) v := by
  have hSigv : 0 < w5Sig - 2 * w5a * v := by
    norm_num [w5Sig, w5a] at hv_le ⊢
    linarith
  have hlower : 2 * w5a ^ 2 * v ^ 3 < w5Sig ^ 2 * w5k := by
    have hv3 : v ^ 3 ≤ (161 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hv_pos.le hv_le 3
    norm_num [w5a, w5Sig, w5k] at hv3 ⊢
    linarith
  have h1 := Phi_deriv_pos_of_lower_branch (σz := w5σz) (k := w5k)
    hv_pos hSigv (by norm_num [w5k]) (by norm_num [w5σz]) (by norm_num [w5a]) hlower
  have h2 := J_Tstar_deriv_pos_on_lower_branch (σz := w5σz) (k := w5k)
    hv_pos hSigv (by norm_num [w5k]) (by norm_num [w5σz]) (by norm_num [w5a]) hlower
  exact ⟨h1, h2⟩

/-- Exact rational lower bound: `Phi(16/100) < 1/5`. -/
theorem witness5_Phi_16_lt_fee : Phi w5Sig w5a w5σz w5k (16 / 100) < w5f := by
  unfold Phi c w5Sig w5a w5σz w5k w5f
  have h1 : Real.sqrt (1 - 2 * (3 / 10) * (16 / 100)) < 952 / 1000 := by
    rw [show (952 / 1000 : ℝ) = Real.sqrt ((952 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (790 / 1000 : ℝ) < Real.sqrt (2 * (1 / 20) / (16 / 100)) := by
    rw [show (790 / 1000 : ℝ) = Real.sqrt ((790 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt1_nn : 0 ≤ Real.sqrt (1 - 2 * (3 / 10) * (16 / 100)) := Real.sqrt_nonneg _
  nlinarith

/-- Exact rational upper bound: `1/5 < Phi(161/1000)`. -/
theorem witness5_fee_lt_Phi_161 : w5f < Phi w5Sig w5a w5σz w5k (161 / 1000) := by
  unfold Phi c w5Sig w5a w5σz w5k w5f
  have h1 : (950 / 1000 : ℝ) < Real.sqrt (1 - 2 * (3 / 10) * (161 / 1000)) := by
    rw [show (950 / 1000 : ℝ) = Real.sqrt ((950 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (2 * (1 / 20) / (161 / 1000)) < 789 / 1000 := by
    rw [show (789 / 1000 : ℝ) = Real.sqrt ((789 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Exact rational check: `Phi(2/5) > 2/5 > 1/5`. -/
theorem witness5_Phi_2_5_gt_fee : w5f < Phi w5Sig w5a w5σz w5k (2 / 5) := by
  unfold Phi c w5Sig w5a w5σz w5k w5f
  have h1 : (86 / 100 : ℝ) < Real.sqrt (1 - 2 * (3 / 10) * (2 / 5)) := by
    rw [show (86 / 100 : ℝ) = Real.sqrt ((86 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (2 * (1 / 20) / (2 / 5)) = 1 / 2 := by
    have : (2 * (1 / 20) / (2 / 5) : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [h2]
  nlinarith

/-- Exact rational check: `Phi(1) > 1/5`. -/
theorem witness5_Phi_1_gt_fee : w5f < Phi w5Sig w5a w5σz w5k 1 := by
  unfold Phi c w5Sig w5a w5σz w5k w5f
  have h1 : (6 / 10 : ℝ) < Real.sqrt (1 - 2 * (3 / 10) * 1) := by
    rw [show (6 / 10 : ℝ) = Real.sqrt ((6 / 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (2 * (1 / 20) / 1) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Exact rational check: `Phi(3/2) > 1/5`. -/
theorem witness5_Phi_3_2_gt_fee : w5f < Phi w5Sig w5a w5σz w5k (3 / 2) := by
  unfold Phi c w5Sig w5a w5σz w5k w5f
  have h1 : (31 / 100 : ℝ) < Real.sqrt (1 - 2 * (3 / 10) * (3 / 2)) := by
    rw [show (31 / 100 : ℝ) = Real.sqrt ((31 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (2 * (1 / 20) / (3 / 2)) < 26 / 100 := by
    rw [show (26 / 100 : ℝ) = Real.sqrt ((26 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Witness 5 summary bracketing theorem for the fee `f = 1/5`. -/
theorem witness5_phi_brackets_fee :
    Phi w5Sig w5a w5σz w5k (16 / 100) < w5f ∧
      w5f < Phi w5Sig w5a w5σz w5k (161 / 1000) ∧
      w5f < Phi w5Sig w5a w5σz w5k (2 / 5) ∧
      w5f < Phi w5Sig w5a w5σz w5k 1 ∧
      w5f < Phi w5Sig w5a w5σz w5k (3 / 2) :=
  ⟨witness5_Phi_16_lt_fee, witness5_fee_lt_Phi_161,
   witness5_Phi_2_5_gt_fee, witness5_Phi_1_gt_fee, witness5_Phi_3_2_gt_fee⟩

/-- Existence of the committed lower root `v_low ∈ (16/100, 161/1000)` via IVT. -/
theorem witness5_exists_lower_root :
    ∃ vlow ∈ Set.Ioo (16 / 100 : ℝ) (161 / 1000),
      Phi w5Sig w5a w5σz w5k vlow = w5f := by
  have hcont : ContinuousOn (fun v => Phi w5Sig w5a w5σz w5k v)
      (Set.Icc (16 / 100 : ℝ) (161 / 1000)) := by
    unfold Phi c
    apply ContinuousOn.mul
    · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    · apply continuousOn_const.sub
      apply Real.continuous_sqrt.comp_continuousOn
      exact continuousOn_const.div continuousOn_id (fun x hx => by linarith [hx.1])
  have hmem : w5f ∈ Set.Icc (Phi w5Sig w5a w5σz w5k (16 / 100))
      (Phi w5Sig w5a w5σz w5k (161 / 1000)) :=
    ⟨witness5_Phi_16_lt_fee.le, witness5_fee_lt_Phi_161.le⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨v, ⟨?_, ?_⟩, hv_eq⟩
  · refine lt_of_le_of_ne hv_mem.1 ?_
    intro heq
    have := witness5_Phi_16_lt_fee
    rw [heq] at this
    linarith
  · refine lt_of_le_of_ne hv_mem.2 ?_
    intro heq
    have := witness5_fee_lt_Phi_161
    rw [← heq] at this
    linarith

/-- Witness 5 lower vs upper comparison: for any `vlow ∈ (16/100, 161/1000)` with
`Phi(vlow) = 1/5` and `T = Tstar(vlow)`, `J_T(2/5) > J_T(vlow)`. -/
theorem witness5_alt_beats_comm {vlow : ℝ}
    (hv_lo : 16 / 100 < vlow) (hv_hi : vlow < 161 / 1000)
    (hroot : Phi w5Sig w5a w5σz w5k vlow = w5f) :
    J w5Sig w5a w5σz w5k (Tstar w5Sig w5a w5σz w5k vlow) vlow <
      J w5Sig w5a w5σz w5k (Tstar w5Sig w5a w5σz w5k vlow) (2 / 5) := by
  have hv_pos : 0 < vlow := by linarith
  have hSigv : 0 < w5Sig - 2 * w5a * vlow := by
    norm_num [w5Sig, w5a]
    linarith
  have hc_pos : 0 < c w5Sig w5a w5σz vlow := c_pos (by norm_num [w5σz]) hSigv
  have hleft : J w5Sig w5a w5σz w5k (Tstar w5Sig w5a w5σz w5k vlow) vlow = 1 / 5 := by
    rw [J_Tstar_eq_Phi (by norm_num [w5k]) hv_pos hc_pos, hroot]
    norm_num [w5f]
  rw [hleft]
  set T := Tstar w5Sig w5a w5σz w5k vlow
  have hT_lo : (7 : ℝ) < T := by
    show 7 < c w5Sig w5a w5σz vlow / Real.sqrt (2 * w5k * vlow)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num [w5k]; linarith))]
    unfold c w5Sig w5a w5σz w5k
    have hnum : (95 / 100 : ℝ) < Real.sqrt (1 - 2 * (3 / 10) * vlow) := by
      rw [show (95 / 100 : ℝ) = Real.sqrt ((95 / 100 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hden : Real.sqrt (2 * (1 / 20) * vlow) < 13 / 100 := by
      rw [show (13 / 100 : ℝ) = Real.sqrt ((13 / 100 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    nlinarith
  have hT_hi : T < (8 : ℝ) := by
    show c w5Sig w5a w5σz vlow / Real.sqrt (2 * w5k * vlow) < 8
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num [w5k]; linarith))]
    unfold c w5Sig w5a w5σz w5k
    have hnum : Real.sqrt (1 - 2 * (3 / 10) * vlow) < 96 / 100 := by
      rw [show (96 / 100 : ℝ) = Real.sqrt ((96 / 100 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hden : (12 / 100 : ℝ) < Real.sqrt (2 * (1 / 20) * vlow) := by
      rw [show (12 / 100 : ℝ) = Real.sqrt ((12 / 100 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    nlinarith
  unfold J
  have hc_alt : (86 / 100 : ℝ) < c w5Sig w5a w5σz (2 / 5) := by
    unfold c w5Sig w5a w5σz
    rw [show (86 / 100 : ℝ) = Real.sqrt ((86 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_alt_sq : c w5Sig w5a w5σz (2 / 5) ^ 2 = 19 / 25 := by
    rw [c_sq (by norm_num [w5Sig, w5a])]
    norm_num [w5Sig, w5a, w5σz]
  rw [hc_alt_sq]
  have hterm : (19 / 25 : ℝ) / (2 * T * (2 / 5)) < 19 / 140 := by
    have : (19 / 25 : ℝ) / (2 * T * (2 / 5)) = 19 / (20 * T) := by ring
    rw [this]
    have hposT : 0 < 20 * T := by linarith
    rw [div_lt_div_iff₀ hposT (by norm_num : (0 : ℝ) < 140)]
    linarith
  have hkT : w5k * T < 2 / 5 := by
    norm_num [w5k]
    linarith
  linarith

end Witness5

section D02Stability

/-- Reduced variance `vH(SigH, a, σz, u) = (SigH - u^2 / σz^2) / (2 * a)`. -/
noncomputable def vH (SigH a σz u : ℝ) : ℝ :=
  (SigH - u ^ 2 / σz ^ 2) / (2 * a)

/-- Reduced objective `F_red(u) = u - u^2 / (2 * T * vH) - k * T`. -/
noncomputable def F_red (SigH a σz T k u : ℝ) : ℝ :=
  u - u ^ 2 / (2 * T * vH SigH a σz u) - k * T

/-- Shifted objective `J_H(u, v, T, k, ΔCS) = u - u^2 / (2 * T * v) - k * T - ΔCS / (2 * T)`. -/
noncomputable def J_H (u v T k ΔCS : ℝ) : ℝ :=
  u - u ^ 2 / (2 * T * v) - k * T - ΔCS / (2 * T)

/-- Exact `D02` stability identity. -/
theorem d02_stability_identity {SigH a σz T k u v ΔCS ΔJ J_star : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0) (hσ : σz ≠ 0)
    (hv : v ≠ 0) (hvH : vH SigH a σz u ≠ 0)
    (hv_eq : v = vH SigH a σz u - ΔJ / (2 * a * σz ^ 2)) :
    J_star - J_H u v T k ΔCS =
      (J_star - F_red SigH a σz T k u) +
        ΔCS / (2 * T) +
        u ^ 2 * ΔJ / (4 * a * T * σz ^ 2 * v * vH SigH a σz u) := by
  unfold J_H F_red
  have hdiff : vH SigH a σz u - v = ΔJ / (2 * a * σz ^ 2) := by linarith
  field_simp [ha, hT, hσ, hv, hvH]
  have hdiff' : 2 * a * σz ^ 2 * (vH SigH a σz u - v) = ΔJ := by
    have : 2 * a * σz ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hσ)
    rw [hdiff]
    field_simp [this]
  nlinarith [hdiff']

/-- Nonnegativity of the third term in the `D02` stability identity. -/
theorem d02_third_term_nonneg {a T σz u v vH_val ΔJ : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hσ : 0 < σz)
    (hv : 0 < v) (hvH : 0 < vH_val) (hΔJ : 0 ≤ ΔJ) :
    0 ≤ u ^ 2 * ΔJ / (4 * a * T * σz ^ 2 * v * vH_val) := by
  positivity

/-- Exact Cauchy-Schwarz deficit identity for `bbar = u / v`. -/
theorem cauchy_schwarz_deficit_identity {e2 u v : ℝ} (hv : v ≠ 0) :
    e2 - 2 * (u / v) * u + (u / v) ^ 2 * v = e2 - u ^ 2 / v := by
  field_simp [hv]
  ring

/-- Exact Pythagorean closeness identity. -/
theorem pythagorean_closeness_identity {e2 u v bstar : ℝ} (hv : v ≠ 0) :
    (e2 - u ^ 2 / v) + v * (u / v - bstar) ^ 2 = e2 - 2 * bstar * u + bstar ^ 2 * v := by
  field_simp [hv]
  ring

/-- Closed form of the first derivative of `F_red`. -/
noncomputable def F_red_deriv (SigH a σz T u : ℝ) : ℝ :=
  1 - (2 * a * SigH / T) * u / (SigH - u ^ 2 / σz ^ 2) ^ 2

/-- Closed form of the second derivative of `F_red`. -/
noncomputable def F_red_second_deriv (SigH a σz T u : ℝ) : ℝ :=
  -(2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) / (SigH - u ^ 2 / σz ^ 2) ^ 3

/-- Exact `HasDerivAt` for `F_red` with respect to `u`. -/
theorem hasDerivAt_F_red {SigH a σz T k u : ℝ}
    (_ha : a ≠ 0) (hT : T ≠ 0) (hσ : σz ≠ 0) (hdom : SigH - u ^ 2 / σz ^ 2 ≠ 0) :
    HasDerivAt (fun x => F_red SigH a σz T k x) (F_red_deriv SigH a σz T u) u := by
  have hnum : HasDerivAt (fun x => x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have hden : HasDerivAt (fun x => SigH - x ^ 2 / σz ^ 2) (-(2 * u / σz ^ 2)) u := by
    have hq := hnum.div_const (σz ^ 2)
    have h : HasDerivAt (fun x => SigH - x ^ 2 / σz ^ 2) (0 - 2 * u / σz ^ 2) u :=
      (hasDerivAt_const u SigH).sub hq
    simpa using h
  have hq : HasDerivAt (fun x => x ^ 2 / (SigH - x ^ 2 / σz ^ 2))
      ((2 * u * (SigH - u ^ 2 / σz ^ 2) - u ^ 2 * (-(2 * u / σz ^ 2))) /
        (SigH - u ^ 2 / σz ^ 2) ^ 2) u :=
    hnum.div hden hdom
  have hF : HasDerivAt (fun x => x - (a / T) * (x ^ 2 / (SigH - x ^ 2 / σz ^ 2)) - k * T)
      (1 - (a / T) * ((2 * u * (SigH - u ^ 2 / σz ^ 2) - u ^ 2 * (-(2 * u / σz ^ 2))) /
        (SigH - u ^ 2 / σz ^ 2) ^ 2)) u := by
    have h1 : HasDerivAt (fun x => x - (a / T) * (x ^ 2 / (SigH - x ^ 2 / σz ^ 2)))
        (1 - (a / T) * ((2 * u * (SigH - u ^ 2 / σz ^ 2) - u ^ 2 * (-(2 * u / σz ^ 2))) /
          (SigH - u ^ 2 / σz ^ 2) ^ 2)) u :=
      (hasDerivAt_id u).sub (hq.const_mul (a / T))
    have h2 : HasDerivAt (fun x => x - (a / T) * (x ^ 2 / (SigH - x ^ 2 / σz ^ 2)) - k * T)
        (1 - (a / T) * ((2 * u * (SigH - u ^ 2 / σz ^ 2) - u ^ 2 * (-(2 * u / σz ^ 2))) /
          (SigH - u ^ 2 / σz ^ 2) ^ 2) - 0) u :=
      h1.sub (hasDerivAt_const u (k * T))
    simpa using h2
  have heq : (fun x => x - (a / T) * (x ^ 2 / (SigH - x ^ 2 / σz ^ 2)) - k * T) =
      (fun x => F_red SigH a σz T k x) := by
    funext x
    unfold F_red vH
    field_simp [_ha, hT]
  rw [heq] at hF
  convert hF using 1
  unfold F_red_deriv
  field_simp [hT, hσ, hdom]
  ring

/-- Exact `HasDerivAt` for `F_red_deriv` with respect to `u`. -/
theorem hasDerivAt_F_red_deriv {SigH a σz T u : ℝ}
    (hT : T ≠ 0) (hσ : σz ≠ 0) (hdom : SigH - u ^ 2 / σz ^ 2 ≠ 0) :
    HasDerivAt (fun x => F_red_deriv SigH a σz T x) (F_red_second_deriv SigH a σz T u) u := by
  have hsq : HasDerivAt (fun x => x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have hden0 : HasDerivAt (fun x => SigH - x ^ 2 / σz ^ 2) (-(2 * u / σz ^ 2)) u := by
    have h : HasDerivAt (fun x => SigH - x ^ 2 / σz ^ 2) (0 - 2 * u / σz ^ 2) u :=
      (hasDerivAt_const u SigH).sub (hsq.div_const (σz ^ 2))
    simpa using h
  have hden : HasDerivAt (fun x => (SigH - x ^ 2 / σz ^ 2) ^ 2)
      (2 * (SigH - u ^ 2 / σz ^ 2) ^ 1 * (-(2 * u / σz ^ 2))) u := by
    have h : HasDerivAt (fun x => (SigH - x ^ 2 / σz ^ 2) ^ 2)
        ((2 : ℕ) * (SigH - u ^ 2 / σz ^ 2) ^ (2 - 1) * (-(2 * u / σz ^ 2))) u :=
      hden0.pow 2
    simpa using h
  have hq : HasDerivAt (fun x => x / (SigH - x ^ 2 / σz ^ 2) ^ 2)
      ((1 * (SigH - u ^ 2 / σz ^ 2) ^ 2 -
          u * (2 * (SigH - u ^ 2 / σz ^ 2) ^ 1 * (-(2 * u / σz ^ 2)))) /
        ((SigH - u ^ 2 / σz ^ 2) ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div hden (pow_ne_zero 2 hdom)
  have hF : HasDerivAt (fun x => 1 - (2 * a * SigH / T) * (x / (SigH - x ^ 2 / σz ^ 2) ^ 2))
      (0 - (2 * a * SigH / T) * ((1 * (SigH - u ^ 2 / σz ^ 2) ^ 2 -
          u * (2 * (SigH - u ^ 2 / σz ^ 2) ^ 1 * (-(2 * u / σz ^ 2)))) /
        ((SigH - u ^ 2 / σz ^ 2) ^ 2) ^ 2)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hq.const_mul (2 * a * SigH / T))
  have heq : (fun x => 1 - (2 * a * SigH / T) * (x / (SigH - x ^ 2 / σz ^ 2) ^ 2)) =
      (fun x => F_red_deriv SigH a σz T x) := by
    funext x
    unfold F_red_deriv
    ring
  rw [heq] at hF
  convert hF using 1
  unfold F_red_second_deriv
  field_simp [hT, hσ, hdom]
  ring

/-- Global strong concavity bound: `F_red''(u) ≤ -2 * a / (T * SigH)` on the domain `u^2 / σz^2 < SigH`. -/
theorem F_red_second_deriv_le {SigH a σz T u : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hσ : 0 < σz) (hSigH : 0 < SigH)
    (hdom : u ^ 2 / σz ^ 2 < SigH) :
    F_red_second_deriv SigH a σz T u ≤ -(2 * a / (T * SigH)) := by
  unfold F_red_second_deriv
  have hs_nn : 0 ≤ u ^ 2 / σz ^ 2 := by positivity
  have hd_pos : 0 < SigH - u ^ 2 / σz ^ 2 := sub_pos.mpr hdom
  have hd_le : SigH - u ^ 2 / σz ^ 2 ≤ SigH := by linarith
  have hd3_pos : 0 < (SigH - u ^ 2 / σz ^ 2) ^ 3 := by positivity
  have hd3_le : (SigH - u ^ 2 / σz ^ 2) ^ 3 ≤ SigH ^ 3 :=
    pow_le_pow_left₀ hd_pos.le hd_le 3
  have hnum_ge : SigH ≤ SigH + 3 * u ^ 2 / σz ^ 2 := by
    have : 0 ≤ 3 * u ^ 2 / σz ^ 2 := by positivity
    linarith
  suffices hpos : 2 * a / (T * SigH) ≤
      (2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) / (SigH - u ^ 2 / σz ^ 2) ^ 3 by
    have hneg : -((2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) / (SigH - u ^ 2 / σz ^ 2) ^ 3) =
        -(2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) / (SigH - u ^ 2 / σz ^ 2) ^ 3 := by ring
    linarith
  have h1 : 2 * a / (T * SigH) = (2 * a * SigH / T) * SigH / SigH ^ 3 := by
    field_simp [hT.ne', hSigH.ne']
  rw [h1]
  have hpref_pos : 0 < 2 * a * SigH / T := by positivity
  have hnum_le : (2 * a * SigH / T) * SigH ≤ (2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) :=
    mul_le_mul_of_nonneg_left hnum_ge hpref_pos.le
  calc
    (2 * a * SigH / T) * SigH / SigH ^ 3
      ≤ (2 * a * SigH / T) * SigH / (SigH - u ^ 2 / σz ^ 2) ^ 3 := by
        exact div_le_div_of_nonneg_left (by positivity) hd3_pos hd3_le
    _ ≤ (2 * a * SigH / T) * (SigH + 3 * u ^ 2 / σz ^ 2) / (SigH - u ^ 2 / σz ^ 2) ^ 3 := by
        exact div_le_div_of_nonneg_right hnum_le hd3_pos.le

/-- Semantic witness for `D02` stability decomposition with concrete positive parameters. -/
theorem d02_stability_witness_pos :
    let SigH : ℝ := 1
    let a : ℝ := 3 / 10
    let σz : ℝ := 1
    let T : ℝ := 2
    let k : ℝ := 1 / 20
    let u : ℝ := 1 / 2
    let ΔJ : ℝ := 1 / 10
    let ΔCS : ℝ := 1 / 20
    let v : ℝ := vH SigH a σz u - ΔJ / (2 * a * σz ^ 2)
    0 < v ∧
      0 < ΔCS / (2 * T) + u ^ 2 * ΔJ / (4 * a * T * σz ^ 2 * v * vH SigH a σz u) ∧
      F_red SigH a σz T k u - J_H u v T k ΔCS =
        ΔCS / (2 * T) + u ^ 2 * ΔJ / (4 * a * T * σz ^ 2 * v * vH SigH a σz u) := by
  dsimp only
  have hvH_val : vH 1 (3 / 10) 1 (1 / 2) = 5 / 4 := by
    unfold vH
    norm_num
  have hv_val : vH 1 (3 / 10) 1 (1 / 2) - (1 / 10) / (2 * (3 / 10) * 1 ^ 2) = 13 / 12 := by
    rw [hvH_val]
    norm_num
  refine ⟨by rw [hv_val]; norm_num, ?_, ?_⟩
  · rw [hv_val, hvH_val]
    norm_num
  · have hstab := d02_stability_identity
      (SigH := 1) (a := 3 / 10) (σz := 1) (T := 2) (k := 1 / 20)
      (u := 1 / 2) (v := vH 1 (3 / 10) 1 (1 / 2) - (1 / 10) / (2 * (3 / 10) * 1 ^ 2))
      (ΔCS := 1 / 20) (ΔJ := 1 / 10) (J_star := F_red 1 (3 / 10) 1 2 (1 / 20) (1 / 2))
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hv_val]; norm_num) (by rw [hvH_val]; norm_num) rfl
    linarith

end D02Stability

end InvisibleRentCore
