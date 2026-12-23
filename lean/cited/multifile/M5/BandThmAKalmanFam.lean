import Fama.M5.BandThmAKalman2

/-!
# BAND_THEOREM, Theorem A — the Gaussian Kalman instance as a PARAMETRIC FAMILY, and the `h → 0` limit

`BandThmAKalman2` proved one numerical Gaussian Kalman point (`σ = β = h = 1`, `a = 1/4`).  Here:

## (0) generic Gaussian coefficient layer
For a coefficient tuple `C = (p0, ρ, cη, cε, cν, dν)` on the i.i.d. `N(0,1)` space `ΩG`:
`e_0 = p0 Z_0`, `e_{t+1} = ρ e_t + cη Z_{2t+3} + cε Z_{2t+2}`, `ν_t = cν e_t + dν Z_{2t+2}`,
`G_t = σ(ν_s : s<t)`, `F_t = σ(Z_0..Z_{2t+1})`.  Under the three scalar identities
`p0² = V`, `ρ²V + cη² + cε² = V` (stationarity), `ρ cν V + cε dν = 0` (Kalman orthogonality
`E[e_{s+1} ν_s] = 0`) the Gaussian independence `e_t ⟂ G_t` is PROVED (Mathlib
`IsGaussianProcess.indepFun_of_covariance_eq_zero`) and `ModelR` is built (`modelR_of_coef`).

## (1) the family
Parameters `σ>0`, `a ≥ 0`, `h>0`, `2ah<1`, `β ≠ 0`, signal-noise intensity `Σ>0`
(`S0 = Σ`).  Riccati map (error variance `P` ↦ next one)
`R(P) = r² σ² P/(σ² + hβ²P) + hΣ`, `r = 1-ah`.  Its stationary point is explicit:
`P = Pstat σ a h β Σ = (√(B²+4β²σ²Σ) - B)/(2β²)`, `B = σ²(2a - a²h) - hβ²Σ`
(the positive root of `β²P² + B P = σ²Σ`), it is the UNIQUE positive fixed point
(`Pstat_unique`), and the instance (`kalman_gaussian_modelR_family`)
has slope `λ = kGain σ a h β P`, Bayes-gain constant `g = kG σ a h β P`, `S0 = Σ`,
`e_t ~ N(0,P)` stationary, `x_t = β e_t`, `ν_t = hβ e_t + σ√h Z_{2t+2}`,
`Var ε = h`, `Var η = hΣ`.  RANGE: `σ>0, a ≥ 0, h>0, 2ah<1, β ≠ 0, Σ>0` (β of either sign).

## (2) the limit `h_n → 0`
Fixed `σ, a, β, Σ`, steps `h_n → 0` (`0<h_n`, `2a h_n<1`): the continuous-time-consistent scaling
is already inside the model (`Var ε = h`, `Var η = hΣ`, `S0 = Σ` common).  All hypotheses of
`limit_theoremA_R` are PROVED for the family (uniform 4th moments via the Gaussian scaling
`E y⁴ = P² m4`, `E|y| = √P m1`; `P_n → P_0` by continuity of the closed form; `g_n → σ²`);
no hypothesis on the limit is assumed.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Fama.M5.BandAKalmanFam

open Fama.M5.BandAKalman Fama.M5.BandAKalman2

/-! ### (0) generic coefficient layer -/

/-- Coefficient tuple of a Gaussian linear model on `ΩG`. -/
structure Cf where
  p0 : ℝ
  ρ : ℝ
  cη : ℝ
  cε : ℝ
  cν : ℝ
  dν : ℝ

section Coef

variable (C : Cf)

/-- noise `ξ_t = cη Z_{2t+1} + cε Z_{2t}` -/
noncomputable def xiC (t : ℕ) (ω : ΩG) : ℝ := C.cη * Z (2 * t + 1) ω + C.cε * Z (2 * t) ω

/-- state error `e_0 = p0 Z_0`, `e_{t+1} = ρ e_t + ξ_{t+1}` -/
noncomputable def eC : ℕ → ΩG → ℝ
  | 0, ω => C.p0 * Z 0 ω
  | t + 1, ω => C.ρ * eC t ω + xiC C (t + 1) ω

/-- market observation `ν_t = cν e_t + dν Z_{2(t+1)}` -/
noncomputable def nuC (t : ℕ) (ω : ΩG) : ℝ := C.cν * eC C t ω + C.dν * Z (2 * (t + 1)) ω

lemma eC_zero : eC C 0 = fun ω => C.p0 * Z 0 ω := by funext ω; rfl

lemma eC_succ (t : ℕ) : eC C (t + 1) = fun ω => C.ρ * eC C t ω + xiC C (t + 1) ω := by
  funext ω; rfl

lemma memLp_xiC (t : ℕ) : MemLp (xiC C t) 2 μG :=
  ((memLp_Z _).const_mul C.cη).add ((memLp_Z _).const_mul _)

lemma memLp_eC (t : ℕ) : MemLp (eC C t) 2 μG := by
  induction t with
  | zero => rw [eC_zero]; exact (memLp_Z 0).const_mul _
  | succ t ih => rw [eC_succ]; exact (ih.const_mul _).add (memLp_xiC C _)

lemma memLp_nuC (t : ℕ) : MemLp (nuC C t) 2 μG :=
  ((memLp_eC C t).const_mul _).add ((memLp_Z _).const_mul _)

lemma xi_adaptC (t : ℕ) : StronglyMeasurable[natG (2 * t + 1)] (xiC C t) :=
  ((Z_adapt le_rfl).const_mul C.cη).add ((Z_adapt (by omega)).const_mul _)

lemma eC_adapt (t : ℕ) : StronglyMeasurable[natG (2 * t + 1)] (eC C t) := by
  induction t with
  | zero => rw [eC_zero]; exact (Z_adapt (by omega : 0 ≤ 2 * 0 + 1)).const_mul _
  | succ t ih =>
    rw [eC_succ]
    exact ((ih.mono (natG.mono (by omega))).const_mul _).add (xi_adaptC C (t + 1))

lemma nuC_adapt (t : ℕ) : StronglyMeasurable[natG (2 * t + 2)] (nuC C t) :=
  (((eC_adapt C t).mono (natG.mono (by omega))).const_mul _).add
    ((Z_adapt (by omega)).const_mul _)

lemma measurable_eC (t : ℕ) : Measurable (eC C t) :=
  ((eC_adapt C t).mono (natG.le _)).measurable

lemma measurable_nuC (t : ℕ) : Measurable (nuC C t) :=
  ((nuC_adapt C t).mono (natG.le _)).measurable

lemma integral_xiC (t : ℕ) : ∫ ω, xiC C t ω ∂μG = 0 := by
  unfold xiC
  rw [integral_add (((memLp_Z _).integrable (by norm_num)).const_mul _)
    (((memLp_Z _).integrable (by norm_num)).const_mul _), integral_const_mul,
    integral_const_mul, integral_Z, integral_Z]; simp

lemma integral_eC (t : ℕ) : ∫ ω, eC C t ω ∂μG = 0 := by
  induction t with
  | zero =>
    rw [eC_zero, integral_const_mul, integral_Z]; simp
  | succ t ih =>
    rw [eC_succ, integral_add (((memLp_eC C t).integrable (by norm_num)).const_mul _)
      ((memLp_xiC C _).integrable (by norm_num)), integral_const_mul, ih, integral_xiC]; simp

lemma integral_mul_xiC {t k : ℕ} (hk : k ≤ 2 * t + 1) {ζ : ΩG → ℝ}
    (hζ : StronglyMeasurable[natG k] ζ) (hζL : MemLp ζ 2 μG) :
    ∫ ω, ζ ω * xiC C (t + 1) ω ∂μG = 0 := by
  have h1 := integral_mul_fresh (k := k) (j := 2 * (t + 1) + 1) (by omega) hζ hζL
  have h2 := integral_mul_fresh (k := k) (j := 2 * (t + 1)) (by omega) hζ hζL
  have i1 : Integrable (fun ω => ζ ω * Z (2 * (t + 1) + 1) ω) μG := hζL.integrable_mul (memLp_Z _)
  have i2 : Integrable (fun ω => ζ ω * Z (2 * (t + 1)) ω) μG := hζL.integrable_mul (memLp_Z _)
  have : (fun ω => ζ ω * xiC C (t + 1) ω) =
      fun ω => C.cη * (ζ ω * Z (2 * (t + 1) + 1) ω) + C.cε * (ζ ω * Z (2 * (t + 1)) ω) := by
    ext ω; simp only [xiC]; ring
  rw [this, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, h1, h2]; simp

/-- `E ξ_t² = cη² + cε²`. -/
lemma integral_xiC_sq (t : ℕ) : ∫ ω, xiC C t ω ^ 2 ∂μG = C.cη ^ 2 + C.cε ^ 2 := by
  have hb := bil3 (memLp_Z (2 * t)) (memLp_Z (2 * t + 1)) (memLp_Z (2 * t + 1))
    C.cε C.cη 0 C.cε C.cη 0
  have hE : (fun ω => xiC C t ω ^ 2) =
      fun ω => (fun ω => C.cε * Z (2 * t) ω + C.cη * Z (2 * t + 1) ω +
        0 * Z (2 * t + 1) ω) ω *
      (fun ω => C.cε * Z (2 * t) ω + C.cη * Z (2 * t + 1) ω + 0 * Z (2 * t + 1) ω) ω := by
    ext ω; simp only [xiC]; ring
  unfold bil at hb
  rw [hE, hb]
  simp only [integral_ZZ]
  have h1 : (2 * t = 2 * t + 1) = False := by simp
  have h2 : (2 * t + 1 = 2 * t) = False := by simp
  simp only [h1, h2]
  norm_num
  ring

variable {V : ℝ}

/-- `E e_t² = V` under the stationarity identities. -/
lemma integral_eC_sq (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V) (t : ℕ) :
    ∫ ω, eC C t ω * eC C t ω ∂μG = V := by
  induction t with
  | zero =>
    have : (fun ω => eC C 0 ω * eC C 0 ω) = fun ω => C.p0 ^ 2 * (Z 0 ω * Z 0 ω) := by
      ext ω; show C.p0 * Z 0 ω * (C.p0 * Z 0 ω) = _; ring
    rw [this, integral_const_mul, integral_ZZ]; simp [h0]
  | succ t ih =>
    have hE : (fun ω => eC C (t + 1) ω * eC C (t + 1) ω) =
        fun ω => (fun ω => C.ρ * eC C t ω + C.cε * Z (2 * (t + 1)) ω +
          C.cη * Z (2 * (t + 1) + 1) ω) ω *
        (fun ω => C.ρ * eC C t ω + C.cε * Z (2 * (t + 1)) ω +
          C.cη * Z (2 * (t + 1) + 1) ω) ω := by
      ext ω; simp only [eC_succ, xiC]; ring
    have := bil3 (memLp_eC C t) (memLp_Z (2 * (t + 1))) (memLp_Z (2 * (t + 1) + 1))
      C.ρ C.cε C.cη C.ρ C.cε C.cη
    unfold bil at this
    rw [hE, this]
    have hAB : ∫ ω, eC C t ω * Z (2 * (t + 1)) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eC_adapt C t) (memLp_eC C t)
    have hAC : ∫ ω, eC C t ω * Z (2 * (t + 1) + 1) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eC_adapt C t) (memLp_eC C t)
    have hBA : ∫ ω, Z (2 * (t + 1)) ω * eC C t ω ∂μG = 0 := by
      rw [← hAB]; congr 1; ext ω; ring
    have hCA : ∫ ω, Z (2 * (t + 1) + 1) ω * eC C t ω ∂μG = 0 := by
      rw [← hAC]; congr 1; ext ω; ring
    rw [ih, hAB, hAC, hBA, hCA, integral_ZZ, integral_ZZ, integral_ZZ, integral_ZZ]
    simp
    nlinarith [hs]

/-- Kalman orthogonality `E[e_t ν_s] = 0`, `s < t`. -/
lemma integral_e_nuC (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V)
    (ho : C.ρ * C.cν * V + C.cε * C.dν = 0) (s n : ℕ) :
    ∫ ω, eC C (s + 1 + n) ω * nuC C s ω ∂μG = 0 := by
  induction n with
  | zero =>
    have hb := bil3 (memLp_eC C s) (memLp_Z (2 * (s + 1))) (memLp_Z (2 * (s + 1) + 1))
      C.ρ C.cε C.cη C.cν C.dν 0
    have hE : (fun ω => eC C (s + 1 + 0) ω * nuC C s ω) =
        fun ω => (fun ω => C.ρ * eC C s ω + C.cε * Z (2 * (s + 1)) ω +
          C.cη * Z (2 * (s + 1) + 1) ω) ω *
        (fun ω => C.cν * eC C s ω + C.dν * Z (2 * (s + 1)) ω + 0 * Z (2 * (s + 1) + 1) ω) ω := by
      ext ω; simp only [eC_succ, xiC, nuC, Nat.add_zero]; ring
    unfold bil at hb
    rw [hE, hb]
    have hAB : ∫ ω, eC C s ω * Z (2 * (s + 1)) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eC_adapt C s) (memLp_eC C s)
    have hAC : ∫ ω, eC C s ω * Z (2 * (s + 1) + 1) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eC_adapt C s) (memLp_eC C s)
    have hBA : ∫ ω, Z (2 * (s + 1)) ω * eC C s ω ∂μG = 0 := by
      rw [← hAB]; congr 1; ext ω; ring
    have hCA : ∫ ω, Z (2 * (s + 1) + 1) ω * eC C s ω ∂μG = 0 := by
      rw [← hAC]; congr 1; ext ω; ring
    rw [integral_eC_sq C h0 hs, hAB, hAC, hBA, hCA]
    simp only [integral_ZZ]
    simp
    nlinarith [ho]
  | succ n ih =>
    have hE : (fun ω => eC C (s + 1 + (n + 1)) ω * nuC C s ω) =
        fun ω => C.ρ * (eC C (s + 1 + n) ω * nuC C s ω) +
          nuC C s ω * xiC C (s + 1 + n + 1) ω := by
      ext ω; rw [show s + 1 + (n + 1) = s + 1 + n + 1 from rfl]; simp only [eC_succ]; ring
    have i1 : Integrable (fun ω => eC C (s + 1 + n) ω * nuC C s ω) μG :=
      (memLp_eC C _).integrable_mul (memLp_nuC C s)
    have i2 : Integrable (fun ω => nuC C s ω * xiC C (s + 1 + n + 1) ω) μG :=
      (memLp_nuC C s).integrable_mul (memLp_xiC C _)
    rw [hE, integral_add (i1.const_mul _) i2, integral_const_mul, ih,
      integral_mul_xiC C (t := s + 1 + n) (k := 2 * s + 2) (by omega) (nuC_adapt C s)
        (memLp_nuC C s)]
    simp

lemma integral_e_nuC' (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V)
    (ho : C.ρ * C.cν * V + C.cε * C.dν = 0) {s t : ℕ} (h : s < t) :
    ∫ ω, eC C t ω * nuC C s ω ∂μG = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := integral_e_nuC C h0 hs ho s n
  rwa [show s + n + 1 = s + 1 + n by omega]

/-! #### Gaussianity and independence -/

lemma lin_xiC (t : ℕ) : Lin (xiC C t) :=
  ((Lin.coord _).const_mul C.cη).add ((Lin.coord _).const_mul C.cε)

lemma lin_eC (t : ℕ) : Lin (eC C t) := by
  induction t with
  | zero => rw [eC_zero]; exact (Lin.coord 0).const_mul _
  | succ t ih => rw [eC_succ]; exact (ih.const_mul _).add (lin_xiC C _)

lemma lin_nuC (t : ℕ) : Lin (nuC C t) :=
  ((lin_eC C t).const_mul _).add ((Lin.coord _).const_mul _)

/-- the joint process `(e_t), (ν_s)` is Gaussian. -/
noncomputable def QpC : ℕ ⊕ ℕ → ΩG → ℝ := Sum.elim (eC C) (nuC C)

lemma isGaussianProcess_QpC : IsGaussianProcess (QpC C) μG :=
  isGaussianProcess_Z.of_isGaussianProcess fun s => by
    rcases s with t | t
    · exact (lin_eC C t).repr
    · exact (lin_nuC C t).repr

lemma indepFun_e_nuC (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V)
    (ho : C.ρ * C.cν * V + C.cε * C.dν = 0) (t : ℕ) :
    IndepFun (fun ω (_ : Unit) => eC C t ω) (fun ω (s : Fin t) => nuC C s ω) μG := by
  let f : Unit ⊕ Fin t → ℕ ⊕ ℕ := Sum.map (fun _ => t) (fun s => s.val)
  have hQ : IsGaussianProcess (Sum.elim (fun _ : Unit => eC C t) (fun s : Fin t => nuC C s)) μG := by
    have : Sum.elim (fun _ : Unit => eC C t) (fun s : Fin t => nuC C s) = QpC C ∘ f := by
      funext p; rcases p with u | u <;> rfl
    rw [this]; exact (isGaussianProcess_QpC C).comp_right f
  refine hQ.indepFun_of_covariance_eq_zero (fun _ => (measurable_eC C t).aemeasurable)
    (fun s => (measurable_nuC C s).aemeasurable) fun _ s => ?_
  rw [covariance_eq_sub (memLp_eC C t) (memLp_nuC C s)]
  simp only [Pi.mul_apply]
  rw [integral_eC, zero_mul, sub_zero]
  exact integral_e_nuC' C h0 hs ho s.2

/-- market information `G_t = σ(ν_s : s < t)` -/
noncomputable def GGC : Filtration ℕ (inferInstance : MeasurableSpace ΩG) where
  seq t := ⨆ (s : ℕ) (_ : s < t), MeasurableSpace.comap (nuC C s) inferInstance
  mono' := fun a b hab => iSup₂_le fun s hs =>
    le_iSup₂ (f := fun s (_ : s < b) => MeasurableSpace.comap (nuC C s) inferInstance) s
      (lt_of_lt_of_le hs hab)
  le' := fun t => iSup₂_le fun s _ => (measurable_nuC C s).comap_le

lemma GGC_le_FG (t : ℕ) : GGC C t ≤ FG t :=
  iSup₂_le fun s hs =>
    (((nuC_adapt C s).mono (natG.mono (by omega : 2 * s + 2 ≤ 2 * t + 1))).measurable).comap_le

/-- **`e_t ⟂ G_t`** (Gaussian Kalman orthogonality ⇒ independence). -/
lemma indep_e_GC (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V)
    (ho : C.ρ * C.cν * V + C.cε * C.dν = 0) (t : ℕ) :
    Indep (MeasurableSpace.comap (eC C t) inferInstance) (GGC C t) μG := by
  have h := indepFun_e_nuC C h0 hs ho t
  have h1 : MeasurableSpace.comap (eC C t) (inferInstance : MeasurableSpace ℝ) ≤
      MeasurableSpace.comap (fun ω (_ : Unit) => eC C t ω) inferInstance := by
    have : eC C t = (fun v : Unit → ℝ => v ()) ∘ (fun ω (_ : Unit) => eC C t ω) := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  have h2 : GGC C t ≤ MeasurableSpace.comap (fun ω (s : Fin t) => nuC C s ω) inferInstance :=
    iSup₂_le fun s hs => by
      have : nuC C s = (fun v : Fin t → ℝ => v ⟨s, hs⟩) ∘ (fun ω (s : Fin t) => nuC C s ω) := rfl
      show MeasurableSpace.comap (nuC C s) _ ≤ _
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h h1) h2

lemma xi_meas_freshC (t : ℕ) :
    StronglyMeasurable[⨆ j ∈ ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ),
      MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)] (xiC C (t + 1)) :=
  ((Z_meas_T (T := ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ)) (by simp)).const_mul C.cη).add
    ((Z_meas_T (T := ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ)) (by simp)).const_mul _)

/-- **Generic constructor of `ModelR`** from the three scalar identities. -/
theorem modelR_of_coef {σ a h β lam S0 g : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) (hg : 0 < g) (ha : 0 ≤ a) (hah : 2 * a * h < 1) (hS : 0 ≤ S0)
    (h0 : C.p0 ^ 2 = V) (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V)
    (ho : C.ρ * C.cν * V + C.cε * C.dν = 0)
    (hρ : C.ρ = (1 - a * h) - h * (lam * β))
    (hvar : C.cη ^ 2 + C.cε ^ 2 = h * (S0 + σ ^ 2 * lam ^ 2))
    (hgain : β * V = g * lam) :
    ModelR μG FG (GGC C) (eC C) (fun _ _ => lam) (fun t ω => β * eC C t ω)
      (fun _ _ => (0 : ℝ)) (xiC C) σ a h S0 g where
  hh := hh
  hσ := hσ
  hg := hg
  ha := ha
  hah := hah
  hS := hS
  hGF := GGC_le_FG C
  e_adapt := fun t => eC_adapt C t
  x_adapt := fun t => (eC_adapt C t).const_mul β
  lam_adapt := fun _ => stronglyMeasurable_const
  xh_adapt := fun _ => stronglyMeasurable_const
  xh_def := fun t => by
    have := condExp_indep_eq (measurable_eC C t).comap_le ((GGC C).le t)
      ((comap_measurable (eC C t)).const_mul β).stronglyMeasurable (indep_e_GC C h0 hs ho t)
    rw [integral_const_mul, integral_eC] at this
    exact (this.trans (Eventually.of_forall fun _ => by simp)).symm
  dyn := fun t ω => by
    rw [congrFun (eC_succ C t) ω, hρ]; ring
  mart := fun t => by
    have hc := condExp_fresh (2 * t + 1) _ (fresh_T t) (xi_meas_freshC C t)
    exact hc.trans (Eventually.of_forall fun _ => by simp [integral_xiC])
  condvar := fun t => by
    have hc := condExp_fresh (2 * t + 1) _ (fresh_T t) ((xi_meas_freshC C t).pow 2)
    refine hc.trans (Eventually.of_forall fun _ => ?_)
    show ∫ ω, xiC C (t + 1) ω ^ 2 ∂μG = h * (S0 + σ ^ 2 * lam ^ 2)
    rw [integral_xiC_sq, hvar]
  bayes_mean := fun t => condExp_indep_eq (measurable_eC C t).comap_le ((GGC C).le t)
      (comap_measurable (eC C t)).stronglyMeasurable (indep_e_GC C h0 hs ho t)
      |>.trans (Eventually.of_forall fun _ => by simp [integral_eC])
  bayes_gain := fun t => by
    have := condExp_indep_eq (measurable_eC C t).comap_le ((GGC C).le t)
      (((comap_measurable (eC C t)).const_mul β).mul
        (comap_measurable (eC C t))).stronglyMeasurable (indep_e_GC C h0 hs ho t)
    refine this.trans (Eventually.of_forall fun _ => ?_)
    show ∫ ω, β * eC C t ω * eC C t ω ∂μG = g * lam
    have : (fun ω => β * eC C t ω * eC C t ω) = fun ω => β * (eC C t ω * eC C t ω) := by
      ext ω; ring
    rw [this, integral_const_mul, integral_eC_sq C h0 hs, hgain]
  L2_e := memLp_eC C
  L2_lam := fun _ => memLp_const _
  L2_x := fun t => (memLp_eC C t).const_mul β
  L2_lx := fun t => by
    have := (memLp_eC C t).const_mul (lam * β)
    convert this using 1; ext ω; ring
  L2_lxh := fun _ => by
    show MemLp (fun ω : ΩG => lam * 0) 2 μG
    simp only [mul_zero]; exact MemLp.zero
  L2_ξ := memLp_xiC C

end Coef


/-! ### (1) The Kalman family: stationary Riccati point -/

section Family

/-- `B = σ²(2a - a²h) - hβ²Sg`. -/
noncomputable def Bq (σ a h β Sg : ℝ) : ℝ := σ ^ 2 * (2 * a - a ^ 2 * h) - h * β ^ 2 * Sg

/-- Exact stationary error variance of the Kalman–Riccati recursion
`P ↦ (1-ah)² σ² P/(σ²+hβ²P) + hSg`: the positive root of `β²P² + B P = σ²Sg`. -/
noncomputable def Pstat (σ a h β Sg : ℝ) : ℝ :=
  (Real.sqrt (Bq σ a h β Sg ^ 2 + 4 * β ^ 2 * σ ^ 2 * Sg) - Bq σ a h β Sg) / (2 * β ^ 2)

variable {σ a h β Sg : ℝ}

lemma Pstat_pos (hσ : 0 < σ) (hβ : β ≠ 0) (hSg : 0 < Sg) : 0 < Pstat σ a h β Sg := by
  unfold Pstat
  have hb : 0 < β ^ 2 := by positivity
  have hx : 0 < 4 * β ^ 2 * σ ^ 2 * Sg := by positivity
  set B := Bq σ a h β Sg
  have : B < Real.sqrt (B ^ 2 + 4 * β ^ 2 * σ ^ 2 * Sg) := by
    apply lt_of_le_of_lt (le_abs_self B)
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  exact div_pos (by linarith) (by positivity)

lemma Pstat_quad (hσ : 0 < σ) (hβ : β ≠ 0) (hSg : 0 < Sg) :
    β ^ 2 * Pstat σ a h β Sg ^ 2 + Bq σ a h β Sg * Pstat σ a h β Sg = σ ^ 2 * Sg := by
  unfold Pstat
  set B := Bq σ a h β Sg
  have hx : 0 ≤ B ^ 2 + 4 * β ^ 2 * σ ^ 2 * Sg := by positivity
  have hs := Real.sq_sqrt hx
  set s := Real.sqrt (B ^ 2 + 4 * β ^ 2 * σ ^ 2 * Sg)
  have hb : β ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination hs

/-- Riccati fixed-point equation. -/
def RicFix (σ a h β Sg P : ℝ) : Prop :=
  (1 - a * h) ^ 2 * σ ^ 2 * P / (σ ^ 2 + h * β ^ 2 * P) + h * Sg = P

lemma ricFix_of_quad (hσ : 0 < σ) (hh : 0 < h) {P : ℝ} (hP : 0 < P)
    (hq : β ^ 2 * P ^ 2 + Bq σ a h β Sg * P = σ ^ 2 * Sg) : RicFix σ a h β Sg P := by
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  unfold RicFix
  rw [div_add' _ _ _ hD.ne', div_eq_iff hD.ne']
  unfold Bq at hq
  linear_combination (-h) * hq

lemma quad_of_ricFix (hσ : 0 < σ) (hh : 0 < h) {P : ℝ} (hP : 0 < P)
    (hf : RicFix σ a h β Sg P) : β ^ 2 * P ^ 2 + Bq σ a h β Sg * P = σ ^ 2 * Sg := by
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  unfold RicFix at hf
  rw [div_add' _ _ _ hD.ne', div_eq_iff hD.ne'] at hf
  have : h * (β ^ 2 * P ^ 2 + Bq σ a h β Sg * P - σ ^ 2 * Sg) = 0 := by
    unfold Bq; linear_combination (-1 : ℝ) * hf
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hh.ne'
  · linarith

theorem Pstat_ricFix (hσ : 0 < σ) (hh : 0 < h) (hβ : β ≠ 0) (hSg : 0 < Sg) :
    RicFix σ a h β Sg (Pstat σ a h β Sg) :=
  ricFix_of_quad hσ hh (Pstat_pos hσ hβ hSg) (Pstat_quad hσ hβ hSg)

/-- **Uniqueness**: `Pstat` is the only positive fixed point of the Riccati map. -/
theorem Pstat_unique (hσ : 0 < σ) (hh : 0 < h) (hβ : β ≠ 0) (hSg : 0 < Sg) {Q : ℝ} (hQ : 0 < Q)
    (hf : RicFix σ a h β Sg Q) : Q = Pstat σ a h β Sg := by
  have hP := Pstat_pos hσ hβ hSg (a := a) (h := h)
  have q1 := quad_of_ricFix hσ hh hQ hf
  have q2 := Pstat_quad hσ hβ hSg (a := a) (h := h)
  set P := Pstat σ a h β Sg
  set B := Bq σ a h β Sg
  by_contra hne
  have h1 : (Q - P) * (β ^ 2 * (Q + P) + B) = 0 := by linear_combination q1 - q2
  rcases mul_eq_zero.1 h1 with h0 | h0
  · exact hne (by linarith)
  · have : B = -(β ^ 2 * (Q + P)) := by linarith
    rw [this] at q2
    have : β ^ 2 * P * Q > 0 := by positivity
    nlinarith


/-! #### the Kalman coefficient tuple and the instance -/

/-- Coefficients of the Kalman model: `e_0 = √P Z_0`, `ρ = (1-ah) - hβλ`,
`ξ = √(hSg) Z_odd - λσ√h Z_even`, `ν = hβ e + σ√h Z_even`. -/
noncomputable def kC (σ a h β P Sg : ℝ) : Cf where
  p0 := Real.sqrt P
  ρ := (1 - a * h) - h * (kGain σ a h β P * β)
  cη := Real.sqrt (h * Sg)
  cε := -(kGain σ a h β P * σ * Real.sqrt h)
  cν := h * β
  dν := σ * Real.sqrt h

lemma kal_lamD (hσ : 0 < σ) (hh : 0 < h) {P : ℝ} (hP : 0 < P) :
    kGain σ a h β P * (σ ^ 2 + h * β ^ 2 * P) = (1 - a * h) * β * P := by
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  unfold kGain; field_simp

lemma kal_key (hσ : 0 < σ) (hh : 0 < h) {P : ℝ} (hP : 0 < P) :
    ((1 - a * h) - h * (kGain σ a h β P * β)) ^ 2 * P + kGain σ a h β P ^ 2 * σ ^ 2 * h =
      (1 - a * h) ^ 2 * σ ^ 2 * P / (σ ^ 2 + h * β ^ 2 * P) := by
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  have hl := kal_lamD (a := a) (β := β) hσ hh hP
  set l := kGain σ a h β P
  rw [eq_div_iff hD.ne']
  linear_combination (-2 * (1 - a * h) * h * β * P + h * (l * (σ ^ 2 + h * β ^ 2 * P) + (1 - a * h) * β * P)) * hl

lemma kC_ident (hσ : 0 < σ) (hh : 0 < h) {P Sg : ℝ} (hP : 0 < P) (hS : 0 ≤ Sg)
    (hf : RicFix σ a h β Sg P) :
    (kC σ a h β P Sg).p0 ^ 2 = P ∧
    (kC σ a h β P Sg).ρ ^ 2 * P + (kC σ a h β P Sg).cη ^ 2 + (kC σ a h β P Sg).cε ^ 2 = P ∧
    (kC σ a h β P Sg).ρ * (kC σ a h β P Sg).cν * P +
      (kC σ a h β P Sg).cε * (kC σ a h β P Sg).dν = 0 ∧
    (kC σ a h β P Sg).cη ^ 2 + (kC σ a h β P Sg).cε ^ 2 =
      h * (Sg + σ ^ 2 * kGain σ a h β P ^ 2) := by
  have e1 : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
  have e2 : Real.sqrt (h * Sg) ^ 2 = h * Sg := Real.sq_sqrt (by positivity)
  have e3 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hl := kal_lamD (a := a) (β := β) hσ hh hP
  have hk := kal_key (a := a) (β := β) hσ hh hP
  unfold RicFix at hf
  set l := kGain σ a h β P
  refine ⟨e1, ?_, ?_, ?_⟩
  · show ((1 - a * h) - h * (l * β)) ^ 2 * P + Real.sqrt (h * Sg) ^ 2 +
      (-(l * σ * Real.sqrt h)) ^ 2 = P
    have : (-(l * σ * Real.sqrt h)) ^ 2 = l ^ 2 * σ ^ 2 * Real.sqrt h ^ 2 := by ring
    rw [this, e2, e3]; linarith
  · show ((1 - a * h) - h * (l * β)) * (h * β) * P + -(l * σ * Real.sqrt h) * (σ * Real.sqrt h) = 0
    have hs : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    linear_combination (-h) * hl + (-(l * σ ^ 2)) * hs
  · show Real.sqrt (h * Sg) ^ 2 + (-(l * σ * Real.sqrt h)) ^ 2 = h * (Sg + σ ^ 2 * l ^ 2)
    have : (-(l * σ * Real.sqrt h)) ^ 2 = l ^ 2 * σ ^ 2 * Real.sqrt h ^ 2 := by ring
    rw [this, e2, e3]; ring

lemma ah_lt_one (ha : 0 ≤ a) (hh : 0 < h) (hah : 2 * a * h < 1) : 0 < 1 - a * h := by
  nlinarith [mul_nonneg ha hh.le]

/-- **The Gaussian Kalman instance of `ModelR`, for a whole parameter family.**
RANGE: `σ>0`, `a ≥ 0`, `h>0`, `2ah<1`, any `β` and `S0 = Sg ≥ 0`, and `P>0` ANY positive fixed point
of the Riccati map (`RicFix`); for `β ≠ 0`, `Sg>0` that is exactly `P = Pstat` (unique). -/
theorem kalman_gaussian_modelR_family (hσ : 0 < σ) (ha : 0 ≤ a) (hh : 0 < h) (hah : 2 * a * h < 1)
    {P : ℝ} (hP : 0 < P) (hS : 0 ≤ Sg) (hf : RicFix σ a h β Sg P) :
    ModelR μG FG (GGC (kC σ a h β P Sg)) (eC (kC σ a h β P Sg))
      (fun _ _ => kGain σ a h β P) (fun t ω => β * eC (kC σ a h β P Sg) t ω)
      (fun _ _ => (0 : ℝ)) (xiC (kC σ a h β P Sg)) σ a h Sg (kG σ a h β P) := by
  obtain ⟨i0, i1, i2, i3⟩ := kC_ident (a := a) (β := β) hσ hh hP hS hf
  have hr := ah_lt_one ha hh hah
  have hg : 0 < kG σ a h β P := by
    unfold kG; positivity
  exact modelR_of_coef (kC σ a h β P Sg) hh hσ hg ha hah hS i0 i1 i2 rfl i3
    (kalman_bayes_gain hσ (by nlinarith [mul_nonneg ha hh.le]) hh.le hP.le).symm

/-- The family at the exact stationary point `P = Pstat`. -/
theorem kalman_gaussian_modelR_stat (hσ : 0 < σ) (ha : 0 ≤ a) (hh : 0 < h) (hah : 2 * a * h < 1)
    (hβ : β ≠ 0) (hSg : 0 < Sg) :
    ModelR μG FG (GGC (kC σ a h β (Pstat σ a h β Sg) Sg)) (eC (kC σ a h β (Pstat σ a h β Sg) Sg))
      (fun _ _ => kGain σ a h β (Pstat σ a h β Sg))
      (fun t ω => β * eC (kC σ a h β (Pstat σ a h β Sg) Sg) t ω)
      (fun _ _ => (0 : ℝ)) (xiC (kC σ a h β (Pstat σ a h β Sg) Sg)) σ a h Sg
      (kG σ a h β (Pstat σ a h β Sg)) :=
  kalman_gaussian_modelR_family hσ ha hh hah (Pstat_pos hσ hβ hSg) hSg.le
    (Pstat_ricFix hσ hh hβ hSg)


/-! #### Gaussian moments (scaling) -/

/-- `E|N(0,1)|` -/
noncomputable def m1 : ℝ := ∫ y, |y| ∂(gaussianReal 0 1)
/-- `E N(0,1)⁴` -/
noncomputable def m4 : ℝ := ∫ y, y ^ 4 ∂(gaussianReal 0 1)

lemma gaussianReal_scale {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 1).map (fun y => Real.sqrt v * y) = gaussianReal 0 v.toNNReal := by
  have := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
  rw [show (fun y : ℝ => Real.sqrt v * y) = (Real.sqrt v * ·) from rfl, this]
  congr 1
  · simp
  · apply NNReal.eq; simp [Real.sq_sqrt hv, hv]

lemma hasGaussianLaw_eC (C : Cf) (t : ℕ) : HasGaussianLaw (eC C t) μG := by
  obtain ⟨I, L, hL⟩ := (lin_eC C t).repr
  have h := (isGaussianProcess_Z.hasGaussianLaw I).map_fun L
  have : eC C t = fun ω => L (I.restrict (fun i => Z i ω)) := funext hL
  rw [this]; exact h

lemma integral_abs_pos {f : ΩG → ℝ} (hf : MemLp f 2 μG) (h : 0 < ∫ ω, f ω * f ω ∂μG) :
    0 < ∫ ω, |f ω| ∂μG := by
  by_contra hn
  have h0 : ∫ ω, |f ω| ∂μG = 0 :=
    le_antisymm (not_lt.1 hn) (integral_nonneg fun _ => abs_nonneg _)
  have hint : Integrable (fun ω => |f ω|) μG := (hf.integrable (by norm_num)).abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hint).1 h0
  have h2 : ∫ ω, f ω * f ω ∂μG = 0 := by
    have : (fun ω => f ω * f ω) =ᵐ[μG] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with ω hω
      have : f ω = 0 := abs_eq_zero.1 hω
      simp [this]
    rw [integral_congr_ae this]; simp
  linarith

lemma gauss_moments {Y : ΩG → ℝ} (hY : HasGaussianLaw Y μG) (h0 : ∫ ω, Y ω ∂μG = 0) {v : ℝ}
    (hv : ∫ ω, Y ω ^ 2 ∂μG = v) :
    0 ≤ v ∧ ∫ ω, |Y ω| ∂μG = Real.sqrt v * m1 ∧ ∫ ω, Y ω ^ 4 ∂μG = v ^ 2 * m4 ∧
      Integrable (fun ω => Y ω ^ 4) μG := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun _ => sq_nonneg _
  have hvar : Var[Y; μG] = v := by
    rw [variance_of_integral_eq_zero hY.aemeasurable h0]; exact hv
  have hmap : μG.map Y = gaussianReal 0 v.toNNReal := by
    rw [hY.map_eq_gaussianReal, h0, hvar]
  have key : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ ω, f (Y ω) ∂μG = ∫ y, f (Real.sqrt v * y) ∂(gaussianReal 0 1) := by
    intro f hf
    rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable, hmap, ← gaussianReal_scale hv0,
      integral_map (by fun_prop) hf.aestronglyMeasurable]
  refine ⟨hv0, ?_, ?_, ?_⟩
  · rw [key (f := fun y => |y|) continuous_abs]
    simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
    rw [integral_const_mul]; rfl
  · rw [key (f := fun y => y ^ 4) (by fun_prop)]
    have : ∀ y : ℝ, (Real.sqrt v * y) ^ 4 = v ^ 2 * y ^ 4 := fun y => by
      have := Real.sq_sqrt hv0
      calc (Real.sqrt v * y) ^ 4 = (Real.sqrt v ^ 2) ^ 2 * y ^ 4 := by ring
        _ = _ := by rw [this]
    simp_rw [this]
    rw [integral_const_mul]; rfl
  · have := (hY.memLp (p := ((4 : ℕ) : ENNReal)) (by simp)).integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _

lemma m1_pos : 0 < m1 := by
  have hm := gauss_moments (hasGaussianLaw_Z 0) (integral_Z 0) (v := 1)
    (by rw [integral_Z_sq])
  have hp := integral_abs_pos (memLp_Z 0) (by
    have := integral_ZZ 0 0; simp at this; rw [this]; norm_num)
  have := hm.2.1
  simp at this
  rw [this] at hp; exact hp

lemma eC_moments (C : Cf) {V : ℝ} (h0 : C.p0 ^ 2 = V)
    (hs : C.ρ ^ 2 * V + C.cη ^ 2 + C.cε ^ 2 = V) (t : ℕ) :
    0 ≤ V ∧ ∫ ω, |eC C t ω| ∂μG = Real.sqrt V * m1 ∧ ∫ ω, eC C t ω ^ 4 ∂μG = V ^ 2 * m4 ∧
      Integrable (fun ω => eC C t ω ^ 4) μG := by
  apply gauss_moments (hasGaussianLaw_eC C t) (integral_eC C t)
  rw [← integral_eC_sq C h0 hs t]; congr 1; ext ω; ring


/-! #### non-degeneracy of the family instance -/

theorem kalman_family_nondegenerate (hσ : 0 < σ) (ha : 0 ≤ a) (hh : 0 < h) (hah : 2 * a * h < 1)
    (hβ : β ≠ 0) {P : ℝ} (hP : 0 < P) (hS : 0 ≤ Sg) (hf : RicFix σ a h β Sg P) :
    (∀ t, ∫ ω, eC (kC σ a h β P Sg) t ω ^ 2 ∂μG = P) ∧
    (∀ t, ∫ ω, eC (kC σ a h β P Sg) (t + 1) ω ^ 2 ∂μG = ∫ ω, eC (kC σ a h β P Sg) t ω ^ 2 ∂μG) ∧
    (∀ t, 0 < ∫ ω, |β * eC (kC σ a h β P Sg) t ω| ∂μG) ∧
    kGain σ a h β P ≠ 0 ∧ ¬ ((fun _ : ΩG => kGain σ a h β P) =ᵐ[μG] 0) ∧
    (∀ t, Indep (MeasurableSpace.comap (eC (kC σ a h β P Sg) t) inferInstance)
      (GGC (kC σ a h β P Sg) t) μG) := by
  obtain ⟨i0, i1, i2, i3⟩ := kC_ident (a := a) (β := β) hσ hh hP hS hf
  have hr := ah_lt_one ha hh hah
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  have hsq : ∀ t, ∫ ω, eC (kC σ a h β P Sg) t ω ^ 2 ∂μG = P := fun t => by
    have h2 := integral_eC_sq (kC σ a h β P Sg) i0 i1 t
    have h3 : (fun ω => eC (kC σ a h β P Sg) t ω ^ 2) =
        fun ω => eC (kC σ a h β P Sg) t ω * eC (kC σ a h β P Sg) t ω := by ext ω; ring
    rw [h3]; exact h2
  have hlam : kGain σ a h β P ≠ 0 := by
    unfold kGain
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr.ne' hβ) hP.ne') hD.ne'
  refine ⟨hsq, fun t => by rw [hsq, hsq], fun t => ?_, hlam, ?_, fun t => indep_e_GC _ i0 i1 i2 t⟩
  · have := integral_abs_pos (((memLp_eC (kC σ a h β P Sg) t)).const_mul β) (by
      have : (fun ω => β * eC (kC σ a h β P Sg) t ω * (β * eC (kC σ a h β P Sg) t ω)) =
          fun ω => β ^ 2 * (eC (kC σ a h β P Sg) t ω ^ 2) := by ext ω; ring
      rw [this, integral_const_mul, hsq]; positivity)
    exact this
  · intro hz
    obtain ⟨ω, hω⟩ := hz.exists
    exact hlam hω

/-- Equality case in the family (`β>0`): the Kalman slope is a nonnegative constant, so
`E[x_t e_t] = g_K √(E λ²)` — the gross bound of Theorem A is attained exactly. -/
theorem kalman_family_equality (hσ : 0 < σ) (ha : 0 ≤ a) (hh : 0 < h) (hah : 2 * a * h < 1)
    (hβ : 0 < β) {P : ℝ} (hP : 0 < P) (hS : 0 ≤ Sg) (hf : RicFix σ a h β Sg P) (t : ℕ) :
    ∫ ω, β * eC (kC σ a h β P Sg) t ω * eC (kC σ a h β P Sg) t ω ∂μG =
      kG σ a h β P * Real.sqrt (∫ _ω : ΩG, kGain σ a h β P ^ 2 ∂μG) := by
  have M := (kalman_gaussian_modelR_family hσ ha hh hah hP hS hf).toGain
  have hr := ah_lt_one ha hh hah
  have hD : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  have hl0 : 0 ≤ kGain σ a h β P := by unfold kGain; positivity
  exact (M.eq_iff t).2 ⟨Eventually.of_forall fun _ => by simp, by simpa using hl0⟩


/-! ### (2) The limit `h_n → 0` -/

lemma bdd_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) : ∃ K, ∀ n, u n ≤ K := by
  obtain ⟨K, hK⟩ := hu.bddAbove_range
  exact ⟨K, fun n => hK ⟨n, rfl⟩⟩

lemma Pstat_tendsto {h : ℕ → ℝ} (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => Pstat σ a (h n) β Sg) atTop (𝓝 (Pstat σ a 0 β Sg)) := by
  have hc : Continuous (fun x : ℝ => Pstat σ a x β Sg) := by
    unfold Pstat Bq; fun_prop
  exact (hc.tendsto 0).comp hh0

/-- **Theorem A for the genuine Gaussian Kalman family in the limit `h_n → 0`.**
Fixed `σ>0`, `a ≥ 0`, `β ≠ 0`, `Sg = S0 > 0`; steps `h_n → 0`, `0<h_n`, `2 a h_n<1`;
`n`-th model = `kalman_gaussian_modelR_stat` (exact stationary Riccati point).  Every hypothesis
of `limit_theoremA_R` is proved, none assumed: `P_n → P_0` (continuity of the closed form),
`g_K → σ²`, uniform 4th moments (`E e⁴ = P² m4`), `E|x_n| → |β|√P_0 m1 > 0`.
The limit variance `P_0` is the positive root of the CONTINUOUS Riccati equation
`β²P² + 2aσ²P = σ² Sg`, and `σ² E λ_n² → Sg - 2aP_0 = β²P_0²/σ²`.  -/
theorem kalman_family_limit (hσ : 0 < σ) (hβ : β ≠ 0) (hSg : 0 < Sg)
    {h : ℕ → ℝ} (hhpos : ∀ n, 0 < h n) (ha : 0 ≤ a) (hah : ∀ n, 2 * a * h n < 1)
    (hh0 : Tendsto h atTop (𝓝 0)) (t : ℕ → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ P0 X : ℝ, 0 < P0 ∧ 0 < X ∧ β ^ 2 * P0 ^ 2 + 2 * a * σ ^ 2 * P0 = σ ^ 2 * Sg ∧
      Tendsto (fun n => Pstat σ a (h n) β Sg) atTop (𝓝 P0) ∧
      Tendsto (fun n => σ ^ 2 * ∫ _ω : ΩG, kGain σ a (h n) β (Pstat σ a (h n) β Sg) ^ 2 ∂μG)
        atTop (𝓝 (Sg - 2 * a * P0)) ∧
      Sg - 2 * a * P0 = β ^ 2 * P0 ^ 2 / σ ^ 2 ∧
      β * P0 ≤ σ * Real.sqrt (Sg - 2 * a * P0) ∧
      (κ < β * P0 / X → β * P0 - κ * X ≤
        σ * Real.sqrt (Sg - 2 * a * P0) * (1 - κ / (β * P0 / X))) ∧
      (β * P0 / X ≤ κ → β * P0 - κ * X ≤ 0) := by
  set P : ℕ → ℝ := fun n => Pstat σ a (h n) β Sg with hPdef
  set P0 := Pstat σ a 0 β Sg with hP0def
  have hPpos : ∀ n, 0 < P n := fun n => Pstat_pos hσ hβ hSg
  have hP0pos : 0 < P0 := Pstat_pos hσ hβ hSg
  have hPt : Tendsto P atTop (𝓝 P0) := Pstat_tendsto hh0
  let C : ℕ → Cf := fun n => kC σ a (h n) β (P n) Sg
  have Mn : ∀ n, ModelR μG FG (GGC (C n)) (eC (C n)) (fun _ _ => kGain σ a (h n) β (P n))
      (fun t ω => β * eC (C n) t ω) (fun _ _ => (0 : ℝ)) (xiC (C n)) σ a (h n) Sg
      (kG σ a (h n) β (P n)) :=
    fun n => kalman_gaussian_modelR_stat hσ ha (hhpos n) (hah n) hβ hSg
  have hid : ∀ n, (C n).p0 ^ 2 = P n ∧
      (C n).ρ ^ 2 * P n + (C n).cη ^ 2 + (C n).cε ^ 2 = P n := fun n => by
    obtain ⟨i0, i1, -, -⟩ := kC_ident (a := a) (β := β) hσ (hhpos n) (hPpos n) hSg.le
      (Pstat_ricFix hσ (hhpos n) hβ hSg)
    exact ⟨i0, i1⟩
  have hsq : ∀ n s, ∫ ω, eC (C n) s ω ^ 2 ∂μG = P n := fun n s => by
    have h2 := integral_eC_sq (C n) (hid n).1 (hid n).2 s
    have h3 : (fun ω => eC (C n) s ω ^ 2) = fun ω => eC (C n) s ω * eC (C n) s ω := by
      ext ω; ring
    rw [h3]; exact h2
  have hmom := fun n s => eC_moments (C n) (hid n).1 (hid n).2 s
  -- limits of the parameters
  have hl_t : Tendsto (fun n => kGain σ a (h n) β (P n)) atTop
      (𝓝 ((1 - a * 0) * β * P0 / (σ ^ 2 + 0 * β ^ 2 * P0))) := by
    unfold kGain
    refine Tendsto.div ?_ ?_ (by simp; positivity)
    · exact (((tendsto_const_nhds.sub (hh0.const_mul a)).mul_const β).mul hPt)
    · exact tendsto_const_nhds.add (((hh0.mul_const _).mul hPt))
  have hg_t : Tendsto (fun n => kG σ a (h n) β (P n)) atTop (𝓝 (σ ^ 2)) := by
    unfold kG
    have h1 : Tendsto (fun n => σ ^ 2 + h n * β ^ 2 * P n) atTop (𝓝 (σ ^ 2 + 0 * β ^ 2 * P0)) :=
      tendsto_const_nhds.add ((hh0.mul_const _).mul hPt)
    have h2 : Tendsto (fun n => 1 - a * h n) atTop (𝓝 (1 - a * 0)) :=
      tendsto_const_nhds.sub (hh0.const_mul a)
    have h3 := h1.div h2 (by norm_num)
    simp only [zero_mul, add_zero, mul_zero, sub_zero, div_one] at h3
    exact h3
  -- uniform bounds
  obtain ⟨K1, hK1⟩ := bdd_of_tendsto (hl_t.pow 4)
  obtain ⟨K2, hK2⟩ := bdd_of_tendsto (((hPt.pow 2).mul_const m4).mul_const (β ^ 4))
  obtain ⟨K3, hK3⟩ := bdd_of_tendsto hPt
  have hl4 : ∀ n, Integrable (fun _ : ΩG => kGain σ a (h n) β (P n) ^ 4) μG :=
    fun n => integrable_const _
  have hd4 : ∀ n, Integrable (fun ω => (β * eC (C n) (t n) ω - 0) ^ 4) μG := fun n => by
    have := ((hmom n (t n)).2.2.2).const_mul (β ^ 4)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [sub_zero]; ring
  have hlK : ∀ n, ∫ _ω : ΩG, kGain σ a (h n) β (P n) ^ 4 ∂μG ≤ max (max K1 K2) K3 := fun n => by
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact le_trans (hK1 n) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdK : ∀ n, ∫ ω, (β * eC (C n) (t n) ω - 0) ^ 4 ∂μG ≤ max (max K1 K2) K3 := fun n => by
    have : ∫ ω, (β * eC (C n) (t n) ω - 0) ^ 4 ∂μG = β ^ 4 * (P n ^ 2 * m4) := by
      have e1 : (fun ω => (β * eC (C n) (t n) ω - 0) ^ 4) =
          fun ω => β ^ 4 * eC (C n) (t n) ω ^ 4 := by ext ω; simp only [sub_zero]; ring
      rw [e1, integral_const_mul, (hmom n (t n)).2.2.1]
    rw [this]
    exact le_trans (by have := hK2 n; linarith)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hVK : ∀ n, ∫ ω, eC (C n) (t n) ω ^ 2 ∂μG ≤ max (max K1 K2) K3 := fun n => by
    rw [hsq]; exact le_trans (hK3 n) (le_max_right _ _)
  have hV : Tendsto (fun n => ∫ ω, eC (C n) (t n) ω ^ 2 ∂μG) atTop (𝓝 P0) :=
    hPt.congr fun n => (hsq n (t n)).symm
  have hGl : Tendsto (fun n => ∫ ω, β * eC (C n) (t n) ω * eC (C n) (t n) ω ∂μG) atTop
      (𝓝 (β * P0)) := by
    refine (hPt.const_mul β).congr fun n => ?_
    have e1 : (fun ω => β * eC (C n) (t n) ω * eC (C n) (t n) ω) =
        fun ω => β * eC (C n) (t n) ω ^ 2 := by ext ω; ring
    rw [e1, integral_const_mul, hsq]
  have hXl : Tendsto (fun n => ∫ ω, |β * eC (C n) (t n) ω| ∂μG) atTop
      (𝓝 (|β| * (Real.sqrt P0 * m1))) := by
    refine ((hPt.sqrt.mul_const m1).const_mul |β|).congr fun n => ?_
    have e1 : (fun ω => |β * eC (C n) (t n) ω|) = fun ω => |β| * |eC (C n) (t n) ω| := by
      ext ω; rw [abs_mul]
    rw [e1, integral_const_mul, (hmom n (t n)).2.1]
  have hXpos : 0 < |β| * (Real.sqrt P0 * m1) := by
    have := m1_pos; have := Real.sqrt_pos.2 hP0pos; positivity
  have hstat : ∀ n, ∫ ω, eC (C n) (t n + 1) ω ^ 2 ∂μG = ∫ ω, eC (C n) (t n) ω ^ 2 ∂μG :=
    fun n => by rw [hsq, hsq]
  have hA := limit_identity_R (μ := fun _ => μG) (F := fun _ => FG)
    (G := fun n => GGC (C n)) (e := fun n => eC (C n))
    (lam := fun n _ _ => kGain σ a (h n) β (P n)) (x := fun n t ω => β * eC (C n) t ω)
    (xh := fun _ _ _ => (0 : ℝ)) (ξ := fun n => xiC (C n)) (σ := σ) (a := a) (S0 := Sg)
    (h := h) (g := fun n => kG σ a (h n) β (P n)) (t := t) Mn hstat
    (K := max (max K1 K2) K3) (V := P0) hl4 hd4 hlK hdK hVK hh0 hg_t hV
  have hT := limit_theoremA_R (μ := fun _ => μG) (F := fun _ => FG)
    (G := fun n => GGC (C n)) (e := fun n => eC (C n))
    (lam := fun n _ _ => kGain σ a (h n) β (P n)) (x := fun n t ω => β * eC (C n) t ω)
    (xh := fun _ _ _ => (0 : ℝ)) (ξ := fun n => xiC (C n)) (σ := σ) (a := a) (S0 := Sg)
    (h := h) (g := fun n => kG σ a (h n) β (P n)) (t := t) Mn hstat
    (K := max (max K1 K2) K3) (V := P0) (Gl := β * P0) (X := |β| * (Real.sqrt P0 * m1)) (κ := κ)
    hl4 hd4 hlK hdK hVK hh0 hg_t hV hGl hXl hXpos hκ
  have hq : β ^ 2 * P0 ^ 2 + 2 * a * σ ^ 2 * P0 = σ ^ 2 * Sg := by
    have := Pstat_quad (a := a) (h := (0 : ℝ)) hσ hβ hSg
    unfold Bq at this
    linarith
  refine ⟨P0, |β| * (Real.sqrt P0 * m1), hP0pos, hXpos, hq, hPt, ?_, ?_, hT⟩
  · simpa using hA
  · field_simp; linarith

end Family

end Fama.M5.BandAKalmanFam

#print axioms Fama.M5.BandAKalmanFam.modelR_of_coef
#print axioms Fama.M5.BandAKalmanFam.indep_e_GC
#print axioms Fama.M5.BandAKalmanFam.Pstat_quad
#print axioms Fama.M5.BandAKalmanFam.Pstat_ricFix
#print axioms Fama.M5.BandAKalmanFam.Pstat_unique
#print axioms Fama.M5.BandAKalmanFam.kalman_gaussian_modelR_family
#print axioms Fama.M5.BandAKalmanFam.kalman_gaussian_modelR_stat
#print axioms Fama.M5.BandAKalmanFam.kalman_family_nondegenerate
#print axioms Fama.M5.BandAKalmanFam.kalman_family_equality
#print axioms Fama.M5.BandAKalmanFam.kalman_family_limit
