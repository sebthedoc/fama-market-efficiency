import TSU.Causal

/-!
# Layer (d2): the error matrices of a causal reproduction (2.2 and 2.4)
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W X Y : ℝ → Ω → Vec n} {A B : Mat n}

/-- error matrix `E_t = E (X_t - X̂_t)(X_t - X̂_t)ᵀ` -/
noncomputable def errMat (P : Measure Ω) (X Y : ℝ → Ω → Vec n) (t : ℝ) : Mat n :=
  sec P (fun ω => X t ω - estimate P X Y t ω)

theorem memLp_X (hW : IsWiener F P W) (hX : IsSource P A B W X) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (X t) 2 P :=
  (memLp_of_law (measurable_noise hX 0 t) (law_noise hW hX le_rfl ht)).ae_eq
    (by filter_upwards [X_eq_noise hW hX t] with ω h using h.symm)

theorem sec_X (hW : IsWiener F P W) (hX : IsSource P A B W X) {t : ℝ} (ht : 0 ≤ t) :
    sec P (X t) = Gram A (B * Bᵀ) t := by
  have h1 := sec_of_law (Gram_psd A B (sub_nonneg.2 ht)) (measurable_noise hX 0 t)
    (law_noise hW hX le_rfl ht)
  rw [sub_zero] at h1
  rw [← h1]
  ext i j
  simp only [sec, of_apply]
  refine integral_congr_ae ?_
  filter_upwards [X_eq_noise hW hX t] with ω h
  rw [h]

theorem estimate_past (t : ℝ) : Measurable[past Y t] (estimate P X Y t) :=
  stronglyMeasurable_condExp.measurable

theorem estimate_meas (hY : ∀ t, Measurable (Y t)) (t : ℝ) : Measurable (estimate P X Y t) :=
  (estimate_past t).mono (past_le hY t) le_rfl

theorem estimate_memLp {t : ℝ} (h : MemLp (X t) 2 P) : MemLp (estimate P X Y t) 2 P :=
  h.condExp (by norm_num)

/-- orthogonality of the error to everything known from `Y` -/
theorem orthogonal (hY : ∀ t, Measurable (Y t)) {t : ℝ} (hX : MemLp (X t) 2 P) {u : Ω → Vec n}
    (hu : Measurable[past Y t] u) (hu2 : MemLp u 2 P) (i j : Fin n) :
    ∫ ω, u ω i * (X t ω - estimate P X Y t ω) j ∂P = 0 := by
  have hm := past_le hY t
  have hc : ∀ᵐ ω ∂P, (estimate P X Y t ω) j = (P[fun ω => X t ω j | past Y t]) ω :=
    (EuclideanSpace.proj (𝕜 := ℝ) j : Vec n →L[ℝ] ℝ).comp_condExp_comm
      (hX.integrable (by norm_num))
  have hui : StronglyMeasurable[past Y t] fun ω => u ω i := by
    have : Measurable fun y : Vec n => y.ofLp i := by fun_prop
    exact (this.comp hu).stronglyMeasurable
  have hXj := MemLp.coord hX j
  have hui2 := MemLp.coord hu2 i
  have i1 : Integrable (fun ω => u ω i * X t ω j) P := hui2.integrable_mul hXj
  have hpull := condExp_mul_of_stronglyMeasurable_left hui i1 (hXj.integrable (by norm_num))
  have i2 : Integrable (fun ω => u ω i * (P[fun ω => X t ω j | past Y t]) ω) P :=
    hui2.integrable_mul (hXj.condExp (by norm_num))
  have e : ∀ᵐ ω ∂P, u ω i * (X t ω - estimate P X Y t ω) j
      = u ω i * X t ω j - u ω i * (P[fun ω => X t ω j | past Y t]) ω := by
    filter_upwards [hc] with ω h
    rw [← h]; simp [mul_sub]
  rw [integral_congr_ae e, integral_sub i1 i2, sub_eq_zero, ← integral_condExp hm]
  exact integral_congr_ae hpull

/-- the estimate has the least error matrix among all estimates known from `Y` -/
theorem errMat_le (hY : ∀ t, Measurable (Y t)) {t : ℝ} (hX : MemLp (X t) 2 P) {u : Ω → Vec n}
    (hu : Measurable[past Y t] u) (hu2 : MemLp u 2 P) :
    (sec P (fun ω => X t ω - u ω) - errMat P X Y t).PosSemidef := by
  have he : MemLp (fun ω => estimate P X Y t ω - u ω) 2 P := (estimate_memLp hX).sub hu2
  have hw : MemLp (fun ω => X t ω - estimate P X Y t ω) 2 P := hX.sub (estimate_memLp hX)
  have h := sec_step (P := P) (1 : Mat n) he hw
    (orthogonal hY hX ((estimate_past t).sub hu) he)
  have e : (fun ω => act (1 : Mat n) (estimate P X Y t ω - u ω) + (X t ω - estimate P X Y t ω))
      = fun ω => X t ω - u ω := by funext ω; rw [act_one]; abel
  rw [e] at h
  rw [h, errMat, add_sub_cancel_right]
  simpa using sec_posSemidef he

/-- the noise after `s` is uncorrelated with everything known at `s` -/
theorem noise_uncorr (hW : IsWiener F P W) (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {u : Ω → Vec n} (hu : Measurable[Fbar F P s] u) (hum : Measurable u)
    (i j : Fin n) : ∫ ω, u ω i * noise A X s t ω j ∂P = 0 := by
  have hi := indep_noise hW hX hs hst hu
  have mc : ∀ k : Fin n, Measurable fun y : Vec n => y.ofLp k := fun k => by fun_prop
  have h2 := (hi.comp (mc i) (mc j)).integral_fun_mul_eq_mul_integral
    ((mc i).comp hum).aestronglyMeasurable
    ((mc j).comp (measurable_noise hX s t)).aestronglyMeasurable
  simp only [Function.comp] at h2
  rw [h2, integral_coord_of_law (measurable_noise hX s t) (law_noise hW hX hs hst) j, mul_zero]

/-- second moments of `X_t - e^{A(t-s)} X̂_s` -/
theorem sec_predict (hW : IsWiener F P W) (hX : IsSource P A B W X) (hY : Causal F P Y) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    sec P (fun ω => X t ω - act (Phi A (t - s)) (estimate P X Y s ω))
      = Phi A (t - s) * errMat P X Y s * (Phi A (t - s))ᵀ + Gram A (B * Bᵀ) (t - s) := by
  have hXs := memLp_X hW hX hs
  have he : MemLp (fun ω => X s ω - estimate P X Y s ω) 2 P := hXs.sub (estimate_memLp hXs)
  have mn := measurable_noise hX s t
  have known : Measurable[Fbar F P s] fun ω => X s ω - estimate P X Y s ω :=
    ((source_causal hW hX).known s hs).sub ((estimate_past s).mono hY.past_le_Fbar le_rfl)
  have h := sec_step (P := P) (Phi A (t - s)) he (memLp_of_law mn (law_noise hW hX hs hst))
    (noise_uncorr hW hX hs hst known ((hX.measurable s).sub (estimate_meas hY.measurable s)))
  rw [sec_of_law (Gram_psd A B (sub_nonneg.2 hst)) mn (law_noise hW hX hs hst)] at h
  rw [errMat, ← h]
  congr 1
  funext ω
  rw [noise, act_sub]; abel

/-- **2.2 and 2.4.** -/
theorem errorFamily (hW : IsWiener F P W) (hX : IsSource P A B W X) (hY : Causal F P Y) :
    ErrorFamily A (B * Bᵀ) (errMat P X Y) where
  nonneg t ht := sec_posSemidef ((memLp_X hW hX ht).sub (estimate_memLp (memLp_X hW hX ht)))
  le_gram t ht := by
    have h := errMat_le (P := P) hY.measurable (memLp_X hW hX ht) (u := fun _ => 0)
      measurable_const (memLp_const 0)
    simp only [sub_zero] at h
    rwa [sec_X hW hX ht] at h
  step s h hs hh := by
    have hst : s ≤ s + h := by linarith
    have ht : 0 ≤ s + h := by positivity
    have hZ := estimate_memLp (P := P) (Y := Y) (memLp_X hW hX hs)
    have h1 := errMat_le (P := P) hY.measurable (memLp_X hW hX ht)
      (u := fun ω => act (Phi A (s + h - s)) (estimate P X Y s ω))
      ((measurable_act _).comp ((estimate_past s).mono (past_mono hst) le_rfl)) (memLp_act _ hZ)
    rwa [sec_predict hW hX hY hs hst, add_sub_cancel_left] at h1

end TSU
