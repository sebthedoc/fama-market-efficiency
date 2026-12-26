import TSUM.Gram

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # 2.3 (integrability of the error matrices) and the averaged form of 2.2 -/

theorem quad_single (N : Matrix ι ι ℝ) (i j : ι) :
    Pi.single i 1 ⬝ᵥ N *ᵥ Pi.single j 1 = N i j := by
  simp [Matrix.col]

/-- an entry of a symmetric matrix by polarisation -/
theorem polar {N : Matrix ι ι ℝ} (hN : Nᵀ = N) (i j : ι) :
    N i j = (1 / 2) * ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ N *ᵥ (Pi.single i 1 + Pi.single j 1)
      - Pi.single i 1 ⬝ᵥ N *ᵥ Pi.single i 1 - Pi.single j 1 ⬝ᵥ N *ᵥ Pi.single j 1) := by
  have h : N j i = N i j := congrFun (congrFun hN i) j
  simp only [mulVec_add, add_dotProduct, dotProduct_add, quad_single, h]
  ring

theorem quad_conj (L N : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (L * N * Lᵀ) *ᵥ v = (Lᵀ *ᵥ v) ⬝ᵥ N *ᵥ (Lᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

variable {A G : Matrix ι ι ℝ} {E : ℝ → Matrix ι ι ℝ}

/-- 2.3: every entry of `E` is integrable on `[0,T]`. -/
theorem ErrorFamily.mInt (hE : ErrorFamily A G E) {T : ℝ} (hT : 0 ≤ T) : MInt E 0 T := by
  set N : ℝ → Matrix ι ι ℝ := fun t => Phi A (-t) * (Gram A G t - E t) * (Phi A (-t))ᵀ with hN
  have hNs : ∀ t, 0 ≤ t → (N t)ᵀ = N t := fun t ht => symm_of_psd (PSD_conj (hE.le_gram t ht) _)
  have hmono : ∀ v : ι → ℝ, MonotoneOn (fun t => v ⬝ᵥ N t *ᵥ v) (Set.uIcc 0 T) := by
    intro v s hs t ht hst
    rw [Set.uIcc_of_le hT] at hs ht
    obtain ⟨h, rfl⟩ : ∃ h, t = s + h := ⟨t - s, by ring⟩
    have hh : 0 ≤ h := by linarith
    have e1 : Gram A G (s + h) - E (s + h) = Phi A h * (Gram A G s - E s) * (Phi A h)ᵀ
        + (Phi A h * E s * (Phi A h)ᵀ + Gram A G h - E (s + h)) := by
      rw [Gram_add, Matrix.mul_sub, Matrix.sub_mul]; abel
    have e2 : Phi A (-(s + h)) * Phi A h = Phi A (-s) := by
      rw [← Phi_add]; congr 1; ring
    have e3 : N (s + h) = N s + Phi A (-(s + h)) *
        (Phi A h * E s * (Phi A h)ᵀ + Gram A G h - E (s + h)) * (Phi A (-(s + h)))ᵀ := by
      simp only [hN]
      rw [e1, Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [← e2, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h4 := (PSD_conj (hE.step s h hs.1 hh) (Phi A (-(s + h)))).dotProduct_mulVec_nonneg v
    rw [star_trivial] at h4
    simp only [e3, add_mulVec, dotProduct_add]
    linarith
  have hNi : MInt N 0 T := by
    intro i j
    have h1 := (((hmono (Pi.single i 1 + Pi.single j 1)).intervalIntegrable (μ := volume)).sub
      ((hmono (Pi.single i 1)).intervalIntegrable (μ := volume))).sub
      ((hmono (Pi.single j 1)).intervalIntegrable (μ := volume))
    refine (h1.const_mul (1 / 2)).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    exact (polar (hNs t ht.1.le) i j).symm
  have hEq : ∀ t, E t = Gram A G t - Phi A t * N t * (Phi A t)ᵀ := by
    intro t
    have : Phi A t * N t * (Phi A t)ᵀ = Gram A G t - E t := by
      simp only [hN]
      calc _ = (Phi A t * Phi A (-t)) * (Gram A G t - E t) * (Phi A t * Phi A (-t))ᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Phi_mul_neg]; simp
    rw [this]; abel
  intro i j
  have h2 : IntervalIntegrable (fun t => ∑ k, ∑ l, (Phi A t i k * Phi A t j l) * N t k l)
      volume 0 T :=
    ii_sum fun k => ii_sum fun l => (hNi k l).continuousOn_mul
      (((continuous_Phi A).matrix_elem i k).mul ((continuous_Phi A).matrix_elem j l)).continuousOn
  have h3 := (((continuous_Gram A G).matrix_elem i j).intervalIntegrable (μ := volume) 0 T).sub h2
  refine h3.congr ?_
  intro t _
  have h5 := congrFun (congrFun (hEq t) i) j
  rw [Matrix.sub_apply, lr_eq'] at h5
  exact h5.symm

theorem avg_eq (E : ℝ → Matrix ι ι ℝ) (T : ℝ) : avg E T = T⁻¹ • mint E 0 T := by
  ext i j; simp [avg, mint]

theorem quad_avg {T : ℝ} (h : MInt E 0 T) (v : ι → ℝ) :
    v ⬝ᵥ avg E T *ᵥ v = T⁻¹ * ∫ t in (0 : ℝ)..T, v ⬝ᵥ E t *ᵥ v := by
  rw [avg_eq, smul_mulVec, dotProduct_smul, quad_mint h, smul_eq_mul]

theorem ErrorFamily.avg_psd (hE : ErrorFamily A G E) {T : ℝ} (hT : 0 ≤ T) :
    (avg E T).PosSemidef := by
  rw [avg_eq]
  exact (mint_psd hT (hE.mInt hT) fun s hs => hE.nonneg s hs.1).smul (inv_nonneg.2 hT)

/-- 2.2 integrated over `[0, T-h]` and divided by `T` (first half of 6.1). -/
theorem ErrorFamily.avg_step (hE : ErrorFamily A G E) {T h : ℝ} (hh : 0 ≤ h) (hhT : h ≤ T)
    (hT : 0 < T) (v : ι → ℝ) :
    v ⬝ᵥ avg E T *ᵥ v ≤ T⁻¹ * (∫ t in (0 : ℝ)..h, v ⬝ᵥ E t *ᵥ v)
      + v ⬝ᵥ (Phi A h * avg E T * (Phi A h)ᵀ + Gram A G h) *ᵥ v := by
  set w := (Phi A h)ᵀ *ᵥ v with hw
  have qn : ∀ x : ι → ℝ, ∀ t, 0 ≤ t → 0 ≤ x ⬝ᵥ E t *ᵥ x := fun x t ht => by
    simpa using (hE.nonneg t ht).dotProduct_mulVec_nonneg x
  have qi : ∀ x : ι → ℝ, ∀ a b, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun t => x ⬝ᵥ E t *ᵥ x) volume a b := fun x a b ha hb =>
    ((hE.mInt ha).quad x x).symm.trans ((hE.mInt hb).quad x x)
  have hq0 : 0 ≤ v ⬝ᵥ Gram A G h *ᵥ v := by
    have h1 := (hE.nonneg h hh).add (hE.le_gram h hh)
    rw [add_sub_cancel] at h1
    simpa using h1.dotProduct_mulVec_nonneg v
  have h1 : ∫ t in h..T, v ⬝ᵥ E t *ᵥ v
      ≤ ∫ s in (0 : ℝ)..(T - h), (w ⬝ᵥ E s *ᵥ w + v ⬝ᵥ Gram A G h *ᵥ v) := by
    have e := intervalIntegral.integral_comp_add_right (a := 0) (b := T - h)
      (fun t => v ⬝ᵥ E t *ᵥ v) h
    rw [zero_add, sub_add_cancel] at e
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) ?_
      ((qi w 0 (T - h) le_rfl (by linarith)).add intervalIntegrable_const) fun s hs => ?_
    · have := (qi v h T hh hT.le).comp_add_right h
      simpa using this
    · have := (hE.step s h hs.1 hh).dotProduct_mulVec_nonneg v
      rw [star_trivial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, quad_conj] at this
      linarith
  rw [intervalIntegral.integral_add (qi w 0 (T - h) le_rfl (by linarith)) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 : ∫ s in (0 : ℝ)..(T - h), w ⬝ᵥ E s *ᵥ w ≤ ∫ s in (0 : ℝ)..T, w ⬝ᵥ E s *ᵥ w := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (qi w 0 (T - h) le_rfl (by linarith))
      (qi w (T - h) T (by linarith) hT.le)]
    have := intervalIntegral.integral_nonneg (μ := volume) (show T - h ≤ T by linarith)
      fun s hs => qn w s (by linarith [hs.1])
    linarith
  have h3 := intervalIntegral.integral_add_adjacent_intervals (qi v 0 h le_rfl hh)
    (qi v h T hh hT.le)
  have h4 : (T - h) * (v ⬝ᵥ Gram A G h *ᵥ v) ≤ T * (v ⬝ᵥ Gram A G h *ᵥ v) :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  rw [add_mulVec, dotProduct_add, quad_conj, quad_avg (hE.mInt hT.le), quad_avg (hE.mInt hT.le),
    ← h3]
  have h5 : (∫ t in (0 : ℝ)..h, v ⬝ᵥ E t *ᵥ v) + ∫ t in h..T, v ⬝ᵥ E t *ᵥ v
      ≤ (∫ t in (0 : ℝ)..h, v ⬝ᵥ E t *ᵥ v) + (∫ s in (0 : ℝ)..T, w ⬝ᵥ E s *ᵥ w)
        + T * (v ⬝ᵥ Gram A G h *ᵥ v) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hT.le)
  refine h6.trans (le_of_eq ?_)
  field_simp
  ring

end TSUM
