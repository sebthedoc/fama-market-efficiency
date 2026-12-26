import TSUM.Phi
import TSUM.Psd

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # `Q_h`: 1.1, 1.2, semigroup law, derivative at 0 -/

theorem Gram_eq (A G : Matrix ι ι ℝ) (h : ℝ) :
    Gram A G h = mint (fun s => Phi A s * G * (Phi A s)ᵀ) 0 h := rfl

theorem Gram_zero (A G : Matrix ι ι ℝ) : Gram A G 0 = 0 := by
  ext i j; simp [Gram]

theorem hasDerivAt_Gram (A G : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun h => Gram A G h i j) ((Phi A t * G * (Phi A t)ᵀ) i j) t := by
  have hc := (continuous_conj A G).matrix_elem i j
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_Gram (A G : Matrix ι ι ℝ) : Continuous (Gram A G) :=
  continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_Gram A G t i j).continuousAt

/-- 1.2: `A Q_h + Q_h Aᵀ + G = e^{hA} G e^{hAᵀ}`. -/
theorem lyap_Gram (A G : Matrix ι ι ℝ) (h : ℝ) :
    driftG A G (Gram A G h) = Phi A h * G * (Phi A h)ᵀ := by
  have hc := continuous_conj A G
  have e1 : A * Gram A G h = mint (fun s => A * (Phi A s * G * (Phi A s)ᵀ)) 0 h := by
    have := lr_mint (hc.mInt 0 h) A 1
    simpa only [Matrix.mul_one, ← Gram_eq] using this
  have e2 : Gram A G h * Aᵀ = mint (fun s => (Phi A s * G * (Phi A s)ᵀ) * Aᵀ) 0 h := by
    have := lr_mint (hc.mInt 0 h) 1 Aᵀ
    simpa only [Matrix.one_mul, ← Gram_eq] using this
  have c1 : Continuous fun s => A * (Phi A s * G * (Phi A s)ᵀ) := continuous_const.matrix_mul hc
  have c2 : Continuous fun s => (Phi A s * G * (Phi A s)ᵀ) * Aᵀ := hc.matrix_mul continuous_const
  ext i j
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun t _ => hasDerivAt_conj A G t i j) (((c1.add c2).mInt 0 h) i j)
  simp only [Matrix.add_apply] at h1
  rw [intervalIntegral.integral_add (c1.mInt 0 h i j) (c2.mInt 0 h i j)] at h1
  rw [driftG, e1, e2]
  simp only [Matrix.add_apply, mint, Matrix.of_apply]
  rw [h1]
  simp [Phi_zero]

theorem lyap_Gram_psd (A : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (h : ℝ) :
    (driftG A G (Gram A G h)).PosSemidef := by
  rw [lyap_Gram]; exact PSD_conj hG _

/-- semigroup law `Q_{s+h} = Φ_h Q_s Φ_hᵀ + Q_h`. -/
theorem Gram_add (A G : Matrix ι ι ℝ) (s h : ℝ) :
    Gram A G (s + h) = Phi A h * Gram A G s * (Phi A h)ᵀ + Gram A G h := by
  have hc := continuous_conj A G
  rw [Gram_eq A G s, lr_mint (hc.mInt 0 s)]
  ext i j
  have hc' := hc.matrix_elem i j
  simp only [Matrix.add_apply, mint, Matrix.of_apply, Gram]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc'.intervalIntegrable 0 h)
    (hc'.intervalIntegrable h (s + h)), add_comm]
  congr 1
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := s)
    (fun u => (Phi A u * G * (Phi A u)ᵀ) i j) h
  rw [zero_add] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [add_comm u h, Phi_add, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem mint_psd {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b) (h : MInt F a b)
    (hp : ∀ s ∈ Set.Icc a b, (F s).PosSemidef) : (mint F a b).PosSemidef := by
  refine (psd_iff ?_).2 fun x => ?_
  · ext i j
    simp only [mint, Matrix.transpose_apply, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab] at hs
    exact congrFun (congrFun (symm_of_psd (hp s hs)) i) j
  · rw [quad_mint h]
    exact intervalIntegral.integral_nonneg hab fun s hs =>
      (psd_iff (symm_of_psd (hp s hs))).1 (hp s hs) x

theorem Gram_psd (A : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {h : ℝ} (hh : 0 ≤ h) :
    (Gram A G h).PosSemidef :=
  mint_psd hh ((continuous_conj A G).mInt 0 h) fun _ _ => PSD_conj hG _

/-- 1.1: `Q_h ≻ 0` for a controllable pair. -/
theorem Gram_posDef {A G : Matrix ι ι ℝ} (hG : G.PosSemidef) (hc : Ctrb A G) {h : ℝ} (hh : 0 < h) :
    (Gram A G h).PosDef := by
  have hK := continuous_conj A G
  have hP := Gram_psd A hG hh.le
  refine hP.posDef_iff_mulVec_injective.2 fun x y hxy => ?_
  have h0 : Gram A G h *ᵥ (x - y) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hxy
  rw [← sub_eq_zero]
  set v := x - y with hv
  -- the integrand vanishes on `(0,h)`
  have hi : ∫ s in (0 : ℝ)..h, v ⬝ᵥ (Phi A s * G * (Phi A s)ᵀ) *ᵥ v = 0 := by
    rw [← quad_mint (hK.mInt 0 h), ← Gram_eq, h0, dotProduct_zero]
  have hcq : Continuous fun s => v ⬝ᵥ (Phi A s * G * (Phi A s)ᵀ) *ᵥ v :=
    continuous_const.dotProduct (hK.matrix_mulVec continuous_const)
  have hnn : ∀ s, 0 ≤ v ⬝ᵥ (Phi A s * G * (Phi A s)ᵀ) *ᵥ v := fun s => by
    simpa using (PSD_conj hG (Phi A s)).dotProduct_mulVec_nonneg v
  have hz : ∀ s ∈ Set.Ioo 0 h, G *ᵥ (Phi Aᵀ s *ᵥ v) = 0 := by
    intro s hs
    have h1 : v ⬝ᵥ (Phi A s * G * (Phi A s)ᵀ) *ᵥ v = 0 := by
      by_contra hne
      have := intervalIntegral.integral_pos hh hcq.continuousOn (fun u _ => hnn u)
        ⟨s, ⟨hs.1.le, hs.2.le⟩, lt_of_le_of_ne (hnn s) (Ne.symm hne)⟩
      exact this.ne' hi
    rw [← Phi_transpose]
    refine hG.dotProduct_mulVec_zero_iff.1 ?_
    rw [star_trivial, ← h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v,
      ← mulVec_transpose]
  -- differentiate again and again
  have hk : ∀ k : ℕ, ∀ s ∈ Set.Ioo 0 h, G *ᵥ ((Aᵀ ^ k) *ᵥ (Phi Aᵀ s *ᵥ v)) = 0 := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      intro s hs
      ext i
      have hd : HasDerivAt (fun u => (G *ᵥ ((Aᵀ ^ k) *ᵥ (Phi Aᵀ u *ᵥ v))) i)
          ((G *ᵥ ((Aᵀ ^ (k + 1)) *ᵥ (Phi Aᵀ s *ᵥ v))) i) s := by
        open scoped Matrix.Norms.Operator in
        have h1 := (hasDerivAt_Phi Aᵀ s).const_mul (G * Aᵀ ^ k)
        have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (hasDerivAt_entry h1 i j).mul_const (v j)
        have e : ∀ N : Matrix ι ι ℝ, (G *ᵥ ((Aᵀ ^ k) *ᵥ (N *ᵥ v))) i
            = ∑ j, (G * Aᵀ ^ k * N) i j * v j := by
          intro N; rw [mulVec_mulVec, mulVec_mulVec]; rfl
        have e' : (G *ᵥ ((Aᵀ ^ (k + 1)) *ᵥ (Phi Aᵀ s *ᵥ v))) i
            = ∑ j, (G * Aᵀ ^ k * (Aᵀ * Phi Aᵀ s)) i j * v j := by
          rw [← e, pow_succ, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
          simp only [Matrix.mul_assoc]
        rw [e', show (fun u => (G *ᵥ ((Aᵀ ^ k) *ᵥ (Phi Aᵀ u *ᵥ v))) i)
          = fun u => ∑ j, (G * Aᵀ ^ k * Phi Aᵀ u) i j * v j from funext fun u => e _]
        exact h2
      have h3 : (fun u => (G *ᵥ ((Aᵀ ^ k) *ᵥ (Phi Aᵀ u *ᵥ v))) i) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        rw [ih u hu]; rfl
      exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h3)
  have hw := hc _ fun k => hk k (h / 2) ⟨by linarith, by linarith⟩
  calc v = (Phi Aᵀ (-(h / 2)) * Phi Aᵀ (h / 2)) *ᵥ v := by rw [Phi_neg_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hw, mulVec_zero]

/-- the flow `S ↦ Φ_h S Φ_hᵀ + Q_h` has derivative `A S + S Aᵀ + G` at `h = 0` -/
theorem flow_tendsto (A G S : Matrix ι ι ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • (Phi A h * S * (Phi A h)ᵀ + Gram A G h - S)) (𝓝[>] 0)
      (𝓝 (driftG A G S)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 := (hasDerivAt_conj A S 0 i j).add (hasDerivAt_Gram A G 0 i j)
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  simpa [Phi_zero, Gram_zero, driftG] using h2

end TSUM
