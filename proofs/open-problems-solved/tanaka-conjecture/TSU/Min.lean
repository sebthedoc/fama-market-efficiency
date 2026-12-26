import TSU.Main

/-!
# The infima are attained

The paper writes `min` in the definitions of `R(D)` and `R*(D)`. The statement `Conjecture1` uses
infima. Here: for every `D > 0` there is one linear sensor, with `(A, C)` detectable and distortion
at most `D`, whose rate is `R(D)`; it belongs to the class GCR and its rate is also `R*(D)`.
-/

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set Filter TSUM
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

section Matrices
variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- the affine bound is below the objective -/
theorem ell_le_rate {P S : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hS : S.PosDef) :
    ell A B P S ≤ rate A B S := by
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have uS := pd_unit hS
  have h1 := PSD_conj hS.posSemidef (S⁻¹ - P⁻¹)
  rw [transpose_sub, pd_symm hS.inv, pd_symm hP.inv] at h1
  have h2 := trace_mul_nonneg hG h1
  have e : B * Bᵀ * ((S⁻¹ - P⁻¹) * S * (S⁻¹ - P⁻¹))
      = B * Bᵀ * S⁻¹ - B * Bᵀ * P⁻¹ - (B * Bᵀ * P⁻¹ - B * Bᵀ * P⁻¹ * S * P⁻¹) := by
    have e1 : (S⁻¹ - P⁻¹) * S = 1 - P⁻¹ * S := by rw [Matrix.sub_mul, nonsing_inv_mul _ uS]
    have e2 : P⁻¹ * S * S⁻¹ = P⁻¹ := mul_nonsing_inv_cancel_right _ _ uS
    rw [e1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub (P⁻¹ * S), e2]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [e, trace_sub, trace_sub, trace_sub] at h2
  have t1 : (B * Bᵀ * S⁻¹).trace = (S⁻¹ * (B * Bᵀ)).trace := trace_mul_comm _ _
  have t2 : (B * Bᵀ * P⁻¹).trace = (P⁻¹ * (B * Bᵀ)).trace := trace_mul_comm _ _
  have t3 : (B * Bᵀ * P⁻¹ * S * P⁻¹).trace = (P⁻¹ * (B * Bᵀ) * P⁻¹ * S).trace := by
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [rate, ← rateG_input, rateG, ell]
  linarith

theorem isClosed_psd : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have e : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef}
      = {M | Mᵀ = M} ∩ ⋂ v : Fin n → ℝ, {M | 0 ≤ v ⬝ᵥ M *ᵥ v} := by
    ext M
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨h.isHermitian, fun v => by simpa using h.dotProduct_mulVec_nonneg v⟩
    · rintro ⟨h1, h2⟩
      exact PosSemidef.of_dotProduct_mulVec_nonneg h1 fun v => by simpa using h2 v
  rw [e]
  refine (isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const ?_)
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

/-- the matrix programme has a minimiser -/
theorem exists_min (hc : Controllable A B) {D : ℝ} (hD : 0 < D) :
    ∃ S, Feasible A (B * Bᵀ) D S ∧ rate A B S ≤ value A (B * Bᵀ) D := by
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨S₀, h₀⟩ := feasible_nonempty hG hc.ctrb hD
  have h1 : ∀ k : ℕ, ∃ S, Feasible A (B * Bᵀ) D S ∧
      rate A B S < value A (B * Bᵀ) D + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : value A (B * Bᵀ) D < value A (B * Bᵀ) D + 1 / ((k : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ h₀⟩ hlt
    refine ⟨S, hS, ?_⟩
    rw [rate, ← rateG_input]; exact h
  choose s hs hr using h1
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Icc (-D) D :
      Set (Fin n → Fin n → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, (fun i j => s k i j : Fin n → Fin n → ℝ) ∈
      (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Icc (-D) D :
        Set (Fin n → Fin n → ℝ)) :=
    fun k i _ j _ => abs_le.1 ((abs_entry_le (hs k).1.posSemidef i j).trans (hs k).2.2)
  obtain ⟨S, -, φ, hφ, hlim⟩ := @IsCompact.tendsto_subseq (Fin n → Fin n → ℝ) _ _ _ _ hK hmem
  have hlim' : Tendsto (fun k => s (φ k)) atTop (𝓝 (S : Matrix (Fin n) (Fin n) ℝ)) := hlim
  have p1 : PosSemidef (S : Matrix (Fin n) (Fin n) ℝ) :=
    isClosed_psd.mem_of_tendsto hlim' (Eventually.of_forall fun k => (hs (φ k)).1.posSemidef)
  have c2 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => driftG A (B * Bᵀ) M := by
    unfold driftG
    exact ((continuous_const.matrix_mul continuous_id).add
      (continuous_id.matrix_mul continuous_const)).add continuous_const
  have p2 : PosSemidef (driftG A (B * Bᵀ) S) :=
    isClosed_psd.mem_of_tendsto ((c2.tendsto _).comp hlim')
      (Eventually.of_forall fun k => (hs (φ k)).2.1)
  have p3 : Matrix.trace S ≤ D :=
    le_of_tendsto ((continuous_id.matrix_trace.tendsto _).comp hlim')
      (Eventually.of_forall fun k => (hs (φ k)).2.2)
  have p4 : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef → ell A B P S ≤ value A (B * Bᵀ) D := by
    intro P hP
    have c3 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => ell A B P M := by
      unfold ell
      exact continuous_const.sub (continuous_const.mul
        (continuous_const.matrix_mul continuous_id).matrix_trace)
    have t : Tendsto (fun k => value A (B * Bᵀ) D + 1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (value A (B * Bᵀ) D + 0)) :=
      tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hφ.tendsto_atTop)
    rw [add_zero] at t
    exact le_of_tendsto_of_tendsto ((c3.tendsto _).comp hlim') t
      (Eventually.of_forall fun k => (ell_le_rate hP (hs (φ k)).1).trans (hr (φ k)).le)
  obtain ⟨p5, p6⟩ := posDef_of_ell_le hc p1 p2 p4
  exact ⟨S, ⟨p5, p2, p3⟩, p6⟩

end Matrices

universe u

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X : ℝ → Ω → Vec n} {A B S : Mat n}

/-- every feasible matrix gives one sensor with small distortion and small rate -/
theorem exists_sensor_rate (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hc : Controllable A B) (hX : IsSource P A B W X) {D : ℝ} (hS : S.PosDef)
    (hL : (drift A B S).PosSemidef) (hD : S.trace ≤ D) :
    ∃ (C : Mat n) (Y : ℝ → Ω → Vec n), Detectable A C ∧ IsSensor P C X V Y ∧
      distortion P X (estimate P X Y) ≤ ENNReal.ofReal D ∧
      infoRate P X (estimate P X Y) ≤ ENNReal.ofReal (rate A B S) := by
  obtain ⟨C, hC⟩ := exists_sensor hS hL
  have hY : IsSensor P C X V (sensor C X V) := sensor_isSensor hV hX
  have hτ : 0 ≤ (C * S * Cᵀ).trace := by
    have := hS.posSemidef.mul_mul_conjTranspose_same C
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.trace_nonneg
  have hr : rate A B S = (C * S * Cᵀ).trace / 2 := by rw [← half_trace_sensor hS hC]; ring
  refine ⟨C, sensor C X V, detectable_of_riccati hc hS hC, hY,
    distortion_le (hS.posSemidef.trace_nonneg.trans hD) fun t ht =>
      (error_le hW hV hI hX hY hS.posSemidef hC ht).trans (ENNReal.ofReal_le_ofReal hD), ?_⟩
  rw [hr]
  refine limsup_div_le (f := fun T => info P X (estimate P X (sensor C X V)) T) (by positivity)
    fun T hT => ?_
  refine (info_estimate_le hX.measurable (measurable_sensor hV hX) T).trans ?_
  rw [← mul_div_assoc]
  refine klDiv_paths hW hV hI hX (measurable_sensor hV hX) sensor_observes hT.le hτ
    fun ε hε => ?_
  obtain ⟨c, hc0, H⟩ := filter_norm hW hV hI hX hY hS.posSemidef hC T C
  obtain ⟨r, r0, r1, hr⟩ := small_step hc0 hε
  refine ⟨r ^ 2, pow_pos r0 2, fun t mono t0 tT step => ⟨fun j y => filt A C (S * Cᵀ) t y j,
    fun j => filt_measurable _ t j, fun j y y' h => filt_congr h, fun j s hs => ?_⟩⟩
  obtain ⟨h1, h2⟩ := H t r t0 mono tT r0 r1 step j s hs
  exact ⟨h1, h2.trans (by linarith)⟩

/-- **Both minima are attained, by the same linear sensor.** -/
theorem min_attained (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hc : Controllable A B) (hX : IsSource P A B W X) {D : ℝ} (hD : 0 < D) :
    ∃ (C : Mat n) (Y : ℝ → Ω → Vec n), Detectable A C ∧ IsSensor P C X V Y ∧
      (∃ M N J, IsGCR F P X V Y M N J) ∧
      distortion P X (estimate P X Y) ≤ ENNReal.ofReal D ∧
      infoRate P X (estimate P X Y) = R P A X V D ∧
      infoRate P X (estimate P X Y) = Rstar F P X V D := by
  obtain ⟨S, hS, hr⟩ := exists_min hc hD
  obtain ⟨C, Y, h1, h2, h3, h4⟩ := exists_sensor_rate hW hV hI hc hX hS.1 hS.2.1 hS.2.2
  have h5 : infoRate P X (estimate P X Y) ≤ Rstar F P X V D :=
    (h4.trans (ENNReal.ofReal_le_ofReal hr)).trans (value_le_Rstar hW hV hX hc hD)
  have h6 : R P A X V D ≤ infoRate P X (estimate P X Y) :=
    iInf_le_of_le C (iInf_le_of_le h1 (iInf_le_of_le Y (iInf_le_of_le h2 (iInf_le_of_le h3 le_rfl))))
  have h7 := Rstar_le_R (A := A) hV hX D
  exact ⟨C, Y, h1, h2, ⟨_, _, _, h2.isGCR hV hX⟩, h3,
    le_antisymm (h5.trans h7) h6, le_antisymm h5 (h7.trans h6)⟩

end TSU

#print axioms TSU.min_attained
