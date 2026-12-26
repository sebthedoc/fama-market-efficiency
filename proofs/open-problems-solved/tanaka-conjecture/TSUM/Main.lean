import TSUM.ErrorFam
import TSUM.EllLimit
import TSUM.Programme

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! # Section 6 and the final theorem of the matrix layer -/

variable {A G : Matrix ι ι ℝ} {E : ℝ → Matrix ι ι ℝ}

/-- an entry of a positive semidefinite matrix is bounded by the trace -/
theorem abs_entry_le {N : Matrix ι ι ℝ} (hN : N.PosSemidef) (i j : ι) : |N i j| ≤ N.trace := by
  have hd : ∀ k, N k k ≤ N.trace := fun k =>
    Finset.single_le_sum (f := fun k => N k k) (fun l _ => hN.diag_nonneg) (Finset.mem_univ k)
  have hs : N j i = N i j := congrFun (congrFun (symm_of_psd hN) i) j
  have h1 := hN.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hN.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, quad_single, hs] at h1 h2
  rw [abs_le]
  constructor <;> linarith [hd i, hd j]

theorem continuous_quad (v : ι → ℝ) : Continuous fun N : Matrix ι ι ℝ => v ⬝ᵥ N *ᵥ v :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

/-- 6.1: a limit point `S` of the averages satisfies `A S + S Aᵀ + G ⪰ 0`. -/
theorem drift_limit (hG : G.PosSemidef) (hE : ErrorFamily A G E) {U : Filter ℝ} [U.NeBot]
    (hU : U ≤ atTop) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hlim : Tendsto (avg E) U (𝓝 S)) :
    (driftG A G S).PosSemidef := by
  have hsym : (driftG A G S)ᵀ = driftG A G S := by
    simp only [driftG, transpose_add, transpose_mul, transpose_transpose, symm_of_psd hS,
      symm_of_psd hG]
    abel
  refine (psd_iff hsym).2 fun v => ?_
  have h1 : ∀ h : ℝ, 0 < h →
      0 ≤ v ⬝ᵥ (h⁻¹ • (Phi A h * S * (Phi A h)ᵀ + Gram A G h - S)) *ᵥ v := by
    intro h hh
    have l1 := ((continuous_quad v).tendsto S).comp hlim
    have c2 : Continuous fun N : Matrix ι ι ℝ =>
        v ⬝ᵥ (Phi A h * N * (Phi A h)ᵀ + Gram A G h) *ᵥ v :=
      (continuous_quad v).comp (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).add continuous_const)
    have l2 := (c2.tendsto S).comp hlim
    have l3 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..h, v ⬝ᵥ E t *ᵥ v) U (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.mono_left hU).mul_const (∫ t in (0 : ℝ)..h, v ⬝ᵥ E t *ᵥ v)
      rwa [zero_mul] at this
    have h2 := le_of_tendsto_of_tendsto l1 (l3.add l2) (by
      filter_upwards [hU (eventually_ge_atTop h)] with T hT
      exact hE.avg_step hh.le hT (lt_of_lt_of_le hh hT) v)
    rw [zero_add] at h2
    rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hh.le) (sub_nonneg.2 h2)
  refine ge_of_tendsto (((continuous_quad v).tendsto _).comp (flow_tendsto A G S)) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using h1 h hh

/-- 6.2: (5.3) divided by `T` in the limit. -/
theorem elld_le_of_limit {P : Matrix ι ι ℝ} {δ c : ℝ} (hδ : 0 < δ)
    {U : Filter ℝ} [U.NeBot] (hU : U ≤ atTop) {S : Matrix ι ι ℝ} (hlim : Tendsto (avg E) U (𝓝 S))
    (h : ∀ᶠ T in U, rhs53 A G P δ T (avg E T) ≤ c * T) : elld A G P δ S ≤ c * δ := by
  have lf : Tendsto (fun T : ℝ => (⌊T / δ⌋₊ : ℝ) / T) U (𝓝 δ⁻¹) := by
    have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hδ)
    have h2 := (h1.mul_const δ⁻¹).mono_left hU
    rw [one_mul] at h2
    refine h2.congr fun T => ?_
    simp only [Function.comp, id]
    field_simp
  have li : Tendsto (fun T : ℝ => T⁻¹) U (𝓝 0) := tendsto_inv_atTop_zero.mono_left hU
  have ll : Tendsto (fun T : ℝ => Real.log T / T) U (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).mono_left hU
  have lm : Tendsto (fun T => (Mmat A G P δ * avg E T).trace) U (𝓝 (Mmat A G P δ * S).trace) :=
    ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto S).comp hlim
  have lt : Tendsto (fun T => (avg E T).trace) U (𝓝 S.trace) :=
    (continuous_id.matrix_trace.tendsto S).comp hlim
  have L := ((((lf.sub (li.const_mul 2)).mul_const (elld A G P δ 0)).sub
    (lm.const_mul (1 / (2 * δ)))).add
    (li.mul_const ((1 / 2) * Real.log (Gram A G δ).det + (Fintype.card ι : ℝ) / 2))).sub
    ((ll.const_mul ((Fintype.card ι : ℝ) / 2)).add ((li.mul lt).mul_const (1 / (2 * δ))))
  have h2 := le_of_tendsto L (b := c) (by
    filter_upwards [h, hU (eventually_gt_atTop 0)] with T hT hT0
    have h3 := mul_le_mul_of_nonneg_left hT (inv_nonneg.2 hT0.le)
    rw [show T⁻¹ * (c * T) = c by field_simp] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [rhs53]
    field_simp
    ring)
  rw [elld_affine]
  have h4 := mul_le_mul_of_nonneg_right h2 hδ.le
  refine le_trans (le_of_eq ?_) h4
  field_simp
  ring

/-- **Matrix layer, final theorem.** `E` is a family of error matrices with 2.2 and 2.4, `I T` the
information up to time `T`, bounded from below by (5.3) for every test matrix `P ≻ 0` and every step
`δ`. If the time average of `tr E` is asymptotically at most `D`, then the lower limit of `I T / T`
is at least the value of the programme. -/
theorem value_le_liminf (hG : G.PosSemidef) (hc : Ctrb A G) {D : ℝ} (hD : 0 < D)
    (hE : ErrorFamily A G E) (I : ℝ → EReal)
    (h53 : ∀ (P : Matrix ι ι ℝ) (δ T : ℝ), P.PosDef → 0 < δ → 3 * δ < T →
      ((rhs53 A G P δ T (avg E T) : ℝ) : EReal) ≤ I T)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, (avg E T).trace ≤ D + ε) :
    ((value A G D : ℝ) : EReal) ≤ liminf (fun T : ℝ => I T / (T : EReal)) atTop := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hf : ∃ᶠ T : ℝ in atTop, T ∈ {T : ℝ | I T / (T : EReal) < c} := frequently_lt_of_liminf_lt
    (by isBoundedDefault) hc1
  have : NeBot (atTop ⊓ 𝓟 {T : ℝ | I T / (T : EReal) < c}) := frequently_mem_iff_neBot.1 hf
  set U := Ultrafilter.of (atTop ⊓ 𝓟 {T : ℝ | I T / (T : EReal) < c})
  have hUF : (U : Filter ℝ) ≤ atTop ⊓ 𝓟 {T : ℝ | I T / (T : EReal) < c} := Ultrafilter.of_le _
  have hU : (U : Filter ℝ) ≤ atTop := hUF.trans inf_le_left
  have hUc : ∀ᶠ T in (U : Filter ℝ), I T / (T : EReal) < c :=
    hUF (mem_inf_of_right (mem_principal_self _))
  -- compactness
  have hK : IsCompact {N : Matrix ι ι ℝ | ∀ i j, N i j ∈ Set.Icc (-(D + 1)) (D + 1)} := by
    have h1 : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
        Set.Icc (-(D + 1)) (D + 1)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have e : {N : Matrix ι ι ℝ | ∀ i j, N i j ∈ Set.Icc (-(D + 1)) (D + 1)}
        = (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Set.Icc (-(D + 1)) (D + 1)) :=
      Set.ext fun N => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [e]; exact h1
  have hmem : ∀ᶠ T in (U : Filter ℝ),
      avg E T ∈ {N : Matrix ι ι ℝ | ∀ i j, N i j ∈ Set.Icc (-(D + 1)) (D + 1)} := by
    filter_upwards [hU (hd 1 one_pos), hU (eventually_ge_atTop 0)] with T h1 h2 i j
    exact abs_le.1 ((abs_entry_le (hE.avg_psd h2) i j).trans h1)
  obtain ⟨S, -, hS⟩ := hK.ultrafilter_le_nhds' (U.map (avg E)) hmem
  have hlim : Tendsto (avg E) (U : Filter ℝ) (𝓝 S) := hS
  have hSpsd : S.PosSemidef := by
    have hsym : Sᵀ = S := by
      refine tendsto_nhds_unique ((continuous_id.matrix_transpose.tendsto S).comp hlim)
        (hlim.congr' ?_)
      filter_upwards [hU (eventually_ge_atTop 0)] with T hT
      exact (symm_of_psd (hE.avg_psd hT)).symm
    refine (psd_iff hsym).2 fun v => ge_of_tendsto (((continuous_quad v).tendsto S).comp hlim) ?_
    filter_upwards [hU (eventually_ge_atTop 0)] with T hT
    simpa using (hE.avg_psd hT).dotProduct_mulVec_nonneg v
  have hSD : S.trace ≤ D := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto ((continuous_id.matrix_trace.tendsto S).comp hlim) (hU (hd ε hε))
  have hb : ∀ P : Matrix ι ι ℝ, P.PosDef →
      A.trace + (P⁻¹ * G).trace - (1 / 2) * (P⁻¹ * G * P⁻¹ * S).trace ≤ c := by
    intro P hP
    refine elld_limit A hG hP S fun δ hδ => elld_le_of_limit hδ hU hlim ?_
    filter_upwards [hUc, hU (eventually_gt_atTop (3 * δ)), hU (eventually_gt_atTop 0)]
      with T h1 h2 h3
    have h4 := h53 P δ T hP hδ h2
    have h5 := (EReal.div_lt_iff (by exact_mod_cast h3) (EReal.coe_ne_top T)).1 h1
    have h6 := h4.trans h5.le
    exact_mod_cast h6
  have := value_le_of_bounds hG hc hD hSpsd (drift_limit hG hE hU hSpsd hlim) hSD hb
  exact absurd (EReal.coe_lt_coe_iff.1 hc2) (not_lt.2 this)

/-- `G = B Bᵀ`: the usual form of controllability gives `Ctrb`. -/
theorem ctrb_of_input {κ : Type*} [Fintype κ] {B : Matrix ι κ ℝ}
    (h : ∀ v : ι → ℝ, (∀ k : ℕ, Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ v) = 0) → v = 0) : Ctrb A (B * Bᵀ) := by
  refine fun v hv => h v fun k => ?_
  have h1 := hv k
  set w := (Aᵀ ^ k) *ᵥ v
  have h2 : (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = 0 := by
    have : w ⬝ᵥ (B * Bᵀ) *ᵥ w = 0 := by rw [h1, dotProduct_zero]
    rwa [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at this
  exact dotProduct_self_eq_zero.1 h2

end TSUM

#print axioms TSUM.value_le_liminf
#print axioms TSUM.ctrb_of_input
