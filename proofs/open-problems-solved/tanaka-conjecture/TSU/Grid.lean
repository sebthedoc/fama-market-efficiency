import TSU.Scheme
import TSU.Finite
import TSUM.Ell

/-!
# Layer (d3): the bound (5.1) for one grid
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM InformationTheory
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W X Y : ℝ → Ω → Vec n} {A B : Mat n}

theorem integrable_logN (S : Mat n) {c y : Ω → Vec n} (h : MemLp (fun ω => y ω - c ω) 2 P) :
    Integrable (fun ω => logN S (c ω) (y ω)) P := by
  unfold logN
  exact (integrable_const _).sub ((integrable_quad S⁻¹ h).const_mul _)

theorem integral_logN (S : Mat n) {c y : Ω → Vec n} (h : MemLp (fun ω => y ω - c ω) 2 P) :
    ∫ ω, logN S (c ω) (y ω) ∂P = -((n : ℝ) / 2) * log (2 * π) - (1 / 2) * log S.det
      - (1 / 2) * (S⁻¹ * sec P (fun ω => y ω - c ω)).trace := by
  unfold logN
  rw [integral_sub (integrable_const _) ((integrable_quad S⁻¹ h).const_mul _), integral_const_mul,
    integral_quad _ h]
  simp

/-- data processing: finitely many times carry no more information than the whole paths -/
theorem klDiv_samples_le (hX : ∀ t, Measurable (X t)) {Z : ℝ → Ω → Vec n}
    (hZ : ∀ t, Measurable (Z t)) {T : ℝ} (τ : ℕ → ℝ) (hτ : ∀ j, τ j ∈ Icc (0 : ℝ) T) :
    klDiv (P.map fun ω => ((fun j => X (τ j) ω), (fun j => Z (τ j) ω)))
      ((P.map fun ω j => X (τ j) ω).prod (P.map fun ω j => Z (τ j) ω)) ≤ info P X Z T := by
  set φ : (Icc (0 : ℝ) T → Vec n) → ℕ → Vec n := fun p j => p ⟨τ j, hτ j⟩ with hφ
  have mφ : Measurable φ := Measurable.of_eval fun j => measurable_pi_apply _
  have mX : Measurable (path T X) := Measurable.of_eval fun t => hX t
  have mZ : Measurable (path T Z) := Measurable.of_eval fun t => hZ t
  have := Measure.isProbabilityMeasure_map_iff (μ := P) mX.aemeasurable |>.2 inferInstance
  have := Measure.isProbabilityMeasure_map_iff (μ := P) mZ.aemeasurable |>.2 inferInstance
  have h := klDiv_map_le (μ := P.map fun ω => (path T X ω, path T Z ω))
    (ν := (P.map (path T X)).prod (P.map (path T Z))) (g := Prod.map φ φ) (mφ.prodMap mφ)
  rw [Measure.map_map (mφ.prodMap mφ) (mX.prodMk mZ), ← Measure.map_prod_map _ _ mφ mφ,
    Measure.map_map mφ mX, Measure.map_map mφ mZ] at h
  exact h

/-- **(5.1)** for the grid `θ + (j+1) δ`, `j = 0, …, m`. -/
theorem bound51 (hW : IsWiener F P W) (hX : IsSource P A B W X) (hc : Ctrb A (B * Bᵀ))
    (hY : Causal F P Y) {S : Mat n} (hS : S.PosDef) {δ θ T : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ)
    (hT : 0 < T) {m : ℕ} (hm : θ + (m + 1) * δ ≤ T) :
    ENNReal.ofReal ((1 / 2) * log (Gram A (B * Bᵀ) (θ + δ)).det + (n : ℝ) / 2 - (n : ℝ) / 2 * log T
        - (errMat P X Y (θ + (m + 1) * δ)).trace / (2 * T)
        + ∑ j ∈ Finset.range m, elld A (B * Bᵀ) S δ (errMat P X Y (θ + ((j : ℝ) + 1) * δ)))
      ≤ info P X (estimate P X Y) T := by
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  set t : ℕ → ℝ := fun j => θ + ((j : ℝ) + 1) * δ with ht
  have t0 : ∀ j, 0 ≤ t j := fun j => by simp only [ht]; positivity
  have tm : Monotone t := monotone_nat_of_le_succ fun j => by simp only [ht]; push_cast; nlinarith
  have td : ∀ j, t (j + 1) - t j = δ := fun j => by simp only [ht]; push_cast; ring
  have tT : ∀ j ≤ m, t j ≤ T := fun j hj => (tm hj).trans hm
  set τ : ℕ → ℝ := fun j => t (min j m) with hτ
  have τle : ∀ j ≤ m, τ j = t j := fun j hj => by simp only [hτ, min_eq_left hj]
  have τ0 : ∀ j, 0 ≤ τ j := fun j => t0 _
  set w : ℕ → Ω → Vec n := fun j => noise A X (t j) (t (j + 1)) with hw
  set Z := estimate P X Y with hZ
  have mX := hX.measurable
  have mZ : ∀ t, Measurable (Z t) := estimate_meas hY.measurable
  have LX : ∀ {r}, 0 ≤ r → MemLp (X r) 2 P := fun hr => memLp_X hW hX hr
  have LZ : ∀ {r}, 0 ≤ r → MemLp (Z r) 2 P := fun hr => estimate_memLp (LX hr)
  have chain : Chain P (Gram A (B * Bᵀ) (t 0)) (Phi A δ) (Gram A (B * Bᵀ) δ) m
      (fun j => X (τ j)) w := by
    refine ⟨fun j => mX _, fun j => measurable_noise hX _ _, ?_, fun j hj => ?_, fun j _ => ?_,
      fun j hj => ?_⟩
    · have h1 := law_noise hW hX le_rfl (t0 0)
      rw [sub_zero] at h1
      rw [← h1, τle 0 (Nat.zero_le _)]
      exact Measure.map_congr (X_eq_noise hW hX _)
    · refine Eventually.of_forall fun ω => ?_
      change X (τ (j + 1)) ω = act (Phi A δ) (X (τ j) ω) + noise A X (t j) (t (j + 1)) ω
      rw [τle j hj.le, τle (j + 1) hj]
      simp only [noise, td]; abel
    · have h1 := law_noise hW hX (t0 j) (tm (Nat.le_succ j))
      rwa [td] at h1
    · refine indep_noise hW hX (t0 j) (tm (Nat.le_succ j)) ?_
      refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
      exact ((source_causal hW hX).known _ (τ0 _)).mono
        (Fbar_mono (tm ((min_le_left _ _).trans (min_le_right _ _)))) le_rfl
  have hS1 : (Gram A (B * Bᵀ) (t 0)).PosDef := Gram_posDef hG hc (by simp only [ht]; positivity)
  have hQ : (Gram A (B * Bᵀ) δ).PosSemidef := TSU.Gram_psd A B hδ.le
  have hV := Vmat_posDef A hG hS hδ.le
  have hU : (T • (1 : Mat n)).PosDef := PosDef.one.smul hT
  -- the vectors in the exponents
  have a0 : MemLp (fun ω => X (τ 0) ω - (0 : Vec n)) 2 P := by simpa using LX (τ0 0)
  have a1 : ∀ j, MemLp (fun ω => X (τ j) ω - Z (τ j) ω) 2 P := fun j => (LX (τ0 j)).sub (LZ (τ0 j))
  have a2 : ∀ j, MemLp (fun ω => X (τ (j + 1)) ω - act (Phi A δ) (Z (τ j) ω)) 2 P := fun j =>
    (LX (τ0 _)).sub (memLp_act _ (LZ (τ0 j)))
  have i0 := (integrable_logN (P := P) (Gram A (B * Bᵀ) (t 0)) (c := fun _ => 0) a0).neg
  have i1 : ∀ j ∈ Finset.range m, Integrable (fun ω => logN S (Z (τ j) ω) (X (τ j) ω)
      - logN (Vmat A (B * Bᵀ) S δ) (act (Phi A δ) (Z (τ j) ω)) (X (τ (j + 1)) ω)) P := fun j _ =>
    (integrable_logN S (a1 j)).sub (integrable_logN _ (a2 j))
  have i2 := integrable_logN (P := P) (T • (1 : Mat n)) (a1 m)
  have i3 := integrable_finsetSum _ i1
  have hint : Integrable (fun ω => logg (Gram A (B * Bᵀ) (t 0)) (Phi A δ) S
      (Phi A δ * S * (Phi A δ)ᵀ + Gram A (B * Bᵀ) δ) (T • (1 : Mat n)) m (fun j => X (τ j) ω)
      (fun j => Z (τ j) ω)) P := (i0.add i3).add i2
  have main := chain.le_klDiv (z := fun j => Z (τ j)) (fun j => mZ _) hS1 hQ hS hU hV hint
  refine le_trans (le_of_eq ?_)
    (main.trans (klDiv_samples_le mX mZ τ fun j => ⟨τ0 j, tT _ (min_le_right _ _)⟩))
  congr 1
  have e : ∫ ω, logg (Gram A (B * Bᵀ) (t 0)) (Phi A δ) S
      (Phi A δ * S * (Phi A δ)ᵀ + Gram A (B * Bᵀ) δ) (T • (1 : Mat n)) m (fun j => X (τ j) ω)
      (fun j => Z (τ j) ω) ∂P
      = -(∫ ω, logN (Gram A (B * Bᵀ) (t 0)) 0 (X (τ 0) ω) ∂P)
        + (∑ j ∈ Finset.range m, ((∫ ω, logN S (Z (τ j) ω) (X (τ j) ω) ∂P)
          - ∫ ω, logN (Vmat A (B * Bᵀ) S δ) (act (Phi A δ) (Z (τ j) ω)) (X (τ (j + 1)) ω) ∂P))
        + ∫ ω, logN (T • (1 : Mat n)) (Z (τ m) ω) (X (τ m) ω) ∂P := by
    have e1 := integral_add (i0.add i3) i2
    have e2 := integral_add i0 i3
    have e3 := integral_finsetSum _ i1
    have e4 : ∀ j ∈ Finset.range m, ∫ ω, (logN S (Z (τ j) ω) (X (τ j) ω)
      - logN (Vmat A (B * Bᵀ) S δ) (act (Phi A δ) (Z (τ j) ω)) (X (τ (j + 1)) ω)) ∂P
      = (∫ ω, logN S (Z (τ j) ω) (X (τ j) ω) ∂P)
          - ∫ ω, logN (Vmat A (B * Bᵀ) S δ) (act (Phi A δ) (Z (τ j) ω)) (X (τ (j + 1)) ω) ∂P :=
      fun j _ => integral_sub (integrable_logN S (a1 j)) (integrable_logN _ (a2 j))
    rw [Finset.sum_congr rfl e4] at e3
    have e5 : ∫ ω, -logN (Gram A (B * Bᵀ) (t 0)) 0 (X (τ 0) ω) ∂P
      = -∫ ω, logN (Gram A (B * Bᵀ) (t 0)) 0 (X (τ 0) ω) ∂P := integral_neg _
    rw [← e5, ← e3]
    exact e1.trans (congrArg₂ (· + ·) e2 rfl)
  rw [e, integral_logN (P := P) _ (c := fun _ => 0) a0, integral_logN _ (a1 m)]
  have b0 : sec P (fun ω => X (τ 0) ω - (0 : Vec n)) = Gram A (B * Bᵀ) (t 0) := by
    simp only [sub_zero]; rw [τle 0 (Nat.zero_le _)]; exact sec_X hW hX (t0 0)
  have b1 : ∀ j ≤ m, sec P (fun ω => X (τ j) ω - Z (τ j) ω) = errMat P X Y (t j) := fun j hj => by
    rw [τle j hj]; rfl
  have b2 : ∀ j < m, sec P (fun ω => X (τ (j + 1)) ω - act (Phi A δ) (Z (τ j) ω))
      = Phi A δ * errMat P X Y (t j) * (Phi A δ)ᵀ + Gram A (B * Bᵀ) δ := fun j hj => by
    have h := sec_predict hW hX hY (t0 j) (tm (Nat.le_succ j))
    rw [td] at h
    rw [τle j hj.le, τle (j + 1) hj]; exact h
  have b3 : ∑ j ∈ Finset.range m, ((∫ ω, logN S (Z (τ j) ω) (X (τ j) ω) ∂P)
          - ∫ ω, logN (Vmat A (B * Bᵀ) S δ) (act (Phi A δ) (Z (τ j) ω)) (X (τ (j + 1)) ω) ∂P)
      = ∑ j ∈ Finset.range m, elld A (B * Bᵀ) S δ (errMat P X Y (t j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [integral_logN _ (a1 j), integral_logN _ (a2 j), b1 j hj'.le, b2 j hj', elld]
    ring
  have u1 : IsUnit (Gram A (B * Bᵀ) (t 0)).det := pd_unit hS1
  have b4 : ((T • (1 : Mat n))⁻¹ * errMat P X Y (t m)).trace = (errMat P X Y (t m)).trace / T := by
    have : (T • (1 : Mat n))⁻¹ = T⁻¹ • (1 : Mat n) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hT.ne']; simp
    rw [this]; simp [div_eq_inv_mul]
  have b5 : log (T • (1 : Mat n)).det = n * log T := by simp [Matrix.det_smul]
  have b6 : t 0 = θ + δ := by simp [ht]
  rw [b3, b0, b1 m le_rfl, b4, b5, nonsing_inv_mul _ u1, trace_one, Fintype.card_fin, ← b6]
  simp only [ht]
  field_simp
  ring

end TSU
