/-
LawIVBridge.lean

The price-process equilibrium of `LawIVPriceProcess` is exactly the equilibrium
`LawIV.IsEquil` that the existing module `LawIVGameLink` takes as its starting
definition (restricted to symmetric profiles, which `equil_iff` shows is no
restriction there). `LawIVGameLink.lean` here is an unchanged copy.
-/
import LawIVPriceProcess
import LawIVGameLink

namespace LawIVBridge

open Real LawIVPriceProcess

theorem isEquil_iff {S a σ k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ) {N : ℕ}
    (hN : 0 < N) (b V : ℝ) :
    (0 < b ∧ LawIVPriceProcess.IsEquil S a σ k N b (b * √(V / (2 * k))) V
        (LawIV.lam S a σ V)) ↔
      LawIV.IsEquil S a k σ (fun _ : Fin N => b) V := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨h2k, hA, hfoc, -, hb, -, -⟩ := equil_conditions ha hk hσ hN h
    exact (LawIV.equil_iff ha hk hσ hN _).2 ⟨hA, h2k, hfoc, fun _ => hb⟩
  · intro h
    obtain ⟨hA, h2k, -, hb⟩ := (LawIV.equil_iff ha hk hσ hN _).1 h
    obtain ⟨hV, -, hsum, hbr⟩ := h
    have i : Fin N := ⟨0, hN⟩
    have hbv : b = LawIV.cc S a σ V / (N * V) := hb i
    have hb0 : 0 < b := by
      rw [hbv]
      exact div_pos (mul_pos hσ (sqrt_pos.2 hA)) (mul_pos hNr hV)
    have hsum' : (∑ _j : Fin N, b) = N * b := by simp
    rw [hsum'] at hsum hbr
    have hbr' := hbr i
    have hr : (N : ℝ) * b - b = ((N : ℝ) - 1) * b := by ring
    rw [hr] at hbr'
    obtain ⟨-, hw, hmax⟩ := hbr'
    have hl : 0 < LawIV.lam S a σ V := LawIV.lam_pos hσ hA
    have hlam : LawIV.lam S a σ V = (N : ℝ) * b * V / σ ^ 2 := by
      have hq : LawIV.q S a V * V = LawIV.A S a V := by
        unfold LawIV.q; field_simp
      rw [eq_div_iff (pow_pos hσ 2).ne']
      have hlam2 : LawIV.lam S a σ V * σ ^ 2 = LawIV.cc S a σ V := by
        unfold LawIV.lam; field_simp
      rw [hlam2, hbv]
      field_simp
    have hfilt : S - 2 * a * V = ((N : ℝ) * b) ^ 2 * V ^ 2 / σ ^ 2 := by
      have h1 : (N : ℝ) * b * V = σ * √(LawIV.A S a V) := by
        rw [hbv]; unfold LawIV.cc; field_simp
      have h2 : ((N : ℝ) * b) ^ 2 * V ^ 2 = σ ^ 2 * LawIV.A S a V := by
        rw [← mul_pow, h1, mul_pow, sq_sqrt hA.le]
      rw [h2]; unfold LawIV.A; field_simp
    have hD : 0 < S + LawIV.lam S a σ V ^ 2 * σ ^ 2 := by
      rw [LawIV.D_eq hσ hA.le]
      have : 0 < S := by
        have : 0 < S - 2 * a * V := hA
        nlinarith
      linarith
    refine ⟨hb0, hV, hfilt, hlam, hb0, mul_pos hb0 (sqrt_pos.2 (by positivity)), hw, ?_⟩
    intro y T' hy hT' hwy
    have h1 := hmax y hy hwy
    have hUy : 0 ≤ LawIV.Udev (a + LawIV.lam S a σ V * (((N : ℝ) - 1) * b))
        (S + LawIV.lam S a σ V ^ 2 * σ ^ 2) (LawIV.lam S a σ V) y :=
      (div_pos hD (mul_pos two_pos hwy)).le
    have h2 := LawIV.payT_le_payRed (z := y) hk hUy hT'
    -- on path the deviation variance is `V`
    have hUb : LawIV.Udev (a + LawIV.lam S a σ V * (((N : ℝ) - 1) * b))
        (S + LawIV.lam S a σ V ^ 2 * σ ^ 2) (LawIV.lam S a σ V) b = V := by
      have hw' : a + LawIV.lam S a σ V * (((N : ℝ) - 1) * b) + LawIV.lam S a σ V * b
          = a + LawIV.q S a V := by rw [← hsum]; ring
      have haq : 0 < a + LawIV.q S a V := by
        have : 0 < LawIV.q S a V := div_pos hA hV
        linarith
      have hD2 : S + LawIV.lam S a σ V ^ 2 * σ ^ 2 = 2 * V * (a + LawIV.q S a V) := by
        rw [LawIV.D_eq hσ hA.le]; unfold LawIV.q LawIV.A; field_simp; ring
      unfold LawIV.Udev
      rw [hw', hD2]; field_simp
    have h3 := LawIV.payT_Topt (z := b) hk hV hb0
    have hT : LawIV.Topt k b V = b * √(V / (2 * k)) := rfl
    rw [hT] at h3
    unfold LawIV.pay at h1
    rw [hUb] at h1
    change LawIV.payT k y T' _ ≤ LawIV.payT k b (b * √(V / (2 * k))) (LawIV.Udev _ _ _ b)
    rw [hUb, h3]
    exact h2.trans h1

/-- Existence of a price-process equilibrium (symmetric, stable, trading). -/
theorem exists_priceProcess_equil {S a σ k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hσ : 0 < σ)
    (hS : 4 * a * k < S) {N : ℕ} (hN : 0 < N) (hmono : a = 0 → 2 ≤ N) :
    ∃ b V, 0 < b ∧ LawIVPriceProcess.IsEquil S a σ k N b (b * √(V / (2 * k))) V
      (LawIV.lam S a σ V) := by
  obtain ⟨⟨b, V⟩, h, -⟩ := LawIV.existsUnique_equil ha hk hσ hS hN hmono
  have i : Fin N := ⟨0, hN⟩
  have hb := ((LawIV.equil_iff ha hk hσ hN b).1 h).2.2.2
  have e : b = fun _ => b i := funext fun j => by rw [hb j, hb i]
  dsimp only at h
  rw [e] at h
  exact ⟨b i, V, (isEquil_iff ha hk hσ hN _ _).2 h⟩

end LawIVBridge

#print axioms LawIVBridge.isEquil_iff
#print axioms LawIVBridge.exists_priceProcess_equil
