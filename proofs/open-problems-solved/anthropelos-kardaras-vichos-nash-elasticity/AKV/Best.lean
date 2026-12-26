import AKV.Example

/-!
Proposition 2.2 from the payoff: the best choice against a finite sum of the others' elasticities.
-/

open scoped ENNReal

noncomputable section

namespace AKV
namespace Market

variable {I K : Type*} [Fintype I] [Fintype K] (M : Market I K)

/-- `(1 + β_i)⁺`. -/
def bp (i : I) : ℝ := max 0 (1 + M.β i)

lemma bp_nonneg (i : I) : 0 ≤ M.bp i := le_max_left _ _

/-- The betas add up to one (p. 10). -/
lemma sum_β : ∑ i, M.β i = 1 := by
  have hA := M.A_pos
  unfold β
  rw [← Finset.sum_div, div_eq_one_iff_eq hA.ne']
  have : ∀ i, M.ip M.aI (M.a i) = M.ip (M.a i) M.aI := fun i => M.ip_comm _ _
  simp only [this]
  unfold ip
  rw [← _root_.sum_dotProduct]; rfl

lemma sum_bp [Nontrivial I] : 2 < ∑ i, M.bp i := by
  have h1 : ∑ i, (1 + M.β i) ≤ ∑ i, M.bp i := Finset.sum_le_sum fun i _ => le_max_right _ _
  rw [Finset.sum_add_distrib, M.sum_β] at h1
  have h2 : (1:ℝ) < Fintype.card I := by exact_mod_cast Fintype.one_lt_card
  simp at h1; linarith

lemma share_ofReal {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    share (ENNReal.ofReal v) (ENNReal.ofReal t) = v/(v+t) := by
  have hp : 0 < v+t := by linarith
  unfold share
  rw [ite_eq_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add hv ht.le,
    ← ENNReal.ofReal_div_of_pos hp, ENNReal.toReal_ofReal (by positivity)]

lemma share_top (x : ℝ≥0∞) : share ⊤ x = 1 := by simp [share]

lemma eq_ofReal {y : ℝ≥0∞} (h : y ≠ ⊤) : ∃ v : ℝ, 0 ≤ v ∧ y = ENNReal.ofReal v :=
  ⟨y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h).symm⟩

/-- Every choice is a share in `[0, 1]`, and `1/θ_I = (1 - k)/t`. -/
lemma share_facts {t : ℝ} (ht : 0 < t) (y : ℝ≥0∞) :
    0 ≤ share y (ENNReal.ofReal t) ∧ share y (ENNReal.ofReal t) ≤ 1 ∧
      ((y + ENNReal.ofReal t)⁻¹).toReal = (1 - share y (ENNReal.ofReal t))/t := by
  by_cases h : y = ⊤
  · subst h; simp [share_top]
  · obtain ⟨v, hv, rfl⟩ := eq_ofReal h
    have hp : 0 < v+t := by linarith
    rw [share_ofReal hv ht, ← ENNReal.ofReal_add hv ht.le, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp.le]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one hp]; linarith
    · field_simp; ring

lemma exists_share {t k : ℝ} (ht : 0 < t) (h0 : 0 ≤ k) (h1 : k ≤ 1) :
    ∃ y, share y (ENNReal.ofReal t) = k := by
  rcases h1.eq_or_lt with h | h
  · exact ⟨⊤, by rw [share_top, h]⟩
  · have hp : 0 < 1-k := by linarith
    refine ⟨ENNReal.ofReal (k*t/(1-k)), ?_⟩
    rw [share_ofReal (by positivity) ht]; field_simp; ring

/-- The best share against `t`. -/
def kk (i : I) (t : ℝ) : ℝ := min 1 (M.δ i*M.bp i/(t+2*M.δ i))

lemma kk_mem (i : I) {t : ℝ} (ht : 0 < t) : 0 ≤ M.kk i t ∧ M.kk i t ≤ 1 := by
  have := M.δ_pos i
  have := M.bp_nonneg i
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- The payoff is a strictly concave quadratic of the share with its maximum at `kk`. -/
lemma V_le (i : I) {t : ℝ} (ht : 0 < t) (z y : ℝ≥0∞) (hy : share y (ENNReal.ofReal t) = M.kk i t) :
    M.V i z (ENNReal.ofReal t) + M.ip M.aI M.aI*((t+2*M.δ i)/(2*M.δ i*t)
      *(share z (ENNReal.ofReal t) - M.kk i t)^2) ≤ M.V i y (ENNReal.ofReal t) := by
  have hd := M.δ_pos i
  have ne : ∀ w : ℝ≥0∞, w + ENNReal.ofReal t ≠ 0 := fun w h => by
    have := (add_eq_zero.mp h).2; simp at this; linarith
  obtain ⟨k0, k1, k2⟩ := share_facts ht z
  obtain ⟨-, -, m2⟩ := share_facts ht y
  rw [M.V_eq i _ _ (ne z), M.V_eq i _ _ (ne y), k2, m2, hy]
  generalize share z (ENNReal.ofReal t) = k at *
  have key : 0 ≤ (k - M.kk i t)*((t+2*M.δ i)*M.kk i t - M.δ i*(1+M.β i)) := by
    have hP : 0 < t+2*M.δ i := by linarith
    have hb : M.δ i*(1+M.β i) ≤ M.δ i*M.bp i := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
    rcases le_total 1 (M.δ i*M.bp i/(t+2*M.δ i)) with h | h
    · have e : M.kk i t = 1 := min_eq_left h
      rw [le_div_iff₀ hP] at h
      have hbp : M.bp i = 1 + M.β i := by
        rcases max_choice 0 (1+M.β i) with h' | h'
        · have : M.bp i = 0 := h'
          rw [this] at h; linarith
        · exact h'
      rw [hbp] at h
      rw [e]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have e : M.kk i t = M.δ i*M.bp i/(t+2*M.δ i) := min_eq_right h
      have e' : (t+2*M.δ i)*M.kk i t = M.δ i*M.bp i := by rw [e]; field_simp
      rw [e']
      rcases max_choice 0 (1+M.β i) with h' | h'
      · have h0 : M.bp i = 0 := h'
        rw [e, h0]; rw [h0] at hb
        simp only [mul_zero, zero_div, sub_zero, zero_sub] at hb ⊢
        exact mul_nonneg k0 (by linarith)
      · have h0 : M.bp i = 1 + M.β i := h'
        rw [h0, sub_self, mul_zero]
  have hA := M.A_pos
  generalize M.kk i t = m at *
  have e : ((1-m)/t*(m - M.β i) - m^2/(2*M.δ i)) - ((1-k)/t*(k - M.β i) - k^2/(2*M.δ i))
      - (t+2*M.δ i)/(2*M.δ i*t)*(k-m)^2
      = (k-m)*((t+2*M.δ i)*m - M.δ i*(1+M.β i))/(M.δ i*t) := by field_simp; ring
  have h2 : 0 ≤ (k-m)*((t+2*M.δ i)*m - M.δ i*(1+M.β i))/(M.δ i*t) := by positivity
  rw [← e] at h2
  have := mul_nonneg hA.le h2
  linarith

/-- **Proposition 2.2**: the best choice against `t ∈ (0, ∞)` is the one with the share `kk`. -/
theorem isMax_iff (i : I) {t : ℝ} (ht : 0 < t) (y : ℝ≥0∞) :
    M.IsMax i (ENNReal.ofReal t) y ↔ share y (ENNReal.ofReal t) = M.kk i t := by
  have hd := M.δ_pos i
  have hA := M.A_pos
  constructor
  · intro h
    obtain ⟨y', hy'⟩ := exists_share ht (M.kk_mem i ht).1 (M.kk_mem i ht).2
    have h1 := M.V_le i ht y y' hy'
    have h2 := h y'
    by_contra hne
    have : 0 < (share y (ENNReal.ofReal t) - M.kk i t)^2 := by
      have := sub_ne_zero.mpr hne; positivity
    have h3 : 0 < M.ip M.aI M.aI*((t+2*M.δ i)/(2*M.δ i*t)
      *(share y (ENNReal.ofReal t) - M.kk i t)^2) := by positivity
    linarith
  · intro h z
    have h1 := M.V_le i ht z y h
    have h3 : 0 ≤ M.ip M.aI M.aI*((t+2*M.δ i)/(2*M.δ i*t)
      *(share z (ENNReal.ofReal t) - M.kk i t)^2) := by positivity
    linarith

/-- Against 0, with `β_i ≥ 2`: only `∞` is a best choice (p. 14). -/
theorem isMax_zero (i : I) (hβ : 2 ≤ M.β i) (y : ℝ≥0∞) : M.IsMax i 0 y ↔ y = ⊤ := by
  have hd := M.δ_pos i
  have hA := M.A_pos
  have hc : M.ip M.aI M.aI < M.ip (M.a i) (M.a i) := by
    have h1 : 0 ≤ M.ip (M.a i - M.β i • M.aI) (M.a i - M.β i • M.aI) := by
      have := M.C_pos.posSemidef.dotProduct_mulVec_nonneg (M.a i - M.β i • M.aI)
      simpa [ip] using this
    have e0 : M.ip M.aI (M.a i) = M.β i*M.ip M.aI M.aI := by unfold β; field_simp
    have e1 : M.ip (M.a i - M.β i • M.aI) (M.a i - M.β i • M.aI)
        = M.ip (M.a i) (M.a i) - M.β i^2*M.ip M.aI M.aI := by
      rw [ip_sub_left, ip_smul_left, M.ip_comm (M.a i) (_ - _), M.ip_comm M.aI (_ - _), ip_sub_left,
        ip_sub_left, ip_smul_left, ip_smul_left, M.ip_comm (M.a i) M.aI, e0]; ring
    rw [e1] at h1
    have := mul_le_mul_of_nonneg_right (by nlinarith : (4:ℝ) ≤ M.β i^2) hA.le
    linarith
  have top : M.V i ⊤ 0 = (M.ip (M.a i) (M.a i) - M.ip M.aI M.aI)/(2*M.δ i) := by
    rw [M.V_eq i _ _ (by simp), share_top]; simp; ring
  have lt : ∀ z : ℝ≥0∞, z ≠ ⊤ → M.V i z 0 < M.V i ⊤ 0 := by
    intro z hz
    rw [top]
    obtain ⟨v, hv, rfl⟩ := eq_ofReal hz
    rcases hv.eq_or_lt with h | h
    · rw [← h]
      have : M.V i (ENNReal.ofReal 0) 0 = 0 := by simp [V]
      rw [this]; exact div_pos (by linarith) (by linarith)
    · have hne : ENNReal.ofReal v ≠ 0 := by simpa using h
      have hs : share (ENNReal.ofReal v) 0 = 1 := by
        unfold share
        rw [ite_eq_right ENNReal.ofReal_ne_top, add_zero, ENNReal.div_self hne ENNReal.ofReal_ne_top]
        rfl
      rw [M.V_eq i _ _ (by simpa using h), hs, add_zero, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hv]
      have : 0 < M.ip M.aI M.aI*(v⁻¹*(M.β i - 1)) :=
        mul_pos hA (mul_pos (by positivity) (by linarith))
      have e : (M.ip (M.a i) (M.a i) - M.ip M.aI M.aI)/(2*M.δ i)
        - (M.ip (M.a i) (M.a i)/(2*M.δ i) + M.ip M.aI M.aI*(v⁻¹*(1 - M.β i) - 1^2/(2*M.δ i)))
        = M.ip M.aI M.aI*(v⁻¹*(M.β i - 1)) := by ring
      linarith
  constructor
  · intro h
    by_contra hne
    exact absurd (h ⊤) (not_le.mpr (lt y hne))
  · rintro rfl z
    by_cases hz : z = ⊤
    · rw [hz]
    · exact (lt z hz).le

end Market
end AKV
#print axioms AKV.Market.isMax_iff
#print axioms AKV.Market.isMax_zero
