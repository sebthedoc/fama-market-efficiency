import AKV.Best
import AKV.Exist

/-!
Footnote 3 of the paper: exactly one Nash equilibrium in all cases (`Conjecture` of Statement.lean).
The equilibria with an infinite elasticity are those of (3.6), the others are the solutions of (3.5).
-/

open scoped ENNReal

noncomputable section

namespace AKV
namespace Market

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] (M : Market I K)

/-- The equilibrium in which trader `k` acts as risk neutral. -/
def extreme (k : I) : I → ℝ≥0∞ := fun j => if j = k then ⊤ else ENNReal.ofReal (M.δ j*M.bp j)

omit [DecidableEq I] in
lemma isBR_top (i : I) (y : ℝ≥0∞) : M.IsBR i ⊤ y ↔ y = ENNReal.ofReal (M.δ i*M.bp i) := by
  unfold IsBR; rw [ite_eq_left rfl]; rfl

omit [DecidableEq I] in
lemma isBR_ofReal (i : I) (t : ℝ) (y : ℝ≥0∞) :
    M.IsBR i (ENNReal.ofReal t) y ↔ M.IsMax i (ENNReal.ofReal t) y := by
  unfold IsBR; rw [ite_eq_right ENNReal.ofReal_ne_top]

/-- If the beta of nobody else is above `-1`, then `β_k ≥ 2`. -/
lemma two_le_β [Nontrivial I] (k : I) (h : ∀ j, j ≠ k → M.bp j = 0) : 2 ≤ M.β k := by
  have h1 := M.sum_β
  rw [sum_split _ k] at h1
  have h2 : ∑ j ∈ Finset.univ.erase k, M.β j ≤ ∑ j ∈ Finset.univ.erase k, (-1:ℝ) :=
    Finset.sum_le_sum fun j hj => by
      have a := h j (Finset.ne_of_mem_erase hj)
      have b : 1 + M.β j ≤ M.bp j := le_max_right _ _
      linarith
  obtain ⟨m, hm⟩ := exists_ne k
  have h3 : (1:ℝ) ≤ (Finset.univ.erase k).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩⟩
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

omit [DecidableEq I] in
lemma dbp_nonneg (j : I) : 0 ≤ M.δ j*M.bp j := mul_nonneg (M.δ_pos j).le (M.bp_nonneg j)

/-- The best choice against the others' (2.6) sums is `∞` exactly under (3.6). -/
lemma isMax_top_iff [Nontrivial I] (k : I) :
    M.IsMax k (ENNReal.ofReal (∑ j ∈ Finset.univ.erase k, M.δ j*M.bp j)) ⊤ ↔ Ext M.δ M.bp k := by
  have hd := M.δ_pos k
  unfold Ext
  have h0 : 0 ≤ ∑ j ∈ Finset.univ.erase k, M.δ j*M.bp j := Finset.sum_nonneg fun j _ => M.dbp_nonneg j
  rcases h0.eq_or_lt with h | h
  · have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => M.dbp_nonneg j).mp h.symm
    have hβ := M.two_le_β k fun j hj => by
      have := z j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      exact (mul_eq_zero.mp this).resolve_left (M.δ_pos j).ne'
    have hb : 1 + M.β k ≤ M.bp k := le_max_right _ _
    rw [← h, ENNReal.ofReal_zero]
    exact iff_of_true ((M.isMax_zero k hβ ⊤).mpr rfl) (mul_nonneg hd.le (by linarith))
  · generalize ∑ j ∈ Finset.univ.erase k, M.δ j*M.bp j = t at *
    rw [M.isMax_iff k h, share_top, eq_comm]
    unfold kk
    rw [min_eq_left_iff, le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith

lemma sum_others (θ : I → ℝ≥0∞) (k : I) (h : ∀ j, j ≠ k → θ j = ENNReal.ofReal (M.δ j*M.bp j)) :
    ∑ j ∈ Finset.univ.erase k, θ j = ENNReal.ofReal (∑ j ∈ Finset.univ.erase k, M.δ j*M.bp j) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => M.dbp_nonneg j]
  exact Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)

/-- An equilibrium with an infinite elasticity is the one of (3.6). -/
lemma nash_top [Nontrivial I] {θ : I → ℝ≥0∞} (h : M.IsNash θ) {k : I} (hk : θ k = ⊤) :
    θ = M.extreme k ∧ Ext M.δ M.bp k := by
  have h1 : ∀ j, j ≠ k → θ j = ENNReal.ofReal (M.δ j*M.bp j) := fun j hj => by
    have a := h.2 j
    have b : ∑ i ∈ Finset.univ.erase j, θ i = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨k, Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩, hk⟩
    rw [b, isBR_top] at a; exact a
  refine ⟨funext fun j => ?_, ?_⟩
  · unfold extreme
    by_cases hj : j = k
    · rw [ite_eq_left hj, hj, hk]
    · rw [ite_eq_right hj, h1 j hj]
  · have a := h.2 k
    rw [M.sum_others θ k h1, isBR_ofReal, hk] at a
    exact (M.isMax_top_iff k).mp a

lemma extreme_nash [Nontrivial I] {k : I} (h : Ext M.δ M.bp k) : M.IsNash (M.extreme k) := by
  have ek : M.extreme k k = ⊤ := by simp [extreme]
  have ej : ∀ j, j ≠ k → M.extreme k j = ENNReal.ofReal (M.δ j*M.bp j) := fun j hj => by
    simp [extreme, hj]
  refine ⟨?_, fun i => ?_⟩
  · rw [ENNReal.sum_eq_top.mpr ⟨k, Finset.mem_univ _, ek⟩]; exact ENNReal.zero_lt_top
  · by_cases hi : i = k
    · rw [hi, ek, M.sum_others _ k ej, isBR_ofReal]; exact (M.isMax_top_iff k).mpr h
    · rw [ENNReal.sum_eq_top.mpr ⟨k, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩, ek⟩,
        isBR_top, ej i hi]

/-- An equilibrium without infinite elasticities solves (3.5). -/
lemma nash_finite [Nontrivial I] {θ : I → ℝ≥0∞} (h : M.IsNash θ) (hf : ∀ i, θ i ≠ ⊤) :
    ∃ s T, Sys M.δ M.bp s T ∧ θ = fun i => ENNReal.ofReal (T*s i) := by
  obtain ⟨r, hr⟩ : ∃ r : I → ℝ, r = fun i => (θ i).toReal := ⟨_, rfl⟩
  have r0 : ∀ i, 0 ≤ r i := fun i => by rw [hr]; exact ENNReal.toReal_nonneg
  have e : ∀ i, θ i = ENNReal.ofReal (r i) := fun i => by rw [hr, ENNReal.ofReal_toReal (hf i)]
  have es : ∀ S : Finset I, ∑ i ∈ S, θ i = ENNReal.ofReal (∑ i ∈ S, r i) := fun S => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => r0 i]; exact Finset.sum_congr rfl fun i _ => e i
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, r i := ⟨_, rfl⟩
  have T0 : 0 < T := by have := h.1; rw [es, ← hT] at this; simpa using this
  have sp : ∀ i, T = r i + ∑ j ∈ Finset.univ.erase i, r j := fun i => by rw [hT, sum_split r i]
  have br : ∀ i, M.IsMax i (ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, r j)) (ENNReal.ofReal (r i)) :=
    fun i => by have := h.2 i; rwa [es, isBR_ofReal, e i] at this
  have t0 : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, r j := by
    intro i
    have a : 0 ≤ ∑ j ∈ Finset.univ.erase i, r j := Finset.sum_nonneg fun j _ => r0 j
    refine lt_of_le_of_ne a fun hz => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => r0 j).mp hz.symm
    have hβ := M.two_le_β i fun j hj => by
      have rj := z j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      have hd := M.δ_pos j
      have b := br j
      have tj : ∑ m ∈ Finset.univ.erase j, r m = T := by have := sp j; rw [rj] at this; linarith
      rw [tj, M.isMax_iff j T0, share_ofReal (r0 j) T0, rj, zero_div] at b
      unfold kk at b
      rcases min_choice 1 (M.δ j*M.bp j/(T+2*M.δ j)) with c | c
      · rw [c] at b; exact absurd b zero_ne_one
      · rw [c, eq_comm, div_eq_zero_iff] at b
        rcases b with b | b
        · exact (mul_eq_zero.mp b).resolve_left hd.ne'
        · linarith
    have b := br i
    rw [← hz, ENNReal.ofReal_zero, M.isMax_zero i hβ] at b
    exact ENNReal.ofReal_ne_top b
  refine ⟨fun i => r i/T, T, ⟨T0, fun i => div_nonneg (r0 i) T0.le, fun i => ?_, fun i => ?_, ?_⟩, ?_⟩
  · rw [div_lt_one T0]; linarith [sp i, t0 i]
  · have hd := M.δ_pos i
    have b := br i
    rw [M.isMax_iff i (t0 i), share_ofReal (r0 i) (t0 i), ← sp i] at b
    have lt : r i/T < 1 := by rw [div_lt_one T0]; linarith [sp i, t0 i]
    have ti : ∑ j ∈ Finset.univ.erase i, r j = T*(1 - r i/T) := by
      have := sp i; field_simp; linarith
    have hp : 0 < T*(1 - r i/T)+2*M.δ i := by rw [← ti]; linarith [t0 i]
    rw [ti] at b
    unfold kk at b
    rcases min_choice 1 (M.δ i*M.bp i/(T*(1 - r i/T)+2*M.δ i)) with c | c
    · rw [c] at b; linarith
    · rw [c, eq_div_iff hp.ne'] at b
      linear_combination -b
  · rw [← Finset.sum_div, ← hT, div_self T0.ne']
  · funext i; rw [e i]; congr 1; field_simp

lemma sys_nash {s : I → ℝ} {T : ℝ} (h : Sys M.δ M.bp s T) :
    M.IsNash fun i => ENNReal.ofReal (T*s i) := by
  have n : ∀ i, 0 ≤ T*s i := fun i => mul_nonneg h.T_pos.le (h.nonneg i)
  have es : ∀ S : Finset I, ∑ i ∈ S, ENNReal.ofReal (T*s i) = ENNReal.ofReal (T*∑ i ∈ S, s i) :=
    fun S => by rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => n i]
  refine ⟨?_, fun i => ?_⟩
  · rw [es, h.sum]; simpa using h.T_pos
  · have hd := M.δ_pos i
    have hs : ∑ j ∈ Finset.univ.erase i, s j = 1 - s i := by
      have := sum_split s i; rw [h.sum] at this; linarith
    have t0 : 0 < T*(1 - s i) := mul_pos h.T_pos (by linarith [h.lt_one i])
    rw [es, hs, isBR_ofReal, M.isMax_iff i t0, share_ofReal (n i) t0]
    have e1 : T*s i/(T*s i+T*(1 - s i)) = s i := by
      have := h.T_pos
      rw [show T*s i+T*(1 - s i) = T by ring]; field_simp
    have e2 : M.δ i*M.bp i/(T*(1 - s i)+2*M.δ i) = s i := by
      rw [div_eq_iff (by linarith)]; linear_combination h.eq i
    unfold kk
    rw [e1, e2, min_eq_right (h.lt_one i).le]

/-- **Theorem 3.4 in all cases** (footnote 3, p. 16). -/
theorem existsUnique_nash [Nontrivial I] : ∃! θ : I → ℝ≥0∞, M.IsNash θ := by
  have hd := M.δ_pos
  have ex : ∃ θ : I → ℝ≥0∞, M.IsNash θ := by
    by_cases h : ∃ k, Ext M.δ M.bp k
    · obtain ⟨k, hk⟩ := h; exact ⟨_, M.extreme_nash hk⟩
    · push Not at h
      obtain ⟨s, T, hs⟩ := step3 hd M.bp_nonneg M.sum_bp h
      exact ⟨_, M.sys_nash hs⟩
  obtain ⟨θ, hθ⟩ := ex
  refine ⟨θ, hθ, fun η hη => ?_⟩
  by_cases h1 : ∃ k, θ k = ⊤ <;> by_cases h2 : ∃ k, η k = ⊤
  · obtain ⟨k, hk⟩ := h1
    obtain ⟨m, hm⟩ := h2
    obtain ⟨e1, x1⟩ := M.nash_top hθ hk
    obtain ⟨e2, x2⟩ := M.nash_top hη hm
    rw [e1, e2, ext_unique hd M.bp_nonneg x1 x2]
  · obtain ⟨k, hk⟩ := h1
    push Not at h2
    obtain ⟨s, T, hs, -⟩ := M.nash_finite hη h2
    exact absurd (M.nash_top hθ hk).2 (step2 hd hs k)
  · obtain ⟨k, hk⟩ := h2
    push Not at h1
    obtain ⟨s, T, hs, -⟩ := M.nash_finite hθ h1
    exact absurd (M.nash_top hη hk).2 (step2 hd hs k)
  · push Not at h1 h2
    obtain ⟨s, T, hs, e1⟩ := M.nash_finite hθ h1
    obtain ⟨s', T', hs', e2⟩ := M.nash_finite hη h2
    obtain ⟨a, b⟩ := step1 hd hs hs'
    rw [e1, e2, a, b]

end Market

/-- The conjecture of footnote 3, as stated in Statement.lean. -/
theorem conjecture : Conjecture := fun _ _ _ _ _ _ M => M.existsUnique_nash

/-- The market of Example.lean (betas 3, 2, -4: two of them above one) under the theorem:
`(10, 10/3, 0)` is its only equilibrium. -/
theorem ex_unique (θ : Fin 3 → ℝ≥0∞) (h : Market.ex.IsNash θ) :
    θ = ![ENNReal.ofReal 10, ENNReal.ofReal (10/3), ENNReal.ofReal 0] :=
  (conjecture _ _ Market.ex).unique h Market.ex_nash

end AKV
#print axioms AKV.conjecture
#print axioms AKV.ex_unique
