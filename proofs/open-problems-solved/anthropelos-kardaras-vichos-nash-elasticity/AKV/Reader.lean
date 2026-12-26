import AKV.Main

/-!
Checks on the choice (2.6).
`nash_ineq`: an equilibrium in the sense of `IsNash` satisfies the inequality of Definition 3.1 as printed,
for every trader and every deviation in `[0, ∞]`.
`ineq_not_unique`: with that inequality alone (without (2.6)) uniqueness fails, also when at most one beta is
above one; the two equilibria shown have different prices. So Theorem 3.4 itself needs (2.6).
-/

open scoped ENNReal

noncomputable section

namespace AKV
namespace Market

variable {I K : Type*} [Fintype I] [Fintype K] (M : Market I K)

/-- Definition 3.1 read as the inequality only. -/
def IneqNash [DecidableEq I] (θ : I → ℝ≥0∞) : Prop :=
  0 < ∑ i, θ i ∧ ∀ i, M.IsMax i (∑ j ∈ Finset.univ.erase i, θ j) (θ i)

/-- Against an infinite elasticity every finite choice is a best choice. -/
lemma isMax_inf (i : I) {y : ℝ≥0∞} (hy : y ≠ ⊤) : M.IsMax i ⊤ y := by
  intro z
  have hA := M.A_pos
  have hd := M.δ_pos i
  rw [M.V_eq i z ⊤ (by simp), M.V_eq i y ⊤ (by simp)]
  have e : share y ⊤ = 0 := by simp [share, hy]
  have s : 0 ≤ share z ⊤ ^ 2/(2*M.δ i) := by positivity
  rw [e]
  simp only [add_top, ENNReal.inv_top, ENNReal.toReal_zero, zero_mul]
  have := mul_nonneg hA.le s
  norm_num
  linarith

theorem nash_ineq [DecidableEq I] {θ : I → ℝ≥0∞} (h : M.IsNash θ) : M.IneqNash θ := by
  refine ⟨h.1, fun i => ?_⟩
  have b := h.2 i
  unfold IsBR at b
  split_ifs at b with c
  · rw [c, b]; exact M.isMax_inf i ENNReal.ofReal_ne_top
  · exact b

/-- One security, two traders, `a = (6/5, -1/5)`, risk tolerances 1. -/
def ex2 : Market (Fin 2) (Fin 1) where
  C := 1
  C_pos := Matrix.PosDef.one
  a := ![fun _ => 6/5, fun _ => -1/5]
  δ := fun _ => 1
  δ_pos := fun _ => one_pos
  aI_ne := by
    intro h
    have := congrFun h 0
    norm_num [Fin.sum_univ_two] at this

lemma ex2_aI : ex2.aI = fun _ => 1 := by
  funext j; simp [aI, ex2, Fin.sum_univ_two]; norm_num

lemma ex2_β : ex2.β 0 = 6/5 ∧ ex2.β 1 = -1/5 := by
  unfold β
  rw [ex2_aI]
  simp [ip, ex2, dotProduct]

/-- Only one beta is above one: (3.3) holds. -/
lemma ex2_33 : ∀ i, 1 < ex2.β i → i = 0 := by
  intro i h
  fin_cases i
  · rfl
  · have := ex2_β.2
    change 1 < ex2.β 1 at h
    rw [this] at h; norm_num at h

lemma ex2_others (θ : Fin 2 → ℝ≥0∞) :
    ∑ j ∈ Finset.univ.erase (0 : Fin 2), θ j = θ 1 ∧ ∑ j ∈ Finset.univ.erase (1 : Fin 2), θ j = θ 0 := by
  constructor
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]

lemma ex2_kk (t : ℝ) : ex2.kk 0 t = min 1 (11/5/(t+2)) ∧ ex2.kk 1 t = min 1 (4/5/(t+2)) := by
  unfold kk bp
  rw [ex2_β.1, ex2_β.2]
  have d : ∀ i, ex2.δ i = 1 := fun _ => rfl
  rw [d, d]
  norm_num

/-- With price 0. -/
theorem ex2_top : ex2.IneqNash ![⊤, ENNReal.ofReal (1/5)] := by
  refine ⟨by rw [Fin.sum_univ_two]; simp, fun i => ?_⟩
  fin_cases i
  · change ex2.IsMax 0 (∑ j ∈ Finset.univ.erase (0 : Fin 2), _) ⊤
    rw [(ex2_others _).1]
    change ex2.IsMax 0 (ENNReal.ofReal (1/5)) ⊤
    rw [ex2.isMax_iff 0 (by norm_num), share_top, (ex2_kk _).1]
    norm_num
  · change ex2.IsMax 1 (∑ j ∈ Finset.univ.erase (1 : Fin 2), _) (ENNReal.ofReal (1/5))
    rw [(ex2_others _).2]
    exact ex2.isMax_inf 1 ENNReal.ofReal_ne_top

/-- With total elasticity `200/51`, so the price is not 0. -/
theorem ex2_fin : ex2.IneqNash ![ENNReal.ofReal (10/3), ENNReal.ofReal (10/17)] := by
  refine ⟨by rw [Fin.sum_univ_two]; simp, fun i => ?_⟩
  fin_cases i
  · change ex2.IsMax 0 (∑ j ∈ Finset.univ.erase (0 : Fin 2), _) (ENNReal.ofReal (10/3))
    rw [(ex2_others _).1]
    change ex2.IsMax 0 (ENNReal.ofReal (10/17)) _
    rw [ex2.isMax_iff 0 (by norm_num), share_ofReal (by norm_num) (by norm_num), (ex2_kk _).1]
    norm_num
  · change ex2.IsMax 1 (∑ j ∈ Finset.univ.erase (1 : Fin 2), _) (ENNReal.ofReal (10/17))
    rw [(ex2_others _).2]
    change ex2.IsMax 1 (ENNReal.ofReal (10/3)) _
    rw [ex2.isMax_iff 1 (by norm_num), share_ofReal (by norm_num) (by norm_num), (ex2_kk _).2]
    norm_num

/-- With the inequality alone Theorem 3.4 fails. -/
theorem ineq_not_unique : (∀ i, 1 < ex2.β i → i = 0) ∧ ¬ ∃! θ, ex2.IneqNash θ := by
  refine ⟨ex2_33, fun h => ?_⟩
  have := congrFun (h.unique ex2_top ex2_fin) 0
  exact ENNReal.ofReal_ne_top (show ENNReal.ofReal (10/3) = ⊤ from this.symm)

end Market
end AKV
#print axioms AKV.Market.nash_ineq
#print axioms AKV.Market.ineq_not_unique
