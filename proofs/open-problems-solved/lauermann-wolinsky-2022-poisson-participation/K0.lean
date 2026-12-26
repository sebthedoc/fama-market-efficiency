import J1
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} {r : ℝ≥0∞} (S : Seq E r)
/-- the `k`-th game of a sequence -/
def Seq.G (k : ℕ) : Game E where
  m := S.m k
  Δ := S.Δ k
  β := S.β k
  m_pos := S.m_pos k
  Δ_nonneg := S.Δ_nonneg k
  Δ_grid := S.Δ_grid k
  eq := S.eq k
lemma Seq.F_G (k θ p) : F E (S.m k) (S.β k) θ p = Real.exp (-(S.G k).Q θ p) := (S.G k).F_eq θ p
lemma Seq.Fleft_G (k θ p) : Fleft E (S.m k) (S.β k) θ p = Real.exp (-((S.G k).Q θ p + (S.G k).P θ p)) := (S.G k).Fleft_eq θ p
lemma Seq.price_G (k θ) : price E (S.m k) (S.β k) θ = (S.G k).rev θ / (1 - Real.exp (-S.m k θ)) := rfl
lemma Seq.hl : Tendsto (fun k => (S.G k).m .l) atTop atTop := S.m_top .l
lemma Seq.hh : Tendsto (fun k => (S.G k).m .h) atTop atTop := S.m_top .h
lemma Seq.hD : Tendsto (fun k => (S.G k).Δ) atTop (𝓝 0) := S.Δ_zero
lemma Seq.R_lim (hr : r ≠ ⊤) : Tendsto (fun k => (S.G k).R) atTop (𝓝 r.toReal) := by
  have := (ENNReal.tendsto_toReal hr).comp S.ratio
  refine this.congr fun k => ?_
  exact ENNReal.toReal_ofReal (S.G k).R_pos.le
lemma Seq.lam_lim (hr : r ≠ ⊤) : Tendsto (fun k => (S.G k).lam) atTop (𝓝 (E.gbar * r.toReal)) := (S.R_lim hr).const_mul _
lemma Seq.exp_m (θ) : Tendsto (fun k => Real.exp (-S.m k θ)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (S.m_top θ)
/-- the price and the revenue have the same limits -/
lemma Seq.price_sub (θ) : Tendsto (fun k => price E (S.m k) (S.β k) θ - (S.G k).rev θ) atTop (𝓝 0) := by
  have v0 : 0 ≤ E.vh := E.vl_nonneg.trans E.v_lt.le
  have h := S.exp_m θ
  have h' : Tendsto (fun k => E.vh * (Real.exp (-S.m k θ) / (1 - Real.exp (-S.m k θ)))) atTop (𝓝 0) := by
    have := (h.div (tendsto_const_nhds.sub h) (by norm_num : (1:ℝ) - 0 ≠ 0)).const_mul E.vh
    simpa using this
  refine squeeze_zero (fun k => ?_) (fun k => ?_) h'
  all_goals
    have m := (S.G k).m_pos θ
    have m0 : 0 < 1 - Real.exp (-S.m k θ) := by rw [sub_pos, Real.exp_lt_one_iff]; exact neg_neg_of_pos m
    have e : price E (S.m k) (S.β k) θ - (S.G k).rev θ = (S.G k).rev θ * (Real.exp (-S.m k θ) / (1 - Real.exp (-S.m k θ))) := by
      rw [S.price_G]; field_simp; ring
    rw [e]
  · exact mul_nonneg ((S.G k).rev_nonneg θ) (div_nonneg (Real.exp_pos _).le m0.le)
  · exact mul_le_mul_of_nonneg_right ((S.G k).rev_vh θ) (div_nonneg (Real.exp_pos _).le m0.le)
lemma one_lt_real {x : ℝ≥0∞} (hx : x ≠ ⊤) (h : 1 < ENNReal.ofReal E.gbar * x) : 1 < E.gbar * x.toReal := by
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul gbar_pos.le, ENNReal.one_lt_ofReal] at h; exact h
lemma lt_one_real {x : ℝ≥0∞} (h : ENNReal.ofReal E.gbar * x < 1) : x ≠ ⊤ ∧ E.gbar * x.toReal < 1 := by
  have hx : x ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.mul_top (by simpa using gbar_pos (E := E))] at h; exact absurd h (by simp)
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul gbar_pos.le, ENNReal.ofReal_lt_one] at h; exact ⟨hx, h⟩
end LW
