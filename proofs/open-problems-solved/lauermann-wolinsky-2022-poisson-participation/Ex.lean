import G1
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW

/-- Concrete worked sequence meeting all hypotheses of `Seq example1 (ENNReal.ofReal (1/10))`,
with `Δ = 0`, `m_l(k) = 100 + k`, `m_h(k) = (100 + k)/10`, and every signal bidding `3/10`.
This gives `gbar * r = 4/30 < 1`, covering Item 2a and Corollary 1(ii). -/
noncomputable def exampleSeq : Seq example1 (ENNReal.ofReal (1 / 10)) where
  m k θ := match θ with | .l => (100 : ℝ) + k | .h => ((100 : ℝ) + k) / 10
  Δ _ := 0
  β _ _ := 3 / 10
  m_pos k θ := by cases θ <;> dsimp <;> positivity
  m_top θ := by
    cases θ
    · change Tendsto (fun k : ℕ => ((100 : ℝ) + k) / 10) atTop atTop
      exact (tendsto_atTop_add_const_left atTop (100 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0 : ℝ) < 10)
    · change Tendsto (fun k : ℕ => (100 : ℝ) + k) atTop atTop
      exact tendsto_atTop_add_const_left atTop (100 : ℝ) tendsto_natCast_atTop_atTop
  ratio := by
    have : ∀ k : ℕ, (((100 : ℝ) + k) / 10) / ((100 : ℝ) + k) = 1 / 10 := fun k => by
      have : (100 : ℝ) + k ≠ 0 := by positivity
      field_simp
    simp_rw [this]
    exact tendsto_const_nhds
  Δ_nonneg _ := le_rfl
  Δ_grid _ h := absurd h (lt_irrefl 0)
  Δ_zero := tendsto_const_nhds
  eq k := by
    set ml : ℝ := 100 + k
    set mh : ℝ := ml / 10
    have hml : 100 ≤ ml := by simp [ml]
    have hmh : 10 ≤ mh := by simp [mh]; linarith
    have hml0 : 0 < ml := by linarith
    have hmh0 : 0 < mh := by linarith
    -- Exponential upper bound via degree-3 Taylor lower bound
    have hexp_ge : ∀ t : ℝ, 0 ≤ t → t ^ 3 / 6 ≤ Real.exp t := fun t ht => by
      have h := Real.sum_le_exp_of_nonneg ht 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    have hexp_mh : Real.exp (-mh) ≤ 6 / 1000 := by
      have h1 : mh ^ 3 / 6 ≤ Real.exp mh := hexp_ge mh hmh0.le
      have hcube : (1000 : ℝ) ≤ mh ^ 3 := by
        have hsq : (100 : ℝ) ≤ mh ^ 2 := by nlinarith
        nlinarith
      have h2 : (1000 : ℝ) / 6 ≤ Real.exp mh := by linarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6 / 1000)]
      norm_num at h2 ⊢; linarith
    have hmh_exp : mh * Real.exp (-mh) ≤ 6 / 100 := by
      have h1 : mh ^ 3 / 6 ≤ Real.exp mh := hexp_ge mh hmh0.le
      have h2 : mh * (Real.exp mh)⁻¹ ≤ 6 / mh ^ 2 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : mh * mh ^ 2 = mh ^ 3 := by ring
        linarith
      rw [Real.exp_neg]
      exact h2.trans (by
        rw [div_le_iff₀ (by positivity)]
        nlinarith)
    -- Law of the constant strategy `3/10` is `dirac (3/10)`
    have hlaw : ∀ θ : State, law example1 (fun _ => (3 : ℝ) / 10) θ = Measure.dirac (3 / 10) := fun θ => by
      unfold law
      have := sig_prob example1 θ
      rw [Measure.map_const, measure_univ, one_smul]
    -- Payoff in closed form via `pexp_win` from `P0.lean`
    have hp : ∀ η v c : ℝ, 0 < η →
        pexp η (Measure.dirac ((3 : ℝ) / 10)) (payoff v c) =
          (v - c) * (Real.exp (-(η * (Measure.dirac ((3 : ℝ) / 10)).real (Ioi c))) *
            jj (η * (Measure.dirac ((3 : ℝ) / 10)).real {c})) := by
      intro η v c hη
      have hmul : payoff v c = fun n y => (v - c) * win c n y := by
        funext n y; unfold payoff win; split_ifs <;> ring
      rw [hmul, pexp_mul, pexp_win hη c]
    have hpool : ∀ η v : ℝ, 0 < η →
        pexp η (Measure.dirac ((3 : ℝ) / 10)) (payoff v (3 / 10)) =
          (v - 3 / 10) * ((1 - Real.exp (-η)) / η) := by
      intro η v hη
      rw [hp η v (3 / 10) hη]
      have hI : (Measure.dirac ((3 : ℝ) / 10)).real (Ioi ((3 : ℝ) / 10)) = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi]
      have hS : (Measure.dirac ((3 : ℝ) / 10)).real {(3 : ℝ) / 10} = 1 := by
        simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
      rw [hI, hS, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one]
      unfold jj; rw [if_neg hη.ne']
    have hlt : ∀ η v c : ℝ, 0 < η → c < 3 / 10 →
        pexp η (Measure.dirac ((3 : ℝ) / 10)) (payoff v c) = (v - c) * Real.exp (-η) := by
      intro η v c hη hc
      rw [hp η v c hη]
      have hI : (Measure.dirac ((3 : ℝ) / 10)).real (Ioi c) = 1 := by
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, hc]
      have hS : (Measure.dirac ((3 : ℝ) / 10)).real {c} = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), hc.ne']
      rw [hI, hS, mul_one, mul_zero]
      unfold jj; rw [if_pos rfl, mul_one]
    have hgt : ∀ η v c : ℝ, 0 < η → 3 / 10 < c →
        pexp η (Measure.dirac ((3 : ℝ) / 10)) (payoff v c) = v - c := by
      intro η v c hη hc
      rw [hp η v c hη]
      have hI : (Measure.dirac ((3 : ℝ) / 10)).real (Ioi c) = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, not_lt.2 hc.le]
      have hS : (Measure.dirac ((3 : ℝ) / 10)).real {c} = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), hc.ne]
      rw [hI, hS, mul_zero, neg_zero, Real.exp_zero]
      unfold jj; simp
    refine ⟨measurable_const, ?_, ?_⟩
    · intro x _
      unfold Prim.bids; simp [example1]; norm_num
    · intro x hx b hb
      unfold Prim.bids at hb; simp at hb
      have hgl : example1.g .l x = 1 := rfl
      have hgh_lo : (2 : ℝ) / 3 ≤ example1.g .h x := by
        have hx0 : 0 ≤ x := hx.1; dsimp [example1]; linarith
      have hgh_hi : example1.g .h x ≤ 4 / 3 := by
        have hx1 : x ≤ 1 := hx.2; dsimp [example1]; linarith
      set L := example1.g .h x
      have hD_pos : 0 < (1 / 2 : ℝ) * 1 * ml + (1 / 2) * L * mh := by positivity
      have hU : ∀ c, U example1 (fun θ => match θ with | .l => ml | .h => mh) (fun _ => 3 / 10) x c =
          ((1 / 2) * ml / ((1 / 2) * ml + (1 / 2) * L * mh)) *
            (pexp ml (Measure.dirac ((3 : ℝ) / 10)) (payoff 0 c) +
              (L / 10) * pexp mh (Measure.dirac ((3 : ℝ) / 10)) (payoff 1 c)) := by
        intro c
        unfold U post
        rw [hlaw .l, hlaw .h, hgl,
          show example1.ρ .l = 1 / 2 from rfl,
          show example1.ρ .h = 1 / 2 from rfl,
          show example1.vl = 0 from rfl,
          show example1.vh = 1 from rfl,
          show mh = ml / 10 from rfl]
        change ((1 / 2) * 1 * ml / ((1 / 2) * 1 * ml + (1 / 2) * L * (ml / 10))) *
            pexp ml (Measure.dirac (3 / 10)) (payoff 0 c) +
          ((1 / 2) * L * (ml / 10) / ((1 / 2) * 1 * ml + (1 / 2) * L * (ml / 10))) *
            pexp (ml / 10) (Measure.dirac (3 / 10)) (payoff 1 c) = _
        field_simp
      rw [hU b, hU (3 / 10)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hpool ml 0 hml0, hpool mh 1 hmh0]
      have hpool_lb : (162 : ℝ) / 1000 ≤
          ml * ((0 - 3 / 10) * ((1 - Real.exp (-ml)) / ml) +
            (L / 10) * ((1 - 3 / 10) * ((1 - Real.exp (-mh)) / mh))) := by
        have he : ml * ((0 - 3 / 10) * ((1 - Real.exp (-ml)) / ml) +
            (L / 10) * ((1 - 3 / 10) * ((1 - Real.exp (-mh)) / mh))) =
            L * (7 / 10) * (1 - Real.exp (-mh)) - (3 / 10) * (1 - Real.exp (-ml)) := by
          rw [show mh = ml / 10 from rfl]; field_simp; ring
        rw [he]
        have := Real.exp_pos (-ml)
        nlinarith
      refine le_of_mul_le_mul_left ?_ hml0
      rcases lt_trichotomy b (3 / 10) with hblt | rfl | hbgt
      · rw [hlt ml 0 b hml0 hblt, hlt mh 1 b hmh0 hblt]
        have hbd : ml * ((0 - b) * Real.exp (-ml) + (L / 10) * ((1 - b) * Real.exp (-mh))) ≤
            L * (mh * Real.exp (-mh)) := by
          have h1 : (0 - b) * Real.exp (-ml) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hb.1]) (Real.exp_pos _).le
          have h2 : (1 - b) * Real.exp (-mh) ≤ Real.exp (-mh) :=
            mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [hb.1])
          have h3 : (L / 10) * ((1 - b) * Real.exp (-mh)) ≤ (L / 10) * Real.exp (-mh) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h4 : ml * (L / 10 * Real.exp (-mh)) = L * (mh * Real.exp (-mh)) := by
            rw [show mh = ml / 10 from rfl]; ring
          nlinarith
        nlinarith
      · rw [hpool ml 0 hml0, hpool mh 1 hmh0]
      · rw [hgt ml 0 b hml0 hbgt, hgt mh 1 b hmh0 hbgt]
        have : (0 - b) + (L / 10) * (1 - b) < 0 := by nlinarith
        nlinarith

end LW
#print axioms LW.exampleSeq
