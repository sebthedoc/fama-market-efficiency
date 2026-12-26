import XW.Calc

/-!
The print's own class. From `0 ≤ X_y ≤ 1` (p. 259) and the pointwise limits (26) and (28) follow the
locally uniform limits and the growth condition of `Equilibrium`. So what is proved for `Equilibrium`
holds for the print's class with no condition added.
-/

open Filter Topology Set

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ}

/-- Along a line of constant wealth both `X` and `y - X` are nondecreasing in `y`. -/
lemma PrintEquilibrium.mono (hX : PrintEquilibrium P X) {W : ℝ} (hW : 0 < W) {y z : ℝ}
    (h : y ≤ z) : X (y, W) ≤ X (z, W) ∧ y - X (y, W) ≤ z - X (z, W) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => X (y, W)) (Dy X (y, W)) y := by
    intro y
    have h1 : DifferentiableAt ℝ X (y, W) :=
      (hX.smooth.contDiffAt (pos_nhds (show (y, W) ∈ pos from hW))).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y W))
  constructor
  · exact monotone_of_hasDerivAt_nonneg hd (fun y => (hX.slope (y, W) hW).1) h
  · exact monotone_of_hasDerivAt_nonneg (fun y => (hasDerivAt_id y).sub (hd y))
      (fun y => sub_nonneg.mpr (hX.slope (y, W) hW).2) h

theorem PrintEquilibrium.toEquilibrium (hX : PrintEquilibrium P X) : Equilibrium P X := by
  have zz : ∀ y ε : ℝ, 0 < ε → ∃ δ > 0, ∀ W : ℝ, 0 < W → W < δ → |X (y, W)| < ε := by
    intro y ε hε
    have h := (hX.zero y).eventually (Metric.ball_mem_nhds 0 hε)
    obtain ⟨δ, hδ, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
    exact ⟨δ, hδ, fun W h2 h3 => by simpa using h1 ⟨h2, h3⟩⟩
  have ii : ∀ y ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ W : ℝ, M < W → |X (y, W) - y| < ε := by
    intro y ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hX.infinity y).eventually (Metric.ball_mem_nhds y hε))
    exact ⟨M, fun W h => by simpa [Real.dist_eq] using hM W h.le⟩
  refine ⟨hX.smooth, hX.eq, hX.amp_pos, ?_, ?_, ?_⟩
  · intro R ε hε
    obtain ⟨d1, h1, k1⟩ := zz R ε hε
    obtain ⟨d2, h2, k2⟩ := zz (-R) ε hε
    refine ⟨min d1 d2, lt_min h1 h2, ?_⟩
    rintro ⟨y, W⟩ hp hy hW
    have hy' := abs_le.mp hy
    have a1 := abs_lt.mp (k1 W hp (hW.trans_le (min_le_left _ _)))
    have a2 := abs_lt.mp (k2 W hp (hW.trans_le (min_le_right _ _)))
    have b1 := (hX.mono hp hy'.2).1
    have b2 := (hX.mono hp hy'.1).1
    rw [abs_lt]; constructor <;> linarith
  · intro R ε hε
    obtain ⟨d1, k1⟩ := ii R ε hε
    obtain ⟨d2, k2⟩ := ii (-R) ε hε
    refine ⟨max d1 d2, ?_⟩
    rintro ⟨y, W⟩ hp hy hW
    have hy' := abs_le.mp hy
    have a1 := abs_lt.mp (k1 W ((le_max_left _ _).trans_lt hW))
    have a2 := abs_lt.mp (k2 W ((le_max_right _ _).trans_lt hW))
    have b1 := (hX.mono hp hy'.2).2
    have b2 := (hX.mono hp hy'.1).2
    simp only at b1 b2 ⊢
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨δ, hδ, k1⟩ := zz 0 1 one_pos
    obtain ⟨M, k2⟩ := ii 0 1 one_pos
    have hc : ContinuousOn (fun W => X (0, W)) (Icc δ M) :=
      hX.smooth.continuousOn.comp (by fun_prop) (fun W hW => hδ.trans_le hW.1)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hB' : ∀ W, 0 < W → |X (0, W)| ≤ 1 + |B| := by
      intro W hW
      have := abs_nonneg B
      rcases lt_or_ge W δ with h | h
      · linarith [k1 W hW h]
      · rcases lt_or_ge M W with h' | h'
        · have := k2 W h'
          rw [sub_zero] at this; linarith
        · have := hB W ⟨h, h'⟩
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self B]
    refine ⟨2+|B|, 1, ?_⟩
    rintro ⟨y, W⟩ hp
    have a := hB' W hp
    have h1 : |X (y, W)| ≤ |y| + |X (0, W)| := by
      rcases le_total 0 y with h | h
      · obtain ⟨b1, b2⟩ := hX.mono hp h
        rw [abs_of_nonneg h, abs_le]
        constructor <;> linarith [neg_abs_le (X (0, W)), le_abs_self (X (0, W))]
      · obtain ⟨b1, b2⟩ := hX.mono hp h
        rw [abs_of_nonpos h, abs_le]
        constructor <;> linarith [neg_abs_le (X (0, W)), le_abs_self (X (0, W))]
    have h2 : |y| ≤ 1 + y^2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|y|-1)]
    have h3 := mul_nonneg (abs_nonneg B) (sq_nonneg y)
    simp only [pow_one]
    nlinarith [sq_nonneg y]

/-- The corollary for the print's class. -/
theorem NoStationaryWealth.print (h : NoStationaryWealth P) : NoStationaryWealthPrint P :=
  fun X hX => h X hX.toEquilibrium

end XW
