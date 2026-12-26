import KX.Print

/-!
The wide class of equilibria: the amplification factor may have any size, as long as it is finite and
positive. So nothing rests on the remark (pp. 1413, 1421) that it is at least 1.
-/

open Filter Topology Set XW

noncomputable section

namespace KX

variable {P : Par} {XA XB : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- An equilibrium in the wide class. As `PrintEquilibrium`, but
* `den_pos`: the amplification factor (23) is finite and positive, not at least 1;
* the four limits (40) to (43) hold locally uniformly in `θ`;
* `growth`: the positions grow at most like a power of `θ`, uniformly in `W`.
The transversality condition is not used. -/
structure WideEquilibrium (P : Par) (XA XB : ℝ × ℝ → ℝ) : Prop where
  smoothA : ContDiffOn ℝ 2 XA pos
  smoothB : ContDiffOn ℝ 2 XB pos
  eqA : ∀ p ∈ pos, XA p = p.2/(1 - (corr P XA XB p)^2)
    *(mA P XA XB p/(volA P XA XB p)^2
      - corr P XA XB p*(mB P XA XB p/(volA P XA XB p*volB P XA XB p)))
  eqB : ∀ p ∈ pos, XB p = p.2/(1 - (corr P XA XB p)^2)
    *(mB P XA XB p/(volB P XA XB p)^2
      - corr P XA XB p*(mA P XA XB p/(volA P XA XB p*volB P XA XB p)))
  den_pos : ∀ p ∈ pos, 0 < 1 - P.kA*XA p*DW XA p - P.kB*XB p*DW XB p
  zeroA : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → |XA p| < ε
  zeroB : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → |XB p| < ε
  infinityA : ∀ R ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p ∈ pos, |p.1| ≤ R → M < p.2 → |XA p - p.1| < ε
  infinityB : ∀ R ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p ∈ pos, |p.1| ≤ R → M < p.2 → |XB p - P.θB| < ε
  growth : ∃ (C : ℝ) (m : ℕ), ∀ p ∈ pos, |XA p| + |XB p| ≤ C*(1 + p.1^2)^m

/-- For these parameters no equilibrium of the wide class has a stationary distribution of positive
wealth. -/
def NoStationaryWealthWide (P : Par) : Prop :=
  ∀ XA XB : ℝ × ℝ → ℝ, WideEquilibrium P XA XB →
    ¬ ∃ μ : MeasureTheory.Measure (ℝ × ℝ), Stationary P XA XB μ

lemma WideEquilibrium.toSol (h : WideEquilibrium P XA XB) : Sol P XA XB :=
  ⟨h.smoothA, h.smoothB, h.eqA, h.eqB, fun p hp => one_div_pos.mpr (h.den_pos p hp)⟩

/-- (I2), before any bound of `H` is known. -/
lemma Sol.genH (hP : P.Admissible) (h : Sol P XA XB) (hp : p ∈ pos) :
    (P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).L (HH P XA XB) p = 2*P.r*HH P XA XB p
      - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P))
      + p.2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p
      + (P.kA*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).vsq XA p
        + P.kB*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).vsq XB p)/2 := by
  have hW : 0 < p.2 := hp
  have gA := gen_XA (h.den hp).2
  have gB := gen_XB (h.den hp).2
  have pr := h.profit hP hp
  rw [gen_eq hP h hp] at gA gB
  have hv : varW P XA XB p = p.2^2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
    change _ = p.2^2*((sAW P XA XB p/p.2)^2 + (sBW P XA XB p/p.2)^2 + (suW P XA XB p/p.2)^2)
    unfold varW; field_simp
  have hm : XA p*mA P XA XB p + XB p*mB P XA XB p
      = p.2*(P.G (e1 P XA XB) (e2 P XA XB) (e3 P XA XB)).sq p := by
    rw [hv] at pr
    refine mul_left_cancel₀ hW.ne' (pr.trans ?_); ring
  rw [L_HH (h.c2A hp) (h.c2B hp), ← hm]
  have eH : HH P XA XB p = (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))/2 := rfl
  rw [eH]
  linear_combination XA p*gA + XB p*gB

end KX
#print axioms KX.Sol.genH
