import KX.Join
import XW.Step2

/-!
By-product: Xiong (2001), one asset, for all positive parameters. The equilibrium of the one-asset
model gives a `Core` with `X_B = 0`; so the condition `k² σ_y² ≤ 2 σ_F²` of `XW.LawMain` is not needed.
The class is the wide class `XW.Equilibrium`.
-/

open Filter Topology XW MeasureTheory

noncomputable section

namespace KX

/-- The two-asset parameters with an asset B of supply zero. -/
def one (Q : XW.Par) : Par := ⟨Q.σF, Q.σy, Q.lam, 0, 0, Q.k, Q.k, Q.r, Q.ρ⟩

/-- The Sharpe vector of the one-asset model. -/
def o1 (Q : XW.Par) (X : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := X p/p.2*sD Q X p
def o3 (Q : XW.Par) (X : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := X p/p.2*sy Q X p

variable {Q : XW.Par} {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma one_gen (hp : p ∈ pos) (f : ℝ × ℝ → ℝ) :
    XW.gen Q X f p = ((one Q).G (o1 Q X) (fun _ => 0) (o3 Q X)).L f p := by
  have hW : 0 < p.2 := hp
  change _ = -(Q.lam*(p.1-0))*Dy f p
    + p.2*(((X p/p.2*sD Q X p)^2 + 0^2 + (X p/p.2*sy Q X p)^2) - (Q.ρ-Q.r))*DW f p
    + Q.σy^2/2*Dy (Dy f) p
    + p.2^2*((X p/p.2*sD Q X p)^2 + 0^2 + (X p/p.2*sy Q X p)^2)/2*DW (DW f) p
    + Q.σy*(p.2*(X p/p.2*sy Q X p))*DW (Dy f) p
  unfold XW.gen sharpe2
  field_simp
  ring

theorem one_core (hP : Q.Admissible) (hX : XW.Equilibrium Q X) {c : ℝ}
    (h2 : ∀ p ∈ pos, |X p| ≤ |p.1| + c) :
    Core (one Q) (o1 Q X) (fun _ => 0) (o3 Q X) X (fun _ => 0) Q.k (Q.k*c^2) := by
  have hk := hP.k
  have cX : ContinuousOn X pos := hX.smooth.continuousOn
  have cam : ContinuousOn (XW.amp Q X) pos := fun p hp =>
    (continuousAt_const.div (continuousAt_const.sub
      ((continuousAt_const.mul (hX.c2 hp).continuousAt).mul
        (contAt_DW ((hX.c2 hp).of_le (by norm_num))))) (hX.amp_pos p hp).ne').continuousWithinAt
  have cy : ContinuousOn (Dy X) pos := fun p hp =>
    (contAt_Dy ((hX.c2 hp).of_le (by norm_num))).continuousWithinAt
  have cn : ContinuousOn (fun p : ℝ × ℝ => X p/p.2) pos :=
    cX.div continuousOn_snd fun _ hp => ne_of_gt hp
  have dW : ∀ p ∈ pos, DW (HH (one Q) X (fun _ => 0)) p = Q.k*X p*DW X p := fun p hp => by
    rw [DW_HH (hX.c2 hp) contDiffAt_const, DW_const]; change Q.k*_*_ + _ = _; ring
  have dy : ∀ p ∈ pos, Dy (HH (one Q) X (fun _ => 0)) p = Q.k*X p*Dy X p := fun p hp => by
    rw [Dy_HH (hX.c2 hp) contDiffAt_const, Dy_const]; change Q.k*_*_ + _ = _; ring
  refine ⟨⟨hP.σF, hP.σy, hP.lam, hk, hk, hP.r, hP.ρ⟩, hk.le, by positivity,
    fun p hp => hX.c2 hp, fun p _ => contDiffAt_const, cn.mul (continuousOn_const.mul cam),
    continuousOn_const, cn.mul ((continuousOn_const.mul (continuousOn_const.sub cy)).mul cam).neg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [dW p hp]; linarith [hX.amp_pos p hp]
  · intro p hp
    have hW : 0 < p.2 := hp
    change p.2*(X p/p.2*sD Q X p) = Q.σF*X p + DW _ p*(p.2*(X p/p.2*sD Q X p))
    have e : p.2*(X p/p.2*sD Q X p) = X p*sD Q X p := by field_simp
    have h := sD_eq hP hX hp
    unfold vD at h
    rw [dW p hp, e]; linear_combination X p*h
  · intro p hp
    change p.2*0 = Q.σF*0 + DW _ p*(p.2*0); ring
  · intro p hp
    have hW : 0 < p.2 := hp
    change p.2*(X p/p.2*sy Q X p) = -(Q.k*Q.σy*X p)
      + (Q.σy*Dy _ p + DW _ p*(p.2*(X p/p.2*sy Q X p)))
    have e : p.2*(X p/p.2*sy Q X p) = X p*sy Q X p := by field_simp
    have h := sy_eq hP hX hp
    unfold vy at h
    rw [dW p hp, dy p hp, e]; linear_combination X p*h
  · intro p hp
    have hW : 0 < p.2 := hp
    have h := gen_X hP hX hp
    rw [one_gen hp] at h
    rw [L_HH (hX.c2 hp) contDiffAt_const, h]
    change Q.k*X p*_ + Q.k*0*_ + _ = 2*Q.r*((Q.k*(X p*X p) + Q.k*(0*0))/2)
      - (Q.k*(X p*((Q.lam+Q.r)*(p.1-0) + Q.r*0)) + Q.k*(0*(Q.r*0)))
      + p.2*((X p/p.2*sD Q X p)^2 + 0^2 + (X p/p.2*sy Q X p)^2) + _
    have e : Q.k*X p*(X p/p.2*((sD Q X p)^2+(sy Q X p)^2)/Q.k)
        = p.2*((X p/p.2*sD Q X p)^2 + 0^2 + (X p/p.2*sy Q X p)^2) := by field_simp; ring
    linear_combination e
  · intro p hp
    have h := pow_le_pow_left₀ (abs_nonneg _) (h2 p hp) 2
    rw [sq_abs] at h
    have h' : (X p)^2 ≤ 2*p.1^2 + 2*c^2 := by nlinarith [sq_abs p.1, sq_nonneg (|p.1| - c)]
    change (Q.k*(X p*X p) + Q.k*(0*0))/2 ≤ Q.k*(p.1-0)^2 + Q.k*c^2
    have := mul_le_mul_of_nonneg_left h' hk.le
    linarith
  · intro R ε hε
    obtain ⟨δ, hδ, k⟩ := hX.zero R (√(ε/Q.k)) (Real.sqrt_pos.mpr (by positivity))
    refine ⟨δ, hδ, fun p hp h1 h3 => ?_⟩
    have h := pow_lt_pow_left₀ (k p hp h1 h3) (abs_nonneg _) (n := 2) (by norm_num)
    rw [sq_abs, Real.sq_sqrt (by positivity), lt_div_iff₀ hk] at h
    change (Q.k*(X p*X p) + Q.k*(0*0))/2 < ε
    linarith

/-- The bound for one asset. -/
theorem one_bound (hP : Q.Admissible) (hX : XW.Equilibrium Q X) {c : ℝ}
    (hb : ∀ p ∈ pos, |X p| ≤ |p.1| + c) {γ a2 m : ℝ} (hγ : 0 < γ)
    (hγA : γ*(one Q).kA ≤ (one Q).σF^2) (hγB : γ*(one Q).kB ≤ (one Q).σF^2) (hm : 0 < m)
    (hm1 : (one Q).σ^2 ≤ 2*(one Q).r*m) (ha : 0 < a2)
    (h1 : 4*s2 (one Q) ≤ a2*γ^2) (h2 : 4*s0 (one Q) ≤ a2*γ^2*m) (h3 : 2*(one Q).σ^2 ≤ 27*a2*γ*m^2)
    {μ : Measure (ℝ × ℝ)} (S : XW.Stationary Q X μ) :
    (one Q).ρ - (one Q).r ≤ C1 (one Q) Q.k (Q.k*c^2) a2 m := by
  have K := one_core hP hX hb
  have I : ((one Q).G (o1 Q X) (fun _ => 0) (o3 Q X)).Invariant μ := by
    refine ⟨S.prob, S.positive, fun f f1 f2 f3 => ?_⟩
    refine Eq.trans (integral_congr_ae ?_) (S.invariant f f1 f2 f3)
    filter_upwards [S.positive] with p hp using (one_gen hp f).symm
  have hn := step3 K hγ hγA hγB hm hm1 ha h1 h2 h3
  exact law_bound K ha.le hm.le hn I

/-- **Xiong (2001), for all positive parameters**: there is `ρ₀ ≥ r` such that for every `ρ > ρ₀` no
equilibrium of the wide class has a stationary distribution of positive wealth. -/
theorem one_asset_large_rho {σF σy lam k r : ℝ} (h1 : 0 < σF) (h2 : 0 < σy) (h3 : 0 < lam)
    (h4 : 0 < k) (h5 : 0 < r) :
    ∃ ρ₀, r ≤ ρ₀ ∧ ∀ ρ, ρ₀ < ρ → XW.NoStationaryWealth ⟨σF, σy, lam, k, r, ρ⟩ := by
  obtain ⟨γ, a, m, kk⟩ := exists_numbers (lam := lam) 0 0 h1 h2 h4 h4 h5
  obtain ⟨d, hd⟩ : ∃ d, d = (lam*σy/2 + σy/4 + σy)/r := ⟨_, rfl⟩
  have hrd : r*d = lam*σy/2 + σy/4 + σy := by rw [hd]; field_simp
  obtain ⟨C, hC⟩ : ∃ C, C = C1 ⟨σF, σy, lam, 0, 0, k, k, r, 0⟩ k (k*(σy/2+d)^2) a m := ⟨_, rfl⟩
  refine ⟨r + max 0 C, by linarith [le_max_left 0 C], fun ρ hρ => ?_⟩
  have m1 := le_max_left 0 C
  have m2 := le_max_right 0 C
  have hP : XW.Par.Admissible ⟨σF, σy, lam, k, r, ρ⟩ :=
    ⟨h1, h2, h3, h4, h5, by change r < ρ; linarith⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := kk ρ
  rintro X hX ⟨μ, S⟩
  have s2 := step2 hP hX (m := σy) (d := d) h2 (by
    change lam*σy/2 + σy^2/(4*σy) < r*d
    have : σy^2/(4*σy) = σy/4 := by field_simp
    rw [this, hrd]; linarith)
  have b := one_bound hP hX s2 k1 k2 k3 k4 k5 k6 k7 k8 k9 S
  change ρ - r ≤ C1 ⟨σF, σy, lam, 0, 0, k, k, r, 0⟩ k (k*(σy/2+d)^2) a m at b
  rw [← hC] at b
  linarith

end KX
#print axioms KX.one_asset_large_rho
