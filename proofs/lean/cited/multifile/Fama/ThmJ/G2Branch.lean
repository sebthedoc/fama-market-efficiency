import Mathlib
import Fama.M5.G2Sandwich

/-!
# Discharging the `Branch` hypothesis of `G2Sandwich` (without Brouwer / degree theory)

`G2Sandwich.lower_bound` assumes `Branch E L`: for every `N > 0` a *continuous* family `Y(ε)`
of solutions of the scaled hedger FOCs `(A + εΛ(y)) y = t a`, `t² = S/N`, `ε > 0`.

Writing `T_ε(y) := t • q(εΛ(y))` (`q(p) = (D+Σ+D·diag p)⁻¹ D a`), a FOC solution is exactly a
fixed point of `T_ε` (`foc_iff_fixed`).  For a merely continuous `Λ` the existence of a fixed
point is Brouwer (self-map of a compact convex set) and the continuity of a *branch* in `ε` is a
Leray–Schauder continuum statement; neither is available in Mathlib.  What is proved here
without them:

* `eq_of_ivt`       : the bare IVT step on a *compact* `ε`-range (no `Branch` needed).
* `branch_const`    : `Λ` independent of `y` (the Kyle-linear / price-taking case): `Branch`
                      holds for every `N`, `Y(ε) = t • q(εΛ)`.
* `q_lipschitz`     : `‖q(p) − q(p')‖_D² ≤ δ² A0 / (1+m)⁴` for `p, p' ≥ m`, `|p−p'| ≤ δ`
                      (uniform in `p`; elementary energy estimate, no spectral theory).
* `branchAt_lip`    : if `Λ` is `K`-Lipschitz in sup-distance and
                      `S K² A0 < 16 lo² d N`  (`d ≤ D_i`), the map `T_ε` is a *uniform*
                      contraction for all `ε ≥ 0`; hence a unique fixed point `Y(ε)` exists and
                      depends continuously on `ε`: `Branch` holds at that `N`.
* `lower_bound_at`  : the IVT lower bound needs `Branch` only at the single value `N`.
* `sandwich_lip`    : `ρ²_gen ≤ N_max ≤ ρ²_sup` as soon as `N* := S K² A0/(16 lo² d) < ρ²_gen`
                      (`K = 0`, i.e. constant `Λ`: `N* = 0`, unconditional).
-/

open Matrix Finset
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ

namespace Fama.ThmJ.G2Branch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-! ### 1. The IVT step on a compact `ε`-range -/

theorem eq_of_ivt (L : Load ι) {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b)
    {Y : ℝ → ι → ℝ} (hYc : ContinuousOn Y (Set.Icc a b))
    (hY : ∀ ε ∈ Set.Icc a b, FOC (E := E) L N (Y ε) ε)
    (h1 : N ≤ E.f (fun i => a * L.Λ (Y a) i))
    (h2 : E.f (fun i => b * L.Λ (Y b) i) ≤ N) :
    N ∈ EqSet (E := E) L := by
  set P : ℝ → ι → ℝ := fun ε i => ε * L.Λ (Y ε) i with hP
  set g : ℝ → ℝ := fun ε => E.f (P ε) with hg
  have hPnn : ∀ ε, 0 ≤ ε → ∀ i, 0 ≤ P ε i := fun ε hε i =>
    mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ i))
  have hPc : ContinuousOn P (Set.Icc a b) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact continuousOn_id.mul ((continuous_apply i).comp_continuousOn
      (L.cont.comp_continuousOn hYc))
  have hcont : ContinuousOn g (Set.Icc a b) := fun ε hε =>
    (continuousAt_f (E := E) (hPnn ε (ha.le.trans hε.1))).comp_continuousWithinAt (hPc ε hε)
  obtain ⟨ε, hε, hgε⟩ := intermediate_value_Icc' hab hcont ⟨h2, h1⟩
  have hεpos : 0 < ε := lt_of_lt_of_le ha hε.1
  refine ⟨Y ε, ε, hN, hεpos, hY ε hε, ?_⟩
  rw [foc_quad L hN hεpos.le (hY ε hε)]
  have : E.f (fun i => ε * L.Λ (Y ε) i) = N := hgε
  rw [this]
  exact div_self hN.ne'

/-- The lower bound needs the branch only at the single value `N` (restatement of
`G2Sandwich.lower_bound` with a pointwise branch hypothesis). -/
theorem lower_bound_at {L : Load ι} {N : ℝ} (hN : 0 < N) (hlt : N < E.rhoGen)
    (hB : ∃ Y : ℝ → ι → ℝ, ContinuousOn Y (Set.Ioi 0) ∧
      ∀ ε, 0 < ε → FOC (E := E) L N (Y ε) ε) :
    N ∈ EqSet (E := E) L := by
  obtain ⟨Y, hYc, hY⟩ := hB
  set P : ℝ → ι → ℝ := fun ε i => ε * L.Λ (Y ε) i with hP
  have hPnn : ∀ ε, 0 ≤ ε → ∀ i, 0 ≤ P ε i := fun ε hε i =>
    mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ i))
  have hPc : ContinuousOn P (Set.Ioi 0) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact continuousOn_id.mul ((continuous_apply i).comp_continuousOn
      (L.cont.comp_continuousOn hYc))
  have hf0 := continuousAt_f (E := E) (p := (0 : ι → ℝ)) (fun _ => le_refl _)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hf0 (E.rhoGen - N) (by linarith)
  set H : ℝ := max L.hi 1 with hH
  have hHpos : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛH : ∀ y i, L.Λ y i ≤ H := fun y i => (L.le_hi y i).trans (le_max_left _ _)
  set ε1 : ℝ := min 1 (δ / (2 * H)) with hε1
  have hε1pos : 0 < ε1 := lt_min one_pos (by positivity)
  have hε1H : ε1 * H ≤ δ / 2 := by
    have : ε1 ≤ δ / (2 * H) := min_le_right _ _
    calc ε1 * H ≤ δ / (2 * H) * H := by gcongr
      _ = δ / 2 := by field_simp
  have hg1 : N ≤ E.f (P ε1) := by
    have hd : dist (P ε1) 0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have h0 : 0 ≤ P ε1 i := hPnn ε1 hε1pos.le i
      have h1 : P ε1 i ≤ ε1 * H := mul_le_mul_of_nonneg_left (hΛH _ i) hε1pos.le
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg h0]
      linarith
    have := hδ' hd
    rw [Real.dist_eq, abs_lt] at this
    have e : E.f 0 = E.rhoGen := rfl
    linarith [this.1]
  set ε2 : ℝ := max ε1 (E.S * E.A0 / (N * L.lo)) with hε2
  have hA0 : 0 ≤ E.A0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hε12 : ε1 ≤ ε2 := le_max_left _ _
  have hε2pos : 0 < ε2 := lt_of_lt_of_le hε1pos hε12
  have hg2 : E.f (P ε2) ≤ N := by
    have hm : 0 ≤ ε2 * L.lo := by have := L.lo_pos; positivity
    have h1 := E.f_le_decay hm (p := P ε2) (fun i =>
      mul_le_mul_of_nonneg_left (L.lo_le _ i) hε2pos.le)
    have h2 : E.S * E.A0 / (N * L.lo) ≤ ε2 := le_max_right _ _
    have h3 : E.S * E.A0 ≤ N * (ε2 * L.lo) := by
      have := L.lo_pos
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    have h4 : E.S * (E.A0 / (4 * (1 + ε2 * L.lo))) ≤ N := by
      have hk : 0 < 4 * (1 + ε2 * L.lo) := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hk]
      nlinarith
    exact h1.trans h4
  exact eq_of_ivt L hN hε1pos hε12 (hYc.mono fun x hx => lt_of_lt_of_le hε1pos hx.1)
    (fun ε hε => hY ε (lt_of_lt_of_le hε1pos hε.1)) hg1 hg2

/-! ### 2. FOC solutions are fixed points of `T_ε` -/

/-- `T_ε(y) = t • q(εΛ(y))`, `t = √(S/N)`. -/
noncomputable def Tmap (L : Load ι) (N ε : ℝ) (y : ι → ℝ) : ι → ℝ :=
  Real.sqrt (E.S / N) • E.qv (fun i => ε * L.Λ y i)

lemma Gm_apply (p x : ι → ℝ) (i : ι) :
    (E.Gm p *ᵥ x) i = E.Dv i * x i + (E.Sig *ᵥ x) i + E.Dv i * p i * x i := by
  simp [Gm, add_mulVec, mulVec_diagonal]

lemma foc_of_fixed (L : Load ι) {N ε : ℝ} (hε : 0 ≤ ε) {y : ι → ℝ}
    (h : Tmap (E := E) L N ε y = y) : FOC (E := E) L N y ε := by
  intro i
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have hG := congrFun (E.Gm_qv hp) i
  set p : ι → ℝ := fun j => ε * L.Λ y j with hpdef
  have hy : y = Real.sqrt (E.S / N) • E.qv p := h.symm
  have hGy : (E.Gm p *ᵥ y) i
      = Real.sqrt (E.S / N) * (E.Dv i * E.a i) := by
    have e := congrArg (fun v => (E.Gm p *ᵥ v) i) hy
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at e
    rw [e, hG]
  rw [Gm_apply] at hGy
  have hd := (E.Dv_pos i).ne'
  field_simp
  linarith

/-! ### 3. Constant `Λ`: `Branch` holds unconditionally -/

/-- Constant loading `Λ(y) = λ` (`lo ≤ λ_i ≤ hi`): the Kyle-linear / price-taking case. -/
def constLoad (l : ι → ℝ) (lo hi : ℝ) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ l i)
    (h2 : ∀ i, l i ≤ hi) : Load ι where
  Λ := fun _ => l
  cont := continuous_const
  lo := lo
  hi := hi
  lo_pos := hlo
  lo_le := fun _ i => h1 i
  le_hi := fun _ i => h2 i

theorem branch_const (l : ι → ℝ) (lo hi : ℝ) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ l i)
    (h2 : ∀ i, l i ≤ hi) : Branch E (constLoad l lo hi hlo h1 h2) := by
  intro N hN
  refine ⟨fun ε => Real.sqrt (E.S / N) • E.qv (fun i => ε * l i), ?_, ?_⟩
  · intro ε hε
    have hp : ∀ i, 0 ≤ ε * l i := fun i =>
      mul_nonneg (le_of_lt hε) (hlo.le.trans (h1 i))
    have hlin : ContinuousAt (fun ε : ℝ => fun i => ε * l i) ε :=
      (continuous_pi fun i => continuous_id.mul continuous_const).continuousAt
    have hq0 : ContinuousAt E.qv (fun i => ε * l i) := continuousAt_qv (E := E) hp
    have hq : ContinuousAt (fun ε : ℝ => E.qv (fun i => ε * l i)) ε :=
      ContinuousAt.comp (f := fun ε : ℝ => fun i => ε * l i) hq0 hlin
    exact (hq.const_smul (Real.sqrt (E.S / N))).continuousWithinAt
  · intro ε hε
    exact foc_of_fixed _ hε.le (by simp [Tmap, constLoad])

/-! ### 4. Energy estimate: `q` is Lipschitz in `p`, uniformly -/

lemma am_gm {k x y : ℝ} (hk : 0 < k) : x * y ≤ x ^ 2 / (2 * k) + k * y ^ 2 / 2 := by
  have h : 0 ≤ (x - k * y) ^ 2 / (2 * k) := by positivity
  have e : x ^ 2 / (2 * k) + k * y ^ 2 / 2 - x * y = (x - k * y) ^ 2 / (2 * k) := by
    field_simp; ring
  linarith

lemma Q_bound {p : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) (hp : ∀ i, m ≤ p i) :
    ∑ i, E.Dv i * E.qv p i ^ 2 ≤ E.A0 / (1 + m) ^ 2 := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hm.trans (hp i)
  set q := E.qv p with hq
  have h1 := E.Gm_quad p q
  rw [E.Gm_qv hp0, dot_Da] at h1
  have hk : (0 : ℝ) < 1 + m := by linarith
  have h2 : m * ∑ i, E.Dv i * q i ^ 2 ≤ ∑ i, E.Dv i * p i * q i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hp i) (mul_nonneg (E.Dv_pos i).le (sq_nonneg (q i)))
      nlinarith
  have h3 : ∑ i, E.Dv i * E.a i * q i ≤
      ((1 + m) / 2) * ∑ i, E.Dv i * q i ^ 2 + E.A0 / (2 * (1 + m)) := by
    have hk2 : 0 < (1 + m) / 2 := by positivity
    have : ∑ i, E.Dv i * E.a i * q i ≤
        ∑ i, (((1 + m) / 2) * (E.Dv i * q i ^ 2) + E.Dv i * E.a i ^ 2 / (4 * ((1 + m) / 2))) :=
      Finset.sum_le_sum fun i _ => pt_ineq hk2 (E.Dv_pos i).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at this
    have e : 4 * ((1 + m) / 2) = 2 * (1 + m) := by ring
    rw [e] at this
    simpa [A0] using this
  have h4 := E.sig_quad_nonneg q
  have h5 : (1 + m) * ∑ i, E.Dv i * q i ^ 2 ≤ E.A0 / (2 * (1 + m)) +
      ((1 + m) / 2) * ∑ i, E.Dv i * q i ^ 2 := by
    nlinarith
  have h6 : (1 + m) / 2 * ∑ i, E.Dv i * q i ^ 2 ≤ E.A0 / (2 * (1 + m)) := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h7 : E.A0 / (2 * (1 + m)) * (2 * (1 + m)) = E.A0 := by field_simp
  nlinarith [h6, h7, mul_le_mul_of_nonneg_right h6 (by positivity : (0:ℝ) ≤ 2 * (1 + m))]

lemma q_diff {p p' : ι → ℝ} {m δ : ℝ} (hm : 0 ≤ m) (hp : ∀ i, m ≤ p i) (hp' : ∀ i, m ≤ p' i)
    (hδ : ∀ i, |p i - p' i| ≤ δ) :
    ∑ i, E.Dv i * (E.qv p i - E.qv p' i) ^ 2 ≤ δ ^ 2 * E.A0 / (1 + m) ^ 4 := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hm.trans (hp i)
  have hp0' : ∀ i, 0 ≤ p' i := fun i => hm.trans (hp' i)
  have hk : (0 : ℝ) < 1 + m := by linarith
  set q := E.qv p with hq
  set q' := E.qv p' with hq'
  set u : ι → ℝ := fun i => q i - q' i with hu
  have hGu : ∀ i, (E.Gm p *ᵥ u) i = -(E.Dv i * (p i - p' i) * q' i) := by
    intro i
    have e1 : u = q - q' := rfl
    have a1 := congrFun (E.Gm_qv hp0) i
    have a2 := congrFun (E.Gm_qv hp0') i
    rw [e1, mulVec_sub, Pi.sub_apply, a1]
    rw [Gm_apply] at a2 ⊢
    simp only [← hq'] at a2 ⊢
    nlinarith [a2]
  have hquad := E.Gm_quad p u
  have hlin : u ⬝ᵥ E.Gm p *ᵥ u = -∑ i, E.Dv i * (p i - p' i) * q' i * u i := by
    have : u ⬝ᵥ E.Gm p *ᵥ u = ∑ i, u i * (E.Gm p *ᵥ u) i := rfl
    rw [this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hGu i]; ring
  set U := ∑ i, E.Dv i * u i ^ 2 with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hsig := E.sig_quad_nonneg u
  have hDp : m * U ≤ ∑ i, E.Dv i * p i * u i ^ 2 := by
    rw [hU, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hp i) (mul_nonneg (E.Dv_pos i).le (sq_nonneg (u i)))
      nlinarith
  have hlow : (1 + m) * U ≤ -∑ i, E.Dv i * (p i - p' i) * q' i * u i := by
    rw [← hlin, hquad]; nlinarith
  have hpt : ∀ i, -(E.Dv i * (p i - p' i) * q' i * u i) ≤
      E.Dv i * (δ ^ 2 * q' i ^ 2 / (2 * (1 + m)) + (1 + m) * u i ^ 2 / 2) := by
    intro i
    have h1 := am_gm (k := 1 + m) (x := -((p i - p' i) * q' i)) (y := u i) hk
    have h2 : (p i - p' i) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by have := hδ i; rw [abs_le] at this; linarith)
      (by have := hδ i; rw [abs_le] at this; linarith)
    have h3 : ((-((p i - p' i) * q' i)) ^ 2) / (2 * (1 + m)) ≤ δ ^ 2 * q' i ^ 2 / (2 * (1 + m)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (-((p i - p' i) * q' i)) ^ 2 = (p i - p' i) ^ 2 * q' i ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hD := (E.Dv_pos i).le
    have : -(E.Dv i * (p i - p' i) * q' i * u i) = E.Dv i * (-((p i - p' i) * q' i) * u i) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hD
  have hsum : -∑ i, E.Dv i * (p i - p' i) * q' i * u i ≤
      δ ^ 2 * (∑ i, E.Dv i * q' i ^ 2) / (2 * (1 + m)) + (1 + m) * U / 2 := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [Finset.sum_neg_distrib] at this
    refine this.trans (le_of_eq ?_)
    have e1 : ∑ i, E.Dv i * (δ ^ 2 * q' i ^ 2 / (2 * (1 + m)) + (1 + m) * u i ^ 2 / 2)
        = ∑ i, (δ ^ 2 * (E.Dv i * q' i ^ 2) / (2 * (1 + m)) + (1 + m) * (E.Dv i * u i ^ 2) / 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.mul_sum]
  have hQ := Q_bound (E := E) hm hp'
  have hQ2 : δ ^ 2 * (∑ i, E.Dv i * q' i ^ 2) / (2 * (1 + m)) ≤ δ ^ 2 * (E.A0 / (1 + m) ^ 2) / (2 * (1 + m)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
  have h8 : (1 + m) * U / 2 ≤ δ ^ 2 * (E.A0 / (1 + m) ^ 2) / (2 * (1 + m)) := by linarith
  have h9 : U ≤ δ ^ 2 * E.A0 / (1 + m) ^ 4 := by
    have e : δ ^ 2 * (E.A0 / (1 + m) ^ 2) / (2 * (1 + m)) = (δ ^ 2 * E.A0 / (1 + m) ^ 4) * ((1 + m) / 2) := by
      field_simp
    rw [e] at h8
    have : (1 + m) / 2 * U ≤ (1 + m) / 2 * (δ ^ 2 * E.A0 / (1 + m) ^ 4) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  exact h9

lemma contAt_qv_comp {g : ℝ → ι → ℝ} {x : ℝ} (hg : ContinuousAt g x)
    (hnn : ∀ i, 0 ≤ g x i) : ContinuousAt (fun ε => E.qv (g ε)) x :=
  ContinuousAt.comp (g := E.qv) (continuousAt_qv (E := E) hnn) hg

/-! ### 5. Lipschitz `Λ`: `T_ε` is a uniform contraction, hence a continuous branch -/

section Lip

variable (L : Load ι) (N K d : ℝ)

/-- contraction modulus `κ = √(S/N) · K · √(A0/d) / (4 lo)`. -/
noncomputable def kappa : ℝ :=
  Real.sqrt (E.S / N) * K * Real.sqrt (E.A0 / d) / (4 * L.lo)

variable {L N K d}

lemma T_dist (_hN : 0 < N) (hK : 0 ≤ K) (hd : 0 < d) (hDd : ∀ i, d ≤ E.Dv i)
    (hLip : ∀ y z i, |L.Λ y i - L.Λ z i| ≤ K * dist y z)
    {ε : ℝ} (hε : 0 ≤ ε) (y z : ι → ℝ) :
    dist (Tmap (E := E) L N ε y) (Tmap (E := E) L N ε z) ≤ kappa (E := E) L N K d * dist y z := by
  set t := Real.sqrt (E.S / N) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  set r := Real.sqrt (E.A0 / d) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = E.A0 / d := Real.sq_sqrt (div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (E.Dv_pos i).le (sq_nonneg _)) hd.le)
  have hlo := L.lo_pos
  have hκ : kappa (E := E) L N K d = t * K * r / (4 * L.lo) := rfl
  have hκ0 : 0 ≤ kappa (E := E) L N K d := by rw [hκ]; positivity
  have hdy : 0 ≤ dist y z := dist_nonneg
  rw [dist_pi_le_iff (mul_nonneg hκ0 hdy)]
  intro i
  set m := ε * L.lo with hm
  have hm0 : 0 ≤ m := by positivity
  have hp : ∀ j, m ≤ ε * L.Λ y j := fun j => mul_le_mul_of_nonneg_left (L.lo_le _ j) hε
  have hp' : ∀ j, m ≤ ε * L.Λ z j := fun j => mul_le_mul_of_nonneg_left (L.lo_le _ j) hε
  have hδ : ∀ j, |ε * L.Λ y j - ε * L.Λ z j| ≤ ε * K * dist y z := by
    intro j
    rw [← mul_sub, abs_mul, abs_of_nonneg hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip y z j) hε
  have hq := q_diff (E := E) hm0 hp hp' hδ
  have hsingle : E.Dv i * (E.qv (fun j => ε * L.Λ y j) i - E.qv (fun j => ε * L.Λ z j) i) ^ 2 ≤
      ∑ j, E.Dv j * (E.qv (fun j => ε * L.Λ y j) j - E.qv (fun j => ε * L.Λ z j) j) ^ 2 :=
    Finset.single_le_sum (f := fun j => E.Dv j * (E.qv (fun j => ε * L.Λ y j) j
      - E.qv (fun j => ε * L.Λ z j) j) ^ 2)
      (fun j _ => mul_nonneg (E.Dv_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
  set u := E.qv (fun j => ε * L.Λ y j) i - E.qv (fun j => ε * L.Λ z j) i with hu
  have h1 : d * u ^ 2 ≤ (ε * K * dist y z) ^ 2 * E.A0 / (1 + m) ^ 4 :=
    calc d * u ^ 2 ≤ E.Dv i * u ^ 2 := mul_le_mul_of_nonneg_right (hDd i) (sq_nonneg _)
      _ ≤ _ := hsingle.trans hq
  have hk1 : (0 : ℝ) < (1 + m) ^ 2 := by positivity
  set B := t * (ε * K * dist y z) * r / (1 + m) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : (t * u) ^ 2 ≤ B ^ 2 := by
    have : B ^ 2 = t ^ 2 * (ε * K * dist y z) ^ 2 * (E.A0 / d) / ((1 + m) ^ 2) ^ 2 := by
      rw [hB, div_pow, mul_pow, mul_pow, hr2]
    rw [this, mul_pow]
    have h3 : u ^ 2 ≤ (ε * K * dist y z) ^ 2 * E.A0 / (1 + m) ^ 4 / d := by
      rw [le_div_iff₀ hd]; linarith
    calc t ^ 2 * u ^ 2 ≤ t ^ 2 * ((ε * K * dist y z) ^ 2 * E.A0 / (1 + m) ^ 4 / d) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by field_simp
  have h4 : |t * u| ≤ B := abs_le_of_sq_le_sq h2 hB0
  have h5 : B ≤ kappa (E := E) L N K d * dist y z := by
    have e : B = (t * K * r) * dist y z * (ε / (1 + m) ^ 2) := by
      rw [hB]; field_simp
    have h6 : ε / (1 + m) ^ 2 ≤ 1 / (4 * L.lo) := by
      rw [div_le_div_iff₀ hk1 (by positivity)]
      rw [hm]; nlinarith [sq_nonneg (1 - ε * L.lo)]
    have h7 : 0 ≤ (t * K * r) * dist y z := by positivity
    rw [e, hκ]
    calc (t * K * r) * dist y z * (ε / (1 + m) ^ 2)
        ≤ (t * K * r) * dist y z * (1 / (4 * L.lo)) := mul_le_mul_of_nonneg_left h6 h7
      _ = _ := by field_simp
  have e2 : Tmap (E := E) L N ε y i - Tmap (E := E) L N ε z i = t * u := by
    simp only [Tmap, Pi.smul_apply, smul_eq_mul, hu, ht]; ring
  rw [Real.dist_eq, e2]
  exact h4.trans h5

lemma contr (hN : 0 < N) (hK : 0 ≤ K) (hd : 0 < d) (hDd : ∀ i, d ≤ E.Dv i)
    (hLip : ∀ y z i, |L.Λ y i - L.Λ z i| ≤ K * dist y z)
    (hκ : kappa (E := E) L N K d < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ContractingWith ⟨kappa (E := E) L N K d, by
      have := L.lo_pos
      unfold kappa; positivity⟩ (Tmap (E := E) L N ε) := by
  refine ⟨hκ, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  exact T_dist hN hK hd hDd hLip hε y z

/-- **Branch from contraction.** -/
theorem branchAt_lip (hN : 0 < N) (hK : 0 ≤ K) (hd : 0 < d) (hDd : ∀ i, d ≤ E.Dv i)
    (hLip : ∀ y z i, |L.Λ y i - L.Λ z i| ≤ K * dist y z)
    (hκ : kappa (E := E) L N K d < 1) :
    ∃ Y : ℝ → ι → ℝ, ContinuousOn Y (Set.Ioi 0) ∧
      ∀ ε, 0 < ε → FOC (E := E) L N (Y ε) ε := by
  set κ := kappa (E := E) L N K d with hκdef
  have hκ0 : 0 ≤ κ := by
    have := L.lo_pos
    rw [hκdef]; unfold kappa; positivity
  obtain ⟨Y, hfix⟩ : ∃ Y : ℝ → ι → ℝ, ∀ ε, Tmap (E := E) L N (max ε 0) (Y ε) = Y ε :=
    ⟨fun ε => ContractingWith.fixedPoint (Tmap (E := E) L N (max ε 0))
      (contr hN hK hd hDd hLip hκ (le_max_right ε 0)), fun ε =>
      ContractingWith.fixedPoint_isFixedPt (contr hN hK hd hDd hLip hκ (le_max_right ε 0))⟩
  refine ⟨Y, ?_, ?_⟩
  · intro ε' hε'
    refine ContinuousAt.continuousWithinAt ?_
    -- h ε = T_ε (Y ε')
    set h : ℝ → ι → ℝ := fun ε => Tmap (E := E) L N (max ε 0) (Y ε') with hh
    have hlin : ContinuousAt (fun ε : ℝ => fun i => max ε 0 * L.Λ (Y ε') i) ε' :=
      (continuous_pi fun i => (continuous_id.max continuous_const).mul
        continuous_const).continuousAt
    have hq : ContinuousAt (fun ε : ℝ => E.qv (fun i => max ε 0 * L.Λ (Y ε') i)) ε' :=
      contAt_qv_comp (E := E) hlin fun i => mul_nonneg (le_max_right _ _)
        (L.lo_pos.le.trans (L.lo_le _ i))
    have hhc : ContinuousAt h ε' := hq.const_smul (Real.sqrt (E.S / N))
    have hh' : h ε' = Y ε' := hfix ε'
    rw [Metric.continuousAt_iff]
    intro η hη
    have hk1 : 0 < 1 - κ := by linarith
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hhc (η * (1 - κ)) (by positivity)
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    have h1 := hδ' hε
    rw [hh'] at h1
    have h2 : dist (Y ε) (h ε) ≤ κ * dist (Y ε) (Y ε') := by
      have := T_dist (E := E) hN hK hd hDd hLip (le_max_right ε 0) (Y ε) (Y ε')
      rw [hfix ε] at this
      exact this
    have h3 : dist (Y ε) (Y ε') ≤ dist (Y ε) (h ε) + dist (h ε) (Y ε') := dist_triangle _ _ _
    have h4 : (1 - κ) * dist (Y ε) (Y ε') < η * (1 - κ) := by nlinarith
    exact lt_of_mul_lt_mul_left (by linarith : (1 - κ) * dist (Y ε) (Y ε') < (1 - κ) * η) hk1.le
  · intro ε hε
    refine foc_of_fixed _ hε.le ?_
    have := hfix ε
    rwa [max_eq_left hε.le] at this

end Lip

/-- Squared form of the contraction condition: `S K² A0 < 16 lo² d N ⇒ κ < 1`. -/
lemma kappa_lt {L : Load ι} {N K d : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hd : 0 < d)
    (h : E.S * K ^ 2 * E.A0 < 16 * L.lo ^ 2 * d * N) : kappa (E := E) L N K d < 1 := by
  have hlo := L.lo_pos
  have hA0 : 0 ≤ E.A0 := Finset.sum_nonneg fun i _ => mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hS := E.S_pos
  set X := Real.sqrt (E.S / N) * K * Real.sqrt (E.A0 / d) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = E.S * K ^ 2 * E.A0 / (N * d) := by
    rw [hX, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : X ^ 2 < (4 * L.lo) ^ 2 := by
    rw [hX2, div_lt_iff₀ (by positivity)]; nlinarith
  have : X < 4 * L.lo := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  unfold kappa
  rw [div_lt_one (by positivity)]
  exact this

/-! ### 6. Lower bound and sandwich under the Lipschitz condition -/

/-- Lower bound with the contraction condition at the single value `N`. -/
theorem lower_bound_lip {L : Load ι} {N K d : ℝ} (hN : 0 < N) (hlt : N < E.rhoGen)
    (hK : 0 ≤ K) (hd : 0 < d) (hDd : ∀ i, d ≤ E.Dv i)
    (hLip : ∀ y z i, |L.Λ y i - L.Λ z i| ≤ K * dist y z)
    (h : E.S * K ^ 2 * E.A0 < 16 * L.lo ^ 2 * d * N) : N ∈ EqSet (E := E) L :=
  lower_bound_at hN hlt (branchAt_lip hN hK hd hDd hLip (kappa_lt hN hK hd h))

/-- **Sandwich under a Lipschitz loading**: if `N* := S K² A0 / (16 lo² d) < ρ²_gen`
then `ρ²_gen ≤ N_max ≤ ρ²_sup`.  For constant `Λ` (`K = 0`) `N* = 0`. -/
theorem sandwich_lip {L : Load ι} {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (hDd : ∀ i, d ≤ E.Dv i) (hLip : ∀ y z i, |L.Λ y i - L.Λ z i| ≤ K * dist y z)
    (hstar : E.S * K ^ 2 * E.A0 / (16 * L.lo ^ 2 * d) < E.rhoGen) :
    E.rhoGen ≤ Nmax (E := E) L ∧ Nmax (E := E) L ≤ E.rhoSup := by
  have hlo := L.lo_pos
  have hbdd : BddAbove (EqSet (E := E) L) := ⟨E.rhoSup, fun N hN => upper_bound L hN⟩
  have hpos : ∀ N ∈ EqSet (E := E) L, 0 ≤ N := by
    rintro N ⟨y, ε, h⟩; exact h.1.le
  refine ⟨?_, Real.sSup_le (fun N hN => upper_bound L hN) E.rhoSup_nonneg⟩
  by_contra hcon
  rw [not_le] at hcon
  have h0 : 0 ≤ Nmax (E := E) L := Real.sSup_nonneg hpos
  obtain ⟨N', h1, h2⟩ := exists_between (max_lt hcon hstar : max (Nmax (E := E) L) _ < E.rhoGen)
  have hN' : 0 < N' := lt_of_le_of_lt h0 ((le_max_left _ _).trans_lt h1)
  have hs : E.S * K ^ 2 * E.A0 / (16 * L.lo ^ 2 * d) < N' := (le_max_right _ _).trans_lt h1
  rw [div_lt_iff₀ (by positivity)] at hs
  have hmem := lower_bound_lip hN' h2 hK hd hDd hLip (by nlinarith)
  exact absurd (le_csSup hbdd hmem) (not_le.mpr ((le_max_left _ _).trans_lt h1))

/-- Constant `Λ`: the sandwich holds unconditionally (also directly from `branch_const`). -/
theorem sandwich_const (l : ι → ℝ) (lo hi : ℝ) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ l i)
    (h2 : ∀ i, l i ≤ hi) :
    E.rhoGen ≤ Nmax (E := E) (constLoad l lo hi hlo h1 h2) ∧
      Nmax (E := E) (constLoad l lo hi hlo h1 h2) ≤ E.rhoSup :=
  sandwich (branch_const (E := E) l lo hi hlo h1 h2)

end Fama.ThmJ.G2Branch

open Fama.ThmJ.G2Branch in
#print axioms eq_of_ivt
open Fama.ThmJ.G2Branch in
#print axioms branch_const
open Fama.ThmJ.G2Branch in
#print axioms q_diff
open Fama.ThmJ.G2Branch in
#print axioms branchAt_lip
open Fama.ThmJ.G2Branch in
#print axioms lower_bound_lip
open Fama.ThmJ.G2Branch in
#print axioms sandwich_lip
