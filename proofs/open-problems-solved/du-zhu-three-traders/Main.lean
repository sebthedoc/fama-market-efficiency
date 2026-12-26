/-
  Du and Zhu (JET 2017), Section 4, p. 296: open problem:
  "it remains an open question whether nonlinear equilibria exist for {n = 3, α < 1}."

  We prove in Lean 4 (no sorry, no new axioms) that NO nonlinear equilibria exist
  in the class of Proposition 3 for n = 3 and α ∈ (0, 1):
    - at every clearing price, x_i(p*(s); s_i) = (3α - 2) / (2λ) * (s_i - p*(s));
    - if α ≤ 2/3, no equilibrium in this class exists;
    - if α > 2/3, the linear equilibrium belongs to the class.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace DuZhu

open scoped BigOperators
open Filter Topology Set

noncomputable section

/-- Trader index: three traders (`Fin 3`). -/
abbrev Trader := Fin 3

/-- Value of trader `i` at signal profile `s : Fin 3 → ℝ`:
    `v_i(s) = α * s_i + ((1 - α) / 2) * ∑_{j ≠ i} s_j`. -/
def val (α : ℝ) (s : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  α * s i + ((1 - α) / 2) * ∑ j ∈ Finset.univ.erase i, s j

/-- Payoff of trader `i` given value `v`, quantity `q`, price `p`, and quadratic cost `λ`:
    `v * q - (λ / 2) * q^2 - p * q`. -/
def payoff (lam v q p : ℝ) : ℝ :=
  v * q - (lam / 2) * q ^ 2 - p * q

/-- Class of ex post equilibria in Du and Zhu (JET 2017), Section 4, Proposition 3,
    for `n = 3` symmetric traders, `α ∈ (0, 1)`, `λ > 0`, signals in `[lo, hi]^3`
    (`lo < hi`), prices in an arbitrary open set `P ⊆ ℝ` containing the clearing prices,
    strategies `x_i(p, s)` twice continuously differentiable on `P × (lo, hi)` and continuous on `P × [lo, hi]`, with
    `∂x_i/∂p < 0` and `∂x_i/∂s > 0` (not assumed symmetric), and `x_i(·, s)` strictly
    decreasing on `P`. -/
structure EqClass (α lam lo hi : ℝ) where
  hα0 : 0 < α
  hα1 : α < 1
  hlam : 0 < lam
  hlo_hi : lo < hi
  /-- Open set of admissible prices containing all market-clearing prices. -/
  P : Set ℝ
  hP_open : IsOpen P
  /-- Demand schedules `x i (p, s)` (not assumed symmetric). -/
  x : Fin 3 → ℝ × ℝ → ℝ
  /-- Twice continuously differentiable for signals inside the interval. -/
  hC2 : ∀ i, ContDiffOn ℝ 2 (x i) (P ×ˢ Ioo lo hi)
  /-- Jointly continuous up to the end points of the signal interval. -/
  hcont : ∀ i, ContinuousOn (x i) (P ×ˢ Icc lo hi)
  /-- Strictly downward sloping in price: `∂x_i/∂p < 0` on `P × (lo, hi)`. -/
  hdp : ∀ i p s, p ∈ P → s ∈ Ioo lo hi → deriv (fun p' => x i (p', s)) p < 0
  /-- Globally strictly decreasing in price on `P` (follows automatically if `P` is an interval). -/
  hdp_anti : ∀ i s, s ∈ Icc lo hi → StrictAntiOn (fun p => x i (p, s)) P
  /-- Strictly upward sloping in own signal: `∂x_i/∂s > 0` on `P × (lo, hi)`. -/
  hds : ∀ i p s, p ∈ P → s ∈ Ioo lo hi → 0 < deriv (fun s' => x i (p, s')) s
  /-- Market-clearing price at every signal profile `s ∈ [lo, hi]^3`. -/
  pStar : (Fin 3 → ℝ) → ℝ
  hp_mem : ∀ s, (∀ i, s i ∈ Icc lo hi) → pStar s ∈ P
  hclear : ∀ s, (∀ i, s i ∈ Icc lo hi) → ∑ i, x i (pStar s, s i) = 0
  /-- Ex post best response over all prices `p' ∈ P`. -/
  hbr : ∀ s, (∀ i, s i ∈ Icc lo hi) → ∀ i p', p' ∈ P →
    payoff lam (val α s i) (- ∑ j ∈ Finset.univ.erase i, x j (p', s j)) p' ≤
    payoff lam (val α s i) (x i (pStar s, s i)) (pStar s)

section LinearEquilibrium

/-- For `α ∈ (2/3, 1)` and `λ > 0`, the linear demand equilibrium belongs to `EqClass`. -/
noncomputable def linearEq {α lam lo hi : ℝ}
    (hα0 : 2 / 3 < α) (hα1 : α < 1) (hlam : 0 < lam) (hlo_hi : lo < hi) :
    EqClass α lam lo hi :=
  let c : ℝ := (3 * α - 2) / (2 * lam)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  { hα0 := by linarith
    hα1 := hα1
    hlam := hlam
    hlo_hi := hlo_hi
    P := Set.univ
    hP_open := isOpen_univ
    x := fun _ q => c * (q.2 - q.1)
    hC2 := fun _ => (contDiff_const.mul (contDiff_snd.sub contDiff_fst)).contDiffOn
    hcont := fun _ => (continuous_const.mul (continuous_snd.sub continuous_fst)).continuousOn
    hdp := fun _ p s _ _ => by
      have hd : HasDerivAt (fun p' => c * (s - p')) (-c) p := by
        simpa using (hasDerivAt_const p s |>.sub (hasDerivAt_id p)).const_mul c
      rw [hd.deriv]; linarith
    hdp_anti := fun _ s _ p1 _ p2 _ hlt => by
      show c * (s - p2) < c * (s - p1)
      nlinarith
    hds := fun _ p s _ _ => by
      have hd : HasDerivAt (fun s' => c * (s' - p)) c s := by
        simpa using (hasDerivAt_id s |>.sub (hasDerivAt_const s p)).const_mul c
      rw [hd.deriv]; exact hc
    pStar := fun s => (s 0 + s 1 + s 2) / 3
    hp_mem := fun _ _ => mem_univ _
    hclear := fun s _ => by
      simp [Fin.sum_univ_three]
      ring
    hbr := fun s _ i p' _ => by
      have hsum_erase : ∀ (f : Fin 3 → ℝ),
          ∑ j ∈ Finset.univ.erase i, f j = f 0 + f 1 + f 2 - f i := by
        intro f
        have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        rw [Fin.sum_univ_three] at this
        linarith
      simp only [val, payoff, hsum_erase]
      set p := (s 0 + s 1 + s 2) / 3
      set d := p' - p
      have hsum_s : s 0 + s 1 + s 2 = 3 * p := by ring
      have hq' : - (c * (s 0 - p') + c * (s 1 - p') + c * (s 2 - p') - c * (s i - p')) =
          c * (s i - p) + 2 * c * d := by
        linear_combination -c * hsum_s
      rw [hq']
      have hv : α * s i + (1 - α) / 2 * (s 0 + s 1 + s 2 - s i) =
          p + (3 * α - 1) / 2 * (s i - p) := by
        linear_combination (1 - α) / 2 * hsum_s
      rw [hv]
      have hdiff :
          (p + (3 * α - 1) / 2 * (s i - p)) * (c * (s i - p) + 2 * c * d) -
            lam / 2 * (c * (s i - p) + 2 * c * d) ^ 2 -
            p' * (c * (s i - p) + 2 * c * d) -
          ((p + (3 * α - 1) / 2 * (s i - p)) * (c * (s i - p)) -
            lam / 2 * (c * (s i - p)) ^ 2 -
            p * (c * (s i - p))) =
          -(2 * c + 2 * lam * c ^ 2) * d ^ 2 := by
        have hlc : lam * c = (3 * α - 2) / 2 := by
          dsimp [c]; field_simp
        have hp' : p' = p + d := by dsimp [d]; ring
        rw [hp']
        linear_combination -2 * c * d * (s i - p) * hlc
      have hcoeff : 0 ≤ 2 * c + 2 * lam * c ^ 2 := by positivity
      nlinarith [sq_nonneg d, mul_nonneg hcoeff (sq_nonneg d)] }

end LinearEquilibrium

/-! ### Section 1: Uniqueness and continuity of the market-clearing price -/

lemma EqClass.clear_strictAntiOn {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ∈ Icc lo hi) :
    StrictAntiOn (fun p => ∑ i, E.x i (p, s i)) E.P := by
  intro p1 hp1 p2 hp2 hlt
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact E.hdp_anti i (s i) (hs i) hp1 hp2 hlt

lemma EqClass.pStar_eq_of_clear {α lam lo hi : ℝ} (E : EqClass α lam lo hi)
    {s : Fin 3 → ℝ} (hs : ∀ i, s i ∈ Icc lo hi) {p : ℝ} (hp : p ∈ E.P)
    (hclear : ∑ i, E.x i (p, s i) = 0) : p = E.pStar s :=
  (E.clear_strictAntiOn s hs).injOn hp (E.hp_mem s hs) (hclear.trans (E.hclear s hs).symm)

lemma EqClass.continuousOn_pStar {α lam lo hi : ℝ} (E : EqClass α lam lo hi) :
    ContinuousOn E.pStar {s | ∀ i, s i ∈ Icc lo hi} := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set p := E.pStar s
  have hp : p ∈ E.P := E.hp_mem s hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp E.hP_open p hp
  set ε' := min (ε / 2) (r / 2)
  have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
  have hpm : p - ε' ∈ E.P := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_right (ε / 2) (r / 2)])
  have hpp : p + ε' ∈ E.P := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right (ε / 2) (r / 2)])
  have hpos : 0 < ∑ i, E.x i (p - ε', s i) := by
    rw [← E.hclear s hs]
    exact E.clear_strictAntiOn s hs hpm hp (by linarith)
  have hneg : ∑ i, E.x i (p + ε', s i) < 0 := by
    rw [← E.hclear s hs]
    exact E.clear_strictAntiOn s hs hp hpp (by linarith)
  have hcont_m : ContinuousWithinAt (fun s' : Fin 3 → ℝ => ∑ i, E.x i (p - ε', s' i)) {s | ∀ i, s i ∈ Icc lo hi} s := by
    have h1 : ∀ i : Fin 3, ContinuousWithinAt (fun s' : Fin 3 → ℝ => E.x i (p - ε', s' i))
        {s | ∀ i, s i ∈ Icc lo hi} s := fun i => by
      have hc : ContinuousWithinAt (fun s' : Fin 3 → ℝ => (p - ε', s' i))
          {s | ∀ i, s i ∈ Icc lo hi} s :=
        (continuousAt_const.prodMk (continuous_apply i).continuousAt).continuousWithinAt
      exact ContinuousWithinAt.comp (g := E.x i) (f := fun s' : Fin 3 → ℝ => (p - ε', s' i))
        (t := E.P ×ˢ Icc lo hi) (E.hcont i (p - ε', s i) ⟨hpm, hs i⟩) hc
        (fun s' hs' => ⟨hpm, hs' i⟩)
    simp only [Fin.sum_univ_three]
    exact ((h1 0).add (h1 1)).add (h1 2)
  have hcont_p : ContinuousWithinAt (fun s' : Fin 3 → ℝ => ∑ i, E.x i (p + ε', s' i)) {s | ∀ i, s i ∈ Icc lo hi} s := by
    have h1 : ∀ i : Fin 3, ContinuousWithinAt (fun s' : Fin 3 → ℝ => E.x i (p + ε', s' i))
        {s | ∀ i, s i ∈ Icc lo hi} s := fun i => by
      have hc : ContinuousWithinAt (fun s' : Fin 3 → ℝ => (p + ε', s' i))
          {s | ∀ i, s i ∈ Icc lo hi} s :=
        (continuousAt_const.prodMk (continuous_apply i).continuousAt).continuousWithinAt
      exact ContinuousWithinAt.comp (g := E.x i) (f := fun s' : Fin 3 → ℝ => (p + ε', s' i))
        (t := E.P ×ˢ Icc lo hi) (E.hcont i (p + ε', s i) ⟨hpp, hs i⟩) hc
        (fun s' hs' => ⟨hpp, hs' i⟩)
    simp only [Fin.sum_univ_three]
    exact ((h1 0).add (h1 1)).add (h1 2)
  have hev_m : ∀ᶠ s' in 𝓝[{s | ∀ i, s i ∈ Icc lo hi}] s, 0 < ∑ i, E.x i (p - ε', s' i) :=
    hcont_m.eventually (Ioi_mem_nhds hpos)
  have hev_p : ∀ᶠ s' in 𝓝[{s | ∀ i, s i ∈ Icc lo hi}] s, ∑ i, E.x i (p + ε', s' i) < 0 :=
    hcont_p.eventually (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev_m.and hev_p))
  refine ⟨δ, hδ, fun s' hs' hd => ?_⟩
  obtain ⟨hm', hp'⟩ := hδ_sub hd hs'
  have hmem' : E.pStar s' ∈ E.P := E.hp_mem s' hs'
  have hgt : p - ε' < E.pStar s' := by
    by_contra hle; push Not at hle
    have := (E.clear_strictAntiOn s' hs').antitoneOn hmem' hpm hle
    rw [E.hclear s' hs'] at this
    linarith
  have hlt : E.pStar s' < p + ε' := by
    by_contra hle; push Not at hle
    have := (E.clear_strictAntiOn s' hs').antitoneOn hpp hmem' hle
    rw [E.hclear s' hs'] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

/-! ### Section 2: Step 0: Local inverse demand and ex post first-order condition (F) -/

/-- The partial derivative `∂x_i/∂p` evaluated at `(p, s)`. -/
def EqClass.dp {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3) (q : ℝ × ℝ) : ℝ :=
  deriv (fun p' => E.x i (p', q.2)) q.1

/-- The partial derivative `∂x_i/∂s` evaluated at `(p, s)`. -/
def EqClass.ds {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3) (q : ℝ × ℝ) : ℝ :=
  deriv (fun s' => E.x i (q.1, s')) q.2

lemma EqClass.contDiffAt_x {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p s : ℝ} (hp : p ∈ E.P) (hsI : s ∈ Ioo lo hi) : ContDiffAt ℝ 2 (E.x i) (p, s) :=
  (E.hC2 i).contDiffAt ((E.hP_open.prod isOpen_Ioo).mem_nhds ⟨hp, hsI⟩)

lemma EqClass.dp_eq_fderiv {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p s : ℝ} (hp : p ∈ E.P) (hsI : s ∈ Ioo lo hi) :
    E.dp i (p, s) = fderiv ℝ (E.x i) (p, s) (1, 0) := by
  have hd : DifferentiableAt ℝ (E.x i) (p, s) :=
    (E.contDiffAt_x i hp hsI).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun p' => E.x i (p', s)) (fderiv ℝ (E.x i) (p, s) (1, 0)) p :=
    hd.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_id p).prodMk (hasDerivAt_const p s))
  exact hcomp.deriv

lemma EqClass.ds_eq_fderiv {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p s : ℝ} (hp : p ∈ E.P) (hsI : s ∈ Ioo lo hi) :
    E.ds i (p, s) = fderiv ℝ (E.x i) (p, s) (0, 1) := by
  have hd : DifferentiableAt ℝ (E.x i) (p, s) :=
    (E.contDiffAt_x i hp hsI).differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun s' => E.x i (p, s')) (fderiv ℝ (E.x i) (p, s) (0, 1)) s :=
    hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  exact hcomp.deriv

lemma EqClass.contDiffAt_dp {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p s : ℝ} (hp : p ∈ E.P) (hsI : s ∈ Ioo lo hi) : ContDiffAt ℝ 1 (E.dp i) (p, s) := by
  have heq : E.dp i =ᶠ[𝓝 (p, s)] fun q => fderiv ℝ (E.x i) q (1, 0) := by
    filter_upwards [(E.hP_open.prod isOpen_Ioo).mem_nhds ⟨hp, hsI⟩] with q hq
    exact E.dp_eq_fderiv i hq.1 hq.2
  have hc1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ (E.x i) q (1, 0)) (p, s) :=
    ((E.contDiffAt_x i hp hsI).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact hc1.congr_of_eventuallyEq heq

lemma EqClass.contDiffAt_ds {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p s : ℝ} (hp : p ∈ E.P) (hsI : s ∈ Ioo lo hi) : ContDiffAt ℝ 1 (E.ds i) (p, s) := by
  have heq : E.ds i =ᶠ[𝓝 (p, s)] fun q => fderiv ℝ (E.x i) q (0, 1) := by
    filter_upwards [(E.hP_open.prod isOpen_Ioo).mem_nhds ⟨hp, hsI⟩] with q hq
    exact E.ds_eq_fderiv i hq.1 hq.2
  have hc1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ (E.x i) q (0, 1)) (p, s) :=
    ((E.contDiffAt_x i hp hsI).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact hc1.congr_of_eventuallyEq heq

/-- Local inverse demand `f_i(p, y)` satisfying `x_i(p, f_i(p, y)) = y` near `(p0, y0)`,
    constructed by the `C^2` inverse function theorem applied to `(p, s) ↦ (p, x_i(p, s))`. -/
lemma EqClass.exists_local_inv {α lam lo hi : ℝ} (E : EqClass α lam lo hi) (i : Fin 3)
    {p0 s0 : ℝ} (hp0 : p0 ∈ E.P) (hs0 : s0 ∈ Ioo lo hi) :
    ∃ (f : ℝ × ℝ → ℝ),
      ContDiffAt ℝ 2 f (p0, E.x i (p0, s0)) ∧
      f (p0, E.x i (p0, s0)) = s0 ∧
      (∀ᶠ q in 𝓝 (p0, E.x i (p0, s0)), q.1 ∈ E.P ∧ E.x i (q.1, f q) = q.2) ∧
      (∀ᶠ q in 𝓝 (p0, E.x i (p0, s0)),
        HasDerivAt (fun y => f (q.1, y)) (1 / E.ds i (q.1, f q)) q.2) := by
  set y0 := E.x i (p0, s0)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, E.x i q)
  have hΦ_cd : ContDiffAt ℝ 2 Φ (p0, s0) :=
    contDiffAt_fst.prodMk (E.contDiffAt_x i hp0 hs0)
  have hdp0 : E.dp i (p0, s0) = fderiv ℝ (E.x i) (p0, s0) (1, 0) := E.dp_eq_fderiv i hp0 hs0
  have hds0 : E.ds i (p0, s0) = fderiv ℝ (E.x i) (p0, s0) (0, 1) := E.ds_eq_fderiv i hp0 hs0
  have hds_pos : 0 < E.ds i (p0, s0) := E.hds i p0 s0 hp0 hs0
  set a := E.dp i (p0, s0)
  set b := E.ds i (p0, s0)
  have hb_ne : b ≠ 0 := ne_of_gt hds_pos
  -- Build the explicit continuous linear equiv `L` equal to `fderiv ℝ Φ (p0, s0)`
  let Lclm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-a / b) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / b) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse Lclm Linv
      (fun v => by ext <;> simp [Lclm, Linv]; field_simp; ring)
      (fun w => by ext <;> simp [Lclm, Linv]; field_simp; ring)
  have hΦ_hd : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p0, s0) := by
    have hx_hd : HasFDerivAt (E.x i) (fderiv ℝ (E.x i) (p0, s0)) (p0, s0) :=
      ((E.contDiffAt_x i (p := p0) (s := s0) hp0 hs0).differentiableAt (by norm_num)).hasFDerivAt
    have hL2 : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        fderiv ℝ (E.x i) (p0, s0) := by
      apply ContinuousLinearMap.ext; intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_rhs => rw [hv]
      rw [map_add, map_smul, map_smul, ← hdp0, ← hds0]
      simp [L, Lclm, a, b]
      ring
    have hΦ2 : HasFDerivAt (E.x i) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)) (p0, s0) := by
      rw [hL2]; exact hx_hd
    exact (hasFDerivAt_fst (p := (p0, s0))).prodMk hΦ2
  have hstrict : HasStrictFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p0, s0) :=
    hΦ_cd.hasStrictFDerivAt hΦ_hd (by norm_num)
  let Ψ := hstrict.localInverse Φ L (p0, s0)
  have hΨ_cd : ContDiffAt ℝ 2 Ψ (p0, y0) := by
    change ContDiffAt ℝ 2 (hstrict.localInverse Φ L (p0, s0)) (Φ (p0, s0))
    exact hΦ_cd.to_localInverse hΦ_hd (by norm_num)
  have hright : ∀ᶠ q in 𝓝 (p0, y0), Φ (Ψ q) = q :=
    hstrict.eventually_right_inverse
  refine ⟨fun q => (Ψ q).2, contDiffAt_snd.comp (p0, y0) hΨ_cd, ?_, ?_, ?_⟩
  · -- value at (p0, y0)
    change (hstrict.localInverse Φ L (p0, s0) (Φ (p0, s0))).2 = s0
    rw [hstrict.localInverse_apply_image]
  · -- right inverse property on neighborhood
    filter_upwards [hright, continuousAt_fst.eventually (E.hP_open.mem_nhds hp0)] with q hq hqP
    refine ⟨hqP, ?_⟩
    have h1 : (Ψ q).1 = q.1 := by simpa [Φ] using congrArg Prod.fst hq
    have h2 : E.x i (Ψ q) = q.2 := by simpa [Φ] using congrArg Prod.snd hq
    have h3 : (q.1, (Ψ q).2) = Ψ q := Prod.ext h1.symm rfl
    rw [h3, h2]
  · -- partial derivative ∂f/∂y = 1 / ∂x/∂s
    have hΨ_diff : ∀ᶠ q in 𝓝 (p0, y0), DifferentiableAt ℝ Ψ q :=
      (hΨ_cd.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
    have hΨ0 : (Ψ (p0, y0)).2 = s0 := by
      change (hstrict.localInverse Φ L (p0, s0) (Φ (p0, s0))).2 = s0
      rw [hstrict.localInverse_apply_image]
    have hΨ_Ioo : ∀ᶠ q in 𝓝 (p0, y0), (Ψ q).2 ∈ Ioo lo hi :=
      (continuousAt_snd.comp hΨ_cd.continuousAt).eventually
        (isOpen_Ioo.mem_nhds (by change (Ψ (p0, y0)).2 ∈ Ioo lo hi; rw [hΨ0]; exact hs0))
    filter_upwards [eventually_eventually_nhds.mpr hright, hΨ_diff,
      continuousAt_fst.eventually (E.hP_open.mem_nhds hp0), hΨ_Ioo] with q hq_ev hdiff hqP hqI
    have hloc : (fun y => E.x i (q.1, (Ψ (q.1, y)).2)) =ᶠ[𝓝 q.2] id := by
      have hmap : ContinuousAt (fun y => (q.1, y)) q.2 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hmap.eventually hq_ev] with y hy
      have h1 : (Ψ (q.1, y)).1 = q.1 := by simpa [Φ] using congrArg Prod.fst hy
      have h2 : E.x i (Ψ (q.1, y)) = y := by simpa [Φ] using congrArg Prod.snd hy
      have h3 : (q.1, (Ψ (q.1, y)).2) = Ψ (q.1, y) := Prod.ext h1.symm rfl
      show E.x i (q.1, (Ψ (q.1, y)).2) = y
      rw [h3, h2]
    have hline : HasDerivAt (fun y => (q.1, y)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hdf : DifferentiableAt ℝ (fun y => (Ψ (q.1, y)).2) q.2 :=
      (hasFDerivAt_snd.comp_hasDerivAt q.2 (hdiff.hasFDerivAt.comp_hasDerivAt q.2 hline)).differentiableAt
    have hdx : HasDerivAt (fun s => E.x i (q.1, s)) (E.ds i (q.1, (Ψ q).2)) (Ψ q).2 := by
      have hx_d : HasFDerivAt (E.x i) (fderiv ℝ (E.x i) (q.1, (Ψ q).2)) (q.1, (Ψ q).2) :=
        ((E.contDiffAt_x i (p := q.1) (s := (Ψ q).2) hqP hqI).differentiableAt (by norm_num)).hasFDerivAt
      have hline2 : HasDerivAt (fun s : ℝ => (q.1, s)) (0, 1) (Ψ q).2 :=
        (hasDerivAt_const (Ψ q).2 q.1).prodMk (hasDerivAt_id (Ψ q).2)
      have := hx_d.comp_hasDerivAt (Ψ q).2 hline2
      rwa [E.ds_eq_fderiv i hqP hqI]
    have hcomp : HasDerivAt (fun y => E.x i (q.1, (Ψ (q.1, y)).2))
        (E.ds i (q.1, (Ψ q).2) * deriv (fun y => (Ψ (q.1, y)).2) q.2) q.2 := by
      have := hdx.comp q.2 (hdf.hasDerivAt)
      exact this
    have h1 : E.ds i (q.1, (Ψ q).2) * deriv (fun y => (Ψ (q.1, y)).2) q.2 = 1 :=
      (hcomp.congr_of_eventuallyEq hloc.symm).unique (hasDerivAt_id q.2)
    have hds_ne : E.ds i (q.1, (Ψ q).2) ≠ 0 := ne_of_gt (E.hds i q.1 (Ψ q).2 hqP hqI)
    have hder : deriv (fun y => (Ψ (q.1, y)).2) q.2 = 1 / E.ds i (q.1, (Ψ q).2) := by
      field_simp at h1 ⊢; linarith
    rw [← hder]
    exact hdf.hasDerivAt

/-- Ex post first-order condition (102) at any clearing price `p* = E.pStar s`. -/
lemma EqClass.foc {α lam lo hi : ℝ} (E : EqClass α lam lo hi)
    {s : Fin 3 → ℝ} (hsI : ∀ i, s i ∈ Ioo lo hi) (i : Fin 3) :
    -E.x i (E.pStar s, s i) +
      (val α s i - E.pStar s - lam * E.x i (E.pStar s, s i)) *
        (- ∑ j ∈ Finset.univ.erase i, E.dp j (E.pStar s, s j)) = 0 := by
  have hs : ∀ i, s i ∈ Icc lo hi := fun i => Ioo_subset_Icc_self (hsI i)
  set p := E.pStar s
  have hp : p ∈ E.P := E.hp_mem s hs
  let qf : ℝ → ℝ := fun p' => - ∑ j ∈ Finset.univ.erase i, E.x j (p', s j)
  let φ : ℝ → ℝ := fun p' => payoff lam (val α s i) (qf p') p'
  have hqp : qf p = E.x i (p, s i) := by
    have := E.hclear s hs
    have hadd := Finset.add_sum_erase Finset.univ (fun j => E.x j (p, s j)) (Finset.mem_univ i)
    dsimp [qf]; linarith
  have hmax : IsLocalMax φ p := by
    filter_upwards [E.hP_open.mem_nhds hp] with p' hp'
    change payoff lam (val α s i) (qf p') p' ≤ payoff lam (val α s i) (qf p) p
    rw [hqp]
    exact E.hbr s hs i p' hp'
  have hqd : HasDerivAt qf (- ∑ j ∈ Finset.univ.erase i, E.dp j (p, s j)) p := by
    have hsum : HasDerivAt (fun p' => ∑ j ∈ Finset.univ.erase i, E.x j (p', s j))
        (∑ j ∈ Finset.univ.erase i, E.dp j (p, s j)) p := by
      have : ∀ j ∈ Finset.univ.erase i, HasDerivAt (fun p' => E.x j (p', s j)) (E.dp j (p, s j)) p := by
        intro j _
        have hline1 : HasDerivAt (fun p' : ℝ => (p', s j)) (1, 0) p :=
          (hasDerivAt_id p).prodMk (hasDerivAt_const p (s j))
        exact (((E.contDiffAt_x j (p := p) (s := s j) hp (hsI j)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p
          hline1).congr_deriv (E.dp_eq_fderiv j hp (hsI j)).symm
      exact HasDerivAt.fun_sum this
    exact hsum.neg
  have hφd : HasDerivAt φ
      (-qf p + (val α s i - p - lam * qf p) * (- ∑ j ∈ Finset.univ.erase i, E.dp j (p, s j))) p := by
    dsimp [φ, payoff]
    have h1 := hqd.const_mul (val α s i)
    have h2 := (hqd.pow 2).const_mul (lam / 2)
    have h3 := (hasDerivAt_id p).mul hqd
    convert (h1.sub h2).sub h3 using 1
    · funext p'; simp
    · simp; ring
  have h0 := hmax.deriv_eq_zero
  rw [hφd.deriv] at h0
  rw [hqp] at h0
  exact h0

/-! ### Section 3: Step 1: Smoothness bootstrap (`C^5` on a sub-box) -/

/-- Helper: for a `C^1` function on an open interval `I`, if `deriv u` agrees on `I` with
    a rational function of `(x, u x)` whose denominator is nonzero on `I`, then `u` is `C^n`
    on `I` for every `n : ℕ`. -/
lemma contDiffOn_of_deriv_rat {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hu1 : ContDiffOn ℝ 1 u I)
    {c0 t s ut us at_ as_ : ℝ}
    (hden1 : ∀ x ∈ I, u x + ut ≠ 0)
    (hden2 : ∀ x ∈ I, u x + us ≠ 0)
    (hden3 : ∀ x ∈ I, (x + t) / (u x + ut) ^ 2 - (x + s) / (u x + us) ^ 2 ≠ 0)
    (hdu : ∀ x ∈ I, deriv u x =
      (c0 + (x + t) / (u x + ut) ^ 2 * at_ - (x + s) / (u x + us) ^ 2 * as_) /
      ((x + t) / (u x + ut) ^ 2 - (x + s) / (u x + us) ^ 2)) :
    ∀ n : ℕ, ContDiffOn ℝ n u I := by
  intro n
  induction n with
  | zero => exact hu1.of_le (by simp)
  | succ k ih =>
    cases k with
    | zero => exact hu1
    | succ m =>
      -- ih : ContDiffOn ℝ (m + 1) u I; prove ContDiffOn ℝ (m + 2) u I via deriv
      have hcd_rhs : ContDiffOn ℝ (m + 1)
          (fun x =>
            (c0 + (x + t) / (u x + ut) ^ 2 * at_ - (x + s) / (u x + us) ^ 2 * as_) /
            ((x + t) / (u x + ut) ^ 2 - (x + s) / (u x + us) ^ 2)) I := by
        have hx : ContDiffOn ℝ (m + 1) id I := contDiffOn_id
        have he1 : ContDiffOn ℝ (m + 1) (fun x => (x + t) / (u x + ut) ^ 2) I :=
          (hx.add contDiffOn_const).div ((ih.add contDiffOn_const).pow 2)
            (fun x hxI => pow_ne_zero 2 (hden1 x hxI))
        have he2 : ContDiffOn ℝ (m + 1) (fun x => (x + s) / (u x + us) ^ 2) I :=
          (hx.add contDiffOn_const).div ((ih.add contDiffOn_const).pow 2)
            (fun x hxI => pow_ne_zero 2 (hden2 x hxI))
        exact ((contDiffOn_const.add (he1.mul contDiffOn_const)).sub (he2.mul contDiffOn_const)).div
          (he1.sub he2) (fun x hxI => hden3 x hxI)
      have hcd_du : ContDiffOn ℝ (m + 1) (deriv u) I :=
        hcd_rhs.congr fun x hxI => hdu x hxI
      intro x hxI
      have hmem : I ∈ 𝓝 x := hI.mem_nhds hxI
      have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
        Filter.eventually_of_mem hmem fun y hy => (hu1.contDiffAt (hI.mem_nhds hy)).differentiableAt (by norm_num)
      have hcd_at : ContDiffAt ℝ (m + 1) (deriv u) x := hcd_du.contDiffAt hmem
      have : ContDiffAt ℝ (↑(m + 1) + 1) u x := by
        rw [contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv u y),
          ⟨{y | HasFDerivAt u ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv u y)) y}, ?_, fun _ h => h⟩,
          contDiffAt_const.smulRight hcd_at⟩
        filter_upwards [hdiff_ev] with y hy
        exact hy.hasDerivAt.hasFDerivAt
      exact this.contDiffWithinAt

/-- At most one point `x` in an open interval `I₁` can make `t ↦ (x + t) / (u x + v t)^2`
    constant on a nonempty open interval `I₂`. -/
lemma at_most_one_const_e {u v : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hI₂ : IsOpen I₂) (hI₂ne : I₂.Nonempty)
    (hv_diff : ∀ t ∈ I₂, DifferentiableAt ℝ v t)
    (hU : ∀ x ∈ I₁, ∀ t ∈ I₂, 0 < u x + v t)
    (hz : ∀ x ∈ I₁, ∀ t ∈ I₂, x + t ≠ 0)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I₁) (hx₂ : x₂ ∈ I₁)
    (hc₁ : ∃ κ₁, ∀ t ∈ I₂, (x₁ + t) / (u x₁ + v t) ^ 2 = κ₁)
    (hc₂ : ∃ κ₂, ∀ t ∈ I₂, (x₂ + t) / (u x₂ + v t) ^ 2 = κ₂) :
    x₁ = x₂ := by
  obtain ⟨κ₁, h₁⟩ := hc₁
  obtain ⟨κ₂, h₂⟩ := hc₂
  obtain ⟨t₀, ht₀⟩ := hI₂ne
  have hκ₁_ne : κ₁ ≠ 0 := by
    rw [← h₁ t₀ ht₀]
    exact div_ne_zero (hz x₁ hx₁ t₀ ht₀) (pow_ne_zero 2 (ne_of_gt (hU x₁ hx₁ t₀ ht₀)))
  have hκ₂_ne : κ₂ ≠ 0 := by
    rw [← h₂ t₀ ht₀]
    exact div_ne_zero (hz x₂ hx₂ t₀ ht₀) (pow_ne_zero 2 (ne_of_gt (hU x₂ hx₂ t₀ ht₀)))
  -- For every t ∈ I₂: κ₁ (u x₁ + v t)^2 = x₁ + t and κ₂ (u x₂ + v t)^2 = x₂ + t
  -- Differentiating in t: 2 κ₁ (u x₁ + v t) v' t = 1 = 2 κ₂ (u x₂ + v t) v' t
  have hlin : ∀ t ∈ I₂, κ₁ * (x₁ + t) = κ₂ * (x₂ + t) := by
    intro t ht
    have hU1 : 0 < u x₁ + v t := hU x₁ hx₁ t ht
    have hU2 : 0 < u x₂ + v t := hU x₂ hx₂ t ht
    have hsq1 : ∀ t' ∈ I₂, κ₁ * (u x₁ + v t') ^ 2 = x₁ + t' := fun t' ht' => by
      have := h₁ t' ht'
      have hne : (u x₁ + v t') ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hU x₁ hx₁ t' ht'))
      rw [div_eq_iff hne] at this; linarith
    have hsq2 : ∀ t' ∈ I₂, κ₂ * (u x₂ + v t') ^ 2 = x₂ + t' := fun t' ht' => by
      have := h₂ t' ht'
      have hne : (u x₂ + v t') ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hU x₂ hx₂ t' ht'))
      rw [div_eq_iff hne] at this; linarith
    have hdt := (hv_diff t ht).hasDerivAt
    have hd1 : HasDerivAt (fun t' => κ₁ * (u x₁ + v t') ^ 2) (2 * κ₁ * (u x₁ + v t) * deriv v t) t := by
      have h := (((hasDerivAt_const t (u x₁)).fun_add hdt).fun_pow 2).const_mul κ₁
      convert h using 1; ring
    have hd1_r : HasDerivAt (fun t' => x₁ + t') 1 t := by
      simpa using (hasDerivAt_const t x₁).fun_add (hasDerivAt_id t)
    have heq1 : (fun t' => κ₁ * (u x₁ + v t') ^ 2) =ᶠ[𝓝 t] fun t' => x₁ + t' :=
      Filter.eventually_of_mem (hI₂.mem_nhds ht) hsq1
    have h1' : 2 * κ₁ * (u x₁ + v t) * deriv v t = 1 :=
      (hd1.congr_of_eventuallyEq heq1.symm).unique hd1_r
    have hd2 : HasDerivAt (fun t' => κ₂ * (u x₂ + v t') ^ 2) (2 * κ₂ * (u x₂ + v t) * deriv v t) t := by
      have h := (((hasDerivAt_const t (u x₂)).fun_add hdt).fun_pow 2).const_mul κ₂
      convert h using 1; ring
    have hd2_r : HasDerivAt (fun t' => x₂ + t') 1 t := by
      simpa using (hasDerivAt_const t x₂).fun_add (hasDerivAt_id t)
    have heq2 : (fun t' => κ₂ * (u x₂ + v t') ^ 2) =ᶠ[𝓝 t] fun t' => x₂ + t' :=
      Filter.eventually_of_mem (hI₂.mem_nhds ht) hsq2
    have h2' : 2 * κ₂ * (u x₂ + v t) * deriv v t = 1 :=
      (hd2.congr_of_eventuallyEq heq2.symm).unique hd2_r
    have hdv_ne : deriv v t ≠ 0 := by intro h0; rw [h0, mul_zero] at h1'; norm_num at h1'
    have hUeq : κ₁ * (u x₁ + v t) = κ₂ * (u x₂ + v t) := by
      have : 2 * deriv v t * (κ₁ * (u x₁ + v t) - κ₂ * (u x₂ + v t)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith) hdv_ne
      · linarith
    calc κ₁ * (x₁ + t)
        = (κ₁ * (u x₁ + v t)) ^ 2 := by rw [← hsq1 t ht]; ring
      _ = (κ₂ * (u x₂ + v t)) ^ 2 := by rw [hUeq]
      _ = κ₂ * (x₂ + t) := by rw [← hsq2 t ht]; ring
  -- Differentiate κ₁ (x₁ + t) = κ₂ (x₂ + t) at t₀ to get κ₁ = κ₂
  have hdl1 : HasDerivAt (fun t => κ₁ * (x₁ + t)) κ₁ t₀ := by
    simpa using ((hasDerivAt_const t₀ x₁).add (hasDerivAt_id t₀)).const_mul κ₁
  have hdl2 : HasDerivAt (fun t => κ₂ * (x₂ + t)) κ₂ t₀ := by
    simpa using ((hasDerivAt_const t₀ x₂).add (hasDerivAt_id t₀)).const_mul κ₂
  have hκ_eq : κ₁ = κ₂ :=
    (hdl1.congr_of_eventuallyEq (Filter.eventually_of_mem (hI₂.mem_nhds ht₀) fun t ht => (hlin t ht).symm)).unique hdl2
  have := hlin t₀ ht₀
  rw [hκ_eq] at this
  have hκ₂_eq : κ₂ * (x₁ - x₂) = 0 := by linarith
  rcases mul_eq_zero.mp hκ₂_eq with h | h
  · exact absurd h hκ₂_ne
  · linarith

/-- Step 1 core: given the first-order relation (F) on an open box `I₁ × I₂` with `x + t ≠ 0`,
    there exist nonempty open sub-intervals `J₁ ⊆ I₁`, `J₂ ⊆ I₂` such that `u₁` is `C^5` on `J₁`. -/
lemma bootstrap_one {β : ℝ} {u₁ u₂ f₀ f₁ f₂ : ℝ → ℝ} {p lam γ : ℝ}
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (hu₁_c1 : ContDiffOn ℝ 1 u₁ I₁) (hu₂_c1 : ContDiffOn ℝ 1 u₂ I₂)
    (hf₁_c1 : ContDiffOn ℝ 1 f₁ I₁) (hf₂_c1 : ContDiffOn ℝ 1 f₂ I₂)
    (hf₀_d : ∀ x ∈ I₁, ∀ t ∈ I₂, DifferentiableAt ℝ f₀ (-(x + t)))
    (hU : ∀ x ∈ I₁, ∀ t ∈ I₂, 0 < u₁ x + u₂ t)
    (hz : ∀ x ∈ I₁, ∀ t ∈ I₂, x + t ≠ 0)
    (hF : ∀ x ∈ I₁, ∀ t ∈ I₂,
      -(x + t) / (u₁ x + u₂ t) =
        γ * f₀ (-(x + t)) + β * (f₀ (-(x + t)) + f₁ x + f₂ t) - p + lam * (x + t)) :
    ∃ J₁ J₂ : Set ℝ, IsOpen J₁ ∧ IsOpen J₂ ∧ J₁.Nonempty ∧ J₂.Nonempty ∧
      J₁ ⊆ I₁ ∧ J₂ ⊆ I₂ ∧ ContDiffOn ℝ 5 u₁ J₁ := by
  -- First derive the separated identity: β (f₁' x - f₂' t) = e(x,t) (u₁' x - u₂' t)
  have hsep : ∀ x ∈ I₁, ∀ t ∈ I₂,
      β * (deriv f₁ x - deriv f₂ t) =
        (x + t) / (u₁ x + u₂ t) ^ 2 * (deriv u₁ x - deriv u₂ t) := by
    intro x hx t ht
    have hUpos := hU x hx t ht
    have hUne : u₁ x + u₂ t ≠ 0 := ne_of_gt hUpos
    have hu₁d := (hu₁_c1.contDiffAt (hI₁.mem_nhds hx)).differentiableAt (by norm_num) |>.hasDerivAt
    have hu₂d := (hu₂_c1.contDiffAt (hI₂.mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
    have hf₁d := (hf₁_c1.contDiffAt (hI₁.mem_nhds hx)).differentiableAt (by norm_num) |>.hasDerivAt
    have hf₂d := (hf₂_c1.contDiffAt (hI₂.mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
    have hf₀d := (hf₀_d x hx t ht).hasDerivAt
    -- Differentiate hF in x at (x, t)
    have hL_x : HasDerivAt (fun x' => -(x' + t) / (u₁ x' + u₂ t))
        ((-1 * (u₁ x + u₂ t) - (-(x + t)) * deriv u₁ x) / (u₁ x + u₂ t) ^ 2) x := by
      have h := (((hasDerivAt_id x).fun_add (hasDerivAt_const x t)).fun_neg).fun_div
        (hu₁d.fun_add (hasDerivAt_const x (u₂ t))) hUne
      have hfn : (fun y => -(id y + t) / (u₁ y + u₂ t)) = fun x' => -(x' + t) / (u₁ x' + u₂ t) := rfl
      rw [hfn] at h
      exact h.congr_deriv (by simp [id])
    have hR_x : HasDerivAt
        (fun x' => γ * f₀ (-(x' + t)) + β * (f₀ (-(x' + t)) + f₁ x' + f₂ t) - p + lam * (x' + t))
        (γ * (deriv f₀ (-(x + t)) * (-1)) +
          β * (deriv f₀ (-(x + t)) * (-1) + deriv f₁ x + 0) - 0 + lam * 1) x := by
      have hf0x : HasDerivAt (fun x' => f₀ (-(x' + t))) (deriv f₀ (-(x + t)) * (-1)) x := by
        have hlin : HasDerivAt (fun x' : ℝ => -(x' + t)) (-1) x :=
          (((hasDerivAt_id x).fun_add (hasDerivAt_const x t)).fun_neg).congr_deriv (by norm_num)
        exact hf₀d.comp x hlin
      have h1 := hf0x.const_mul γ
      have h2 := ((hf0x.fun_add hf₁d).fun_add (hasDerivAt_const x (f₂ t))).const_mul β
      have h3 := ((hasDerivAt_id x).fun_add (hasDerivAt_const x t)).const_mul lam
      exact (((h1.fun_add h2).fun_sub (hasDerivAt_const x p)).fun_add h3).congr_deriv (by ring)
    have heq_x := hL_x.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI₁.mem_nhds hx) fun x' hx' => (hF x' hx' t ht).symm)
    have hx_id : (-1 * (u₁ x + u₂ t) - (-(x + t)) * deriv u₁ x) / (u₁ x + u₂ t) ^ 2 =
        -(γ + β) * deriv f₀ (-(x + t)) + β * deriv f₁ x + lam := by
      have := heq_x.unique hR_x
      linarith
    -- Differentiate hF in t at (x, t)
    have hL_t : HasDerivAt (fun t' => -(x + t') / (u₁ x + u₂ t'))
        ((-1 * (u₁ x + u₂ t) - (-(x + t)) * deriv u₂ t) / (u₁ x + u₂ t) ^ 2) t := by
      have h := (((hasDerivAt_const t x).fun_add (hasDerivAt_id t)).fun_neg).fun_div
        ((hasDerivAt_const t (u₁ x)).fun_add hu₂d) hUne
      have hfn : (fun y => -(x + id y) / (u₁ x + u₂ y)) = fun t' => -(x + t') / (u₁ x + u₂ t') := rfl
      rw [hfn] at h
      exact h.congr_deriv (by simp [id])
    have hR_t : HasDerivAt
        (fun t' => γ * f₀ (-(x + t')) + β * (f₀ (-(x + t')) + f₁ x + f₂ t') - p + lam * (x + t'))
        (γ * (deriv f₀ (-(x + t)) * (-1)) +
          β * (deriv f₀ (-(x + t)) * (-1) + 0 + deriv f₂ t) - 0 + lam * 1) t := by
      have hf0t : HasDerivAt (fun t' => f₀ (-(x + t'))) (deriv f₀ (-(x + t)) * (-1)) t := by
        have hlin : HasDerivAt (fun t' : ℝ => -(x + t')) (-1) t :=
          (((hasDerivAt_const t x).fun_add (hasDerivAt_id t)).fun_neg).congr_deriv (by norm_num)
        exact hf₀d.comp t hlin
      have h1 := hf0t.const_mul γ
      have h2 := ((hf0t.fun_add (hasDerivAt_const t (f₁ x))).fun_add hf₂d).const_mul β
      have h3 := ((hasDerivAt_const t x).fun_add (hasDerivAt_id t)).const_mul lam
      exact (((h1.fun_add h2).fun_sub (hasDerivAt_const t p)).fun_add h3).congr_deriv (by ring)
    have heq_t := hL_t.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI₂.mem_nhds ht) fun t' ht' => (hF x hx t' ht').symm)
    have ht_id : (-1 * (u₁ x + u₂ t) - (-(x + t)) * deriv u₂ t) / (u₁ x + u₂ t) ^ 2 =
        -(γ + β) * deriv f₀ (-(x + t)) + β * deriv f₂ t + lam := by
      have := heq_t.unique hR_t
      linarith
    have hsub := congrArg₂ (· - ·) hx_id ht_id
    field_simp at hsub ⊢
    linarith
  -- Find x₀ ∈ I₁ and t, s ∈ I₂ with e(x₀, t) ≠ e(x₀, s)
  obtain ⟨x_a, hx_a⟩ := hI₁ne
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hI₁ x_a hx_a
  set x_b := x_a + r₁ / 2 with hx_b_def
  have hx_b : x_b ∈ I₁ := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, hx_b_def, show x_a + r₁ / 2 - x_a = r₁ / 2 by ring,
      abs_of_pos (by linarith)]; linarith)
  have hx_ne : x_a ≠ x_b := by linarith [hx_b_def]
  have hex : ∃ x₀ ∈ I₁, ∃ t ∈ I₂, ∃ s ∈ I₂,
      (x₀ + t) / (u₁ x₀ + u₂ t) ^ 2 ≠ (x₀ + s) / (u₁ x₀ + u₂ s) ^ 2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₀, ht₀⟩ := hI₂ne
    have hc_a : ∃ κ, ∀ t ∈ I₂, (x_a + t) / (u₁ x_a + u₂ t) ^ 2 = κ :=
      ⟨(x_a + t₀) / (u₁ x_a + u₂ t₀) ^ 2, fun t ht => hnot x_a hx_a t ht t₀ ht₀⟩
    have hc_b : ∃ κ, ∀ t ∈ I₂, (x_b + t) / (u₁ x_b + u₂ t) ^ 2 = κ :=
      ⟨(x_b + t₀) / (u₁ x_b + u₂ t₀) ^ 2, fun t ht => hnot x_b hx_b t ht t₀ ht₀⟩
    have := at_most_one_const_e hI₂ ⟨t₀, ht₀⟩
      (fun t ht => (hu₂_c1.contDiffAt (hI₂.mem_nhds ht)).differentiableAt (by norm_num))
      hU hz hx_a hx_b hc_a hc_b
    exact hx_ne this
  obtain ⟨x₀, hx₀, t, ht, s, hs, hne0⟩ := hex
  have hcont_diff : ContinuousAt
      (fun x => (x + t) / (u₁ x + u₂ t) ^ 2 - (x + s) / (u₁ x + u₂ s) ^ 2) x₀ := by
    have hu₁c : ContinuousAt u₁ x₀ := (hu₁_c1.contDiffAt (hI₁.mem_nhds hx₀)).continuousAt
    exact ((continuousAt_id.add continuousAt_const).div ((hu₁c.add continuousAt_const).pow 2)
      (pow_ne_zero 2 (ne_of_gt (hU x₀ hx₀ t ht)))).sub
      ((continuousAt_id.add continuousAt_const).div ((hu₁c.add continuousAt_const).pow 2)
        (pow_ne_zero 2 (ne_of_gt (hU x₀ hx₀ s hs))))
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ I₁ ∧
      (x + t) / (u₁ x + u₂ t) ^ 2 - (x + s) / (u₁ x + u₂ s) ^ 2 ≠ 0 :=
    Filter.Eventually.and (hI₁.mem_nhds hx₀) (hcont_diff.eventually_ne (sub_ne_zero.mpr hne0))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨Metric.ball x₀ δ, I₂, Metric.isOpen_ball, hI₂, ⟨x₀, Metric.mem_ball_self hδ⟩, hI₂ne,
    fun x hx => (hδ_sub hx).1, Subset.rfl, ?_⟩
  apply contDiffOn_of_deriv_rat Metric.isOpen_ball
    (hu₁_c1.mono fun x hx => (hδ_sub hx).1)
    (c0 := β * (deriv f₂ s - deriv f₂ t)) (t := t) (s := s)
    (ut := u₂ t) (us := u₂ s) (at_ := deriv u₂ t) (as_ := deriv u₂ s)
    (fun x hx => ne_of_gt (hU x (hδ_sub hx).1 t ht))
    (fun x hx => ne_of_gt (hU x (hδ_sub hx).1 s hs))
    (fun x hx => (hδ_sub hx).2)
    (fun x hx => by
      have hxI := (hδ_sub hx).1
      have hd_ne := (hδ_sub hx).2
      have h1 := hsep x hxI t ht
      have h2 := hsep x hxI s hs
      have hsub : ((x + t) / (u₁ x + u₂ t) ^ 2 - (x + s) / (u₁ x + u₂ s) ^ 2) * deriv u₁ x =
          β * (deriv f₂ s - deriv f₂ t) +
            (x + t) / (u₁ x + u₂ t) ^ 2 * deriv u₂ t -
            (x + s) / (u₁ x + u₂ s) ^ 2 * deriv u₂ s := by linarith
      field_simp at hsub ⊢
      linarith)
    5

/-! ### Section 4: Step 2: The pair equation (M) -/

/-- The left-hand side of the pair equation (M). -/
def M_expr (z U a b c d : ℝ) : ℝ :=
  2 * z * U * (c * b - a * d) - (c - d) * U ^ 2 + 2 * (a ^ 2 - b ^ 2) * U - 6 * z * a * b * (a - b)

lemma hasDerivAt_shift_left {f : ℝ → ℝ} {a b d : ℝ}
    (h : HasDerivAt (fun y => f (a + y)) d b) : HasDerivAt f d (a + b) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  convert h using 1
  funext t
  congr 1; ring

/-- If `u` is `C^5` on open `I`, `v` is `C^5` on open `J`, `u + v > 0`, and
    `Ψ(x + y) - (x + y)/(u x + v y)` is separable on `I × J` (with `F, G` `C^1` and `Ψ`
    twice differentiable on `I + J`), then `(M)` holds on `I × J`. -/
lemma pair_equation_M {u v F G Ψ : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hF : ContDiffOn ℝ 1 F I) (hG : ContDiffOn ℝ 1 G J)
    (hΨ : ∀ x ∈ I, ∀ y ∈ J, DifferentiableAt ℝ Ψ (x + y))
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hrel : ∀ x ∈ I, ∀ y ∈ J, (x + y) / (u x + v y) = Ψ (x + y) - F x - G y) :
    ∀ x ∈ I, ∀ y ∈ J,
      M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
        (deriv (deriv u) x) (deriv (deriv v) y) = 0 := by
  -- First compute K(x, y) := ∂/∂y (∂/∂x [ (x+y)/(u x + v y) ]) = deriv (deriv Ψ) (x + y)
  let K : ℝ → ℝ → ℝ := fun x y =>
    (2 * (x + y) * deriv u x * deriv v y - (deriv u x + deriv v y) * (u x + v y)) /
      (u x + v y) ^ 3
  -- Helper: ∂/∂x [ (x+y)/(u x + v y) ] = deriv Ψ (x+y) - deriv F x on I × J
  have hWx : ∀ x ∈ I, ∀ y ∈ J,
      (u x + v y - (x + y) * deriv u x) / (u x + v y) ^ 2 =
        deriv Ψ (x + y) - deriv F x := by
    intro x hx y hy
    have hUne : u x + v y ≠ 0 := ne_of_gt (hU x hx y hy)
    have hud := (hu.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num) |>.hasDerivAt
    have hFd := (hF.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num) |>.hasDerivAt
    have hΨd := (hΨ x hx y hy).hasDerivAt
    have hL : HasDerivAt (fun t => (t + y) / (u t + v y))
        ((1 * (u x + v y) - (x + y) * deriv u x) / (u x + v y) ^ 2) x :=
      (((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).fun_div
        (hud.fun_add (hasDerivAt_const x (v y))) hUne).congr_deriv (by simp [id])
    have hR : HasDerivAt (fun t => Ψ (t + y) - F t - G y) (deriv Ψ (x + y) - deriv F x) x := by
      have hlin : HasDerivAt (fun t : ℝ => t + y) 1 x :=
        ((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).congr_deriv (by norm_num)
      have hΨt : HasDerivAt (fun t => Ψ (t + y)) (deriv Ψ (x + y) * 1) x := hΨd.comp x hlin
      exact ((hΨt.fun_sub hFd).fun_sub (hasDerivAt_const x (G y))).congr_deriv (by ring)
    have heq := hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => (hrel t ht y hy).symm)
    simpa using heq.unique hR
  have hK_eq : ∀ x ∈ I, ∀ y ∈ J, K x y = deriv (deriv Ψ) (x + y) := by
    intro x hx y hy
    have hUne : u x + v y ≠ 0 := ne_of_gt (hU x hx y hy)
    have hvd := (hv.contDiffAt (hJ.mem_nhds hy)).differentiableAt (by norm_num) |>.hasDerivAt
    have hL : HasDerivAt (fun y' => (u x + v y' - (x + y') * deriv u x) / (u x + v y') ^ 2)
        (((deriv v y - deriv u x) * (u x + v y) ^ 2 -
          (u x + v y - (x + y) * deriv u x) * (2 * (u x + v y) * deriv v y)) /
          ((u x + v y) ^ 2) ^ 2) y := by
      have hnum : HasDerivAt (fun y' => u x + v y' - (x + y') * deriv u x)
          (deriv v y - deriv u x) y := by
        have h1 := (hasDerivAt_const y (u x)).fun_add hvd
        have h2 := ((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).mul_const (deriv u x)
        exact (h1.fun_sub h2).congr_deriv (by ring)
      have hden : HasDerivAt (fun y' => (u x + v y') ^ 2)
          (2 * (u x + v y) * deriv v y) y :=
        (((hasDerivAt_const y (u x)).fun_add hvd).fun_pow 2).congr_deriv (by simp)
      exact hnum.fun_div hden (pow_ne_zero 2 hUne)
    have heq_y : (fun y' => deriv Ψ (x + y') - deriv F x) =ᶠ[𝓝 y]
        fun y' => (u x + v y' - (x + y') * deriv u x) / (u x + v y') ^ 2 :=
      Filter.eventually_of_mem (hJ.mem_nhds hy) fun y' hy' => (hWx x hx y' hy').symm
    have hKval : HasDerivAt (fun y' => deriv Ψ (x + y') - deriv F x) (K x y) y := by
      have hsimpl : ((deriv v y - deriv u x) * (u x + v y) ^ 2 -
          (u x + v y - (x + y) * deriv u x) * (2 * (u x + v y) * deriv v y)) /
          ((u x + v y) ^ 2) ^ 2 = K x y := by
        dsimp [K]; field_simp; ring
      rw [← hsimpl]
      exact hL.congr_of_eventuallyEq heq_y
    have hΨ'_d : HasDerivAt (fun y' => deriv Ψ (x + y')) (K x y) y := by
      have h : HasDerivAt (fun y' => deriv Ψ (x + y') - deriv F x + deriv F x) (K x y + 0) y :=
        hKval.fun_add (hasDerivAt_const y (deriv F x))
      have hfn : (fun y' => deriv Ψ (x + y') - deriv F x + deriv F x) = fun y' => deriv Ψ (x + y') :=
        funext fun y' => sub_add_cancel _ _
      rw [hfn, add_zero] at h
      exact h
    exact (hasDerivAt_shift_left hΨ'_d).deriv.symm
  -- Now for (x, y) ∈ I × J, t ↦ K(x + t, y - t) is constant near 0, so its derivative at 0 is 0
  intro x hx y hy
  have hUne : u x + v y ≠ 0 := ne_of_gt (hU x hx y hy)
  have hu1_d : HasDerivAt u (deriv u x) x :=
    ((hu.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hv1_d : HasDerivAt v (deriv v y) y :=
    ((hv.contDiffAt (hJ.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hdu_cd : ContDiffAt ℝ 4 (deriv u) x := by
    have hcd := hu.contDiffAt (hI.mem_nhds hx)
    have hf : ContDiffAt ℝ 4 (fun t => fderiv ℝ u t 1) x :=
      (hcd.fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
    exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hx) fun t _ => rfl)
  have hdv_cd : ContDiffAt ℝ 4 (deriv v) y := by
    have hcd := hv.contDiffAt (hJ.mem_nhds hy)
    have hf : ContDiffAt ℝ 4 (fun t => fderiv ℝ v t 1) y :=
      (hcd.fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
    exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (hJ.mem_nhds hy) fun t _ => rfl)
  have hu2_d : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    (hdu_cd.differentiableAt (by norm_num)).hasDerivAt
  have hv2_d : HasDerivAt (deriv v) (deriv (deriv v) y) y :=
    (hdv_cd.differentiableAt (by norm_num)).hasDerivAt
  have hxt : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id (0 : ℝ))
  have hyt : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y).fun_sub (hasDerivAt_id (0 : ℝ))
  have hut : HasDerivAt (fun t => u (x + t)) (deriv u x) 0 := by
    have h : HasDerivAt u (deriv u x) (x + 0) := by rwa [add_zero]
    exact (h.comp 0 hxt).congr_deriv (mul_one _)
  have hvt : HasDerivAt (fun t => v (y - t)) (-deriv v y) 0 := by
    have h : HasDerivAt v (deriv v y) (y - 0) := by rwa [sub_zero]
    exact (h.comp 0 hyt).congr_deriv (by ring)
  have hdut : HasDerivAt (fun t => deriv u (x + t)) (deriv (deriv u) x) 0 := by
    have h : HasDerivAt (deriv u) (deriv (deriv u) x) (x + 0) := by rwa [add_zero]
    exact (h.comp 0 hxt).congr_deriv (mul_one _)
  have hdvt : HasDerivAt (fun t => deriv v (y - t)) (-deriv (deriv v) y) 0 := by
    have h : HasDerivAt (deriv v) (deriv (deriv v) y) (y - 0) := by rwa [sub_zero]
    exact (h.comp 0 hyt).congr_deriv (by ring)
  have hKt : HasDerivAt (fun t => K (x + t) (y - t))
      (M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
        (deriv (deriv u) x) (deriv (deriv v) y) / (u x + v y) ^ 4) 0 := by
    have hU_t : HasDerivAt (fun t => u (x + t) + v (y - t)) (deriv u x - deriv v y) 0 :=
      (hut.fun_add hvt).congr_deriv (by ring)
    have hnum : HasDerivAt
        (fun t => 2 * (x + t + (y - t)) * deriv u (x + t) * deriv v (y - t) -
          (deriv u (x + t) + deriv v (y - t)) * (u (x + t) + v (y - t)))
        (2 * (x + y) * (deriv (deriv u) x * deriv v y + deriv u x * (-deriv (deriv v) y)) -
          ((deriv (deriv u) x + (-deriv (deriv v) y)) * (u x + v y) +
            (deriv u x + deriv v y) * (deriv u x - deriv v y))) 0 := by
      have h1 := (hdut.fun_mul hdvt).const_mul (2 * (x + y))
      have h2 := (hdut.fun_add hdvt).fun_mul hU_t
      have h12 := h1.fun_sub h2
      have h12' := h12.congr_deriv (by simp only [add_zero, sub_zero] :
        (2 * (x + y) * (deriv (deriv u) x * deriv v (y - 0) + deriv u (x + 0) * -deriv (deriv v) y) -
          ((deriv (deriv u) x + -deriv (deriv v) y) * (u (x + 0) + v (y - 0)) +
            (deriv u (x + 0) + deriv v (y - 0)) * (deriv u x - deriv v y))) =
        (2 * (x + y) * (deriv (deriv u) x * deriv v y + deriv u x * (-deriv (deriv v) y)) -
          ((deriv (deriv u) x + (-deriv (deriv v) y)) * (u x + v y) +
            (deriv u x + deriv v y) * (deriv u x - deriv v y))))
      exact h12'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hden : HasDerivAt (fun t => (u (x + t) + v (y - t)) ^ 3)
        (3 * (u x + v y) ^ 2 * (deriv u x - deriv v y)) 0 :=
      (hU_t.fun_pow 3).congr_deriv (by simp)
    have hdiv := hnum.fun_div hden (by simpa using pow_ne_zero 3 hUne)
    exact hdiv.congr_deriv (by
      simp only [M_expr, add_zero, sub_zero]
      field_simp
      ring)
  have hconst : (fun _ : ℝ => deriv (deriv Ψ) (x + y)) =ᶠ[𝓝 0] fun t => K (x + t) (y - t) := by
    have hmem_I : ∀ᶠ t in 𝓝 (0 : ℝ), x + t ∈ I :=
      ((continuousAt_const.add continuousAt_id).eventually (hI.mem_nhds (by simpa using hx)))
    have hmem_J : ∀ᶠ t in 𝓝 (0 : ℝ), y - t ∈ J :=
      ((continuousAt_const.sub continuousAt_id).eventually (hJ.mem_nhds (by simpa using hy)))
    filter_upwards [hmem_I, hmem_J] with t htI htJ
    rw [hK_eq (x + t) htI (y - t) htJ]
    ring_nf
  have h0 : M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
      (deriv (deriv u) x) (deriv (deriv v) y) / (u x + v y) ^ 4 = 0 :=
    (hKt.congr_of_eventuallyEq hconst).unique (hasDerivAt_const 0 _)
  exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 4 hUne)

/-! ### Section 5: Step 3: Classification of `C^5` solutions of (M) on an open box -/

/-- The four possible single-function forms appearing in the lemma. -/
def IsConstOn (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ c, ∀ x ∈ I, u x = c

def IsAffineOn (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ m n, m ≠ 0 ∧ ∀ x ∈ I, u x = m * x + n

def IsPoleOn (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ c K e, K ≠ 0 ∧ ∀ x ∈ I, x - e ≠ 0 ∧ u x = c + K / (x - e)

def IsSqrtOn (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ c m k, k ≠ 0 ∧ ∀ x ∈ I, 0 < m + 2 * k * x ∧ (u x - c) ^ 2 = (m + 2 * k * x) / k ^ 2

/-- The five pair types T0–T4 from PROOF.md Section 3. -/
def PairClass (u v : ℝ → ℝ) (I J : Set ℝ) : Prop :=
  (IsConstOn u I ∧ IsConstOn v J) ∨
  (∃ c k l, k ≠ 0 ∧ (∀ x ∈ I, u x = c) ∧ (∀ y ∈ J, k * y + l ≠ 0 ∧ v y = -c + 1 / (k * y + l))) ∨
  (∃ c k l, k ≠ 0 ∧ (∀ y ∈ J, v y = c) ∧ (∀ x ∈ I, k * x + l ≠ 0 ∧ u x = -c + 1 / (k * x + l))) ∨
  (∃ m n n', m ≠ 0 ∧ (∀ x ∈ I, u x = m * x + n) ∧ (∀ y ∈ J, v y = m * y + n')) ∨
  (∃ c K e, K ≠ 0 ∧
    (∀ x ∈ I, x - e ≠ 0 ∧ u x = c + K / (x - e)) ∧
    (∀ y ∈ J, y + e ≠ 0 ∧ v y = -c + K / (y + e))) ∨
  (∃ c m k, k ≠ 0 ∧
    (∀ x ∈ I, 0 < m + 2 * k * x ∧ (u x - c) ^ 2 = (m + 2 * k * x) / k ^ 2) ∧
    (∀ y ∈ J, 0 < m - 2 * k * y ∧ (v y + c) ^ 2 = (m - 2 * k * y) / k ^ 2))

/-- Dichotomy on an open box: a continuous function is either identically zero on `I × J`
    or nowhere zero on a nonempty open sub-box `I' × J' ⊆ I × J`. -/
lemma subbox_dichotomy {f : ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hf : ContinuousOn f (I ×ˢ J)) :
    (∀ x ∈ I, ∀ y ∈ J, f (x, y) = 0) ∨
    ∃ I' J' : Set ℝ, IsOpen I' ∧ IsOpen J' ∧ Convex ℝ I' ∧ Convex ℝ J' ∧
      I'.Nonempty ∧ J'.Nonempty ∧ I' ⊆ I ∧ J' ⊆ J ∧ ∀ x ∈ I', ∀ y ∈ J', f (x, y) ≠ 0 := by
  by_cases h : ∀ x ∈ I, ∀ y ∈ J, f (x, y) = 0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := h
    have hc : ContinuousAt f (x₀, y₀) := hf.continuousAt ((hI.prod hJ).mem_nhds ⟨hx₀, hy₀⟩)
    have hev : ∀ᶠ q in 𝓝 (x₀, y₀), q ∈ I ×ˢ J ∧ f q ≠ 0 :=
      Filter.Eventually.and ((hI.prod hJ).mem_nhds ⟨hx₀, hy₀⟩) (hc.eventually_ne hne)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨p, hp, q, hq, hpq⟩ := hev
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hp
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hq
    have hx0_d : dist x₀ x₀ < δ₁ := by simpa using hδ₁
    have hy0_d : dist y₀ y₀ < δ₂ := by simpa using hδ₂
    refine ⟨Metric.ball x₀ δ₁, Metric.ball y₀ δ₂, Metric.isOpen_ball, Metric.isOpen_ball,
      convex_ball x₀ δ₁, convex_ball y₀ δ₂,
      ⟨x₀, Metric.mem_ball_self hδ₁⟩, ⟨y₀, Metric.mem_ball_self hδ₂⟩,
      fun x hx => (hpq (hball₁ hx) (hball₂ hy0_d)).1.1,
      fun y hy => (hpq (hball₁ hx0_d) (hball₂ hy)).1.2,
      fun x hx y hy => (hpq (hball₁ hx) (hball₂ hy)).2⟩

/-- Helper: a function with zero derivative on a convex set is constant on it. -/
lemma eq_const_of_deriv_eq_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hIne : I.Nonempty)
    (hd : ∀ x ∈ I, HasDerivAt f 0 x) :
    ∃ c, ∀ x ∈ I, f x = c := by
  obtain ⟨x₀, hx₀⟩ := hIne
  refine ⟨f x₀, fun x hx => ?_⟩
  have hlt_eq : ∀ a ∈ I, ∀ b ∈ I, a < b → f b = f a := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    have hcont : ContinuousOn f (Icc a b) :=
      fun y hy => (hd y (hsub hy)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Ioo a b, HasDerivAt f 0 y :=
      fun y hy => hd y (hsub (Ioo_subset_Icc_self hy))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hab hcont hdiff
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have : f b - f a = 0 := by field_simp at hc; linarith
    linarith
  rcases lt_trichotomy x x₀ with h | h | h
  · exact (hlt_eq x hx x₀ hx₀ h).symm
  · rw [h]
  · exact hlt_eq x₀ hx₀ x hx h

/-- Helper: if `f' = m` on a convex set `I`, then `f x = m * x + n`. -/
lemma eq_affine_of_deriv_eq_const {f : ℝ → ℝ} {I : Set ℝ} {m : ℝ}
    (hI_conv : Convex ℝ I) (hIne : I.Nonempty)
    (hd : ∀ x ∈ I, HasDerivAt f m x) :
    ∃ n, ∀ x ∈ I, f x = m * x + n := by
  have hg : ∀ x ∈ I, HasDerivAt (fun y => f y - m * y) 0 x := fun x hx => by
    have h := (hd x hx).fun_sub ((hasDerivAt_id x).const_mul m)
    exact h.congr_deriv (by ring)
  obtain ⟨n, hn⟩ := eq_const_of_deriv_eq_zero hI_conv hIne hg
  exact ⟨n, fun x hx => by linarith [hn x hx]⟩

/-- Helper: if two continuous functions satisfy `u x = v y` on nonempty `I × J`,
    both equal a single constant. -/
lemma eq_const_of_sep_eq {u v : ℝ → ℝ} {I J : Set ℝ}
    (hIne : I.Nonempty) (hJne : J.Nonempty) (h : ∀ x ∈ I, ∀ y ∈ J, u x = v y) :
    ∃ c, (∀ x ∈ I, u x = c) ∧ (∀ y ∈ J, v y = c) := by
  obtain ⟨x₀, hx₀⟩ := hIne
  obtain ⟨y₀, hy₀⟩ := hJne
  refine ⟨u x₀, fun x hx => (h x hx y₀ hy₀).trans (h x₀ hx₀ y₀ hy₀).symm,
    fun y hy => (h x₀ hx₀ y hy).symm⟩

/-- Helper: if a polynomial `a * x^2 + b * x + c = 0` on a nonempty open set `I`,
    then `a = 0`, `b = 0`, `c = 0`. -/
lemma poly2_eq_zero_of_open {a b c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIne : I.Nonempty)
    (h : ∀ x ∈ I, a * x ^ 2 + b * x + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨x₀, hx₀⟩ := hIne
  have h1 : 2 * a * x₀ + b = 0 := by
    have hd : HasDerivAt (fun x => a * x ^ 2 + b * x + c) (2 * a * x₀ + b) x₀ := by
      have hA := ((hasDerivAt_id x₀).fun_pow 2).const_mul a
      have hB := (hasDerivAt_id x₀).const_mul b
      exact ((hA.fun_add hB).fun_add (hasDerivAt_const x₀ c)).congr_deriv (by simp; ring)
    exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hx₀) fun x hx => (h x hx).symm)).unique
      (hasDerivAt_const x₀ 0)
  have h2 : ∀ x ∈ I, 2 * a * x + b = 0 := fun x hx => by
    have hd : HasDerivAt (fun t => a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
      have hA := ((hasDerivAt_id x).fun_pow 2).const_mul a
      have hB := (hasDerivAt_id x).const_mul b
      exact ((hA.fun_add hB).fun_add (hasDerivAt_const x c)).congr_deriv (by simp; ring)
    exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => (h t ht).symm)).unique
      (hasDerivAt_const x 0)
  have ha : 2 * a = 0 := by
    have hd : HasDerivAt (fun t => 2 * a * t + b) (2 * a) x₀ :=
      (((hasDerivAt_id x₀).const_mul (2 * a)).fun_add (hasDerivAt_const x₀ b)).congr_deriv (by ring)
    exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hx₀) fun t ht => (h2 t ht).symm)).unique
      (hasDerivAt_const x₀ 0)
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by rw [ha0] at h1; linarith
  have hc0 : c = 0 := by have := h x₀ hx₀; rw [ha0, hb0] at this; linarith
  exact ⟨ha0, hb0, hc0⟩

/-- Symmetry of `M_expr`: swapping `(u, x)` and `(v, y)` negates `M_expr`. -/
lemma M_expr_swap (z U a b c d : ℝ) :
    M_expr z U b a d c = -M_expr z U a b c d := by
  simp only [M_expr]; ring

/-- Case `A = 0` (i.e. `u` constant): gives T0 or T1. -/
lemma pair_case_A_zero {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hM : ∀ x ∈ I, ∀ y ∈ J,
      M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
        (deriv (deriv u) x) (deriv (deriv v) y) = 0)
    (hdu0 : ∀ x ∈ I, deriv u x = 0) :
    PairClass u v I J := by
  obtain ⟨c, hc⟩ := eq_const_of_deriv_eq_zero hI_conv hIne fun x hx => by
    have hd := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    rwa [hdu0 x hx] at hd
  obtain ⟨x₀, hx₀⟩ := hIne
  have hv_ne : ∀ y ∈ J, c + v y ≠ 0 := fun y hy => by
    have := hU x₀ hx₀ y hy; rw [hc x₀ hx₀] at this; linarith
  have hdv_cd : ∀ y ∈ J, ContDiffAt ℝ 4 (deriv v) y := fun y hy =>
    ((hv.contDiffAt (hJ_open.mem_nhds hy)).fderiv_right (m := 4) (by norm_num)).clm_apply
      contDiffAt_const
  -- From M = 0 with u = c, u' = u'' = 0: U * (U * v'' - 2 * v'^2) = 0
  have hode : ∀ y ∈ J, (c + v y) * deriv (deriv v) y - 2 * (deriv v y) ^ 2 = 0 := fun y hy => by
    have hm := hM x₀ hx₀ y hy
    have hdu0' : deriv u x₀ = 0 := hdu0 x₀ hx₀
    have hddu0' : deriv (deriv u) x₀ = 0 := by
      have hev : deriv u =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hI_open.mem_nhds hx₀) hdu0
      rw [hev.deriv_eq, deriv_const]
    rw [hc x₀ hx₀, hdu0', hddu0'] at hm
    simp only [M_expr, mul_zero, zero_mul, sub_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0)] at hm
    have hfact : (c + v y) * ((c + v y) * deriv (deriv v) y - 2 * (deriv v y) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hfact).resolve_left (hv_ne y hy)
  -- Therefore (1 / (c + v))'' = 0, so (1 / (c + v))' = -k
  have hd_inv2 : ∀ y ∈ J, HasDerivAt (fun t => -deriv v t / (c + v t) ^ 2) 0 y := fun y hy => by
    have hvd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hv2d := ((hdv_cd y hy).differentiableAt (by norm_num)).hasDerivAt
    have hnum := hv2d.fun_neg
    have hden := ((hasDerivAt_const y c).fun_add hvd).fun_pow 2
    have hdiv := hnum.fun_div hden (pow_ne_zero 2 (hv_ne y hy))
    exact hdiv.congr_deriv (by
      have := hode y hy
      have hne := hv_ne y hy
      simp only [zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      linarith)
  obtain ⟨k, hk⟩ := eq_const_of_deriv_eq_zero hJ_conv hJne hd_inv2
  have hd_inv1 : ∀ y ∈ J, HasDerivAt (fun t => 1 / (c + v t)) k y := fun y hy => by
    have hvd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have h := (hasDerivAt_const y (1 : ℝ)).fun_div ((hasDerivAt_const y c).fun_add hvd) (hv_ne y hy)
    exact h.congr_deriv (by
      have := hk y hy
      simp only [zero_mul, zero_add, zero_sub, one_mul]
      linarith)
  obtain ⟨l, hl⟩ := eq_affine_of_deriv_eq_const hJ_conv hJne hd_inv1
  by_cases hk0 : k = 0
  · left
    refine ⟨⟨c, hc⟩, ⟨-c + 1 / l, fun y hy => ?_⟩⟩
    have hval := hl y hy; rw [hk0, zero_mul, zero_add] at hval
    have hne := hv_ne y hy
    have hl_ne : l ≠ 0 := by intro h0; rw [h0] at hval; exact absurd hval (one_div_ne_zero hne)
    have hcv : c + v y = 1 / l := by
      have : (1 / (c + v y))⁻¹ = l⁻¹ := congrArg Inv.inv hval
      simpa using this
    linarith
  · right; left
    refine ⟨c, k, l, hk0, hc, fun y hy => ?_⟩
    have hval := hl y hy
    have hne := hv_ne y hy
    have hkl_ne : k * y + l ≠ 0 := by
      intro h0; rw [h0] at hval; exact absurd hval (one_div_ne_zero hne)
    refine ⟨hkl_ne, ?_⟩
    have hcv : c + v y = 1 / (k * y + l) := by
      have : (1 / (c + v y))⁻¹ = (k * y + l)⁻¹ := congrArg Inv.inv hval
      simpa [one_div] using this
    linarith

/-- Case `A = B` (i.e. `u'(x) = v'(y)`): gives T0 or T2. -/
lemma pair_case_A_eq_B {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hdu_eq : ∀ x ∈ I, ∀ y ∈ J, deriv u x = deriv v y) :
    PairClass u v I J := by
  obtain ⟨m, hm1, hm2⟩ := eq_const_of_sep_eq hIne hJne hdu_eq
  obtain ⟨n, hn⟩ := eq_affine_of_deriv_eq_const hI_conv hIne fun x hx => by
    have hd := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    rwa [hm1 x hx] at hd
  obtain ⟨n', hn'⟩ := eq_affine_of_deriv_eq_const hJ_conv hJne fun y hy => by
    have hd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rwa [hm2 y hy] at hd
  by_cases hm0 : m = 0
  · left
    exact ⟨⟨n, fun x hx => by rw [hn x hx, hm0]; ring⟩,
      ⟨n', fun y hy => by rw [hn' y hy, hm0]; ring⟩⟩
  · right; right; right; left
    exact ⟨m, n, n', hm0, hn, hn'⟩

/-- Case `AB = 1` (i.e. `(x+y)^2 u'(x) v'(y) = (u(x)+v(y))^2`): gives T2 or T3. -/
lemma pair_case_AB_eq_one {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hz : ∀ x ∈ I, ∀ y ∈ J, x + y ≠ 0)
    (hdu_ne : ∀ x ∈ I, deriv u x ≠ 0) (hdv_ne : ∀ y ∈ J, deriv v y ≠ 0)
    (hAB : ∀ x ∈ I, ∀ y ∈ J,
      (x + y) ^ 2 * deriv u x * deriv v y = (u x + v y) ^ 2) :
    PairClass u v I J := by
  obtain ⟨y₀, hy₀⟩ := hJne
  set v₀ := v y₀
  set b₀ := deriv v y₀
  have hb₀ : b₀ ≠ 0 := hdv_ne y₀ hy₀
  -- d/dx [ 1/(u x + v₀) - 1/(b₀ (x + y₀)) ] = 0 on I
  have hd_diff : ∀ x ∈ I, HasDerivAt (fun t => 1 / (u t + v₀) - 1 / (b₀ * (t + y₀))) 0 x := by
    intro x hx
    have hud := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hUne : u x + v₀ ≠ 0 := ne_of_gt (hU x hx y₀ hy₀)
    have hzne : x + y₀ ≠ 0 := hz x hx y₀ hy₀
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_div (hud.fun_add (hasDerivAt_const x v₀)) hUne
    have h2 := (hasDerivAt_const x (1 : ℝ)).fun_div
      (((hasDerivAt_id x).fun_add (hasDerivAt_const x y₀)).const_mul b₀) (mul_ne_zero hb₀ hzne)
    exact (h1.fun_sub h2).congr_deriv (by
      have hab := hAB x hx y₀ hy₀
      simp only [zero_mul, zero_add, zero_sub, one_mul, mul_one, id]
      field_simp
      linarith)
  obtain ⟨C, hC⟩ := eq_const_of_deriv_eq_zero hI_conv hIne hd_diff
  by_cases hC0 : C = 0
  · -- Affine case: u(x) = b₀ * x + (b₀ * y₀ - v₀), then T2
    have hu_aff : ∀ x ∈ I, u x = b₀ * x + (b₀ * y₀ - v₀) := fun x hx => by
      have h := hC x hx; rw [hC0, sub_eq_zero] at h
      have hinv := congrArg Inv.inv h
      simp only [one_div, inv_inv] at hinv
      linarith
    have hdu_val : ∀ x ∈ I, deriv u x = b₀ := fun x hx => by
      have hev : u =ᶠ[𝓝 x] fun t => b₀ * t + (b₀ * y₀ - v₀) :=
        Filter.eventually_of_mem (hI_open.mem_nhds hx) hu_aff
      rw [hev.deriv_eq]
      exact ((((hasDerivAt_id x).const_mul b₀).fun_add (hasDerivAt_const x (b₀ * y₀ - v₀))).congr_deriv
        (by ring)).deriv
    obtain ⟨x₀, hx₀⟩ := hIne
    have hdv_val : ∀ y ∈ J, deriv v y = b₀ := fun y hy => by
      have hpoly : ∀ x ∈ I,
          (b₀ * deriv v y - b₀ ^ 2) * x ^ 2 +
          (2 * b₀ * deriv v y * y - 2 * b₀ * (b₀ * y₀ - v₀ + v y)) * x +
          (b₀ * deriv v y * y ^ 2 - (b₀ * y₀ - v₀ + v y) ^ 2) = 0 := fun x hx => by
        have hab := hAB x hx y hy
        rw [hdu_val x hx, hu_aff x hx] at hab
        linarith
      have hlead := (poly2_eq_zero_of_open hI_open ⟨x₀, hx₀⟩ hpoly).1
      have : b₀ * (deriv v y - b₀) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb₀)
    right; right; right; left
    obtain ⟨n', hn'⟩ := eq_affine_of_deriv_eq_const hJ_conv ⟨y₀, hy₀⟩ fun y hy => by
      have hd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
      rwa [hdv_val y hy] at hd
    exact ⟨b₀, b₀ * y₀ - v₀, n', hb₀, hu_aff, hn'⟩
  · -- Pole case: u(x) = c + K / (x - e), then T3
    set c : ℝ := -v₀ + 1 / C
    set K : ℝ := -1 / (b₀ * C ^ 2)
    set e : ℝ := -y₀ - 1 / (b₀ * C)
    have hK_ne : K ≠ 0 := by
      dsimp [K]; exact div_ne_zero (by norm_num) (mul_ne_zero hb₀ (pow_ne_zero 2 hC0))
    have hu_pole : ∀ x ∈ I, x - e ≠ 0 ∧ u x = c + K / (x - e) := fun x hx => by
      have h := hC x hx
      have hUne : u x + v₀ ≠ 0 := ne_of_gt (hU x hx y₀ hy₀)
      have hzne : x + y₀ ≠ 0 := hz x hx y₀ hy₀
      have hinv_eq : 1 / (u x + v₀) = (1 + C * b₀ * (x + y₀)) / (b₀ * (x + y₀)) := by
        have h1 : 1 / (u x + v₀) = C + 1 / (b₀ * (x + y₀)) := by linarith
        rw [h1]; field_simp; ring
      have hxe_ne : x - e ≠ 0 := by
        have hlin : 1 + C * b₀ * (x + y₀) = C * b₀ * (x - e) := by dsimp [e]; field_simp; ring
        have hpos : 1 + C * b₀ * (x + y₀) ≠ 0 := by
          intro h0; rw [h0, zero_div] at hinv_eq; exact one_div_ne_zero hUne hinv_eq
        intro h0; rw [h0, mul_zero] at hlin; exact hpos hlin
      refine ⟨hxe_ne, ?_⟩
      have hpos : 1 + C * b₀ * (x + y₀) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hinv_eq; exact one_div_ne_zero hUne hinv_eq
      have hinv' : u x + v₀ = (b₀ * (x + y₀)) / (1 + C * b₀ * (x + y₀)) := by
        have := congrArg Inv.inv hinv_eq
        simpa [one_div, inv_div] using this
      have hden : 1 + C * b₀ * (x + y₀) = C * b₀ * (x - e) := by dsimp [e]; field_simp; ring
      have hcx : u x + v₀ = 1 / C + K / (x - e) := by
        rw [hinv', hden]
        have h1 : b₀ * (x + y₀) = (C * b₀ * (x - e) - 1) / C := by
          field_simp; linarith
        rw [h1]; dsimp [K]; field_simp; ring
      dsimp [c]; linarith
    have hdu_pole : ∀ x ∈ I, deriv u x = -K / (x - e) ^ 2 := fun x hx => by
      have hxe_ne := (hu_pole x hx).1
      have hev : u =ᶠ[𝓝 x] fun t => c + K / (t - e) :=
        Filter.eventually_of_mem (hI_open.mem_nhds hx) fun t ht => (hu_pole t ht).2
      rw [hev.deriv_eq]
      have hd := (hasDerivAt_const x c).fun_add
        ((hasDerivAt_const x K).fun_div ((hasDerivAt_id x).fun_sub (hasDerivAt_const x e)) hxe_ne)
      exact (hd.congr_deriv (by simp)).deriv
    right; right; right; right; left
    refine ⟨c, K, e, hK_ne, hu_pole, fun y hy => ?_⟩
    -- Clear (x - e)^2 in AB = 1: -K v'(y) (x+y)^2 = ((c + v y)(x - e) + K)^2
    have hpoly : ∀ x ∈ I,
        ((c + v y) ^ 2 + K * deriv v y) * x ^ 2 +
        (2 * (c + v y) * (K - e * (c + v y)) + 2 * K * deriv v y * y) * x +
        ((K - e * (c + v y)) ^ 2 + K * deriv v y * y ^ 2) = 0 := fun x hx => by
      have ⟨hxe_ne, hux⟩ := hu_pole x hx
      have hab := hAB x hx y hy
      rw [hdu_pole x hx, hux] at hab
      field_simp at hab
      linarith
    obtain ⟨hc2, hc1, _⟩ := poly2_eq_zero_of_open hI_open hIne hpoly
    have hcv_ne : c + v y ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hc2
      exact mul_ne_zero hK_ne (hdv_ne y hy) hc2
    have hKv : K * deriv v y = -(c + v y) ^ 2 := by linarith
    have hye : (c + v y) * (y + e) = K := by
      have : 2 * (c + v y) * (K - (c + v y) * (y + e)) = 0 := by
        linear_combination hc1 - 2 * y * hKv
      have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hcv_ne)
      linarith
    have hye_ne : y + e ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hye; exact hK_ne hye.symm
    refine ⟨hye_ne, ?_⟩
    field_simp at hye ⊢
    linarith

/-- Case `2AB = A + B` with `A, B ≠ 0`, `A ≠ B`: gives T4. -/
lemma pair_case_2AB_eq_ApB {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hz : ∀ x ∈ I, ∀ y ∈ J, x + y ≠ 0)
    (hdu_ne : ∀ x ∈ I, deriv u x ≠ 0) (hdv_ne : ∀ y ∈ J, deriv v y ≠ 0)
    (hne : ∀ x ∈ I, ∀ y ∈ J, deriv u x ≠ deriv v y)
    (h2AB : ∀ x ∈ I, ∀ y ∈ J,
      2 * (x + y) * deriv u x * deriv v y = (u x + v y) * (deriv u x + deriv v y)) :
    PairClass u v I J := by
  let P : ℝ → ℝ := fun x => 1 / deriv u x
  let Q : ℝ → ℝ := fun y => 1 / deriv v y
  have hPQ : ∀ x ∈ I, ∀ y ∈ J, (u x + v y) * (P x + Q y) = 2 * (x + y) := fun x hx y hy => by
    dsimp [P, Q]; have := h2AB x hx y hy
    have h1 := hdu_ne x hx; have h2 := hdv_ne y hy
    field_simp at this ⊢; linarith
  have hP_d : ∀ x ∈ I, DifferentiableAt ℝ P x := fun x hx =>
    (differentiableAt_const (1 : ℝ)).fun_div
      ((((hu.contDiffAt (hI_open.mem_nhds hx)).fderiv_right (m := 4) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)) (hdu_ne x hx)
  have hQ_d : ∀ y ∈ J, DifferentiableAt ℝ Q y := fun y hy =>
    (differentiableAt_const (1 : ℝ)).fun_div
      ((((hv.contDiffAt (hJ_open.mem_nhds hy)).fderiv_right (m := 4) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)) (hdv_ne y hy)
  -- Differentiate (u+v)(P+Q) = 2(x+y) in x: (P+Q)/P + (u+v) P' = 2, so 2(x+y) P P' = P^2 - Q^2
  have hPP' : ∀ x ∈ I, ∀ y ∈ J, 2 * (x + y) * (P x * deriv P x) = P x ^ 2 - Q y ^ 2 := by
    intro x hx y hy
    have hud := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hPd := (hP_d x hx).hasDerivAt
    have hL := (hud.fun_add (hasDerivAt_const x (v y))).fun_mul (hPd.fun_add (hasDerivAt_const x (Q y)))
    have hR : HasDerivAt (fun t : ℝ => 2 * (t + y)) 2 x :=
      (((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).const_mul 2).congr_deriv (by norm_num)
    have h1 : deriv u x * (P x + Q y) + (u x + v y) * deriv P x = 2 := by
      have heq := hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds hx) fun t ht => (hPQ t ht y hy).symm)
      simpa using heq.unique hR
    have hduP : deriv u x * P x = 1 := by dsimp [P]; exact mul_one_div_cancel (hdu_ne x hx)
    have hmul : (u x + v y) * (P x + Q y) = 2 * (x + y) := hPQ x hx y hy
    linear_combination P x * (P x + Q y) * h1 - (P x + Q y) ^ 2 * hduP - P x * deriv P x * hmul
  have hQQ' : ∀ x ∈ I, ∀ y ∈ J, 2 * (x + y) * (Q y * deriv Q y) = -(P x ^ 2 - Q y ^ 2) := by
    intro x hx y hy
    have hvd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hQd := (hQ_d y hy).hasDerivAt
    have hL := ((hasDerivAt_const y (u x)).fun_add hvd).fun_mul ((hasDerivAt_const y (P x)).fun_add hQd)
    have hR : HasDerivAt (fun t : ℝ => 2 * (x + t)) 2 y :=
      (((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).const_mul 2).congr_deriv (by norm_num)
    have h1 : deriv v y * (P x + Q y) + (u x + v y) * deriv Q y = 2 := by
      have heq := hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun t ht => (hPQ x hx t ht).symm)
      simpa using heq.unique hR
    have hdvQ : deriv v y * Q y = 1 := by dsimp [Q]; exact mul_one_div_cancel (hdv_ne y hy)
    have hmul : (u x + v y) * (P x + Q y) = 2 * (x + y) := hPQ x hx y hy
    linear_combination Q y * (P x + Q y) * h1 - (P x + Q y) ^ 2 * hdvQ - Q y * deriv Q y * hmul
  -- Hence P P' = -Q Q' = k (constant)
  have hsep : ∀ x ∈ I, ∀ y ∈ J, P x * deriv P x = -(Q y * deriv Q y) := fun x hx y hy => by
    have h1 := hPP' x hx y hy; have h2 := hQQ' x hx y hy
    have hmul : 2 * (x + y) * (P x * deriv P x + Q y * deriv Q y) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (hz x hx y hy))
    linarith
  obtain ⟨k, hk1, hk2⟩ := eq_const_of_sep_eq hIne hJne hsep
  -- Therefore k ≠ 0 (else P^2 = Q^2 gives A = B or z = 0)
  have hk_ne : k ≠ 0 := by
    intro hk0
    obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
    have hsq : P x₀ ^ 2 = Q y₀ ^ 2 := by
      have := hPP' x₀ hx₀ y₀ hy₀; rw [hk1 x₀ hx₀, hk0, mul_zero] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpq | hpq
    · have : deriv u x₀ = deriv v y₀ := by
        dsimp [P, Q] at hpq
        have := congrArg Inv.inv hpq
        simpa [one_div] using this
      exact hne x₀ hx₀ y₀ hy₀ this
    · have := hPQ x₀ hx₀ y₀ hy₀
      rw [hpq, neg_add_cancel, mul_zero] at this
      exact hz x₀ hx₀ y₀ hy₀ (by linarith)
  -- Integrate P^2 - 2kx = m and Q^2 + 2ky = m
  have hdP2 : ∀ x ∈ I, HasDerivAt (fun t => P t ^ 2 - 2 * k * t) 0 x := fun x hx => by
    have h1 := (hP_d x hx).hasDerivAt.fun_pow 2
    have h2 := (hasDerivAt_id x).const_mul (2 * k)
    exact (h1.fun_sub h2).congr_deriv (by
      have := hk1 x hx; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; linarith)
  obtain ⟨m, hm⟩ := eq_const_of_deriv_eq_zero hI_conv hIne hdP2
  have hP2 : ∀ x ∈ I, P x ^ 2 = m + 2 * k * x := fun x hx => by linarith [hm x hx]
  have hQ2 : ∀ y ∈ J, Q y ^ 2 = m - 2 * k * y := fun y hy => by
    obtain ⟨x₀, hx₀⟩ := hIne
    have := hPP' x₀ hx₀ y hy
    rw [hk1 x₀ hx₀, hP2 x₀ hx₀] at this
    linarith
  -- Integrate u - P/k = c and v + Q/k = -c
  have hd_uP : ∀ x ∈ I, HasDerivAt (fun t => u t - P t / k) 0 x := fun x hx => by
    have hud := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hPd := (hP_d x hx).hasDerivAt.div_const k
    exact (hud.fun_sub hPd).congr_deriv (by
      have h1 := hk1 x hx
      have hPne : P x ≠ 0 := one_div_ne_zero (hdu_ne x hx)
      have hduP : deriv u x = 1 / P x := by dsimp [P]; rw [one_div_one_div]
      rw [hduP]; field_simp; linarith)
  obtain ⟨c, hc⟩ := eq_const_of_deriv_eq_zero hI_conv hIne hd_uP
  have hd_vQ : ∀ y ∈ J, HasDerivAt (fun t => v t + Q t / k) 0 y := fun y hy => by
    have hvd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hQd := (hQ_d y hy).hasDerivAt.div_const k
    exact (hvd.fun_add hQd).congr_deriv (by
      have h1 := hk2 y hy
      have hQne : Q y ≠ 0 := one_div_ne_zero (hdv_ne y hy)
      have hdvQ : deriv v y = 1 / Q y := by dsimp [Q]; rw [one_div_one_div]
      rw [hdvQ]; field_simp; linarith)
  obtain ⟨c', hc'⟩ := eq_const_of_deriv_eq_zero hJ_conv hJne hd_vQ
  have hcc' : c' = -c := by
    obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
    have hPQ0 := hPQ x₀ hx₀ y₀ hy₀
    have hu0 : u x₀ = c + P x₀ / k := by linarith [hc x₀ hx₀]
    have hv0 : v y₀ = c' - Q y₀ / k := by linarith [hc' y₀ hy₀]
    rw [hu0, hv0] at hPQ0
    have hPQ_ne : P x₀ + Q y₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hPQ0; exact hz x₀ hx₀ y₀ hy₀ (by linarith)
    have hdiff_sq : P x₀ ^ 2 - Q y₀ ^ 2 = 2 * k * (x₀ + y₀) := by
      rw [hP2 x₀ hx₀, hQ2 y₀ hy₀]; ring
    have hPQ_k : k * ((c + c') * (P x₀ + Q y₀)) = 0 := by
      field_simp at hPQ0
      linear_combination hPQ0 - hdiff_sq
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hPQ_k).resolve_left hk_ne)).resolve_right hPQ_ne
    linarith
  right; right; right; right; right
  refine ⟨c, m, k, hk_ne, fun x hx => ?_, fun y hy => ?_⟩
  · have hPne : P x ≠ 0 := one_div_ne_zero (hdu_ne x hx)
    refine ⟨?_, ?_⟩
    · rw [← hP2 x hx]; positivity
    · have : u x - c = P x / k := by linarith [hc x hx]
      rw [this, div_pow, hP2 x hx]
  · have hQne : Q y ≠ 0 := one_div_ne_zero (hdv_ne y hy)
    refine ⟨?_, ?_⟩
    · rw [← hQ2 y hy]; positivity
    · have hvy : v y + c = -Q y / k := by
        have := hc' y hy; rw [hcc'] at this; rw [neg_div]; linarith
      rw [hvy, div_pow, neg_sq, hQ2 y hy]

/-- Case `2A = 1` (i.e. `u + v = 2 z u'(x)`) with `A ≠ 0`: impossible. -/
lemma pair_case_2A_eq_1_impossible {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hdu_ne : ∀ x ∈ I, deriv u x ≠ 0)
    (h2A : ∀ x ∈ I, ∀ y ∈ J, 2 * (x + y) * deriv u x = u x + v y) :
    False := by
  have hdv_eq : ∀ x ∈ I, ∀ y ∈ J, deriv v y = 2 * deriv u x := fun x hx y hy => by
    have hvd := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hL : HasDerivAt (fun t => 2 * (x + t) * deriv u x) (2 * deriv u x) y :=
      (((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).const_mul 2 |>.mul_const
        (deriv u x)).congr_deriv (by ring)
    have hR := (hasDerivAt_const y (u x)).fun_add hvd |>.congr_deriv (by ring)
    exact ((hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun t ht => (h2A x hx t ht).symm)).unique hR).symm
  obtain ⟨m, hm1, hm2⟩ := eq_const_of_sep_eq hJne hIne fun y hy x hx => hdv_eq x hx y hy
  obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
  have hm0 : m = 0 := by
    have hdu_m : ∀ x ∈ I, deriv u x = m / 2 := fun x hx => by linarith [hm2 x hx]
    have hL := ((((hasDerivAt_id x₀).fun_add (hasDerivAt_const x₀ y₀)).const_mul 2).mul_const
      (m / 2)).congr_deriv (by ring)
    have hud := ((hu.contDiffAt (hI_open.mem_nhds hx₀)).differentiableAt (by norm_num)).hasDerivAt
    have hR := (hud.fun_add (hasDerivAt_const x₀ (v y₀))).congr_deriv (by rw [hdu_m x₀ hx₀])
    have heq : (fun t => 2 * (t + y₀) * (m / 2)) =ᶠ[𝓝 x₀] fun t => u t + v y₀ :=
      Filter.eventually_of_mem (hI_open.mem_nhds hx₀) fun t ht => by
        rw [← hdu_m t ht]; exact h2A t ht y₀ hy₀
    have := (hL.congr_of_eventuallyEq heq.symm).unique hR
    linarith
  have : deriv u x₀ = 0 := by linarith [hm2 x₀ hx₀, hm0]
  exact hdu_ne x₀ hx₀ this

/-! ### Section 6: Step 4: Eliminating non-constant families for three traders -/

/-- Uniqueness of parameters for `IsSqrtOn`: if a `C^5` function `u` satisfies
    `(u - c)^2 = (m + 2kx)/k^2` with `k ≠ 0` on a nonempty open set `I`, then `c` and `k`
    are uniquely determined. -/
lemma isSqrtOn_unique {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hu : ContDiffOn ℝ 5 u I)
    {c₁ m₁ k₁ c₂ m₂ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (h₁ : ∀ x ∈ I, 0 < m₁ + 2 * k₁ * x ∧ (u x - c₁) ^ 2 = (m₁ + 2 * k₁ * x) / k₁ ^ 2)
    (h₂ : ∀ x ∈ I, 0 < m₂ + 2 * k₂ * x ∧ (u x - c₂) ^ 2 = (m₂ + 2 * k₂ * x) / k₂ ^ 2) :
    c₁ = c₂ ∧ k₁ = k₂ := by
  have hchar : ∀ c m k, k ≠ 0 →
      (∀ x ∈ I, 0 < m + 2 * k * x ∧ (u x - c) ^ 2 = (m + 2 * k * x) / k ^ 2) →
      ∀ x ∈ I, (u x - c) * deriv u x = 1 / k ∧
        (deriv u x) ^ 2 + (u x - c) * deriv (deriv u) x = 0 ∧
        u x - c ≠ 0 ∧ deriv (deriv u) x ≠ 0 := by
    intro c m k hk h x hx
    have huc_ne : u x - c ≠ 0 := by
      intro h0; have := (h x hx).2; rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at this
      exact ne_of_gt (div_pos (h x hx).1 (sq_pos_of_ne_zero hk)) this.symm
    have hfirst : ∀ y ∈ I, (u y - c) * deriv u y = 1 / k := by
      intro y hy
      have hud := ((hu.contDiffAt (hI.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
      have hL : HasDerivAt (fun t => (u t - c) ^ 2) (2 * (u y - c) * deriv u y) y :=
        ((hud.fun_sub (hasDerivAt_const y c)).fun_pow 2).congr_deriv (by simp)
      have hR : HasDerivAt (fun t => (m + 2 * k * t) / k ^ 2) (2 / k) y :=
        (((hasDerivAt_const y m).fun_add ((hasDerivAt_id y).const_mul (2 * k))).div_const (k ^ 2)).congr_deriv
          (by simp; field_simp)
      have heq := hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI.mem_nhds hy) fun t ht => (h t ht).2.symm)
      have h2 := heq.unique hR
      have : 2 * ((u y - c) * deriv u y) = 2 * (1 / k) := by rw [← mul_assoc, h2]; ring
      linarith
    have hdu_cd : ContDiffAt ℝ 4 (deriv u) x :=
      ((hu.contDiffAt (hI.mem_nhds hx)).fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
    have hud := ((hu.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hdu2 := (hdu_cd.differentiableAt (by norm_num)).hasDerivAt
    have hL2 : HasDerivAt (fun t => (u t - c) * deriv u t)
        (deriv u x * deriv u x + (u x - c) * deriv (deriv u) x) x :=
      (hud.fun_sub (hasDerivAt_const x c)).fun_mul hdu2 |>.congr_deriv (by ring)
    have hsec : (deriv u x) ^ 2 + (u x - c) * deriv (deriv u) x = 0 := by
      have := (hL2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => (hfirst t ht).symm)).unique
        (hasDerivAt_const x (1 / k))
      linarith
    have hdu_ne : deriv u x ≠ 0 := by
      intro h0; have := hfirst x hx; rw [h0, mul_zero] at this
      exact one_div_ne_zero hk this.symm
    have hddu_ne : deriv (deriv u) x ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at hsec
      exact pow_ne_zero 2 hdu_ne hsec
    exact ⟨hfirst x hx, hsec, huc_ne, hddu_ne⟩
  obtain ⟨x₀, hx₀⟩ := hIne
  obtain ⟨hf₁, hs₁, _, hd₁⟩ := hchar c₁ m₁ k₁ hk₁ h₁ x₀ hx₀
  obtain ⟨hf₂, hs₂, _, _⟩ := hchar c₂ m₂ k₂ hk₂ h₂ x₀ hx₀
  have hdiff : (c₂ - c₁) * deriv (deriv u) x₀ = 0 := by linarith
  have hc_eq : c₁ = c₂ := by linarith [(mul_eq_zero.mp hdiff).resolve_right hd₁]
  have hk_inv : 1 / k₁ = 1 / k₂ := by rw [← hf₁, ← hf₂, hc_eq]
  have hk_eq : k₁ = k₂ := by
    have := congrArg Inv.inv hk_inv; simpa [one_div] using this
  exact ⟨hc_eq, hk_eq⟩

/-- Pairwise disjointness of `IsConstOn`, `IsAffineOn`, `IsPoleOn`, `IsSqrtOn` for `C^5` functions
    on a nonempty open set `I`, encoded via `(u', u'', (u'/u'')')`. -/
lemma isConstOn_deriv_zero {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : IsConstOn u I) : ∀ x ∈ I, deriv u x = 0 := by
  obtain ⟨c, hc⟩ := h; intro x hx
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) hc), deriv_const]

lemma isAffineOn_derivs {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : IsAffineOn u I) : ∃ m, m ≠ 0 ∧ (∀ x ∈ I, deriv u x = m) ∧ (∀ x ∈ I, deriv (deriv u) x = 0) := by
  obtain ⟨m, n, hm, hmn⟩ := h
  have hd1 : ∀ x ∈ I, deriv u x = m := fun x hx => by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) hmn)]
    exact ((((hasDerivAt_id x).const_mul m).fun_add (hasDerivAt_const x n)).congr_deriv (by ring)).deriv
  exact ⟨m, hm, hd1, fun x hx => by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) hd1), deriv_const]⟩

lemma isPoleOn_derivs {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : IsPoleOn u I) : ∀ x ∈ I, deriv u x ≠ 0 ∧ deriv (deriv u) x ≠ 0 ∧
      deriv (fun t => deriv u t / deriv (deriv u) t) x = -(1 / 2 : ℝ) := by
  obtain ⟨c, K, e, hK, hce⟩ := h
  have hd1 : ∀ y ∈ I, deriv u y = -K / (y - e) ^ 2 := fun y hy => by
    have hne := (hce y hy).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hy) fun t ht => (hce t ht).2)]
    have hd := (hasDerivAt_const y c).fun_add
      ((hasDerivAt_const y K).fun_div ((hasDerivAt_id y).fun_sub (hasDerivAt_const y e)) hne)
    exact (hd.congr_deriv (by simp)).deriv
  have hd2 : ∀ y ∈ I, deriv (deriv u) y = 2 * K / (y - e) ^ 3 := fun y hy => by
    have hne := (hce y hy).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hy) hd1)]
    have hd := (hasDerivAt_const y (-K)).fun_div
      (((hasDerivAt_id y).fun_sub (hasDerivAt_const y e)).fun_pow 2) (pow_ne_zero 2 hne)
    exact (hd.congr_deriv (by simp; field_simp)).deriv
  intro x hx
  have hne := (hce x hx).1
  refine ⟨by rw [hd1 x hx]; exact div_ne_zero (neg_ne_zero.mpr hK) (pow_ne_zero 2 hne),
    by rw [hd2 x hx]; exact div_ne_zero (mul_ne_zero (by norm_num) hK) (pow_ne_zero 3 hne), ?_⟩
  have hrat : (fun t => deriv u t / deriv (deriv u) t) =ᶠ[𝓝 x] fun t => -(t - e) / 2 :=
    Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => by
      dsimp only
      have htne := (hce t ht).1
      rw [hd1 t ht, hd2 t ht]; field_simp
  rw [hrat.deriv_eq]
  exact (((((hasDerivAt_id x).fun_sub (hasDerivAt_const x e)).fun_neg).div_const 2).congr_deriv
    (by norm_num)).deriv

lemma isSqrtOn_derivs {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hu : ContDiffOn ℝ 5 u I)
    (h : IsSqrtOn u I) : ∀ x ∈ I, deriv u x ≠ 0 ∧ deriv (deriv u) x ≠ 0 ∧
      deriv (fun t => deriv u t / deriv (deriv u) t) x = -2 := by
  obtain ⟨c, m, k, hk, hcmk⟩ := h
  have hfirst : ∀ y ∈ I, (u y - c) * deriv u y = 1 / k := fun y hy => by
    have hud := ((hu.contDiffAt (hI.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hL : HasDerivAt (fun t => (u t - c) ^ 2) (2 * (u y - c) * deriv u y) y :=
      ((hud.fun_sub (hasDerivAt_const y c)).fun_pow 2).congr_deriv (by simp)
    have hR : HasDerivAt (fun t => (m + 2 * k * t) / k ^ 2) (2 / k) y :=
      (((hasDerivAt_const y m).fun_add ((hasDerivAt_id y).const_mul (2 * k))).div_const (k ^ 2)).congr_deriv
        (by simp; field_simp)
    have heq := hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hy) fun t ht => (hcmk t ht).2.symm)
    have h2 := heq.unique hR
    have : 2 * ((u y - c) * deriv u y) = 2 * (1 / k) := by rw [← mul_assoc, h2]; ring
    linarith
  have hsec : ∀ y ∈ I, (deriv u y) ^ 2 + (u y - c) * deriv (deriv u) y = 0 := fun y hy => by
    have hdu_cd : ContDiffAt ℝ 4 (deriv u) y :=
      ((hu.contDiffAt (hI.mem_nhds hy)).fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
    have hud := ((hu.contDiffAt (hI.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hdu2 := (hdu_cd.differentiableAt (by norm_num)).hasDerivAt
    have hL : HasDerivAt (fun t => (u t - c) * deriv u t)
        (deriv u y ^ 2 + (u y - c) * deriv (deriv u) y) y :=
      ((hud.fun_sub (hasDerivAt_const y c)).fun_mul hdu2).congr_deriv (by ring)
    have := (hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hy) fun t ht => (hfirst t ht).symm)).unique
      (hasDerivAt_const y (1 / k))
    linarith
  have hdu_ne : ∀ y ∈ I, deriv u y ≠ 0 := fun y hy h0 => by
    have := hfirst y hy; rw [h0, mul_zero] at this; exact one_div_ne_zero hk this.symm
  have hddu_ne : ∀ y ∈ I, deriv (deriv u) y ≠ 0 := fun y hy h0 => by
    have := hsec y hy; rw [h0, mul_zero, add_zero] at this
    exact pow_ne_zero 2 (hdu_ne y hy) this
  intro x hx
  refine ⟨hdu_ne x hx, hddu_ne x hx, ?_⟩
  have hrat : (fun t => deriv u t / deriv (deriv u) t) =ᶠ[𝓝 x] fun t => -(m + 2 * k * t) / k :=
    Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => by
      dsimp only
      have hd2 := hddu_ne t ht
      have h1 := hfirst t ht
      have h2 := hsec t ht
      have h3 := (hcmk t ht).2
      have hrat_eq : deriv u t / deriv (deriv u) t = -k * (u t - c) ^ 2 := by
        rw [div_eq_iff hd2]
        have hk1 : k * ((u t - c) * deriv u t) = 1 := by
          have := congrArg (k * ·) h1; field_simp at this; linarith
        linear_combination (u t - c) * k * h2 - deriv u t * hk1
      rw [hrat_eq, h3]; field_simp
  rw [hrat.deriv_eq]
  exact (((((hasDerivAt_const x m).fun_add ((hasDerivAt_id x).const_mul (2 * k))).fun_neg).div_const k).congr_deriv
    (by field_simp; ring)).deriv

/-- Helper: extract pole form `c + K / (x - e)` from `-c0 + 1 / (k * x + l)` (`k ≠ 0`). -/
lemma isPoleOn_of_inv_affine {u : ℝ → ℝ} {I : Set ℝ} {c k l : ℝ} (hk : k ≠ 0)
    (h : ∀ x ∈ I, k * x + l ≠ 0 ∧ u x = -c + 1 / (k * x + l)) :
    IsPoleOn u I := by
  refine ⟨-c, 1 / k, -l / k, one_div_ne_zero hk, fun x hx => ?_⟩
  have ⟨hne, hux⟩ := h x hx
  have hxne : x - (-l / k) ≠ 0 := by
    have heq : k * (x - (-l / k)) = k * x + l := by field_simp; ring
    intro h0; rw [h0, mul_zero] at heq; exact hne heq.symm
  refine ⟨hxne, ?_⟩
  rw [hux, add_right_inj, div_eq_div_iff hne hxne]
  field_simp; ring

lemma pairClass_symm {u v : ℝ → ℝ} {I J : Set ℝ} (h : PairClass u v I J) :
    PairClass v u J I := by
  rcases h with ⟨h1, h2⟩ | h | h | ⟨m, n, n', hm, h1, h2⟩ | ⟨c, K, e, hK, h1, h2⟩ |
    ⟨c, m, k, hk, h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n', n, hm, h2, h1⟩)))
  · right; right; right; right; left
    refine ⟨-c, K, -e, hK, fun y hy => ?_, fun x hx => ?_⟩
    · have ⟨hne, hv⟩ := h2 y hy; exact ⟨by simpa [sub_neg_eq_add] using hne, by simpa [sub_neg_eq_add] using hv⟩
    · have ⟨hne, hu⟩ := h1 x hx
      exact ⟨by rw [show x + -e = x - e by ring]; exact hne,
        by rw [neg_neg, show x + -e = x - e by ring]; exact hu⟩
  · right; right; right; right; right
    refine ⟨-c, m, -k, neg_ne_zero.mpr hk, fun y hy => ?_, fun x hx => ?_⟩
    · have ⟨hp, hv⟩ := h2 y hy
      exact ⟨by linarith, by
        rw [sub_neg_eq_add, neg_sq, show m + 2 * -k * y = m - 2 * k * y by ring]
        exact hv⟩
    · have ⟨hp, hu⟩ := h1 x hx
      exact ⟨by linarith, by rw [show u x + -c = u x - c by ring, neg_sq]; simpa [show m - 2 * -k * x = m + 2 * k * x by ring] using hu⟩

/-- A `PairClass` involving a `IsSqrtOn` function forces the partner to also be `IsSqrtOn`
    with opposite centre and opposite `k`. -/
lemma pairClass_of_isSqrtOn {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIne : I.Nonempty) (hu : ContDiffOn ℝ 5 u I)
    (hpc : PairClass u v I J) {c m k : ℝ} (hk : k ≠ 0)
    (hs : ∀ x ∈ I, 0 < m + 2 * k * x ∧ (u x - c) ^ 2 = (m + 2 * k * x) / k ^ 2) :
    ∀ y ∈ J, 0 < m - 2 * k * y ∧ (v y + c) ^ 2 = (m - 2 * k * y) / k ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hIne
  obtain ⟨hdu_ne, hddu_ne, hinv⟩ := isSqrtOn_derivs hI hu ⟨c, m, k, hk, hs⟩ x₀ hx₀
  rcases hpc with ⟨hc, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨c0, k0, l0, hk0, _, hp⟩ |
    ⟨m0, n0, _, hm0, haff, _⟩ | ⟨c0, K0, e0, hK0, hp, _⟩ | ⟨c', m', k', hk', hs', hv'⟩
  · exfalso; exact hdu_ne (isConstOn_deriv_zero hI hc x₀ hx₀)
  · exfalso; exact hdu_ne (isConstOn_deriv_zero hI ⟨_, hc⟩ x₀ hx₀)
  · exfalso
    have := (isPoleOn_derivs hI (isPoleOn_of_inv_affine hk0 hp) x₀ hx₀).2.2
    linarith
  · exfalso
    obtain ⟨_, _, _, hd2⟩ := isAffineOn_derivs hI ⟨m0, n0, hm0, haff⟩
    exact hddu_ne (hd2 x₀ hx₀)
  · exfalso
    have := (isPoleOn_derivs hI ⟨c0, K0, e0, hK0, hp⟩ x₀ hx₀).2.2
    linarith
  · obtain ⟨hc_eq, hk_eq⟩ := isSqrtOn_unique hI ⟨x₀, hx₀⟩ hu hk hk' hs hs'
    have hm_eq : m = m' := by
      have h1 := (hs x₀ hx₀).2
      have h2 := (hs' x₀ hx₀).2
      rw [hc_eq, hk_eq] at h1
      have : (m + 2 * k' * x₀) / k' ^ 2 = (m' + 2 * k' * x₀) / k' ^ 2 := h1.symm.trans h2
      have hk2_ne : k' ^ 2 ≠ 0 := pow_ne_zero 2 hk'
      field_simp at this
      linarith
    rw [hc_eq, hk_eq, hm_eq]
    exact hv'

/-- Uniqueness of parameters for `IsPoleOn`: if `u(x) = c₁ + K₁/(x-e₁) = c₂ + K₂/(x-e₂)`
    with `K₁, K₂ ≠ 0` on a nonempty open set `I`, then `c₁ = c₂`, `K₁ = K₂`, `e₁ = e₂`. -/
lemma isPoleOn_unique {u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    {c₁ K₁ e₁ c₂ K₂ e₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0)
    (h₁ : ∀ x ∈ I, x - e₁ ≠ 0 ∧ u x = c₁ + K₁ / (x - e₁))
    (h₂ : ∀ x ∈ I, x - e₂ ≠ 0 ∧ u x = c₂ + K₂ / (x - e₂)) :
    c₁ = c₂ ∧ K₁ = K₂ ∧ e₁ = e₂ := by
  obtain ⟨x₀, hx₀⟩ := hIne
  have hdu1 : ∀ x ∈ I, deriv u x = -K₁ / (x - e₁) ^ 2 := fun x hx => by
    have hne := (h₁ x hx).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => (h₁ t ht).2)]
    exact (((hasDerivAt_const x c₁).fun_add
      ((hasDerivAt_const x K₁).fun_div ((hasDerivAt_id x).fun_sub (hasDerivAt_const x e₁)) hne)).congr_deriv
        (by simp)).deriv
  have hdu2 : ∀ x ∈ I, deriv u x = -K₂ / (x - e₂) ^ 2 := fun x hx => by
    have hne := (h₂ x hx).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) fun t ht => (h₂ t ht).2)]
    exact (((hasDerivAt_const x c₂).fun_add
      ((hasDerivAt_const x K₂).fun_div ((hasDerivAt_id x).fun_sub (hasDerivAt_const x e₂)) hne)).congr_deriv
        (by simp)).deriv
  have hd2_1 : ∀ x ∈ I, deriv (deriv u) x = 2 * K₁ / (x - e₁) ^ 3 := fun x hx => by
    have hne := (h₁ x hx).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) hdu1)]
    exact (((hasDerivAt_const x (-K₁)).fun_div
      (((hasDerivAt_id x).fun_sub (hasDerivAt_const x e₁)).fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv
        (by simp; field_simp)).deriv
  have hd2_2 : ∀ x ∈ I, deriv (deriv u) x = 2 * K₂ / (x - e₂) ^ 3 := fun x hx => by
    have hne := (h₂ x hx).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) hdu2)]
    exact (((hasDerivAt_const x (-K₂)).fun_div
      (((hasDerivAt_id x).fun_sub (hasDerivAt_const x e₂)).fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv
        (by simp; field_simp)).deriv
  have hrat1 : deriv u x₀ / deriv (deriv u) x₀ = -(x₀ - e₁) / 2 := by
    have hne := (h₁ x₀ hx₀).1; rw [hdu1 x₀ hx₀, hd2_1 x₀ hx₀]; field_simp
  have hrat2 : deriv u x₀ / deriv (deriv u) x₀ = -(x₀ - e₂) / 2 := by
    have hne := (h₂ x₀ hx₀).1; rw [hdu2 x₀ hx₀, hd2_2 x₀ hx₀]; field_simp
  have he_eq : e₁ = e₂ := by linarith
  have hK_eq : K₁ = K₂ := by
    have := (hdu1 x₀ hx₀).symm.trans (hdu2 x₀ hx₀)
    have hne : x₀ - e₂ ≠ 0 := by rw [← he_eq]; exact (h₁ x₀ hx₀).1
    rw [he_eq] at this; field_simp at this; linarith
  have hc_eq : c₁ = c₂ := by
    have := (h₁ x₀ hx₀).2.symm.trans (h₂ x₀ hx₀).2
    rw [he_eq, hK_eq] at this; linarith
  exact ⟨hc_eq, hK_eq, he_eq⟩

/-- A `PairClass` involving a `IsPoleOn` function forces the partner to be either constant
    (with opposite constant part) or a pole (with opposite constant part and `v(y) = -u(-y)`). -/
lemma pairClass_of_isPoleOn {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIne : I.Nonempty) (hu : ContDiffOn ℝ 5 u I)
    (hpc : PairClass u v I J) {c K e : ℝ} (hK : K ≠ 0)
    (hp : ∀ x ∈ I, x - e ≠ 0 ∧ u x = c + K / (x - e)) :
    (∀ y ∈ J, v y = -c) ∨
    (∃ c' K' e', K' ≠ 0 ∧ c' = -c ∧ ∀ y ∈ J, y - e' ≠ 0 ∧ v y = c' + K' / (y - e')) := by
  obtain ⟨x₀, hx₀⟩ := hIne
  obtain ⟨hdu_ne, hddu_ne, hinv⟩ := isPoleOn_derivs hI ⟨c, K, e, hK, hp⟩ x₀ hx₀
  rcases hpc with ⟨hc, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨c0, k0, l0, hk0, hvc, hup⟩ |
    ⟨m0, n0, _, hm0, haff, _⟩ | ⟨c0, K0, e0, hK0, hup, hvp⟩ | ⟨c', m', k', hk', hs', _⟩
  · exfalso; exact hdu_ne (isConstOn_deriv_zero hI hc x₀ hx₀)
  · exfalso; exact hdu_ne (isConstOn_deriv_zero hI ⟨_, hc⟩ x₀ hx₀)
  · -- T1: u is pole -c0 + 1/(k0 x + l0), v is const c0
    left
    have hup' : ∀ x ∈ I, x - (-l0 / k0) ≠ 0 ∧ u x = -c0 + (1 / k0) / (x - (-l0 / k0)) := fun x hx => by
      have ⟨hne, hux⟩ := hup x hx
      have hxne : x - (-l0 / k0) ≠ 0 := by
        have heq : k0 * (x - (-l0 / k0)) = k0 * x + l0 := by field_simp; ring
        intro h0; rw [h0, mul_zero] at heq; exact hne heq.symm
      exact ⟨hxne, by rw [hux, add_right_inj, div_eq_div_iff hne hxne]; field_simp; ring⟩
    obtain ⟨hc_eq, _, _⟩ := isPoleOn_unique hI ⟨x₀, hx₀⟩ hK (one_div_ne_zero hk0) hp hup'
    intro y hy; rw [hvc y hy, hc_eq, neg_neg]
  · exfalso
    obtain ⟨_, _, _, hd2⟩ := isAffineOn_derivs hI ⟨m0, n0, hm0, haff⟩
    exact hddu_ne (hd2 x₀ hx₀)
  · -- T3: u(x) = c0 + K0/(x - e0), v(y) = -c0 + K0/(y + e0)
    right
    obtain ⟨hc_eq, _, _⟩ := isPoleOn_unique hI ⟨x₀, hx₀⟩ hK hK0 hp hup
    refine ⟨-c0, K0, -e0, hK0, by linarith, fun y hy => ?_⟩
    have ⟨hne, hv⟩ := hvp y hy
    exact ⟨by simpa [sub_neg_eq_add] using hne, by simpa [sub_neg_eq_add] using hv⟩
  · exfalso
    have := (isSqrtOn_derivs hI hu ⟨c', m', k', hk', hs'⟩ x₀ hx₀).2.2
    linarith

/-- Step 4 main lemma: if all three `C^5` functions `u₀, u₁, u₂` on nonempty open boxes
    `I₀, I₁, I₂` are strictly positive, satisfy the three pair classifications, and obey
    the first-order condition (F), then ALL three `u_i` are constant on `I_i`. -/
lemma step4_all_const {α lam p : ℝ} {u₀ u₁ u₂ f₀ f₁ f₂ : ℝ → ℝ} {I₀ I₁ I₂ : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hI₀ne : I₀.Nonempty) (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    (hu₀ : ContDiffOn ℝ 5 u₀ I₀) (hu₁ : ContDiffOn ℝ 5 u₁ I₁) (hu₂ : ContDiffOn ℝ 5 u₂ I₂)
    (hf₀ : ContDiffOn ℝ 1 f₀ I₀) (hf₁ : ContDiffOn ℝ 1 f₁ I₁) (hf₂ : ContDiffOn ℝ 1 f₂ I₂)
    (hu₀_pos : ∀ x ∈ I₀, 0 < u₀ x) (hu₁_pos : ∀ x ∈ I₁, 0 < u₁ x) (hu₂_pos : ∀ x ∈ I₂, 0 < u₂ x)
    (hF₀ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₀ / (u₁ y₁ + u₂ y₂) = (3 * α - 1) / 2 * f₀ y₀ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₀)
    (hF₁ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₁ / (u₀ y₀ + u₂ y₂) = (3 * α - 1) / 2 * f₁ y₁ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₁)
    (hF₂ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₂ / (u₀ y₀ + u₁ y₁) = (3 * α - 1) / 2 * f₂ y₂ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₂)
    (hp01 : PairClass u₀ u₁ I₀ I₁)
    (hp02 : PairClass u₀ u₂ I₀ I₂)
    (hp12 : PairClass u₁ u₂ I₁ I₂)
    (hy0_sum : ∃ a b c, a ∈ I₀ ∧ b ∈ I₁ ∧ c ∈ I₂ ∧ a + b + c = 0) :
    IsConstOn u₀ I₀ ∧ IsConstOn u₁ I₁ ∧ IsConstOn u₂ I₂ := by
  -- Helper: from PairClass, a function is one of const, affine, pole, or sqrt
  have htype : ∀ {u v : ℝ → ℝ} {I J : Set ℝ}, PairClass u v I J →
      IsConstOn u I ∨ IsAffineOn u I ∨ IsPoleOn u I ∨ IsSqrtOn u I := by
    intro u v I J h
    rcases h with ⟨hc, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hk, _, hp⟩ |
      ⟨m, n, _, hm, ha, _⟩ | ⟨c, K, e, hK, hp, _⟩ | ⟨c, m, k, hk, hs, _⟩
    · exact Or.inl hc
    · exact Or.inl ⟨_, hc⟩
    · exact Or.inr (Or.inr (Or.inl (isPoleOn_of_inv_affine hk hp)))
    · exact Or.inr (Or.inl ⟨m, n, hm, ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, K, e, hK, hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c, m, k, hk, hs⟩))
  -- Case 1: no function can be IsSqrtOn
  have no_sqrt : ∀ {ua ub uc : ℝ → ℝ} {Ia Ib Ic : Set ℝ},
      IsOpen Ia → IsOpen Ib → IsOpen Ic → Ia.Nonempty → Ib.Nonempty → Ic.Nonempty →
      ContDiffOn ℝ 5 ua Ia → ContDiffOn ℝ 5 ub Ib → ContDiffOn ℝ 5 uc Ic →
      PairClass ua ub Ia Ib → PairClass ua uc Ia Ic → PairClass ub uc Ib Ic →
      ¬IsSqrtOn ua Ia := by
    intro ua ub uc Ia Ib Ic hIa hIb hIc hIa_ne hIb_ne hIc_ne hua hub huc h12 h13 h23 ⟨c, m, k, hk, hs⟩
    have hb := pairClass_of_isSqrtOn hIa hIa_ne hua h12 hk hs
    have hc := pairClass_of_isSqrtOn hIa hIa_ne hua h13 hk hs
    have hb' : ∀ y ∈ Ib, 0 < m + 2 * (-k) * y ∧ (ub y - (-c)) ^ 2 = (m + 2 * (-k) * y) / (-k) ^ 2 :=
      fun y hy => ⟨by linarith [(hb y hy).1], by
        rw [show ub y - -c = ub y + c by ring, neg_sq, show m + 2 * -k * y = m - 2 * k * y by ring]
        exact (hb y hy).2⟩
    have hc2 := pairClass_of_isSqrtOn hIb hIb_ne hub h23 (neg_ne_zero.mpr hk) hb'
    have hc1' : ∀ z ∈ Ic, 0 < m + 2 * (-k) * z ∧ (uc z - (-c)) ^ 2 = (m + 2 * (-k) * z) / (-k) ^ 2 :=
      fun z hz => ⟨by linarith [(hc z hz).1], by
        rw [show uc z - -c = uc z + c by ring, neg_sq, show m + 2 * -k * z = m - 2 * k * z by ring]
        exact (hc z hz).2⟩
    have hc2' : ∀ z ∈ Ic, 0 < m + 2 * k * z ∧ (uc z - c) ^ 2 = (m + 2 * k * z) / k ^ 2 :=
      fun z hz => ⟨by linarith [(hc2 z hz).1], by
        rw [show m + 2 * k * z = m - 2 * -k * z by ring,
          show uc z - c = uc z + -c by ring,
          show k ^ 2 = (-k) ^ 2 by ring]
        exact (hc2 z hz).2⟩
    obtain ⟨_, hk_eq⟩ := isSqrtOn_unique hIc hIc_ne huc (neg_ne_zero.mpr hk) hk hc1' hc2'
    exact hk (by linarith)
  -- Case 2 & 3: no two functions can both be IsPoleOn
  have no_two_poles : ∀ {ua ub uc : ℝ → ℝ} {Ia Ib Ic : Set ℝ},
      IsOpen Ia → IsOpen Ib → IsOpen Ic → Ia.Nonempty → Ib.Nonempty → Ic.Nonempty →
      ContDiffOn ℝ 5 ua Ia → ContDiffOn ℝ 5 ub Ib →
      (∀ x ∈ Ia, 0 < ua x) → (∀ y ∈ Ib, 0 < ub y) → (∀ z ∈ Ic, 0 < uc z) →
      PairClass ua ub Ia Ib → PairClass ua uc Ia Ic → PairClass ub uc Ib Ic →
      (∃ a b c, a ∈ Ia ∧ b ∈ Ib ∧ c ∈ Ic ∧ a + b + c = 0) →
      ¬(IsPoleOn ua Ia ∧ IsPoleOn ub Ib) := by
    intro ua ub uc Ia Ib Ic hIa hIb hIc hIane hIbne hIcne hua hub hpa hpb hpc h12 h13 h23 hsum
      ⟨⟨c₁, K₁, e₁, hK₁, hp₁⟩, ⟨c₂, K₂, e₂, hK₂, hp₂⟩⟩
    obtain ⟨a₀, ha₀⟩ := hIane; obtain ⟨b₀, hb₀⟩ := hIbne; obtain ⟨c₀, hc₀⟩ := hIcne
    rcases pairClass_of_isPoleOn hIa ⟨a₀, ha₀⟩ hua h12 hK₁ hp₁ with hconst_b | ⟨c₂', K₂', e₂', hK₂', hc₂', hp₂'⟩
    · have hne := (isPoleOn_derivs hIb ⟨c₂, K₂, e₂, hK₂, hp₂⟩ b₀ hb₀).1
      exact hne (isConstOn_deriv_zero hIb ⟨-c₁, hconst_b⟩ b₀ hb₀)
    · obtain ⟨hc2_eq, _, _⟩ := isPoleOn_unique hIb ⟨b₀, hb₀⟩ hK₂ hK₂' hp₂ hp₂'
      have hc2_neg : c₂ = -c₁ := hc2_eq.trans hc₂'
      rcases pairClass_of_isPoleOn hIa ⟨a₀, ha₀⟩ hua h13 hK₁ hp₁ with hconst_c | ⟨c₃, K₃, e₃, hK₃, hc₃, hp₃⟩
      · rcases pairClass_of_isPoleOn hIb ⟨b₀, hb₀⟩ hub h23 hK₂ hp₂ with hconst_c2 | ⟨c₃', K₃', e₃', hK₃', _, hp₃'⟩
        · have hc1_zero : c₁ = 0 := by linarith [hconst_c c₀ hc₀, hconst_c2 c₀ hc₀]
          have := hpc c₀ hc₀; rw [hconst_c c₀ hc₀, hc1_zero, neg_zero] at this; linarith
        · have hne := (isPoleOn_derivs hIc ⟨c₃', K₃', e₃', hK₃', hp₃'⟩ c₀ hc₀).1
          exact hne (isConstOn_deriv_zero hIc ⟨-c₁, hconst_c⟩ c₀ hc₀)
      · rcases pairClass_of_isPoleOn hIb ⟨b₀, hb₀⟩ hub h23 hK₂ hp₂ with hconst_c2 | ⟨c₃', K₃', e₃', hK₃', hc₃', hp₃'⟩
        · have hne := (isPoleOn_derivs hIc ⟨c₃, K₃, e₃, hK₃, hp₃⟩ c₀ hc₀).1
          exact hne (isConstOn_deriv_zero hIc ⟨-c₂, hconst_c2⟩ c₀ hc₀)
        · obtain ⟨hc3_eq, _, _⟩ := isPoleOn_unique hIc ⟨c₀, hc₀⟩ hK₃ hK₃' hp₃ hp₃'
          have hc1_zero : c₁ = 0 := by linarith
          have hc2_zero : c₂ = 0 := by linarith
          have hc3_zero : c₃ = 0 := by linarith
          have he_K : ∀ {ux uy : ℝ → ℝ} {Ix Iy : Set ℝ} {cx Kx ex cy Ky ey : ℝ},
              IsOpen Ix → IsOpen Iy → Ix.Nonempty → Iy.Nonempty → ContDiffOn ℝ 5 ux Ix →
              Kx ≠ 0 → Ky ≠ 0 →
              (∀ x ∈ Ix, x - ex ≠ 0 ∧ ux x = cx + Kx / (x - ex)) →
              (∀ y ∈ Iy, y - ey ≠ 0 ∧ uy y = cy + Ky / (y - ey)) →
              PairClass ux uy Ix Iy → Ky = Kx ∧ ey = -ex := by
            intro ux uy Ix Iy cx Kx ex cy Ky ey hIx hIy hIxne hIyne hux hKx hKy hpx hpy hxy
            obtain ⟨ix₀, hix₀⟩ := hIxne; obtain ⟨iy₀, hiy₀⟩ := hIyne
            rcases hxy with ⟨hc, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨c0, _, _, _, hvc, _⟩ |
              ⟨m, n, _, hm, ha, _⟩ | ⟨c', K', e', hK', hpx', hpy'⟩ | ⟨c', m, k, hk, hs, _⟩
            · exfalso; exact (isPoleOn_derivs hIx ⟨cx, Kx, ex, hKx, hpx⟩ ix₀ hix₀).1 (isConstOn_deriv_zero hIx hc ix₀ hix₀)
            · exfalso; exact (isPoleOn_derivs hIx ⟨cx, Kx, ex, hKx, hpx⟩ ix₀ hix₀).1 (isConstOn_deriv_zero hIx ⟨_, hc⟩ ix₀ hix₀)
            · exfalso
              have hne : deriv uy iy₀ ≠ 0 := (isPoleOn_derivs hIy ⟨cy, Ky, ey, hKy, hpy⟩ iy₀ hiy₀).1
              exact hne (isConstOn_deriv_zero hIy ⟨c0, hvc⟩ iy₀ hiy₀)
            · exfalso; exact (isPoleOn_derivs hIx ⟨cx, Kx, ex, hKx, hpx⟩ ix₀ hix₀).2.1 ((isAffineOn_derivs hIx ⟨m, n, hm, ha⟩).choose_spec.2.2 ix₀ hix₀)
            · obtain ⟨_, hK1, he1⟩ := isPoleOn_unique hIx ⟨ix₀, hix₀⟩ hKx hK' hpx hpx'
              have hpy'' : ∀ y ∈ Iy, y - (-e') ≠ 0 ∧ uy y = -c' + K' / (y - (-e')) :=
                fun y hy => by have ⟨hn, hv⟩ := hpy' y hy; exact ⟨by simpa [sub_neg_eq_add] using hn, by simpa [sub_neg_eq_add] using hv⟩
              obtain ⟨_, hK2, he2⟩ := isPoleOn_unique hIy ⟨iy₀, hiy₀⟩ hKy hK' hpy hpy''
              exact ⟨hK2.trans hK1.symm, by linarith⟩
            · exfalso
              have := (isPoleOn_derivs hIx ⟨cx, Kx, ex, hKx, hpx⟩ ix₀ hix₀).2.2
              have := (isSqrtOn_derivs hIx hux ⟨c', m, k, hk, hs⟩ ix₀ hix₀).2.2
              linarith
          obtain ⟨hK12, he12⟩ := he_K hIa hIb ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ hua hK₁ hK₂ hp₁ hp₂ h12
          obtain ⟨hK13, he13⟩ := he_K hIa hIc ⟨a₀, ha₀⟩ ⟨c₀, hc₀⟩ hua hK₁ hK₃ hp₁ hp₃ h13
          obtain ⟨_, he23⟩ := he_K hIb hIc ⟨b₀, hb₀⟩ ⟨c₀, hc₀⟩ hub hK₂ hK₃ hp₂ hp₃ h23
          have he1_zero : e₁ = 0 := by linarith
          have he2_zero : e₂ = 0 := by linarith
          have he3_zero : e₃ = 0 := by linarith
          obtain ⟨a, b, c, ha, hb, hc, hsum0⟩ := hsum
          have hua_eq : ua a = K₁ / a := by have := (hp₁ a ha).2; rw [hc1_zero, he1_zero, zero_add, sub_zero] at this; exact this
          have hub_eq : ub b = K₁ / b := by have := (hp₂ b hb).2; rw [hc2_zero, he2_zero, hK12, zero_add, sub_zero] at this; exact this
          have huc_eq : uc c = K₁ / c := by have := (hp₃ c hc).2; rw [hc3_zero, he3_zero, hK13, zero_add, sub_zero] at this; exact this
          have hpa' : 0 < K₁ / a := hua_eq ▸ hpa a ha
          have hpb' : 0 < K₁ / b := hub_eq ▸ hpb b hb
          have hpc' : 0 < K₁ / c := huc_eq ▸ hpc c hc
          rcases lt_or_gt_of_ne hK₁ with hKn | hKp
          · have ha' : a < 0 := by by_contra h; push Not at h; linarith [div_nonpos_of_nonpos_of_nonneg hKn.le h]
            have hb' : b < 0 := by by_contra h; push Not at h; linarith [div_nonpos_of_nonpos_of_nonneg hKn.le h]
            have hc' : c < 0 := by by_contra h; push Not at h; linarith [div_nonpos_of_nonpos_of_nonneg hKn.le h]
            linarith
          · have ha' : 0 < a := by by_contra h; push Not at h; linarith [div_nonpos_of_nonneg_of_nonpos hKp.le h]
            have hb' : 0 < b := by by_contra h; push Not at h; linarith [div_nonpos_of_nonneg_of_nonpos hKp.le h]
            have hc' : 0 < c := by by_contra h; push Not at h; linarith [div_nonpos_of_nonneg_of_nonpos hKp.le h]
            linarith
  -- Case 4: no single pole (with the other two constant)
  have no_one_pole : ∀ {ua ub uc fa fb fc : ℝ → ℝ} {Ia Ib Ic : Set ℝ},
      IsOpen Ia → IsOpen Ib → IsOpen Ic → Ia.Nonempty → Ib.Nonempty → Ic.Nonempty →
      ContDiffOn ℝ 5 ua Ia →
      (∀ x ∈ Ia, 0 < ua x) → (∀ y ∈ Ib, 0 < ub y) → (∀ z ∈ Ic, 0 < uc z) →
      PairClass ua ub Ia Ib → PairClass ua uc Ia Ic →
      (∀ y₀ y₁ y₂, y₀ ∈ Ia → y₁ ∈ Ib → y₂ ∈ Ic → y₀ + y₁ + y₂ = 0 →
        y₀ / (ub y₁ + uc y₂) = (3 * α - 1) / 2 * fa y₀ + (1 - α) / 2 * (fa y₀ + fb y₁ + fc y₂) - p - lam * y₀) →
      (∀ y₀ y₁ y₂, y₀ ∈ Ia → y₁ ∈ Ib → y₂ ∈ Ic → y₀ + y₁ + y₂ = 0 →
        y₁ / (ua y₀ + uc y₂) = (3 * α - 1) / 2 * fb y₁ + (1 - α) / 2 * (fa y₀ + fb y₁ + fc y₂) - p - lam * y₁) →
      (∃ a b c, a ∈ Ia ∧ b ∈ Ib ∧ c ∈ Ic ∧ a + b + c = 0) →
      ¬(IsPoleOn ua Ia ∧ IsConstOn ub Ib ∧ IsConstOn uc Ic) := by
    intro ua ub uc fa fb fc Ia Ib Ic hIa hIb hIc hIane hIbne hIcne hua _ hpb hpc h12 h13
      hFa hFb ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum0⟩ ⟨⟨c, K, e, hK, hpa⟩, ⟨cb, hcb⟩, ⟨cc, hcc⟩⟩
    -- From T1 on (a,b) and (a,c): cb = -c and cc = -c, so ub = uc = -c > 0
    have hcb_eq : cb = -c := by
      rcases pairClass_of_isPoleOn hIa ⟨a₀, ha₀⟩ hua h12 hK hpa with h | ⟨c', K', e', hK', _, hp'⟩
      · linarith [h b₀ hb₀, hcb b₀ hb₀]
      · exfalso; exact (isPoleOn_derivs hIb ⟨c', K', e', hK', hp'⟩ b₀ hb₀).1
          (isConstOn_deriv_zero hIb ⟨cb, hcb⟩ b₀ hb₀)
    have hcc_eq : cc = -c := by
      rcases pairClass_of_isPoleOn hIa ⟨a₀, ha₀⟩ hua h13 hK hpa with h | ⟨c', K', e', hK', _, hp'⟩
      · linarith [h c₀ hc₀, hcc c₀ hc₀]
      · exfalso; exact (isPoleOn_derivs hIc ⟨c', K', e', hK', hp'⟩ c₀ hc₀).1
          (isConstOn_deriv_zero hIc ⟨cc, hcc⟩ c₀ hc₀)
    -- Alternating sum of (Fa - Fb) cancels the separable RHS completely!
    obtain ⟨ra, hra, hba⟩ := Metric.isOpen_iff.mp hIa a₀ ha₀
    obtain ⟨rb, hrb, hbb⟩ := Metric.isOpen_iff.mp hIb b₀ hb₀
    obtain ⟨rc, hrc, hbc⟩ := Metric.isOpen_iff.mp hIc c₀ hc₀
    set δ := min (ra / 2) (min (rb / 2) (rc / 4))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδa : δ ≤ ra / 2 := min_le_left _ _
    have hδb : δ ≤ rb / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδc : δ ≤ rc / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have ha1 : a₀ + δ ∈ Ia := hba (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith)
    have hb1 : b₀ + δ ∈ Ib := hbb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith)
    have hc_01 : -(a₀ + (b₀ + δ)) ∈ Ic := hbc (by
      rw [Metric.mem_ball, Real.dist_eq, show -(a₀ + (b₀ + δ)) - c₀ = -δ by linarith, abs_neg, abs_of_pos hδ]
      linarith)
    have hc_10 : -((a₀ + δ) + b₀) ∈ Ic := hbc (by
      rw [Metric.mem_ball, Real.dist_eq, show -((a₀ + δ) + b₀) - c₀ = -δ by linarith, abs_neg, abs_of_pos hδ]
      linarith)
    have hc_11 : -((a₀ + δ) + (b₀ + δ)) ∈ Ic := hbc (by
      rw [Metric.mem_ball, Real.dist_eq, show -((a₀ + δ) + (b₀ + δ)) - c₀ = -(2 * δ) by linarith, abs_neg, abs_of_pos (by linarith)]
      linarith)
    have hdiff_eq : ∀ a b, a ∈ Ia → b ∈ Ib → -(a + b) ∈ Ic →
        a / (-2 * c) - b / (K / (a - e)) =
          (3 * α - 1) / 2 * (fa a - fb b) - lam * (a - b) := by
      intro a b ha hb hc
      have h1 := hFa a b (-(a + b)) ha hb hc (by ring)
      have h2 := hFb a b (-(a + b)) ha hb hc (by ring)
      have hub_val : ub b + uc (-(a + b)) = -2 * c := by rw [hcb b hb, hcc _ hc, hcb_eq, hcc_eq]; ring
      have hua_val : ua a + uc (-(a + b)) = K / (a - e) := by rw [(hpa a ha).2, hcc _ hc, hcc_eq]; ring
      rw [hub_val] at h1; rw [hua_val] at h2
      linarith
    have e00 := hdiff_eq a₀ b₀ ha₀ hb₀ (by rwa [show -(a₀ + b₀) = c₀ by linarith])
    have e01 := hdiff_eq a₀ (b₀ + δ) ha₀ hb1 hc_01
    have e10 := hdiff_eq (a₀ + δ) b₀ ha1 hb₀ hc_10
    have e11 := hdiff_eq (a₀ + δ) (b₀ + δ) ha1 hb1 hc_11
    have halt : (b₀ + δ - b₀) * (1 / (K / (a₀ + δ - e)) - 1 / (K / (a₀ - e))) = 0 := by
      have hcomb : (a₀ / (-2 * c) - b₀ / (K / (a₀ - e))) -
          (a₀ / (-2 * c) - (b₀ + δ) / (K / (a₀ - e))) -
          ((a₀ + δ) / (-2 * c) - b₀ / (K / (a₀ + δ - e))) +
          ((a₀ + δ) / (-2 * c) - (b₀ + δ) / (K / (a₀ + δ - e))) = 0 := by
        linear_combination e00 - e01 - e10 + e11
      linear_combination -hcomb
    have h0 := (mul_eq_zero.mp halt).resolve_left (by linarith)
    have h1 : (a₀ + δ - e) / K - (a₀ - e) / K = 0 := by
      simpa [div_eq_mul_inv, one_div] using h0
    have h2 : δ / K = 0 := by
      have : (a₀ + δ - e) / K - (a₀ - e) / K = δ / K := by ring
      linarith
    exact div_ne_zero (ne_of_gt hδ) hK h2
  -- Helper: given a function that is affine on Ia with slope m ≠ 0, all three are affine with slope m
  have pairClass_of_isAffineOn : ∀ {u v : ℝ → ℝ} {I J : Set ℝ},
      IsOpen I → I.Nonempty → ContDiffOn ℝ 5 u I →
      PairClass u v I J → ∀ {m n}, m ≠ 0 → (∀ x ∈ I, u x = m * x + n) →
      ∃ n', ∀ y ∈ J, v y = m * y + n' := by
    intro u v I J hI hIne hu hpc m n hm ha
    obtain ⟨x₀, hx₀⟩ := hIne
    obtain ⟨m1, hm1, hd1, hd2⟩ := isAffineOn_derivs hI ⟨m, n, hm, ha⟩
    have hm1_eq : m1 = m := by
      have h1 := hd1 x₀ hx₀
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx₀) ha)] at h1
      have hdm : deriv (fun x => m * x + n) x₀ = m :=
        ((((hasDerivAt_id x₀).const_mul m).fun_add (hasDerivAt_const x₀ n)).congr_deriv (by ring)).deriv
      linarith [h1, hdm]
    rcases hpc with ⟨hc, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hk, _, hp⟩ |
      ⟨m', n', n'', hm', ha', hb'⟩ | ⟨c, K, e, hK, hp, _⟩ | ⟨c, m', k, hk, hs, _⟩
    · exfalso; exact hm1 (by rw [← hd1 x₀ hx₀, isConstOn_deriv_zero hI hc x₀ hx₀])
    · exfalso; exact hm1 (by rw [← hd1 x₀ hx₀, isConstOn_deriv_zero hI ⟨_, hc⟩ x₀ hx₀])
    · exfalso; exact (isPoleOn_derivs hI (isPoleOn_of_inv_affine hk hp) x₀ hx₀).2.1 (hd2 x₀ hx₀)
    · have hm_eq : m' = m := by
        have h1 := hd1 x₀ hx₀
        rw [hm1_eq, Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx₀) ha')] at h1
        have hdm' : deriv (fun x => m' * x + n') x₀ = m' :=
          ((((hasDerivAt_id x₀).const_mul m').fun_add (hasDerivAt_const x₀ n')).congr_deriv (by ring)).deriv
        linarith [h1, hdm']
      rw [hm_eq] at hb'; exact ⟨n'', hb'⟩
    · exfalso; exact (isPoleOn_derivs hI ⟨c, K, e, hK, hp⟩ x₀ hx₀).2.1 (hd2 x₀ hx₀)
    · exfalso; exact (isSqrtOn_derivs hI hu ⟨c, m', k, hk, hs⟩ x₀ hx₀).2.1 (hd2 x₀ hx₀)
  -- Case 5: no function can be IsAffineOn
  have no_all_affine : ∀ {m n₀ n₁ n₂ : ℝ}, m ≠ 0 →
      (∀ x ∈ I₀, u₀ x = m * x + n₀) → (∀ y ∈ I₁, u₁ y = m * y + n₁) → (∀ z ∈ I₂, u₂ z = m * z + n₂) →
      False := by
    intro m n₀ n₁ n₂ hm ha₀ ha₁ ha₂
    obtain ⟨a₀, b₀, c₀, hma₀, hmb₀, hmc₀, hsum0⟩ := hy0_sum
    have hβ_pos : 0 < (1 - α) / 2 := by linarith
    have hβ_ne : (1 - α) / 2 ≠ 0 := ne_of_gt hβ_pos
    -- From F_k, alternating sum on (y_i, y_j) shows β (f_i' - f_j') = 0 on a neighborhood, so all f_k affine with slope g
    have hsep_aff : ∀ {fa fb fc : ℝ → ℝ} {Ia Ib Ic : Set ℝ} {na nb : ℝ} {a b c : ℝ},
        IsOpen Ia → IsOpen Ib → IsOpen Ic →
        ContDiffOn ℝ 1 fa Ia → ContDiffOn ℝ 1 fb Ib →
        a ∈ Ia → b ∈ Ib → c ∈ Ic → a + b + c = 0 →
        (∀ y₀ y₁ y₂, y₀ ∈ Ia → y₁ ∈ Ib → y₂ ∈ Ic → y₀ + y₁ + y₂ = 0 →
          y₂ / ((m * y₀ + na) + (m * y₁ + nb)) =
            (3 * α - 1) / 2 * fc y₂ + (1 - α) / 2 * (fa y₀ + fb y₁ + fc y₂) - p - lam * y₂) →
        deriv fa a = deriv fb b := by
      intro fa fb fc Ia Ib Ic na nb a b c hIa hIb hIc hfa hfb ha hb hc hsum hF
      have hfd_a := ((hfa.contDiffAt (hIa.mem_nhds ha)).differentiableAt (by norm_num)).hasDerivAt
      have hfd_b := ((hfb.contDiffAt (hIb.mem_nhds hb)).differentiableAt (by norm_num)).hasDerivAt
      have hconst_diag : ∀ᶠ t in 𝓝 (0 : ℝ), fa (a + t) + fb (b - t) = fa a + fb b := by
        have hm1 : ∀ᶠ t in 𝓝 (0 : ℝ), a + t ∈ Ia :=
          (continuousAt_const.add continuousAt_id).eventually (hIa.mem_nhds (by simpa using ha))
        have hm2 : ∀ᶠ t in 𝓝 (0 : ℝ), b - t ∈ Ib :=
          (continuousAt_const.sub continuousAt_id).eventually (hIb.mem_nhds (by simpa using hb))
        filter_upwards [hm1, hm2] with t ht1 ht2
        have h1 := hF (a + t) (b - t) c ht1 ht2 hc (by linarith)
        have h2 := hF a b c ha hb hc hsum
        have hlin : (m * (a + t) + na) + (m * (b - t) + nb) = (m * a + na) + (m * b + nb) := by ring
        rw [hlin] at h1
        have : (1 - α) / 2 * (fa (a + t) + fb (b - t) - (fa a + fb b)) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hβ_ne]
      have hd_t : HasDerivAt (fun t => fa (a + t) + fb (b - t)) (deriv fa a - deriv fb b) 0 := by
        have h1 : HasDerivAt (fun t => fa (a + t)) (deriv fa a) 0 := by
          have ha' : HasDerivAt fa (deriv fa a) (a + 0) := by rwa [add_zero]
          exact (ha'.comp 0 ((hasDerivAt_const 0 a).fun_add (hasDerivAt_id 0))).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => fb (b - t)) (-deriv fb b) 0 := by
          have hb' : HasDerivAt fb (deriv fb b) (b - 0) := by rwa [sub_zero]
          exact (hb'.comp 0 ((hasDerivAt_const 0 b).fun_sub (hasDerivAt_id 0))).congr_deriv (by ring)
        exact (h1.fun_add h2).congr_deriv (by ring)
      have h0 := (hd_t.congr_of_eventuallyEq (Filter.EventuallyEq.symm hconst_diag)).unique (hasDerivAt_const 0 _)
      linarith
    -- Pick a small open ball δ around (a₀, b₀, c₀)
    obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.mp hI₀ a₀ hma₀
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hI₁ b₀ hmb₀
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hI₂ c₀ hmc₀
    set δ := min r₀ (min r₁ (r₂ / 2))
    have hδ : 0 < δ := lt_min hr₀ (lt_min hr₁ (by linarith))
    have hJ₀ : Metric.ball a₀ δ ⊆ I₀ := Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hb₀
    have hJ₁ : Metric.ball b₀ δ ⊆ I₁ := Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) hb₁
    have hJ₂ : Metric.ball c₀ δ ⊆ I₂ := Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))) hb₂
    have h24 : δ / 4 ≤ δ / 2 := by linarith
    have h21 : δ / 2 ≤ δ := by linarith
    have hd01 : ∀ x ∈ Metric.ball a₀ (δ / 2), ∀ y ∈ Metric.ball b₀ (δ / 2),
        deriv f₀ x = deriv f₁ y := fun x hx y hy =>
      hsep_aff (fc := f₂) (na := n₀) (nb := n₁) hI₀ hI₁ hI₂ hf₀ hf₁
        (hJ₀ (Metric.ball_subset_ball h21 hx)) (hJ₁ (Metric.ball_subset_ball h21 hy))
        (hJ₂ (by
          rw [Metric.mem_ball, Real.dist_eq, show -(x + y) - c₀ = -((x - a₀) + (y - b₀)) by linarith, abs_neg]
          have h1 : |x - a₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : |y - b₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          linarith [abs_add_le (x - a₀) (y - b₀)]))
        (by ring)
        (fun y₀ y₁ y₂ hy₀ hy₁ hy₂ hsum => by
          have := hF₂ y₀ y₁ y₂ hy₀ hy₁ hy₂ hsum
          rw [ha₀ y₀ hy₀, ha₁ y₁ hy₁] at this; exact this)
    have hd02 : ∀ x ∈ Metric.ball a₀ (δ / 2), ∀ z ∈ Metric.ball c₀ (δ / 2),
        deriv f₀ x = deriv f₂ z := fun x hx z hz =>
      hsep_aff (fc := f₁) (na := n₀) (nb := n₂) hI₀ hI₂ hI₁ hf₀ hf₂
        (hJ₀ (Metric.ball_subset_ball h21 hx)) (hJ₂ (Metric.ball_subset_ball h21 hz))
        (hJ₁ (by
          rw [Metric.mem_ball, Real.dist_eq, show -(x + z) - b₀ = -((x - a₀) + (z - c₀)) by linarith, abs_neg]
          have h1 : |x - a₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : |z - c₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
          linarith [abs_add_le (x - a₀) (z - c₀)]))
        (by ring)
        (fun y₀ y₂ y₁ hy₀ hy₂ hy₁ hsum => by
          have := hF₁ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith)
          rw [ha₀ y₀ hy₀, ha₂ y₂ hy₂] at this; linarith)
    obtain ⟨g, hg0, hg1⟩ := eq_const_of_sep_eq ⟨a₀, Metric.mem_ball_self (by linarith)⟩
      ⟨b₀, Metric.mem_ball_self (by linarith)⟩ hd01
    have hg2 : ∀ z ∈ Metric.ball c₀ (δ / 2), deriv f₂ z = g := fun z hz => by
      rw [← hd02 a₀ (Metric.mem_ball_self (by linarith)) z hz, hg0 a₀ (Metric.mem_ball_self (by linarith))]
    obtain ⟨h0, hh0⟩ := eq_affine_of_deriv_eq_const (convex_ball a₀ (δ / 2))
      ⟨a₀, Metric.mem_ball_self (by linarith)⟩ fun x hx => by
        have := ((hf₀.contDiffAt (hI₀.mem_nhds (hJ₀ (Metric.ball_subset_ball h21 hx)))).differentiableAt (by norm_num)).hasDerivAt
        rwa [hg0 x hx] at this
    obtain ⟨h1, hh1⟩ := eq_affine_of_deriv_eq_const (convex_ball b₀ (δ / 2))
      ⟨b₀, Metric.mem_ball_self (by linarith)⟩ fun y hy => by
        have := ((hf₁.contDiffAt (hI₁.mem_nhds (hJ₁ (Metric.ball_subset_ball h21 hy)))).differentiableAt (by norm_num)).hasDerivAt
        rwa [hg1 y hy] at this
    obtain ⟨h2, hh2⟩ := eq_affine_of_deriv_eq_const (convex_ball c₀ (δ / 2))
      ⟨c₀, Metric.mem_ball_self (by linarith)⟩ fun z hz => by
        have := ((hf₂.contDiffAt (hI₂.mem_nhds (hJ₂ (Metric.ball_subset_ball h21 hz)))).differentiableAt (by norm_num)).hasDerivAt
        rwa [hg2 z hz] at this
    -- On a small ball, z / (n_i + n_j - m z) is affine in z, forcing n_i + n_j = 0
    have hsum_zero : ∀ {na nb hc c : ℝ},
        (∀ z ∈ Metric.ball c (δ / 4), na + nb - m * z ≠ 0) →
        (∀ z ∈ Metric.ball c (δ / 4),
          z / (na + nb - m * z) = ((3 * α - 1) / 2 * g - lam) * z +
            ((3 * α - 1) / 2 * hc + (1 - α) / 2 * (h0 + h1 + h2) - p)) →
        na + nb = 0 := by
      intro na nb hc c hden haff
      set A := (3 * α - 1) / 2 * g - lam
      set B := (3 * α - 1) / 2 * hc + (1 - α) / 2 * (h0 + h1 + h2) - p
      have hpoly : ∀ z ∈ Metric.ball c (δ / 4),
          (-A * m) * z ^ 2 + (A * (na + nb) - B * m - 1) * z + (B * (na + nb)) = 0 := fun z hz => by
        have h := haff z hz
        rw [div_eq_iff (hden z hz)] at h; linarith
      obtain ⟨hA_m, hB_m, hB_C⟩ := poly2_eq_zero_of_open Metric.isOpen_ball
        ⟨c, Metric.mem_ball_self (by linarith)⟩ hpoly
      have hA0 : A = 0 := by
        have := (mul_eq_zero.mp hA_m).resolve_right hm; linarith
      have hB_ne : B ≠ 0 := by
        intro h0; rw [hA0, h0] at hB_m; norm_num at hB_m
      exact (mul_eq_zero.mp hB_C).resolve_left hB_ne
    have hball_pt : True := trivial
    have hn01 : n₀ + n₁ = 0 := hsum_zero (c := c₀) (hc := h2)
      (fun z hz => by
        have hx : a₀ - (z - c₀) ∈ Metric.ball a₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show a₀ - (z - c₀) - a₀ = -(z - c₀) by ring, abs_neg]
          have : |z - c₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
          linarith
        have hpos := add_pos (hu₀_pos _ (hJ₀ (Metric.ball_subset_ball h21 hx))) (hu₁_pos _ hmb₀)
        rw [ha₀ _ (hJ₀ (Metric.ball_subset_ball h21 hx)), ha₁ _ hmb₀] at hpos
        have hden_eq : (m * (a₀ - (z - c₀)) + n₀) + (m * b₀ + n₁) = n₀ + n₁ - m * z := by
          linear_combination m * hsum0
        rw [hden_eq] at hpos; linarith)
      (fun z hz => by
        have hx : a₀ - (z - c₀) ∈ Metric.ball a₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show a₀ - (z - c₀) - a₀ = -(z - c₀) by ring, abs_neg]
          have : |z - c₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
          linarith
        have hz' : z ∈ Metric.ball c₀ (δ / 2) := Metric.ball_subset_ball h24 hz
        have h := hF₂ (a₀ - (z - c₀)) b₀ z (hJ₀ (Metric.ball_subset_ball h21 hx)) hmb₀
          (hJ₂ (Metric.ball_subset_ball h21 hz')) (by linarith)
        rw [ha₀ _ (hJ₀ (Metric.ball_subset_ball h21 hx)), ha₁ _ hmb₀,
          hh0 _ hx, hh1 b₀ (Metric.mem_ball_self (by linarith)), hh2 z hz'] at h
        have hden_eq : (m * (a₀ - (z - c₀)) + n₀) + (m * b₀ + n₁) = n₀ + n₁ - m * z := by
          linear_combination m * hsum0
        rw [hden_eq] at h
        linear_combination h + (1 - α) / 2 * g * hsum0)
    have hn02 : n₀ + n₂ = 0 := hsum_zero (c := b₀) (hc := h1)
      (fun y hy => by
        have hx : a₀ - (y - b₀) ∈ Metric.ball a₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show a₀ - (y - b₀) - a₀ = -(y - b₀) by ring, abs_neg]
          have : |y - b₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          linarith
        have hpos := add_pos (hu₀_pos _ (hJ₀ (Metric.ball_subset_ball h21 hx))) (hu₂_pos _ hmc₀)
        rw [ha₀ _ (hJ₀ (Metric.ball_subset_ball h21 hx)), ha₂ _ hmc₀] at hpos
        have hden_eq : (m * (a₀ - (y - b₀)) + n₀) + (m * c₀ + n₂) = n₀ + n₂ - m * y := by
          linear_combination m * hsum0
        rw [hden_eq] at hpos; linarith)
      (fun y hy => by
        have hx : a₀ - (y - b₀) ∈ Metric.ball a₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show a₀ - (y - b₀) - a₀ = -(y - b₀) by ring, abs_neg]
          have : |y - b₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          linarith
        have hy' : y ∈ Metric.ball b₀ (δ / 2) := Metric.ball_subset_ball h24 hy
        have h := hF₁ (a₀ - (y - b₀)) y c₀ (hJ₀ (Metric.ball_subset_ball h21 hx))
          (hJ₁ (Metric.ball_subset_ball h21 hy')) hmc₀ (by linarith)
        rw [ha₀ _ (hJ₀ (Metric.ball_subset_ball h21 hx)), ha₂ _ hmc₀,
          hh0 _ hx, hh1 y hy', hh2 c₀ (Metric.mem_ball_self (by linarith))] at h
        have hden_eq : (m * (a₀ - (y - b₀)) + n₀) + (m * c₀ + n₂) = n₀ + n₂ - m * y := by
          linear_combination m * hsum0
        rw [hden_eq] at h
        linear_combination h + (1 - α) / 2 * g * hsum0)
    have hn12 : n₁ + n₂ = 0 := hsum_zero (c := a₀) (hc := h0)
      (fun x hx => by
        have hy : b₀ - (x - a₀) ∈ Metric.ball b₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show b₀ - (x - a₀) - b₀ = -(x - a₀) by ring, abs_neg]
          have : |x - a₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          linarith
        have hpos := add_pos (hu₁_pos _ (hJ₁ (Metric.ball_subset_ball h21 hy))) (hu₂_pos _ hmc₀)
        rw [ha₁ _ (hJ₁ (Metric.ball_subset_ball h21 hy)), ha₂ _ hmc₀] at hpos
        have hden_eq : (m * (b₀ - (x - a₀)) + n₁) + (m * c₀ + n₂) = n₁ + n₂ - m * x := by
          linear_combination m * hsum0
        rw [hden_eq] at hpos; linarith)
      (fun x hx => by
        have hy : b₀ - (x - a₀) ∈ Metric.ball b₀ (δ / 2) := by
          rw [Metric.mem_ball, Real.dist_eq, show b₀ - (x - a₀) - b₀ = -(x - a₀) by ring, abs_neg]
          have : |x - a₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          linarith
        have hx' : x ∈ Metric.ball a₀ (δ / 2) := Metric.ball_subset_ball h24 hx
        have h := hF₀ x (b₀ - (x - a₀)) c₀ (hJ₀ (Metric.ball_subset_ball h21 hx'))
          (hJ₁ (Metric.ball_subset_ball h21 hy)) hmc₀ (by linarith)
        rw [ha₁ _ (hJ₁ (Metric.ball_subset_ball h21 hy)), ha₂ _ hmc₀,
          hh0 x hx', hh1 _ hy, hh2 c₀ (Metric.mem_ball_self (by linarith))] at h
        have hden_eq : (m * (b₀ - (x - a₀)) + n₁) + (m * c₀ + n₂) = n₁ + n₂ - m * x := by
          linear_combination m * hsum0
        rw [hden_eq] at h
        linear_combination h + (1 - α) / 2 * g * hsum0)
    have hn0 : n₀ = 0 := by linarith
    have hn1 : n₁ = 0 := by linarith
    have hn2 : n₂ = 0 := by linarith
    have hp0 : 0 < m * a₀ := by have := hu₀_pos a₀ hma₀; rw [ha₀ a₀ hma₀, hn0, add_zero] at this; exact this
    have hp1 : 0 < m * b₀ := by have := hu₁_pos b₀ hmb₀; rw [ha₁ b₀ hmb₀, hn1, add_zero] at this; exact this
    have hp2 : 0 < m * c₀ := by have := hu₂_pos c₀ hmc₀; rw [ha₂ c₀ hmc₀, hn2, add_zero] at this; exact this
    have hsum_m : m * (a₀ + b₀ + c₀) = 0 := by rw [hsum0, mul_zero]
    linarith
  -- Combine all cases: each u_i must be IsConstOn
  have hno_s0 := no_sqrt hI₀ hI₁ hI₂ hI₀ne hI₁ne hI₂ne hu₀ hu₁ hu₂ hp01 hp02 hp12
  have hno_s1 := no_sqrt hI₁ hI₀ hI₂ hI₁ne hI₀ne hI₂ne hu₁ hu₀ hu₂ (pairClass_symm hp01) hp12 hp02
  have hno_s2 := no_sqrt hI₂ hI₀ hI₁ hI₂ne hI₀ne hI₁ne hu₂ hu₀ hu₁ (pairClass_symm hp02) (pairClass_symm hp12) hp01
  have hno_a0 : ¬IsAffineOn u₀ I₀ := by
    rintro ⟨m, n₀, hm, ha₀⟩
    obtain ⟨n₁, ha₁⟩ := pairClass_of_isAffineOn hI₀ hI₀ne hu₀ hp01 hm ha₀
    obtain ⟨n₂, ha₂⟩ := pairClass_of_isAffineOn hI₀ hI₀ne hu₀ hp02 hm ha₀
    exact no_all_affine hm ha₀ ha₁ ha₂
  have hno_a1 : ¬IsAffineOn u₁ I₁ := by
    rintro ⟨m, n₁, hm, ha₁⟩
    obtain ⟨n₀, ha₀⟩ := pairClass_of_isAffineOn hI₁ hI₁ne hu₁ (pairClass_symm hp01) hm ha₁
    obtain ⟨n₂, ha₂⟩ := pairClass_of_isAffineOn hI₁ hI₁ne hu₁ hp12 hm ha₁
    exact no_all_affine hm ha₀ ha₁ ha₂
  have hno_a2 : ¬IsAffineOn u₂ I₂ := by
    rintro ⟨m, n₂, hm, ha₂⟩
    obtain ⟨n₀, ha₀⟩ := pairClass_of_isAffineOn hI₂ hI₂ne hu₂ (pairClass_symm hp02) hm ha₂
    obtain ⟨n₁, ha₁⟩ := pairClass_of_isAffineOn hI₂ hI₂ne hu₂ (pairClass_symm hp12) hm ha₂
    exact no_all_affine hm ha₀ ha₁ ha₂
  have ht0 : IsConstOn u₀ I₀ ∨ IsPoleOn u₀ I₀ := by
    rcases htype hp01 with h | h | h | h
    · exact Or.inl h
    · exact absurd h hno_a0
    · exact Or.inr h
    · exact absurd h hno_s0
  have ht1 : IsConstOn u₁ I₁ ∨ IsPoleOn u₁ I₁ := by
    rcases htype (pairClass_symm hp01) with h | h | h | h
    · exact Or.inl h
    · exact absurd h hno_a1
    · exact Or.inr h
    · exact absurd h hno_s1
  have ht2 : IsConstOn u₂ I₂ ∨ IsPoleOn u₂ I₂ := by
    rcases htype (pairClass_symm hp02) with h | h | h | h
    · exact Or.inl h
    · exact absurd h hno_a2
    · exact Or.inr h
    · exact absurd h hno_s2
  rcases ht0 with hc0 | hp0
  · rcases ht1 with hc1 | hp1
    · rcases ht2 with hc2 | hp2
      · exact ⟨hc0, hc1, hc2⟩
      · exfalso
        obtain ⟨a, b, c, ha, hb, hc, hsum⟩ := hy0_sum
        exact no_one_pole (fa := f₂) (fb := f₀) (fc := f₁)
          hI₂ hI₀ hI₁ hI₂ne hI₀ne hI₁ne hu₂ hu₂_pos hu₀_pos hu₁_pos
          (pairClass_symm hp02) (pairClass_symm hp12)
          (fun y₂ y₀ y₁ hy₂ hy₀ hy₁ hs => by
            have := hF₂ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith); linarith)
          (fun y₂ y₀ y₁ hy₂ hy₀ hy₁ hs => by
            have := hF₀ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith)
            rw [add_comm (u₁ y₁) (u₂ y₂)] at this; linarith)
          ⟨c, a, b, hc, ha, hb, by linarith⟩ ⟨hp2, hc0, hc1⟩
    · rcases ht2 with hc2 | hp2
      · exfalso
        obtain ⟨a, b, c, ha, hb, hc, hsum⟩ := hy0_sum
        exact no_one_pole (fa := f₁) (fb := f₀) (fc := f₂)
          hI₁ hI₀ hI₂ hI₁ne hI₀ne hI₂ne hu₁ hu₁_pos hu₀_pos hu₂_pos
          (pairClass_symm hp01) hp12
          (fun y₁ y₀ y₂ hy₁ hy₀ hy₂ hs => by
            have := hF₁ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith); linarith)
          (fun y₁ y₀ y₂ hy₁ hy₀ hy₂ hs => by
            have := hF₀ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith)
            linarith)
          ⟨b, a, c, hb, ha, hc, by linarith⟩ ⟨hp1, hc0, hc2⟩
      · exfalso
        exact no_two_poles hI₁ hI₂ hI₀ hI₁ne hI₂ne hI₀ne hu₁ hu₂ hu₁_pos hu₂_pos hu₀_pos
          hp12 (pairClass_symm hp01) (pairClass_symm hp02)
          (let ⟨a, b, c, ha, hb, hc, hsum⟩ := hy0_sum; ⟨b, c, a, hb, hc, ha, by linarith⟩)
          ⟨hp1, hp2⟩
  · rcases ht1 with hc1 | hp1
    · rcases ht2 with hc2 | hp2
      · exfalso
        exact no_one_pole (fa := f₀) (fb := f₁) (fc := f₂)
          hI₀ hI₁ hI₂ hI₀ne hI₁ne hI₂ne hu₀ hu₀_pos hu₁_pos hu₂_pos
          hp01 hp02 hF₀ hF₁ hy0_sum ⟨hp0, hc1, hc2⟩
      · exfalso
        exact no_two_poles hI₀ hI₂ hI₁ hI₀ne hI₂ne hI₁ne hu₀ hu₂ hu₀_pos hu₂_pos hu₁_pos
          hp02 hp01 (pairClass_symm hp12)
          (let ⟨a, b, c, ha, hb, hc, hsum⟩ := hy0_sum; ⟨a, c, b, ha, hc, hb, by linarith⟩)
          ⟨hp0, hp2⟩
    · exfalso
      exact no_two_poles hI₀ hI₁ hI₂ hI₀ne hI₁ne hI₂ne hu₀ hu₁ hu₀_pos hu₁_pos hu₂_pos
        hp01 hp02 hp12 hy0_sum ⟨hp0, hp1⟩

/-! ### Section 7: Step 4 conclusion (all `f_i` affine with common slope) & Step 5 (price variation) -/

/-- Given constant `u₀, u₁, u₂` on nonempty open sets `I₀, I₁, I₂` and the first-order
    condition (F) on points summing to 0, all three `u_i` equal a single constant `u > 0`,
    `γ = (3α - 1)/2 > 0`, and at `(a₀, b₀, c₀)`, `f_i(y) = p + y * (lam + 1/(2u)) / γ`. -/
lemma step4_const_implies_linear {α lam p : ℝ} {u₀ u₁ u₂ f₀ f₁ f₂ : ℝ → ℝ} {I₀ I₁ I₂ : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hf₀ : ContDiffOn ℝ 1 f₀ I₀) (hf₁ : ContDiffOn ℝ 1 f₁ I₁) (hf₂ : ContDiffOn ℝ 1 f₂ I₂)
    (hu₀_pos : ∀ x ∈ I₀, 0 < u₀ x) (hu₁_pos : ∀ x ∈ I₁, 0 < u₁ x) (hu₂_pos : ∀ x ∈ I₂, 0 < u₂ x)
    (hc₀ : IsConstOn u₀ I₀) (hc₁ : IsConstOn u₁ I₁) (hc₂ : IsConstOn u₂ I₂)
    (hF₀ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₀ / (u₁ y₁ + u₂ y₂) = (3 * α - 1) / 2 * f₀ y₀ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₀)
    (hF₁ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₁ / (u₀ y₀ + u₂ y₂) = (3 * α - 1) / 2 * f₁ y₁ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₁)
    (hF₂ : ∀ y₀ y₁ y₂, y₀ ∈ I₀ → y₁ ∈ I₁ → y₂ ∈ I₂ → y₀ + y₁ + y₂ = 0 →
      y₂ / (u₀ y₀ + u₁ y₁) = (3 * α - 1) / 2 * f₂ y₂ + (1 - α) / 2 * (f₀ y₀ + f₁ y₁ + f₂ y₂) - p - lam * y₂)
    {a₀ b₀ c₀ : ℝ} (ha₀ : a₀ ∈ I₀) (hb₀ : b₀ ∈ I₁) (hc₀m : c₀ ∈ I₂) (hsum0 : a₀ + b₀ + c₀ = 0)
    (hf₀_dpos : 0 < deriv f₀ a₀) :
    ∃ u : ℝ, 0 < u ∧ 0 < (3 * α - 1) / 2 ∧
      u₀ a₀ = u ∧ u₁ b₀ = u ∧ u₂ c₀ = u ∧
      f₀ a₀ = p + a₀ * (lam + 1 / (2 * u)) / ((3 * α - 1) / 2) ∧
      f₁ b₀ = p + b₀ * (lam + 1 / (2 * u)) / ((3 * α - 1) / 2) ∧
      f₂ c₀ = p + c₀ * (lam + 1 / (2 * u)) / ((3 * α - 1) / 2) := by
  obtain ⟨c0, huc0⟩ := hc₀
  obtain ⟨c1, huc1⟩ := hc₁
  obtain ⟨c2, huc2⟩ := hc₂
  have hc0_pos : 0 < c0 := huc0 a₀ ha₀ ▸ hu₀_pos a₀ ha₀
  have hc1_pos : 0 < c1 := huc1 b₀ hb₀ ▸ hu₁_pos b₀ hb₀
  have hc2_pos : 0 < c2 := huc2 c₀ hc₀m ▸ hu₂_pos c₀ hc₀m
  have hβ_ne : (1 - α) / 2 ≠ 0 := ne_of_gt (by linarith)
  have hsep : ∀ {fa fb fc : ℝ → ℝ} {Ia Ib Ic : Set ℝ} {C a b c : ℝ},
      IsOpen Ia → IsOpen Ib → IsOpen Ic →
      ContDiffOn ℝ 1 fa Ia → ContDiffOn ℝ 1 fb Ib →
      a ∈ Ia → b ∈ Ib → c ∈ Ic → a + b + c = 0 →
      (∀ y₀ y₁ y₂, y₀ ∈ Ia → y₁ ∈ Ib → y₂ ∈ Ic → y₀ + y₁ + y₂ = 0 →
        y₂ / C = (3 * α - 1) / 2 * fc y₂ + (1 - α) / 2 * (fa y₀ + fb y₁ + fc y₂) - p - lam * y₂) →
      deriv fa a = deriv fb b := by
    intro fa fb fc Ia Ib Ic C a b c hIa hIb hIc hfa hfb ha hb hc hsum hF
    have hfd_a := ((hfa.contDiffAt (hIa.mem_nhds ha)).differentiableAt (by norm_num)).hasDerivAt
    have hfd_b := ((hfb.contDiffAt (hIb.mem_nhds hb)).differentiableAt (by norm_num)).hasDerivAt
    have hconst_diag : ∀ᶠ t in 𝓝 (0 : ℝ), fa (a + t) + fb (b - t) = fa a + fb b := by
      have hm1 : ∀ᶠ t in 𝓝 (0 : ℝ), a + t ∈ Ia :=
        (continuousAt_const.add continuousAt_id).eventually (hIa.mem_nhds (by simpa using ha))
      have hm2 : ∀ᶠ t in 𝓝 (0 : ℝ), b - t ∈ Ib :=
        (continuousAt_const.sub continuousAt_id).eventually (hIb.mem_nhds (by simpa using hb))
      filter_upwards [hm1, hm2] with t ht1 ht2
      have h1 := hF (a + t) (b - t) c ht1 ht2 hc (by linarith)
      have h2 := hF a b c ha hb hc hsum
      have : (1 - α) / 2 * (fa (a + t) + fb (b - t) - (fa a + fb b)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hβ_ne]
    have hd_t : HasDerivAt (fun t => fa (a + t) + fb (b - t)) (deriv fa a - deriv fb b) 0 := by
      have h1 : HasDerivAt (fun t => fa (a + t)) (deriv fa a) 0 := by
        have ha' : HasDerivAt fa (deriv fa a) (a + 0) := by rwa [add_zero]
        exact (ha'.comp 0 ((hasDerivAt_const 0 a).fun_add (hasDerivAt_id 0))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => fb (b - t)) (-deriv fb b) 0 := by
        have hb' : HasDerivAt fb (deriv fb b) (b - 0) := by rwa [sub_zero]
        exact (hb'.comp 0 ((hasDerivAt_const 0 b).fun_sub (hasDerivAt_id 0))).congr_deriv (by ring)
      exact (h1.fun_add h2).congr_deriv (by ring)
    have h0 := (hd_t.congr_of_eventuallyEq (Filter.EventuallyEq.symm hconst_diag)).unique (hasDerivAt_const 0 _)
    linarith
  obtain ⟨r₀, hr₀, hb₀'⟩ := Metric.isOpen_iff.mp hI₀ a₀ ha₀
  obtain ⟨r₁, hr₁, hb₁'⟩ := Metric.isOpen_iff.mp hI₁ b₀ hb₀
  obtain ⟨r₂, hr₂, hb₂'⟩ := Metric.isOpen_iff.mp hI₂ c₀ hc₀m
  set δ := min r₀ (min r₁ (r₂ / 2))
  have hδ : 0 < δ := lt_min hr₀ (lt_min hr₁ (by linarith))
  have hJ₀ : Metric.ball a₀ δ ⊆ I₀ := Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hb₀'
  have hJ₁ : Metric.ball b₀ δ ⊆ I₁ := Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) hb₁'
  have hJ₂ : Metric.ball c₀ δ ⊆ I₂ := Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))) hb₂'
  have h21 : δ / 2 ≤ δ := by linarith
  have hd01 : ∀ x ∈ Metric.ball a₀ (δ / 2), ∀ y ∈ Metric.ball b₀ (δ / 2),
      deriv f₀ x = deriv f₁ y := fun x hx y hy =>
    hsep (fc := f₂) (C := c0 + c1) hI₀ hI₁ hI₂ hf₀ hf₁
      (hJ₀ (Metric.ball_subset_ball h21 hx)) (hJ₁ (Metric.ball_subset_ball h21 hy))
      (hJ₂ (by
        rw [Metric.mem_ball, Real.dist_eq, show -(x + y) - c₀ = -((x - a₀) + (y - b₀)) by linarith, abs_neg]
        have h1 : |x - a₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have h2 : |y - b₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        linarith [abs_add_le (x - a₀) (y - b₀)]))
      (by ring)
      (fun y₀ y₁ y₂ hy₀ hy₁ hy₂ hs => by
        have := hF₂ y₀ y₁ y₂ hy₀ hy₁ hy₂ hs; rw [huc0 y₀ hy₀, huc1 y₁ hy₁] at this; exact this)
  have hd02 : ∀ x ∈ Metric.ball a₀ (δ / 2), ∀ z ∈ Metric.ball c₀ (δ / 2),
      deriv f₀ x = deriv f₂ z := fun x hx z hz =>
    hsep (fc := f₁) (C := c0 + c2) hI₀ hI₂ hI₁ hf₀ hf₂
      (hJ₀ (Metric.ball_subset_ball h21 hx)) (hJ₂ (Metric.ball_subset_ball h21 hz))
      (hJ₁ (by
        rw [Metric.mem_ball, Real.dist_eq, show -(x + z) - b₀ = -((x - a₀) + (z - c₀)) by linarith, abs_neg]
        have h1 : |x - a₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have h2 : |z - c₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
        linarith [abs_add_le (x - a₀) (z - c₀)]))
      (by ring)
      (fun y₀ y₂ y₁ hy₀ hy₂ hy₁ hs => by
        have := hF₁ y₀ y₁ y₂ hy₀ hy₁ hy₂ (by linarith); rw [huc0 y₀ hy₀, huc2 y₂ hy₂] at this; linarith)
  obtain ⟨g, hg0, hg1⟩ := eq_const_of_sep_eq ⟨a₀, Metric.mem_ball_self (by linarith)⟩
    ⟨b₀, Metric.mem_ball_self (by linarith)⟩ hd01
  have hg2 : ∀ z ∈ Metric.ball c₀ (δ / 2), deriv f₂ z = g := fun z hz => by
    rw [← hd02 a₀ (Metric.mem_ball_self (by linarith)) z hz, hg0 a₀ (Metric.mem_ball_self (by linarith))]
  obtain ⟨h0, hh0⟩ := eq_affine_of_deriv_eq_const (convex_ball a₀ (δ / 2))
    ⟨a₀, Metric.mem_ball_self (by linarith)⟩ fun x hx => by
      have := ((hf₀.contDiffAt (hI₀.mem_nhds (hJ₀ (Metric.ball_subset_ball h21 hx)))).differentiableAt (by norm_num)).hasDerivAt
      rwa [hg0 x hx] at this
  obtain ⟨h1, hh1⟩ := eq_affine_of_deriv_eq_const (convex_ball b₀ (δ / 2))
    ⟨b₀, Metric.mem_ball_self (by linarith)⟩ fun y hy => by
      have := ((hf₁.contDiffAt (hI₁.mem_nhds (hJ₁ (Metric.ball_subset_ball h21 hy)))).differentiableAt (by norm_num)).hasDerivAt
      rwa [hg1 y hy] at this
  obtain ⟨h2, hh2⟩ := eq_affine_of_deriv_eq_const (convex_ball c₀ (δ / 2))
    ⟨c₀, Metric.mem_ball_self (by linarith)⟩ fun z hz => by
      have := ((hf₂.contDiffAt (hI₂.mem_nhds (hJ₂ (Metric.ball_subset_ball h21 hz)))).differentiableAt (by norm_num)).hasDerivAt
      rwa [hg2 z hz] at this
  set γ := (3 * α - 1) / 2
  set S := h0 + h1 + h2
  have hslope_eq : ∀ {m hk : ℝ} {x : ℝ},
      (∀ t ∈ Metric.ball x (δ / 4), m * t = (γ * g - lam) * t + (γ * hk + (1 - α) / 2 * S - p)) →
      m = γ * g - lam ∧ γ * hk = p - (1 - α) / 2 * S := by
    intro m hk x haff
    have hpoly : ∀ t ∈ Metric.ball x (δ / 4),
        (0 : ℝ) * t ^ 2 + (m - (γ * g - lam)) * t + (-(γ * hk + (1 - α) / 2 * S - p)) = 0 :=
      fun t ht => by linarith [haff t ht]
    obtain ⟨_, h1', h0'⟩ := poly2_eq_zero_of_open Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self (by linarith)⟩ hpoly
    exact ⟨by linarith, by linarith⟩
  have h24 : δ / 4 ≤ δ / 2 := by linarith
  have hm0 := hslope_eq (m := 1 / (c1 + c2)) (hk := h0) (x := a₀) fun x hx => by
    have hy : b₀ - (x - a₀) ∈ Metric.ball b₀ (δ / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, show b₀ - (x - a₀) - b₀ = -(x - a₀) by ring, abs_neg]
      have : |x - a₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      linarith
    have hx' := Metric.ball_subset_ball h24 hx
    have h := hF₀ x (b₀ - (x - a₀)) c₀ (hJ₀ (Metric.ball_subset_ball h21 hx'))
      (hJ₁ (Metric.ball_subset_ball h21 hy)) hc₀m (by linarith)
    rw [huc1 _ (hJ₁ (Metric.ball_subset_ball h21 hy)), huc2 _ hc₀m,
      hh0 x hx', hh1 _ hy, hh2 c₀ (Metric.mem_ball_self (by linarith))] at h
    linear_combination h + (1 - α) / 2 * g * hsum0
  have hm1 := hslope_eq (m := 1 / (c0 + c2)) (hk := h1) (x := b₀) fun y hy => by
    have hx : a₀ - (y - b₀) ∈ Metric.ball a₀ (δ / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, show a₀ - (y - b₀) - a₀ = -(y - b₀) by ring, abs_neg]
      have : |y - b₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      linarith
    have hy' := Metric.ball_subset_ball h24 hy
    have h := hF₁ (a₀ - (y - b₀)) y c₀ (hJ₀ (Metric.ball_subset_ball h21 hx))
      (hJ₁ (Metric.ball_subset_ball h21 hy')) hc₀m (by linarith)
    rw [huc0 _ (hJ₀ (Metric.ball_subset_ball h21 hx)), huc2 _ hc₀m,
      hh0 _ hx, hh1 y hy', hh2 c₀ (Metric.mem_ball_self (by linarith))] at h
    linear_combination h + (1 - α) / 2 * g * hsum0
  have hm2 := hslope_eq (m := 1 / (c0 + c1)) (hk := h2) (x := c₀) fun z hz => by
    have hx : a₀ - (z - c₀) ∈ Metric.ball a₀ (δ / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, show a₀ - (z - c₀) - a₀ = -(z - c₀) by ring, abs_neg]
      have : |z - c₀| < δ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      linarith
    have hz' := Metric.ball_subset_ball h24 hz
    have h := hF₂ (a₀ - (z - c₀)) b₀ z (hJ₀ (Metric.ball_subset_ball h21 hx)) hb₀
      (hJ₂ (Metric.ball_subset_ball h21 hz')) (by linarith)
    rw [huc0 _ (hJ₀ (Metric.ball_subset_ball h21 hx)), huc1 _ hb₀,
      hh0 _ hx, hh1 b₀ (Metric.mem_ball_self (by linarith)), hh2 z hz'] at h
    linear_combination h + (1 - α) / 2 * g * hsum0
  have h12 : c1 + c2 = c0 + c2 := by
    have := hm0.1.trans hm1.1.symm
    have hinv := congrArg Inv.inv this; simpa [one_div] using hinv
  have h02 : c1 + c2 = c0 + c1 := by
    have := hm0.1.trans hm2.1.symm
    have hinv := congrArg Inv.inv this; simpa [one_div] using hinv
  have hc01 : c1 = c0 := by linarith
  have hc02 : c2 = c0 := by linarith
  have hgg : γ * g = lam + 1 / (2 * c0) := by
    have := hm0.1; rw [hc01, hc02, ← two_mul] at this; linarith
  have hγ_pos : 0 < γ := by
    have hrhs : 0 < lam + 1 / (2 * c0) := by positivity
    rw [← hgg] at hrhs
    have hg_pos : 0 < g := by rwa [hg0 a₀ (Metric.mem_ball_self (by linarith))] at hf₀_dpos
    nlinarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hh01 : h0 = h1 := mul_left_cancel₀ hγ_ne (hm0.2.trans hm1.2.symm)
  have hh02 : h0 = h2 := mul_left_cancel₀ hγ_ne (hm0.2.trans hm2.2.symm)
  have hh_eq_p : h0 = p := by
    have h := hm0.2
    have : (γ + 3 * ((1 - α) / 2)) * h0 = p := by
      dsimp [S] at h; rw [← hh01, ← hh02] at h; linarith
    have hsum1 : γ + 3 * ((1 - α) / 2) = 1 := by dsimp [γ]; ring
    rw [hsum1, one_mul] at this; exact this
  have hg_val : g = (lam + 1 / (2 * c0)) / γ := by field_simp at hgg ⊢; linarith
  refine ⟨c0, hc0_pos, hγ_pos, huc0 a₀ ha₀, by rw [huc1 b₀ hb₀, hc01], by rw [huc2 c₀ hc₀m, hc02],
    ?_, ?_, ?_⟩
  · rw [hh0 a₀ (Metric.mem_ball_self (by linarith)), hh_eq_p, hg_val]; ring
  · rw [hh1 b₀ (Metric.mem_ball_self (by linarith)), ← hh01, hh_eq_p, hg_val]; ring
  · rw [hh2 c₀ (Metric.mem_ball_self (by linarith)), ← hh02, hh_eq_p, hg_val]; ring


/-! ### Section 5b: Computer-algebra certificate (copied verbatim from Finite.lean) -/

section FiniteStep
open Polynomial

set_option maxHeartbeats 0

def G (a b d : ℝ) : ℝ := 24*a^3*b^4 - 36*a^3*b^3 + 24*a^3*b^2 + 12*a^3*b*d - 4*a^3*b - 2*a^3*d - 60*a^2*b^4 + 84*a^2*b^3 - 52*a^2*b^2 - 18*a^2*b*d + 8*a^2*b + 8*a^2*d^2 + 2*a^2*d + 36*a*b^5 - 48*a*b^4 - 36*a*b^3*d + 28*a*b^3 + 58*a*b^2*d + 8*a*b*d^2 - 20*a*b*d - 14*a*d^2 + 4*a*d - 12*b^5 + 16*b^4 + 14*b^3*d - 8*b^3 - 18*b^2*d - 4*b*d^2 + 4*b*d + 5*d^2

def H1 (a b d : ℝ) : ℝ := 432*a^4*b^5 - 864*a^4*b^4 + 780*a^4*b^3 + 264*a^4*b^2*d - 288*a^4*b^2 - 144*a^4*b*d + 36*a^4*b + 18*a^4*d - 432*a^3*b^6 + 144*a^3*b^4*d + 900*a^3*b^4 - 432*a^3*b^3*d - 1164*a^3*b^3 - 72*a^3*b^2*d + 468*a^3*b^2 + 216*a^3*b*d^2 + 98*a^3*b*d - 60*a^3*b - 68*a^3*d^2 - 12*a^3*d + 1152*a^2*b^6 - 2172*a^2*b^5 - 672*a^2*b^4*d + 1812*a^2*b^4 + 1572*a^2*b^3*d - 532*a^2*b^3 - 958*a^2*b^2*d + 52*a^2*b^2 - 296*a^2*b*d^2 + 268*a^2*b*d + 32*a^2*d^3 + 74*a^2*d^2 - 30*a^2*d - 216*a*b^7 + 216*a*b^6 + 288*a*b^5*d - 12*a*b^5 - 456*a*b^4*d - 168*a*b^4 - 120*a*b^3*d^2 + 90*a*b^3*d + 36*a*b^3 + 248*a*b^2*d^2 + 44*a*b^2*d + 16*a*b*d^3 - 18*a*b*d^2 - 16*a*b*d - 44*a*d^3 + 7*a*d^2 + 72*b^7 - 144*b^6 - 108*b^5*d + 112*b^5 + 220*b^4*d - 16*b^4 + 52*b^3*d^2 - 132*b^3*d - 102*b^2*d^2 + 26*b^2*d - 8*b*d^3 + 38*b*d^2 + 14*d^3 - 9*d^2

def H2 (a b d : ℝ) : ℝ := 144*a^5*b^4 - 168*a^5*b^3 + 72*a^5*b^2 + 24*a^5*b*d - 8*a^5*b - 4*a^5*d + 96*a^4*b^5 + 384*a^4*b^4*d - 408*a^4*b^4 - 192*a^4*b^3*d + 408*a^4*b^3 + 96*a^4*b^2*d - 172*a^4*b^2 + 96*a^4*b*d^2 - 108*a^4*b*d + 16*a^4*b + 16*a^4*d - 672*a^3*b^6 + 1296*a^3*b^5 - 1152*a^3*b^4*d - 1044*a^3*b^4 + 888*a^3*b^3*d + 412*a^3*b^3 + 288*a^3*b^2*d^2 - 440*a^3*b^2*d - 56*a^3*b^2 - 336*a^3*b*d^2 + 178*a^3*b*d + 12*a^3*b + 64*a^3*d^3 - 12*a^3*d^2 - 16*a^3*d + 576*a^2*b^7 - 864*a^2*b^6 - 192*a^2*b^5*d + 660*a^2*b^5 + 1392*a^2*b^4*d - 252*a^2*b^4 - 288*a^2*b^3*d^2 - 1148*a^2*b^3*d + 48*a^2*b^3 + 96*a^2*b^2*d^2 + 606*a^2*b^2*d - 28*a^2*b^2 + 96*a^2*b*d^3 + 48*a^2*b*d^2 - 196*a^2*b*d - 160*a^2*d^3 + 78*a^2*d^2 + 18*a^2*d - 336*a*b^7 + 468*a*b^6 + 48*a*b^5*d - 308*a*b^5 - 308*a*b^4*d + 80*a*b^4 + 272*a*b^3*d^2 + 102*a*b^3*d + 12*a*b^3 - 248*a*b^2*d^2 - 36*a*b^2*d - 96*a*b*d^3 + 98*a*b*d^2 + 16*a*b*d + 112*a*d^3 - 54*a*d^2 + 48*b^7 - 44*b^6 + 8*b^5*d + 20*b^5 - 10*b^4*d - 8*b^4 - 64*b^3*d^2 + 40*b^3*d + 64*b^2*d^2 - 14*b^2*d + 24*b*d^3 - 25*b*d^2 - 24*d^3 + 9*d^2

/-- The two large factors of the resultants, as polynomials in `B` with coefficients in `ℝ[A]`. -/
def P1 : (ℝ[X])[X] :=
  C (-24*X^9 + 220*X^8 - 890*X^7 + 1980*X^6 - 2540*X^5 + 1786*X^4 - 600*X^3 + 60*X^2) * X ^ 0 +
  C (48*X^9 - 432*X^8 + 1916*X^7 - 4646*X^6 + 6103*X^5 - 3364*X^4 - 104*X^3 + 640*X^2 - 60*X) * X ^ 1 +
  C (-192*X^8 + 928*X^7 - 2676*X^6 + 5998*X^5 - 12221*X^4 + 13344*X^3 - 6680*X^2 + 1080*X - 120) * X ^ 2 +
  C (384*X^8 - 3024*X^7 + 12408*X^6 - 27964*X^5 + 42872*X^4 - 38578*X^3 + 18448*X^2 - 3368*X + 440) * X ^ 3 +
  C (672*X^7 - 7920*X^6 + 27120*X^5 - 51472*X^4 + 49554*X^3 - 25094*X^2 + 4764*X - 658) * X ^ 4 +
  C (192*X^7 + 960*X^6 - 9936*X^5 + 31120*X^4 - 35844*X^3 + 20698*X^2 - 4137*X + 564) * X ^ 5 +
  C (768*X^6 - 1248*X^5 - 7008*X^4 + 12768*X^3 - 9788*X^2 + 2218*X - 301) * X ^ 6 +
  C (768*X^5 + 96*X^4 - 1632*X^3 + 2280*X^2 - 636*X + 92) * X ^ 7 +
  C (-192*X^2 + 72*X - 12) * X ^ 8

def P2 : (ℝ[X])[X] :=
  C (12*X^8 - 92*X^7 + 301*X^6 - 564*X^5 + 658*X^4 - 440*X^3 + 120*X^2) * X ^ 0 +
  C (-72*X^8 + 636*X^7 - 2218*X^6 + 4137*X^5 - 4764*X^4 + 3368*X^3 - 1080*X^2 + 60*X) * X ^ 1 +
  C (192*X^8 - 2280*X^7 + 9788*X^6 - 20698*X^5 + 25094*X^4 - 18448*X^3 + 6680*X^2 - 640*X - 60) * X ^ 2 +
  C (1632*X^7 - 12768*X^6 + 35844*X^5 - 49554*X^4 + 38578*X^3 - 13344*X^2 + 104*X + 600) * X ^ 3 +
  C (-96*X^7 + 7008*X^6 - 31120*X^5 + 51472*X^4 - 42872*X^3 + 12221*X^2 + 3364*X - 1786) * X ^ 4 +
  C (-768*X^7 + 1248*X^6 + 9936*X^5 - 27120*X^4 + 27964*X^3 - 5998*X^2 - 6103*X + 2540) * X ^ 5 +
  C (-768*X^6 - 960*X^5 + 7920*X^4 - 12408*X^3 + 2676*X^2 + 4646*X - 1980) * X ^ 6 +
  C (-192*X^5 - 672*X^4 + 3024*X^3 - 928*X^2 - 1916*X + 890) * X ^ 7 +
  C (-384*X^3 + 192*X^2 + 432*X - 220) * X ^ 8 +
  C (24 - 48*X) * X ^ 9

def r1 (a b : ℝ) : ℝ := 48*a^9*b - 24*a^9 + 384*a^8*b^3 - 192*a^8*b^2 - 432*a^8*b + 220*a^8 + 192*a^7*b^5 + 672*a^7*b^4 - 3024*a^7*b^3 + 928*a^7*b^2 + 1916*a^7*b - 890*a^7 + 768*a^6*b^6 + 960*a^6*b^5 - 7920*a^6*b^4 + 12408*a^6*b^3 - 2676*a^6*b^2 - 4646*a^6*b + 1980*a^6 + 768*a^5*b^7 - 1248*a^5*b^6 - 9936*a^5*b^5 + 27120*a^5*b^4 - 27964*a^5*b^3 + 5998*a^5*b^2 + 6103*a^5*b - 2540*a^5 + 96*a^4*b^7 - 7008*a^4*b^6 + 31120*a^4*b^5 - 51472*a^4*b^4 + 42872*a^4*b^3 - 12221*a^4*b^2 - 3364*a^4*b + 1786*a^4 - 1632*a^3*b^7 + 12768*a^3*b^6 - 35844*a^3*b^5 + 49554*a^3*b^4 - 38578*a^3*b^3 + 13344*a^3*b^2 - 104*a^3*b - 600*a^3 - 192*a^2*b^8 + 2280*a^2*b^7 - 9788*a^2*b^6 + 20698*a^2*b^5 - 25094*a^2*b^4 + 18448*a^2*b^3 - 6680*a^2*b^2 + 640*a^2*b + 60*a^2 + 72*a*b^8 - 636*a*b^7 + 2218*a*b^6 - 4137*a*b^5 + 4764*a*b^4 - 3368*a*b^3 + 1080*a*b^2 - 60*a*b - 12*b^8 + 92*b^7 - 301*b^6 + 564*b^5 - 658*b^4 + 440*b^3 - 120*b^2

def r2 (a b : ℝ) : ℝ := 192*a^8*b^2 - 72*a^8*b + 12*a^8 - 768*a^7*b^5 - 96*a^7*b^4 + 1632*a^7*b^3 - 2280*a^7*b^2 + 636*a^7*b - 92*a^7 - 768*a^6*b^6 + 1248*a^6*b^5 + 7008*a^6*b^4 - 12768*a^6*b^3 + 9788*a^6*b^2 - 2218*a^6*b + 301*a^6 - 192*a^5*b^7 - 960*a^5*b^6 + 9936*a^5*b^5 - 31120*a^5*b^4 + 35844*a^5*b^3 - 20698*a^5*b^2 + 4137*a^5*b - 564*a^5 - 672*a^4*b^7 + 7920*a^4*b^6 - 27120*a^4*b^5 + 51472*a^4*b^4 - 49554*a^4*b^3 + 25094*a^4*b^2 - 4764*a^4*b + 658*a^4 - 384*a^3*b^8 + 3024*a^3*b^7 - 12408*a^3*b^6 + 27964*a^3*b^5 - 42872*a^3*b^4 + 38578*a^3*b^3 - 18448*a^3*b^2 + 3368*a^3*b - 440*a^3 + 192*a^2*b^8 - 928*a^2*b^7 + 2676*a^2*b^6 - 5998*a^2*b^5 + 12221*a^2*b^4 - 13344*a^2*b^3 + 6680*a^2*b^2 - 1080*a^2*b + 120*a^2 - 48*a*b^9 + 432*a*b^8 - 1916*a*b^7 + 4646*a*b^6 - 6103*a*b^5 + 3364*a*b^4 + 104*a*b^3 - 640*a*b^2 + 60*a*b + 24*b^9 - 220*b^8 + 890*b^7 - 1980*b^6 + 2540*b^5 - 1786*b^4 + 600*b^3 - 60*b^2

lemma eval_P1 (a b : ℝ) : (P1.map (evalRingHom a)).eval b = r1 a b := by
  simp [P1, r1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  ring

lemma eval_P2 (a b : ℝ) : (P2.map (evalRingHom a)).eval b = r2 a b := by
  simp [P2, r2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  ring

set_option maxHeartbeats 4000000 in
lemma large1 (a b d : ℝ) (hG : G a b d = 0) (hH : H1 a b d = 0) : (18432*a^6*b^7 - 36864*a^6*b^6 + 27648*a^6*b^5 - 9216*a^6*b^4 + 1152*a^6*b^3 - 36864*a^5*b^7 + 50688*a^5*b^6 - 11520*a^5*b^5 - 12672*a^5*b^4 + 7488*a^5*b^3 - 1152*a^5*b^2 + 27648*a^4*b^7 - 11520*a^4*b^6 - 38016*a^4*b^5 + 39744*a^4*b^4 - 14112*a^4*b^3 + 1728*a^4*b^2 - 9216*a^3*b^7 - 12672*a^3*b^6 + 39744*a^3*b^5 - 29088*a^3*b^4 + 8496*a^3*b^3 - 864*a^3*b^2 + 1152*a^2*b^7 + 7488*a^2*b^6 - 14112*a^2*b^5 + 8496*a^2*b^4 - 2016*a^2*b^3 + 144*a^2*b^2 - 1152*a*b^6 + 1728*a*b^5 - 864*a*b^4 + 144*a*b^3) * r1 a b = 0 := by
  unfold G at hG; unfold H1 at hH; unfold r1
  linear_combination (202752*a^12*b^4 - 313344*a^12*b^3 + 175104*a^12*b^2 - 41472*a^12*b + 3456*a^12 + 1622016*a^11*b^6 - 2562048*a^11*b^5 - 101376*a^11*b^4 + 165888*a^11*b^3*d + 1999872*a^11*b^3 - 218112*a^11*b^2*d - 1234944*a^11*b^2 + 93696*a^11*b*d + 282240*a^11*b - 13056*a^11*d - 21312*a^11 + 147456*a^10*b^8 + 3096576*a^10*b^7 - 15796224*a^10*b^6 + 811008*a^10*b^5*d + 18524160*a^10*b^5 - 1019904*a^10*b^4*d - 3319296*a^10*b^4 - 777216*a^10*b^3*d - 6005760*a^10*b^3 + 24576*a^10*b^2*d^2 + 1480704*a^10*b^2*d + 3759360*a^10*b^2 - 24576*a^10*b*d^2 - 641280*a^10*b*d - 770304*a^10*b + 6144*a^10*d^2 + 86016*a^10*d + 46656*a^10 + 589824*a^9*b^9 + 1843200*a^9*b^8 - 24274944*a^9*b^7 + 2359296*a^9*b^6*d + 65998848*a^9*b^6 - 7452672*a^9*b^5*d - 63621120*a^9*b^5 + 98304*a^9*b^4*d^2 + 5910528*a^9*b^4*d + 17351424*a^9*b^4 - 86016*a^9*b^3*d^2 + 2265600*a^9*b^3*d + 7644288*a^9*b^3 - 156672*a^9*b^2*d^2 - 4617216*a^9*b^2*d - 5233152*a^9*b^2 + 172032*a^9*b*d^2 + 1849344*a^9*b*d + 850176*a^9*b - 42240*a^9*d^2 - 226944*a^9*d - 18576*a^9 + 589824*a^8*b^10 - 5160960*a^8*b^9 - 3151872*a^8*b^8 + 2138112*a^8*b^7*d + 61246464*a^8*b^7 - 15200256*a^8*b^6*d - 137989632*a^8*b^6 + 344064*a^8*b^5*d^2 + 28575744*a^8*b^5*d + 120829440*a^8*b^5 - 798720*a^8*b^4*d^2 - 19461120*a^8*b^4*d - 39662592*a^8*b^4 + 356352*a^8*b^3*d^2 - 175872*a^8*b^3*d - 1332864*a^8*b^3 + 549888*a^8*b^2*d^2 + 5813760*a^8*b^2*d + 2655072*a^8*b^2 - 525312*a^8*b*d^2 - 2262720*a^8*b*d - 41616*a^8*b + 119808*a^8*d^2 + 244032*a^8*d - 73944*a^8 - 3170304*a^7*b^10 + 20957184*a^7*b^9 - 24453120*a^7*b^8 - 7428096*a^7*b^7*d - 38430720*a^7*b^7 + 344064*a^7*b^6*d^2 + 36526080*a^7*b^6*d + 118070016*a^7*b^6 - 2015232*a^7*b^5*d^2 - 57477120*a^7*b^5*d - 96830592*a^7*b^5 + 2774016*a^7*b^4*d^2 + 41003520*a^7*b^4*d + 24527616*a^7*b^4 - 1144320*a^7*b^3*d^2 - 12921984*a^7*b^3*d + 3759456*a^7*b^3 - 646656*a^7*b^2*d^2 + 921600*a^7*b^2*d - 1582416*a^7*b^2 + 686208*a^7*b*d^2 + 178752*a^7*b*d - 326616*a^7*b - 154176*a^7*d^2 + 16224*a^7*d + 95040*a^7 + 442368*a^6*b^11 + 3373056*a^6*b^10 - 442368*a^6*b^9*d - 30766080*a^6*b^9 + 2285568*a^6*b^8*d + 59610624*a^6*b^8 + 98304*a^6*b^7*d^2 + 6051840*a^6*b^7*d - 41691648*a^6*b^7 - 1351680*a^6*b^6*d^2 - 39874560*a^6*b^6*d + 4353408*a^6*b^6 + 4657152*a^6*b^5*d^2 + 62460672*a^6*b^5*d - 14987712*a^6*b^5 - 5408256*a^6*b^4*d^2 - 50169216*a^6*b^4*d + 34169856*a^6*b^4 + 3095808*a^6*b^3*d^2 + 26241408*a^6*b^3*d - 21979152*a^6*b^3 - 811776*a^6*b^2*d^2 - 9768864*a^6*b^2*d + 5572680*a^6*b^2 - 36672*a^6*b*d^2 + 2378928*a^6*b*d - 449820*a^6*b + 47136*a^6*d^2 - 276048*a^6*d - 6696*a^6 - 903168*a^5*b^11 - 761856*a^5*b^10 + 1001472*a^5*b^9*d + 23551488*a^5*b^9 - 5203968*a^5*b^8*d - 60809472*a^5*b^8 - 233472*a^5*b^7*d^2 + 2695680*a^5*b^7*d + 82066176*a^5*b^7 + 2085888*a^5*b^6*d^2 + 18089472*a^5*b^6*d - 84405312*a^5*b^6 - 5798400*a^5*b^5*d^2 - 32809728*a^5*b^5*d + 83980704*a^5*b^5 + 6848256*a^5*b^4*d^2 + 30639168*a^5*b^4*d - 64154592*a^5*b^4 - 5532672*a^5*b^3*d^2 - 20874048*a^5*b^3*d + 29470992*a^5*b^3 + 3208896*a^5*b^2*d^2 + 9498816*a^5*b^2*d - 7364748*a^5*b^2 - 995904*a^5*b*d^2 - 2359968*a^5*b*d + 926064*a^5*b + 109728*a^5*d^2 + 239556*a^5*d - 50040*a^5 + 857088*a^4*b^11 - 1534464*a^4*b^10 - 1004544*a^4*b^9*d - 7597824*a^4*b^9 + 5443584*a^4*b^8*d + 26641152*a^4*b^8 + 239616*a^4*b^7*d^2 - 8968704*a^4*b^7*d - 44151744*a^4*b^7 - 1774080*a^4*b^6*d^2 + 5620992*a^4*b^6*d + 53666688*a^4*b^6 + 4578048*a^4*b^5*d^2 - 2373888*a^4*b^5*d - 53863440*a^4*b^5 - 6078336*a^4*b^4*d^2 - 1132512*a^4*b^4*d + 38256096*a^4*b^4 + 6076416*a^4*b^3*d^2 + 4074912*a^4*b^3*d - 16547004*a^4*b^3 - 3995712*a^4*b^2*d^2 - 2815320*a^4*b^2*d + 4042200*a^4*b^2 + 1304160*a^4*b*d^2 + 734604*a^4*b*d - 523884*a^4*b - 150024*a^4*d^2 - 64932*a^4*d + 30240*a^4 - 525312*a^3*b^11 + 2050560*a^3*b^10 + 599040*a^3*b^9*d - 2588544*a^3*b^9 - 3468288*a^3*b^8*d + 1686912*a^3*b^8 - 141312*a^3*b^7*d^2 + 8108160*a^3*b^7*d + 406752*a^3*b^7 + 953856*a^3*b^6*d^2 - 12224256*a^3*b^6*d - 4593840*a^3*b^6 - 2470656*a^3*b^5*d^2 + 14191680*a^3*b^5*d + 9077208*a^3*b^5 + 3710016*a^3*b^4*d^2 - 10429776*a^3*b^4*d - 8324424*a^3*b^4 - 4021824*a^3*b^3*d^2 + 4194864*a^3*b^3*d + 3865416*a^3*b^3 + 2607552*a^3*b^2*d^2 - 930756*a^3*b^2*d - 923688*a^3*b^2 - 803640*a^3*b*d^2 + 141702*a^3*b*d + 110160*a^3*b + 84192*a^3*d^2 - 14112*a^3*d - 5400*a^3 + 216576*a^2*b^11 - 1170816*a^2*b^10 - 228864*a^2*b^9*d + 3099840*a^2*b^9 + 1402368*a^2*b^8*d - 5767968*a^2*b^8 + 52224*a^2*b^7*d^2 - 3832320*a^2*b^7*d + 7433664*a^2*b^7 - 335616*a^2*b^6*d^2 + 6743808*a^2*b^6*d - 6085128*a^2*b^6 + 892800*a^2*b^5*d^2 - 8180640*a^2*b^5*d + 2614320*a^2*b^5 - 1436256*a^2*b^4*d^2 + 6277776*a^2*b^4*d - 264432*a^2*b^4 + 1550880*a^2*b^3*d^2 - 2922024*a^2*b^3*d - 177852*a^2*b^3 - 944304*a^2*b^2*d^2 + 835308*a^2*b^2*d + 56400*a^2*b^2 + 263916*a^2*b*d^2 - 143466*a^2*b*d - 5040*a^2*b - 23040*a^2*d^2 + 10980*a^2*d - 51840*a*b^11 + 315648*a*b^10 + 51840*a*b^9*d - 941088*a*b^9 - 325248*a*b^8*d + 1812048*a*b^8 - 11520*a*b^7*d^2 + 937248*a*b^7*d - 2322960*a*b^7 + 71232*a*b^6*d^2 - 1690560*a*b^6*d + 1938828*a*b^6 - 191136*a*b^5*d^2 + 2012232*a*b^5*d - 982872*a*b^5 + 309936*a*b^4*d^2 - 1513512*a*b^4*d + 272088*a*b^4 - 318312*a*b^3*d^2 + 699378*a*b^3*d - 35280*a*b^3 + 177312*a*b^2*d^2 - 194712*a*b^2*d + 1800*a*b^2 - 42960*a*b*d^2 + 29700*a*b*d + 2520*a*d^2 - 1620*a*d + 5184*b^11 - 31968*b^10 - 5184*b^9*d + 94032*b^9 + 32256*b^8*d - 171480*b^8 + 1152*b^7*d^2 - 92640*b^7*d + 203952*b^7 - 6816*b^6*d^2 + 163200*b^6*d - 156096*b^6 + 17904*b^5*d^2 - 186012*b^5*d + 71376*b^5 - 28008*b^4*d^2 + 133368*b^4*d - 16800*b^4 + 26628*b^3*d^2 - 58038*b^3*d + 1440*b^3 - 13200*b^2*d^2 + 14400*b^2*d + 2520*b*d^2 - 1620*b*d) * hG + (-9216*a^11*b^3 + 10752*a^11*b^2 - 3840*a^11*b + 384*a^11 - 73728*a^10*b^5 + 79872*a^10*b^4 + 52224*a^10*b^3 - 6144*a^10*b^2*d - 85248*a^10*b^2 + 6144*a^10*b*d + 29184*a^10*b - 1536*a^10*d - 2496*a^10 - 221184*a^9*b^6 + 783360*a^9*b^5 - 24576*a^9*b^4*d - 609792*a^9*b^4 + 18432*a^9*b^3*d - 142080*a^9*b^3 + 44544*a^9*b^2*d + 299904*a^9*b^2 - 46080*a^9*b*d - 91776*a^9*b + 11136*a^9*d + 5760*a^9 - 294912*a^8*b^7 + 1720320*a^8*b^6 - 98304*a^8*b^5*d - 3328512*a^8*b^5 + 221184*a^8*b^4*d + 2112000*a^8*b^4 - 82944*a^8*b^3*d + 123648*a^8*b^3 - 167424*a^8*b^2*d - 537024*a^8*b^2 + 149760*a^8*b*d + 138144*a^8*b - 33408*a^8*d - 2832*a^8 - 73728*a^7*b^8 + 1489920*a^7*b^7 - 122880*a^7*b^6*d - 5346816*a^7*b^6 + 614400*a^7*b^5*d + 7755264*a^7*b^5 - 797184*a^7*b^4*d - 4398336*a^7*b^4 + 271104*a^7*b^3*d + 284736*a^7*b^3 + 243456*a^7*b^2*d + 500352*a^7*b^2 - 217920*a^7*b*d - 94272*a^7*b + 46752*a^7*d - 8808*a^7 + 73728*a^6*b^9 - 92160*a^6*b^8 - 49152*a^6*b^7*d - 2228736*a^6*b^7 + 534528*a^6*b^6*d + 7364352*a^6*b^6 - 1551360*a^6*b^5*d - 9120000*a^6*b^5 + 1671936*a^6*b^4*d + 4306176*a^6*b^4 - 854400*a^6*b^3*d + 4224*a^6*b^3 + 151296*a^6*b^2*d - 500304*a^6*b^2 + 48096*a^6*b*d + 61320*a^6*b - 19056*a^6*d + 12312*a^6 - 150528*a^5*b^9 + 367104*a^5*b^8 + 116736*a^5*b^7*d + 1403136*a^5*b^7 - 864768*a^5*b^6*d - 4643712*a^5*b^6 + 2063616*a^5*b^5*d + 4364544*a^5*b^5 - 2285952*a^5*b^4*d - 338592*a^5*b^4 + 1730304*a^5*b^3*d - 1622880*a^5*b^3 - 938400*a^5*b^2*d + 841104*a^5*b^2 + 277344*a^5*b*d - 121692*a^5*b - 29376*a^5*d - 1344*a^5 + 142848*a^4*b^9 - 493824*a^4*b^8 - 119808*a^4*b^7*d + 200064*a^4*b^7 + 756480*a^4*b^6*d - 576*a^4*b^6 - 1719936*a^4*b^5*d + 1581600*a^4*b^5 + 2177472*a^4*b^4*d - 3304608*a^4*b^4 - 2067072*a^4*b^3*d + 2632320*a^4*b^3 + 1290912*a^4*b^2*d - 955524*a^4*b^2 - 407328*a^4*b*d + 146724*a^4*b + 46092*a^4*d - 6312*a^4 - 87552*a^3*b^9 + 409344*a^3*b^8 + 70656*a^3*b^7*d - 902976*a^3*b^7 - 415488*a^3*b^6*d + 1852896*a^3*b^6 + 974208*a^3*b^5*d - 3016560*a^3*b^5 - 1407264*a^3*b^4*d + 3094704*a^3*b^4 + 1449120*a^3*b^3*d - 1809636*a^3*b^3 - 893376*a^3*b^2*d + 559008*a^3*b^2 + 266508*a^3*b*d - 79968*a^3*b - 27600*a^3*d + 3960*a^3 + 36096*a^2*b^9 - 198912*a^2*b^8 - 26112*a^2*b^7*d + 550752*a^2*b^7 + 148992*a^2*b^6*d - 1085520*a^2*b^6 - 366720*a^2*b^5*d + 1446336*a^2*b^5 + 567984*a^2*b^4*d - 1217592*a^2*b^4 - 581760*a^2*b^3*d + 605028*a^2*b^3 + 336888*a^2*b^2*d - 160488*a^2*b^2 - 91170*a^2*b*d + 18960*a^2*b + 7920*a^2*d - 720*a^2 - 8640*a*b^9 + 49440*a*b^8 + 5760*a*b^7*d - 138672*a*b^7 - 32160*a*b^6*d + 251544*a*b^6 + 80976*a*b^5*d - 294936*a*b^5 - 126168*a*b^4*d + 216216*a*b^4 + 122820*a*b^3*d - 92400*a*b^3 - 65040*a*b^2*d + 19800*a*b^2 + 15240*a*b*d - 1440*a*b - 900*a*d + 864*b^9 - 4752*b^8 - 576*b^7*d + 12504*b^7 + 3120*b^6*d - 20436*b^6 - 7752*b^5*d + 21168*b^5 + 11628*b^4*d - 13488*b^4 - 10470*b^3*d + 4800*b^3 + 4920*b^2*d - 720*b^2 - 900*b*d) * hH

set_option maxHeartbeats 4000000 in
lemma large2 (a b d : ℝ) (hG : G a b d = 0) (hH : H2 a b d = 0) : (-73728*a^8*b^7 + 184320*a^8*b^6 - 184320*a^8*b^5 + 92160*a^8*b^4 - 23040*a^8*b^3 + 2304*a^8*b^2 + 184320*a^7*b^7 - 368640*a^7*b^6 + 239616*a^7*b^5 - 18432*a^7*b^4 - 43776*a^7*b^3 + 18432*a^7*b^2 - 2304*a^7*b - 184320*a^6*b^7 + 239616*a^6*b^6 + 55296*a^6*b^5 - 248832*a^6*b^4 + 163584*a^6*b^3 - 44928*a^6*b^2 + 4608*a^6*b + 92160*a^5*b^7 - 18432*a^5*b^6 - 248832*a^5*b^5 + 313344*a^5*b^4 - 160128*a^5*b^3 + 38016*a^5*b^2 - 3456*a^5*b - 23040*a^4*b^7 - 43776*a^4*b^6 + 163584*a^4*b^5 - 160128*a^4*b^4 + 71136*a^4*b^3 - 14832*a^4*b^2 + 1152*a^4*b + 2304*a^3*b^7 + 18432*a^3*b^6 - 44928*a^3*b^5 + 38016*a^3*b^4 - 14832*a^3*b^3 + 2592*a^3*b^2 - 144*a^3*b - 2304*a^2*b^6 + 4608*a^2*b^5 - 3456*a^2*b^4 + 1152*a^2*b^3 - 144*a^2*b^2) * r2 a b = 0 := by
  unfold G at hG; unfold H2 at hH; unfold r2
  linear_combination (294912*a^13*b^5 - 552960*a^13*b^4 + 405504*a^13*b^3 - 147456*a^13*b^2 + 27648*a^13*b - 2304*a^13 + 2359296*a^12*b^8 - 2064384*a^12*b^7 - 1179648*a^12*b^6 + 1179648*a^12*b^5*d - 712704*a^12*b^5 - 2015232*a^12*b^4*d + 4141056*a^12*b^4 + 1351680*a^12*b^3*d - 3425280*a^12*b^3 - 430080*a^12*b^2*d + 1257984*a^12*b^2 + 55296*a^12*b*d - 237312*a^12*b + 21120*a^12 + 2359296*a^11*b^9 - 6193152*a^11*b^8 - 19169280*a^11*b^7 + 8257536*a^11*b^6*d + 43413504*a^11*b^6 - 24723456*a^11*b^5*d - 20410368*a^11*b^5 + 786432*a^11*b^4*d^2 + 27254784*a^11*b^4*d - 9744384*a^11*b^4 - 1081344*a^11*b^3*d^2 - 14653440*a^11*b^3*d + 12472320*a^11*b^3 + 638976*a^11*b^2*d^2 + 3941376*a^11*b^2*d - 4751616*a^11*b^2 - 221184*a^11*b*d^2 - 413184*a^11*b*d + 905472*a^11*b + 36864*a^11*d^2 - 6912*a^11*d - 86016*a^11 + 589824*a^10*b^10 - 1179648*a^10*b^9 - 38633472*a^10*b^8 + 10321920*a^10*b^7*d + 164364288*a^10*b^7 - 69648384*a^10*b^6*d - 209670144*a^10*b^6 + 2359296*a^10*b^5*d^2 + 136716288*a^10*b^5*d + 88780800*a^10*b^5 - 8896512*a^10*b^4*d^2 - 123002880*a^10*b^4*d + 20673024*a^10*b^4 + 9510912*a^10*b^3*d^2 + 57415680*a^10*b^3*d - 31640832*a^10*b^3 - 5246976*a^10*b^2*d^2 - 13228032*a^10*b^2*d + 11644800*a^10*b^2 + 1775616*a^10*b*d^2 + 944640*a^10*b*d - 2193600*a^10*b - 282624*a^10*d^2 + 80640*a^10*d + 218880*a^10 - 1474560*a^9*b^10 - 18284544*a^9*b^9 + 3538944*a^9*b^8*d + 164352000*a^9*b^8 - 50626560*a^9*b^7*d - 411807744*a^9*b^7 + 2162688*a^9*b^6*d^2 + 212213760*a^9*b^6*d + 401786880*a^9*b^6 - 15532032*a^9*b^5*d^2 - 342669312*a^9*b^5*d - 114287616*a^9*b^5 + 35512320*a^9*b^4*d^2 + 274059264*a^9*b^4*d - 71539200*a^9*b^4 - 33632256*a^9*b^3*d^2 - 114906624*a^9*b^3*d + 65176320*a^9*b^3 + 18733056*a^9*b^2*d^2 + 21724416*a^9*b^2*d - 21183360*a^9*b^2 - 6509568*a^9*b*d^2 - 142848*a^9*b*d + 3827712*a^9*b + 1007616*a^9*d^2 - 350784*a^9*d - 387888*a^9 + 294912*a^8*b^11 - 4423680*a^8*b^10 + 884736*a^8*b^9*d + 63184896*a^8*b^9 - 16613376*a^8*b^8*d - 287158272*a^8*b^8 + 589824*a^8*b^7*d^2 + 110665728*a^8*b^7*d + 518897664*a^8*b^7 - 8699904*a^8*b^6*d^2 - 346853376*a^8*b^6*d - 361176576*a^8*b^6 + 38117376*a^8*b^5*d^2 + 491698176*a^8*b^5*d - 22241280*a^8*b^5 - 71712768*a^8*b^4*d^2 - 360766464*a^8*b^4*d + 173535360*a^8*b^4 + 67670016*a^8*b^3*d^2 + 134221056*a^8*b^3*d - 102746112*a^8*b^3 - 40958976*a^8*b^2*d^2 - 16106880*a^8*b^2*d + 29110656*a^8*b^2 + 14848512*a^8*b*d^2 - 3635712*a^8*b*d - 4974192*a^8*b - 2221056*a^8*d^2 + 867456*a^8*d + 493752*a^8 - 294912*a^7*b^11 + 11882496*a^7*b^10 - 1720320*a^7*b^9*d - 79484928*a^7*b^9 + 25411584*a^7*b^8*d + 235769856*a^7*b^8 - 1671168*a^7*b^7*d^2 - 121030656*a^7*b^7*d - 279535104*a^7*b^7 + 13590528*a^7*b^6*d^2 + 321321984*a^7*b^6*d + 10699776*a^7*b^6 - 48328704*a^7*b^5*d^2 - 419478528*a^7*b^5*d + 275492736*a^7*b^5 + 88958976*a^7*b^4*d^2 + 283193856*a^7*b^4*d - 271336320*a^7*b^4 - 93594624*a^7*b^3*d^2 - 81814272*a^7*b^3*d + 122170560*a^7*b^3 + 63275520*a^7*b^2*d^2 - 7298112*a^7*b^2*d - 30698592*a^7*b^2 - 23357184*a^7*b*d^2 + 9388224*a^7*b*d + 4897920*a^7*b + 3310080*a^7*d^2 - 1404720*a^7*d - 456768*a^7 - 294912*a^6*b^12 + 1474560*a^6*b^11 - 14198784*a^6*b^10 + 516096*a^6*b^9*d + 42000384*a^6*b^9 + 147456*a^6*b^8*d^2 - 14008320*a^6*b^8*d - 41668608*a^6*b^8 + 1032192*a^6*b^7*d^2 + 55987200*a^6*b^7*d - 95685120*a^6*b^7 - 8171520*a^6*b^6*d^2 - 146322432*a^6*b^6*d + 333457152*a^6*b^6 + 33374208*a^6*b^5*d^2 + 185908224*a^6*b^5*d - 418106880*a^6*b^5 - 76114944*a^6*b^4*d^2 - 104734464*a^6*b^4*d + 276965088*a^6*b^4 + 97156608*a^6*b^3*d^2 - 2378304*a^6*b^3*d - 104925072*a^6*b^3 - 71266560*a^6*b^2*d^2 + 31019904*a^6*b^2*d + 23844048*a^6*b^2 + 25813632*a^6*b*d^2 - 12690144*a^6*b*d - 3513180*a^6*b - 3401472*a^6*d^2 + 1526256*a^6*d + 297960*a^6 + 811008*a^5*b^12 - 4306944*a^5*b^11 + 49152*a^5*b^10*d + 15403008*a^5*b^10 + 995328*a^5*b^9*d - 7113216*a^5*b^9 - 442368*a^5*b^8*d^2 - 2307072*a^5*b^8*d - 77197056*a^5*b^8 + 1548288*a^5*b^7*d^2 + 9606144*a^5*b^7*d + 242014848*a^5*b^7 - 2967552*a^5*b^6*d^2 - 2353920*a^5*b^6*d - 367227648*a^5*b^6 - 9464832*a^5*b^5*d^2 - 3795840*a^5*b^5*d + 329478720*a^5*b^5 + 47932416*a^5*b^4*d^2 - 21459648*a^5*b^4*d - 180927312*a^5*b^4 - 75870720*a^5*b^3*d^2 + 47433600*a^5*b^3*d + 60602208*a^5*b^3 + 57376128*a^5*b^2*d^2 - 34735344*a^5*b^2*d - 12509580*a^5*b^2 - 19831488*a^5*b*d^2 + 10566432*a^5*b*d + 1680480*a^5*b + 2391552*a^5*d^2 - 1099980*a^5*d - 126876*a^5 - 921600*a^4*b^12 + 5237760*a^4*b^11 - 122880*a^4*b^10*d - 14048256*a^4*b^10 - 768000*a^4*b^9*d + 1523712*a^4*b^9 + 552960*a^4*b^8*d^2 + 5872128*a^4*b^8*d + 64771968*a^4*b^8 - 3010560*a^4*b^7*d^2 - 23150592*a^4*b^7*d - 157461888*a^4*b^7 + 8150016*a^4*b^6*d^2 + 37972224*a^4*b^6*d + 197034816*a^4*b^6 - 3400704*a^4*b^5*d^2 - 41588544*a^4*b^5*d - 151462368*a^4*b^5 - 22517760*a^4*b^4*d^2 + 44037312*a^4*b^4*d + 73332696*a^4*b^4 + 42766848*a^4*b^3*d^2 - 39844080*a^4*b^3*d - 21922980*a^4*b^3 - 32017728*a^4*b^2*d^2 + 21501912*a^4*b^2*d + 4021260*a^4*b^2 + 10378464*a^4*b*d^2 - 5589000*a^4*b*d - 478200*a^4*b - 1123008*a^4*d^2 + 513072*a^4*d + 30960*a^4 + 552960*a^3*b^12 - 3265536*a^3*b^11 + 122880*a^3*b^10*d + 8216832*a^3*b^10 - 27648*a^3*b^9*d - 3384960*a^3*b^9 - 368640*a^3*b^8*d^2 - 2115072*a^3*b^8*d - 22089216*a^3*b^8 + 2193408*a^3*b^7*d^2 + 10177920*a^3*b^7*d + 52071840*a^3*b^7 - 5795328*a^3*b^6*d^2 - 18709440*a^3*b^6*d - 59073120*a^3*b^6 + 4215552*a^3*b^5*d^2 + 22043712*a^3*b^5*d + 40720872*a^3*b^5 + 7615104*a^3*b^4*d^2 - 21822816*a^3*b^4*d - 17568864*a^3*b^4 - 16509888*a^3*b^3*d^2 + 16983336*a^3*b^3*d + 4569252*a^3*b^3 + 11944608*a^3*b^2*d^2 - 8031120*a^3*b^2*d - 694284*a^3*b^2 - 3581616*a^3*b*d^2 + 1857474*a^3*b*d + 67440*a^3*b + 335568*a^3*d^2 - 147798*a^3*d - 3240*a^3 - 184320*a^2*b^12 + 1107456*a^2*b^11 - 61440*a^2*b^10*d - 2746752*a^2*b^10 + 207360*a^2*b^9*d + 1923072*a^2*b^9 + 138240*a^2*b^8*d^2 - 22272*a^2*b^8*d + 3524544*a^2*b^8 - 838656*a^2*b^7*d^2 - 1602240*a^2*b^7*d - 9180480*a^2*b^7 + 2117376*a^2*b^6*d^2 + 3777024*a^2*b^6*d + 9734952*a^2*b^6 - 1686528*a^2*b^5*d^2 - 5138688*a^2*b^5*d - 6057888*a^2*b^5 - 1717248*a^2*b^4*d^2 + 5425296*a^2*b^4*d + 2288748*a^2*b^4 + 4087872*a^2*b^3*d^2 - 4090452*a^2*b^3*d - 481368*a^2*b^3 - 2818080*a^2*b^2*d^2 + 1787556*a^2*b^2*d + 48600*a^2*b^2 + 768192*a^2*b*d^2 - 369192*a^2*b*d - 2880*a^2*b - 57600*a^2*d^2 + 23760*a^2*d + 32256*a*b^12 - 193920*a*b^11 + 15360*a*b^10*d + 474240*a*b^10 - 77568*a*b^9*d - 413280*a*b^9 - 27648*a*b^8*d^2 + 154560*a*b^8*d - 217344*a*b^8 + 167424*a*b^7*d^2 - 56064*a*b^7*d + 797304*a*b^7 - 405120*a*b^6*d^2 - 215280*a*b^6*d - 798492*a*b^6 + 328896*a*b^5*d^2 + 513312*a*b^5*d + 445836*a*b^5 + 226464*a*b^4*d^2 - 672876*a*b^4*d - 144720*a*b^4 - 580368*a*b^3*d^2 + 525318*a*b^3*d + 21840*a*b^3 + 377136*a*b^2*d^2 - 216906*a*b^2*d - 360*a*b^2 - 90720*a*b*d^2 + 39060*a*b*d + 4320*a*d^2 - 1620*a*d - 2304*b^12 + 13632*b^11 - 1536*b^10*d - 32256*b^10 + 9216*b^9*d + 29664*b^9 + 2304*b^8*d^2 - 23904*b^8*d + 2856*b^8 - 13824*b^7*d^2 + 30336*b^7*d - 28440*b^7 + 32256*b^6*d^2 - 17280*b^6*d + 26928*b^6 - 26208*b^5*d^2 - 10332*b^5*d - 14232*b^5 - 12960*b^4*d^2 + 31548*b^4*d + 4680*b^4 + 35712*b^3*d^2 - 27792*b^3*d - 720*b^3 - 21600*b^2*d^2 + 10980*b^2*d + 4320*b*d^2 - 1620*b*d) * hG + (-147456*a^11*b^5 + 276480*a^11*b^4 - 202752*a^11*b^3 + 73728*a^11*b^2 - 13824*a^11*b + 1152*a^11 - 589824*a^10*b^6 + 2199552*a^10*b^5 - 98304*a^10*b^4*d - 2789376*a^10*b^4 + 135168*a^10*b^3*d + 1666560*a^10*b^3 - 79872*a^10*b^2*d - 518400*a^10*b^2 + 27648*a^10*b*d + 86400*a^10*b - 4608*a^10*d - 7104*a^10 - 442368*a^9*b^7 + 3999744*a^9*b^6 - 245760*a^9*b^5*d - 9630720*a^9*b^5 + 970752*a^9*b^4*d + 9928704*a^9*b^4 - 1047552*a^9*b^3*d - 5097984*a^9*b^3 + 582144*a^9*b^2*d + 1375872*a^9*b^2 - 198912*a^9*b*d - 207168*a^9*b + 31872*a^9*d + 18240*a^9 + 1548288*a^8*b^7 - 196608*a^8*b^6*d - 9713664*a^8*b^6 + 1400832*a^8*b^5*d + 19212288*a^8*b^5 - 3330048*a^8*b^4*d - 17157120*a^8*b^4 + 3216384*a^8*b^3*d + 7580928*a^8*b^3 - 1840128*a^8*b^2*d - 1690752*a^8*b^2 + 656640*a^8*b*d + 222912*a^8*b - 102912*a^8*d - 24768*a^8 + 227328*a^7*b^8 - 49152*a^7*b^7*d - 2952192*a^7*b^7 + 688128*a^7*b^6*d + 12713472*a^7*b^6 - 2921472*a^7*b^5*d - 20725248*a^7*b^5 + 5718528*a^7*b^4*d + 15345408*a^7*b^4 - 5640192*a^7*b^3*d - 4952640*a^7*b^3 + 3609600*a^7*b^2*d + 460896*a^7*b^2 - 1358400*a^7*b*d + 5184*a^7*b + 205344*a^7*d + 13368*a^7 - 36864*a^6*b^9 - 344064*a^6*b^8 + 110592*a^6*b^7*d + 2423808*a^6*b^7 - 866304*a^6*b^6*d - 7445760*a^6*b^6 + 2992128*a^6*b^5*d + 8644608*a^6*b^5 - 5976576*a^6*b^4*d - 2557632*a^6*b^4 + 6905472*a^6*b^3*d - 2303232*a^6*b^3 - 5035968*a^6*b^2*d + 1793376*a^6*b^2 + 1922880*a^6*b*d - 369192*a^6*b - 272928*a^6*d + 12684*a^6 + 18432*a^5*b^10 - 24576*a^5*b^9 - 12288*a^5*b^8*d + 321024*a^5*b^8 - 15360*a^5*b^7*d - 221184*a^5*b^7 + 258048*a^5*b^6*d - 1562112*a^5*b^6 - 1413888*a^5*b^5*d + 6099264*a^5*b^5 + 4283136*a^5*b^4*d - 9554208*a^5*b^4 - 6375936*a^5*b^3*d + 7557840*a^5*b^3 + 5032512*a^5*b^2*d - 2986608*a^5*b^2 - 1862064*a^5*b*d + 520380*a^5*b + 242520*a^5*d - 26820*a^5 - 46080*a^4*b^10 + 199680*a^4*b^9 + 30720*a^4*b^8*d - 500736*a^4*b^8 - 161280*a^4*b^7*d - 684672*a^4*b^7 + 453120*a^4*b^6*d + 4956672*a^4*b^6 - 66816*a^4*b^5*d - 10041504*a^4*b^5 - 2237376*a^4*b^4*d + 10811472*a^4*b^4 + 4316160*a^4*b^3*d - 6667560*a^4*b^3 - 3456864*a^4*b^2*d + 2233476*a^4*b^2 + 1202736*a^4*b*d - 351720*a^4*b - 140688*a^4*d + 18528*a^4 + 46080*a^3*b^10 - 245760*a^3*b^9 - 30720*a^3*b^8*d + 561792*a^3*b^8 + 192000*a^3*b^7*d + 192576*a^3*b^7 - 546816*a^3*b^6*d - 2907552*a^3*b^6 + 449856*a^3*b^5*d + 5626608*a^3*b^5 + 844704*a^3*b^4*d - 5503008*a^3*b^4 - 1998720*a^3*b^3*d + 3043584*a^3*b^3 + 1557408*a^3*b^2*d - 909420*a^3*b^2 - 499980*a^3*b*d + 126120*a^3*b + 50790*a^3*d - 5880*a^3 - 23040*a^2*b^10 + 134400*a^2*b^9 + 15360*a^2*b^8*d - 319488*a^2*b^8 - 98304*a^2*b^7*d + 126720*a^2*b^7 + 264576*a^2*b^6*d + 744624*a^2*b^6 - 238848*a^2*b^5*d - 1572648*a^2*b^5 - 213504*a^2*b^4*d + 1481832*a^2*b^4 + 584952*a^2*b^3*d - 755904*a^2*b^3 - 433668*a^2*b^2*d + 199368*a^2*b^2 + 126000*a^2*b*d - 22320*a^2*b - 10320*a^2*d + 720*a^2 + 5760*a*b^10 - 35328*a*b^9 - 3840*a*b^8*d + 87840*a*b^8 + 24384*a*b^7*d - 72480*a*b^7 - 62208*a*b^6*d - 70584*a*b^6 + 56304*a*b^5*d + 209820*a*b^5 + 31248*a*b^4*d - 198696*a*b^4 - 96228*a*b^3*d + 93768*a*b^3 + 66930*a*b^2*d - 20760*a*b^2 - 17040*a*b*d + 1440*a*b + 900*a*d - 576*b^10 + 3648*b^9 + 384*b^8*d - 9408*b^8 - 2400*b^7*d + 10200*b^7 + 5856*b^6*d - 672*b^6 - 5232*b^5*d - 9552*b^5 - 1932*b^4*d + 9912*b^4 + 6720*b^3*d - 4320*b^3 - 4320*b^2*d + 720*b^2 + 900*b*d) * hH

lemma lead1_ne (a : ℝ) : -192*a^2 + 72*a - 12 ≠ 0 := by
  intro h; nlinarith [sq_nonneg (16 * a - 3)]

lemma natDeg1 (a : ℝ) : (P1.map (evalRingHom a)).natDegree = 8 := by
  have h : P1.map (evalRingHom a) = C (-24*a^9 + 220*a^8 - 890*a^7 + 1980*a^6 - 2540*a^5 + 1786*a^4 - 600*a^3 + 60*a^2) * X ^ 0 + C (48*a^9 - 432*a^8 + 1916*a^7 - 4646*a^6 + 6103*a^5 - 3364*a^4 - 104*a^3 + 640*a^2 - 60*a) * X ^ 1 + C (-192*a^8 + 928*a^7 - 2676*a^6 + 5998*a^5 - 12221*a^4 + 13344*a^3 - 6680*a^2 + 1080*a - 120) * X ^ 2 + C (384*a^8 - 3024*a^7 + 12408*a^6 - 27964*a^5 + 42872*a^4 - 38578*a^3 + 18448*a^2 - 3368*a + 440) * X ^ 3 + C (672*a^7 - 7920*a^6 + 27120*a^5 - 51472*a^4 + 49554*a^3 - 25094*a^2 + 4764*a - 658) * X ^ 4 + C (192*a^7 + 960*a^6 - 9936*a^5 + 31120*a^4 - 35844*a^3 + 20698*a^2 - 4137*a + 564) * X ^ 5 + C (768*a^6 - 1248*a^5 - 7008*a^4 + 12768*a^3 - 9788*a^2 + 2218*a - 301) * X ^ 6 + C (768*a^5 + 96*a^4 - 1632*a^3 + 2280*a^2 - 636*a + 92) * X ^ 7 + C (-192*a^2 + 72*a - 12) * X ^ 8 := by
    refine Polynomial.funext fun x => ?_
    simp [P1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [h]
  have := lead1_ne a
  compute_degree!
  intro h; exact this (by linarith)

lemma coprime_at_two : IsCoprime (P1.map (evalRingHom 2)) (P2.map (evalRingHom 2)) := by
  have h1 : P1.map (evalRingHom (2:ℝ)) = C (-432 : ℝ) * X ^ 0 + C (4968 : ℝ) * X ^ 1 + C (-23160 : ℝ) * X ^ 2 + C (55320 : ℝ) * X ^ 3 + C (-71650 : ℝ) * X ^ 4 + C (54314 : ℝ) * X ^ 5 + C (-35785 : ℝ) * X ^ 6 + C (20996 : ℝ) * X ^ 7 + C (-636 : ℝ) * X ^ 8 := by
    refine Polynomial.funext fun x => ?_
    simp [P1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    ring
  have h2 : P2.map (evalRingHom (2:ℝ)) = C (0 : ℝ) * X ^ 0 + C (-72 : ℝ) * X ^ 1 + C (708 : ℝ) * X ^ 2 + C (1944 : ℝ) * X ^ 3 + C (-25214 : ℝ) * X ^ 4 + C (55654 : ℝ) * X ^ 5 + C (-34400 : ℝ) * X ^ 6 + C (642 : ℝ) * X ^ 7 + C (-1660 : ℝ) * X ^ 8 + C (-72 : ℝ) * X ^ 9 := by
    refine Polynomial.funext fun x => ?_
    simp [P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    ring
  refine ⟨C (-1/432 : ℝ) * X ^ 0 + C (125718429955232634363592371255943122190921447/196402889858184407246335899868546809844838400 : ℝ) * X ^ 1 + C (-811834406247892412010273813116754421850334581/196402889858184407246335899868546809844838400 : ℝ) * X ^ 2 + C (-41906672644888130682450996782308789539722526443/1178417339149106443478015399211280859069030400 : ℝ) * X ^ 3 + C (116904905149559619197534159139720955492005607561/1178417339149106443478015399211280859069030400 : ℝ) * X ^ 4 + C (-7167567701704903305076072780486430553553448843/117841733914910644347801539921128085906903040 : ℝ) * X ^ 5 + C (454421965478915807080554788065125840016290257/392805779716368814492671799737093619689676800 : ℝ) * X ^ 6 + C (-1742482417489920381040513561963651232377150469/589208669574553221739007699605640429534515200 : ℝ) * X ^ 7 + C (-839679281409259852001877327043559786117251/6546762995272813574877863328951560328161280 : ℝ) * X ^ 8, C (-130946747625068561871307331553369715508550247/32733814976364067874389316644757801640806400 : ℝ) * X ^ 0 + C (1491490335958765418438820162319372277770764689/49100722464546101811583974967136702461209600 : ℝ) * X ^ 1 + C (-5815576164851177492544970651377516108671875337/65467629952728135748778633289515603281612800 : ℝ) * X ^ 2 + C (144101484277999785902058666373766616130653229819/1178417339149106443478015399211280859069030400 : ℝ) * X ^ 3 + C (-53746145193748099961682997759205231542506779899/589208669574553221739007699605640429534515200 : ℝ) * X ^ 4 + C (149671339455274833338806913862125207967809253551/2356834678298212886956030798422561718138060800 : ℝ) * X ^ 5 + C (-22036076214922286820582477157848555280356536473/589208669574553221739007699605640429534515200 : ℝ) * X ^ 6 + C (839679281409259852001877327043559786117251/741142980596922291495607169315270980546560 : ℝ) * X ^ 7, ?_⟩
  rw [h1, h2]
  refine Polynomial.funext fun x => ?_
  simp
  ring

lemma natDeg1_le (a : ℝ) : (P1.map (evalRingHom a)).natDegree ≤ 8 := (natDeg1 a).le

lemma natDeg2_le (a : ℝ) : (P2.map (evalRingHom a)).natDegree ≤ 9 := by
  simp only [P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
  compute_degree

lemma natDeg2_two : (P2.map (evalRingHom (2:ℝ))).natDegree = 9 := by
  simp only [P2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
    coe_evalRingHom, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_ofNat]
  norm_num
  compute_degree!

/-- The two large factors have finitely many common real zeros. -/
theorem finite_pairs : Set.Finite {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0} := by
  set R : ℝ[X] := resultant P1 P2 8 9 with hR
  have hmap : ∀ a : ℝ, R.eval a
      = resultant (P1.map (evalRingHom a)) (P2.map (evalRingHom a)) 8 9 := by
    intro a
    rw [resultant_map_map, hR, coe_evalRingHom]
  have hR0 : R ≠ 0 := by
    intro h
    have h2 := hmap 2
    rw [h, eval_zero, eq_comm, ← natDeg1 2, ← natDeg2_two, resultant_eq_zero_iff] at h2
    exact h2.2 coprime_at_two
  have hfst : ∀ a b : ℝ, r1 a b = 0 → r2 a b = 0 → R.IsRoot a := by
    intro a b h1 h2
    obtain ⟨p, q, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant
      (P1.map (evalRingHom a)) (P2.map (evalRingHom a)) (natDeg1_le a) (natDeg2_le a)
      (Or.inl (by norm_num))
    have := congrArg (Polynomial.eval b) h
    rw [eval_add, eval_mul, eval_mul, eval_P1, eval_P2, h1, h2, eval_C, ← hmap] at this
    simpa using this.symm
  have hne : ∀ a : ℝ, P1.map (evalRingHom a) ≠ 0 := by
    intro a h
    have := natDeg1 a
    rw [h, natDegree_zero] at this
    exact absurd this (by norm_num)
  refine Set.Finite.subset (s := ⋃ a ∈ {a | R.IsRoot a},
    (fun b => (a, b)) '' {b | (P1.map (evalRingHom a)).IsRoot b}) ?_ ?_
  · exact (finite_setOfPred_isRoot hR0).biUnion fun a _ => (finite_setOfPred_isRoot (hne a)).image _
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    refine Set.mem_biUnion (hfst a b h1 h2) ⟨b, ?_, rfl⟩
    show (P1.map (evalRingHom a)).eval b = 0
    rw [eval_P1]; exact h1

end FiniteStep

/-! ### Section 5c: Step 3 last case (all seven factors nonzero) and full `pair_classify` -/

private def CN (a b d : ℝ) : ℝ := 2*a*d - d + 2*(b^2 - a^2) - 6*a*b*(b - a)
private def EN (a b d : ℝ) : ℝ := -(12*a*b^4 - 12*a^2*b^3 - 12*a*b^2*d - 4*a*d^2 - 12*a*b^3 + 12*a^2*b^2 + 2*b^2*d + 14*a*b*d - 2*a^2*d + 2*d^2 - 2*b^3 + 6*a*b^2 - 4*a^2*b - 2*b*d - 2*a*d)
private def Ga (a b d : ℝ) : ℝ := 72*a^2*b^4 + 36*b^5 - 120*a*b^4 - 108*a^2*b^3 - 36*b^3*d - 48*b^4 + 168*a*b^3 + 36*a^2*b*d + 72*a^2*b^2 + 8*b*d^2 + 58*b^2*d + 28*b^3 + 16*a*d^2 - 36*a*b*d - 104*a*b^2 - 6*a^2*d - 12*a^2*b - 14*d^2 - 20*b*d + 4*a*d + 16*a*b + 4*d
private def Gb (a b d : ℝ) : ℝ := 96*a^3*b^3 + 180*a*b^4 - 240*a^2*b^3 - 108*a^3*b^2 - 60*b^4 - 108*a*b^2*d - 192*a*b^3 + 252*a^2*b^2 + 12*a^3*d + 48*a^3*b + 42*b^2*d + 64*b^3 + 8*a*d^2 + 116*a*b*d + 84*a*b^2 - 18*a^2*d - 104*a^2*b - 4*a^3 - 4*d^2 - 36*b*d - 24*b^2 - 20*a*d + 8*a^2 + 4*d
private def Gd (a b d : ℝ) : ℝ := -36*a*b^3 + 12*a^3*b + 14*b^3 + 16*a*b*d + 58*a*b^2 + 16*a^2*d - 18*a^2*b - 2*a^3 - 8*b*d - 18*b^2 - 28*a*d - 20*a*b + 2*a^2 + 10*d + 4*b + 4*a
private def ENa (a b d : ℝ) : ℝ := -12*b^4 + 24*a*b^3 + 12*b^2*d + 12*b^3 - 24*a*b^2 + 4*d^2 - 14*b*d - 6*b^2 + 4*a*d + 8*a*b + 2*d
private def ENb (a b d : ℝ) : ℝ := -48*a*b^3 + 36*a^2*b^2 + 24*a*b*d + 36*a*b^2 - 24*a^2*b - 4*b*d + 6*b^2 - 14*a*d - 12*a*b + 4*a^2 + 2*d
private def ENd (a b d : ℝ) : ℝ := 12*a*b^2 - 2*b^2 + 8*a*d - 14*a*b + 2*a^2 - 4*d + 2*b + 2*a

/-- Helper: partial derivative of a 3-variable polynomial `G` along a curve `t ↦ (A t, B t, D t)`. -/
private lemma hasDerivAt_G {A B D : ℝ → ℝ} {t dA dB dD : ℝ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hD : HasDerivAt D dD t) :
    HasDerivAt (fun s => G (A s) (B s) (D s))
      (Ga (A t) (B t) (D t) * dA + Gb (A t) (B t) (D t) * dB + Gd (A t) (B t) (D t) * dD) t := by
  have t1 := ((hA.fun_pow 3).const_mul 24).fun_mul (hB.fun_pow 4)
  have t2 := ((hA.fun_pow 3).const_mul 36).fun_mul (hB.fun_pow 3)
  have t3 := ((hA.fun_pow 3).const_mul 24).fun_mul (hB.fun_pow 2)
  have t4 := (((hA.fun_pow 3).const_mul 12).fun_mul hB).fun_mul hD
  have t5 := ((hA.fun_pow 3).const_mul 4).fun_mul hB
  have t6 := ((hA.fun_pow 3).const_mul 2).fun_mul hD
  have t7 := ((hA.fun_pow 2).const_mul 60).fun_mul (hB.fun_pow 4)
  have t8 := ((hA.fun_pow 2).const_mul 84).fun_mul (hB.fun_pow 3)
  have t9 := ((hA.fun_pow 2).const_mul 52).fun_mul (hB.fun_pow 2)
  have t10 := (((hA.fun_pow 2).const_mul 18).fun_mul hB).fun_mul hD
  have t11 := ((hA.fun_pow 2).const_mul 8).fun_mul hB
  have t12 := ((hA.fun_pow 2).const_mul 8).fun_mul (hD.fun_pow 2)
  have t13 := ((hA.fun_pow 2).const_mul 2).fun_mul hD
  have t14 := (hA.const_mul 36).fun_mul (hB.fun_pow 5)
  have t15 := (hA.const_mul 48).fun_mul (hB.fun_pow 4)
  have t16 := ((hA.const_mul 36).fun_mul (hB.fun_pow 3)).fun_mul hD
  have t17 := (hA.const_mul 28).fun_mul (hB.fun_pow 3)
  have t18 := ((hA.const_mul 58).fun_mul (hB.fun_pow 2)).fun_mul hD
  have t19 := ((hA.const_mul 8).fun_mul hB).fun_mul (hD.fun_pow 2)
  have t20 := ((hA.const_mul 20).fun_mul hB).fun_mul hD
  have t21 := (hA.const_mul 14).fun_mul (hD.fun_pow 2)
  have t22 := (hA.const_mul 4).fun_mul hD
  have t23 := (hB.fun_pow 5).const_mul 12
  have t24 := (hB.fun_pow 4).const_mul 16
  have t25 := ((hB.fun_pow 3).const_mul 14).fun_mul hD
  have t26 := (hB.fun_pow 3).const_mul 8
  have t27 := ((hB.fun_pow 2).const_mul 18).fun_mul hD
  have t28 := (hB.const_mul 4).fun_mul (hD.fun_pow 2)
  have t29 := (hB.const_mul 4).fun_mul hD
  have t30 := (hD.fun_pow 2).const_mul 5
  have hsum := ((((((((((((((((((((((((((((t1.fun_sub t2).fun_add t3).fun_add t4).fun_sub t5).fun_sub
    t6).fun_sub t7).fun_add t8).fun_sub t9).fun_sub t10).fun_add t11).fun_add t12).fun_add t13).fun_add
    t14).fun_sub t15).fun_sub t16).fun_add t17).fun_add t18).fun_add t19).fun_sub t20).fun_sub t21).fun_add
    t22).fun_sub t23).fun_add t24).fun_add t25).fun_sub t26).fun_sub t27).fun_sub t28).fun_add t29).fun_add t30
  have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [G])
  exact hsum'.congr_deriv (by dsimp only [Ga, Gb, Gd]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

/-- Helper: partial derivative of `EN` along a curve `t ↦ (A t, B t, D t)`. -/
private lemma hasDerivAt_EN {A B D : ℝ → ℝ} {t dA dB dD : ℝ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hD : HasDerivAt D dD t) :
    HasDerivAt (fun s => EN (A s) (B s) (D s))
      (ENa (A t) (B t) (D t) * dA + ENb (A t) (B t) (D t) * dB + ENd (A t) (B t) (D t) * dD) t := by
  have t1 := (hA.const_mul 12).fun_mul (hB.fun_pow 4)
  have t2 := ((hA.fun_pow 2).const_mul 12).fun_mul (hB.fun_pow 3)
  have t3 := ((hA.const_mul 12).fun_mul (hB.fun_pow 2)).fun_mul hD
  have t4 := (hA.const_mul 4).fun_mul (hD.fun_pow 2)
  have t5 := (hA.const_mul 12).fun_mul (hB.fun_pow 3)
  have t6 := ((hA.fun_pow 2).const_mul 12).fun_mul (hB.fun_pow 2)
  have t7 := ((hB.fun_pow 2).const_mul 2).fun_mul hD
  have t8 := ((hA.const_mul 14).fun_mul hB).fun_mul hD
  have t9 := ((hA.fun_pow 2).const_mul 2).fun_mul hD
  have t10 := (hD.fun_pow 2).const_mul 2
  have t11 := (hB.fun_pow 3).const_mul 2
  have t12 := (hA.const_mul 6).fun_mul (hB.fun_pow 2)
  have t13 := ((hA.fun_pow 2).const_mul 4).fun_mul hB
  have t14 := (hB.const_mul 2).fun_mul hD
  have t15 := (hA.const_mul 2).fun_mul hD
  have hsum := ((((((((((((((t1.fun_sub t2).fun_sub t3).fun_sub t4).fun_sub t5).fun_add t6).fun_add
    t7).fun_add t8).fun_sub t9).fun_add t10).fun_sub t11).fun_add t12).fun_sub t13).fun_sub t14).fun_sub t15).fun_neg
  have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [EN])
  exact hsum'.congr_deriv (by dsimp only [ENa, ENb, ENd]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

private lemma alg_E_rel {a b d z e : ℝ} (hz : z ≠ 0) (h2b : 2 * b - 1 ≠ 0)
    (heq :
      (2 * (CN a b d / (2 * b - 1)) - b * (CN a b d / (2 * b - 1))) / z * (2 * b - 1) +
        (CN a b d / (2 * b - 1)) * (2 * ((b + d - b ^ 2) / z) - 0) =
      2 * ((a - a * b) / z) * d + 2 * a * ((2 * d + e - b * d) / z) - (2 * d + e - b * d) / z +
        2 * (2 * b * ((b + d - b ^ 2) / z) - 2 * a * ((a - a * b) / z)) -
        ((6 * ((a - a * b) / z) * b + 6 * a * ((b + d - b ^ 2) / z)) * (b - a) +
          6 * a * b * ((b + d - b ^ 2) / z - (a - a * b) / z))) :
    e * (2 * a - 1) * (2 * b - 1) = EN a b d := by
  field_simp [hz, h2b] at heq
  dsimp only [CN, EN] at heq ⊢
  linear_combination -heq

private lemma alg_G_zero {a b d z : ℝ} (hz : z ≠ 0) (h2a : 2 * a - 1 ≠ 0) (h2b : 2 * b - 1 ≠ 0)
    (hab : a ≠ b)
    (heq :
      (((3 * (EN a b d / ((2 * a - 1) * (2 * b - 1))) - a * (EN a b d / ((2 * a - 1) * (2 * b - 1)))) / z *
            (2 * a - 1) +
          (EN a b d / ((2 * a - 1) * (2 * b - 1))) * (2 * ((a + CN a b d / (2 * b - 1) - a ^ 2) / z) - 0)) *
          (2 * b - 1) +
        (EN a b d / ((2 * a - 1) * (2 * b - 1))) * (2 * a - 1) * (2 * ((b - a * b) / z) - 0)) =
      ENa a b d * ((a + CN a b d / (2 * b - 1) - a ^ 2) / z) +
        ENb a b d * ((b - a * b) / z) + ENd a b d * ((2 * d - a * d) / z)) :
    G a b d = 0 := by
  have hkey : 2 * (b - a) * G a b d = 0 := by
    field_simp [hz, h2a, h2b] at heq
    dsimp only [CN, EN, ENa, ENb, ENd, G] at heq ⊢
    linear_combination heq
  exact (mul_eq_zero.mp hkey).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm))

private lemma alg_H1_zero {a b d z : ℝ} (hz : z ≠ 0) (h2b : 2 * b - 1 ≠ 0)
    (hG0 : G a b d = 0)
    (heq :
      Ga a b d * ((a + CN a b d / (2 * b - 1) - a ^ 2) / z) +
        Gb a b d * ((b - a * b) / z) + Gd a b d * ((2 * d - a * d) / z) = 0) :
    H1 a b d = 0 := by
  have hmul : (Ga a b d * ((a + CN a b d / (2 * b - 1) - a ^ 2) / z) +
        Gb a b d * ((b - a * b) / z) + Gd a b d * ((2 * d - a * d) / z)) * (z * (2 * b - 1)) = 0 := by
    rw [heq, zero_mul]
  have hclear :
      Ga a b d * (a * (2 * b - 1) + CN a b d - a ^ 2 * (2 * b - 1)) +
        Gb a b d * (b * (2 * b - 1) - a * b * (2 * b - 1)) +
        Gd a b d * (2 * d * (2 * b - 1) - a * d * (2 * b - 1)) = 0 := by
    rw [← hmul]; field_simp [hz, h2b]
  dsimp only [Ga, Gb, Gd, CN, H1] at hclear ⊢
  dsimp only [G] at hG0
  linear_combination hclear + (-3 + 7 * a) * (2 * b - 1) * hG0

private lemma alg_H2_zero {a b d z : ℝ} (hz : z ≠ 0) (h2a : 2 * a - 1 ≠ 0) (h2b : 2 * b - 1 ≠ 0)
    (hG0 : G a b d = 0)
    (heq :
      Ga a b d * ((a - a * b) / z) +
        Gb a b d * ((b + d - b ^ 2) / z) +
        Gd a b d * ((2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d) / z) = 0) :
    H2 a b d = 0 := by
  have hmul : (Ga a b d * ((a - a * b) / z) +
        Gb a b d * ((b + d - b ^ 2) / z) +
        Gd a b d * ((2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d) / z)) *
        (z * (2 * a - 1) * (2 * b - 1)) = 0 := by
    rw [heq, zero_mul]
  have hclear :
      Ga a b d * ((a - a * b) * (2 * a - 1) * (2 * b - 1)) +
        Gb a b d * ((b + d - b ^ 2) * (2 * a - 1) * (2 * b - 1)) +
        Gd a b d * ((2 * d - b * d) * (2 * a - 1) * (2 * b - 1) + EN a b d) = 0 := by
    rw [← hmul]
    have h2a' : 2 * a - 1 ≠ 0 := h2a
    have h2b' : 2 * b - 1 ≠ 0 := h2b
    have hden : (2 * a - 1) * (2 * b - 1) ≠ 0 := mul_ne_zero h2a' h2b'
    have h1 : (Ga a b d * ((a - a * b) / z) + Gb a b d * ((b + d - b ^ 2) / z) +
          Gd a b d * ((2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d) / z)) *
        (z * (2 * a - 1) * (2 * b - 1)) =
        Ga a b d * ((a - a * b) * (2 * a - 1) * (2 * b - 1)) +
          Gb a b d * ((b + d - b ^ 2) * (2 * a - 1) * (2 * b - 1)) +
          Gd a b d * ((2 * d - b * d) * (2 * a - 1) * (2 * b - 1) +
            EN a b d / ((2 * a - 1) * (2 * b - 1)) * ((2 * a - 1) * (2 * b - 1))) := by
      have hz_cancel : ∀ x : ℝ, (x / z) * z = x := fun x => div_mul_cancel₀ x hz
      calc (Ga a b d * ((a - a * b) / z) + Gb a b d * ((b + d - b ^ 2) / z) +
              Gd a b d * ((2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d) / z)) *
              (z * (2 * a - 1) * (2 * b - 1))
          = (Ga a b d * (((a - a * b) / z) * z) + Gb a b d * (((b + d - b ^ 2) / z) * z) +
              Gd a b d * (((2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d) / z) * z)) *
              ((2 * a - 1) * (2 * b - 1)) := by ring
        _ = (Ga a b d * (a - a * b) + Gb a b d * (b + d - b ^ 2) +
              Gd a b d * (2 * d + EN a b d / ((2 * a - 1) * (2 * b - 1)) - b * d)) *
              ((2 * a - 1) * (2 * b - 1)) := by simp only [hz_cancel]
        _ = _ := by ring
    rw [h1, div_mul_cancel₀ _ hden]
  dsimp only [Ga, Gb, Gd, EN, H2] at hclear ⊢
  dsimp only [G] at hG0
  linear_combination hclear + (-3 + 7 * b) * (2 * a - 1) * (2 * b - 1) * hG0

private lemma alg_fac1 {a b : ℝ} :
    18432*a^6*b^7 - 36864*a^6*b^6 + 27648*a^6*b^5 - 9216*a^6*b^4 + 1152*a^6*b^3 - 36864*a^5*b^7 + 50688*a^5*b^6 - 11520*a^5*b^5 - 12672*a^5*b^4 + 7488*a^5*b^3 - 1152*a^5*b^2 + 27648*a^4*b^7 - 11520*a^4*b^6 - 38016*a^4*b^5 + 39744*a^4*b^4 - 14112*a^4*b^3 + 1728*a^4*b^2 - 9216*a^3*b^7 - 12672*a^3*b^6 + 39744*a^3*b^5 - 29088*a^3*b^4 + 8496*a^3*b^3 - 864*a^3*b^2 + 1152*a^2*b^7 + 7488*a^2*b^6 - 14112*a^2*b^5 + 8496*a^2*b^4 - 2016*a^2*b^3 + 144*a^2*b^2 - 1152*a*b^6 + 1728*a*b^5 - 864*a*b^4 + 144*a*b^3 =
    144 * a * b ^ 2 * (2 * a - 1) ^ 3 * (2 * b - 1) ^ 3 * (a * b - 1) * (2 * a * b - a - b) := by
  ring

private lemma alg_fac2 {a b : ℝ} :
    -73728*a^8*b^7 + 184320*a^8*b^6 - 184320*a^8*b^5 + 92160*a^8*b^4 - 23040*a^8*b^3 + 2304*a^8*b^2 + 184320*a^7*b^7 - 368640*a^7*b^6 + 239616*a^7*b^5 - 18432*a^7*b^4 - 43776*a^7*b^3 + 18432*a^7*b^2 - 2304*a^7*b - 184320*a^6*b^7 + 239616*a^6*b^6 + 55296*a^6*b^5 - 248832*a^6*b^4 + 163584*a^6*b^3 - 44928*a^6*b^2 + 4608*a^6*b + 92160*a^5*b^7 - 18432*a^5*b^6 - 248832*a^5*b^5 + 313344*a^5*b^4 - 160128*a^5*b^3 + 38016*a^5*b^2 - 3456*a^5*b - 23040*a^4*b^7 - 43776*a^4*b^6 + 163584*a^4*b^5 - 160128*a^4*b^4 + 71136*a^4*b^3 - 14832*a^4*b^2 + 1152*a^4*b + 2304*a^3*b^7 + 18432*a^3*b^6 - 44928*a^3*b^5 + 38016*a^3*b^4 - 14832*a^3*b^3 + 2592*a^3*b^2 - 144*a^3*b - 2304*a^2*b^6 + 4608*a^2*b^5 - 3456*a^2*b^4 + 1152*a^2*b^3 - 144*a^2*b^2 =
    -144 * a ^ 2 * b * (2 * a - 1) ^ 4 * (2 * b - 1) ^ 4 * (a * b - 1) * (2 * a * b - a - b) := by
  ring

set_option maxHeartbeats 800000 in
/-- Case where all seven factors `A, B, A-B, AB-1, 2AB-A-B, 2A-1, 2B-1` are nowhere zero
    on a convex open box `I × J`: impossible by `Finite.lean`. -/
lemma pair_case_all_nonzero {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hz : ∀ x ∈ I, ∀ y ∈ J, x + y ≠ 0)
    (hM : ∀ x ∈ I, ∀ y ∈ J,
      M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
        (deriv (deriv u) x) (deriv (deriv v) y) = 0)
    (hA0 : ∀ x ∈ I, ∀ y ∈ J, (x + y) * deriv u x / (u x + v y) ≠ 0)
    (hB0 : ∀ x ∈ I, ∀ y ∈ J, (x + y) * deriv v y / (u x + v y) ≠ 0)
    (hAB_ne : ∀ x ∈ I, ∀ y ∈ J, (x + y) * deriv u x / (u x + v y) ≠ (x + y) * deriv v y / (u x + v y))
    (hAB1 : ∀ x ∈ I, ∀ y ∈ J,
      ((x + y) * deriv u x / (u x + v y)) * ((x + y) * deriv v y / (u x + v y)) - 1 ≠ 0)
    (h2AB : ∀ x ∈ I, ∀ y ∈ J,
      2 * ((x + y) * deriv u x / (u x + v y)) * ((x + y) * deriv v y / (u x + v y)) -
        (x + y) * deriv u x / (u x + v y) - (x + y) * deriv v y / (u x + v y) ≠ 0)
    (h2A1 : ∀ x ∈ I, ∀ y ∈ J, 2 * ((x + y) * deriv u x / (u x + v y)) - 1 ≠ 0)
    (h2B1 : ∀ x ∈ I, ∀ y ∈ J, 2 * ((x + y) * deriv v y / (u x + v y)) - 1 ≠ 0) :
    False := by
  let A : ℝ → ℝ → ℝ := fun x y => (x + y) * deriv u x / (u x + v y)
  let B : ℝ → ℝ → ℝ := fun x y => (x + y) * deriv v y / (u x + v y)
  let C : ℝ → ℝ → ℝ := fun x y => (x + y) ^ 2 * deriv (deriv u) x / (u x + v y)
  let D : ℝ → ℝ → ℝ := fun x y => (x + y) ^ 2 * deriv (deriv v) y / (u x + v y)
  let E : ℝ → ℝ → ℝ := fun x y => (x + y) ^ 3 * deriv (deriv (deriv v)) y / (u x + v y)
  -- Regularity of u', u'', v', v'', v'''
  have hdu_cd : ∀ x ∈ I, ContDiffAt ℝ 4 (deriv u) x := fun x hx =>
    ((hu.contDiffAt (hI_open.mem_nhds hx)).fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
  have hdu2_cd : ∀ x ∈ I, ContDiffAt ℝ 3 (deriv (deriv u)) x := fun x hx =>
    ((hdu_cd x hx).fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hdv_cd : ∀ y ∈ J, ContDiffAt ℝ 4 (deriv v) y := fun y hy =>
    ((hv.contDiffAt (hJ_open.mem_nhds hy)).fderiv_right (m := 4) (by norm_num)).clm_apply contDiffAt_const
  have hdv2_cd : ∀ y ∈ J, ContDiffAt ℝ 3 (deriv (deriv v)) y := fun y hy =>
    ((hdv_cd y hy).fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hdv3_cd : ∀ y ∈ J, ContDiffAt ℝ 2 (deriv (deriv (deriv v))) y := fun y hy =>
    ((hdv2_cd y hy).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  -- x-derivatives of A, B, D and y-derivatives of A, B, C, D
  have hAx : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun t => A t y) ((A x y + C x y - A x y ^ 2) / (x + y)) x := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hu1 := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hu2 := ((hdu_cd x hx).differentiableAt (by norm_num)).hasDerivAt
    have hd := (((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).fun_mul hu2).fun_div
      (hu1.fun_add (hasDerivAt_const x (v y))) hUne
    exact hd.congr_deriv (by dsimp [A, C]; simp; field_simp)
  have hBx : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun t => B t y) ((B x y - A x y * B x y) / (x + y)) x := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hu1 := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hd := (((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).mul_const (deriv v y)).fun_div
      (hu1.fun_add (hasDerivAt_const x (v y))) hUne
    exact hd.congr_deriv (by dsimp [A, B]; simp; field_simp)
  have hDx : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun t => D t y) ((2 * D x y - A x y * D x y) / (x + y)) x := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hu1 := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hd := ((((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).fun_pow 2).mul_const
      (deriv (deriv v) y)).fun_div (hu1.fun_add (hasDerivAt_const x (v y))) hUne
    exact hd.congr_deriv (by dsimp [A, D]; simp; field_simp)
  have hEx : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun t => E t y) ((3 * E x y - A x y * E x y) / (x + y)) x := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hu1 := ((hu.contDiffAt (hI_open.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hd := ((((hasDerivAt_id x).fun_add (hasDerivAt_const x y)).fun_pow 3).mul_const
      (deriv (deriv (deriv v)) y)).fun_div (hu1.fun_add (hasDerivAt_const x (v y))) hUne
    exact hd.congr_deriv (by dsimp [A, E]; simp; field_simp)
  have hAy : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun s => A x s) ((A x y - A x y * B x y) / (x + y)) y := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hv1 := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hd := (((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).mul_const (deriv u x)).fun_div
      ((hasDerivAt_const y (u x)).fun_add hv1) hUne
    exact hd.congr_deriv (by dsimp [A, B]; simp; field_simp)
  have hBy : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun s => B x s) ((B x y + D x y - B x y ^ 2) / (x + y)) y := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hv1 := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hv2 := ((hdv_cd y hy).differentiableAt (by norm_num)).hasDerivAt
    have hd := (((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).fun_mul hv2).fun_div
      ((hasDerivAt_const y (u x)).fun_add hv1) hUne
    exact hd.congr_deriv (by dsimp [B, D]; simp; field_simp)
  have hCy : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun s => C x s) ((2 * C x y - B x y * C x y) / (x + y)) y := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hv1 := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hd := ((((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).fun_pow 2).mul_const
      (deriv (deriv u) x)).fun_div ((hasDerivAt_const y (u x)).fun_add hv1) hUne
    exact hd.congr_deriv (by dsimp [B, C]; simp; field_simp)
  have hDy : ∀ x ∈ I, ∀ y ∈ J,
      HasDerivAt (fun s => D x s) ((2 * D x y + E x y - B x y * D x y) / (x + y)) y := fun x hx y hy => by
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hv1 := ((hv.contDiffAt (hJ_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have hv3 := ((hdv2_cd y hy).differentiableAt (by norm_num)).hasDerivAt
    have hd := ((((hasDerivAt_const y x).fun_add (hasDerivAt_id y)).fun_pow 2).fun_mul hv3).fun_div
      ((hasDerivAt_const y (u x)).fun_add hv1) hUne
    exact hd.congr_deriv (by dsimp [B, D, E]; simp; field_simp)
  -- Step (i): M = 0 gives C * (2B - 1) = CN(A, B, D)
  have hC_rel : ∀ x ∈ I, ∀ y ∈ J, C x y * (2 * B x y - 1) = CN (A x y) (B x y) (D x y) := by
    intro x hx y hy
    have hUne := ne_of_gt (hU x hx y hy); have hzne := hz x hx y hy
    have hm := hM x hx y hy
    simp only [M_expr] at hm
    dsimp [A, B, C, D, CN]
    field_simp
    linear_combination hm
  -- Step (ii): differentiating C*(2B-1) = CN(A,B,D) in y gives E*(2A-1)*(2B-1) = EN(A,B,D)
  have hE_rel : ∀ x ∈ I, ∀ y ∈ J,
      E x y * (2 * A x y - 1) * (2 * B x y - 1) = EN (A x y) (B x y) (D x y) := by
    intro x hx y hy
    have hzne := hz x hx y hy
    have hL := (hCy x hx y hy).fun_mul (((hBy x hx y hy).const_mul 2).fun_sub (hasDerivAt_const y 1))
    have hR := (((((hAy x hx y hy).const_mul 2).fun_mul (hDy x hx y hy)).fun_sub (hDy x hx y hy)).fun_add
      ((((hBy x hx y hy).fun_pow 2).fun_sub ((hAy x hx y hy).fun_pow 2)).const_mul 2)).fun_sub
      ((((hAy x hx y hy).const_mul 6).fun_mul (hBy x hx y hy)).fun_mul
        ((hBy x hx y hy).fun_sub (hAy x hx y hy)))
    have hR' := hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [CN])
    have heq := (hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun s hs => (hC_rel x hx s hs).symm)).unique hR'
    have h2B := h2B1 x hx y hy
    have hCval : C x y = CN (A x y) (B x y) (D x y) / (2 * B x y - 1) := by
      rw [eq_div_iff h2B]; exact hC_rel x hx y hy
    rw [hCval] at heq
    exact alg_E_rel hzne h2B (by simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using heq)
  -- Step (iii): differentiating E*(2A-1)*(2B-1) = EN(A,B,D) in x gives G(A,B,D) = 0
  have hG_zero : ∀ x ∈ I, ∀ y ∈ J, G (A x y) (B x y) (D x y) = 0 := by
    intro x hx y hy
    have hzne := hz x hx y hy
    have h2A := h2A1 x hx y hy; have h2B := h2B1 x hx y hy
    have hL := ((hEx x hx y hy).fun_mul (((hAx x hx y hy).const_mul 2).fun_sub (hasDerivAt_const x 1))).fun_mul
      (((hBx x hx y hy).const_mul 2).fun_sub (hasDerivAt_const x 1))
    have hR := hasDerivAt_EN (hAx x hx y hy) (hBx x hx y hy) (hDx x hx y hy)
    have heq := (hL.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hx) fun t ht => (hE_rel t ht y hy).symm)).unique hR
    have hCval : C x y = CN (A x y) (B x y) (D x y) / (2 * B x y - 1) := by
      rw [eq_div_iff h2B]; exact hC_rel x hx y hy
    have hEval : E x y = EN (A x y) (B x y) (D x y) / ((2 * A x y - 1) * (2 * B x y - 1)) := by
      rw [eq_div_iff (mul_ne_zero h2A h2B)]; linarith [hE_rel x hx y hy]
    rw [hCval, hEval] at heq
    exact alg_G_zero hzne h2A h2B (hAB_ne x hx y hy) heq
  -- Step (iv): differentiating G(A,B,D) = 0 in x and y gives H1 = 0 and H2 = 0
  have hH1_zero : ∀ x ∈ I, ∀ y ∈ J, H1 (A x y) (B x y) (D x y) = 0 := by
    intro x hx y hy
    have hzne := hz x hx y hy; have h2B := h2B1 x hx y hy
    have hd := hasDerivAt_G (hAx x hx y hy) (hBx x hx y hy) (hDx x hx y hy)
    have heq := (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hx) fun t ht => (hG_zero t ht y hy).symm)).unique
      (hasDerivAt_const x 0)
    have hCval : C x y = CN (A x y) (B x y) (D x y) / (2 * B x y - 1) := by
      rw [eq_div_iff h2B]; exact hC_rel x hx y hy
    rw [hCval] at heq
    exact alg_H1_zero hzne h2B (hG_zero x hx y hy) heq
  have hH2_zero : ∀ x ∈ I, ∀ y ∈ J, H2 (A x y) (B x y) (D x y) = 0 := by
    intro x hx y hy
    have hzne := hz x hx y hy; have h2A := h2A1 x hx y hy; have h2B := h2B1 x hx y hy
    have hd := hasDerivAt_G (hAy x hx y hy) (hBy x hx y hy) (hDy x hx y hy)
    have heq := (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun s hs => (hG_zero x hx s hs).symm)).unique
      (hasDerivAt_const y 0)
    have hEval : E x y = EN (A x y) (B x y) (D x y) / ((2 * A x y - 1) * (2 * B x y - 1)) := by
      rw [eq_div_iff (mul_ne_zero h2A h2B)]; linarith [hE_rel x hx y hy]
    rw [hEval] at heq
    exact alg_H2_zero hzne h2A h2B (hG_zero x hx y hy) heq
  -- Step (v): large1, large2 give r1(A,B) = 0 and r2(A,B) = 0 on I × J
  have hr12 : ∀ x ∈ I, ∀ y ∈ J, r1 (A x y) (B x y) = 0 ∧ r2 (A x y) (B x y) = 0 := by
    intro x hx y hy
    have hl1 := large1 (A x y) (B x y) (D x y) (hG_zero x hx y hy) (hH1_zero x hx y hy)
    have hl2 := large2 (A x y) (B x y) (D x y) (hG_zero x hx y hy) (hH2_zero x hx y hy)
    have hfac1 : 18432*(A x y)^6*(B x y)^7 - 36864*(A x y)^6*(B x y)^6 + 27648*(A x y)^6*(B x y)^5 - 9216*(A x y)^6*(B x y)^4 + 1152*(A x y)^6*(B x y)^3 - 36864*(A x y)^5*(B x y)^7 + 50688*(A x y)^5*(B x y)^6 - 11520*(A x y)^5*(B x y)^5 - 12672*(A x y)^5*(B x y)^4 + 7488*(A x y)^5*(B x y)^3 - 1152*(A x y)^5*(B x y)^2 + 27648*(A x y)^4*(B x y)^7 - 11520*(A x y)^4*(B x y)^6 - 38016*(A x y)^4*(B x y)^5 + 39744*(A x y)^4*(B x y)^4 - 14112*(A x y)^4*(B x y)^3 + 1728*(A x y)^4*(B x y)^2 - 9216*(A x y)^3*(B x y)^7 - 12672*(A x y)^3*(B x y)^6 + 39744*(A x y)^3*(B x y)^5 - 29088*(A x y)^3*(B x y)^4 + 8496*(A x y)^3*(B x y)^3 - 864*(A x y)^3*(B x y)^2 + 1152*(A x y)^2*(B x y)^7 + 7488*(A x y)^2*(B x y)^6 - 14112*(A x y)^2*(B x y)^5 + 8496*(A x y)^2*(B x y)^4 - 2016*(A x y)^2*(B x y)^3 + 144*(A x y)^2*(B x y)^2 - 1152*(A x y)*(B x y)^6 + 1728*(A x y)*(B x y)^5 - 864*(A x y)*(B x y)^4 + 144*(A x y)*(B x y)^3 ≠ 0 := by
      rw [alg_fac1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hA0 x hx y hy)) (pow_ne_zero 2 (hB0 x hx y hy)))
        (pow_ne_zero 3 (h2A1 x hx y hy))) (pow_ne_zero 3 (h2B1 x hx y hy)))
        (hAB1 x hx y hy)) (h2AB x hx y hy)
    have hfac2 : -73728*(A x y)^8*(B x y)^7 + 184320*(A x y)^8*(B x y)^6 - 184320*(A x y)^8*(B x y)^5 + 92160*(A x y)^8*(B x y)^4 - 23040*(A x y)^8*(B x y)^3 + 2304*(A x y)^8*(B x y)^2 + 184320*(A x y)^7*(B x y)^7 - 368640*(A x y)^7*(B x y)^6 + 239616*(A x y)^7*(B x y)^5 - 18432*(A x y)^7*(B x y)^4 - 43776*(A x y)^7*(B x y)^3 + 18432*(A x y)^7*(B x y)^2 - 2304*(A x y)^7*(B x y) - 184320*(A x y)^6*(B x y)^7 + 239616*(A x y)^6*(B x y)^6 + 55296*(A x y)^6*(B x y)^5 - 248832*(A x y)^6*(B x y)^4 + 163584*(A x y)^6*(B x y)^3 - 44928*(A x y)^6*(B x y)^2 + 4608*(A x y)^6*(B x y) + 92160*(A x y)^5*(B x y)^7 - 18432*(A x y)^5*(B x y)^6 - 248832*(A x y)^5*(B x y)^5 + 313344*(A x y)^5*(B x y)^4 - 160128*(A x y)^5*(B x y)^3 + 38016*(A x y)^5*(B x y)^2 - 3456*(A x y)^5*(B x y) - 23040*(A x y)^4*(B x y)^7 - 43776*(A x y)^4*(B x y)^6 + 163584*(A x y)^4*(B x y)^5 - 160128*(A x y)^4*(B x y)^4 + 71136*(A x y)^4*(B x y)^3 - 14832*(A x y)^4*(B x y)^2 + 1152*(A x y)^4*(B x y) + 2304*(A x y)^3*(B x y)^7 + 18432*(A x y)^3*(B x y)^6 - 44928*(A x y)^3*(B x y)^5 + 38016*(A x y)^3*(B x y)^4 - 14832*(A x y)^3*(B x y)^3 + 2592*(A x y)^3*(B x y)^2 - 144*(A x y)^3*(B x y) - 2304*(A x y)^2*(B x y)^6 + 4608*(A x y)^2*(B x y)^5 - 3456*(A x y)^2*(B x y)^4 + 1152*(A x y)^2*(B x y)^3 - 144*(A x y)^2*(B x y)^2 ≠ 0 := by
      rw [alg_fac2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (pow_ne_zero 2 (hA0 x hx y hy))) (hB0 x hx y hy))
        (pow_ne_zero 4 (h2A1 x hx y hy))) (pow_ne_zero 4 (h2B1 x hx y hy)))
        (hAB1 x hx y hy)) (h2AB x hx y hy)
    exact ⟨(mul_eq_zero.mp hl1).resolve_left hfac1, (mul_eq_zero.mp hl2).resolve_left hfac2⟩
  -- Step (vi): finite_pairs implies A is constant on I × J (hence A = 1, B = 1, contradiction!)
  have hfin := finite_pairs
  obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
  have hA_fin : Set.Finite (Prod.fst '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0}) :=
    hfin.image Prod.fst
  have hB_fin : Set.Finite (Prod.snd '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0}) :=
    hfin.image Prod.snd
  have hsub_of_fin_preconn : ∀ {S T : Set ℝ}, S.Finite → T ⊆ S → IsPreconnected T → T.Subsingleton := by
    intro S T hS hTS hT x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.Icc_infinite hlt (hS.subset ((hT.Icc_subset hx hy).trans hTS))
    · exact Set.Icc_infinite hgt (hS.subset ((hT.Icc_subset hy hx).trans hTS))
  have hA_const_x : ∀ y ∈ J, ∀ x ∈ I, A x y = A x₀ y := fun y hy x hx => by
    have hconn : IsPreconnected (I) := hI_conv.isPreconnected
    have himg : IsPreconnected ((fun t => A t y) '' I) :=
      hconn.image _ (fun t ht => (hAx t ht y hy).continuousAt.continuousWithinAt)
    have hsub : ((fun t => A t y) '' I) ⊆ Prod.fst '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0} := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(A t y, B t y), hr12 t ht y hy, rfl⟩
    exact hsub_of_fin_preconn hA_fin hsub himg ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
  have hA_const_y : ∀ x ∈ I, ∀ y ∈ J, A x y = A x y₀ := fun x hx y hy => by
    have hconn : IsPreconnected J := hJ_conv.isPreconnected
    have himg : IsPreconnected ((fun s => A x s) '' J) :=
      hconn.image _ (fun s hs => (hAy x hx s hs).continuousAt.continuousWithinAt)
    have hsub : ((fun s => A x s) '' J) ⊆ Prod.fst '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0} := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨(A x s, B x s), hr12 x hx s hs, rfl⟩
    exact hsub_of_fin_preconn hA_fin hsub himg ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩
  have hB_const_x : ∀ y ∈ J, ∀ x ∈ I, B x y = B x₀ y := fun y hy x hx => by
    have hconn : IsPreconnected I := hI_conv.isPreconnected
    have himg : IsPreconnected ((fun t => B t y) '' I) :=
      hconn.image _ (fun t ht => (hBx t ht y hy).continuousAt.continuousWithinAt)
    have hsub : ((fun t => B t y) '' I) ⊆ Prod.snd '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0} := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(A t y, B t y), hr12 t ht y hy, rfl⟩
    exact hsub_of_fin_preconn hB_fin hsub himg ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
  have hB_const_y : ∀ x ∈ I, ∀ y ∈ J, B x y = B x y₀ := fun x hx y hy => by
    have hconn : IsPreconnected J := hJ_conv.isPreconnected
    have himg : IsPreconnected ((fun s => B x s) '' J) :=
      hconn.image _ (fun s hs => (hBy x hx s hs).continuousAt.continuousWithinAt)
    have hsub : ((fun s => B x s) '' J) ⊆ Prod.snd '' {q : ℝ × ℝ | r1 q.1 q.2 = 0 ∧ r2 q.1 q.2 = 0} := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨(A x s, B x s), hr12 x hx s hs, rfl⟩
    exact hsub_of_fin_preconn hB_fin hsub himg ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩
  -- A = const a_c, B = const b_c => A = 1 and B = 1, contradicting A ≠ B!
  set ac := A x₀ y₀
  set bc := B x₀ y₀
  have hA_eq : ∀ x ∈ I, ∀ y ∈ J, A x y = ac := fun x hx y hy =>
    (hA_const_y x hx y hy).trans (hA_const_x y₀ hy₀ x hx)
  have hB_eq : ∀ x ∈ I, ∀ y ∈ J, B x y = bc := fun x hx y hy =>
    (hB_const_y x hx y hy).trans (hB_const_x y₀ hy₀ x hx)
  -- From d/dy(A) = 0: A - AB = 0 => B = 1! From d/dx(B) = 0: B - AB = 0 => A = 1!
  have hAy0 : (ac - ac * bc) / (x₀ + y₀) = 0 :=
    ((hAy x₀ hx₀ y₀ hy₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ_open.mem_nhds hy₀) fun s hs => (hA_eq x₀ hx₀ s hs).symm)).unique
      (hasDerivAt_const y₀ ac)
  have hBx0 : (bc - ac * bc) / (x₀ + y₀) = 0 :=
    ((hBx x₀ hx₀ y₀ hy₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hx₀) fun t ht => (hB_eq t ht y₀ hy₀).symm)).unique
      (hasDerivAt_const x₀ bc)
  have h1 : ac * (1 - bc) = 0 := by
    have := (div_eq_zero_iff.mp hAy0).resolve_right (hz x₀ hx₀ y₀ hy₀); linarith
  have h2 : bc * (1 - ac) = 0 := by
    have := (div_eq_zero_iff.mp hBx0).resolve_right (hz x₀ hx₀ y₀ hy₀); linarith
  have hbc1 : bc = 1 := by linarith [(mul_eq_zero.mp h1).resolve_left (hA0 x₀ hx₀ y₀ hy₀)]
  have hac1 : ac = 1 := by linarith [(mul_eq_zero.mp h2).resolve_left (hB0 x₀ hx₀ y₀ hy₀)]
  exact hAB_ne x₀ hx₀ y₀ hy₀ (hac1.trans hbc1.symm)

/-- Full pair classification lemma (PROOF.md, Section 3):
    every `C^5` solution of `(M)` on an open box `I × J` with `U > 0` and `z ≠ 0`
    falls into one of the five families T0–T4 on a nonempty open convex sub-box `I' × J' ⊆ I × J`. -/
lemma pair_classify {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hIne : I.Nonempty) (hJne : J.Nonempty)
    (hu : ContDiffOn ℝ 5 u I) (hv : ContDiffOn ℝ 5 v J)
    (hU : ∀ x ∈ I, ∀ y ∈ J, 0 < u x + v y)
    (hz : ∀ x ∈ I, ∀ y ∈ J, x + y ≠ 0)
    (hM : ∀ x ∈ I, ∀ y ∈ J,
      M_expr (x + y) (u x + v y) (deriv u x) (deriv v y)
        (deriv (deriv u) x) (deriv (deriv v) y) = 0) :
    ∃ I' J' : Set ℝ, IsOpen I' ∧ IsOpen J' ∧ Convex ℝ I' ∧ Convex ℝ J' ∧
      I'.Nonempty ∧ J'.Nonempty ∧ I' ⊆ I ∧ J' ⊆ J ∧ PairClass u v I' J' := by
  -- Helper: shrink to open convex ball sub-box
  have to_convex : ∀ {I₀ J₀ : Set ℝ}, IsOpen I₀ → IsOpen J₀ → I₀.Nonempty → J₀.Nonempty →
      I₀ ⊆ I → J₀ ⊆ J →
      ∃ I₁ J₁ : Set ℝ, IsOpen I₁ ∧ IsOpen J₁ ∧ Convex ℝ I₁ ∧ Convex ℝ J₁ ∧
        I₁.Nonempty ∧ J₁.Nonempty ∧ I₁ ⊆ I₀ ∧ J₁ ⊆ J₀ := by
    intro I₀ J₀ hI₀ hJ₀ ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ _ _
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hI₀ x₀ hx₀
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hJ₀ y₀ hy₀
    exact ⟨Metric.ball x₀ r₁, Metric.ball y₀ r₂, Metric.isOpen_ball, Metric.isOpen_ball,
      convex_ball x₀ r₁, convex_ball y₀ r₂, ⟨x₀, Metric.mem_ball_self hr₁⟩,
      ⟨y₀, Metric.mem_ball_self hr₂⟩, hb₁, hb₂⟩
  obtain ⟨I0, J0, hI0, hJ0, hIc0, hJc0, hIne0, hJne0, hI0s, hJ0s⟩ :=
    to_convex hI hJ hIne hJne Subset.rfl Subset.rfl
  let A : ℝ × ℝ → ℝ := fun q => (q.1 + q.2) * deriv u q.1 / (u q.1 + v q.2)
  let B : ℝ × ℝ → ℝ := fun q => (q.1 + q.2) * deriv v q.2 / (u q.1 + v q.2)
  have hcont_on : ∀ {Ia Ja : Set ℝ}, IsOpen Ia → IsOpen Ja → Ia ⊆ I → Ja ⊆ J →
      ContinuousOn A (Ia ×ˢ Ja) ∧ ContinuousOn B (Ia ×ˢ Ja) := by
    intro Ia Ja hIa hJa hIas hJas
    have huc : ContinuousOn (fun q : ℝ × ℝ => u q.1) (Ia ×ˢ Ja) :=
      (hu.continuousOn.mono hIas).comp continuous_fst.continuousOn (fun q hq => hq.1)
    have hvc : ContinuousOn (fun q : ℝ × ℝ => v q.2) (Ia ×ˢ Ja) :=
      (hv.continuousOn.mono hJas).comp continuous_snd.continuousOn (fun q hq => hq.2)
    have hduc : ContinuousOn (fun q : ℝ × ℝ => deriv u q.1) (Ia ×ˢ Ja) := by
      intro q hq
      have hdu_c : ContinuousAt (deriv u) q.1 :=
        (((hu.contDiffAt (hI.mem_nhds (hIas hq.1))).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      exact (ContinuousAt.comp (g := deriv u) (f := Prod.fst) hdu_c continuousAt_fst).continuousWithinAt
    have hdvc : ContinuousOn (fun q : ℝ × ℝ => deriv v q.2) (Ia ×ˢ Ja) := by
      intro q hq
      have hdv_c : ContinuousAt (deriv v) q.2 :=
        (((hv.contDiffAt (hJ.mem_nhds (hJas hq.2))).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      exact (ContinuousAt.comp (g := deriv v) (f := Prod.snd) hdv_c continuousAt_snd).continuousWithinAt
    have hzc : ContinuousOn (fun q : ℝ × ℝ => q.1 + q.2) (Ia ×ˢ Ja) :=
      continuous_fst.continuousOn.add continuous_snd.continuousOn
    have hUc : ContinuousOn (fun q : ℝ × ℝ => u q.1 + v q.2) (Ia ×ˢ Ja) := huc.add hvc
    have hne : ∀ q ∈ Ia ×ˢ Ja, u q.1 + v q.2 ≠ 0 :=
      fun q hq => ne_of_gt (hU q.1 (hIas hq.1) q.2 (hJas hq.2))
    exact ⟨(hzc.mul hduc).div hUc hne, (hzc.mul hdvc).div hUc hne⟩
  -- 1. Dichotomy on A
  have hc0 := hcont_on hI0 hJ0 hI0s hJ0s
  rcases subbox_dichotomy hI0 hJ0 hc0.1 with hA0 | ⟨I1, J1, hI1, hJ1, hIc1, hJc1, hIne1, hJne1, hI1s, hJ1s, hA1⟩
  · refine ⟨I0, J0, hI0, hJ0, hIc0, hJc0, hIne0, hJne0, hI0s, hJ0s, ?_⟩
    exact pair_case_A_zero hI0 hJ0 hIc0 hJc0 hIne0 hJne0 (hu.mono hI0s) (hv.mono hJ0s)
      (fun x hx y hy => hU x (hI0s hx) y (hJ0s hy))
      (fun x hx y hy => hM x (hI0s hx) y (hJ0s hy))
      (fun x hx => by
        obtain ⟨y₀, hy₀⟩ := hJne0
        have := hA0 x hx y₀ hy₀
        have hUne := ne_of_gt (hU x (hI0s hx) y₀ (hJ0s hy₀))
        have hzne := hz x (hI0s hx) y₀ (hJ0s hy₀)
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hUne)).resolve_left hzne)
  have hdu1 : ∀ x ∈ I1, deriv u x ≠ 0 := fun x hx => by
    obtain ⟨y₀, hy₀⟩ := hJne1; intro h0
    exact hA1 x hx y₀ hy₀ (by simp [A, h0])
  -- 2. Dichotomy on B
  have hI1s' : I1 ⊆ I := hI1s.trans hI0s; have hJ1s' : J1 ⊆ J := hJ1s.trans hJ0s
  have hc1 := hcont_on hI1 hJ1 hI1s' hJ1s'
  rcases subbox_dichotomy hI1 hJ1 hc1.2 with hB0 | ⟨I2, J2, hI2, hJ2, hIc2, hJc2, hIne2, hJne2, hI2s, hJ2s, hB2⟩
  · refine ⟨I1, J1, hI1, hJ1, hIc1, hJc1, hIne1, hJne1, hI1s', hJ1s', pairClass_symm ?_⟩
    exact pair_case_A_zero hJ1 hI1 hJc1 hIc1 hJne1 hIne1 (hv.mono hJ1s') (hu.mono hI1s')
      (fun y hy x hx => by rw [add_comm]; exact hU x (hI1s' hx) y (hJ1s' hy))
      (fun y hy x hx => by rw [add_comm y x, add_comm (v y) (u x), M_expr_swap, hM x (hI1s' hx) y (hJ1s' hy), neg_zero])
      (fun y hy => by
        obtain ⟨x₀, hx₀⟩ := hIne1
        have := hB0 x₀ hx₀ y hy
        have hUne := ne_of_gt (hU x₀ (hI1s' hx₀) y (hJ1s' hy))
        have hzne := hz x₀ (hI1s' hx₀) y (hJ1s' hy)
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hUne)).resolve_left hzne)
  have hdv2 : ∀ y ∈ J2, deriv v y ≠ 0 := fun y hy => by
    obtain ⟨x₀, hx₀⟩ := hIne2; intro h0
    exact hB2 x₀ hx₀ y hy (by simp [B, h0])
  -- 3. Dichotomy on A - B
  have hI2s' : I2 ⊆ I := hI2s.trans hI1s'; have hJ2s' : J2 ⊆ J := hJ2s.trans hJ1s'
  have hc2 := hcont_on hI2 hJ2 hI2s' hJ2s'
  rcases subbox_dichotomy hI2 hJ2 (hc2.1.sub hc2.2) with hEq0 | ⟨I3, J3, hI3, hJ3, hIc3, hJc3, hIne3, hJne3, hI3s, hJ3s, hEq3⟩
  · refine ⟨I2, J2, hI2, hJ2, hIc2, hJc2, hIne2, hJne2, hI2s', hJ2s', ?_⟩
    exact pair_case_A_eq_B hI2 hJ2 hIc2 hJc2 hIne2 hJne2 (hu.mono hI2s') (hv.mono hJ2s')
      (fun x hx y hy => by
        have h : (x + y) * deriv u x / (u x + v y) = (x + y) * deriv v y / (u x + v y) :=
          sub_eq_zero.mp (hEq0 x hx y hy)
        have hUne := ne_of_gt (hU x (hI2s' hx) y (hJ2s' hy))
        have hzne := hz x (hI2s' hx) y (hJ2s' hy)
        exact mul_left_cancel₀ hzne ((div_left_inj₀ hUne).mp h))
  -- 4. Dichotomy on AB - 1
  have hI3s' : I3 ⊆ I := hI3s.trans hI2s'; have hJ3s' : J3 ⊆ J := hJ3s.trans hJ2s'
  have hc3 := hcont_on hI3 hJ3 hI3s' hJ3s'
  rcases subbox_dichotomy hI3 hJ3 ((hc3.1.mul hc3.2).sub (continuousOn_const (c := (1 : ℝ)))) with hAB0 | ⟨I4, J4, hI4, hJ4, hIc4, hJc4, hIne4, hJne4, hI4s, hJ4s, hAB4⟩
  · refine ⟨I3, J3, hI3, hJ3, hIc3, hJc3, hIne3, hJne3, hI3s', hJ3s', ?_⟩
    exact pair_case_AB_eq_one hI3 hJ3 hIc3 hJc3 hIne3 hJne3 (hu.mono hI3s') (hv.mono hJ3s')
      (fun x hx y hy => hU x (hI3s' hx) y (hJ3s' hy))
      (fun x hx y hy => hz x (hI3s' hx) y (hJ3s' hy))
      (fun x hx => hdu1 x (hI2s (hI3s hx)))
      (fun y hy => hdv2 y (hJ3s hy))
      (fun x hx y hy => by
        have h : ((x + y) * deriv u x / (u x + v y)) * ((x + y) * deriv v y / (u x + v y)) = 1 :=
          sub_eq_zero.mp (hAB0 x hx y hy)
        have hUne := ne_of_gt (hU x (hI3s' hx) y (hJ3s' hy))
        field_simp at h
        linarith)
  -- 5. Dichotomy on 2AB - A - B
  have hI4s' : I4 ⊆ I := hI4s.trans hI3s'; have hJ4s' : J4 ⊆ J := hJ4s.trans hJ3s'
  have hc4 := hcont_on hI4 hJ4 hI4s' hJ4s'
  rcases subbox_dichotomy hI4 hJ4 (((((continuousOn_const (c := (2 : ℝ))).mul hc4.1).mul hc4.2).sub hc4.1).sub hc4.2) with h2AB0 | ⟨I5, J5, hI5, hJ5, hIc5, hJc5, hIne5, hJne5, hI5s, hJ5s, h2AB5⟩
  · refine ⟨I4, J4, hI4, hJ4, hIc4, hJc4, hIne4, hJne4, hI4s', hJ4s', ?_⟩
    exact pair_case_2AB_eq_ApB hI4 hJ4 hIc4 hJc4 hIne4 hJne4 (hu.mono hI4s') (hv.mono hJ4s')
      (fun x hx y hy => hU x (hI4s' hx) y (hJ4s' hy))
      (fun x hx y hy => hz x (hI4s' hx) y (hJ4s' hy))
      (fun x hx => hdu1 x (hI2s (hI3s (hI4s hx))))
      (fun y hy => hdv2 y (hJ3s (hJ4s hy)))
      (fun x hx y hy heq => hEq3 x (hI4s hx) y (hJ4s hy) (by dsimp [A, B]; rw [heq]; ring))
      (fun x hx y hy => by
        have h : 2 * ((x + y) * deriv u x / (u x + v y)) * ((x + y) * deriv v y / (u x + v y)) -
            (x + y) * deriv u x / (u x + v y) - (x + y) * deriv v y / (u x + v y) = 0 :=
          h2AB0 x hx y hy
        have hUne := ne_of_gt (hU x (hI4s' hx) y (hJ4s' hy))
        have hzne := hz x (hI4s' hx) y (hJ4s' hy)
        field_simp at h
        have hfac : (x + y) * (2 * (x + y) * deriv u x * deriv v y - (u x + v y) * (deriv u x + deriv v y)) = 0 := by
          linarith
        linarith [(mul_eq_zero.mp hfac).resolve_left hzne])
  -- 6. Dichotomy on 2A - 1
  have hI5s' : I5 ⊆ I := hI5s.trans hI4s'; have hJ5s' : J5 ⊆ J := hJ5s.trans hJ4s'
  have hc5 := hcont_on hI5 hJ5 hI5s' hJ5s'
  rcases subbox_dichotomy hI5 hJ5 (((continuousOn_const (c := (2 : ℝ))).mul hc5.1).sub (continuousOn_const (c := (1 : ℝ)))) with h2A0 | ⟨I6, J6, hI6, hJ6, hIc6, hJc6, hIne6, hJne6, hI6s, hJ6s, h2A6⟩
  · exfalso
    exact pair_case_2A_eq_1_impossible hI5 hJ5 hIc5 hJc5 hIne5 hJne5 (hu.mono hI5s') (hv.mono hJ5s')
      (fun x hx => hdu1 x (hI2s (hI3s (hI4s (hI5s hx)))))
      (fun x hx y hy => by
        have h : 2 * ((x + y) * deriv u x / (u x + v y)) = 1 :=
          sub_eq_zero.mp (h2A0 x hx y hy)
        have hUne := ne_of_gt (hU x (hI5s' hx) y (hJ5s' hy))
        field_simp at h; linarith)
  -- 7. Dichotomy on 2B - 1
  have hI6s' : I6 ⊆ I := hI6s.trans hI5s'; have hJ6s' : J6 ⊆ J := hJ6s.trans hJ5s'
  have hc6 := hcont_on hI6 hJ6 hI6s' hJ6s'
  rcases subbox_dichotomy hI6 hJ6 (((continuousOn_const (c := (2 : ℝ))).mul hc6.2).sub (continuousOn_const (c := (1 : ℝ)))) with h2B0 | ⟨I7, J7, hI7, hJ7, hIc7, hJc7, hIne7, hJne7, hI7s, hJ7s, h2B7⟩
  · exfalso
    exact pair_case_2A_eq_1_impossible hJ6 hI6 hJc6 hIc6 hJne6 hIne6 (hv.mono hJ6s') (hu.mono hI6s')
      (fun y hy => hdv2 y (hJ3s (hJ4s (hJ5s (hJ6s hy)))))
      (fun y hy x hx => by
        have h : 2 * ((x + y) * deriv v y / (u x + v y)) = 1 :=
          sub_eq_zero.mp (h2B0 x hx y hy)
        have hUne := ne_of_gt (hU x (hI6s' hx) y (hJ6s' hy))
        field_simp at h; linarith)
  -- All seven nonzero: contradiction by pair_case_all_nonzero!
  have hI7s' : I7 ⊆ I := hI7s.trans hI6s'; have hJ7s' : J7 ⊆ J := hJ7s.trans hJ6s'
  exfalso
  exact pair_case_all_nonzero hI7 hJ7 hIc7 hJc7 hIne7 hJne7 (hu.mono hI7s') (hv.mono hJ7s')
    (fun x hx y hy => hU x (hI7s' hx) y (hJ7s' hy))
    (fun x hx y hy => hz x (hI7s' hx) y (hJ7s' hy))
    (fun x hx y hy => hM x (hI7s' hx) y (hJ7s' hy))
    (fun x hx y hy => hA1 x (hI2s (hI3s (hI4s (hI5s (hI6s (hI7s hx)))))) y (hJ2s (hJ3s (hJ4s (hJ5s (hJ6s (hJ7s hy)))))))
    (fun x hx y hy => hB2 x (hI3s (hI4s (hI5s (hI6s (hI7s hx))))) y (hJ3s (hJ4s (hJ5s (hJ6s (hJ7s hy))))))
    (fun x hx y hy heq => hEq3 x (hI4s (hI5s (hI6s (hI7s hx)))) y (hJ4s (hJ5s (hJ6s (hJ7s hy)))) (sub_eq_zero.mpr heq))
    (fun x hx y hy => hAB4 x (hI5s (hI6s (hI7s hx))) y (hJ5s (hJ6s (hJ7s hy))))
    (fun x hx y hy => h2AB5 x (hI6s (hI7s hx)) y (hJ6s (hJ7s hy)))
    (fun x hx y hy => h2A6 x (hI7s hx) y (hJ7s hy))
    (fun x hx y hy => h2B7 x hx y hy)

/-! ### Section 8: Step 0 + Steps 1–4 pointwise + Step 5 + Main Theorems -/

lemma PairClass.mono {u v : ℝ → ℝ} {I J I' J' : Set ℝ}
    (h : PairClass u v I J) (hI : I' ⊆ I) (hJ : J' ⊆ J) : PairClass u v I' J' := by
  rcases h with ⟨hu, hv⟩ | ⟨c, m, n, hm, hu, hv⟩ | ⟨c, m, n, hm, hu, hv⟩ |
    ⟨m, n1, n2, hm, hu, hv⟩ | ⟨c, K, e, hK, hu, hv⟩ | ⟨c, m, k, hk, hu, hv⟩
  · rcases hu with ⟨cu, hcu⟩; rcases hv with ⟨cv, hcv⟩
    exact Or.inl ⟨⟨cu, fun x hx => hcu x (hI hx)⟩, ⟨cv, fun y hy => hcv y (hJ hy)⟩⟩
  · exact Or.inr (Or.inl ⟨c, m, n, hm, fun x hx => hu x (hI hx), fun y hy => hv y (hJ hy)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, m, n, hm, fun y hy => hu y (hJ hy), fun x hx => hv x (hI hx)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n1, n2, hm, fun x hx => hu x (hI hx), fun y hy => hv y (hJ hy)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, K, e, hK, fun x hx => hu x (hI hx), fun y hy => hv y (hJ hy)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, m, k, hk, fun x hx => hu x (hI hx), fun y hy => hv y (hJ hy)⟩))))

/-- Helper: given three open intervals `I₀, I₁, I₂` and a point `(a, b, c) ∈ I₀ × I₁ × I₂`
    with `a + b + c = 0`, find open balls `B₀ ⊆ I₀`, `B₁ ⊆ I₁`, `B₂ ⊆ I₂` centered at `a, b, c`
    such that `∀ x ∈ B₀, ∀ y ∈ B₁, -(x + y) ∈ B₂` (and cyclically). -/
private lemma exists_triple_balls {I₀ I₁ I₂ : Set ℝ} {a b c : ℝ}
    (hI₀ : IsOpen I₀) (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (ha : a ∈ I₀) (hb : b ∈ I₁) (hc : c ∈ I₂) (hsum : a + b + c = 0) :
    ∃ r > 0,
      Metric.ball a r ⊆ I₀ ∧ Metric.ball b r ⊆ I₁ ∧ Metric.ball c (2 * r) ⊆ I₂ ∧
      (∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball b r, -(x + y) ∈ Metric.ball c (2 * r)) := by
  obtain ⟨r₀, hr₀, h0⟩ := Metric.isOpen_iff.mp hI₀ a ha
  obtain ⟨r₁, hr₁, h1⟩ := Metric.isOpen_iff.mp hI₁ b hb
  obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.mp hI₂ c hc
  set r := min r₀ (min r₁ (r₂ / 2))
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ (by linarith))
  refine ⟨r, hr,
    (Metric.ball_subset_ball (min_le_left _ _)).trans h0,
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans h1,
    (Metric.ball_subset_ball (by linarith [(min_le_right r₀ (min r₁ (r₂ / 2))).trans (min_le_right r₁ (r₂ / 2))])).trans h2,
    fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show -(x + y) - c = -((x - a) + (y - b)) by linarith, abs_neg]
  have hx' : |x - a| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hy' : |y - b| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  linarith [abs_add_le (x - a) (y - b)]

/-- Helper: given a `C^1` function `f` on an open interval `I`, if for every `x₀ ∈ I` and every
    `ε > 0` there is a nonempty open subset `K ⊆ I ∩ ball x₀ ε` on which `f` is constant, then
    `f` is constant on `I` (assuming `I` is convex). -/
private lemma isConstOn_of_dense_local_const {f : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hIne : I.Nonempty)
    (hf : ContDiffOn ℝ 1 f I)
    (hdense : ∀ x₀ ∈ I, ∀ ε > 0, ∃ K : Set ℝ, IsOpen K ∧ K.Nonempty ∧
      K ⊆ I ∩ Metric.ball x₀ ε ∧ IsConstOn f K) :
    IsConstOn f I := by
  have hderiv_zero : ∀ x₀ ∈ I, deriv f x₀ = 0 := by
    intro x₀ hx₀
    have hcont : ContinuousAt (deriv f) x₀ :=
      (((hf.contDiffAt (hI_open.mem_nhds hx₀)).fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt
    by_contra hne
    have hpos : 0 < |deriv f x₀| := abs_pos.mpr hne
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont (|deriv f x₀| / 2) (by linarith)
    obtain ⟨K, hK_open, ⟨x₁, hx₁⟩, hK_sub, hK_const⟩ := hdense x₀ hx₀ ε hε
    have hd0 : deriv f x₁ = 0 := isConstOn_deriv_zero hK_open hK_const x₁ hx₁
    have hclose := hball (hK_sub hx₁).2
    rw [Real.dist_eq, hd0, zero_sub, abs_neg] at hclose
    linarith
  refine eq_const_of_deriv_eq_zero hI_conv hIne fun t ht => ?_
  have := ((hf.contDiffAt (hI_open.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  rwa [hderiv_zero t ht] at this

/-- Step 0: Local inverse demands `f_i(p, y)` and marginal demands `u_i(p, y) = -∂x_i/∂p`
    satisfying the ex post first-order condition (F) on a neighborhood of `(p*(s), y*(s))`
    for any interior signal profile `s ∈ (lo, hi)^3`. -/
lemma EqClass.step0_local_data {α lam lo hi : ℝ} (E : EqClass α lam lo hi)
    {s : Fin 3 → ℝ} (hs : ∀ i, s i ∈ Ioo lo hi) :
    ∃ (f u : Fin 3 → ℝ × ℝ → ℝ) (δ : ℝ),
      0 < δ ∧
      Metric.ball (E.pStar s) δ ⊆ E.P ∧
      (∀ i, f i (E.pStar s, E.x i (E.pStar s, s i)) = s i) ∧
      (∀ i, ContDiffOn ℝ 2 (f i) (Metric.ball (E.pStar s) δ ×ˢ Metric.ball (E.x i (E.pStar s, s i)) δ)) ∧
      (∀ i, ContDiffOn ℝ 1 (u i) (Metric.ball (E.pStar s) δ ×ˢ Metric.ball (E.x i (E.pStar s, s i)) δ)) ∧
      (∀ i p y, p ∈ Metric.ball (E.pStar s) δ → y ∈ Metric.ball (E.x i (E.pStar s, s i)) δ →
        0 < u i (p, y) ∧
        E.x i (p, f i (p, y)) = y ∧
        u i (p, y) = -E.dp i (p, f i (p, y)) ∧
        f i (p, y) ∈ Ioo lo hi ∧
        HasDerivAt (fun y' => f i (p, y')) (1 / E.ds i (p, f i (p, y))) y ∧
        0 < deriv (fun y' => f i (p, y')) y) ∧
      (∀ p (y : Fin 3 → ℝ),
        p ∈ Metric.ball (E.pStar s) δ →
        (∀ i, y i ∈ Metric.ball (E.x i (E.pStar s, s i)) δ) →
        y 0 + y 1 + y 2 = 0 →
        (y 0 / (u 1 (p, y 1) + u 2 (p, y 2)) =
          (3 * α - 1) / 2 * f 0 (p, y 0) + (1 - α) / 2 * (f 0 (p, y 0) + f 1 (p, y 1) + f 2 (p, y 2)) - p - lam * y 0) ∧
        (y 1 / (u 0 (p, y 0) + u 2 (p, y 2)) =
          (3 * α - 1) / 2 * f 1 (p, y 1) + (1 - α) / 2 * (f 0 (p, y 0) + f 1 (p, y 1) + f 2 (p, y 2)) - p - lam * y 1) ∧
        (y 2 / (u 0 (p, y 0) + u 1 (p, y 1)) =
          (3 * α - 1) / 2 * f 2 (p, y 2) + (1 - α) / 2 * (f 0 (p, y 0) + f 1 (p, y 1) + f 2 (p, y 2)) - p - lam * y 2)) := by
  set p0 := E.pStar s
  have hs_Icc : ∀ i, s i ∈ Icc lo hi := fun i => ⟨(hs i).1.le, (hs i).2.le⟩
  have hp0 : p0 ∈ E.P := E.hp_mem s hs_Icc
  let y0 : Fin 3 → ℝ := fun i => E.x i (p0, s i)
  have hinv := fun i => E.exists_local_inv i (p0 := p0) (s0 := s i) hp0 (hs i)
  let f : Fin 3 → ℝ × ℝ → ℝ := fun i => (hinv i).choose
  let u : Fin 3 → ℝ × ℝ → ℝ := fun i q => -E.dp i (q.1, f i q)
  have hspec := fun i => (hinv i).choose_spec
  have hδ_i : ∀ i : Fin 3, ∃ δi > 0,
      Metric.ball p0 δi ⊆ E.P ∧
      ContDiffOn ℝ 2 (f i) (Metric.ball p0 δi ×ˢ Metric.ball (y0 i) δi) ∧
      ContDiffOn ℝ 1 (u i) (Metric.ball p0 δi ×ˢ Metric.ball (y0 i) δi) ∧
      ∀ p y, p ∈ Metric.ball p0 δi → y ∈ Metric.ball (y0 i) δi →
        0 < u i (p, y) ∧
        E.x i (p, f i (p, y)) = y ∧
        f i (p, y) ∈ Ioo lo hi ∧
        HasDerivAt (fun y' => f i (p, y')) (1 / E.ds i (p, f i (p, y))) y ∧
        0 < deriv (fun y' => f i (p, y')) y := by
    intro i
    obtain ⟨hf_cd, hf_val, hf_ev, hf_dy⟩ := hspec i
    have hf_cd_ev : ∀ᶠ q in 𝓝 (p0, y0 i), ContDiffAt ℝ 2 (f i) q :=
      hf_cd.eventually (by simp)
    have hf_in_Ioo : ∀ᶠ q in 𝓝 (p0, y0 i), f i q ∈ Ioo lo hi :=
      hf_cd.continuousAt.eventually ((isOpen_Ioo.mem_nhds (by rw [hf_val]; exact hs i)))
    have hball_all : ∀ᶠ q in 𝓝 (p0, y0 i),
        q.1 ∈ E.P ∧ ContDiffAt ℝ 2 (f i) q ∧ E.x i (q.1, f i q) = q.2 ∧
        f i q ∈ Ioo lo hi ∧ HasDerivAt (fun y' => f i (q.1, y')) (1 / E.ds i (q.1, f i q)) q.2 := by
      filter_upwards [hf_ev, hf_cd_ev, hf_in_Ioo, hf_dy] with q h1 h2 h3 h4
      exact ⟨h1.1, h2, h1.2, h3, h4⟩
    obtain ⟨δi, hδi, hδi_sub⟩ := Metric.eventually_nhds_iff.mp hball_all
    refine ⟨δi, hδi, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (hδi_sub (show dist (p, y0 i) (p0, y0 i) < δi by
        simpa [Prod.dist_eq, dist_self] using hp)).1
    · intro q hq
      have hdist : dist q (p0, y0 i) < δi := by
        rw [Prod.dist_eq]; exact max_lt hq.1 hq.2
      exact (hδi_sub hdist).2.1.contDiffWithinAt
    · intro q hq
      have hdist : dist q (p0, y0 i) < δi := by
        rw [Prod.dist_eq]; exact max_lt hq.1 hq.2
      have ⟨hqP, hfq_cd, _, hioo, _⟩ := hδi_sub hdist
      have hmap : ContDiffAt ℝ 1 (fun r : ℝ × ℝ => (r.1, f i r)) q :=
        contDiffAt_fst.prodMk (hfq_cd.of_le (by norm_num))
      have hdp_cd : ContDiffAt ℝ 1 (E.dp i) (q.1, f i q) := E.contDiffAt_dp i hqP hioo
      exact (hdp_cd.comp q hmap).neg.contDiffWithinAt
    · intro p y hp hy
      have hdist : dist (p, y) (p0, y0 i) < δi := by
        rw [Prod.dist_eq]; exact max_lt hp hy
      obtain ⟨hqP, _, heq, hioo, hdy⟩ := hδi_sub hdist
      have hupos : 0 < u i (p, y) := by
        dsimp [u, EqClass.dp]; linarith [E.hdp i p (f i (p, y)) hqP hioo]
      have hdy_pos : 0 < deriv (fun y' => f i (p, y')) y := by
        rw [hdy.deriv]; exact div_pos one_pos (E.hds i p (f i (p, y)) hqP hioo)
      exact ⟨hupos, heq, hioo, hdy, hdy_pos⟩
  obtain ⟨δ0, hδ0, hP0, hf0_cd, hu0_cd, h0⟩ := hδ_i 0
  obtain ⟨δ1, hδ1, _, hf1_cd, hu1_cd, h1⟩ := hδ_i 1
  obtain ⟨δ2, hδ2, _, hf2_cd, hu2_cd, h2⟩ := hδ_i 2
  set δ := min δ0 (min δ1 δ2)
  have hδ : 0 < δ := lt_min hδ0 (lt_min hδ1 hδ2)
  have hd_le : ∀ i : Fin 3, δ ≤ match i with | 0 => δ0 | 1 => δ1 | 2 => δ2 := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hball_p : ∀ i : Fin 3, Metric.ball p0 δ ⊆ Metric.ball p0 (match i with | 0 => δ0 | 1 => δ1 | 2 => δ2) :=
    fun i => Metric.ball_subset_ball (hd_le i)
  have hball_y : ∀ i : Fin 3, Metric.ball (y0 i) δ ⊆ Metric.ball (y0 i) (match i with | 0 => δ0 | 1 => δ1 | 2 => δ2) :=
    fun i => Metric.ball_subset_ball (hd_le i)
  refine ⟨f, u, δ, hδ, (hball_p 0).trans hP0, fun i => (hspec i).2.1, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hf0_cd.mono (Set.prod_mono (hball_p 0) (hball_y 0))
    · exact hf1_cd.mono (Set.prod_mono (hball_p 1) (hball_y 1))
    · exact hf2_cd.mono (Set.prod_mono (hball_p 2) (hball_y 2))
  · intro i; fin_cases i
    · exact hu0_cd.mono (Set.prod_mono (hball_p 0) (hball_y 0))
    · exact hu1_cd.mono (Set.prod_mono (hball_p 1) (hball_y 1))
    · exact hu2_cd.mono (Set.prod_mono (hball_p 2) (hball_y 2))
  · intro i p y hp hy
    fin_cases i
    · obtain ⟨a, b, c, d, e⟩ := h0 p y (hball_p 0 hp) (hball_y 0 hy); exact ⟨a, b, rfl, c, d, e⟩
    · obtain ⟨a, b, c, d, e⟩ := h1 p y (hball_p 1 hp) (hball_y 1 hy); exact ⟨a, b, rfl, c, d, e⟩
    · obtain ⟨a, b, c, d, e⟩ := h2 p y (hball_p 2 hp) (hball_y 2 hy); exact ⟨a, b, rfl, c, d, e⟩
  · intro p y hp hy hsum
    let s' : Fin 3 → ℝ := fun i => f i (p, y i)
    have h0' := h0 p (y 0) (hball_p 0 hp) (hball_y 0 (hy 0))
    have h1' := h1 p (y 1) (hball_p 1 hp) (hball_y 1 (hy 1))
    have h2' := h2 p (y 2) (hball_p 2 hp) (hball_y 2 (hy 2))
    have hs'_Ioo : ∀ i, s' i ∈ Ioo lo hi := fun i => by
      fin_cases i
      · exact h0'.2.2.1
      · exact h1'.2.2.1
      · exact h2'.2.2.1
    have hs'_Icc : ∀ i, s' i ∈ Icc lo hi := fun i => Ioo_subset_Icc_self (hs'_Ioo i)
    have hp_eq : p = E.pStar s' :=
      E.pStar_eq_of_clear hs'_Icc (hP0 (hball_p 0 hp)) (by
        simp only [Fin.sum_univ_three, s', h0'.2.1, h1'.2.1, h2'.2.1]; exact hsum)
    have hfoc_i : ∀ i : Fin 3,
        -y i + (val α s' i - p - lam * y i) * (-∑ j ∈ Finset.univ.erase i, E.dp j (p, s' j)) = 0 := by
      intro i
      have h := E.foc hs'_Ioo i
      rw [← hp_eq] at h
      have hxi : E.x i (p, s' i) = y i := by
        fin_cases i
        · exact h0'.2.1
        · exact h1'.2.1
        · exact h2'.2.1
      rwa [hxi] at h
    have hval_eq : ∀ i : Fin 3,
        val α s' i = (3 * α - 1) / 2 * s' i + (1 - α) / 2 * (s' 0 + s' 1 + s' 2) := by
      intro i
      have hs_erase := Finset.add_sum_erase Finset.univ s' (Finset.mem_univ i)
      rw [Fin.sum_univ_three] at hs_erase
      dsimp [val]
      linear_combination (1 - α) / 2 * hs_erase
    have herase : ∀ (g : Fin 3 → ℝ) (i : Fin 3),
        ∑ j ∈ Finset.univ.erase i, g j = g 0 + g 1 + g 2 - g i := by
      intro g i
      have h := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
      rw [Fin.sum_univ_three] at h; linarith
    refine ⟨?_, ?_, ?_⟩
    · have h := hfoc_i 0
      rw [hval_eq 0, herase] at h
      have hden : 0 < u 1 (p, y 1) + u 2 (p, y 2) := add_pos h1'.1 h2'.1
      rw [div_eq_iff (ne_of_gt hden)]
      dsimp [u, s'] at h ⊢
      linarith
    · have h := hfoc_i 1
      rw [hval_eq 1, herase] at h
      have hden : 0 < u 0 (p, y 0) + u 2 (p, y 2) := add_pos h0'.1 h2'.1
      rw [div_eq_iff (ne_of_gt hden)]
      dsimp [u, s'] at h ⊢
      linarith
    · have h := hfoc_i 2
      rw [hval_eq 2, herase] at h
      have hden : 0 < u 0 (p, y 0) + u 1 (p, y 1) := add_pos h0'.1 h1'.1
      rw [div_eq_iff (ne_of_gt hden)]
      dsimp [u, s'] at h ⊢
      linarith

/-- Interior case of Du and Zhu's theorem: for any `s ∈ (lo, hi)^3`, `2/3 < α` and
    `x_i(p*(s), s_i) = (3α - 2) / (2λ) * (s_i - p*(s))`. -/
theorem du_zhu_interior {α lam lo hi : ℝ} (E : EqClass α lam lo hi)
    {s : Fin 3 → ℝ} (hs : ∀ i, s i ∈ Ioo lo hi) :
    2 / 3 < α ∧ ∀ i : Fin 3,
      E.x i (E.pStar s, s i) = (3 * α - 2) / (2 * lam) * (s i - E.pStar s) := by
  obtain ⟨f, u, δ, hδ, hP_sub, hf_val, hf_cd, hu_cd, hprop, hF⟩ := E.step0_local_data hs
  set p0 := E.pStar s
  set y0 : Fin 3 → ℝ := fun i => E.x i (p0, s i)
  have hsum0 : y0 0 + y0 1 + y0 2 = 0 := by
    have := E.hclear s (fun i => ⟨(hs i).1.le, (hs i).2.le⟩)
    rw [Fin.sum_univ_three] at this; exact this
  -- For every p ∈ ball p0 δ, all three y ↦ u i (p, y) are constant on ball (y0 i) δ
  have hu_const_p : ∀ p ∈ Metric.ball p0 δ, ∀ i : Fin 3,
      IsConstOn (fun y => u i (p, y)) (Metric.ball (y0 i) δ) := by
    intro p hp
    have hu_c1 : ∀ i, ContDiffOn ℝ 1 (fun y => u i (p, y)) (Metric.ball (y0 i) δ) := fun i =>
      (hu_cd i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hp, hy⟩)
    have hf_c1 : ∀ i, ContDiffOn ℝ 1 (fun y => f i (p, y)) (Metric.ball (y0 i) δ) := fun i =>
      ((hf_cd i).of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hp, hy⟩)
    -- Helper: given any triple (a, b, c) in ball (y0 0) δ × ball (y0 1) δ × ball (y0 2) δ
    -- summing to 0, and any ε > 0, there exist nonempty open sets K₀, K₁, K₂ near (a, b, c)
    -- on which u₀, u₁, u₂ are all constant!
    have hlocal_const : ∀ (a b c : ℝ),
        a ∈ Metric.ball (y0 0) δ → b ∈ Metric.ball (y0 1) δ → c ∈ Metric.ball (y0 2) δ →
        a + b + c = 0 → ∀ ε > 0,
        ∃ K₀ K₁ K₂ : Set ℝ,
          IsOpen K₀ ∧ IsOpen K₁ ∧ IsOpen K₂ ∧
          K₀.Nonempty ∧ K₁.Nonempty ∧ K₂.Nonempty ∧
          K₀ ⊆ Metric.ball (y0 0) δ ∩ Metric.ball a ε ∧
          K₁ ⊆ Metric.ball (y0 1) δ ∩ Metric.ball b ε ∧
          K₂ ⊆ Metric.ball (y0 2) δ ∩ Metric.ball c ε ∧
          IsConstOn (fun y => u 0 (p, y)) K₀ ∧
          IsConstOn (fun y => u 1 (p, y)) K₁ ∧
          IsConstOn (fun y => u 2 (p, y)) K₂ := by
      intro a b c ha hb hc hsum ε hε
      let B0 := Metric.ball (y0 0) δ ∩ Metric.ball a ε
      let B1 := Metric.ball (y0 1) δ ∩ Metric.ball b ε
      let B2 := Metric.ball (y0 2) δ ∩ Metric.ball c ε
      obtain ⟨r, hr, hR0, hR1, hR2, hRsum⟩ := exists_triple_balls
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨ha, Metric.mem_ball_self hε⟩ ⟨hb, Metric.mem_ball_self hε⟩ ⟨hc, Metric.mem_ball_self hε⟩ hsum
      -- Pick a triple (a', b', c') inside the balls with a' ≠ 0, b' ≠ 0, c' ≠ 0
      set t1 := if a = 0 then r / 4 else 0
      set t2 := if b = 0 then r / 4 else 0
      set s0 := a + t1 + b + t2
      set t3 := if s0 = 0 then (if a + t1 = -r / 8 then r / 16 else r / 8) else 0
      set a1 := a + t1 + t3
      set b1 := b + t2
      set c1 := -(a1 + b1)
      have ha1_ne : a1 ≠ 0 := by
        dsimp [a1, t3]
        by_cases hs0 : s0 = 0
        · simp only [hs0, ↓reduceIte]
          by_cases ha' : a + t1 = -r / 8
          · simp only [ha', ↓reduceIte]; linarith
          · simp only [ha', ↓reduceIte]; intro h; apply ha'; linarith
        · simp only [hs0, ↓reduceIte, add_zero]
          dsimp [t1]; by_cases h1 : a = 0
          · simp only [h1, ↓reduceIte]; linarith
          · simp only [h1, ↓reduceIte, add_zero]; exact not_false
      have hb1_ne : b1 ≠ 0 := by
        dsimp [b1, t2]
        by_cases h1 : b = 0
        · simp only [h1, ↓reduceIte]; linarith
        · simp only [h1, ↓reduceIte, add_zero]; exact not_false
      have hc1_ne : c1 ≠ 0 := by
        dsimp [c1, a1, b1, t3]
        by_cases hs0 : s0 = 0
        · simp only [hs0, ↓reduceIte]
          by_cases ha' : a + t1 = -r / 8 <;> simp only [ha', ↓reduceIte] <;> dsimp [s0] at hs0 <;> linarith
        · simp only [hs0, ↓reduceIte, add_zero]; dsimp [s0] at hs0; intro h; apply hs0; linarith
      have ht1_nn : 0 ≤ t1 := by dsimp [t1]; split_ifs <;> linarith
      have ht1_le : t1 ≤ r / 4 := by dsimp [t1]; split_ifs <;> linarith
      have ht3_nn : 0 ≤ t3 := by dsimp [t3]; split_ifs <;> linarith
      have ht3_le : t3 ≤ r / 8 := by dsimp [t3]; split_ifs <;> linarith
      have ha1_m : a1 ∈ Metric.ball a r := by
        rw [Metric.mem_ball, Real.dist_eq, show a1 - a = t1 + t3 by dsimp [a1]; ring,
          abs_of_nonneg (by linarith)]
        linarith
      have hb1_m : b1 ∈ Metric.ball b r := by
        rw [Metric.mem_ball, Real.dist_eq, show b1 - b = t2 by dsimp [b1]; ring]
        dsimp [t2]; split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      have hc1_m : c1 ∈ Metric.ball c (2 * r) := hRsum a1 ha1_m b1 hb1_m
      -- Shrink around (a1, b1, c1) so all points in each ball are nonzero
      obtain ⟨r', hr', hS0, hS1, hS2, hSsum⟩ := exists_triple_balls
        (Metric.isOpen_ball.inter isOpen_ne)
        (Metric.isOpen_ball.inter isOpen_ne)
        (Metric.isOpen_ball.inter isOpen_ne)
        ⟨ha1_m, ha1_ne⟩ ⟨hb1_m, hb1_ne⟩ ⟨hc1_m, hc1_ne⟩ (by ring)
      let I0 := Metric.ball a1 r'
      let I1 := Metric.ball b1 r'
      let I2 := Metric.ball c1 (2 * r')
      have hI0s : I0 ⊆ B0 := fun x hx => hR0 (hS0 hx).1
      have hI1s : I1 ⊆ B1 := fun y hy => hR1 (hS1 hy).1
      have hI2s : I2 ⊆ B2 := fun z hz => hR2 (hS2 hz).1
      have hI0ne : I0.Nonempty := ⟨a1, Metric.mem_ball_self hr'⟩
      have hI1ne : I1.Nonempty := ⟨b1, Metric.mem_ball_self hr'⟩
      have hI2ne : I2.Nonempty := ⟨c1, Metric.mem_ball_self (by linarith)⟩
      -- Helper to run bootstrap_one for (ui, uj) with third variable uk
      have hboot0 : ∃ J1 J2, IsOpen J1 ∧ IsOpen J2 ∧ J1.Nonempty ∧ J2.Nonempty ∧
          J1 ⊆ I0 ∧ J2 ⊆ I1 ∧ ContDiffOn ℝ 5 (fun y => u 0 (p, y)) J1 := by
        exact bootstrap_one (β := (1 - α) / 2) (γ := (3 * α - 1) / 2) (p := p) (lam := lam)
          (f₀ := fun y => f 2 (p, y)) (f₁ := fun y => f 0 (p, y)) (f₂ := fun y => f 1 (p, y))
          (u₁ := fun y => u 0 (p, y)) (u₂ := fun y => u 1 (p, y))
          Metric.isOpen_ball Metric.isOpen_ball hI0ne hI1ne
          ((hu_c1 0).mono (fun x hx => (hI0s hx).1)) ((hu_c1 1).mono (fun y hy => (hI1s hy).1))
          ((hf_c1 0).mono (fun x hx => (hI0s hx).1)) ((hf_c1 1).mono (fun y hy => (hI1s hy).1))
          (fun x hx y hy => ((hprop 2 p (-(x + y)) hp (hI2s (hSsum x hx y hy)).1).2.2.2.2.1).differentiableAt)
          (fun x hx y hy => add_pos (hprop 0 p x hp (hI0s hx).1).1 (hprop 1 p y hp (hI1s hy).1).1)
          (fun x hx y hy h0 => (hS2 (hSsum x hx y hy)).2 (by linarith))
          (fun x hx y hy => by
            have := (hF p ![x, y, -(x + y)] hp
              (fun i => by fin_cases i; exact (hI0s hx).1; exact (hI1s hy).1; exact (hI2s (hSsum x hx y hy)).1)
              (by simp [Matrix.cons_val])).2.2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            linarith)
      obtain ⟨J0a, J1a, hJ0a, hJ1a, ⟨x0a, hx0a⟩, ⟨x1a, hx1a⟩, hJ0as, hJ1as, hcd0⟩ := hboot0
      obtain ⟨q1, hq1, hT1, hT0, hT2, hTsum⟩ := exists_triple_balls hJ1a hJ0a Metric.isOpen_ball
        hx1a hx0a (hSsum x0a (hJ0as hx0a) x1a (hJ1as hx1a)) (by ring)
      -- Second bootstrap: u₁ is C^5 on J1b ⊆ ball x1a q1
      have hboot1 : ∃ J1 J2, IsOpen J1 ∧ IsOpen J2 ∧ J1.Nonempty ∧ J2.Nonempty ∧
          J1 ⊆ Metric.ball x1a q1 ∧ J2 ⊆ Metric.ball x0a q1 ∧
          ContDiffOn ℝ 5 (fun y => u 1 (p, y)) J1 := by
        exact bootstrap_one (β := (1 - α) / 2) (γ := (3 * α - 1) / 2) (p := p) (lam := lam)
          (f₀ := fun y => f 2 (p, y)) (f₁ := fun y => f 1 (p, y)) (f₂ := fun y => f 0 (p, y))
          (u₁ := fun y => u 1 (p, y)) (u₂ := fun y => u 0 (p, y))
          Metric.isOpen_ball Metric.isOpen_ball ⟨x1a, Metric.mem_ball_self hq1⟩ ⟨x0a, Metric.mem_ball_self hq1⟩
          ((hu_c1 1).mono (fun y hy => (hI1s (hJ1as (hT1 hy))).1))
          ((hu_c1 0).mono (fun x hx => (hI0s (hJ0as (hT0 hx))).1))
          ((hf_c1 1).mono (fun y hy => (hI1s (hJ1as (hT1 hy))).1))
          ((hf_c1 0).mono (fun x hx => (hI0s (hJ0as (hT0 hx))).1))
          (fun y hy x hx => ((hprop 2 p (-(y + x)) hp (hI2s (hT2 (hTsum y hy x hx))).1).2.2.2.2.1).differentiableAt)
          (fun y hy x hx => add_pos (hprop 1 p y hp (hI1s (hJ1as (hT1 hy))).1).1 (hprop 0 p x hp (hI0s (hJ0as (hT0 hx))).1).1)
          (fun y hy x hx h0 => (hS2 (hT2 (hTsum y hy x hx))).2 (by linarith))
          (fun y hy x hx => by
            have := (hF p ![x, y, -(y + x)] hp
              (fun i => by fin_cases i; exact (hI0s (hJ0as (hT0 hx))).1; exact (hI1s (hJ1as (hT1 hy))).1; exact (hI2s (hT2 (hTsum y hy x hx))).1)
              (by simp [Matrix.cons_val]; ring)).2.2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            rw [add_comm (u 0 (p, x)) (u 1 (p, y))] at this
            linarith)
      obtain ⟨J1b, J0b, hJ1b, hJ0b, ⟨x1b, hx1b⟩, ⟨x0b, hx0b⟩, hJ1bs, hJ0bs, hcd1⟩ := hboot1
      obtain ⟨q2, hq2, hU2, hU0, hU1, hUsum⟩ := exists_triple_balls Metric.isOpen_ball hJ0b hJ1b
        (hTsum x1b (hJ1bs hx1b) x0b (hJ0bs hx0b)) hx0b hx1b (by ring)
      -- Third bootstrap: u₂ is C^5 on J2c ⊆ ball (-(x1b+x0b)) q2
      have hboot2 : ∃ J1 J2, IsOpen J1 ∧ IsOpen J2 ∧ J1.Nonempty ∧ J2.Nonempty ∧
          J1 ⊆ Metric.ball (-(x1b + x0b)) q2 ∧ J2 ⊆ Metric.ball x0b q2 ∧
          ContDiffOn ℝ 5 (fun y => u 2 (p, y)) J1 := by
        exact bootstrap_one (β := (1 - α) / 2) (γ := (3 * α - 1) / 2) (p := p) (lam := lam)
          (f₀ := fun y => f 1 (p, y)) (f₁ := fun y => f 2 (p, y)) (f₂ := fun y => f 0 (p, y))
          (u₁ := fun y => u 2 (p, y)) (u₂ := fun y => u 0 (p, y))
          Metric.isOpen_ball Metric.isOpen_ball ⟨-(x1b + x0b), Metric.mem_ball_self hq2⟩ ⟨x0b, Metric.mem_ball_self hq2⟩
          ((hu_c1 2).mono (fun z hz => (hI2s (hT2 (hU2 hz))).1))
          ((hu_c1 0).mono (fun x hx => (hI0s (hJ0as (hT0 (hJ0bs (hU0 hx))))).1))
          ((hf_c1 2).mono (fun z hz => (hI2s (hT2 (hU2 hz))).1))
          ((hf_c1 0).mono (fun x hx => (hI0s (hJ0as (hT0 (hJ0bs (hU0 hx))))).1))
          (fun z hz x hx => ((hprop 1 p (-(z + x)) hp (hI1s (hJ1as (hT1 (hJ1bs (hU1 (hUsum z hz x hx)))))).1).2.2.2.2.1).differentiableAt)
          (fun z hz x hx => add_pos (hprop 2 p z hp (hI2s (hT2 (hU2 hz))).1).1 (hprop 0 p x hp (hI0s (hJ0as (hT0 (hJ0bs (hU0 hx))))).1).1)
          (fun z hz x hx h0 => (hS1 (hJ1as (hT1 (hJ1bs (hU1 (hUsum z hz x hx)))))).2 (by linarith))
          (fun z hz x hx => by
            have := (hF p ![x, -(z + x), z] hp
              (fun i => by fin_cases i; exact (hI0s (hJ0as (hT0 (hJ0bs (hU0 hx))))).1; exact (hI1s (hJ1as (hT1 (hJ1bs (hU1 (hUsum z hz x hx)))))).1; exact (hI2s (hT2 (hU2 hz))).1)
              (by simp [Matrix.cons_val])).2.1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            rw [add_comm (u 0 (p, x)) (u 2 (p, z))] at this
            linarith)
      obtain ⟨J2c, J0c, hJ2c, hJ0c, ⟨x2c, hx2c⟩, ⟨x0c, hx0c⟩, hJ2cs, hJ0cs, hcd2⟩ := hboot2
      obtain ⟨q3, hq3, hV0, hV1, hV2, hVsum⟩ := exists_triple_balls hJ0c hJ1b hJ2c
        hx0c (hU1 (hUsum x2c (hJ2cs hx2c) x0c (hJ0cs hx0c))) hx2c (by ring)
      -- Now shrink symmetrically so that for every pair i ≠ j, ball (c_i) r × ball (c_j) r maps into I_k
      let V0 := Metric.ball x0c q3
      let V1 := Metric.ball (-(x2c + x0c)) q3
      let V2 := Metric.ball x2c (2 * q3)
      have hV0_in : V0 ⊆ I0 := fun x hx => hJ0as (hT0 (hJ0bs (hU0 (hJ0cs (hV0 hx)))))
      have hV1_in : V1 ⊆ I1 := fun y hy => hJ1as (hT1 (hJ1bs (hV1 hy)))
      have hV2_in : V2 ⊆ I2 := fun z hz => hT2 (hU2 (hJ2cs (hV2 hz)))
      have hcd0V : ContDiffOn ℝ 5 (fun y => u 0 (p, y)) V0 := hcd0.mono (fun x hx => hT0 (hJ0bs (hU0 (hJ0cs (hV0 hx)))))
      have hcd1V : ContDiffOn ℝ 5 (fun y => u 1 (p, y)) V1 := hcd1.mono (fun y hy => hV1 hy)
      have hcd2V : ContDiffOn ℝ 5 (fun y => u 2 (p, y)) V2 := hcd2.mono (fun z hz => hV2 hz)
      have hV0_B : V0 ⊆ B0 := hV0_in.trans hI0s
      have hV1_B : V1 ⊆ B1 := hV1_in.trans hI1s
      have hV2_B : V2 ⊆ B2 := hV2_in.trans hI2s
      -- Pair equations (M) on V0 × V1, then classify (0,1)
      have hM01 : ∀ x ∈ V0, ∀ y ∈ V1,
          M_expr (x + y) (u 0 (p, x) + u 1 (p, y)) (deriv (fun t => u 0 (p, t)) x)
            (deriv (fun t => u 1 (p, t)) y) (deriv (deriv (fun t => u 0 (p, t))) x)
            (deriv (deriv (fun t => u 1 (p, t))) y) = 0 :=
        pair_equation_M Metric.isOpen_ball Metric.isOpen_ball hcd0V hcd1V
          (F := fun x => (1 - α) / 2 * f 0 (p, x))
          (G := fun y => (1 - α) / 2 * f 1 (p, y))
          (Ψ := fun z => -((3 * α - 1) / 2 * f 2 (p, -z) + (1 - α) / 2 * f 2 (p, -z) - p + lam * z))
          (contDiffOn_const.mul ((hf_c1 0).mono (fun x hx => (hV0_B hx).1)))
          (contDiffOn_const.mul ((hf_c1 1).mono (fun y hy => (hV1_B hy).1)))
          (fun x hx y hy => by
            have hd2 := ((hprop 2 p (-(x + y)) hp (hV2_B (hVsum x hx y hy)).1).2.2.2.2.1).differentiableAt
            have hd_neg : DifferentiableAt ℝ (fun z => f 2 (p, -z)) (x + y) := hd2.comp (x + y) differentiableAt_id.neg
            exact ((((hd_neg.const_mul _).add (hd_neg.const_mul _)).sub_const p).add
              (differentiableAt_id.const_mul lam)).neg)
          (fun x hx y hy => add_pos (hprop 0 p x hp (hV0_B hx).1).1 (hprop 1 p y hp (hV1_B hy).1).1)
          (fun x hx y hy => by
            have := (hF p ![x, y, -(x + y)] hp
              (fun i => by fin_cases i; exact (hV0_B hx).1; exact (hV1_B hy).1; exact (hV2_B (hVsum x hx y hy)).1)
              (by simp [Matrix.cons_val])).2.2
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            rw [neg_div] at this; linarith)
      obtain ⟨W0a, W1a, hW0a, hW1a, _, _, ⟨w0a, hw0a⟩, ⟨w1a, hw1a⟩, hW0as, hW1as, hp01a⟩ :=
        pair_classify Metric.isOpen_ball Metric.isOpen_ball ⟨x0c, Metric.mem_ball_self hq3⟩
          ⟨-(x2c + x0c), Metric.mem_ball_self hq3⟩ hcd0V hcd1V
          (fun x hx y hy => add_pos (hprop 0 p x hp (hV0_B hx).1).1 (hprop 1 p y hp (hV1_B hy).1).1)
          (fun x hx y hy h0 => (hS2 (hV2_in (hVsum x hx y hy))).2 (by linarith)) hM01
      -- Helper to pick a symmetric radius r where ball a r × ball b r ⊆ ball c (2*r) ⊆ Ic and similarly for all 3 pairs
      have hsym_ball : ∀ {Ia Ib Ic : Set ℝ} {ca cb cc : ℝ},
          IsOpen Ia → IsOpen Ib → IsOpen Ic → ca ∈ Ia → cb ∈ Ib → cc ∈ Ic → ca + cb + cc = 0 →
          ∃ s > 0,
            Metric.ball ca (2 * s) ⊆ Ia ∧ Metric.ball cb (2 * s) ⊆ Ib ∧ Metric.ball cc (2 * s) ⊆ Ic ∧
            (∀ x ∈ Metric.ball ca s, ∀ y ∈ Metric.ball cb s, -(x + y) ∈ Metric.ball cc (2 * s)) ∧
            (∀ x ∈ Metric.ball ca s, ∀ z ∈ Metric.ball cc s, -(x + z) ∈ Metric.ball cb (2 * s)) ∧
            (∀ y ∈ Metric.ball cb s, ∀ z ∈ Metric.ball cc s, -(y + z) ∈ Metric.ball ca (2 * s)) := by
        intro Ia Ib Ic ca cb cc hIa hIb hIc hca hcb hcc hcs
        obtain ⟨ra, hra, ha⟩ := Metric.isOpen_iff.mp hIa ca hca
        obtain ⟨rb, hrb, hb⟩ := Metric.isOpen_iff.mp hIb cb hcb
        obtain ⟨rc, hrc, hc⟩ := Metric.isOpen_iff.mp hIc cc hcc
        set s := min ra (min rb rc) / 2 with hs_def
        have hmin_pos : 0 < min ra (min rb rc) := lt_min hra (lt_min hrb hrc)
        have hs : 0 < s := by rw [hs_def]; linarith
        refine ⟨s, hs,
          (Metric.ball_subset_ball (by rw [hs_def]; linarith [min_le_left ra (min rb rc)])).trans ha,
          (Metric.ball_subset_ball (by rw [hs_def]; linarith [(min_le_right ra (min rb rc)).trans (min_le_left rb rc)])).trans hb,
          (Metric.ball_subset_ball (by rw [hs_def]; linarith [(min_le_right ra (min rb rc)).trans (min_le_right rb rc)])).trans hc,
          ?_, ?_, ?_⟩
        · intro x hx y hy
          rw [Metric.mem_ball, Real.dist_eq, show -(x + y) - cc = -((x - ca) + (y - cb)) by linarith, abs_neg]
          have h1 : |x - ca| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : |y - cb| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          linarith [abs_add_le (x - ca) (y - cb)]
        · intro x hx z hz
          rw [Metric.mem_ball, Real.dist_eq, show -(x + z) - cb = -((x - ca) + (z - cc)) by linarith, abs_neg]
          have h1 : |x - ca| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 : |z - cc| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hz
          linarith [abs_add_le (x - ca) (z - cc)]
        · intro y hy z hz
          rw [Metric.mem_ball, Real.dist_eq, show -(y + z) - ca = -((y - cb) + (z - cc)) by linarith, abs_neg]
          have h1 : |y - cb| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          have h2 : |z - cc| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hz
          linarith [abs_add_le (y - cb) (z - cc)]
      -- Classify (0,2)
      obtain ⟨s1, hs1, hX0, hX1, hX2, _, hX02, _⟩ := hsym_ball hW0a hW1a Metric.isOpen_ball
        hw0a hw1a (hVsum w0a (hW0as hw0a) w1a (hW1as hw1a)) (by ring)
      have hs1_sub : s1 ≤ 2 * s1 := by linarith
      have hM02 : ∀ x ∈ Metric.ball w0a s1, ∀ z ∈ Metric.ball (-(w0a + w1a)) s1,
          M_expr (x + z) (u 0 (p, x) + u 2 (p, z)) (deriv (fun t => u 0 (p, t)) x)
            (deriv (fun t => u 2 (p, t)) z) (deriv (deriv (fun t => u 0 (p, t))) x)
            (deriv (deriv (fun t => u 2 (p, t))) z) = 0 :=
        pair_equation_M Metric.isOpen_ball Metric.isOpen_ball
          (hcd0V.mono ((Metric.ball_subset_ball hs1_sub).trans (hX0.trans hW0as)))
          (hcd2V.mono ((Metric.ball_subset_ball hs1_sub).trans hX2))
          (F := fun x => (1 - α) / 2 * f 0 (p, x))
          (G := fun z => (1 - α) / 2 * f 2 (p, z))
          (Ψ := fun w => -((3 * α - 1) / 2 * f 1 (p, -w) + (1 - α) / 2 * f 1 (p, -w) - p + lam * w))
          (contDiffOn_const.mul ((hf_c1 0).mono (fun x hx => (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub hx)))).1)))
          (contDiffOn_const.mul ((hf_c1 2).mono (fun z hz => (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub hz))).1)))
          (fun x hx z hz => by
            have hd1 := ((hprop 1 p (-(x + z)) hp (hV1_B (hW1as (hX1 (hX02 x hx z hz)))).1).2.2.2.2.1).differentiableAt
            have hd_neg : DifferentiableAt ℝ (fun w => f 1 (p, -w)) (x + z) := hd1.comp (x + z) differentiableAt_id.neg
            exact ((((hd_neg.const_mul _).add (hd_neg.const_mul _)).sub_const p).add
              (differentiableAt_id.const_mul lam)).neg)
          (fun x hx z hz => add_pos (hprop 0 p x hp (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub hx)))).1).1
            (hprop 2 p z hp (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub hz))).1).1)
          (fun x hx z hz => by
            have := (hF p ![x, -(x + z), z] hp
              (fun i => by
                fin_cases i
                · exact (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub hx)))).1
                · exact (hV1_B (hW1as (hX1 (hX02 x hx z hz)))).1
                · exact (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub hz))).1)
              (by simp [Matrix.cons_val])).2.1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            rw [neg_div] at this; linarith)
      obtain ⟨W0b, W2b, hW0b, hW2b, _, _, ⟨w0b, hw0b⟩, ⟨w2b, hw2b⟩, hW0bs, hW2bs, hp02b⟩ :=
        pair_classify Metric.isOpen_ball Metric.isOpen_ball ⟨w0a, Metric.mem_ball_self hs1⟩
          ⟨-(w0a + w1a), Metric.mem_ball_self hs1⟩
          (hcd0V.mono ((Metric.ball_subset_ball hs1_sub).trans (hX0.trans hW0as)))
          (hcd2V.mono ((Metric.ball_subset_ball hs1_sub).trans hX2))
          (fun x hx z hz => add_pos (hprop 0 p x hp (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub hx)))).1).1
            (hprop 2 p z hp (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub hz))).1).1)
          (fun x hx z hz h0 => (hS1 (hV1_in (hW1as (hX1 (hX02 x hx z hz))))).2 (by linarith)) hM02
      -- Classify (1,2)
      have hw1b : -(w0b + w2b) ∈ W1a := hX1 (hX02 w0b (hW0bs hw0b) w2b (hW2bs hw2b))
      obtain ⟨s2, hs2, hY0, hY1, hY2, _, _, hY12⟩ := hsym_ball hW0b hW1a hW2b
        hw0b hw1b hw2b (by ring)
      have hs2_sub : s2 ≤ 2 * s2 := by linarith
      have hM12 : ∀ y ∈ Metric.ball (-(w0b + w2b)) s2, ∀ z ∈ Metric.ball w2b s2,
          M_expr (y + z) (u 1 (p, y) + u 2 (p, z)) (deriv (fun t => u 1 (p, t)) y)
            (deriv (fun t => u 2 (p, t)) z) (deriv (deriv (fun t => u 1 (p, t))) y)
            (deriv (deriv (fun t => u 2 (p, t))) z) = 0 :=
        pair_equation_M Metric.isOpen_ball Metric.isOpen_ball
          (hcd1V.mono ((Metric.ball_subset_ball hs2_sub).trans (hY1.trans hW1as)))
          (hcd2V.mono ((Metric.ball_subset_ball hs2_sub).trans (hY2.trans (hW2bs.trans ((Metric.ball_subset_ball hs1_sub).trans hX2)))))
          (F := fun y => (1 - α) / 2 * f 1 (p, y))
          (G := fun z => (1 - α) / 2 * f 2 (p, z))
          (Ψ := fun w => -((3 * α - 1) / 2 * f 0 (p, -w) + (1 - α) / 2 * f 0 (p, -w) - p + lam * w))
          (contDiffOn_const.mul ((hf_c1 1).mono (fun y hy => (hV1_B (hW1as (hY1 (Metric.ball_subset_ball hs2_sub hy)))).1)))
          (contDiffOn_const.mul ((hf_c1 2).mono (fun z hz => (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub (hW2bs (hY2 (Metric.ball_subset_ball hs2_sub hz)))))).1)))
          (fun y hy z hz => by
            have hd0 := ((hprop 0 p (-(y + z)) hp (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub (hW0bs (hY0 (hY12 y hy z hz))))))).1).2.2.2.2.1).differentiableAt
            have hd_neg : DifferentiableAt ℝ (fun w => f 0 (p, -w)) (y + z) := hd0.comp (y + z) differentiableAt_id.neg
            exact ((((hd_neg.const_mul _).add (hd_neg.const_mul _)).sub_const p).add
              (differentiableAt_id.const_mul lam)).neg)
          (fun y hy z hz => add_pos (hprop 1 p y hp (hV1_B (hW1as (hY1 (Metric.ball_subset_ball hs2_sub hy)))).1).1
            (hprop 2 p z hp (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub (hW2bs (hY2 (Metric.ball_subset_ball hs2_sub hz)))))).1).1)
          (fun y hy z hz => by
            have := (hF p ![-(y + z), y, z] hp
              (fun i => by
                fin_cases i
                · exact (hV0_B (hW0as (hX0 (Metric.ball_subset_ball hs1_sub (hW0bs (hY0 (hY12 y hy z hz))))))).1
                · exact (hV1_B (hW1as (hY1 (Metric.ball_subset_ball hs2_sub hy)))).1
                · exact (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub (hW2bs (hY2 (Metric.ball_subset_ball hs2_sub hz)))))).1)
              (by simp [Matrix.cons_val])).1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
            rw [neg_div] at this; linarith)
      obtain ⟨K1, K2, hK1, hK2, _, _, ⟨k1, hk1⟩, ⟨k2, hk2⟩, hK1s, hK2s, hp12c⟩ :=
        pair_classify Metric.isOpen_ball Metric.isOpen_ball ⟨-(w0b + w2b), Metric.mem_ball_self hs2⟩
          ⟨w2b, Metric.mem_ball_self hs2⟩
          (hcd1V.mono ((Metric.ball_subset_ball hs2_sub).trans (hY1.trans hW1as)))
          (hcd2V.mono ((Metric.ball_subset_ball hs2_sub).trans (hY2.trans (hW2bs.trans ((Metric.ball_subset_ball hs1_sub).trans hX2)))))
          (fun y hy z hz => add_pos (hprop 1 p y hp (hV1_B (hW1as (hY1 (Metric.ball_subset_ball hs2_sub hy)))).1).1
            (hprop 2 p z hp (hV2_B (hX2 (Metric.ball_subset_ball hs1_sub (hW2bs (hY2 (Metric.ball_subset_ball hs2_sub hz)))))).1).1)
          (fun y hy z hz h0 => (hS0 (hV0_in (hW0as (hX0 (Metric.ball_subset_ball hs1_sub (hW0bs (hY0 (hY12 y hy z hz)))))))).2 (by linarith)) hM12
      -- Assemble K0, K1, K2 with triple summing to 0 and apply step4_all_const!
      let K0 := Metric.ball w0b (2 * s2)
      have hK0s : K0 ⊆ W0b := hY0
      have hK0_V : K0 ⊆ V0 := hK0s.trans (hW0bs.trans ((Metric.ball_subset_ball hs1_sub).trans (hX0.trans hW0as)))
      have hK1_V : K1 ⊆ V1 := hK1s.trans ((Metric.ball_subset_ball hs2_sub).trans (hY1.trans hW1as))
      have hK2_V : K2 ⊆ V2 := hK2s.trans ((Metric.ball_subset_ball hs2_sub).trans (hY2.trans (hW2bs.trans ((Metric.ball_subset_ball hs1_sub).trans hX2))))
      have hK0_W0a : K0 ⊆ W0a := hK0s.trans (hW0bs.trans ((Metric.ball_subset_ball hs1_sub).trans hX0))
      have hK1_W1a : K1 ⊆ W1a := hK1s.trans ((Metric.ball_subset_ball hs2_sub).trans hY1)
      have hK2_W2b : K2 ⊆ W2b := hK2s.trans ((Metric.ball_subset_ball hs2_sub).trans hY2)
      have hK0_ne : K0.Nonempty := ⟨-(k1 + k2), hY12 k1 (hK1s hk1) k2 (hK2s hk2)⟩
      have ⟨hc0, hc1, hc2⟩ := step4_all_const E.hα0 E.hα1
        Metric.isOpen_ball hK1 hK2 hK0_ne ⟨k1, hk1⟩ ⟨k2, hk2⟩
        (hcd0V.mono hK0_V) (hcd1V.mono hK1_V) (hcd2V.mono hK2_V)
        ((hf_c1 0).mono (fun x hx => (hV0_B (hK0_V hx)).1))
        ((hf_c1 1).mono (fun y hy => (hV1_B (hK1_V hy)).1))
        ((hf_c1 2).mono (fun z hz => (hV2_B (hK2_V hz)).1))
        (fun x hx => (hprop 0 p x hp (hV0_B (hK0_V hx)).1).1)
        (fun y hy => (hprop 1 p y hp (hV1_B (hK1_V hy)).1).1)
        (fun z hz => (hprop 2 p z hp (hV2_B (hK2_V hz)).1).1)
        (fun a b c ha hb hc hsum => (hF p ![a, b, c] hp
          (fun i => by fin_cases i; exact (hV0_B (hK0_V ha)).1; exact (hV1_B (hK1_V hb)).1; exact (hV2_B (hK2_V hc)).1) hsum).1)
        (fun a b c ha hb hc hsum => (hF p ![a, b, c] hp
          (fun i => by fin_cases i; exact (hV0_B (hK0_V ha)).1; exact (hV1_B (hK1_V hb)).1; exact (hV2_B (hK2_V hc)).1) hsum).2.1)
        (fun a b c ha hb hc hsum => (hF p ![a, b, c] hp
          (fun i => by fin_cases i; exact (hV0_B (hK0_V ha)).1; exact (hV1_B (hK1_V hb)).1; exact (hV2_B (hK2_V hc)).1) hsum).2.2)
        (hp01a.mono hK0_W0a hK1_W1a) (hp02b.mono hK0s hK2_W2b) hp12c
        ⟨-(k1 + k2), k1, k2, hY12 k1 (hK1s hk1) k2 (hK2s hk2), hk1, hk2, by ring⟩
      exact ⟨K0, K1, K2, Metric.isOpen_ball, hK1, hK2, hK0_ne, ⟨k1, hk1⟩, ⟨k2, hk2⟩,
        hK0_V.trans hV0_B, hK1_V.trans hV1_B, hK2_V.trans hV2_B, hc0, hc1, hc2⟩
    -- Finish hu_const_p using isConstOn_of_dense_local_const
    intro i
    refine isConstOn_of_dense_local_const Metric.isOpen_ball (convex_ball _ _)
      ⟨y0 i, Metric.mem_ball_self hδ⟩ (hu_c1 i) fun x0 hx0 ε hε => ?_
    fin_cases i
    · have hdiff_lt : |x0 - y0 0| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx0
      have hb : y0 1 - (x0 - y0 0) / 2 ∈ Metric.ball (y0 1) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 1 - (x0 - y0 0) / 2 - y0 1 = -(x0 - y0 0) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hc : y0 2 - (x0 - y0 0) / 2 ∈ Metric.ball (y0 2) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 2 - (x0 - y0 0) / 2 - y0 2 = -(x0 - y0 0) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      obtain ⟨K0, _, _, hK0, _, _, hK0ne, _, _, hK0s, _, _, hc0, _, _⟩ :=
        hlocal_const x0 _ _ hx0 hb hc (by linarith) ε hε
      exact ⟨K0, hK0, hK0ne, hK0s, hc0⟩
    · have hdiff_lt : |x0 - y0 1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx0
      have ha : y0 0 - (x0 - y0 1) / 2 ∈ Metric.ball (y0 0) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 0 - (x0 - y0 1) / 2 - y0 0 = -(x0 - y0 1) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hc : y0 2 - (x0 - y0 1) / 2 ∈ Metric.ball (y0 2) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 2 - (x0 - y0 1) / 2 - y0 2 = -(x0 - y0 1) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      obtain ⟨_, K1, _, _, hK1, _, _, hK1ne, _, _, hK1s, _, _, hc1, _⟩ :=
        hlocal_const _ x0 _ ha hx0 hc (by linarith) ε hε
      exact ⟨K1, hK1, hK1ne, hK1s, hc1⟩
    · have hdiff_lt : |x0 - y0 2| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx0
      have ha : y0 0 - (x0 - y0 2) / 2 ∈ Metric.ball (y0 0) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 0 - (x0 - y0 2) / 2 - y0 0 = -(x0 - y0 2) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hb : y0 1 - (x0 - y0 2) / 2 ∈ Metric.ball (y0 1) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show y0 1 - (x0 - y0 2) / 2 - y0 1 = -(x0 - y0 2) / 2 by ring,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      obtain ⟨_, _, K2, _, _, hK2, _, _, hK2ne, _, _, hK2s, _, _, hc2⟩ :=
        hlocal_const _ _ x0 ha hb hx0 (by linarith) ε hε
      exact ⟨K2, hK2, hK2ne, hK2s, hc2⟩
  -- Step 4 conclusion on ball (y0 i) δ for every p ∈ ball p0 δ
  set γ := (3 * α - 1) / 2
  have hstep4 : ∀ p ∈ Metric.ball p0 δ, 0 < γ ∧
      (∀ i : Fin 3, ∀ y ∈ Metric.ball (y0 i) δ, u i (p, y) = u 0 (p, y0 0)) ∧
      (∀ i : Fin 3, ∀ y ∈ Metric.ball (y0 i) δ,
        f i (p, y) = p + y * (lam + 1 / (2 * u 0 (p, y0 0))) / γ) := by
    intro p hp
    have hf_c1 : ∀ i, ContDiffOn ℝ 1 (fun y => f i (p, y)) (Metric.ball (y0 i) δ) := fun i =>
      ((hf_cd i).of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hp, hy⟩)
    have hpt : ∀ (a b c : ℝ),
        a ∈ Metric.ball (y0 0) δ → b ∈ Metric.ball (y0 1) δ → c ∈ Metric.ball (y0 2) δ →
        a + b + c = 0 →
        0 < γ ∧ u 0 (p, a) = u 0 (p, y0 0) ∧ u 1 (p, b) = u 0 (p, y0 0) ∧ u 2 (p, c) = u 0 (p, y0 0) ∧
        f 0 (p, a) = p + a * (lam + 1 / (2 * u 0 (p, y0 0))) / γ ∧
        f 1 (p, b) = p + b * (lam + 1 / (2 * u 0 (p, y0 0))) / γ ∧
        f 2 (p, c) = p + c * (lam + 1 / (2 * u 0 (p, y0 0))) / γ := by
      intro a b c ha hb hc hsum
      obtain ⟨up, hup, hγ, hu0, hu1, hu2, hf0, hf1, hf2⟩ :=
        step4_const_implies_linear E.hα0 E.hα1 E.hlam
          Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_ball
          (hf_c1 0) (hf_c1 1) (hf_c1 2)
          (fun y hy => (hprop 0 p y hp hy).1) (fun y hy => (hprop 1 p y hp hy).1)
          (fun y hy => (hprop 2 p y hp hy).1)
          (hu_const_p p hp 0) (hu_const_p p hp 1) (hu_const_p p hp 2)
          (fun x y z hx hy hz hs' => (hF p ![x, y, z] hp
            (fun i => by fin_cases i; exact hx; exact hy; exact hz) hs').1)
          (fun x y z hx hy hz hs' => (hF p ![x, y, z] hp
            (fun i => by fin_cases i; exact hx; exact hy; exact hz) hs').2.1)
          (fun x y z hx hy hz hs' => (hF p ![x, y, z] hp
            (fun i => by fin_cases i; exact hx; exact hy; exact hz) hs').2.2)
          ha hb hc hsum (hprop 0 p a hp ha).2.2.2.2.2
      obtain ⟨c0, hc0⟩ := hu_const_p p hp 0
      dsimp only at hu0 hc0
      have hup_eq : up = u 0 (p, y0 0) := by
        rw [← hu0, hc0 a ha, hc0 (y0 0) (Metric.mem_ball_self hδ)]
      subst hup_eq
      exact ⟨hγ, hu0, hu1, hu2, hf0, hf1, hf2⟩
    have h00 := hpt (y0 0) (y0 1) (y0 2) (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ)
      (Metric.mem_ball_self hδ) hsum0
    refine ⟨h00.1, ?_, ?_⟩
    · intro i y hy
      fin_cases i
      · obtain ⟨c0, hc0⟩ := hu_const_p p hp 0
        change u 0 (p, y) = u 0 (p, y0 0)
        dsimp only at hc0; rw [hc0 y hy, hc0 (y0 0) (Metric.mem_ball_self hδ)]
      · obtain ⟨c1, hc1⟩ := hu_const_p p hp 1
        change u 1 (p, y) = u 0 (p, y0 0)
        dsimp only at hc1; rw [hc1 y hy, ← hc1 (y0 1) (Metric.mem_ball_self hδ), h00.2.2.1]
      · obtain ⟨c2, hc2⟩ := hu_const_p p hp 2
        change u 2 (p, y) = u 0 (p, y0 0)
        dsimp only at hc2; rw [hc2 y hy, ← hc2 (y0 2) (Metric.mem_ball_self hδ), h00.2.2.2.1]
    · intro i y hy
      fin_cases i
      · have hdiff_lt : |y - y0 0| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have hb : y0 1 - (y - y0 0) / 2 ∈ Metric.ball (y0 1) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 1 - (y - y0 0) / 2 - y0 1 = -(y - y0 0) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hc : y0 2 - (y - y0 0) / 2 ∈ Metric.ball (y0 2) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 2 - (y - y0 0) / 2 - y0 2 = -(y - y0 0) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact (hpt y _ _ hy hb hc (by linarith)).2.2.2.2.1
      · have hdiff_lt : |y - y0 1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have ha : y0 0 - (y - y0 1) / 2 ∈ Metric.ball (y0 0) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 0 - (y - y0 1) / 2 - y0 0 = -(y - y0 1) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hc : y0 2 - (y - y0 1) / 2 ∈ Metric.ball (y0 2) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 2 - (y - y0 1) / 2 - y0 2 = -(y - y0 1) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact (hpt _ y _ ha hy hc (by linarith)).2.2.2.2.2.1
      · have hdiff_lt : |y - y0 2| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have ha : y0 0 - (y - y0 2) / 2 ∈ Metric.ball (y0 0) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 0 - (y - y0 2) / 2 - y0 0 = -(y - y0 2) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hb : y0 1 - (y - y0 2) / 2 ∈ Metric.ball (y0 1) δ := by
          rw [Metric.mem_ball, Real.dist_eq, show y0 1 - (y - y0 2) / 2 - y0 1 = -(y - y0 2) / 2 by ring,
            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact (hpt _ _ y ha hb hy (by linarith)).2.2.2.2.2.2
  -- Step 5: differentiate x_0(p, p + y / k(p)) = y in p at p0 to get k(p0) = u(p0) = (3α - 2) / (2λ)
  let up : ℝ → ℝ := fun p => u 0 (p, y0 0)
  let k : ℝ → ℝ := fun p => γ / (lam + 1 / (2 * up p))
  have hp0_mem : p0 ∈ Metric.ball p0 δ := Metric.mem_ball_self hδ
  have hγ_pos : 0 < γ := (hstep4 p0 hp0_mem).1
  have hup_pos : ∀ p ∈ Metric.ball p0 δ, 0 < up p := fun p hp =>
    (hprop 0 p (y0 0) hp (Metric.mem_ball_self hδ)).1
  have hk_pos : ∀ p ∈ Metric.ball p0 δ, 0 < k p := fun p hp =>
    div_pos hγ_pos (by have := hup_pos p hp; have := E.hlam; positivity)
  have hup_diff : DifferentiableAt ℝ up p0 := by
    have hcd : ContDiffAt ℝ 1 (fun p => u 0 (p, y0 0)) p0 :=
      ((hu_cd 0).contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨hp0_mem, Metric.mem_ball_self hδ⟩)).comp p0 (contDiffAt_id.prodMk contDiffAt_const)
    exact hcd.differentiableAt (by norm_num)
  have hk_diff : DifferentiableAt ℝ k p0 := by
    have hup0_ne : 2 * up p0 ≠ 0 := by linarith [hup_pos p0 hp0_mem]
    have hden_ne : lam + 1 / (2 * up p0) ≠ 0 := ne_of_gt (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)
    exact (hasDerivAt_const p0 γ |>.fun_div
      ((hasDerivAt_const p0 lam).fun_add
        ((hasDerivAt_const p0 1).fun_div (hup_diff.hasDerivAt.const_mul 2) hup0_ne)) hden_ne).differentiableAt
  have hk_lin : ∀ y ∈ Metric.ball (y0 0) δ,
      (deriv k p0 / k p0) * y + (up p0 - k p0) = 0 := by
    intro y hy
    have hk0_ne : k p0 ≠ 0 := ne_of_gt (hk_pos p0 hp0_mem)
    have hconst : (fun p => E.x 0 (p, p + y / k p)) =ᶠ[𝓝 p0] fun _ => y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp0_mem] with p hp
      have hf_eq : f 0 (p, y) = p + y / k p := by
        have := (hstep4 p hp).2.2 0 y hy
        dsimp [k, up]
        have hden_ne : lam + 1 / (2 * up p) ≠ 0 := ne_of_gt (by have := hup_pos p hp; have := E.hlam; positivity)
        have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
        rw [this]; field_simp
      rw [← hf_eq]
      exact (hprop 0 p y hp hy).2.1
    have hs_eq : p0 + y / k p0 = f 0 (p0, y) := by
      have := (hstep4 p0 hp0_mem).2.2 0 y hy
      dsimp [k, up]
      have hden_ne : lam + 1 / (2 * up p0) ≠ 0 := ne_of_gt (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)
      have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
      rw [this]; field_simp
    have hs_int : p0 + y / k p0 ∈ Ioo lo hi := by
      rw [hs_eq]; exact (hprop 0 p0 y hp0_mem hy).2.2.2.1
    have harg_d : HasDerivAt (fun p => (p, p + y / k p))
        (1, 1 + (0 * k p0 - y * deriv k p0) / k p0 ^ 2) p0 :=
      (hasDerivAt_id p0).prodMk ((hasDerivAt_id p0).fun_add
        ((hasDerivAt_const p0 y).fun_div hk_diff.hasDerivAt hk0_ne))
    have hx_d : HasFDerivAt (E.x 0) (fderiv ℝ (E.x 0) (p0, p0 + y / k p0)) (p0, p0 + y / k p0) :=
      ((E.contDiffAt_x 0 (hP_sub hp0_mem) hs_int).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp_d := hx_d.comp_hasDerivAt p0 harg_d
    have h0 := (hcomp_d.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const p0 y)
    have hsplit : ((1 : ℝ), 1 + (0 * k p0 - y * deriv k p0) / k p0 ^ 2) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 - y * deriv k p0 / k p0 ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp <;> ring
    rw [hsplit, map_add, map_smul, map_smul, ← E.dp_eq_fderiv 0 (hP_sub hp0_mem) hs_int,
      ← E.ds_eq_fderiv 0 (hP_sub hp0_mem) hs_int] at h0
    simp only [smul_eq_mul, one_mul] at h0
    have hdp_val : E.dp 0 (p0, p0 + y / k p0) = -up p0 := by
      rw [hs_eq]
      have h1 := (hprop 0 p0 y hp0_mem hy).2.2.1
      have h2 := (hstep4 p0 hp0_mem).2.1 0 y hy
      linarith
    have hds_val : E.ds 0 (p0, p0 + y / k p0) = k p0 := by
      rw [hs_eq]
      have hdy := (hprop 0 p0 y hp0_mem hy).2.2.2.2.1
      have hlin : HasDerivAt (fun y' => p0 + y' / k p0) (1 / k p0) y := by
        simpa using (hasDerivAt_const y p0).fun_add ((hasDerivAt_id y).div_const (k p0))
      have heq_f : (fun y' => f 0 (p0, y')) =ᶠ[𝓝 y] fun y' => p0 + y' / k p0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun y' hy' => by
          have := (hstep4 p0 hp0_mem).2.2 0 y' hy'
          dsimp [k, up]
          have hden_ne : lam + 1 / (2 * up p0) ≠ 0 := ne_of_gt (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)
          have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
          rw [this]; field_simp
      have hinv : 1 / E.ds 0 (p0, f 0 (p0, y)) = 1 / k p0 :=
        (hdy.congr_of_eventuallyEq heq_f.symm).unique hlin
      exact inv_injective (by simpa [one_div] using hinv)
    rw [hdp_val, hds_val] at h0
    field_simp at h0 ⊢
    linarith
  obtain ⟨_, _, hku_eq⟩ := poly2_eq_zero_of_open Metric.isOpen_ball
    ⟨y0 0, Metric.mem_ball_self hδ⟩ (a := 0) (b := deriv k p0 / k p0) (c := up p0 - k p0)
    (fun y hy => by simpa using hk_lin y hy)
  have hk_eq_up : k p0 = up p0 := by linarith
  have hup_val : up p0 = (3 * α - 2) / (2 * lam) := by
    have hlam_ne : lam ≠ 0 := ne_of_gt E.hlam
    have hup0_ne : up p0 ≠ 0 := ne_of_gt (hup_pos p0 hp0_mem)
    have hden_ne : lam + 1 / (2 * up p0) ≠ 0 := ne_of_gt (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)
    have h := hk_eq_up
    dsimp [k, γ] at h
    field_simp at h ⊢
    rw [div_eq_one_iff_eq (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)] at h
    linarith
  have hα_gt : 2 / 3 < α := by
    have hpos : 0 < (3 * α - 2) / (2 * lam) := hup_val ▸ hup_pos p0 hp0_mem
    have hnum : 0 < 3 * α - 2 := by
      have := mul_pos hpos (by linarith [E.hlam] : 0 < 2 * lam)
      rwa [div_mul_cancel₀ _ (by linarith [E.hlam] : 2 * lam ≠ 0)] at this
    linarith
  refine ⟨hα_gt, fun i => ?_⟩
  have hf_eq := (hstep4 p0 hp0_mem).2.2 i (y0 i) (Metric.mem_ball_self hδ)
  rw [hf_val i] at hf_eq
  have hval : (lam + 1 / (2 * up p0)) / γ = (k p0)⁻¹ := by
    dsimp [k]; rw [inv_div]
  change y0 i = (3 * α - 2) / (2 * lam) * (s i - p0)
  rw [← hup_val, ← hk_eq_up]
  have hk0_ne : k p0 ≠ 0 := ne_of_gt (hk_pos p0 hp0_mem)
  change s i = p0 + y0 i * (lam + 1 / (2 * up p0)) / γ at hf_eq
  have hf_eq' : s i = p0 + y0 i / k p0 := by
    rw [hf_eq]; dsimp [k]
    have hden_ne : lam + 1 / (2 * up p0) ≠ 0 := ne_of_gt (by have := hup_pos p0 hp0_mem; have := E.hlam; positivity)
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
    field_simp
  field_simp at hf_eq'
  linarith

/-- Main theorem (Du and Zhu, JET 2017, Section 4, p. 296):
    In every `C^2` ex post equilibrium for `n = 3`, `α ∈ (0, 1)`, `λ > 0`, at every clearing
    price `p*(s)` for `s ∈ [lo, hi]^3`, `x_i(p*(s), s_i) = (3α - 2) / (2λ) * (s_i - p*(s))`. -/
theorem du_zhu_three_traders {α lam lo hi : ℝ} (E : EqClass α lam lo hi)
    {s : Fin 3 → ℝ} (hs : ∀ i, s i ∈ Icc lo hi) (i : Fin 3) :
    E.x i (E.pStar s, s i) = (3 * α - 2) / (2 * lam) * (s i - E.pStar s) := by
  let c : ℝ := (3 * α - 2) / (2 * lam)
  let mid : ℝ := (lo + hi) / 2
  have hlo_hi := E.hlo_hi
  let sn : ℕ → Fin 3 → ℝ := fun n j => (1 - 1 / ((n : ℝ) + 2)) * s j + (1 / ((n : ℝ) + 2)) * mid
  have hsn_ioo : ∀ n j, sn n j ∈ Ioo lo hi := fun n j => by
    have ht0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have ht1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsj := hs j
    constructor <;> dsimp [sn, mid] <;> nlinarith [hsj.1, hsj.2]
  have hsn_icc : ∀ n j, sn n j ∈ Icc lo hi := fun n j => ⟨(hsn_ioo n j).1.le, (hsn_ioo n j).2.le⟩
  have hsn_tendsto : Tendsto sn atTop (𝓝 s) := by
    rw [tendsto_pi_nhds]; intro j
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]; ring_nf
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := s j))).add
      (hinv.mul (tendsto_const_nhds (x := mid)))
    simpa [sn] using this
  have hp_tendsto : Tendsto (fun n => E.pStar (sn n)) atTop (𝓝 (E.pStar s)) :=
    (E.continuousOn_pStar.continuousWithinAt hs).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_tendsto
        (Eventually.of_forall hsn_icc))
  have hlhs : Tendsto (fun n => E.x i (E.pStar (sn n), sn n i)) atTop (𝓝 (E.x i (E.pStar s, s i))) :=
    (E.hcont i (E.pStar s, s i) ⟨E.hp_mem s hs, hs i⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hp_tendsto.prodMk_nhds (tendsto_pi_nhds.mp hsn_tendsto i))
        (Eventually.of_forall fun n => ⟨E.hp_mem _ (hsn_icc n), hsn_icc n i⟩))
  have hrhs : Tendsto (fun n => c * (sn n i - E.pStar (sn n))) atTop (𝓝 (c * (s i - E.pStar s))) :=
    tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hsn_tendsto i).sub hp_tendsto)
  have heq : ∀ n, E.x i (E.pStar (sn n), sn n i) = c * (sn n i - E.pStar (sn n)) :=
    fun n => (du_zhu_interior E (hsn_ioo n)).2 i
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n => (heq n).symm)

/-- Every equilibrium in `EqClass α lam lo hi` satisfies `2 / 3 < α`. -/
theorem du_zhu_alpha_gt {α lam lo hi : ℝ} (E : EqClass α lam lo hi) : 2 / 3 < α := by
  let s : Fin 3 → ℝ := fun _ => (lo + hi) / 2
  have hs : ∀ i, s i ∈ Ioo lo hi := fun _ => ⟨by dsimp [s]; linarith [E.hlo_hi], by dsimp [s]; linarith [E.hlo_hi]⟩
  exact (du_zhu_interior E hs).1

/-- No equilibrium in `EqClass α lam lo hi` exists when `α ≤ 2 / 3`. -/
theorem du_zhu_empty_of_le {α lam lo hi : ℝ} (hα : α ≤ 2 / 3) : IsEmpty (EqClass α lam lo hi) :=
  ⟨fun E => not_lt.mpr hα (du_zhu_alpha_gt E)⟩

/-- Concrete instance in which all hypotheses of `du_zhu_three_traders` hold together:
    `α = 3/4`, `λ = 1`, signals in `[0, 1]`, prices all of `ℝ`,
    demand `x_i(p, s) = (1/8) * (s - p)`, clearing price `p*(s) = (s 0 + s 1 + s 2) / 3`. -/
noncomputable def concreteEq : EqClass (3 / 4) 1 0 1 :=
  linearEq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem concrete_instance_conclusion (s : Fin 3 → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    concreteEq.P = Set.univ ∧
    concreteEq.pStar s = (s 0 + s 1 + s 2) / 3 ∧
    concreteEq.x i (concreteEq.pStar s, s i) = (1 / 8 : ℝ) * (s i - concreteEq.pStar s) := by
  refine ⟨rfl, rfl, ?_⟩
  have h := du_zhu_three_traders concreteEq hs i
  have hc : (3 * (3 / 4 : ℝ) - 2) / (2 * 1) = 1 / 8 := by norm_num
  rwa [hc] at h

end
end DuZhu

#print axioms DuZhu.du_zhu_three_traders
#print axioms DuZhu.du_zhu_alpha_gt
#print axioms DuZhu.du_zhu_empty_of_le
#print axioms DuZhu.linearEq
#print axioms DuZhu.concreteEq
#print axioms DuZhu.concrete_instance_conclusion
