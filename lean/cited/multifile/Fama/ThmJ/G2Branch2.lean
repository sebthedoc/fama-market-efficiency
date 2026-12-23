import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch

/-!
# General continuous `Λ`: the lower bound from a single Brouwer premise (no continuous branch)

`G2Branch` proves `Branch` for constant `Λ` and under a Lipschitz smallness condition.  For a general
continuous `Λ`, `Branch` (a continuous family of FOC solutions) would need a Leray–Schauder
continuum argument.  It is **not needed**: the IVT step in `ε` and the existence step in `y` can be
merged into ONE Brouwer fixed-point problem on the compact convex box
`B_R × [ε₁, ε₂] ⊂ ℝ^ι × ℝ`,
```
Φ(y, ε) = ( T_ε(y) ,  clamp_{[ε₁,ε₂]}( ε + (f(ε Λ(y)) − N) ) ),   T_ε(y) = √(S/N) • q(ε Λ(y)).
```
* `T_ε` maps `[-R,R]^ι` into itself (`Q_bound`, `m = 0`, `R = √(S/N)·√(A0·Σ_j D_j⁻¹)`);
* `f(ε₁Λ(y)) ≥ N` and `f(ε₂Λ(y)) ≤ N` for **every** `y` (uniform in `y`, from `Λ ≤ hi` and
  `f_le_decay`), so a fixed point of `Φ` cannot sit on the clamp boundary unless the second
  coordinate of the increment vanishes: `f(εΛ(y)) = N`, `y = T_ε(y)`, i.e. `IsEq`.

The only non-Mathlib input is the hypothesis `BrouwerBox ι` (Brouwer's theorem for a continuous
self-map of a compact convex subset of `ℝ^ι × ℝ`; not in Mathlib).  No uniqueness, no
selection, no branch continuity in `ε` is used.
-/

open Matrix Finset
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch

namespace Fama.ThmJ.G2Branch2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-- **Brouwer's fixed-point theorem** on `ℝ^ι × ℝ` (the single premise; not in Mathlib):
every continuous self-map of a nonempty compact convex set has a fixed point. -/
def BrouwerBox (ι : Type*) [Fintype ι] : Prop :=
  ∀ K : Set ((ι → ℝ) × ℝ), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ, ContinuousOn F K → Set.MapsTo F K K →
      ∃ x ∈ K, F x = x

lemma f_near_zero (L : Load ι) {N : ℝ} (hlt : N < E.rhoGen) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ y, N ≤ E.f (fun i => ε1 * L.Λ y i) := by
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
  refine ⟨ε1, hε1pos, fun y => ?_⟩
  have hd : dist (fun i => ε1 * L.Λ y i) 0 < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    have h0 : 0 ≤ ε1 * L.Λ y i := mul_nonneg hε1pos.le (L.lo_pos.le.trans (L.lo_le _ i))
    have h1 : ε1 * L.Λ y i ≤ ε1 * H := mul_le_mul_of_nonneg_left (hΛH _ i) hε1pos.le
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  have := hδ' hd
  rw [Real.dist_eq, abs_lt] at this
  have e : E.f 0 = E.rhoGen := rfl
  linarith [this.1]

lemma f_far (L : Load ι) {N ε1 : ℝ} (hN : 0 < N) (hε1 : 0 < ε1) :
    ∃ ε2 : ℝ, ε1 ≤ ε2 ∧ ∀ y, E.f (fun i => ε2 * L.Λ y i) ≤ N := by
  set ε2 : ℝ := max ε1 (E.S * E.A0 / (N * L.lo)) with hε2
  have hε12 : ε1 ≤ ε2 := le_max_left _ _
  have hε2pos : 0 < ε2 := lt_of_lt_of_le hε1 hε12
  refine ⟨ε2, hε12, fun y => ?_⟩
  have hA0 : 0 ≤ E.A0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hm : 0 ≤ ε2 * L.lo := by have := L.lo_pos; positivity
  have h1 := E.f_le_decay hm (p := fun i => ε2 * L.Λ y i) (fun i =>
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

/-- Coordinates of `q(p)` are bounded uniformly for `p ≥ 0`. -/
lemma qv_abs_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    |E.qv p i| ≤ Real.sqrt (E.A0 * ∑ j, (E.Dv j)⁻¹) := by
  have hQ := Q_bound (E := E) (le_refl (0 : ℝ)) (p := p) hp
  simp only [add_zero, one_pow, div_one] at hQ
  have hA0 : 0 ≤ E.A0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (E.Dv_pos i).le (sq_nonneg _)
  have hs : E.Dv i * E.qv p i ^ 2 ≤ ∑ j, E.Dv j * E.qv p j ^ 2 :=
    Finset.single_le_sum (f := fun j => E.Dv j * E.qv p j ^ 2)
      (fun j _ => mul_nonneg (E.Dv_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
  have hDi := E.Dv_pos i
  have h1 : E.qv p i ^ 2 ≤ E.A0 / E.Dv i := by
    rw [le_div_iff₀ hDi]; nlinarith
  have h2 : (E.Dv i)⁻¹ ≤ ∑ j, (E.Dv j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (E.Dv j)⁻¹) (fun j _ => (inv_pos.mpr (E.Dv_pos j)).le)
      (Finset.mem_univ i)
  have h3 : E.qv p i ^ 2 ≤ E.A0 * ∑ j, (E.Dv j)⁻¹ := by
    calc E.qv p i ^ 2 ≤ E.A0 / E.Dv i := h1
      _ = E.A0 * (E.Dv i)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hA0
  exact Real.abs_le_sqrt h3

/-- **Lower bound from `BrouwerBox`** (general continuous `Λ`, no branch). -/
theorem lower_bound_brouwer (hB : BrouwerBox ι) (L : Load ι) {N : ℝ} (hN : 0 < N)
    (hlt : N < E.rhoGen) : N ∈ EqSet (E := E) L := by
  obtain ⟨ε1, hε1, hnear⟩ := f_near_zero (E := E) L hlt
  obtain ⟨ε2, hε12, hfar⟩ := f_far (E := E) L hN hε1
  set t : ℝ := Real.sqrt (E.S / N) with ht
  set R : ℝ := t * Real.sqrt (E.A0 * ∑ j, (E.Dv j)⁻¹) with hR
  have hR0 : 0 ≤ R := by positivity
  set K : Set ((ι → ℝ) × ℝ) :=
    (Set.Icc (fun _ => -R) (fun _ => R)) ×ˢ (Set.Icc ε1 ε2) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have hKn : K.Nonempty := by
    refine ⟨(fun _ => 0, ε1), ⟨⟨?_, ?_⟩, ⟨le_refl _, hε12⟩⟩⟩ <;> intro i <;> simp <;> linarith
  set Φ : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun z =>
    (Tmap (E := E) L N z.2 z.1,
      max ε1 (min ε2 (z.2 + (E.f (fun i => z.2 * L.Λ z.1 i) - N)))) with hΦ
  have hcont : ContinuousOn Φ K := by
    intro z hz
    have hz2 : ε1 ≤ z.2 := hz.2.1
    have hz0 : 0 < z.2 := lt_of_lt_of_le hε1 hz2
    have hpc : Continuous fun z : (ι → ℝ) × ℝ => fun i => z.2 * L.Λ z.1 i :=
      continuous_pi fun i => continuous_snd.mul ((continuous_apply i).comp (L.cont.comp continuous_fst))
    have hpnn : ∀ i, 0 ≤ z.2 * L.Λ z.1 i := fun i =>
      mul_nonneg hz0.le (L.lo_pos.le.trans (L.lo_le _ i))
    have hq : ContinuousAt (fun z : (ι → ℝ) × ℝ => E.qv (fun i => z.2 * L.Λ z.1 i)) z :=
      ContinuousAt.comp (g := E.qv) (f := fun z : (ι → ℝ) × ℝ => fun i => z.2 * L.Λ z.1 i)
        (x := z) (continuousAt_qv (E := E) hpnn) hpc.continuousAt
    have hf : ContinuousAt (fun z : (ι → ℝ) × ℝ => E.f (fun i => z.2 * L.Λ z.1 i)) z :=
      ContinuousAt.comp (g := E.f) (f := fun z : (ι → ℝ) × ℝ => fun i => z.2 * L.Λ z.1 i)
        (x := z) (continuousAt_f (E := E) hpnn) hpc.continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.prodMk ?_ ?_
    · exact hq.const_smul t
    · refine continuousAt_const.max (continuousAt_const.min ?_)
      exact continuousAt_snd.add (hf.sub continuousAt_const)
  have hmaps : Set.MapsTo Φ K K := by
    intro z hz
    have hbd : ∀ i, |Tmap (E := E) L N z.2 z.1 i| ≤ R := by
     intro i
     have hp : ∀ j, 0 ≤ z.2 * L.Λ z.1 j := fun j =>
      mul_nonneg (le_trans hε1.le hz.2.1) (L.lo_pos.le.trans (L.lo_le _ j))
     have h := qv_abs_le (E := E) hp i
     simp only [Tmap, Pi.smul_apply, smul_eq_mul, abs_mul, ← ht]
     rw [abs_of_nonneg (Real.sqrt_nonneg _), hR]
     exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    exact ⟨⟨fun i => (abs_le.mp (hbd i)).1, fun i => (abs_le.mp (hbd i)).2⟩,
      ⟨le_max_left _ _, max_le hε12 (min_le_left _ _)⟩⟩
  obtain ⟨⟨y, ε⟩, hzK, hfix⟩ := hB K hKc hKv hKn Φ hcont hmaps
  have hy : Tmap (E := E) L N ε y = y := congrArg Prod.fst hfix
  have hε : max ε1 (min ε2 (ε + (E.f (fun i => ε * L.Λ y i) - N))) = ε := congrArg Prod.snd hfix
  have hεK : ε1 ≤ ε ∧ ε ≤ ε2 := hzK.2
  have hεpos : 0 < ε := lt_of_lt_of_le hε1 hεK.1
  set h : ℝ := E.f (fun i => ε * L.Λ y i) - N with hh
  have hh0 : h = 0 := by
    rcases le_total ε2 (ε + h) with h1 | h1
    · have : ε = ε2 := by
        rw [min_eq_left h1, max_eq_right hε12] at hε; exact hε.symm
      have h2 := hfar y
      rw [← this] at h2
      have : E.f (fun i => ε * L.Λ y i) ≤ N := h2
      linarith
    · rw [min_eq_right h1] at hε
      rcases le_total ε1 (ε + h) with h3 | h3
      · rw [max_eq_right h3] at hε; linarith
      · rw [max_eq_left h3] at hε
        have h4 := hnear y
        have : ε = ε1 := hε.symm
        rw [← this] at h4
        linarith
  have hfN : E.f (fun i => ε * L.Λ y i) = N := by linarith
  refine ⟨y, ε, hN, hεpos, foc_of_fixed L hεpos.le hy, ?_⟩
  rw [foc_quad L hN hεpos.le (foc_of_fixed L hεpos.le hy), hfN]
  exact div_self hN.ne'

/-- **Sandwich for general continuous `Λ`** from `BrouwerBox`: `ρ²_gen ≤ N_max ≤ ρ²_sup`. -/
theorem sandwich_brouwer (hB : BrouwerBox ι) (L : Load ι) :
    E.rhoGen ≤ Nmax (E := E) L ∧ Nmax (E := E) L ≤ E.rhoSup := by
  have hbdd : BddAbove (EqSet (E := E) L) := ⟨E.rhoSup, fun N hN => upper_bound L hN⟩
  have hpos : ∀ N ∈ EqSet (E := E) L, 0 ≤ N := by
    rintro N ⟨y, ε, h⟩; exact h.1.le
  refine ⟨?_, Real.sSup_le (fun N hN => upper_bound L hN) E.rhoSup_nonneg⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨N', h1, h2⟩ := exists_between hcon
  have h0 : 0 ≤ Nmax (E := E) L := Real.sSup_nonneg hpos
  have hN' : 0 < N' := lt_of_le_of_lt h0 h1
  exact absurd (le_csSup hbdd (lower_bound_brouwer hB L hN' h2)) (not_le.mpr h1)

end Fama.ThmJ.G2Branch2

open Fama.ThmJ.G2Branch2 in
#print axioms lower_bound_brouwer
open Fama.ThmJ.G2Branch2 in
#print axioms sandwich_brouwer
