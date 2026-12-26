import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Malamud & Rostek (2017): Global Uniqueness of Decentralized Exchange Equilibrium (eq. 15)

Source: Semyon Malamud and Marzena Rostek, *"Decentralized Exchange"*,
*American Economic Review* 107(11), 3320–3362 (Nov 2017), `doi:10.1257/aer.20140759`.
Open EPFL WP (May 3, 2017), p. 16, footnote 18 (referencing Theorem 1, eq. (15), p. 15):

> "While Theorem 1 only establishes the existence of an equilibrium, we conjecture that
> equilibrium is globally unique. This is true in all of the examples in the paper and is
> confirmed by extensive numerical simulations."

This file formalizes global uniqueness of positive-definite solutions to eq. (15)
for **all** finite trader sets `I`, **all** finite asset-exchange spaces `K`,
**all** arbitrary (possibly overlapping/partial) participation maps `N : I → Finset K`,
**all** `α_j > 0`, and **all** invertible positive-definite covariance matrices `V_j.PosDef`,
using pure Loewner-order strict subhomogeneity (following Thompson 1963; Krasnosel'skii 1964;
Lemmens & Nussbaum 2012). No `log`, `exp`, or spectral theorem is required.

Also included is a concrete non-vacuity witness (`example_K2_I3_valid`) with `K = Fin 2`,
`I = Fin 3`, `N i = Finset.univ`, `α i = 1`, `V i = 1`, and `Λ i = 1`.
-/

noncomputable section

namespace MalamudRostek2017

open Matrix Finset

section LoewnerHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Loewner partial order on real matrices: `A ≼ B` iff `B - A` is positive semidefinite. -/
def loewnerLE (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

omit [DecidableEq n] in
lemma loewnerLE_quad {A B : Matrix n n ℝ} (h : loewnerLE A B) (v : n → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v := by
  have h0 : 0 ≤ star v ⬝ᵥ (B - A) *ᵥ v := h.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at h0
  linarith

omit [DecidableEq n] in
lemma loewnerLE_of_quad {A B : Matrix n n ℝ} (hAs : A.IsHermitian) (hBs : B.IsHermitian)
    (hq : ∀ v : n → ℝ, v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) : loewnerLE A B := by
  unfold loewnerLE
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBs.sub hAs, fun v => ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub]
  linarith [hq v]

omit [Fintype n] [DecidableEq n] in
lemma real_smul_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian :=
  hA.smul (star_trivial c)

omit [DecidableEq n] in
lemma real_posDef_smul {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨real_smul_isHermitian hA.1 c, fun v hv => ?_⟩
  simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)

omit [DecidableEq n] in
lemma real_posDef_add {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  simp only [star_trivial, add_mulVec, dotProduct_add]
  exact add_pos (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)
    (by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv)

omit [Fintype n] [DecidableEq n] in
lemma real_isHermitian_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq

/-- Symmetric matrices satisfying `A ≼ B` and `B ≼ A` are equal. -/
lemma loewnerLE_antisymm {A B : Matrix n n ℝ} (hAs : A.IsHermitian) (hBs : B.IsHermitian)
    (h1 : loewnerLE A B) (h2 : loewnerLE B A) : A = B := by
  have hzero : ∀ v : n → ℝ, v ⬝ᵥ (B - A) *ᵥ v = 0 := by
    intro v
    have q1 := loewnerLE_quad h1 v
    have q2 := loewnerLE_quad h2 v
    rw [sub_mulVec, dotProduct_sub]; linarith
  have hBA_herm : (B - A).IsHermitian := hBs.sub hAs
  have hpair : ∀ a b : n, Pi.single a (1 : ℝ) ⬝ᵥ (B - A) *ᵥ Pi.single b (1 : ℝ) = (B - A) a b := by
    intro a b
    simp [dotProduct, mulVec, Pi.single_apply]
  have hBA_zero : B - A = 0 := by
    ext i j
    have hdiag : ∀ k, (B - A) k k = 0 := by
      intro k; rw [← hpair k k]; exact hzero (Pi.single k 1)
    have hsum : (B - A) i j + (B - A) j i = 0 := by
      have h := hzero (Pi.single i 1 + Pi.single j 1)
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hpair i i, hpair i j, hpair j i, hpair j j, hdiag i, hdiag j] at h
      linarith
    have hsym : (B - A) j i = (B - A) i j := by
      have := congrFun (congrFun hBA_herm.eq i) j
      simpa [conjTranspose_apply] using this
    change (B - A) i j = 0
    linarith
  exact (sub_eq_zero.mp hBA_zero).symm

/-- Cauchy–Schwarz for a real positive-definite quadratic form. -/
lemma posDef_cauchy_schwarz {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have hquad : ∀ t : ℝ, 0 ≤ (x + t • y) ⬝ᵥ A *ᵥ (x + t • y) := fun t => by
    have := hA.posSemidef.dotProduct_mulVec_nonneg (x + t • y)
    simpa only [star_trivial] using this
  have hsym : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, real_isHermitian_transpose hA.1]
  have hexp : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ A *ᵥ x) + 2 * (x ⬝ᵥ A *ᵥ y) * t + (y ⬝ᵥ A *ᵥ y) * t ^ 2 := by
    intro t
    have h := hquad t
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym] at h
    linarith
  set a := x ⬝ᵥ A *ᵥ x
  set b := x ⬝ᵥ A *ᵥ y
  set c := y ⬝ᵥ A *ᵥ y
  by_cases hc : c = 0
  · have ha : 0 ≤ a := by simpa using hexp 0
    have hb : b = 0 := by
      by_contra hne
      have h1 := hexp (-(a + 1) / (2 * b))
      rw [hc] at h1
      have hmul : 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp [hne]
      linarith
    simp [hb, hc]
  · have hc_pos : 0 < c := by
      have hc_nn : 0 ≤ c := by simpa [c] using hA.posSemidef.dotProduct_mulVec_nonneg y
      exact lt_of_le_of_ne hc_nn (Ne.symm hc)
    have h1 := hexp (-b / c)
    have hcalc : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = (a * c - b ^ 2) / c := by
      field_simp [hc_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hpos, _⟩ | ⟨_, hneg⟩ <;> linarith

/-- **Order reversal of matrix inversion (Cauchy–Schwarz proof):**
For positive-definite `A, B` and `s > 0`, `A ≼ s • B` implies `B⁻¹ ≼ s • A⁻¹`. -/
lemma posDef_inv_loewner_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs : 0 < s) (hAB : loewnerLE A (s • B)) :
    loewnerLE B⁻¹ (s • A⁻¹) := by
  have hAi : A⁻¹.PosDef := hA.inv
  have hBi : B⁻¹.PosDef := hB.inv
  refine loewnerLE_of_quad hBi.1 (real_smul_isHermitian hAi.1 s) fun v => ?_
  set w : n → ℝ := B⁻¹ *ᵥ v
  set u : n → ℝ := A⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    change B *ᵥ (B⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have hAu : A *ᵥ u = v := by
    change A *ᵥ (A⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hvw_nn : 0 ≤ v ⬝ᵥ w := by simpa only [star_trivial, w] using hBi.posSemidef.dotProduct_mulVec_nonneg v
  have hvu_nn : 0 ≤ v ⬝ᵥ u := by simpa only [star_trivial, u] using hAi.posSemidef.dotProduct_mulVec_nonneg v
  have hcs := posDef_cauchy_schwarz hA u w
  have huAw : u ⬝ᵥ A *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, real_isHermitian_transpose hA.1, hAu]
  have hAu_eq : u ⬝ᵥ A *ᵥ u = v ⬝ᵥ u := by rw [hAu, dotProduct_comm]
  rw [huAw, hAu_eq] at hcs
  have hwAw : w ⬝ᵥ A *ᵥ w ≤ s * (v ⬝ᵥ w) := by
    have hq := loewnerLE_quad hAB w
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hBw, dotProduct_comm w v] at hq
    exact hq
  have hsq : (v ⬝ᵥ w) ^ 2 ≤ s * (v ⬝ᵥ u) * (v ⬝ᵥ w) := by
    calc (v ⬝ᵥ w) ^ 2
        ≤ (v ⬝ᵥ u) * (w ⬝ᵥ A *ᵥ w) := hcs
      _ ≤ (v ⬝ᵥ u) * (s * (v ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hwAw hvu_nn
      _ = s * (v ⬝ᵥ u) * (v ⬝ᵥ w) := by ring
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  change v ⬝ᵥ w ≤ s * (v ⬝ᵥ u)
  by_cases h0 : v ⬝ᵥ w = 0
  · rw [h0]; exact mul_nonneg hs.le hvu_nn
  · have hpos : 0 < v ⬝ᵥ w := lt_of_le_of_ne hvw_nn (Ne.symm h0)
    nlinarith

/-- Existence of a positive constant `δ > 0` such that `δ • B ≼ A` for SPD `A, B`. -/
lemma exists_pos_smul_loewnerLE {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ loewnerLE (δ • B) A := by
  by_cases hne : Nonempty n
  · let e := EuclideanSpace.equiv n ℝ
    let S : Set (EuclideanSpace ℝ n) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      refine ⟨e.symm (Pi.single i₀ 1), ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      rw [show (e.symm (Pi.single i₀ 1)).ofLp = Pi.single i₀ 1 from rfl]
      simp [Pi.single_apply]
    let qA : EuclideanSpace ℝ n → ℝ := fun v => e v ⬝ᵥ A *ᵥ e v
    let qB : EuclideanSpace ℝ n → ℝ := fun v => e v ⬝ᵥ B *ᵥ e v
    have hqA_cont : Continuous qA :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    have hqB_cont : Continuous qB :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    obtain ⟨vA, hvA_mem, hvA_min⟩ := hS_comp.exists_isMinOn hS_ne hqA_cont.continuousOn
    obtain ⟨vB, hvB_mem, hvB_max⟩ := hS_comp.exists_isMaxOn hS_ne hqB_cont.continuousOn
    have hvA_ne : e vA ≠ 0 := by
      intro h0; have hv0 : vA = 0 := e.injective (by simpa using h0)
      simp [S, hv0] at hvA_mem
    have hvB_ne : e vB ≠ 0 := by
      intro h0; have hv0 : vB = 0 := e.injective (by simpa using h0)
      simp [S, hv0] at hvB_mem
    have hm_pos : 0 < qA vA := by simpa only [star_trivial, qA] using hA.dotProduct_mulVec_pos hvA_ne
    have hM_pos : 0 < qB vB := by simpa only [star_trivial, qB] using hB.dotProduct_mulVec_pos hvB_ne
    refine ⟨qA vA / qB vB, div_pos hm_pos hM_pos, ?_⟩
    refine loewnerLE_of_quad (real_smul_isHermitian hB.1 _) hA.1 fun v => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases hv : v = 0
    · simp [hv]
    · let u : EuclideanSpace ℝ n := e.symm v
      have hu_ne : u ≠ 0 := by intro h; exact hv (by simpa [u] using congrArg e h)
      have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let w : EuclideanSpace ℝ n := (‖u‖⁻¹) • u
      have hw_mem : w ∈ S := by
        simp [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, inv_mul_cancel₀ hn_pos.ne']
      have hwA : qA vA ≤ qA w := hvA_min hw_mem
      have hwB : qB w ≤ qB vB := hvB_max hw_mem
      have hew : e w = (‖u‖⁻¹) • v := by simp [w, u, map_smul]
      have hqAw : qA w = (‖u‖⁻¹) ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
        dsimp [qA]; rw [hew, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have hqBw : qB w = (‖u‖⁻¹) ^ 2 * (v ⬝ᵥ B *ᵥ v) := by
        dsimp [qB]; rw [hew, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have hc_pos : 0 < (‖u‖⁻¹) ^ 2 := by positivity
      rw [hqAw] at hwA
      rw [hqBw] at hwB
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      nlinarith
  · exact ⟨1, one_pos, loewnerLE_of_quad (real_smul_isHermitian hB.1 _) hA.1 fun v => by
      have : v = 0 := funext fun i => (hne ⟨i⟩).elim
      simp [this]⟩

end LoewnerHelpers

section Equilibrium

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Coordinate embedding `E_S : ℝ^S → ℝ^K` (zero-padding outside `S`). -/
def embed (S : Finset K) (w : S → ℝ) : K → ℝ :=
  fun k => if h : k ∈ S then w ⟨k, h⟩ else 0

/-- Coordinate restriction `E_Sᵀ : ℝ^K → ℝ^S`. -/
def restrict (S : Finset K) (v : K → ℝ) : S → ℝ :=
  fun k => v k.val

/-- Lifting (zero-padding outside `S`) a matrix on `S` to a matrix on `K`. -/
def lift (S : Finset K) (A : Matrix S S ℝ) : Matrix K K ℝ :=
  fun k l => if hk : k ∈ S then if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0

/-- Restricting (principal submatrix) a matrix on `K` to `S`. -/
def proj (S : Finset K) (M : Matrix K K ℝ) : Matrix S S ℝ :=
  fun k l => M k.val l.val

lemma lift_quad (S : Finset K) (A : Matrix S S ℝ) (v : K → ℝ) :
    v ⬝ᵥ lift S A *ᵥ v = restrict S v ⬝ᵥ A *ᵥ restrict S v := by
  simp only [dotProduct, mulVec, lift, restrict]
  have h1 : ∀ k : K,
      v k * ∑ l : K, (if hk : k ∈ S then if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) * v l =
      if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [dif_pos hk]; congr 1
      have : ∑ l : K, (if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * v l =
          ∑ l ∈ S, (if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * v l := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by simp [hl]
      rw [this, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun l _ => by simp [l.property]
    · simp [hk]
  simp_rw [h1]
  have : ∑ k : K, (if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0) =
      ∑ k ∈ S, (if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0) := by
    symm; exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hk]
  rw [this, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun k _ => by simp [k.property]

lemma proj_quad (S : Finset K) (M : Matrix K K ℝ) (w : S → ℝ) :
    w ⬝ᵥ proj S M *ᵥ w = embed S w ⬝ᵥ M *ᵥ embed S w := by
  simp only [dotProduct, mulVec, proj, embed]
  symm
  have h1 : ∀ k : K,
      (if hk : k ∈ S then w ⟨k, hk⟩ else 0) *
        ∑ l : K, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) =
      if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [dif_pos hk]; congr 1
      have : ∑ l : K, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) =
          ∑ l ∈ S, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by simp [hl]
      rw [this, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun l _ => by simp [l.property]
    · simp [hk]
  simp_rw [h1]
  have : ∑ k : K, (if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0) =
      ∑ k ∈ S, (if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0) := by
    symm; exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hk]
  rw [this, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun k _ => by simp [k.property]

lemma lift_isHermitian (S : Finset K) {A : Matrix S S ℝ} (hA : A.IsHermitian) :
    (lift S A).IsHermitian := by
  ext k l
  simp only [conjTranspose_apply, lift]
  by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [hk, hl]
  have := congrFun (congrFun hA.eq ⟨k, hk⟩) ⟨l, hl⟩
  simpa [conjTranspose_apply] using this

lemma proj_isHermitian (S : Finset K) {M : Matrix K K ℝ} (hM : M.IsHermitian) :
    (proj S M).IsHermitian := by
  ext k l
  have := congrFun (congrFun hM.eq k.val) l.val
  simpa [conjTranspose_apply, proj] using this

lemma lift_loewnerLE (S : Finset K) {A B : Matrix S S ℝ}
    (hAs : A.IsHermitian) (hBs : B.IsHermitian) (h : loewnerLE A B) :
    loewnerLE (lift S A) (lift S B) := by
  refine loewnerLE_of_quad (lift_isHermitian S hAs) (lift_isHermitian S hBs) fun v => ?_
  rw [lift_quad, lift_quad]
  exact loewnerLE_quad h (restrict S v)

lemma proj_loewnerLE (S : Finset K) {A B : Matrix K K ℝ}
    (hAs : A.IsHermitian) (hBs : B.IsHermitian) (h : loewnerLE A B) :
    loewnerLE (proj S A) (proj S B) := by
  refine loewnerLE_of_quad (proj_isHermitian S hAs) (proj_isHermitian S hBs) fun w => ?_
  rw [proj_quad, proj_quad]
  exact loewnerLE_quad h (embed S w)

/-- Residual-supply precision sum `S_{-i}(Λ) = ∑_{j ≠ i} E_j (α_j V_j + Λ_j)⁻¹ E_jᵀ` (eq. 15). -/
def resPrec (N : I → Finset K) (α : I → ℝ)
    (V : ∀ i, Matrix (N i) (N i) ℝ) (Λ : ∀ i, Matrix (N i) (N i) ℝ) (i : I) : Matrix K K ℝ :=
  ∑ j ∈ Finset.univ.erase i, lift (N j) (α j • V j + Λ j)⁻¹

/-- An SPD equilibrium tuple satisfying Malamud & Rostek (2017) Theorem 1, eq. (15). -/
def IsMR17Eq (N : I → Finset K) (α : I → ℝ)
    (V : ∀ i, Matrix (N i) (N i) ℝ) (Λ : ∀ i, Matrix (N i) (N i) ℝ) : Prop :=
  (∀ i, (Λ i).PosDef) ∧
  (∀ i, (resPrec N α V Λ i).PosDef) ∧
  (∀ i, Λ i = proj (N i) (resPrec N α V Λ i)⁻¹)

/-- **Global uniqueness of Malamud & Rostek (2017) eq. (15) (fn. 18, p. 16)**
for all finite trader sets `I`, all finite asset-exchange spaces `K`,
all (possibly overlapping/partial) participation maps `N : I → Finset K`,
all `α_j > 0`, and all invertible positive-definite covariance matrices `V_j.PosDef`.

Follows directly from pure Loewner-order strict subhomogeneity
(Thompson 1963; Krasnosel'skii 1964; Lemmens & Nussbaum 2012). -/
theorem global_uniqueness
    (N : I → Finset K) (α : I → ℝ) (V : ∀ i, Matrix (N i) (N i) ℝ)
    (hα : ∀ i, 0 < α i)
    (hV : ∀ i, (V i).PosDef)
    {Λ Λ' : ∀ i, Matrix (N i) (N i) ℝ}
    (hΛ : IsMR17Eq N α V Λ) (hΛ' : IsMR17Eq N α V Λ') :
    Λ = Λ' := by
  by_cases hI : Nonempty I
  · let C : Set ℝ := {c : ℝ | 1 ≤ c ∧ ∀ i, loewnerLE (Λ i) (c • Λ' i) ∧ loewnerLE (Λ' i) (c • Λ i)}
    have hex_R : ∀ i : I, ∃ r : ℝ, 0 < r ∧ loewnerLE (Λ i) (r • Λ' i) ∧ loewnerLE (Λ' i) (r • Λ i) := by
      intro i
      obtain ⟨δ1, hδ1, h1⟩ := exists_pos_smul_loewnerLE (hΛ'.1 i) (hΛ.1 i)
      obtain ⟨δ2, hδ2, h2⟩ := exists_pos_smul_loewnerLE (hΛ.1 i) (hΛ'.1 i)
      refine ⟨max δ1⁻¹ δ2⁻¹, lt_of_lt_of_le (inv_pos.mpr hδ1) (le_max_left _ _), ?_, ?_⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        have hq := loewnerLE_quad h1 v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        have hmul : v ⬝ᵥ Λ i *ᵥ v ≤ δ1⁻¹ * (v ⬝ᵥ Λ' i *ᵥ v) := by
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hδ1).le
          rwa [← mul_assoc, inv_mul_cancel₀ hδ1.ne', one_mul] at this
        exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        have hq := loewnerLE_quad h2 v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        have hmul : v ⬝ᵥ Λ' i *ᵥ v ≤ δ2⁻¹ * (v ⬝ᵥ Λ i *ᵥ v) := by
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hδ2).le
          rwa [← mul_assoc, inv_mul_cancel₀ hδ2.ne', one_mul] at this
        exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
    choose r _ hr1 hr2 using hex_R
    have hC_ne : C.Nonempty := by
      let R : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty r)
      refine ⟨R, le_max_left _ _, fun i => ?_⟩
      have hri : r i ≤ R := le_trans (Finset.le_sup' r (Finset.mem_univ i)) (le_max_right _ _)
      constructor
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        have h1 := loewnerLE_quad (hr1 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h1 (mul_le_mul_of_nonneg_right hri hnn)
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        have h2 := loewnerLE_quad (hr2 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h2 (mul_le_mul_of_nonneg_right hri hnn)
    have hC_bdd : BddBelow C := ⟨1, fun _ hc => hc.1⟩
    set t : ℝ := sInf C
    have ht_ge1 : 1 ≤ t := le_csInf hC_ne fun _ hc => hc.1
    have ht_mem : t ∈ C := by
      refine ⟨ht_ge1, fun i => ⟨?_, ?_⟩⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ' i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ' i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ' i *ᵥ v) < v ⬝ᵥ Λ i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ i *ᵥ v) < v ⬝ᵥ Λ' i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
    have ht_eq1 : t = 1 := by
      by_contra hne
      have ht_gt1 : 1 < t := lt_of_le_of_ne ht_ge1 (Ne.symm hne)
      have hex_δ : ∀ j : I, ∃ δ : ℝ, 0 < δ ∧
          loewnerLE (δ • Λ j) (α j • V j) ∧ loewnerLE (δ • Λ' j) (α j • V j) := by
        intro j
        have haV : (α j • V j).PosDef := real_posDef_smul (hV j) (hα j)
        obtain ⟨d1, hd1, h1⟩ := exists_pos_smul_loewnerLE haV (hΛ.1 j)
        obtain ⟨d2, hd2, h2⟩ := exists_pos_smul_loewnerLE haV (hΛ'.1 j)
        refine ⟨min d1 d2, lt_min hd1 hd2, ?_, ?_⟩
        · refine loewnerLE_of_quad (real_smul_isHermitian (hΛ.1 j).1 _) haV.1 fun v => ?_
          have hq := loewnerLE_quad h1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn) hq
        · refine loewnerLE_of_quad (real_smul_isHermitian (hΛ'.1 j).1 _) haV.1 fun v => ?_
          have hq := loewnerLE_quad h2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnn) hq
      choose d hd_pos hd1 hd2 using hex_δ
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hd_pos j
      set s : ℝ := 1 + (t - 1) / (1 + δ)
      have hs_gt1 : 1 < s := by
        dsimp [s]; linarith [div_pos (sub_pos.mpr ht_gt1) (by linarith : 0 < 1 + δ)]
      have hs_lt_t : s < t := by
        dsimp [s]
        have : (t - 1) / (1 + δ) < t - 1 := by
          rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith
        linarith
      have hstep1 : ∀ j : I,
          loewnerLE (α j • V j + Λ j) (s • (α j • V j + Λ' j)) ∧
          loewnerLE (α j • V j + Λ' j) (s • (α j • V j + Λ j)) := by
        intro j
        have haV : (α j • V j).PosDef := real_posDef_smul (hV j) (hα j)
        have hδj : δ ≤ d j := Finset.inf'_le d (Finset.mem_univ j)
        have hs1 : s - 1 = (t - 1) / (1 + δ) := by dsimp [s]; ring
        have hts : t - s = δ * (t - 1) / (1 + δ) := by
          dsimp [s]; field_simp [(by linarith : (1 + δ) ≠ 0)]; ring
        constructor
        · refine loewnerLE_of_quad (haV.1.add (hΛ.1 j).1) (real_smul_isHermitian (haV.1.add (hΛ'.1 j).1) s) fun v => ?_
          have hL := loewnerLE_quad (ht_mem.2 j).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hL
          have hVδ := loewnerLE_quad (hd2 j) v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hVδ' : δ * (v ⬝ᵥ Λ' j *ᵥ v) ≤ v ⬝ᵥ (α j • V j) *ᵥ v :=
            le_trans (mul_le_mul_of_nonneg_right hδj hnn) hVδ
          simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ' ⊢
          have hdiff : s * (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ' j *ᵥ v) -
              (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ j *ᵥ v) =
              ((t - 1) / (1 + δ)) * (v ⬝ᵥ (α j • V j) *ᵥ v - δ * (v ⬝ᵥ Λ' j *ᵥ v)) +
              (t * (v ⬝ᵥ Λ' j *ᵥ v) - v ⬝ᵥ Λ j *ᵥ v) := by
            rw [show s = 1 + (t - 1) / (1 + δ) from rfl]
            field_simp [(by linarith : (1 + δ) ≠ 0)]
            ring
          have hcoef : 0 ≤ (t - 1) / (1 + δ) := div_nonneg (by linarith) (by linarith)
          linarith [mul_nonneg hcoef (sub_nonneg.mpr hVδ'), sub_nonneg.mpr hL, hdiff]
        · refine loewnerLE_of_quad (haV.1.add (hΛ'.1 j).1) (real_smul_isHermitian (haV.1.add (hΛ.1 j).1) s) fun v => ?_
          have hL := loewnerLE_quad (ht_mem.2 j).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hL
          have hVδ := loewnerLE_quad (hd1 j) v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hVδ' : δ * (v ⬝ᵥ Λ j *ᵥ v) ≤ v ⬝ᵥ (α j • V j) *ᵥ v :=
            le_trans (mul_le_mul_of_nonneg_right hδj hnn) hVδ
          simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ' ⊢
          have hdiff : s * (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ j *ᵥ v) -
              (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ' j *ᵥ v) =
              ((t - 1) / (1 + δ)) * (v ⬝ᵥ (α j • V j) *ᵥ v - δ * (v ⬝ᵥ Λ j *ᵥ v)) +
              (t * (v ⬝ᵥ Λ j *ᵥ v) - v ⬝ᵥ Λ' j *ᵥ v) := by
            rw [show s = 1 + (t - 1) / (1 + δ) from rfl]
            field_simp [(by linarith : (1 + δ) ≠ 0)]
            ring
          have hcoef : 0 ≤ (t - 1) / (1 + δ) := div_nonneg (by linarith) (by linarith)
          linarith [mul_nonneg hcoef (sub_nonneg.mpr hVδ'), sub_nonneg.mpr hL, hdiff]
      have hs_mem : s ∈ C := by
        refine ⟨hs_gt1.le, fun i => ?_⟩
        have hS1 : loewnerLE (resPrec N α V Λ' i) (s • resPrec N α V Λ i) := by
          refine loewnerLE_of_quad (hΛ'.2.1 i).1 (real_smul_isHermitian (hΛ.2.1 i).1 s) fun v => ?_
          unfold resPrec
          simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hA : (α j • V j + Λ j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ.1 j)
          have hB : (α j • V j + Λ' j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ'.1 j)
          have hinv := posDef_inv_loewner_le hA hB (by linarith : 0 < s) (hstep1 j).1
          have hlift := lift_loewnerLE (N j) hB.inv.1 (real_smul_isHermitian hA.inv.1 s) hinv
          have hq := loewnerLE_quad hlift v
          have hsmul_lift : lift (N j) (s • (α j • V j + Λ j)⁻¹) = s • lift (N j) (α j • V j + Λ j)⁻¹ := by
            ext k l
            change (if hk : k ∈ N j then if hl : l ∈ N j then s * (α j • V j + Λ j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) =
              s * (if hk : k ∈ N j then if hl : l ∈ N j then (α j • V j + Λ j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0)
            split_ifs <;> ring
          rw [hsmul_lift, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          exact hq
        have hS2 : loewnerLE (resPrec N α V Λ i) (s • resPrec N α V Λ' i) := by
          refine loewnerLE_of_quad (hΛ.2.1 i).1 (real_smul_isHermitian (hΛ'.2.1 i).1 s) fun v => ?_
          unfold resPrec
          simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hA : (α j • V j + Λ j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ.1 j)
          have hB : (α j • V j + Λ' j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ'.1 j)
          have hinv := posDef_inv_loewner_le hB hA (by linarith : 0 < s) (hstep1 j).2
          have hlift := lift_loewnerLE (N j) hA.inv.1 (real_smul_isHermitian hB.inv.1 s) hinv
          have hq := loewnerLE_quad hlift v
          have hsmul_lift : lift (N j) (s • (α j • V j + Λ' j)⁻¹) = s • lift (N j) (α j • V j + Λ' j)⁻¹ := by
            ext k l
            change (if hk : k ∈ N j then if hl : l ∈ N j then s * (α j • V j + Λ' j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) =
              s * (if hk : k ∈ N j then if hl : l ∈ N j then (α j • V j + Λ' j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0)
            split_ifs <;> ring
          rw [hsmul_lift, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          exact hq
        constructor
        · rw [hΛ.2.2 i, hΛ'.2.2 i]
          have hinv := posDef_inv_loewner_le (hΛ'.2.1 i) (hΛ.2.1 i) (by linarith : 0 < s) hS1
          have hproj := proj_loewnerLE (N i) (hΛ.2.1 i).inv.1 (real_smul_isHermitian (hΛ'.2.1 i).inv.1 s) hinv
          have hsmul_proj : proj (N i) (s • (resPrec N α V Λ' i)⁻¹) = s • proj (N i) (resPrec N α V Λ' i)⁻¹ := rfl
          rwa [hsmul_proj] at hproj
        · rw [hΛ.2.2 i, hΛ'.2.2 i]
          have hinv := posDef_inv_loewner_le (hΛ.2.1 i) (hΛ'.2.1 i) (by linarith : 0 < s) hS2
          have hproj := proj_loewnerLE (N i) (hΛ'.2.1 i).inv.1 (real_smul_isHermitian (hΛ.2.1 i).inv.1 s) hinv
          have hsmul_proj : proj (N i) (s • (resPrec N α V Λ i)⁻¹) = s • proj (N i) (resPrec N α V Λ i)⁻¹ := rfl
          rwa [hsmul_proj] at hproj
      exact absurd (csInf_le hC_bdd hs_mem) (not_le_of_gt hs_lt_t)
    funext i
    have h1 := (ht_mem.2 i).1
    have h2 := (ht_mem.2 i).2
    rw [ht_eq1, one_smul] at h1 h2
    exact loewnerLE_antisymm (hΛ.1 i).1 (hΛ'.1 i).1 h1 h2
  · funext i; exact (hI ⟨i⟩).elim

/-! ### Concrete Non-Vacuity Witness (`K = Fin 2, I = Fin 3, N i = univ, α = 1, V = I, Λ = I`) -/

private lemma real_posDef_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one, fun v hv => ?_⟩
  simp only [star_trivial, one_mulVec, dotProduct]
  have hex : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))

private def exN : Fin 3 → Finset (Fin 2) := fun _ => Finset.univ
private def exα : Fin 3 → ℝ := fun _ => 1
private def exV : ∀ i : Fin 3, Matrix (exN i) (exN i) ℝ := fun _ => 1
private def exΛ : ∀ i : Fin 3, Matrix (exN i) (exN i) ℝ := fun _ => 1

/-- Non-vacuity check: all hypotheses of `global_uniqueness` hold simultaneously on
`K = Fin 2, I = Fin 3, N i = univ, α i = 1, V i = I, Λ i = I`. -/
theorem example_K2_I3_valid :
    (∀ i, 0 < exα i) ∧
    (∀ i, (exV i).PosDef) ∧
    IsMR17Eq exN exα exV exΛ := by
  have hα : ∀ i, 0 < exα i := fun _ => one_pos
  have hV : ∀ i, (exV i).PosDef := fun _ => real_posDef_one
  have hres : ∀ i : Fin 3, resPrec exN exα exV exΛ i = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro i
    have hterm : ∀ j : Fin 3,
        lift (exN j) (exα j • exV j + exΛ j)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro j
      have h2 : exα j • exV j + exΛ j = (2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ) := by
        unfold exα exV exΛ; rw [one_smul]
        ext a b
        change (1 : Matrix (exN j) (exN j) ℝ) a b + (1 : Matrix (exN j) (exN j) ℝ) a b =
          2 * (1 : Matrix (exN j) (exN j) ℝ) a b
        ring
      have hinv2 : ((2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ))⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        ext a b; simp [Matrix.mul_apply, Matrix.one_apply]
      rw [h2, hinv2]
      ext k l
      have hk : k ∈ exN j := Finset.mem_univ k
      have hl : l ∈ exN j := Finset.mem_univ l
      simp [lift, hk, hl, Matrix.one_apply, Subtype.ext_iff]
    unfold resPrec
    simp_rw [hterm]
    have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
    rw [Finset.sum_const, hcard]
    ext a b
    change (2 : ℕ) • ((1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b
    rw [nsmul_eq_mul]; push_cast; ring
  refine ⟨hα, hV, fun _ => real_posDef_one, ?_, ?_⟩
  · intro i; rw [hres i]; exact real_posDef_one
  · intro i; rw [hres i, inv_one]; ext a b
    change (1 : Matrix (exN i) (exN i) ℝ) a b = (1 : Matrix (Fin 2) (Fin 2) ℝ) a.val b.val
    by_cases h : a = b
    · subst h; simp
    · have hne : a.val ≠ b.val := fun he => h (Subtype.ext he)
      simp [h, hne]

#print axioms global_uniqueness
#print axioms example_K2_I3_valid

/-! ### Extension: Singular `V_{N(j)}` with Positive-Definite Price Impacts `Λ_i`

Formalizes the 6-step kernel/trace uniqueness proof from `STATEMENT_CHECK.md`
(Reader of statements 4, 26 December 2026) under the published *AER* standing
conditions: `V_j` positive semidefinite (may be singular, e.g., Example 1(ii)
replica assets across exchanges), `α_j > 0`, and at least 3 traders in every
asset-exchange coordinate `k ∈ K`.
-/

section SingularV

open scoped Matrix BigOperators

private lemma real_posSemidef_smul {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨real_smul_isHermitian hA.1 c, fun v => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v)

private lemma real_posSemidef_add {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A + B).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [add_mulVec, dotProduct_add, star_trivial]
  have h1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v
  linarith

private lemma real_posDef_add_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  rw [add_mulVec, dotProduct_add, star_trivial]
  have h1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 < v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  linarith

/-- For a real symmetric PSD matrix `A`, `x ⬝ᵥ A *ᵥ x = 0` implies `A *ᵥ x = 0`. -/
private lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ A *ᵥ x = 0) :
    A *ᵥ x = 0 := by
  have hsym : Aᵀ = A := real_isHermitian_transpose hA.1
  have horth : ∀ y : n → ℝ, y ⬝ᵥ A *ᵥ x = 0 := by
    intro y
    by_contra hne
    set b : ℝ := y ⬝ᵥ A *ᵥ x
    set a : ℝ := y ⬝ᵥ A *ᵥ y
    have ha : 0 ≤ a := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
    set c : ℝ := -b / (a + 1)
    have hq : 0 ≤ (x + c • y) ⬝ᵥ A *ᵥ (x + c • y) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x + c • y)
    have hxy : x ⬝ᵥ A *ᵥ y = b := by
      calc x ⬝ᵥ A *ᵥ y
          = ∑ i, x i * ∑ j, A i j * y j := rfl
        _ = ∑ i, ∑ j, x i * (A i j * y j) := by simp_rw [Finset.mul_sum]
        _ = ∑ j, ∑ i, y j * (A j i * x i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hji : A j i = A i j := by
              have := congrFun (congrFun hsym i) j
              simpa [Matrix.transpose_apply] using this
            rw [hji]; ring
        _ = ∑ j, y j * ∑ i, A j i * x i := by simp_rw [Finset.mul_sum]
        _ = b := rfl
    have hexp : (x + c • y) ⬝ᵥ A *ᵥ (x + c • y) = 2 * c * b + c ^ 2 * a := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hxy]
      dsimp only [a, b]
      ring
    rw [hexp] at hq
    have hpos_den : 0 < a + 1 := by linarith
    have hneg : 2 * c * b + c ^ 2 * a < 0 := by
      have heq : 2 * c * b + c ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
        dsimp [c]; field_simp [hpos_den.ne']; ring
      rw [heq]
      have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hpos_den)
    linarith
  have h0 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := horth (A *ᵥ x)
  funext i
  have hsum : ∑ j, (A *ᵥ x) j * (A *ᵥ x) j = 0 := h0
  have hle : (A *ᵥ x) i * (A *ᵥ x) i ≤ 0 := by
    calc (A *ᵥ x) i * (A *ᵥ x) i
        ≤ ∑ j, (A *ᵥ x) j * (A *ᵥ x) j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg ((A *ᵥ x) j)) (Finset.mem_univ i)
      _ = 0 := hsum
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

/-- If `A i ≺ t • B i` strictly on every nonzero vector for all `i`, then there exists `s < t`
with `A i ≼ s • B i` for all `i`. -/
private lemma exists_lt_smul_loewnerLE_of_strict {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (N : I → Finset K) {A B : ∀ i, Matrix (N i) (N i) ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    {t : ℝ} (ht : 1 < t)
    (hstrict : ∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ A i *ᵥ w < t * (w ⬝ᵥ B i *ᵥ w)) :
    ∃ s : ℝ, s < t ∧ ∀ i, loewnerLE (A i) (s • B i) := by
  have hper : ∀ i : I, ∃ s : ℝ, s < t ∧ loewnerLE (A i) (s • B i) := by
    intro i
    by_cases hne : Nonempty (N i)
    · let e := EuclideanSpace.equiv (N i) ℝ
      let S : Set (EuclideanSpace ℝ (N i)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := by
        obtain ⟨k₀⟩ := hne
        refine ⟨e.symm (Pi.single k₀ 1), ?_⟩
        simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        rw [show (e.symm (Pi.single k₀ 1)).ofLp = Pi.single k₀ 1 from rfl]
        simp [Pi.single_apply]
      let f : EuclideanSpace ℝ (N i) → ℝ := fun v => (e v ⬝ᵥ A i *ᵥ e v) / (e v ⬝ᵥ B i *ᵥ e v)
      have hcont : ContinuousOn f S := by
        refine ContinuousOn.div
          (e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)).continuousOn
          (e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)).continuousOn ?_
        intro v hv
        have hv0 : e v ≠ 0 := by
          intro h0; have : v = 0 := e.injective (by simpa using h0)
          simp [S, this] at hv
        have hpos : 0 < e v ⬝ᵥ B i *ᵥ e v := by
          simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hv0
        exact hpos.ne'
      obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont
      have hv₀_ne : e v₀ ≠ 0 := by
        intro h0; have : v₀ = 0 := e.injective (by simpa using h0)
        simp [S, this] at hv₀_mem
      have hBpos₀ : 0 < e v₀ ⬝ᵥ B i *ᵥ e v₀ := by
        simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hv₀_ne
      refine ⟨f v₀, (div_lt_iff₀ hBpos₀).mpr (hstrict i (e v₀) hv₀_ne), ?_⟩
      refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      by_cases hw : w = 0
      · simp [hw]
      · have hn_pos : 0 < ‖e.symm w‖ := norm_pos_iff.mpr (by intro h0; exact hw (by simpa using congrArg e h0))
        let u : EuclideanSpace ℝ (N i) := (‖e.symm w‖)⁻¹ • e.symm w
        have hu_mem : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hn_pos.ne']
        have hle : f u ≤ f v₀ := hv₀_max hu_mem
        have hBu_pos : 0 < e u ⬝ᵥ B i *ᵥ e u := by
          have hu_ne : e u ≠ 0 := by
            intro h0; have : u = 0 := e.injective (by simpa using h0)
            simp [S, this] at hu_mem
          simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hu_ne
        have hquad_u : e u ⬝ᵥ A i *ᵥ e u ≤ f v₀ * (e u ⬝ᵥ B i *ᵥ e u) :=
          (div_le_iff₀ hBu_pos).mp hle
        have hscA : e u ⬝ᵥ A i *ᵥ e u = (‖e.symm w‖)⁻¹ ^ 2 * (w ⬝ᵥ A i *ᵥ w) := by
          have : e u = (‖e.symm w‖)⁻¹ • w := by simp [u]
          rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have hscB : e u ⬝ᵥ B i *ᵥ e u = (‖e.symm w‖)⁻¹ ^ 2 * (w ⬝ᵥ B i *ᵥ w) := by
          have : e u = (‖e.symm w‖)⁻¹ • w := by simp [u]
          rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hscA, hscB] at hquad_u
        have hsq_pos : 0 < (‖e.symm w‖)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hn_pos)
        nlinarith
    · refine ⟨1, ht, ?_⟩
      refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
      have hw : w = 0 := funext fun k => (hne ⟨k⟩).elim
      simp [hw]
  by_cases hI : Nonempty I
  · choose s hs_lt hs_le using hper
    let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    refine ⟨smax, (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => hs_lt i, fun i => ?_⟩
    refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
    have hq := loewnerLE_quad (hs_le i) w
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
    have hnn : 0 ≤ w ⬝ᵥ B i *ᵥ w := by simpa only [star_trivial] using (hB i).posSemidef.dotProduct_mulVec_nonneg w
    exact le_trans hq (mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ i)) hnn)
  · refine ⟨1, ht, fun i => (hI ⟨i⟩).elim⟩

section VecLift

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Restriction of a vector on `K` to the subset `s`. -/
private def restrictVec (s : Finset K) (u : K → ℝ) : s → ℝ := fun k => u k.val

/-- Zero-padded lift of a vector on `s` to `K`. -/
private def liftVec (s : Finset K) (w : s → ℝ) : K → ℝ :=
  fun k => if hk : k ∈ s then w ⟨k, hk⟩ else 0

private def restrictVecLin (s : Finset K) : (K → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun := restrictVec s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftVecLin (s : Finset K) : (s → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun := liftVec s
  map_add' u v := by
    funext k; dsimp [liftVec]; split_ifs <;> simp
  map_smul' c u := by
    funext k; dsimp [liftVec]; split_ifs <;> simp

private lemma restrictVec_liftVec (s : Finset K) (w : s → ℝ) :
    restrictVec s (liftVec s w) = w := by
  funext ⟨k, hk⟩
  simp [restrictVec, liftVec, hk]

private lemma liftVec_injective (s : Finset K) : Function.Injective (liftVec s) := by
  intro u v h
  have := congrArg (restrictVec s) h
  simpa only [restrictVec_liftVec] using this

private lemma dotProduct_liftVec_left (s : Finset K) (w : s → ℝ) (u : K → ℝ) :
    liftVec s w ⬝ᵥ u = w ⬝ᵥ restrictVec s u := by
  simp only [dotProduct, liftVec, restrictVec]
  calc ∑ k : K, (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k
      = ∑ k ∈ s, (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun k _ hk => ?_
          simp [hk]
    _ = ∑ k : s, w k * u k.val := by
          rw [← Finset.sum_attach s (fun k => (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [k.property]

private lemma lift_mulVec (s : Finset K) (A : Matrix s s ℝ) (u : K → ℝ) :
    lift s A *ᵥ u = liftVec s (A *ᵥ restrictVec s u) := by
  funext k
  by_cases hk : k ∈ s
  · simp only [mulVec, dotProduct, lift, liftVec, restrictVec, hk, ↓reduceDIte]
    calc ∑ l : K, (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l
        = ∑ l ∈ s, (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l := by
            symm
            refine Finset.sum_subset (Finset.subset_univ s) fun l _ hl => ?_
            simp [hl]
      _ = ∑ l : s, A ⟨k, hk⟩ l * u l.val := by
            rw [← Finset.sum_attach s (fun l => (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l)]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [l.property]
  · simp [mulVec, dotProduct, lift, liftVec, hk]

private lemma dotProduct_lift_mulVec (s : Finset K) (A : Matrix s s ℝ) (u : K → ℝ) :
    u ⬝ᵥ lift s A *ᵥ u = restrictVec s u ⬝ᵥ A *ᵥ restrictVec s u := by
  rw [lift_mulVec, dotProduct_comm, dotProduct_liftVec_left, dotProduct_comm]

private lemma proj_mulVec (s : Finset K) (B : Matrix K K ℝ) (w : s → ℝ) :
    proj s B *ᵥ w = restrictVec s (B *ᵥ liftVec s w) := by
  funext k
  simp only [mulVec, dotProduct, proj, restrictVec, liftVec]
  symm
  calc ∑ l : K, B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0)
      = ∑ l ∈ s, B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun l _ hl => ?_
          simp [hl]
    _ = ∑ l : s, B k.val l.val * w l := by
          rw [← Finset.sum_attach s (fun l => B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0))]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [l.property]

end VecLift

/-- If `T : U →ₗ[ℝ] U` has range contained in `Z` and acts as `(1/2) • id` on `Z`,
then its trace equals `(1/2) * finrank ℝ Z`. -/
private lemma trace_eq_half_finrank_of_range_le {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (T : U →ₗ[ℝ] U) (Z : Submodule ℝ U)
    (hrange : LinearMap.range T ≤ Z)
    (hact : ∀ z ∈ Z, T z = (1 / 2 : ℝ) • z) :
    LinearMap.trace ℝ U T = (1 / 2 : ℝ) * (Module.finrank ℝ Z : ℝ) := by
  obtain ⟨Z', hcomp⟩ := Submodule.exists_isCompl Z
  let e : (↥Z × ↥Z') ≃ₗ[ℝ] U := Submodule.prodEquivOfIsCompl Z Z' hcomp
  let S : (↥Z × ↥Z') →ₗ[ℝ] (↥Z × ↥Z') := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have htr_eq : LinearMap.trace ℝ U T = LinearMap.trace ℝ (↥Z × ↥Z') S :=
    (LinearMap.trace_conj' T e.symm).symm
  rw [htr_eq]
  let bZ : Module.Basis (Fin (Module.finrank ℝ Z)) ℝ Z := Module.finBasis ℝ Z
  let bZ' : Module.Basis (Fin (Module.finrank ℝ Z')) ℝ Z' := Module.finBasis ℝ Z'
  let b : Module.Basis (Fin (Module.finrank ℝ Z) ⊕ Fin (Module.finrank ℝ Z')) ℝ (↥Z × ↥Z') := bZ.prod bZ'
  rw [LinearMap.trace_eq_matrix_trace ℝ b S]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hL : ∀ i, LinearMap.toMatrix b b S (Sum.inl i) (Sum.inl i) = (1 / 2 : ℝ) := by
    intro i
    have hev : S (b (Sum.inl i)) = (1 / 2 : ℝ) • b (Sum.inl i) := by
      have hb_inl : b (Sum.inl i) = (bZ i, (0 : Z')) := by simp [b]
      rw [hb_inl]
      change e.symm (T (e (bZ i, 0))) = (1 / 2 : ℝ) • (bZ i, 0)
      have he1 : e (bZ i, 0) = (bZ i : U) := by simp [e]
      rw [he1, hact (bZ i : U) (bZ i).property]
      rw [map_smul]
      congr 1
      exact e.symm_apply_eq.mpr he1.symm
    rw [LinearMap.toMatrix_apply, hev, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_eq_same, mul_one]
  have hR : ∀ j, LinearMap.toMatrix b b S (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    have hb_inr : b (Sum.inr j) = ((0 : Z), bZ' j) := by simp [b]
    have hmem : T (e (0, bZ' j)) ∈ Z := hrange ⟨e (0, bZ' j), rfl⟩
    have hS : S (b (Sum.inr j)) = (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z')) := by
      rw [hb_inr]
      change e.symm (T (e (0, bZ' j))) = (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z'))
      exact e.symm_apply_eq.mpr (by simp [e])
    rw [LinearMap.toMatrix_apply, hS]
    change (bZ.prod bZ').repr (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z')) (Sum.inr j) = 0
    simp [Module.Basis.prod_repr_inr]
  simp_rw [hL, hR]
  simp [mul_comm]

/-- For any subspace `P ≤ (K → ℝ)` over a finite index set `K`, there exists a subset `J : Finset K`
of cardinality `finrank ℝ P` whose coordinate functionals are linearly independent on `P`. -/
private lemma exists_pivot_coords {K : Type*} [Fintype K] [DecidableEq K]
    (P : Submodule ℝ (K → ℝ)) :
    ∃ J : Finset K, J.card = Module.finrank ℝ P ∧
      LinearIndependent ℝ (fun k : J => (LinearMap.proj (R := ℝ) k.val).comp P.subtype) := by
  let eval : K → Module.Dual ℝ P := fun k => (LinearMap.proj (R := ℝ) k).comp P.subtype
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range eval) := by
    intro φ _
    have hsurj : Function.Surjective P.subtype.dualMap :=
      LinearMap.dualMap_surjective_of_injective (Submodule.subtype_injective P)
    obtain ⟨ψ, rfl⟩ := hsurj φ
    let bstd : Module.Basis K ℝ (K → ℝ) := Pi.basisFun ℝ K
    have hψ_eq : ψ = ∑ k : K, ψ (bstd k) • (LinearMap.proj (R := ℝ) k) := by
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ k : K, v k • bstd k := by
        funext j; simp [bstd, Pi.basisFun_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, mul_comm]
    rw [hψ_eq, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range eval)
  rw [← hs_span] at hspan
  have hs_fin : s.Finite := (Set.finite_range eval).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  choose idx hidx using fun (x : s) => hs_sub x.property
  let J : Finset K := hs_fin.toFinset.attach.image (fun x => idx ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩)
  have hidx_inj : Function.Injective (fun x : {y // y ∈ hs_fin.toFinset} => idx ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩) := by
    intro a b hab
    dsimp only at hab
    have h1 := hidx ⟨a.val, hs_fin.mem_toFinset.mp a.property⟩
    have h2 := hidx ⟨b.val, hs_fin.mem_toFinset.mp b.property⟩
    exact Subtype.ext (by rw [← h1, ← h2, hab])
  have hJ_card : J.card = Module.finrank ℝ P := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_attach]
    let bDual : Module.Basis s ℝ (Module.Dual ℝ P) :=
      Module.Basis.mk hs_li (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hspan)
    have hcard_s : Fintype.card s = Module.finrank ℝ (Module.Dual ℝ P) :=
      (Module.finrank_eq_card_basis bDual).symm
    have hdual_eq : Module.finrank ℝ (Module.Dual ℝ P) = Module.finrank ℝ P :=
      Subspace.dual_finrank_eq
    have hfin_eq : hs_fin.toFinset.card = Fintype.card s := by
      have : Fintype.card {x // x ∈ hs_fin.toFinset} = hs_fin.toFinset.card := Fintype.card_coe _
      rw [← this]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩
          invFun := fun x => ⟨x.val, hs_fin.mem_toFinset.mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfin_eq, hcard_s, hdual_eq]
  have hJ_li : LinearIndependent ℝ (fun k : J => eval k.val) := by
    let g : J → s := fun k =>
      let hmem := Finset.mem_image.mp k.property
      ⟨(Classical.choose hmem).val, hs_fin.mem_toFinset.mp (Classical.choose hmem).property⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have ha := Classical.choose_spec (Finset.mem_image.mp a.property)
      have hb := Classical.choose_spec (Finset.mem_image.mp b.property)
      have hval : (Classical.choose (Finset.mem_image.mp a.property)).val =
          (Classical.choose (Finset.mem_image.mp b.property)).val := by
        simpa only [g] using congrArg Subtype.val hab
      have hsub : Classical.choose (Finset.mem_image.mp a.property) =
          Classical.choose (Finset.mem_image.mp b.property) := Subtype.ext hval
      exact Subtype.ext (by rw [← ha.2, ← hb.2, hsub])
    have heq_fn : (fun k : J => eval k.val) = (fun x : s => x.val) ∘ g := by
      funext k
      have hk := Classical.choose_spec (Finset.mem_image.mp k.property)
      have hi := hidx ⟨(Classical.choose (Finset.mem_image.mp k.property)).val,
        hs_fin.mem_toFinset.mp (Classical.choose (Finset.mem_image.mp k.property)).property⟩
      rw [Function.comp_apply, ← hk.2]
      exact hi
    rw [heq_fn]
    exact hs_li.comp g hg_inj
  exact ⟨J, hJ_card, hJ_li⟩

/-- **Global uniqueness for singular `V_{N(j)}` with positive-definite price impacts `Λ_i`.**
Malamud & Rostek (*AER* 107(11), 2017, p. 3335, fn. 18, eq. (15)):
for any finite trader set `I`, finite asset-exchange coordinate set `K`, participation map
`N : I → Finset K` with at least three traders on every coordinate `k ∈ K`, positive risk
aversions `α_j > 0`, and positive-semidefinite (possibly singular) covariance matrices `V_{N(j)} ≽ 0`,
equation (15) has at most one solution with all `Λ_i` positive definite. -/
theorem global_uniqueness_singular_V {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (N : I → Finset K) (α : I → ℝ) (V : ∀ i, Matrix (N i) (N i) ℝ)
    (hα : ∀ i, 0 < α i) (hV : ∀ i, (V i).PosSemidef)
    (hdeg : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card)
    {Λ Λ' : ∀ i, Matrix (N i) (N i) ℝ}
    (hΛ : IsMR17Eq N α V Λ) (hΛ' : IsMR17Eq N α V Λ') :
    Λ = Λ' := by
  by_cases hI : Nonempty I
  · let C : Set ℝ := { r : ℝ | 1 ≤ r ∧ ∀ j : I,
        loewnerLE (Λ j) (r • Λ' j) ∧ loewnerLE (Λ' j) (r • Λ j) }
    have hC_ne : C.Nonempty := by
      have hex : ∀ j : I, ∃ r : ℝ, 1 ≤ r ∧
          loewnerLE (Λ j) (r • Λ' j) ∧ loewnerLE (Λ' j) (r • Λ j) := by
        intro j
        obtain ⟨d1, hd1, h1⟩ := exists_pos_smul_loewnerLE (hΛ'.1 j) (hΛ.1 j)
        obtain ⟨d2, hd2, h2⟩ := exists_pos_smul_loewnerLE (hΛ.1 j) (hΛ'.1 j)
        let r : ℝ := max 1 (max d1⁻¹ d2⁻¹)
        have hr1 : d1⁻¹ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
        have hr2 : d2⁻¹ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
        refine ⟨r, le_max_left _ _, ?_, ?_⟩
        · refine loewnerLE_of_quad (hΛ.1 j).1 (real_smul_isHermitian (hΛ'.1 j).1 r) fun v => ?_
          have hq := loewnerLE_quad h1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hle1 : v ⬝ᵥ Λ j *ᵥ v ≤ d1⁻¹ * (v ⬝ᵥ Λ' j *ᵥ v) := by
            have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hd1).le
            rwa [← mul_assoc, inv_mul_cancel₀ hd1.ne', one_mul] at this
          exact le_trans hle1 (mul_le_mul_of_nonneg_right hr1 hnn)
        · refine loewnerLE_of_quad (hΛ'.1 j).1 (real_smul_isHermitian (hΛ.1 j).1 r) fun v => ?_
          have hq := loewnerLE_quad h2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hle2 : v ⬝ᵥ Λ' j *ᵥ v ≤ d2⁻¹ * (v ⬝ᵥ Λ j *ᵥ v) := by
            have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hd2).le
            rwa [← mul_assoc, inv_mul_cancel₀ hd2.ne', one_mul] at this
          exact le_trans hle2 (mul_le_mul_of_nonneg_right hr2 hnn)
      choose r hr_ge hr1 hr2 using hex
      let R : ℝ := Finset.univ.sup' Finset.univ_nonempty r
      refine ⟨R, le_trans (hr_ge hI.some) (Finset.le_sup' r (Finset.mem_univ hI.some)), fun i => ⟨?_, ?_⟩⟩
      · have hri : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
        refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 R) fun v => ?_
        have h1 := loewnerLE_quad (hr1 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h1 (mul_le_mul_of_nonneg_right hri hnn)
      · have hri : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
        refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 R) fun v => ?_
        have h2 := loewnerLE_quad (hr2 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h2 (mul_le_mul_of_nonneg_right hri hnn)
    have hC_bdd : BddBelow C := ⟨1, fun _ hc => hc.1⟩
    set t : ℝ := sInf C
    have ht_ge1 : 1 ≤ t := le_csInf hC_ne fun _ hc => hc.1
    have ht_mem : t ∈ C := by
      refine ⟨ht_ge1, fun i => ⟨?_, ?_⟩⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 t) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ' i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ' i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ' i *ᵥ v) < v ⬝ᵥ Λ i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 t) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ i *ᵥ v) < v ⬝ᵥ Λ' i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
    have ht_eq1 : t = 1 := by
      by_contra hne
      have ht_gt1 : 1 < t := lt_of_le_of_ne ht_ge1 (Ne.symm hne)
      -- Core contradiction helper: assume a tight direction exists with Λ ≤ t Λ'
      have hcontra : ∀ (L L' : ∀ i, Matrix (N i) (N i) ℝ),
          IsMR17Eq N α V L → IsMR17Eq N α V L' →
          (∀ j : I, loewnerLE (L j) (t • L' j)) →
          (∃ i₀ : I, ∃ w₀ : N i₀ → ℝ, w₀ ≠ 0 ∧ w₀ ⬝ᵥ L i₀ *ᵥ w₀ = t * (w₀ ⬝ᵥ L' i₀ *ᵥ w₀)) →
          False := by
        intro L L' hL hL' htle ⟨i₀, w₀, hw₀_ne, hw₀_eq⟩
        let M : ∀ j, Matrix (N j) (N j) ℝ := fun j => α j • V j + L j
        let M' : ∀ j, Matrix (N j) (N j) ℝ := fun j => α j • V j + L' j
        let X : ∀ j, Matrix (N j) (N j) ℝ := fun j => (M j)⁻¹
        let X' : ∀ j, Matrix (N j) (N j) ℝ := fun j => (M' j)⁻¹
        have hM_pd : ∀ j, (M j).PosDef := fun j =>
          real_posDef_add_posSemidef (real_posSemidef_smul (hV j) (hα j).le) (hL.1 j)
        have hM'_pd : ∀ j, (M' j).PosDef := fun j =>
          real_posDef_add_posSemidef (real_posSemidef_smul (hV j) (hα j).le) (hL'.1 j)
        let S : Matrix K K ℝ := ∑ j : I, lift (N j) (X j)
        have hS_eq : ∀ i : I, S = resPrec N α V L i + lift (N i) (X i) := fun i => by
          unfold S resPrec
          exact (Finset.sum_erase_add Finset.univ (fun j => lift (N j) (X j)) (Finset.mem_univ i)).symm
        have hS_pd : S.PosDef := by
          rw [hS_eq i₀, add_comm]
          have hlift_psd : (lift (N i₀) (X i₀)).PosSemidef := by
            rw [posSemidef_iff_dotProduct_mulVec]
            refine ⟨lift_isHermitian (N i₀) (hM_pd i₀).inv.1, fun u => ?_⟩
            simpa only [star_trivial, dotProduct_lift_mulVec] using
              (hM_pd i₀).inv.posSemidef.dotProduct_mulVec_nonneg (restrictVec (N i₀) u)
          exact real_posDef_add_posSemidef hlift_psd (hL.2.1 i₀)
        -- Step 1: M_j ≤ t M'_j, so t⁻¹ X'_j ≤ X_j
        have hX_le : ∀ j : I, loewnerLE (t⁻¹ • X' j) (X j) := by
          intro j
          have hM_le : loewnerLE (M j) (t • M' j) := by
            refine loewnerLE_of_quad (hM_pd j).1 (real_smul_isHermitian (hM'_pd j).1 t) fun v => ?_
            have hq := loewnerLE_quad (htle j) v
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
            have hVn : 0 ≤ v ⬝ᵥ V j *ᵥ v := by simpa only [star_trivial] using (hV j).dotProduct_mulVec_nonneg v
            have hαV : 0 ≤ α j * (v ⬝ᵥ V j *ᵥ v) := mul_nonneg (hα j).le hVn
            simp only [M, M', add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
            nlinarith
          have hinv := posDef_inv_loewner_le (hM_pd j) (hM'_pd j) (by linarith : 0 < t) hM_le
          refine loewnerLE_of_quad (real_smul_isHermitian (hM'_pd j).inv.1 t⁻¹) (hM_pd j).inv.1 fun v => ?_
          have hq := loewnerLE_quad hinv v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr (by linarith : 0 < t)).le
          rwa [← mul_assoc, inv_mul_cancel₀ (by linarith : t ≠ 0), one_mul] at this
        have hSmin_le : ∀ i : I, loewnerLE (t⁻¹ • resPrec N α V L' i) (resPrec N α V L i) := by
          intro i
          refine loewnerLE_of_quad (real_smul_isHermitian (hL'.2.1 i).1 t⁻¹) (hL.2.1 i).1 fun u => ?_
          unfold resPrec
          simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hq := loewnerLE_quad (hX_le j) (restrictVec (N j) u)
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          simpa only [dotProduct_lift_mulVec] using hq
        have hSmin_inv_le : ∀ i : I, loewnerLE (resPrec N α V L i)⁻¹ (t • (resPrec N α V L' i)⁻¹) := by
          intro i
          have h1 : loewnerLE (resPrec N α V L' i) (t • resPrec N α V L i) := by
            refine loewnerLE_of_quad (hL'.2.1 i).1 (real_smul_isHermitian (hL.2.1 i).1 t) fun u => ?_
            have hq := loewnerLE_quad (hSmin_le i) u
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ t)
            rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : t ≠ 0), one_mul] at this
          exact posDef_inv_loewner_le (hL'.2.1 i) (hL.2.1 i) (by linarith : 0 < t) h1
        -- Kernel subspaces W_j = ker(t L'_j - L_j) ∩ ker(V_j)
        let W : ∀ j : I, Submodule ℝ (N j → ℝ) := fun j =>
          { carrier := { w | (t • L' j - L j) *ᵥ w = 0 ∧ V j *ᵥ w = 0 }
            add_mem' := fun ha hb => ⟨by rw [mulVec_add, ha.1, hb.1, add_zero],
              by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨mulVec_zero _, mulVec_zero _⟩
            smul_mem' := fun c _ ha => ⟨by rw [mulVec_smul, ha.1, smul_zero],
              by rw [mulVec_smul, ha.2, smul_zero]⟩ }
        -- Steps 1 & 2 for ANY tight pair (i, w)
        have hstep12 : ∀ (i : I) (w : N i → ℝ),
            w ⬝ᵥ L i *ᵥ w = t * (w ⬝ᵥ L' i *ᵥ w) →
            let u := (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w
            ∀ j ∈ Finset.univ.erase i, X j *ᵥ restrictVec (N j) u ∈ W j := by
          intro i w hweq u j hj
          have hdiff_psd : (t • (resPrec N α V L' i)⁻¹ - (resPrec N α V L i)⁻¹).PosSemidef := hSmin_inv_le i
          have hquad_ew : liftVec (N i) w ⬝ᵥ (t • (resPrec N α V L' i)⁻¹ - (resPrec N α V L i)⁻¹) *ᵥ liftVec (N i) w = 0 := by
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
            have h1 : liftVec (N i) w ⬝ᵥ (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w = w ⬝ᵥ L i *ᵥ w := by
              rw [hL.2.2 i, dotProduct_liftVec_left, proj_mulVec]
            have h2 : liftVec (N i) w ⬝ᵥ (resPrec N α V L' i)⁻¹ *ᵥ liftVec (N i) w = w ⬝ᵥ L' i *ᵥ w := by
              rw [hL'.2.2 i, dotProduct_liftVec_left, proj_mulVec]
            rw [h1, h2, hweq, sub_self]
          have hker_u := posSemidef_mulVec_eq_zero_of_quad_eq_zero hdiff_psd hquad_ew
          rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hker_u
          have hu_eq : u = t • ((resPrec N α V L' i)⁻¹ *ᵥ liftVec (N i) w) := hker_u.symm
          have hSu : resPrec N α V L i *ᵥ u = liftVec (N i) w := by
            dsimp [u]
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i).isUnit), one_mulVec]
          have hS'u : t⁻¹ • (resPrec N α V L' i *ᵥ u) = liftVec (N i) w := by
            rw [hu_eq, mulVec_smul, mulVec_mulVec,
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL'.2.1 i).isUnit),
              one_mulVec, smul_smul, inv_mul_cancel₀ (by linarith : t ≠ 0), one_smul]
          have hu_quad : u ⬝ᵥ (resPrec N α V L i - t⁻¹ • resPrec N α V L' i) *ᵥ u = 0 := by
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, hSu, hS'u, sub_self]
          have hsum_eq : ∑ l ∈ Finset.univ.erase i,
              restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u = 0 := by
            have : u ⬝ᵥ (resPrec N α V L i - t⁻¹ • resPrec N α V L' i) *ᵥ u =
                ∑ l ∈ Finset.univ.erase i,
                  restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u := by
              rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
              unfold resPrec
              simp only [sum_mulVec, dotProduct_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
                dotProduct_lift_mulVec, M, M', X, X']
            exact this.symm.trans hu_quad
          have hterm_nn : ∀ l ∈ Finset.univ.erase i,
              0 ≤ restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u := fun l _ =>
            by simpa only [star_trivial] using (hX_le l).dotProduct_mulVec_nonneg (restrictVec (N l) u)
          have hj_zero : restrictVec (N j) u ⬝ᵥ (X j - t⁻¹ • X' j) *ᵥ restrictVec (N j) u = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq j hj
          have hker_j := posSemidef_mulVec_eq_zero_of_quad_eq_zero (hX_le j) hj_zero
          rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hker_j
          -- Step 2: q = X_j u_j = t⁻¹ X'_j u_j => M_j q = t M'_j q
          set q : N j → ℝ := X j *ᵥ restrictVec (N j) u
          have hMq : M j *ᵥ q = restrictVec (N j) u := by
            dsimp [q, X]
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM_pd j).isUnit), one_mulVec]
          have hM'q : t • (M' j *ᵥ q) = restrictVec (N j) u := by
            have hq_eq : q = t⁻¹ • (X' j *ᵥ restrictVec (N j) u) := hker_j
            rw [hq_eq, mulVec_smul, mulVec_mulVec,
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM'_pd j).isUnit),
              one_mulVec, smul_smul, mul_inv_cancel₀ (by linarith : t ≠ 0), one_smul]
          have heq_M : (L j - t • L' j) *ᵥ q = ((t - 1) * α j) • (V j *ᵥ q) := by
            have h12 : M j *ᵥ q = t • (M' j *ᵥ q) := hMq.trans hM'q.symm
            simp only [M, M', add_mulVec, smul_mulVec, smul_add, smul_smul] at h12
            funext k
            have hk := congrFun h12 k
            simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
            linarith
          have hq_lhs_le : q ⬝ᵥ (L j - t • L' j) *ᵥ q ≤ 0 := by
            have : 0 ≤ q ⬝ᵥ (t • L' j - L j) *ᵥ q := by
              simpa only [star_trivial] using (htle j).dotProduct_mulVec_nonneg q
            rw [show L j - t • L' j = -(t • L' j - L j) by abel, neg_mulVec, dotProduct_neg]
            linarith
          have hq_rhs_ge : 0 ≤ ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) :=
            mul_nonneg (mul_nonneg (by linarith) (hα j).le)
              (by simpa only [star_trivial] using (hV j).dotProduct_mulVec_nonneg q)
          have hq_eq_dot : q ⬝ᵥ (L j - t • L' j) *ᵥ q = ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) := by
            rw [heq_M, dotProduct_smul, smul_eq_mul]
          have hVq_quad : q ⬝ᵥ V j *ᵥ q = 0 := by
            have hprod0 : ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) = 0 := by linarith
            exact (mul_eq_zero.mp hprod0).resolve_left (mul_pos (by linarith) (hα j)).ne'
          have hLq_quad : q ⬝ᵥ (t • L' j - L j) *ᵥ q = 0 := by
            have : q ⬝ᵥ (L j - t • L' j) *ᵥ q = 0 := by linarith
            rw [show L j - t • L' j = -(t • L' j - L j) by abel, neg_mulVec, dotProduct_neg] at this
            linarith
          exact ⟨posSemidef_mulVec_eq_zero_of_quad_eq_zero (htle j) hLq_quad,
            posSemidef_mulVec_eq_zero_of_quad_eq_zero (hV j) hVq_quad⟩
        -- Define B_j = E_j X_j E_jᵀ S⁻¹ as linear map on K → ℝ
        let B : ∀ j : I, (K → ℝ) →ₗ[ℝ] (K → ℝ) := fun j =>
          (lift (N j) (X j) * S⁻¹).mulVecLin
        -- Step 3: For any i and w ∈ W i, B j (E_i w) ∈ E_j W_j for ALL j, and B i (E_i w) = (1/2) E_i w
        have hstep3 : ∀ (i : I) (w : N i → ℝ), w ∈ W i →
            (∀ j : I, B j (liftVec (N i) w) ∈ Submodule.map (liftVecLin (N j)) (W j)) ∧
            B i (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N i) w := by
          intro i w hw
          have hweq : w ⬝ᵥ L i *ᵥ w = t * (w ⬝ᵥ L' i *ᵥ w) := by
            have h0 : (t • L' i - L i) *ᵥ w = 0 := hw.1
            have : w ⬝ᵥ (t • L' i - L i) *ᵥ w = 0 := by rw [h0, dotProduct_zero]
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
            linarith
          set u : K → ℝ := (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w
          have hui : restrictVec (N i) u = L i *ᵥ w := by
            rw [hL.2.2 i, proj_mulVec]
          have hMiw : M i *ᵥ w = restrictVec (N i) u := by
            rw [hui]; simp only [M, add_mulVec, smul_mulVec, hw.2, smul_zero, zero_add]
          have hXiu : X i *ᵥ restrictVec (N i) u = w := by
            rw [← hMiw]; dsimp [X]
            rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hM_pd i).isUnit), one_mulVec]
          have hSu : S *ᵥ u = (2 : ℝ) • liftVec (N i) w := by
            rw [hS_eq i, add_mulVec, lift_mulVec, hXiu]
            have hSminu : resPrec N α V L i *ᵥ u = liftVec (N i) w := by
              dsimp [u]
              rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i).isUnit), one_mulVec]
            rw [hSminu]; funext k; simp; ring
          have hSinv_ew : S⁻¹ *ᵥ liftVec (N i) w = (1 / 2 : ℝ) • u := by
            have h1 : S⁻¹ *ᵥ (S *ᵥ u) = u := by
              rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec]
            rw [hSu, mulVec_smul] at h1
            have := congrArg (fun x : K → ℝ => (1 / 2 : ℝ) • x) h1
            simp only [smul_smul] at this
            norm_num at this
            exact this
          have hBj_eq : ∀ j : I, B j (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N j) (X j *ᵥ restrictVec (N j) u) := by
            intro j
            change (lift (N j) (X j) * S⁻¹) *ᵥ liftVec (N i) w = _
            rw [← mulVec_mulVec, hSinv_ew, mulVec_smul, lift_mulVec]
          have hBi_eq : B i (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N i) w := by
            rw [hBj_eq i, hXiu]
          refine ⟨fun j => ?_, hBi_eq⟩
          by_cases hji : j = i
          · subst hji; rw [hBi_eq]
            exact Submodule.smul_mem _ _ ⟨w, hw, rfl⟩
          · rw [hBj_eq j]
            have hmem := hstep12 i w hweq j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            exact Submodule.smul_mem _ _ ⟨X j *ᵥ restrictVec (N j) u, hmem, rfl⟩
        -- Step 4: U = ⨆ j, E_j W_j, P = S⁻¹ U, d = finrank ℝ U > 0
        let EW : ∀ j : I, Submodule ℝ (K → ℝ) := fun j => Submodule.map (liftVecLin (N j)) (W j)
        let U : Submodule ℝ (K → ℝ) := ⨆ j : I, EW j
        have hEW_le : ∀ j : I, EW j ≤ U := fun j => le_iSup EW j
        have hB_maps_U : ∀ j : I, ∀ u ∈ U, B j u ∈ EW j := by
          intro j u hu
          refine Submodule.iSup_induction (motive := fun x => B j x ∈ EW j) EW hu
            (fun i x hx => ?_) (by simp) (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          obtain ⟨w, hw, rfl⟩ := hx
          exact (hstep3 i w hw).1 j
        have hB_act_EW : ∀ j : I, ∀ z ∈ EW j, B j z = (1 / 2 : ℝ) • z := by
          intro j z hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact (hstep3 j w hw).2
        -- d > 0 from step 2 on (i₀, w₀)
        have hd_pos : 0 < Module.finrank ℝ U := by
          set u₀ : K → ℝ := (resPrec N α V L i₀)⁻¹ *ᵥ liftVec (N i₀) w₀
          have hSminu₀ : ∑ j ∈ Finset.univ.erase i₀, liftVec (N j) (X j *ᵥ restrictVec (N j) u₀) = liftVec (N i₀) w₀ := by
            have : resPrec N α V L i₀ *ᵥ u₀ = liftVec (N i₀) w₀ := by
              dsimp [u₀]
              rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i₀).isUnit), one_mulVec]
            unfold resPrec at this
            rw [sum_mulVec] at this
            simpa only [lift_mulVec] using this
          have hex_nz : ∃ j ∈ Finset.univ.erase i₀, X j *ᵥ restrictVec (N j) u₀ ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 : liftVec (N i₀) w₀ = 0 := by
              rw [← hSminu₀]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [hall j hj]; exact map_zero (liftVecLin (N j))
            exact hw₀_ne (liftVec_injective (N i₀) (h0.trans (map_zero (liftVecLin (N i₀))).symm))
          obtain ⟨j₁, hj₁, hq_ne⟩ := hex_nz
          have hq_mem : X j₁ *ᵥ restrictVec (N j₁) u₀ ∈ W j₁ := hstep12 i₀ w₀ hw₀_eq j₁ hj₁
          have hmemU : liftVec (N j₁) (X j₁ *ᵥ restrictVec (N j₁) u₀) ∈ U :=
            hEW_le j₁ ⟨X j₁ *ᵥ restrictVec (N j₁) u₀, hq_mem, rfl⟩
          have hneU : (⟨liftVec (N j₁) (X j₁ *ᵥ restrictVec (N j₁) u₀), hmemU⟩ : U) ≠ 0 := by
            intro h0
            have := congrArg Subtype.val h0
            exact hq_ne (liftVec_injective (N j₁) (this.trans (map_zero (liftVecLin (N j₁))).symm))
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hneU⟩
        -- Step 5: Trace identity ∑_j finrank ℝ (W j) = 2 * finrank ℝ U
        let BU : ∀ j : I, U →ₗ[ℝ] U := fun j =>
          { toFun := fun u => ⟨B j u.val, hEW_le j (hB_maps_U j u.val u.property)⟩
            map_add' := fun a b => Subtype.ext (map_add (B j) a.val b.val)
            map_smul' := fun c a => Subtype.ext (map_smul (B j) c a.val) }
        have hsum_BU : ∑ j : I, BU j = LinearMap.id := by
          refine LinearMap.ext fun u => Subtype.ext ?_
          have hsum_val : ((∑ j : I, BU j) u).val = ∑ j : I, B j u.val := by
            rw [LinearMap.sum_apply, Submodule.coe_sum]
            rfl
          rw [hsum_val]
          change (∑ j : I, (lift (N j) (X j) * S⁻¹) *ᵥ u.val) = u.val
          rw [← sum_mulVec, ← Finset.sum_mul]
          change (S * S⁻¹) *ᵥ u.val = u.val
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec]
        have htr_j : ∀ j : I, LinearMap.trace ℝ U (BU j) = (1 / 2 : ℝ) * (Module.finrank ℝ (W j) : ℝ) := by
          intro j
          let Zj : Submodule ℝ U := Submodule.comap U.subtype (EW j)
          have hrange : LinearMap.range (BU j) ≤ Zj := by
            rintro _ ⟨u, rfl⟩
            exact hB_maps_U j u.val u.property
          have hact : ∀ z ∈ Zj, BU j z = (1 / 2 : ℝ) • z := fun z hz =>
            Subtype.ext (hB_act_EW j z.val hz)
          have htr := trace_eq_half_finrank_of_range_le (BU j) Zj hrange hact
          have hdim_eq : Module.finrank ℝ Zj = Module.finrank ℝ (W j) := by
            have h1 : Module.finrank ℝ Zj = Module.finrank ℝ (EW j) := by
              let e : Zj ≃ₗ[ℝ] EW j :=
                { toFun := fun z => ⟨z.val.val, z.property⟩
                  invFun := fun y => ⟨⟨y.val, hEW_le j y.property⟩, y.property⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact e.finrank_eq
            have h2 : Module.finrank ℝ (EW j) = Module.finrank ℝ (W j) :=
              ((Submodule.equivMapOfInjective (liftVecLin (N j)) (liftVec_injective (N j)) (W j)).symm).finrank_eq
            exact h1.trans h2
          rw [htr, hdim_eq]
        have htrace_sum : ∑ j : I, Module.finrank ℝ (W j) = 2 * Module.finrank ℝ U := by
          have hreal : (Module.finrank ℝ U : ℝ) = (1 / 2 : ℝ) * ∑ j : I, (Module.finrank ℝ (W j) : ℝ) := by
            have h1 : LinearMap.trace ℝ U (LinearMap.id) = (Module.finrank ℝ U : ℝ) :=
              LinearMap.trace_id ℝ U
            rw [← hsum_BU, map_sum] at h1
            simp_rw [htr_j, ← Finset.mul_sum] at h1
            exact h1.symm
          have hcast : ((∑ j : I, Module.finrank ℝ (W j) : ℕ) : ℝ) = ((2 * Module.finrank ℝ U : ℕ) : ℝ) := by
            push_cast; linarith
          exact Nat.cast_injective hcast
        -- Step 6: Pivot coordinates J ⊆ K of size d = finrank ℝ U give ∑_j finrank ℝ W_j ≥ 3 d
        let P : Submodule ℝ (K → ℝ) := Submodule.map (S⁻¹).mulVecLin U
        have hSinv_inj : Function.Injective (S⁻¹).mulVecLin := by
          intro a b hab
          have := congrArg (fun x => S *ᵥ x) hab
          change S *ᵥ (S⁻¹ *ᵥ a) = S *ᵥ (S⁻¹ *ᵥ b) at this
          simpa only [mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec] using this
        have hP_dim : Module.finrank ℝ P = Module.finrank ℝ U :=
          (Submodule.equivMapOfInjective (S⁻¹).mulVecLin hSinv_inj U).symm.finrank_eq
        obtain ⟨J, hJ_card, hJ_li⟩ := exists_pivot_coords P
        have hdim_ge : ∀ j : I, (J.filter (fun k => k ∈ N j)).card ≤ Module.finrank ℝ (W j) := by
          intro j
          have hmap_mem : ∀ p ∈ P, X j *ᵥ restrictVec (N j) p ∈ W j := by
            intro p hp
            obtain ⟨u, hu, rfl⟩ := hp
            have hBu : B j u ∈ EW j := hB_maps_U j u hu
            obtain ⟨w, hw, hw_eq⟩ := hBu
            have heq : liftVec (N j) (X j *ᵥ restrictVec (N j) (S⁻¹ *ᵥ u)) = liftVec (N j) w := by
              rw [← lift_mulVec]
              change lift (N j) (X j) *ᵥ (S⁻¹ *ᵥ u) = liftVec (N j) w
              rw [mulVec_mulVec]
              exact hw_eq.symm
            exact (liftVec_injective (N j) heq) ▸ hw
          let Jj : Finset K := J.filter (fun k => k ∈ N j)
          let πj : P →ₗ[ℝ] (N j → ℝ) := (restrictVecLin (N j)).comp P.subtype
          have hsub_li : LinearIndependent ℝ (fun k : Jj =>
              (LinearMap.proj (R := ℝ) (⟨k.val, (Finset.mem_filter.mp k.property).2⟩ : N j)).comp (LinearMap.range πj).subtype) := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            have hcomp_zero : ∑ k : Jj, c k • ((LinearMap.proj (R := ℝ) k.val).comp P.subtype) = 0 := by
              refine LinearMap.ext fun p => ?_
              have hval := congrArg (fun f : Module.Dual ℝ (LinearMap.range πj) => f ⟨πj p, ⟨p, rfl⟩⟩) hc
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
                Submodule.coe_subtype, LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul] at hval ⊢
              exact hval
            let cJ : J → ℝ := fun k =>
              if hk : k.val ∈ N j then c ⟨k.val, Finset.mem_filter.mpr ⟨k.property, hk⟩⟩ else 0
            have hsumJ : ∑ k : J, cJ k • ((LinearMap.proj (R := ℝ) k.val).comp P.subtype) = 0 := by
              rw [← hcomp_zero]
              refine LinearMap.ext fun p => ?_
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
                Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]
              let f : K → ℝ := fun k =>
                if hk : k ∈ N j then
                  if hJ : k ∈ J then c ⟨k, Finset.mem_filter.mpr ⟨hJ, hk⟩⟩ * p.val k else 0
                else 0
              have h1 : ∑ k : J, cJ k * p.val k.val = ∑ k ∈ J, f k := by
                rw [← Finset.sum_attach J f]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : k.val ∈ N j <;> simp [cJ, f, hk, k.property]
              have h2 : ∑ k : Jj, c k * p.val k.val = ∑ k ∈ Jj, f k := by
                rw [← Finset.sum_attach Jj f]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hmem := Finset.mem_filter.mp k.property
                simp [f, hmem.1, hmem.2]
              rw [h1, h2]
              symm
              refine Finset.sum_subset (Finset.filter_subset _ J) fun k hk hnot => ?_
              have hkn : k ∉ N j := fun hmem => hnot (Finset.mem_filter.mpr ⟨hk, hmem⟩)
              simp [f, hkn]
            have hall0 := (Fintype.linearIndependent_iff.mp hJ_li) cJ hsumJ
            intro k
            have := hall0 ⟨k.val, (Finset.mem_filter.mp k.property).1⟩
            simpa [cJ, (Finset.mem_filter.mp k.property).2] using this
          have hcard_le_range : Jj.card ≤ Module.finrank ℝ (LinearMap.range πj) := by
            have := hsub_li.fintype_card_le_finrank
            simpa [Subspace.dual_finrank_eq] using this
          have hrange_le_W : Module.finrank ℝ (LinearMap.range πj) ≤ Module.finrank ℝ (W j) := by
            let ψ : LinearMap.range πj →ₗ[ℝ] W j :=
              { toFun := fun y => ⟨X j *ᵥ y.val, by
                  obtain ⟨p, hp⟩ := y.property
                  rw [← hp]; exact hmap_mem p.val p.property⟩
                map_add' := fun a b => Subtype.ext (mulVec_add _ _ _)
                map_smul' := fun c a => Subtype.ext (mulVec_smul _ _ _) }
            have hψ_inj : Function.Injective ψ := by
              intro a b hab
              have heq : X j *ᵥ a.val = X j *ᵥ b.val := congrArg Subtype.val hab
              have := congrArg (fun x => M j *ᵥ x) heq
              dsimp [X] at this
              rw [mulVec_mulVec, mulVec_mulVec,
                Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM_pd j).isUnit),
                one_mulVec, one_mulVec] at this
              exact Subtype.ext this
            exact LinearMap.finrank_le_finrank_of_injective hψ_inj
          exact le_trans hcard_le_range hrange_le_W
        have hdouble : 3 * Module.finrank ℝ U ≤ ∑ j : I, (J.filter (fun k => k ∈ N j)).card := by
          calc 3 * Module.finrank ℝ U
              = 3 * J.card := by rw [hJ_card, hP_dim]
            _ = ∑ _k ∈ J, 3 := by simp [mul_comm]
            _ ≤ ∑ k ∈ J, (Finset.univ.filter fun j : I => k ∈ N j).card :=
                Finset.sum_le_sum fun k _ => hdeg k
            _ = ∑ k ∈ J, ∑ j : I, if k ∈ N j then 1 else 0 := by
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.card_filter]
            _ = ∑ j : I, ∑ k ∈ J, if k ∈ N j then 1 else 0 := Finset.sum_comm
            _ = ∑ j : I, (J.filter (fun k => k ∈ N j)).card := by
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
        have hge3d : 3 * Module.finrank ℝ U ≤ ∑ j : I, Module.finrank ℝ (W j) :=
          le_trans hdouble (Finset.sum_le_sum fun j _ => hdim_ge j)
        omega
      -- Either (Λ, Λ') or (Λ', Λ) has a tight direction at t
      by_contra _
      have hnot_all : ¬ ((∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ Λ i *ᵥ w < t * (w ⬝ᵥ Λ' i *ᵥ w)) ∧
          (∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ Λ' i *ᵥ w < t * (w ⬝ᵥ Λ i *ᵥ w))) := by
        rintro ⟨hs1, hs2⟩
        obtain ⟨s1, hs1_lt, hs1_le⟩ := exists_lt_smul_loewnerLE_of_strict N hΛ.1 hΛ'.1 ht_gt1 hs1
        obtain ⟨s2, hs2_lt, hs2_le⟩ := exists_lt_smul_loewnerLE_of_strict N hΛ'.1 hΛ.1 ht_gt1 hs2
        let s : ℝ := max 1 (max s1 s2)
        have hs_lt : s < t := max_lt ht_gt1 (max_lt hs1_lt hs2_lt)
        have hs_mem : s ∈ C := by
          refine ⟨le_max_left _ _, fun i => ⟨?_, ?_⟩⟩
          · have h1 : s1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
            refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 s) fun w => ?_
            have hq := loewnerLE_quad (hs1_le i) w
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have hnn : 0 ≤ w ⬝ᵥ Λ' i *ᵥ w := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg w
            exact le_trans hq (mul_le_mul_of_nonneg_right h1 hnn)
          · have h2 : s2 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
            refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 s) fun w => ?_
            have hq := loewnerLE_quad (hs2_le i) w
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have hnn : 0 ≤ w ⬝ᵥ Λ i *ᵥ w := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg w
            exact le_trans hq (mul_le_mul_of_nonneg_right h2 hnn)
        exact absurd (csInf_le hC_bdd hs_mem) (not_le_of_gt hs_lt)
      rw [not_and_or] at hnot_all
      rcases hnot_all with h1 | h2
      · push Not at h1
        obtain ⟨i₀, w₀, hw₀_ne, hw₀_ge⟩ := h1
        have hw₀_le := loewnerLE_quad (ht_mem.2 i₀).1 w₀
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hw₀_le
        exact hcontra Λ Λ' hΛ hΛ' (fun j => (ht_mem.2 j).1) ⟨i₀, w₀, hw₀_ne, le_antisymm hw₀_le hw₀_ge⟩
      · push Not at h2
        obtain ⟨i₀, w₀, hw₀_ne, hw₀_ge⟩ := h2
        have hw₀_le := loewnerLE_quad (ht_mem.2 i₀).2 w₀
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hw₀_le
        exact hcontra Λ' Λ hΛ' hΛ (fun j => (ht_mem.2 j).2) ⟨i₀, w₀, hw₀_ne, le_antisymm hw₀_le hw₀_ge⟩
    funext i
    have h1 := (ht_mem.2 i).1
    have h2 := (ht_mem.2 i).2
    rw [ht_eq1, one_smul] at h1 h2
    exact loewnerLE_antisymm (hΛ.1 i).1 (hΛ'.1 i).1 h1 h2
  · funext i; exact (hI ⟨i⟩).elim

/-! ### Concrete Singular-`V` Non-Vacuity Witness (1 replica asset, 2 exchanges, 1 linking + 4 local traders) -/

private def svN : Fin 5 → Finset (Fin 2)
  | 0 => Finset.univ
  | 1 => {0}
  | 2 => {0}
  | 3 => {1}
  | 4 => {1}

private def svα : Fin 5 → ℝ
  | 0 => 2
  | _ => 1

private def svV : ∀ i : Fin 5, Matrix (svN i) (svN i) ℝ := fun _ _ _ => 1

private def svΛ : ∀ i : Fin 5, Matrix (svN i) (svN i) ℝ := fun _ => 1

/-- Non-vacuity check for `global_uniqueness_singular_V`: trader 0 trades the same asset on both
exchanges (so `svV 0 = [[1, 1], [1, 1]]` is **singular**, rank 1, PSD), traders 1,2 trade exchange 0,
traders 3,4 trade exchange 1, `α = (2, 1, 1, 1, 1)`, `Λ_0 = I_2`, `Λ_{1..4} = [[1]]`. -/
theorem example_singular_V_valid :
    (∀ i, 0 < svα i) ∧
    (∀ i, (svV i).PosSemidef) ∧
    (∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 5 => k ∈ svN j).card) ∧
    ¬ (svV 0).PosDef ∧
    IsMR17Eq svN svα svV svΛ := by
  have hα : ∀ i, 0 < svα i := by intro i; fin_cases i <;> norm_num [svα]
  have hV : ∀ i, (svV i).PosSemidef := by
    intro i
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; rfl, fun v => ?_⟩
    have heq : v ⬝ᵥ svV i *ᵥ v = (∑ k : svN i, v k) ^ 2 := by
      simp only [dotProduct, mulVec, svV, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [star_trivial, heq]
    exact sq_nonneg (∑ k : svN i, v k)
  have hdeg : ∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 5 => k ∈ svN j).card := by
    intro k; fin_cases k <;> decide
  have hV0_sing : ¬ (svV 0).PosDef := by
    intro hpd
    let v : svN 0 → ℝ := fun k => if k.val = 0 then 1 else -1
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, Finset.mem_univ 0⟩
      norm_num [v] at this
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    have hzero : v ⬝ᵥ svV 0 *ᵥ v = 0 := by
      have heq : v ⬝ᵥ svV 0 *ᵥ v = (∑ k : svN 0, v k) ^ 2 := by
        simp only [dotProduct, mulVec, svV, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [heq]
      have hsum : ∑ k : svN 0, v k = 0 := by
        rw [show (Finset.univ : Finset (svN 0)) = {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide]
        rw [Finset.sum_pair (by decide)]
        norm_num [v]
      rw [hsum]; norm_num
    rw [star_trivial, hzero] at hpos
    linarith
  have hX0 : lift (svN 0) (svα 0 • svV 0 + svΛ 0)⁻¹ =
      Matrix.of fun (a b : Fin 2) => if a = b then (3 / 5 : ℝ) else (-2 / 5 : ℝ) := by
    have hinv : (svα 0 • svV 0 + svΛ 0)⁻¹ =
        Matrix.of fun (a b : svN 0) => if a = b then (3 / 5 : ℝ) else (-2 / 5 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨a, ha⟩ ⟨b, hb⟩
      rw [Matrix.mul_apply]
      rw [show (Finset.univ : Finset (svN 0)) = {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide]
      rw [Finset.sum_pair (by decide)]
      simp only [Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, svα, svV, svΛ, Subtype.mk.injEq]
      have ha_c : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb_c : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;> simp [Subtype.ext_iff] <;> norm_num
    rw [hinv]
    ext a b
    have hiff01 : ¬ ((⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩) := fun h => by
      have := congrArg (fun x : svN 0 => x.val.val) h; norm_num at this
    have hiff10 : ¬ ((⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩) := fun h => by
      have := congrArg (fun x : svN 0 => x.val.val) h; norm_num at this
    fin_cases a <;> fin_cases b
    · change (if (⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩ then (3 / 5 : ℝ) else -2 / 5) = 3 / 5; simp
    · change (if (⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩ then (3 / 5 : ℝ) else -2 / 5) = -2 / 5; simp [hiff01]
    · change (if (⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩ then (3 / 5 : ℝ) else -2 / 5) = -2 / 5; simp [hiff10]
    · change (if (⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩ then (3 / 5 : ℝ) else -2 / 5) = 3 / 5; simp
  have hX1 : ∀ j : Fin 5, j ≠ 0 →
      lift (svN j) (svα j • svV j + svΛ j)⁻¹ =
        Matrix.of fun (a b : Fin 2) =>
          if a = b ∧ a ∈ svN j then (1 / 2 : ℝ) else 0 := by
    intro j hj
    have hinv : (svα j • svV j + svΛ j)⁻¹ =
        Matrix.of fun (_ _ : svN j) => (1 / 2 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have hcard : ∀ (k : svN j), k = ⟨a, ha⟩ := by
        intro ⟨c, hc⟩
        apply Subtype.ext
        fin_cases j
        · exact (hj rfl).elim
        all_goals simp only [svN, Finset.mem_singleton] at ha hc; exact hc.trans ha.symm
      have hb_eq : (⟨b, hb⟩ : svN j) = ⟨a, ha⟩ := hcard ⟨b, hb⟩
      have hα1 : svα j = 1 := by fin_cases j <;> [exact (hj rfl).elim; rfl; rfl; rfl; rfl]
      have huniv : (Finset.univ : Finset (svN j)) = {⟨a, ha⟩} := by ext k; simp [hcard k]
      rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
      have hab_eq : (⟨a, ha⟩ : svN j) = ⟨b, hb⟩ := hb_eq.symm
      rw [hab_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hα1, svV, svΛ,
        Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
    rw [hinv]
    ext a b
    fin_cases j
    · exact (hj rfl).elim
    all_goals fin_cases a <;> fin_cases b <;> simp [lift, svN, Matrix.of_apply] <;> rfl
  have hS : ∀ i : Fin 5, resPrec svN svα svV svΛ i =
      match i with
      | 0 => 1
      | 1 => Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]]
      | 2 => Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]]
      | 3 => Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]]
      | 4 => Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] := by
    intro i
    unfold resPrec
    have he0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
    have he1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
    have he2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
    have he3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
    have he4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [he0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX1 1 (by decide), hX1 2 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN, Matrix.one_apply] <;> norm_num
    · rw [he1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 2 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 2 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 2 (by decide), hX1 3 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
  have hres_pd : ∀ i : Fin 5, (resPrec svN svα svV svΛ i).PosDef := by
    intro i; rw [hS i]
    fin_cases i
    · exact real_posDef_one
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]] *ᵥ v =
          (11 / 10 : ℝ) * (v 0 - (4 / 11 : ℝ) * v 1) ^ 2 + (16 / 11 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (4 / 11 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]] *ᵥ v =
          (11 / 10 : ℝ) * (v 0 - (4 / 11 : ℝ) * v 1) ^ 2 + (16 / 11 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (4 / 11 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] *ᵥ v =
          (8 / 5 : ℝ) * (v 0 - (1 / 4 : ℝ) * v 1) ^ 2 + (1 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (1 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] *ᵥ v =
          (8 / 5 : ℝ) * (v 0 - (1 / 4 : ℝ) * v 1) ^ 2 + (1 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (1 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1]
  have hfp : ∀ i : Fin 5, svΛ i = proj (svN i) (resPrec svN svα svV svΛ i)⁻¹ := by
    intro i; rw [hS i]
    have hinvA : (Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]])⁻¹ =
        Matrix.of ![![(1 : ℝ), 1 / 4], ![1 / 4, 11 / 16]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
    have hinvB : (Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]])⁻¹ =
        Matrix.of ![![(11 / 16 : ℝ), 1 / 4], ![1 / 4, 1]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
    fin_cases i
    · rw [inv_one]; ext ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvA]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvA]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvB]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvB]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
  exact ⟨hα, hV, hdeg, hV0_sing, fun _ => real_posDef_one, hres_pd, hfp⟩

#print axioms global_uniqueness_singular_V
#print axioms example_singular_V_valid

end SingularV

end Equilibrium

end MalamudRostek2017
end
