import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2

/-!
# Topological input is NECESSARY for the method (realisation of arbitrary self-maps)

Mathlib contains no Brouwer/Schauder/Sperner/KKM/Poincare-Miranda theorem (only Banach's contraction
principle and Knaster-Tarski `OrderHom.lfp`).  Here we show the premise `BrouwerBox` cannot be
removed from the *method* (reduce the equilibrium to a fixed point of `T_eps`):

For `r_i(z) = (t D_i a_i - D_i z_i - (Sigma z)_i) / (D_i z_i)` and ANY continuous `G` whose values `z`
have `z_i > 0` and `lo <= r_i(z)/eps0 <= hi`, the loading `Lambda_G(y) = r(G y)/eps0` is a genuine `Load`
with `Tmap L_G N eps0 = G`.  Hence "`T_eps` has a fixed point (= FOC solution at `eps0`)" is EXACTLY
"`G` has a fixed point".  (Correction, see G2Topo2: a fixed-point-free admissible `G` would be a
counterexample to Brouwer on a box, so none exists classically; the hypothesis of
`no_foc_of_fixedPoint_free` is empty and the real content is the equivalence with Brouwer.)
-/

open Matrix Finset
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch

namespace Fama.ThmJ.G2Topo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-- Inverse formula: the loading `p` for which `t q(p) = z`. -/
noncomputable def rInv (E : Econ ι) (t : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  (t * E.Dv i * E.a i - E.Dv i * z i - (E.Sig *ᵥ z) i) / (E.Dv i * z i)

lemma rInv_spec (t : ℝ) {z : ι → ℝ} (hz : ∀ i, z i ≠ 0) (i : ι) :
    E.Dv i * z i + (E.Sig *ᵥ z) i + E.Dv i * rInv E t z i * z i = t * (E.Dv i * E.a i) := by
  unfold rInv
  have hd := (E.Dv_pos i).ne'
  have := hz i
  field_simp
  ring

/-- If `r(z) ≥ 0` then `z = t • q(r(z))`. -/
lemma eq_smul_qv (t : ℝ) {z : ι → ℝ} (hz : ∀ i, z i ≠ 0) (hr : ∀ i, 0 ≤ rInv E t z i) :
    z = t • E.qv (rInv E t z) := by
  have hdet := E.Gm_det_ne hr
  have hG : E.Gm (rInv E t z) *ᵥ z = t • (fun i => E.Dv i * E.a i) := by
    funext i
    rw [Gm_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact rInv_spec t hz i
  unfold Econ.qv
  rw [← mulVec_smul]
  rw [← hG, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

/-- Conversely, FOC solutions are fixed points of `Tmap` (inverse of `foc_of_fixed`). -/
lemma fixed_of_foc (L : Load ι) {N ε : ℝ} (hε : 0 ≤ ε) {y : ι → ℝ}
    (h : FOC (E := E) L N y ε) : Tmap (E := E) L N ε y = y := by
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have hdet := E.Gm_det_ne hp
  have hG : E.Gm (fun j => ε * L.Λ y j) *ᵥ y
      = Real.sqrt (E.S / N) • (fun i => E.Dv i * E.a i) := by
    funext i
    rw [Gm_apply]
    have hd := (E.Dv_pos i).ne'
    have e := h i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp at e
    linarith
  unfold Tmap Econ.qv
  rw [← mulVec_smul, ← hG, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    one_mulVec]

/-- Admissibility of a target map `G` (values in the image region of `t q` over the load box). -/
structure Admissible (E : Econ ι) (t ε0 lo hi : ℝ) (G : (ι → ℝ) → ι → ℝ) : Prop where
  cont : Continuous G
  eps_pos : 0 < ε0
  lo_pos : 0 < lo
  ne : ∀ y i, G y i ≠ 0
  lo_le : ∀ y i, lo ≤ rInv E t (G y) i / ε0
  le_hi : ∀ y i, rInv E t (G y) i / ε0 ≤ hi

/-- The realising loading `Λ_G(y) = r(G y)/ε0`, a genuine `Load`. -/
noncomputable def realLoad {t ε0 lo hi : ℝ} {G : (ι → ℝ) → ι → ℝ}
    (hA : Admissible E t ε0 lo hi G) : Load ι where
  Λ := fun y i => rInv E t (G y) i / ε0
  cont := by
    refine continuous_pi fun i => ?_
    unfold rInv
    refine Continuous.div_const (Continuous.div ?_ ?_ fun y => ?_) _
    · have : Continuous fun y => (E.Sig *ᵥ G y) i :=
        (continuous_apply i).comp ((Continuous.matrix_mulVec continuous_const hA.cont))
      exact (continuous_const.sub (continuous_const.mul ((continuous_apply i).comp hA.cont))).sub this
    · exact continuous_const.mul ((continuous_apply i).comp hA.cont)
    · exact mul_ne_zero (E.Dv_pos i).ne' (hA.ne y i)
  lo := lo
  hi := hi
  lo_pos := hA.lo_pos
  lo_le := hA.lo_le
  le_hi := hA.le_hi

/-- **Realisation:** with `t = √(S/N)`, `T_{ε0} = G` for the loading `Λ_G`. -/
theorem tmap_realLoad {N lo hi ε0 : ℝ} {G : (ι → ℝ) → ι → ℝ}
    (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi G) (y : ι → ℝ) :
    Tmap (E := E) (realLoad hA) N ε0 y = G y := by
  have hr : ∀ i, 0 ≤ rInv E (Real.sqrt (E.S / N)) (G y) i := fun i => by
    have := (hA.lo_pos.trans_le (hA.lo_le y i))
    have h2 := (div_pos_iff_of_pos_right hA.eps_pos).mp this
    exact h2.le
  have := eq_smul_qv (E := E) _ (hA.ne y) hr
  unfold Tmap
  have e : (fun i => ε0 * (realLoad hA).Λ y i) = rInv E (Real.sqrt (E.S / N)) (G y) := by
    funext i; show ε0 * (rInv E _ (G y) i / ε0) = _
    field_simp [hA.eps_pos.ne']
  rw [e]; exact this.symm

/-- **Necessity (equivalence):** for the realising economy, `y` solves the FOC system at `ε0`
iff `y` is a fixed point of `G`.  So existence of an equilibrium for `Λ_G` (which needs a FOC
solution) is at least as hard as a fixed point of an arbitrary admissible continuous self-map. -/
theorem foc_iff_fixed_realLoad {N lo hi ε0 : ℝ} {G : (ι → ℝ) → ι → ℝ}
    (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi G) (y : ι → ℝ) :
    FOC (E := E) (realLoad hA) N y ε0 ↔ G y = y := by
  constructor
  · intro h
    have := fixed_of_foc (realLoad hA) hA.eps_pos.le h
    rwa [tmap_realLoad hA] at this
  · intro h
    refine foc_of_fixed (realLoad hA) hA.eps_pos.le ?_
    rw [tmap_realLoad hA]; exact h

/-- A fixed-point-free admissible `G` yields a load for which no `y` solves the FOCs at `ε0`.
**Scope note:** the hypothesis `hfree` is EMPTY classically (an admissible `G` is a continuous self-map of
a box, so Brouwer gives a fixed point); this is a conditional statement, not a counterexample. See
`G2Topo2` for the equivalence with Brouwer. -/
theorem no_foc_of_fixedPoint_free {N lo hi ε0 : ℝ} {G : (ι → ℝ) → ι → ℝ}
    (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi G) (hfree : ∀ y, G y ≠ y) :
    ∀ y, ¬ FOC (E := E) (realLoad hA) N y ε0 :=
  fun y h => hfree y ((foc_iff_fixed_realLoad hA y).mp h)

/-- Any equilibrium of the realising economy at the level `ε = ε0` is a fixed point of `G`. -/
theorem fixed_of_isEq_realLoad {N lo hi ε0 : ℝ} {G : (ι → ℝ) → ι → ℝ}
    (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi G) {y : ι → ℝ}
    (h : IsEq (E := E) (realLoad hA) N y ε0) : G y = y :=
  (foc_iff_fixed_realLoad hA y).mp h.2.2.1

end Fama.ThmJ.G2Topo

open Fama.ThmJ.G2Topo in
#print axioms tmap_realLoad
open Fama.ThmJ.G2Topo in
#print axioms foc_iff_fixed_realLoad
