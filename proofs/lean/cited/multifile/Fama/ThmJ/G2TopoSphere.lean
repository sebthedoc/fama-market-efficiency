import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2
import Fama.ThmJ.G2Topo
import Fama.ThmJ.G2TopoN
import Fama.ThmJ.G2TopoEq

/-!
# The sphere retraction (unconditional `IsEq` ⇒ Brouwer on `K ∩ {y'Σy = 1}`) and `Λ_h` for `σ_f² > 0`

`G2TopoEq.brouwer_sphere_of_isEq` assumed a retraction `ρ : K → K ∩ S`, `S = {y'Σy = 1}`.  Here it is built.

**Radial scaling cannot work.**  `y ↦ y/√(y'Σy)` maps a nondegenerate box into itself only if the box lies on `S`
(a point with `y_1 = c_1`, `y_j = d_j` would need `q ≤ 1` and `q ≥ 1`).  We therefore use a *vertical*
(one-coordinate) retraction.

**Vertical retraction.**  For a coordinate `h`, `A = Σ_hh = D_h > 0`, `w = y` with `y_h := 0`, `B = (Σw)_h`,
`C = w'Σw`, one has `q(w + x e_h) = C + 2Bx + Ax²` and `A (q − 1) = (Ax + B)² − A(1 − V_h(y))`
(`V_h = C − B²/A`, the `V_h` of `G2TopoEq`).  Hence `S` is the graph of
`φ_s(y) = (−B + s √(A (1 − V_h)))/A`  (`s = ±1`) over the other coordinates, where
`(Ax+B) = (Σy)_h`.  `ρ(y) = update y h (φ_s y)`.

* `retraction_box` : EXACT conditions under which `ρ` is a retraction of `Box c d` onto `Box c d ∩ S`:
  (H1) `V_h ≤ 1` on `K`; (H2) `s (Σy)_h ≥ 0` on `K` (the branch of the quadratic is the same for all of `K`);
  (H3) `φ_s(K) ⊂ [c_h, d_h]`.
* `exists_sphere_retract` : for every economy with `ι` nonempty there is `N0 > 0` such that for every
  `0 < N < N0` and `ε0 > 0` there is a nondegenerate REGION box `K` on which (H1)–(H3) hold, `K ∩ S ≠ ∅`.
  (`N < N0`, i.e. `t = √(S/N)` large, is needed: a region box has `r_i > 0`, and a point of `S` with all
  `r_i > 0` exists only for `t` large enough.)
* `brouwer_sphere_unconditional` : on that region, "every realised load of the sphere class has an `IsEq` at
  `ε0`" ⇒ "every continuous self-map of `K ∩ S` has a fixed point", with NO retraction hypothesis.

**`Λ_h` for `σ_f² > 0`.**
* `realised_iff_ne` : a `Load` is realised (with `G` admissible) iff `Tmap` has no zero coordinate.
* `qv_pos_of_small` : if `σ_f² |β_i| Σ_j |β_j| a_j < D_i a_i` for all `i` then `qv p_i > 0` for EVERY `p ≥ 0`.
* `lamH_realised_small` : under that condition (`σ_f²` small compared to the `σ_u`) every `Λ_h` load (and every
  load) is realised.  `σ_f² = 0` is the special case.
-/

open Matrix Finset Filter Topology
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch Fama.ThmJ.G2Topo Fama.ThmJ.G2TopoN
  Fama.ThmJ.G2TopoEq

namespace Fama.ThmJ.G2TopoSphere

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-! ### The one-coordinate quadratic -/

lemma zeroAt_eq_update (h : ι) (y : ι → ℝ) : zeroAt h y = Function.update y h 0 := by
  funext j
  by_cases hj : j = h
  · subst hj; simp [zeroAt]
  · simp [zeroAt, hj, Function.update_of_ne hj]

lemma zeroAt_update (h : ι) (y : ι → ℝ) (v : ℝ) :
    zeroAt h (Function.update y h v) = zeroAt h y := by
  rw [zeroAt_eq_update, zeroAt_eq_update]; simp

/-- `∑_{j ≠ h} β_j y_j`. -/
noncomputable def Rh (E : Econ ι) (h : ι) (y : ι → ℝ) : ℝ := ∑ j ∈ Finset.univ.erase h, E.β j * y j
/-- `∑_{j ≠ h} σ_{u,j}² y_j²`. -/
noncomputable def Uh (E : Econ ι) (h : ι) (y : ι → ℝ) : ℝ := ∑ j ∈ Finset.univ.erase h, E.su j * y j ^ 2
/-- `B = (Σ w)_h`, `w = y` with `y_h := 0`. -/
noncomputable def Bh (E : Econ ι) (h : ι) (y : ι → ℝ) : ℝ := (E.Sig *ᵥ zeroAt h y) h

lemma sum_update (g : ι → ℝ → ℝ) (y : ι → ℝ) (h : ι) (x : ℝ) :
    ∑ j, g j (Function.update y h x j) = g h x + ∑ j ∈ Finset.univ.erase h, g j (y j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma q_upd (y : ι → ℝ) (h : ι) (x : ℝ) :
    Function.update y h x ⬝ᵥ E.Sig *ᵥ Function.update y h x
      = E.sf2 * (E.β h * x + Rh E h y) ^ 2 + E.su h * x ^ 2 + Uh E h y := by
  rw [E.sig_quad]
  have e1 := sum_update (fun j v => E.β j * v) y h x
  have e2 := sum_update (fun j v => E.su j * v ^ 2) y h x
  rw [e1, e2]
  unfold Rh Uh
  ring

lemma S_upd (y : ι → ℝ) (h : ι) (x : ℝ) :
    (E.Sig *ᵥ Function.update y h x) h
      = E.sf2 * E.β h * (E.β h * x + Rh E h y) + E.su h * x := by
  rw [sig_mulVec_apply]
  have e1 := sum_update (fun j v => E.β j * v) y h x
  have hx : Function.update y h x h = x := by simp
  rw [e1, hx]
  unfold Rh
  ring

lemma Dv_eq (h : ι) : E.Dv h = E.sf2 * E.β h ^ 2 + E.su h := by
  simp only [Econ.Dv, Econ.Sig, ite_true]; ring

lemma Bh_eq (h : ι) (y : ι → ℝ) : Bh E h y = E.sf2 * E.β h * Rh E h y := by
  unfold Bh
  rw [zeroAt_eq_update, S_upd]; ring

lemma Vh_eq (h : ι) (y : ι → ℝ) :
    Vh E y h = E.sf2 * Rh E h y ^ 2 + Uh E h y - (E.sf2 * E.β h * Rh E h y) ^ 2 / E.Dv h := by
  unfold Vh
  rw [zeroAt_eq_update, q_upd, S_upd]
  ring

/-- `(Σy)_h = D_h y_h + B`. -/
lemma Sy_eq (h : ι) (y : ι → ℝ) : (E.Sig *ᵥ y) h = E.Dv h * y h + Bh E h y := by
  have := S_upd (E := E) y h (y h)
  rw [Function.update_eq_self] at this
  rw [this, Bh_eq, Dv_eq]; ring

/-- Key identity: `A (q(y with y_h := x) − 1) = (A x + B)² − A (1 − V_h)`. -/
lemma key (h : ι) (y : ι → ℝ) (x : ℝ) :
    E.Dv h * (Function.update y h x ⬝ᵥ E.Sig *ᵥ Function.update y h x - 1)
      = (E.Dv h * x + Bh E h y) ^ 2 - E.Dv h * (1 - Vh E y h) := by
  have hA : E.sf2 * E.β h ^ 2 + E.su h ≠ 0 := by rw [← Dv_eq]; exact (E.Dv_pos h).ne'
  rw [q_upd, Bh_eq, Vh_eq, Dv_eq]
  field_simp
  ring

/-- The graph function. -/
noncomputable def phiS (E : Econ ι) (h : ι) (s : ℝ) (y : ι → ℝ) : ℝ :=
  (-(Bh E h y) + s * Real.sqrt (E.Dv h * (1 - Vh E y h))) / E.Dv h

/-- The vertical retraction. -/
noncomputable def retr (E : Econ ι) (h : ι) (s : ℝ) (y : ι → ℝ) : ι → ℝ :=
  Function.update y h (phiS E h s y)

lemma phiS_update (h : ι) (s : ℝ) (y : ι → ℝ) (v : ℝ) :
    phiS E h s (Function.update y h v) = phiS E h s y := by
  simp only [phiS, Bh, zeroAt_update, Vh_update]

lemma Bh_cont (h : ι) : Continuous fun y : ι → ℝ => Bh E h y :=
  (continuous_apply h).comp (Continuous.matrix_mulVec continuous_const (zeroAt_cont h))

lemma phiS_cont (h : ι) (s : ℝ) : Continuous fun y : ι → ℝ => phiS E h s y := by
  unfold phiS
  refine Continuous.div_const ?_ _
  exact (Bh_cont h).neg.add (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub (Vh_cont h)))))

lemma retr_cont (h : ι) (s : ℝ) : Continuous (retr E h s) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = h
  · subst hj
    have : (fun y : ι → ℝ => retr E j s y j) = fun y => phiS E j s y := by
      funext y; simp [retr]
    rw [this]; exact phiS_cont j s
  · have : (fun y : ι → ℝ => retr E h s y j) = fun y => y j := by
      funext y; simp [retr, Function.update_of_ne hj]
    rw [this]; exact continuous_apply j

lemma q_retr {h : ι} {s : ℝ} (hs : s * s = 1) {y : ι → ℝ} (hV : Vh E y h ≤ 1) :
    retr E h s y ⬝ᵥ E.Sig *ᵥ retr E h s y = 1 := by
  have hA := E.Dv_pos h
  have hpos : 0 ≤ E.Dv h * (1 - Vh E y h) := mul_nonneg hA.le (sub_nonneg.2 hV)
  have hr := Real.sq_sqrt hpos
  have hx : E.Dv h * phiS E h s y + Bh E h y = s * Real.sqrt (E.Dv h * (1 - Vh E y h)) := by
    unfold phiS; field_simp; ring
  have hk := key (E := E) h y (phiS E h s y)
  have hs2 : (s * Real.sqrt (E.Dv h * (1 - Vh E y h))) ^ 2 = E.Dv h * (1 - Vh E y h) := by
    rw [mul_pow, sq s, hs, one_mul, hr]
  rw [hx, hs2, sub_self] at hk
  -- hk : D * (q - 1) = 0 ... after rewriting
  have : E.Dv h * (retr E h s y ⬝ᵥ E.Sig *ᵥ retr E h s y - 1) = 0 := by
    unfold retr; rw [hk]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hA.ne'
  · linarith

lemma retr_fix {h : ι} {s : ℝ} (hs : s * s = 1) {y : ι → ℝ} (hq : y ⬝ᵥ E.Sig *ᵥ y = 1)
    (hn : 0 ≤ s * (E.Sig *ᵥ y) h) : retr E h s y = y := by
  have hA := E.Dv_pos h
  have hk := key (E := E) h y (y h)
  rw [Function.update_eq_self, hq, sub_self, mul_zero] at hk
  have hS := Sy_eq (E := E) h y
  have hsq : E.Dv h * (1 - Vh E y h) = (s * (E.Sig *ᵥ y) h) ^ 2 := by
    rw [mul_pow, sq s, hs, one_mul, hS]; linarith
  have hsqrt : Real.sqrt (E.Dv h * (1 - Vh E y h)) = s * (E.Sig *ᵥ y) h := by
    rw [hsq]; exact Real.sqrt_sq hn
  have hphi : phiS E h s y = y h := by
    unfold phiS
    rw [hsqrt, ← mul_assoc, hs, one_mul, hS]
    field_simp; ring
  simp [retr, hphi]

/-- **Exact conditions for the vertical retraction.** -/
theorem retraction_box {c d : ι → ℝ} (h : ι) {s : ℝ} (hs : s * s = 1)
    (H1 : ∀ y ∈ Box c d, Vh E y h ≤ 1)
    (H2 : ∀ y ∈ Box c d, 0 ≤ s * (E.Sig *ᵥ y) h)
    (H3 : ∀ y ∈ Box c d, c h ≤ phiS E h s y ∧ phiS E h s y ≤ d h) :
    Continuous (retr E h s) ∧
    (∀ y ∈ Box c d, retr E h s y ∈ Box c d ∧ retr E h s y ⬝ᵥ E.Sig *ᵥ retr E h s y = 1) ∧
    (∀ y ∈ Box c d, y ⬝ᵥ E.Sig *ᵥ y = 1 → retr E h s y = y) := by
  refine ⟨retr_cont h s, fun y hy => ⟨?_, q_retr hs (H1 y hy)⟩, fun y hy hq => retr_fix hs hq (H2 y hy)⟩
  intro j
  by_cases hj : j = h
  · subst hj
    have : retr E j s y j = phiS E j s y := by simp [retr]
    rw [this]; exact H3 y hy
  · have : retr E h s y j = y j := by simp [retr, Function.update_of_ne hj]
    rw [this]; exact hy j

/-! ### Existence of a region box on which the retraction works -/

theorem exists_sphere_retract [Nonempty ι] (E : Econ ι) :
    ∃ N0 : ℝ, 0 < N0 ∧ ∀ N : ℝ, 0 < N → N < N0 → ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (c d : ι → ℝ) (lo hi : ℝ) (ρ : (ι → ℝ) → ι → ℝ),
        (∀ i, c i < d i) ∧ Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧
        Continuous ρ ∧
        (∀ z ∈ Box c d, ρ z ∈ Box c d ∧ ρ z ⬝ᵥ E.Sig *ᵥ ρ z = 1) ∧
        (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → ρ z = z) ∧
        ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 := by
  -- a base point on the sphere
  set one : ι → ℝ := fun _ => 1 with hone
  have hq1 : 0 < one ⬝ᵥ E.Sig *ᵥ one := by
    rw [E.sig_quad]
    have h1 : 0 < ∑ i, E.su i * one i ^ 2 :=
      Finset.sum_pos (fun i _ => by simp [hone, E.su_pos i]) Finset.univ_nonempty
    have h2 := mul_nonneg E.sf2_nonneg (sq_nonneg (∑ i, E.β i * one i))
    linarith
  set κ : ℝ := (Real.sqrt (one ⬝ᵥ E.Sig *ᵥ one))⁻¹ with hκ
  have hκp : 0 < κ := inv_pos.2 (Real.sqrt_pos.2 hq1)
  set z0 : ι → ℝ := fun _ => κ with hz0
  have hz0q : z0 ⬝ᵥ E.Sig *ᵥ z0 = 1 := by
    have e : z0 = κ • one := by funext i; simp [hz0, hone]
    rw [e]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have : κ * κ = (one ⬝ᵥ E.Sig *ᵥ one)⁻¹ := by
      rw [hκ, ← mul_inv, Real.mul_self_sqrt hq1.le]
    rw [← mul_assoc, this]
    exact inv_mul_cancel₀ hq1.ne'
  have hex : ∃ h, (E.Sig *ᵥ z0) h ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : E.Sig *ᵥ z0 = 0 := funext hcon
    rw [this, dotProduct_zero] at hz0q
    exact zero_ne_one hz0q
  obtain ⟨h, hh⟩ := hex
  obtain ⟨s, hs, hsS⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * (E.Sig *ᵥ z0) h := by
    by_cases hp : 0 < (E.Sig *ᵥ z0) h
    · exact ⟨1, by norm_num, by simpa using hp⟩
    · refine ⟨-1, by norm_num, ?_⟩
      have : (E.Sig *ᵥ z0) h < 0 := lt_of_le_of_ne (not_lt.1 hp) hh
      linarith
  -- threshold for N
  set T0 : ℝ := 1 + ∑ i, |(E.Dv i * z0 i + (E.Sig *ᵥ z0) i) / (E.Dv i * E.a i)| with hT0
  have hT0nn : 0 ≤ ∑ i, |(E.Dv i * z0 i + (E.Sig *ᵥ z0) i) / (E.Dv i * E.a i)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hT0p : 0 < T0 := by rw [hT0]; linarith
  refine ⟨E.S / T0 ^ 2, by have := E.S_pos; positivity, fun N hN hN0 ε0 hε => ?_⟩
  set t : ℝ := Real.sqrt (E.S / N) with ht
  have htT : T0 < t := by
    rw [ht, Real.lt_sqrt hT0p.le, lt_div_iff₀ hN]
    have := (lt_div_iff₀ (pow_pos hT0p 2)).1 hN0
    linarith
  have hr0 : ∀ i, 0 < rInv E t z0 i := by
    intro i
    unfold rInv
    have hDa : 0 < E.Dv i * E.a i := mul_pos (E.Dv_pos i) (E.a_pos i)
    refine div_pos ?_ (mul_pos (E.Dv_pos i) hκp)
    have h1 : (E.Dv i * z0 i + (E.Sig *ᵥ z0) i) / (E.Dv i * E.a i) < t := by
      have h2 := (le_abs_self ((E.Dv i * z0 i + (E.Sig *ᵥ z0) i) / (E.Dv i * E.a i)))
      have h3 : |(E.Dv i * z0 i + (E.Sig *ᵥ z0) i) / (E.Dv i * E.a i)| ≤
          ∑ j, |(E.Dv j * z0 j + (E.Sig *ᵥ z0) j) / (E.Dv j * E.a j)| :=
        Finset.single_le_sum (f := fun j => |(E.Dv j * z0 j + (E.Sig *ᵥ z0) j) / (E.Dv j * E.a j)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    rw [div_lt_iff₀ hDa] at h1
    nlinarith
  set x : ι → ℝ := fun i => rInv E t z0 i / ε0 with hx
  have hxp : ∀ i, 0 < x i := fun i => div_pos (hr0 i) hε
  have hAd := E.Dv_pos h
  have hVh1 : Vh E z0 h < 1 := by
    have hk := key (E := E) h z0 (z0 h)
    rw [Function.update_eq_self, hz0q, sub_self, mul_zero] at hk
    have hS := Sy_eq (E := E) h z0
    have : E.Dv h * (1 - Vh E z0 h) = ((E.Sig *ᵥ z0) h) ^ 2 := by rw [hS]; linarith
    have hpos : 0 < ((E.Sig *ᵥ z0) h) ^ 2 := by positivity
    rw [← this] at hpos
    have := (mul_pos_iff_of_pos_left hAd).1 hpos
    linarith
  have hev : ∀ᶠ y in 𝓝 z0, (∀ i, 0 < y i ∧ x i / 2 < rInv E t y i / ε0 ∧ rInv E t y i / ε0 < x i + 1) ∧
      (Vh E y h < 1 ∧ 0 < s * (E.Sig *ᵥ y) h) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · rw [Filter.eventually_all]
      intro i
      have hne : z0 i ≠ 0 := hκp.ne'
      have hc : ContinuousAt (fun z : ι → ℝ => rInv E t z i / ε0) z0 :=
        (rInv_contAt t i hne).div_const _
      have e1 : ∀ᶠ z in 𝓝 z0, 0 < z i :=
        (continuous_apply i).continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < z0 i from hκp))
      have e2 : ∀ᶠ z in 𝓝 z0, x i / 2 < rInv E t z i / ε0 :=
        hc.eventually (lt_mem_nhds (by have := hxp i; show x i / 2 < x i; linarith))
      have e3 : ∀ᶠ z in 𝓝 z0, rInv E t z i / ε0 < x i + 1 :=
        hc.eventually (gt_mem_nhds (by show x i < x i + 1; linarith))
      exact e1.and (e2.and e3)
    · exact (Vh_cont (E := E) h).continuousAt.eventually (gt_mem_nhds hVh1)
    · have hc : Continuous fun y : ι → ℝ => s * (E.Sig *ᵥ y) h :=
        continuous_const.mul ((continuous_apply h).comp (Continuous.matrix_mulVec continuous_const continuous_id))
      exact hc.continuousAt.eventually (lt_mem_nhds hsS)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  -- continuity of the graph function at the base point
  have hφ0 : phiS E h s z0 = z0 h := by
    have := retr_fix (E := E) hs hz0q hsS.le
    have h2 := congrFun this h
    simpa [retr] using h2
  obtain ⟨δ2, hδ2, hφ⟩ := Metric.continuousAt_iff.mp (phiS_cont (E := E) h s).continuousAt (δ / 2)
    (by positivity)
  obtain ⟨w, hwp, hwle, hw2, hwh⟩ : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, w i ≤ δ / 2) ∧
      (∀ i, i ≠ h → w i ≤ δ2 / 2) ∧ w h = δ / 2 := by
    have hmin : 0 < min δ δ2 / 2 := by have := lt_min hδ hδ2; positivity
    refine ⟨fun i => if i = h then δ / 2 else min δ δ2 / 2, fun i => ?_, fun i => ?_, fun i hi => ?_, by simp⟩
    · by_cases hi : i = h
      · simp only [hi, ite_true]; positivity
      · simp only [hi, ite_false]; exact hmin
    · by_cases hi : i = h
      · simp [hi]
      · simp only [hi, if_false]; have := min_le_left δ δ2; linarith
    · simp only [hi, if_false]; have := min_le_right δ δ2; linarith
  have hcube : ∀ y : ι → ℝ, (∀ i, |y i - z0 i| ≤ w i) →
      (∀ i, 0 < y i ∧ x i / 2 < rInv E t y i / ε0 ∧ rInv E t y i / ε0 < x i + 1) ∧
      (Vh E y h < 1 ∧ 0 < s * (E.Sig *ᵥ y) h) := by
    intro y hy
    apply hball
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hy i) (by linarith [hwle i])
  have hboxabs : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i), ∀ i, |y i - z0 i| ≤ w i := by
    intro y hy i
    obtain ⟨a, b⟩ := hy i
    have a' : z0 i - w i ≤ y i := a
    have b' : y i ≤ z0 i + w i := b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcorn1 : ∀ i, |(z0 i - w i) - z0 i| ≤ w i := fun i => by
    rw [show z0 i - w i - z0 i = -w i by ring, abs_neg, abs_of_pos (hwp i)]
  have hcorn2 : ∀ i, |(z0 i + w i) - z0 i| ≤ w i := fun i => by
    rw [show z0 i + w i - z0 i = w i by ring, abs_of_pos (hwp i)]
  obtain ⟨lo, hlo, hlox⟩ := exists_lo x hxp
  have hbox : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i), _ := fun y hy => hcube y (hboxabs y hy)
  have hRegion : Region E t ε0 lo (∑ j, (x j + 1)) (fun i => z0 i - w i) (fun i => z0 i + w i) := by
    refine ⟨hε, hlo, fun i => by show z0 i - w i ≤ z0 i + w i; linarith [hwp i], fun i => ((hcube _ hcorn1).1 i).1, ?_, ?_⟩
    · intro z hz i
      exact (hlox i).trans ((hcube z (hboxabs z hz)).1 i).2.1.le
    · intro z hz i
      have h1 := ((hcube z (hboxabs z hz)).1 i).2.2.le
      have h2 : x i + 1 ≤ ∑ j, (x j + 1) :=
        Finset.single_le_sum (f := fun j => x j + 1)
          (fun j _ => by have := hxp j; linarith) (Finset.mem_univ i)
      linarith
  have hK : z0 ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i) := fun i =>
    ⟨by dsimp only; linarith [hwp i], by dsimp only; linarith [hwp i]⟩
  have hH3 : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i),
      (fun i => z0 i - w i) h ≤ phiS E h s y ∧ phiS E h s y ≤ (fun i => z0 i + w i) h := by
    intro y hy
    have hyu : dist (Function.update y h (z0 h)) z0 < δ2 := by
      rw [dist_pi_lt_iff hδ2]
      intro i
      by_cases hi : i = h
      · subst hi; simp [hδ2]
      · rw [Function.update_of_ne hi, Real.dist_eq]
        exact lt_of_le_of_lt (hboxabs y hy i) (by linarith [hw2 i hi])
    have := hφ hyu
    rw [phiS_update, hφ0, Real.dist_eq, abs_lt] at this
    show z0 h - w h ≤ _ ∧ _ ≤ z0 h + w h
    rw [hwh]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨hc, hm, hf⟩ := retraction_box (E := E) h hs
    (fun y hy => (hbox y hy).2.1.le) (fun y hy => (hbox y hy).2.2.le) hH3
  exact ⟨_, _, lo, _, retr E h s, fun i => by show z0 i - w i < z0 i + w i; linarith [hwp i], hRegion, hc, hm, hf,
    z0, hK, hz0q⟩

/-- **Unconditional sphere version of the Brouwer necessity for `IsEq`.**  On the region produced by
`exists_sphere_retract` (every economy with `ι` nonempty; `0 < N < N0`; any `ε0 > 0`): if every realised load
of the sphere class (continuous self-maps `g` of `K` with values on `K ∩ S`) has an `IsEq` at `ε0`, then every
continuous self-map of `K ∩ S` has a fixed point.  No retraction hypothesis; `K ∩ S ≠ ∅`. -/
theorem brouwer_sphere_unconditional [Nonempty ι] (E : Econ ι) :
    ∃ N0 : ℝ, 0 < N0 ∧ ∀ N : ℝ, 0 < N → N < N0 → ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (c d : ι → ℝ) (lo hi : ℝ), (∀ i, c i < d i) ∧
        Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧ (∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1) ∧
        ((∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
          (∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1) →
          ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
            ∃ y, IsEq (E := E) (realLoad hA) N y ε0) →
         ∀ k : (ι → ℝ) → ι → ℝ, Continuous k →
          (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → k z ∈ Box c d ∧ k z ⬝ᵥ E.Sig *ᵥ k z = 1) →
          ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ k z = z) := by
  obtain ⟨N0, hN0, H⟩ := exists_sphere_retract E
  refine ⟨N0, hN0, fun N hN hNN0 ε0 hε => ?_⟩
  obtain ⟨c, d, lo, hi, ρ, hcd, hR, hρc, hρ, hρid, hne⟩ := H N hN hNN0 ε0 hε
  exact ⟨c, d, lo, hi, hcd, hR, hne, fun HH k hk hkK =>
    brouwer_sphere_of_isEq hR hN ρ hρc hρ hρid HH hk hkK⟩

/-! ### `Λ_h` for `σ_f² > 0` -/

/-- Exact characterisation: a `Load` is realised iff its `Tmap` has no zero coordinate. -/
theorem realised_iff_ne (L : Load ι) {N ε0 : ℝ} (hε : 0 < ε0) :
    (∃ hA : Admissible E (Real.sqrt (E.S / N)) ε0 L.lo L.hi (Tmap (E := E) L N ε0),
        ∀ y i, (realLoad hA).Λ y i = L.Λ y i) ↔ ∀ y i, Tmap (E := E) L N ε0 y i ≠ 0 := by
  constructor
  · rintro ⟨hA, _⟩ y i
    exact hA.ne y i
  · intro hne
    exact realised_of_ne L hε hne

lemma Gm_row (p x : ι → ℝ) (i : ι) :
    (E.Gm p *ᵥ x) i = (E.Dv i * (1 + p i) + E.su i) * x i + E.sf2 * E.β i * ∑ j, E.β j * x j := by
  rw [Gm_apply, sig_mulVec_apply]; ring

/-- If `σ_f² |β_i| Σ_j |β_j| a_j < D_i a_i` for all `i`, then every coordinate of `qv p` is positive
for every `p ≥ 0`. -/
theorem qv_pos_of_small (hC : ∀ i, E.sf2 * |E.β i| * (∑ j, |E.β j| * E.a j) < E.Dv i * E.a i)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) : 0 < E.qv p i := by
  set q := E.qv p with hq
  set B := ∑ j, E.β j * q j with hB
  have hd : ∀ j, E.Dv j ≤ E.Dv j * (1 + p j) + E.su j := fun j => by
    nlinarith [mul_nonneg (E.Dv_pos j).le (hp j), E.su_pos j]
  have hdp : ∀ j, 0 < E.Dv j * (1 + p j) + E.su j := fun j => (E.Dv_pos j).trans_le (hd j)
  have hrow : ∀ j, (E.Dv j * (1 + p j) + E.su j) * q j + E.sf2 * E.β j * B = E.Dv j * E.a j := by
    intro j
    have := congrFun (E.Gm_qv hp) j
    rw [Gm_row] at this
    exact this
  have hqj : ∀ j, q j = (E.Dv j * E.a j - E.sf2 * E.β j * B) / (E.Dv j * (1 + p j) + E.su j) := by
    intro j
    rw [eq_div_iff (hdp j).ne']
    linarith [hrow j]
  set W : ℝ := ∑ j, E.β j ^ 2 / (E.Dv j * (1 + p j) + E.su j) with hW
  set T : ℝ := ∑ j, E.β j * (E.Dv j * E.a j) / (E.Dv j * (1 + p j) + E.su j) with hT
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hdp j).le
  have hBT : B * (1 + E.sf2 * W) = T := by
    have h1 : B = ∑ j, (E.β j * (E.Dv j * E.a j) / (E.Dv j * (1 + p j) + E.su j)
        - E.sf2 * B * (E.β j ^ 2 / (E.Dv j * (1 + p j) + E.su j))) := by
      rw [hB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hqj j]; ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rw [← hT, ← hW] at h1
    linarith
  have hT_le : |T| ≤ ∑ j, |E.β j| * E.a j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hdj := hdp j
    have hDa : 0 < E.Dv j * E.a j := mul_pos (E.Dv_pos j) (E.a_pos j)
    rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hDa hdj)]
    have : E.Dv j * E.a j / (E.Dv j * (1 + p j) + E.su j) ≤ E.a j := by
      rw [div_le_iff₀ hdj]
      nlinarith [hd j, E.a_pos j]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hBabs : |B| ≤ ∑ j, |E.β j| * E.a j := by
    have h1 : 1 ≤ 1 + E.sf2 * W := by nlinarith [mul_nonneg E.sf2_nonneg hW0]
    have h2 : |B| * (1 + E.sf2 * W) = |T| := by
      rw [← hBT, abs_mul, abs_of_pos (by linarith : 0 < 1 + E.sf2 * W)]
    nlinarith [abs_nonneg B]
  have hi := hrow i
  have hdi := hdp i
  have hb : E.sf2 * E.β i * B ≤ E.sf2 * |E.β i| * (∑ j, |E.β j| * E.a j) := by
    calc E.sf2 * E.β i * B ≤ |E.sf2 * E.β i * B| := le_abs_self _
      _ = E.sf2 * |E.β i| * |B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg E.sf2_nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBabs (mul_nonneg E.sf2_nonneg (abs_nonneg _))
  have hpos : 0 < (E.Dv i * (1 + p i) + E.su i) * q i := by
    have := hC i
    linarith
  exact (pos_iff_pos_of_mul_pos hpos).1 hdi

lemma tmap_ne_zero_of_small (hC : ∀ i, E.sf2 * |E.β i| * (∑ j, |E.β j| * E.a j) < E.Dv i * E.a i)
    (L : Load ι) {N ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (y : ι → ℝ) (i : ι) :
    Tmap (E := E) L N ε y i ≠ 0 := by
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have ht : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.mpr (div_pos E.S_pos hN)
  simp only [Tmap, Pi.smul_apply, smul_eq_mul]
  exact (mul_pos ht (qv_pos_of_small hC hp i)).ne'

/-- For `σ_f²` small relative to `σ_u` (`σ_f² |β_i| Σ_j |β_j| a_j < D_i a_i`), the paper's `Λ_h` load IS
realised (and so is every load); `σ_f² = 0` is the special case of `G2TopoEq.lamH_realised_sf0`. -/
theorem lamH_realised_small (hC : ∀ i, E.sf2 * |E.β i| * (∑ j, |E.β j| * E.a j) < E.Dv i * E.a i)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N ε0 : ℝ} (hN : 0 < N) (hε : 0 < ε0) :
    ∃ L : Load ι, (∀ y i, L.Λ y i = LamH E c y i) ∧
      ∃ hA : Admissible E (Real.sqrt (E.S / N)) ε0 L.lo L.hi (Tmap (E := E) L N ε0),
        ∀ y i, (realLoad hA).Λ y i = L.Λ y i := by
  obtain ⟨L, hL⟩ := lamH_load (E := E) hc0 hc1
  exact ⟨L, hL, realised_of_ne L hε (tmap_ne_zero_of_small hC L hN hε.le)⟩

end Fama.ThmJ.G2TopoSphere

open Fama.ThmJ.G2TopoSphere in
#print axioms retraction_box
open Fama.ThmJ.G2TopoSphere in
#print axioms exists_sphere_retract
open Fama.ThmJ.G2TopoSphere in
#print axioms brouwer_sphere_unconditional
open Fama.ThmJ.G2TopoSphere in
#print axioms qv_pos_of_small
open Fama.ThmJ.G2TopoSphere in
#print axioms lamH_realised_small
open Fama.ThmJ.G2TopoSphere in
#print axioms realised_iff_ne
