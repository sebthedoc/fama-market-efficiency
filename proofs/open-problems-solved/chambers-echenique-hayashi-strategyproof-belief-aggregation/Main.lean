import Mathlib

/-!
# Positive Resolution of Chambers–Echenique–Hayashi (arXiv:2405.01655v1, Sec. 5) for Log Utility

For the common-vNM-utility belief aggregation model with logarithmic utility `u(z) = log z`,
arbitrary Arrow-security prices `π : Fin (m + 1) → ℝ` with `∀ s, 0 < π s`, arbitrary wealth
`0 < w`, any number of agents `n ≥ 2`, and any number of states `|S| = m + 1 ≥ 2`:

The **stick-breaking minimum rule** `stickMinRule` maps the belief simplex `Δ(S)^n → Δ(S)`
and satisfies ALL of:
1. **Valid range**: maps `Δ(S)^n → Δ(S)` (and `Δ°(S)^n → Δ°(S)`).
2. **Strategy-proofness (exact log-utility form on `Δ°(S)^n`)**:
   for all `p`, `i`, `q_i ∈ Δ°(S)`,
   `∑ s, p i s * log ((w / π s) * f p s) ≥ ∑ s, p i s * log ((w / π s) * f (update p i q_i) s)`.
   (Because optimal portfolios satisfy `x_s(q) = (w / π_s) * q_s`, this is literally the
   paper's definition `f(p) R(p_i) f(q_i, p_{-i})`.)
3. **Strategy-proofness (exact likelihood form on ALL of `Δ(S)^n`)**:
   for all `p`, `i`, `q_i ∈ Δ(S)`,
   `∏ s, (f p s) ^ (p i s) ≥ ∏ s, (f (update p i q_i) s) ^ (p i s)`.
4. **Unanimity**: `f (fun _ => p) = p` for all `p ∈ Δ(S)`.
5. **Anonymity**: `f (p ∘ σ) = f p` for every permutation `σ : Equiv.Perm (Fin n)`.
6. **Surjectivity** (full `(m)`-dimensional range, NOT 1-dimensional!).
7. **Non-dictatorial**: `¬ ∃ i, ∀ p ∈ Δ°(S)^n, f p = p i` (and same on `Δ(S)^n`).
8. **Non-constant**: `¬ ∃ q, ∀ p ∈ Δ°(S)^n, f p = q` (and same on `Δ(S)^n`).

**Why it works (the stick-breaking miracle):**
Parameterize `q ∈ Δ(m + 1)` inductively by `r ∈ [0, 1]^m`:
- `m = 0`: `fromStick 0 r = (1)`
- `m + 1`: `fromStick (m + 1) (r₀, r') = (r₀, (1 - r₀) * fromStick m r')`.

Then the log-utility / likelihood objective factors **exactly** over the product cube `[0, 1]^m`:
`∏ s, (fromStick r s) ^ (p s) = r₀^(p₀) * (1 - r₀)^(1 - p₀) * ∏ s, (fromStick r' s) ^ (tailNorm p s)`.

Each coordinate factor `t ↦ t^a * (1 - t)^b` is single-peaked on `[0, 1]` with peak `a / (a + b)`,
so applying `min` independently to each stick-breaking coordinate is strategy-proof, unanimous,
anonymous, surjective, non-dictatorial, and non-constant!

Concrete non-vacuous instances at `n = 2, |S| = 3` (and `n = 3, |S| = 4`) are proved at the end.
-/

open scoped BigOperators
open Finset Set Real

noncomputable section

namespace CEHStickBreaking

/-! ### 1. Simplex definitions -/

/-- Closed probability simplex `Δ(Fin (m + 1))`. -/
def InSimplex {m : ℕ} (p : Fin (m + 1) → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1

/-- Open (full-support) probability simplex `Δ°(Fin (m + 1))`. -/
def InOpenSimplex {m : ℕ} (p : Fin (m + 1) → ℝ) : Prop :=
  (∀ s, 0 < p s) ∧ ∑ s, p s = 1

lemma InOpenSimplex.toSimplex {m : ℕ} {p : Fin (m + 1) → ℝ} (hp : InOpenSimplex p) :
    InSimplex p :=
  ⟨fun s => (hp.1 s).le, hp.2⟩

lemma InSimplex.le_one {m : ℕ} {p : Fin (m + 1) → ℝ} (hp : InSimplex p) (s : Fin (m + 1)) :
    p s ≤ 1 := by
  have h := Finset.single_le_sum (f := p) (fun t _ => hp.1 t) (Finset.mem_univ s)
  linarith [hp.2]

lemma InOpenSimplex.lt_one {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ} (hp : InOpenSimplex p)
    (s : Fin (m + 1)) : p s < 1 := by
  have hne : ∃ t : Fin (m + 1), t ≠ s := by
    by_cases hs : s.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
  obtain ⟨t, hts⟩ := hne
  have hsum : p s + p t ≤ ∑ u : Fin (m + 1), p u := by
    have hpair : ∑ u ∈ ({s, t} : Finset (Fin (m + 1))), p u ≤ ∑ u : Fin (m + 1), p u :=
      Finset.sum_le_univ_sum_of_nonneg (fun u => (hp.1 u).le)
    rw [Finset.sum_pair hts.symm] at hpair
    exact hpair
  linarith [hp.1 t, hp.2]

/-! ### 2. Stick-breaking bijection between `[0, 1]^m` and `Δ(Fin (m + 1))` -/

/-- Stick-breaking map `Φ : (Fin m → ℝ) → (Fin (m + 1) → ℝ)`. -/
def fromStick : (m : ℕ) → (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  | 0, _ => fun _ => 1
  | m + 1, r =>
    Fin.cons (r 0) (fun s => (1 - r 0) * fromStick m (fun k => r k.succ) s)

/-- Inverse stick-breaking map `Ψ : (Fin (m + 1) → ℝ) → (Fin m → ℝ)`. -/
def toStick : (m : ℕ) → (Fin (m + 1) → ℝ) → (Fin m → ℝ)
  | 0, _ => fun k => k.elim0
  | m + 1, p =>
    Fin.cons (p 0) (fun k =>
      if 1 - p 0 > 0 then toStick m (fun s => p s.succ / (1 - p 0)) k else 0)

/-- The `r`-cube `[0, 1]^m`. -/
def InCube {m : ℕ} (r : Fin m → ℝ) : Prop :=
  ∀ k, 0 ≤ r k ∧ r k ≤ 1

/-- The open `r`-cube `(0, 1)^m`. -/
def InOpenCube {m : ℕ} (r : Fin m → ℝ) : Prop :=
  ∀ k, 0 < r k ∧ r k < 1

lemma InOpenCube.toCube {m : ℕ} {r : Fin m → ℝ} (hr : InOpenCube r) : InCube r :=
  fun k => ⟨(hr k).1.le, (hr k).2.le⟩

lemma tail_sum_eq {m : ℕ} (p : Fin (m + 1) → ℝ) (hsum : ∑ s, p s = 1) :
    ∑ s : Fin m, p s.succ = 1 - p 0 := by
  have := Fin.sum_univ_succ p
  linarith

/-- `fromStick` maps `[0, 1]^m` into `Δ(Fin (m + 1))`. -/
lemma fromStick_inSimplex : ∀ {m : ℕ} {r : Fin m → ℝ}, InCube r → InSimplex (fromStick m r)
  | 0, _, _ => ⟨fun _ => by norm_num [fromStick], by simp [fromStick]⟩
  | m + 1, r, hr => by
    have htail := fromStick_inSimplex (m := m) (r := fun k => r k.succ) (fun k => hr k.succ)
    constructor
    · intro s
      refine Fin.cases ?_ ?_ s
      · simp [fromStick, (hr 0).1]
      · intro t
        simp only [fromStick, Fin.cons_succ]
        exact mul_nonneg (sub_nonneg.mpr (hr 0).2) (htail.1 t)
    · rw [Fin.sum_univ_succ]
      simp only [fromStick, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, htail.2]
      ring

/-- `fromStick` maps `(0, 1)^m` into `Δ°(Fin (m + 1))`. -/
lemma fromStick_inOpenSimplex : ∀ {m : ℕ} {r : Fin m → ℝ}, InOpenCube r → InOpenSimplex (fromStick m r)
  | 0, _, _ => ⟨fun _ => by norm_num [fromStick], by simp [fromStick]⟩
  | m + 1, r, hr => by
    have htail := fromStick_inOpenSimplex (m := m) (r := fun k => r k.succ) (fun k => hr k.succ)
    constructor
    · intro s
      refine Fin.cases ?_ ?_ s
      · simp [fromStick, (hr 0).1]
      · intro t
        simp only [fromStick, Fin.cons_succ]
        exact mul_pos (sub_pos.mpr (hr 0).2) (htail.1 t)
    · rw [Fin.sum_univ_succ]
      simp only [fromStick, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, htail.2]
      ring

/-- `toStick` maps `Δ(Fin (m + 1))` into `[0, 1]^m`. -/
lemma toStick_inCube : ∀ {m : ℕ} {p : Fin (m + 1) → ℝ}, InSimplex p → InCube (toStick m p)
  | 0, _, _ => fun k => k.elim0
  | m + 1, p, hp => by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp only [toStick, Fin.cons_zero]
      exact ⟨hp.1 0, hp.le_one 0⟩
    · intro j
      simp only [toStick, Fin.cons_succ]
      split_ifs with hpos
      · have hp' : InSimplex (fun s : Fin (m + 1) => p s.succ / (1 - p 0)) := by
          constructor
          · intro s; exact div_nonneg (hp.1 s.succ) hpos.le
          · simp only [← Finset.sum_div, tail_sum_eq p hp.2]
            exact div_self hpos.ne'
        exact toStick_inCube hp' j
      · norm_num

/-- `toStick` maps `Δ°(Fin (m + 1))` into `(0, 1)^m`. -/
lemma toStick_inOpenCube : ∀ {m : ℕ} {p : Fin (m + 1) → ℝ}, InOpenSimplex p → InOpenCube (toStick m p)
  | 0, _, _ => fun k => k.elim0
  | m + 1, p, hp => by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp only [toStick, Fin.cons_zero]
      exact ⟨hp.1 0, hp.lt_one (by omega) 0⟩
    · intro j
      simp only [toStick, Fin.cons_succ]
      have hpos : 0 < 1 - p 0 := sub_pos.mpr (hp.lt_one (by omega) 0)
      rw [ite_eq_left hpos]
      have hp' : InOpenSimplex (fun s : Fin (m + 1) => p s.succ / (1 - p 0)) := by
        constructor
        · intro s; exact div_pos (hp.1 s.succ) hpos
        · simp only [← Finset.sum_div, tail_sum_eq p hp.2]
          exact div_self hpos.ne'
      exact toStick_inOpenCube hp' j

/-- Exact left-inverse identity: `fromStick m (toStick m p) = p` for all `p ∈ Δ(Fin (m + 1))`. -/
lemma fromStick_toStick : ∀ {m : ℕ} {p : Fin (m + 1) → ℝ}, InSimplex p →
    fromStick m (toStick m p) = p
  | 0, p, hp => by
    funext s
    have hs : s = 0 := Fin.ext (by omega)
    subst hs
    simpa [fromStick] using hp.2.symm
  | m + 1, p, hp => by
    funext s
    refine Fin.cases ?_ ?_ s
    · simp [fromStick, toStick]
    · intro t
      simp only [fromStick, toStick, Fin.cons_zero, Fin.cons_succ]
      by_cases hpos : 1 - p 0 > 0
      · have hpos_fn : (fun k : Fin m => if 1 - p 0 > 0 then
            toStick m (fun u => p u.succ / (1 - p 0)) k else 0) =
            toStick m (fun u => p u.succ / (1 - p 0)) := by
          funext k; exact ite_eq_left hpos
        have hp' : InSimplex (fun u : Fin (m + 1) => p u.succ / (1 - p 0)) := by
          constructor
          · intro u; exact div_nonneg (hp.1 u.succ) hpos.le
          · simp only [← Finset.sum_div, tail_sum_eq p hp.2]
            exact div_self hpos.ne'
        rw [hpos_fn, fromStick_toStick hp']
        field_simp [hpos.ne']
      · have h1 : 1 - p 0 = 0 := le_antisymm (not_lt.mp hpos) (sub_nonneg.mpr (hp.le_one 0))
        rw [h1, zero_mul]
        have hsum0 : ∑ u : Fin (m + 1), p u.succ = 0 := by
          rw [tail_sum_eq p hp.2, h1]
        have hzero : p t.succ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hp.1 u.succ)).mp hsum0 t (Finset.mem_univ t)
        exact hzero.symm

/-! ### 3. Single-peakedness of Bernoulli likelihood `t ↦ t^a * (1 - t)^b` -/

/-- Bernoulli likelihood `g(a, b, t) = t^a * (1 - t)^b` (with `0^0 = 1`). -/
def bernLik (a b t : ℝ) : ℝ := t ^ a * (1 - t) ^ b

lemma bernLik_nonneg {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bernLik a b t :=
  mul_nonneg (Real.rpow_nonneg ht0 a) (Real.rpow_nonneg (sub_nonneg.mpr ht1) b)

lemma bernLik_symm (a b t : ℝ) : bernLik a b t = bernLik b a (1 - t) := by
  unfold bernLik; rw [show 1 - (1 - t) = t by ring, mul_comm]

/-- `t ↦ t^a * (1 - t)^b` is weakly increasing on `[0, a / (a + b)]`. -/
lemma bernLik_mono_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (ht2 : t2 ≤ a / (a + b)) :
    bernLik a b t1 ≤ bernLik a b t2 := by
  have hp_le1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ht2_le1 : t2 ≤ 1 := ht2.trans hp_le1
  have ht1_le1 : t1 ≤ 1 := h12.trans ht2_le1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have ht2_0 : t2 = 0 := le_antisymm (by simpa using ht2) (ht1.trans h12)
    have ht1_0 : t1 = 0 := le_antisymm (h12.trans ht2_0.le) ht1
    rw [ht1_0, ht2_0]
  · rcases eq_or_lt_of_le ht1 with rfl | ht1_pos
    · have : bernLik a b 0 = 0 := by
        unfold bernLik; rw [Real.zero_rpow ha_pos.ne', zero_mul]
      rw [this]; exact bernLik_nonneg (le_trans (le_refl 0) h12) ht2_le1
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · unfold bernLik
        simp only [Real.rpow_zero, mul_one]
        exact Real.rpow_le_rpow ht1_pos.le h12 ha_pos.le
      · have hp_lt1 : a / (a + b) < 1 := (div_lt_one hab).mpr (by linarith)
        have ht2_lt1 : t2 < 1 := lt_of_le_of_lt ht2 hp_lt1
        let h : ℝ → ℝ := fun t => a * Real.log t + b * Real.log (1 - t)
        have hderiv : ∀ t ∈ Icc t1 t2,
            HasDerivAt h (a / t - b / (1 - t)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ht1_pos ht.1
          have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 ht2_lt1)
          have h1 : HasDerivAt (fun x => a * Real.log x) (a * t⁻¹) t :=
            (Real.hasDerivAt_log ht_pos.ne').const_mul a
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
            (hasDerivAt_id t).const_sub 1
          have h2 : HasDerivAt (fun x => b * Real.log (1 - x)) (b * ((1 - t)⁻¹ * (-1))) t :=
            ((Real.hasDerivAt_log h1t_pos.ne').comp t hsub).const_mul b
          convert h1.add h2 using 1
          field_simp [ht_pos.ne', h1t_pos.ne']; ring
        have hnonneg : ∀ t ∈ interior (Icc t1 t2), 0 ≤ deriv h t := by
          intro t ht
          have ht' : t ∈ Icc t1 t2 := interior_subset ht
          rw [(hderiv t ht').deriv]
          have ht_pos : 0 < t := lt_of_lt_of_le ht1_pos ht'.1
          have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht'.2 ht2_lt1)
          rw [sub_nonneg, div_le_div_iff₀ h1t_pos ht_pos]
          have hle : t ≤ a / (a + b) := ht'.2.trans ht2
          have := (le_div_iff₀ hab).mp hle
          nlinarith
        have hmono : MonotoneOn h (Icc t1 t2) :=
          monotoneOn_of_deriv_nonneg (convex_Icc t1 t2)
            (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            hnonneg
        have hle := hmono ⟨le_refl t1, h12⟩ ⟨h12, le_refl t2⟩ h12
        have hexp : ∀ t, 0 < t → t < 1 → Real.exp (h t) = bernLik a b t := by
          intro t ht0 ht1'
          unfold h bernLik
          rw [Real.exp_add, Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos (sub_pos.mpr ht1')]
          ring_nf
        rw [← hexp t1 ht1_pos (lt_of_le_of_lt h12 ht2_lt1),
            ← hexp t2 (lt_of_lt_of_le ht1_pos h12) ht2_lt1]
        exact Real.exp_le_exp.mpr hle

/-- `t ↦ t^a * (1 - t)^b` is weakly decreasing on `[a / (a + b), 1]`. -/
lemma bernLik_anti_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {t1 t2 : ℝ} (ht1 : a / (a + b) ≤ t1) (h12 : t1 ≤ t2) (ht2 : t2 ≤ 1) :
    bernLik a b t2 ≤ bernLik a b t1 := by
  rw [bernLik_symm a b t2, bernLik_symm a b t1]
  refine bernLik_mono_left hb ha (by linarith) (sub_nonneg.mpr ht2) (by linarith) ?_
  have heq : 1 - a / (a + b) = b / (b + a) := by
    have hba : b + a ≠ 0 := by linarith
    field_simp [hab.ne', hba]; ring
  linarith

/-! ### 4. Coordinate-wise minimum on `Fin n → ℝ` -/

/-- Minimum of a vector `x : Fin n → ℝ` for `n ≥ 1`. -/
def minVec {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) x

lemma minVec_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (i : Fin n) : minVec hn x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

lemma le_minVec {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} {c : ℝ} (h : ∀ i, c ≤ x i) :
    c ≤ minVec hn x :=
  Finset.le_inf' _ _ (fun i _ => h i)

lemma minVec_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : minVec hn (fun _ => c) = c :=
  le_antisymm (minVec_le hn _ ⟨0, by omega⟩) (le_minVec hn (fun _ => le_refl c))

lemma minVec_comp_perm {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    minVec hn (x ∘ σ) = minVec hn x := by
  apply le_antisymm
  · refine le_minVec hn (fun i => ?_)
    have := minVec_le hn (x ∘ σ) (σ.symm i)
    simpa [Function.comp] using this
  · refine le_minVec hn (fun i => minVec_le hn x (σ i))

lemma minVec_in_Icc {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ minVec hn x ∧ minVec hn x ≤ 1 :=
  ⟨le_minVec hn (fun i => (hx i).1), (minVec_le hn x ⟨0, by omega⟩).trans (hx ⟨0, by omega⟩).2⟩

lemma minVec_in_Ioo {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1) :
    0 < minVec hn x ∧ minVec hn x < 1 := by
  have hmem : ∃ i : Fin n, minVec hn x = x i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) x
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hmem
  rw [hi]; exact hx i

/-- Key betweenness property of `minVec`: changing agent `i`'s report moves `minVec`
    either weakly further below `x i`, or weakly further above `x i` (actually only when `minVec = x i`). -/
lemma minVec_between {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    minVec hn (Function.update x i y) ≤ minVec hn x ∨
    (minVec hn x = x i ∧ x i ≤ minVec hn (Function.update x i y)) := by
  by_cases hy : y ≤ x i
  · left
    refine le_minVec hn (fun j => ?_)
    by_cases hji : j = i
    · rw [hji]; exact (minVec_le hn (Function.update x i y) i).trans (by simp [hy])
    · simpa [Function.update, hji] using minVec_le hn (Function.update x i y) j
  · push Not at hy
    by_cases hmin : minVec hn x = x i
    · right
      refine ⟨hmin, ?_⟩
      rw [← hmin]
      refine le_minVec hn (fun j => ?_)
      by_cases hji : j = i
      · rw [hji]; simp only [Function.update_self]; exact (minVec_le hn x i).trans hy.le
      · simpa [Function.update, hji] using minVec_le hn x j
    · left
      have hlt : minVec hn x < x i := lt_of_le_of_ne (minVec_le hn x i) hmin
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) x
      have hj' : minVec hn x = x j := hj
      have hji : j ≠ i := fun h => by rw [h] at hj'; exact hmin hj'
      have := minVec_le hn (Function.update x i y) j
      simp only [Function.update, hji, ↓reduceDIte] at this
      linarith

/-- Strategy-proofness of `minVec` for any Bernoulli likelihood `bernLik a b`. -/
lemma minVec_bernLik_sp {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (i : Fin n)
    (hpeak : a + b > 0 → x i = a / (a + b)) (y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    bernLik a b (minVec hn (Function.update x i y)) ≤ bernLik a b (minVec hn x) := by
  by_cases hab : a + b > 0
  · have hx' : ∀ j, 0 ≤ Function.update x i y j ∧ Function.update x i y j ≤ 1 := by
      intro j; by_cases hji : j = i
      · subst hji; simpa using hy
      · simpa [Function.update, hji] using hx j
    have hm_in := minVec_in_Icc hn hx
    have hm'_in := minVec_in_Icc hn hx'
    rcases minVec_between hn x i y with hle | ⟨heq, hge⟩
    · exact bernLik_mono_left ha hb hab hm'_in.1 hle (by rw [← hpeak hab]; exact minVec_le hn x i)
    · rw [heq, hpeak hab]
      exact bernLik_anti_right ha hb hab (le_refl _) (by rw [← hpeak hab]; exact hge) hm'_in.2
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [bernLik, ha0, hb0]

/-! ### 5. Exact multiplicative (likelihood) factorization -/

/-- Likelihood utility `L_p(q) = ∏ s, q_s^(p_s)` (with `0^0 = 1`, Lean's `Real.zero_rpow`). -/
def lik {m : ℕ} (p q : Fin (m + 1) → ℝ) : ℝ :=
  ∏ s : Fin (m + 1), q s ^ p s

/-- Exact stick-breaking factorization of `lik`:
    `lik p (fromStick (m+1) r) = bernLik (p 0) (1 - p 0) (r 0) * lik p' (fromStick m r')`
    (with the tail factor equal to `1` when `1 - p 0 = 0`). -/
lemma lik_nonneg {m : ℕ} {p q : Fin (m + 1) → ℝ} (hq : InSimplex q) : 0 ≤ lik p q :=
  Finset.prod_nonneg (fun s _ => Real.rpow_nonneg (hq.1 s) (p s))

lemma lik_fromStick_succ {m : ℕ} {p : Fin (m + 1 + 1) → ℝ} (hp : InSimplex p)
    {r : Fin (m + 1) → ℝ} (hr : InCube r) :
    lik p (fromStick (m + 1) r) =
      bernLik (p 0) (1 - p 0) (r 0) *
      (if 1 - p 0 > 0 then
        (lik (fun s => p s.succ / (1 - p 0)) (fromStick m (fun k => r k.succ))) ^ (1 - p 0)
      else 1) := by
  unfold lik bernLik
  rw [Fin.prod_univ_succ]
  simp only [fromStick, Fin.cons_zero, Fin.cons_succ]
  have h1r : 0 ≤ 1 - r 0 := sub_nonneg.mpr (hr 0).2
  have htail_cube : InCube (fun k : Fin m => r k.succ) := fun k => hr k.succ
  have htail_s := fromStick_inSimplex htail_cube
  by_cases hpos : 1 - p 0 > 0
  · rw [ite_eq_left hpos]
    have hprod_eq :
        ∏ s : Fin (m + 1), ((1 - r 0) * fromStick m (fun k => r k.succ) s) ^ p s.succ =
        (1 - r 0) ^ (∑ s : Fin (m + 1), p s.succ) *
        ∏ s : Fin (m + 1), (fromStick m (fun k => r k.succ) s) ^ p s.succ := by
      have hsplit : ∀ s : Fin (m + 1),
          ((1 - r 0) * fromStick m (fun k => r k.succ) s) ^ p s.succ =
          (1 - r 0) ^ p s.succ * (fromStick m (fun k => r k.succ) s) ^ p s.succ :=
        fun s => Real.mul_rpow h1r (htail_s.1 s)
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_nonneg h1r (fun s _ => hp.1 s.succ)]
    rw [hprod_eq, tail_sum_eq p hp.2]
    have hprod_rpow : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℝ) (c : ℝ),
        (∀ a ∈ s, 0 ≤ f a) → (∏ a ∈ s, f a) ^ c = ∏ a ∈ s, (f a) ^ c := by
      intro s f c hf
      induction s using Finset.cons_induction with
      | empty => simp [Real.one_rpow]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
            Real.mul_rpow (hf a (Finset.mem_cons_self _ _))
              (Finset.prod_nonneg (fun b hb => hf b (Finset.mem_cons_of_mem hb))),
            ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))]
    have hscale :
        ∏ s : Fin (m + 1), (fromStick m (fun k => r k.succ) s) ^ p s.succ =
        (∏ s : Fin (m + 1), (fromStick m (fun k => r k.succ) s) ^ (p s.succ / (1 - p 0))) ^ (1 - p 0) := by
      rw [hprod_rpow Finset.univ (fun s => (fromStick m (fun k => r k.succ) s) ^ (p s.succ / (1 - p 0))) (1 - p 0)
            (fun s _ => Real.rpow_nonneg (htail_s.1 s) _)]
      refine Finset.prod_congr rfl (fun s _ => ?_)
      rw [← Real.rpow_mul (htail_s.1 s), div_mul_cancel₀ _ hpos.ne']
    rw [hscale, mul_assoc]
  · rw [ite_eq_right hpos, mul_one]
    have h1 : 1 - p 0 = 0 := le_antisymm (not_lt.mp hpos) (sub_nonneg.mpr (hp.le_one 0))
    rw [h1, Real.rpow_zero, mul_one]
    have hsum0 : ∑ s : Fin (m + 1), p s.succ = 0 := by rw [tail_sum_eq p hp.2, h1]
    have hprod1 : ∏ s : Fin (m + 1), ((1 - r 0) * fromStick m (fun k => r k.succ) s) ^ p s.succ = 1 := by
      refine Finset.prod_eq_one (fun s _ => ?_)
      have hs0 : p s.succ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hp.1 u.succ)).mp hsum0 s (Finset.mem_univ s)
      rw [hs0, Real.rpow_zero]
    rw [hprod1, mul_one]

/-- On the open simplex, `lik p q = exp (∑ s, p s * log (q s))`. -/
lemma lik_eq_exp_log {m : ℕ} {p q : Fin (m + 1) → ℝ} (hq : InOpenSimplex q) :
    lik p q = Real.exp (∑ s : Fin (m + 1), p s * Real.log (q s)) := by
  unfold lik
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  rw [Real.rpow_def_of_pos (hq.1 s), mul_comm]

/-! ### 6. The stick-breaking minimum rule and its properties -/

/-- Stick-breaking minimum belief aggregation rule `f : Δ(m + 1)^n → Δ(m + 1)`. -/
def stickMinRule {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (p : Fin n → Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fromStick m (fun k => minVec hn (fun j => toStick m (p j) k))

/-- Core strategy-proofness inequality in stick-breaking coordinates (clean top-level induction on `m`). -/
lemma stickMin_lik_sp_cube {n : ℕ} (hn : 1 ≤ n) : ∀ {m : ℕ}
    (u : Fin (m + 1) → ℝ) (hu : InSimplex u)
    (sT : Fin n → Fin m → ℝ) (hsT : ∀ j, InCube (sT j))
    (i : Fin n) (sD : Fin m → ℝ) (hsD : InCube sD)
    (hmatch : ∀ k, sT i k = toStick m u k),
    lik u (fromStick m (fun k => minVec hn (fun j => Function.update sT i sD j k))) ≤
    lik u (fromStick m (fun k => minVec hn (fun j => sT j k)))
  | 0, _, _, _, _, _, _, _, _ => by
    simp [lik, fromStick]
  | m + 1, u, hu, sT, hsT, i, sD, hsD, hmatch => by
    let smT : Fin (m + 1) → ℝ := fun k => minVec hn (fun j => sT j k)
    let smD : Fin (m + 1) → ℝ := fun k => minVec hn (fun j => Function.update sT i sD j k)
    have hsmT_c : InCube smT := fun k => minVec_in_Icc hn (fun j => hsT j k)
    have hsmD_c : InCube smD := fun k => minVec_in_Icc hn (fun j => by
      by_cases hji : j = i
      · subst hji; simpa using hsD k
      · simpa [Function.update, hji] using hsT j k)
    change lik u (fromStick (m + 1) smD) ≤ lik u (fromStick (m + 1) smT)
    rw [lik_fromStick_succ hu hsmD_c, lik_fromStick_succ hu hsmT_c]
    have hh : bernLik (u 0) (1 - u 0) (smD 0) ≤ bernLik (u 0) (1 - u 0) (smT 0) := by
      have hu0 : (fun j => Function.update sT i sD j 0) =
          Function.update (fun j => sT j 0) i (sD 0) := by
        funext j; by_cases hji : j = i <;> simp [Function.update, hji]
      change bernLik (u 0) (1 - u 0) (minVec hn (fun j => Function.update sT i sD j 0)) ≤
             bernLik (u 0) (1 - u 0) (minVec hn (fun j => sT j 0))
      rw [hu0]
      exact minVec_bernLik_sp hn (hu.1 0) (sub_nonneg.mpr (hu.le_one 0))
        (fun j => sT j 0) (fun j => hsT j 0) i
        (fun _ => by rw [hmatch 0]; simp [toStick]) (sD 0) (hsD 0)
    by_cases hu_pos : 1 - u 0 > 0
    · rw [ite_eq_left hu_pos, ite_eq_left hu_pos]
      let u' : Fin (m + 1) → ℝ := fun s => u s.succ / (1 - u 0)
      have hu'_s : InSimplex u' :=
        ⟨fun s => div_nonneg (hu.1 s.succ) hu_pos.le,
         by simp only [u', ← Finset.sum_div, tail_sum_eq u hu.2]; exact div_self hu_pos.ne'⟩
      have hstep := stickMin_lik_sp_cube hn u' hu'_s
        (fun j k => sT j k.succ) (fun j k => hsT j k.succ) i
        (fun k => sD k.succ) (fun k => hsD k.succ)
        (fun k => by rw [hmatch k.succ]; simp [toStick, hu_pos, u'])
      have hupd_eq : (fun k : Fin m => smD k.succ) =
          (fun k : Fin m => minVec hn (fun j => Function.update (fun j k => sT j k.succ) i (fun k => sD k.succ) j k)) := by
        funext k; simp only [smD]; congr 1; funext j; by_cases hji : j = i <;> simp [Function.update, hji]
      have htail_eq : (fun k : Fin m => smT k.succ) =
          (fun k : Fin m => minVec hn (fun j => sT j k.succ)) := rfl
      have hD_nn : 0 ≤ lik u' (fromStick m (fun k => smD k.succ)) :=
        lik_nonneg (fromStick_inSimplex (fun k => hsmD_c k.succ))
      rw [hupd_eq] at hD_nn ⊢
      rw [htail_eq]
      exact mul_le_mul hh
        (Real.rpow_le_rpow hD_nn hstep hu_pos.le)
        (Real.rpow_nonneg hD_nn _)
        (bernLik_nonneg (hsmT_c 0).1 (hsmT_c 0).2)
    · rw [ite_eq_right hu_pos, ite_eq_right hu_pos, mul_one, mul_one]
      exact hh

/-- **Property 1a:** `stickMinRule` maps `Δ(S)^n` into `Δ(S)`. -/
theorem stickMinRule_inSimplex {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {p : Fin n → Fin (m + 1) → ℝ} (hp : ∀ j, InSimplex (p j)) :
    InSimplex (stickMinRule hn m p) :=
  fromStick_inSimplex (fun k => minVec_in_Icc hn (fun j => toStick_inCube (hp j) k))

/-- **Property 1b:** `stickMinRule` maps `Δ°(S)^n` into `Δ°(S)`. -/
theorem stickMinRule_inOpenSimplex {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {p : Fin n → Fin (m + 1) → ℝ} (hp : ∀ j, InOpenSimplex (p j)) :
    InOpenSimplex (stickMinRule hn m p) :=
  fromStick_inOpenSimplex (fun k => minVec_in_Ioo hn (fun j => toStick_inOpenCube (hp j) k))

/-- **Property 2 (Likelihood Strategy-Proofness on ALL of `Δ(S)^n`):** -/
theorem stickMinRule_sp_lik {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {p : Fin n → Fin (m + 1) → ℝ} (hp : ∀ j, InSimplex (p j))
    (i : Fin n) {q : Fin (m + 1) → ℝ} (hq : InSimplex q) :
    lik (p i) (stickMinRule hn m (Function.update p i q)) ≤ lik (p i) (stickMinRule hn m p) := by
  unfold stickMinRule
  have hupd : (fun k => minVec hn (fun j => toStick m (Function.update p i q j) k)) =
      (fun k => minVec hn (fun j => Function.update (fun j => toStick m (p j)) i (toStick m q) j k)) := by
    funext k; congr 1; funext j; by_cases hji : j = i <;> simp [Function.update, hji]
  rw [hupd]
  exact stickMin_lik_sp_cube hn (p i) (hp i) (fun j => toStick m (p j))
    (fun j => toStick_inCube (hp j)) i (toStick m q) (toStick_inCube hq) (fun _ => rfl)

/-- **Property 3 (Exact Log-Utility Strategy-Proofness on `Δ°(S)^n` for ANY prices `pr > 0` and wealth `w > 0`):** -/
theorem stickMinRule_sp_log {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {pr : Fin (m + 1) → ℝ} (hpr : ∀ s, 0 < pr s) {w : ℝ} (hw : 0 < w)
    {p : Fin n → Fin (m + 1) → ℝ} (hp : ∀ j, InOpenSimplex (p j))
    (i : Fin n) {q : Fin (m + 1) → ℝ} (hq : InOpenSimplex q) :
    ∑ s : Fin (m + 1), p i s * Real.log ((w / pr s) * stickMinRule hn m (Function.update p i q) s) ≤
    ∑ s : Fin (m + 1), p i s * Real.log ((w / pr s) * stickMinRule hn m p s) := by
  have hp' : ∀ j, InOpenSimplex (Function.update p i q j) := by
    intro j; by_cases hji : j = i
    · subst hji; simpa using hq
    · simpa [Function.update, hji] using hp j
  have hfT := stickMinRule_inOpenSimplex hn m hp
  have hfD := stickMinRule_inOpenSimplex hn m hp'
  have hshift : ∀ r : Fin (m + 1) → ℝ, InOpenSimplex r →
      ∑ s, p i s * Real.log ((w / pr s) * r s) =
      (∑ s, p i s * Real.log (w / pr s)) + ∑ s, p i s * Real.log (r s) := by
    intro r hr
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Real.log_mul (div_pos hw (hpr s)).ne' (hr.1 s).ne', mul_add]
  rw [hshift _ hfD, hshift _ hfT]
  have hlik := stickMinRule_sp_lik hn m (fun j => (hp j).toSimplex) i hq.toSimplex
  rw [lik_eq_exp_log hfD, lik_eq_exp_log hfT] at hlik
  linarith [Real.exp_le_exp.mp hlik]

/-- **Property 4 (Unanimity):** `f(p, ..., p) = p` for all `p ∈ Δ(S)`. -/
theorem stickMinRule_unanimous {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {p : Fin (m + 1) → ℝ} (hp : InSimplex p) :
    stickMinRule hn m (fun _ => p) = p := by
  unfold stickMinRule
  have hconst : (fun k => minVec hn (fun _ : Fin n => toStick m p k)) = toStick m p := by
    funext k; exact minVec_const hn _
  rw [hconst, fromStick_toStick hp]

/-- **Property 5 (Anonymity):** invariant under every permutation of agents. -/
theorem stickMinRule_anonymous {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (p : Fin n → Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin n)) :
    stickMinRule hn m (p ∘ σ) = stickMinRule hn m p := by
  unfold stickMinRule
  congr 1; funext k
  exact minVec_comp_perm hn (fun j => toStick m (p j) k) σ

/-- **Property 6 (Surjectivity / full-dimensional range):** -/
theorem stickMinRule_surjective {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {q : Fin (m + 1) → ℝ} (hq : InSimplex q) :
    ∃ p : Fin n → Fin (m + 1) → ℝ, (∀ j, InSimplex (p j)) ∧ stickMinRule hn m p = q :=
  ⟨fun _ => q, fun _ => hq, stickMinRule_unanimous hn m hq⟩

/-- **Property 7 (Non-dictatorial on `Δ°(S)^n` for ALL `n ≥ 2` and `|S| ≥ 2`):** -/
theorem stickMinRule_non_dictatorial {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ i : Fin n, ∀ p : Fin n → Fin (m + 1) → ℝ,
      (∀ j, InOpenSimplex (p j)) → stickMinRule (by omega) m p = p i := by
  rintro ⟨i, hi⟩
  let mkP : ℝ → Fin (m + 1) → ℝ := fun c =>
    fromStick m (fun k => if k.val = 0 then c else 1 / 2)
  have hmkP_open : ∀ c, 0 < c → c < 1 → InOpenSimplex (mkP c) := by
    intro c hc0 hc1
    refine fromStick_inOpenSimplex (fun k => ?_)
    split_ifs <;> [exact ⟨hc0, hc1⟩; norm_num]
  let p : Fin n → Fin (m + 1) → ℝ := fun j => if j = i then mkP (1 / 2) else mkP (1 / 4)
  have hp_open : ∀ j, InOpenSimplex (p j) := by
    intro j; by_cases hji : j = i
    · simp only [p, hji, ↓reduceIte]; exact hmkP_open (1 / 2) (by norm_num) (by norm_num)
    · simp only [p, hji, ↓reduceIte]; exact hmkP_open (1 / 4) (by norm_num) (by norm_num)
  have hval := congr_fun (hi p hp_open) 0
  have h0_mk : ∀ c, mkP c 0 = c := by
    intro c; cases m with
    | zero => omega
    | succ d => simp [mkP, fromStick]
  have hother : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
  obtain ⟨j, hji⟩ := hother
  have hf0_le : stickMinRule (by omega) m p 0 ≤ 1 / 4 := by
    cases m with
    | zero => omega
    | succ d =>
      simp only [stickMinRule, fromStick, Fin.cons_zero]
      calc minVec (by omega) (fun u => toStick (d + 1) (p u) 0)
          ≤ toStick (d + 1) (p j) 0 := minVec_le _ _ j
        _ = p j 0 := by simp [toStick]
        _ = mkP (1 / 4) 0 := by simp [p, hji]
        _ = 1 / 4 := h0_mk (1 / 4)
  have hpi0 : p i 0 = 1 / 2 := by simp [p, h0_mk]
  linarith

/-- **Property 8 (Non-constant on `Δ°(S)^n` for ALL `n ≥ 1` and `|S| ≥ 2`):** -/
theorem stickMinRule_non_constant {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ q : Fin (m + 1) → ℝ, ∀ p : Fin n → Fin (m + 1) → ℝ,
      (∀ j, InOpenSimplex (p j)) → stickMinRule hn m p = q := by
  rintro ⟨q, hq⟩
  let mkP : ℝ → Fin (m + 1) → ℝ := fun c =>
    fromStick m (fun k => if k.val = 0 then c else 1 / 2)
  have hmkP_open : ∀ c, 0 < c → c < 1 → InOpenSimplex (mkP c) := by
    intro c hc0 hc1
    refine fromStick_inOpenSimplex (fun k => ?_)
    split_ifs <;> [exact ⟨hc0, hc1⟩; norm_num]
  have h1 := hq (fun _ => mkP (1 / 2)) (fun _ => hmkP_open (1 / 2) (by norm_num) (by norm_num))
  have h2 := hq (fun _ => mkP (1 / 4)) (fun _ => hmkP_open (1 / 4) (by norm_num) (by norm_num))
  rw [stickMinRule_unanimous hn m (hmkP_open (1 / 2) (by norm_num) (by norm_num)).toSimplex] at h1
  rw [stickMinRule_unanimous hn m (hmkP_open (1 / 4) (by norm_num) (by norm_num)).toSimplex] at h2
  have heq := congr_fun (h1.trans h2.symm) 0
  cases m with
  | zero => omega
  | succ d => simp [mkP, fromStick] at heq

/-! ### 7. Master Theorem (Positive Resolution for Log Utility, all `n ≥ 2`, `|S| ≥ 2`, `pr > 0`, `w > 0`) -/

/-- **Main Theorem (Positive Answer to Chambers–Echenique–Hayashi 2024, Sec. 5, for log utility):**
    For every `n ≥ 2` agents, every `|S| = m + 1 ≥ 2` states, every Arrow-security price vector
    `pr > 0`, and every wealth `w > 0`, there EXISTS a belief aggregation rule `f : Δ(S)^n → Δ(S)`
    that is simultaneously:
    - valid on both `Δ(S)^n` and `Δ°(S)^n`,
    - strategy-proof in exact log-utility form on `Δ°(S)^n` (for those `pr, w`),
    - strategy-proof in exact likelihood form on all of `Δ(S)^n`,
    - unanimous, anonymous, surjective (full `m`-dimensional range),
    - non-dictatorial, and non-constant. -/
theorem ceh_log_positive_resolution (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (pr : Fin (m + 1) → ℝ) (hpr : ∀ s, 0 < pr s) (w : ℝ) (hw : 0 < w) :
    ∃ f : (Fin n → Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ,
      (∀ p, (∀ j, InSimplex (p j)) → InSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → InOpenSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → ∀ i q, InOpenSimplex q →
        ∑ s, p i s * Real.log ((w / pr s) * f (Function.update p i q) s) ≤
        ∑ s, p i s * Real.log ((w / pr s) * f p s)) ∧
      (∀ p, (∀ j, InSimplex (p j)) → ∀ i q, InSimplex q →
        lik (p i) (f (Function.update p i q)) ≤ lik (p i) (f p)) ∧
      (∀ p, InSimplex p → f (fun _ => p) = p) ∧
      (∀ p (σ : Equiv.Perm (Fin n)), f (p ∘ σ) = f p) ∧
      (∀ q, InSimplex q → ∃ p, (∀ j, InSimplex (p j)) ∧ f p = q) ∧
      (¬ ∃ i, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = p i) ∧
      (¬ ∃ q, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = q) :=
  ⟨stickMinRule (by omega) m,
   fun _ hp => stickMinRule_inSimplex (by omega) m hp,
   fun _ hp => stickMinRule_inOpenSimplex (by omega) m hp,
   fun _ hp i _ hq => stickMinRule_sp_log (by omega) m hpr hw hp i hq,
   fun _ hp i _ hq => stickMinRule_sp_lik (by omega) m hp i hq,
   fun _ hp => stickMinRule_unanimous (by omega) m hp,
   fun p σ => stickMinRule_anonymous (by omega) m p σ,
   fun _ hq => stickMinRule_surjective (by omega) m hq,
   stickMinRule_non_dictatorial hn hm,
   stickMinRule_non_constant (by omega) hm⟩

/-! ### 8. Concrete Non-Vacuous Instances (Anti-Vacuity Rule) -/

/-- **Concrete instance at `n = 2` agents, `|S| = 3` states, `pr = (1, 1, 1)`, `w = 1`:**
    all hypotheses of `ceh_log_positive_resolution` hold simultaneously. -/
example :
    ∃ f : (Fin 2 → Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ p, (∀ j, InSimplex (p j)) → InSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → InOpenSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → ∀ i q, InOpenSimplex q →
        ∑ s, p i s * Real.log ((1 / (fun _ : Fin 3 => (1 : ℝ)) s) * f (Function.update p i q) s) ≤
        ∑ s, p i s * Real.log ((1 / (fun _ : Fin 3 => (1 : ℝ)) s) * f p s)) ∧
      (∀ p, (∀ j, InSimplex (p j)) → ∀ i q, InSimplex q →
        lik (p i) (f (Function.update p i q)) ≤ lik (p i) (f p)) ∧
      (∀ p, InSimplex p → f (fun _ => p) = p) ∧
      (∀ p (σ : Equiv.Perm (Fin 2)), f (p ∘ σ) = f p) ∧
      (∀ q, InSimplex q → ∃ p, (∀ j, InSimplex (p j)) ∧ f p = q) ∧
      (¬ ∃ i, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = p i) ∧
      (¬ ∃ q, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = q) :=
  ceh_log_positive_resolution 2 (by norm_num) 2 (by norm_num) (fun _ => 1)
    (fun _ => by norm_num) 1 (by norm_num)

/-- **Concrete numerical evaluation at `n = 2, |S| = 3`:**
    `stickMinRule` sends `p₁ = (1/2, 1/4, 1/4)` and `p₂ = (1/4, 1/2, 1/4)` to `(1/4, 3/8, 3/8)`,
    distinct from both `p₁` and `p₂` (and from their linear average `(3/8, 3/8, 1/4)`). -/
example :
    stickMinRule (n := 2) (by norm_num) 2
      (fun j => if j = 0 then ![1/2, 1/4, 1/4] else ![1/4, 1/2, 1/4]) = ![1/4, 3/8, 3/8] := by
  have hmin2 : ∀ (x : Fin 2 → ℝ), minVec (n := 2) (by norm_num) x = min (x 0) (x 1) := by
    intro x
    apply le_antisymm
    · exact le_min (minVec_le _ x 0) (minVec_le _ x 1)
    · refine le_minVec _ (fun j => ?_)
      fin_cases j
      · exact min_le_left _ _
      · exact min_le_right _ _
  funext s
  simp only [stickMinRule, hmin2]
  fin_cases s
  · simp [fromStick, toStick]; norm_num
  · simp [fromStick, toStick]; norm_num
  · dsimp only
    change (1 - min (toStick 2 ![1/2, 1/4, 1/4] 0) (toStick 2 ![1/4, 1/2, 1/4] 0)) *
        ((1 - min (toStick 2 ![1/2, 1/4, 1/4] 1) (toStick 2 ![1/4, 1/2, 1/4] 1)) * 1) = 3 / 8
    simp only [toStick]
    norm_num

/-- **Concrete instance at `n = 3` agents, `|S| = 4` states, `pr = (1, 2, 3, 4)`, `w = 10`:**
    all hypotheses of `ceh_log_positive_resolution` hold simultaneously. -/
example :
    ∃ f : (Fin 3 → Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ p, (∀ j, InSimplex (p j)) → InSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → InOpenSimplex (f p)) ∧
      (∀ p, (∀ j, InOpenSimplex (p j)) → ∀ i q, InOpenSimplex q →
        ∑ s, p i s * Real.log ((10 / (![1, 2, 3, 4] : Fin 4 → ℝ) s) * f (Function.update p i q) s) ≤
        ∑ s, p i s * Real.log ((10 / (![1, 2, 3, 4] : Fin 4 → ℝ) s) * f p s)) ∧
      (¬ ∃ i, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = p i) ∧
      (¬ ∃ q, ∀ p, (∀ j, InOpenSimplex (p j)) → f p = q) := by
  obtain ⟨f, hS, hO, hLog, _, _, _, _, hND, hNC⟩ :=
    ceh_log_positive_resolution 3 (by norm_num) 3 (by norm_num) ![1, 2, 3, 4]
      (fun s => by fin_cases s <;> norm_num) 10 (by norm_num)
  exact ⟨f, hS, hO, hLog, hND, hNC⟩

end CEHStickBreaking

#print axioms CEHStickBreaking.fromStick_toStick
#print axioms CEHStickBreaking.bernLik_mono_left
#print axioms CEHStickBreaking.bernLik_anti_right
#print axioms CEHStickBreaking.lik_fromStick_succ
#print axioms CEHStickBreaking.stickMinRule_sp_lik
#print axioms CEHStickBreaking.stickMinRule_sp_log
#print axioms CEHStickBreaking.stickMinRule_unanimous
#print axioms CEHStickBreaking.stickMinRule_anonymous
#print axioms CEHStickBreaking.stickMinRule_surjective
#print axioms CEHStickBreaking.stickMinRule_non_dictatorial
#print axioms CEHStickBreaking.stickMinRule_non_constant
#print axioms CEHStickBreaking.ceh_log_positive_resolution

