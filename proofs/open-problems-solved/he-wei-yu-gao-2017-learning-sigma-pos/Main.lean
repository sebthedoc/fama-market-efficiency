import Mathlib

/-!
He, Wei, Yu and Gao, "Optimal Long-Term Contracting with Learning",
Review of Financial Studies 30(6) (2017), p. 2055:

  "although we cannot prove it rigorously, the optimal contract exhibits the 'option-like'
   feature so that σ_t^p > 0 which holds in all of our numerical examples."

`H` is the right side of the HJB equation (37), p. 2024, before the maximum is taken.
`V1` and `V2` are V_p and V_pp. The hypotheses are the description of the optimal contract:
the HJB maximum is finite, V_p(0) = 1/φ (Proposition 2) and p̄ is at or before the first zero
of V_p (V_p(p̄) = 0 itself is not used). Concavity, the sign of the denominator in (38) and condition (42) are NOT assumed.

`sigma_pos`: at every interior p, V_pp < 0, the denominator of (38) is positive, the pair
(β*, σ*) of (38) is the one maximiser of (37), and β* > 0 and σ* > 0.
At p = 0 and p = p̄ formula (38) gives σ* = 0 (`sigma_ends`; the paper's Remark 2).
-/

open Set

noncomputable def H (r a σ φ p v1 v2 β s : ℝ) : ℝ :=
  (β - p) - (β - p) ^ 2 / 2 - a * r * σ ^ 2 / 2 * β ^ 2
    + v1 * ((φ + r) * p + β * (a * r * σ * s - φ)) + v2 * s ^ 2 / 2

noncomputable def Dn (r a σ v1 v2 : ℝ) : ℝ :=
  1 + a * r * σ ^ 2 + a ^ 2 * r ^ 2 * σ ^ 2 * (v1 ^ 2 / v2)

noncomputable def βstar (r a σ φ p v1 v2 : ℝ) : ℝ := (1 + p - φ * v1) / Dn r a σ v1 v2

noncomputable def σstar (r a σ φ p v1 v2 : ℝ) : ℝ :=
  -(a * r * σ) * βstar r a σ φ p v1 v2 * (v1 / v2)

lemma H_decomp (r a σ φ p v1 v2 β s : ℝ) (h2 : v2 ≠ 0) (hD : Dn r a σ v1 v2 ≠ 0) :
    H r a σ φ p v1 v2 β s
      = H r a σ φ p v1 v2 (βstar r a σ φ p v1 v2) (σstar r a σ φ p v1 v2)
        - Dn r a σ v1 v2 / 2 * (β - βstar r a σ φ p v1 v2) ^ 2
        + v2 / 2 * (s + a * r * σ * β * (v1 / v2)) ^ 2 := by
  have hc : Dn r a σ v1 v2 * βstar r a σ φ p v1 v2 = 1 + p - φ * v1 := by
    unfold βstar; field_simp
  unfold σstar H
  generalize βstar r a σ φ p v1 v2 = b at hc ⊢
  unfold Dn at hc ⊢
  field_simp at hc ⊢
  linear_combination (-2 * (β - b)) * hc

theorem sigma_pos (r a σ φ pbar : ℝ) (hr : 0 < r) (ha : 0 < a) (hσ : 0 < σ) (hφ : 0 < φ)
    (V V1 V2 : ℝ → ℝ)
    (hd : ∀ p ∈ Icc 0 pbar, HasDerivWithinAt V1 (V2 p) (Icc 0 pbar) p)
    (hHJB : ∀ p ∈ Ioo 0 pbar,
      IsLUB (range fun x : ℝ × ℝ => H r a σ φ p (V1 p) (V2 p) x.1 x.2) (r * V p))
    (h0 : V1 0 = 1 / φ) (hne : ∀ p ∈ Ico 0 pbar, V1 p ≠ 0) :
    ∀ p ∈ Ioo 0 pbar,
      V2 p < 0 ∧ 0 < Dn r a σ (V1 p) (V2 p)
      ∧ 0 < βstar r a σ φ p (V1 p) (V2 p)
      ∧ 0 < σstar r a σ φ p (V1 p) (V2 p)
      ∧ H r a σ φ p (V1 p) (V2 p) (βstar r a σ φ p (V1 p) (V2 p))
          (σstar r a σ φ p (V1 p) (V2 p)) = r * V p
      ∧ ∀ β s : ℝ, H r a σ φ p (V1 p) (V2 p) β s = r * V p →
          β = βstar r a σ φ p (V1 p) (V2 p) ∧ s = σstar r a σ φ p (V1 p) (V2 p) := by
  have hcont : ContinuousOn V1 (Icc 0 pbar) := fun p hp => (hd p hp).continuousWithinAt
  have hpos : ∀ p ∈ Ico 0 pbar, 0 < V1 p := by
    intro p hp
    by_contra hcon
    have hlt : V1 p < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne p hp)
    have hsub : Icc 0 p ⊆ Icc 0 pbar := Icc_subset_Icc le_rfl hp.2.le
    have h00 : 0 < V1 0 := by rw [h0]; positivity
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hp.1 (hcont.mono hsub)
      (show (0:ℝ) ∈ Icc (V1 p) (V1 0) from ⟨hlt.le, h00.le⟩)
    exact hne z ⟨hz.1, lt_of_le_of_lt hz.2 hp.2⟩ hz0
  have hbdd : ∀ p ∈ Ioo 0 pbar, ∀ β s : ℝ, H r a σ φ p (V1 p) (V2 p) β s ≤ r * V p :=
    fun p hp β s => (hHJB p hp).1 ⟨(β, s), rfl⟩
  have hconc : ∀ p ∈ Ioo 0 pbar, V2 p < 0 := by
    intro p hp
    by_contra hcon
    have h2 : 0 ≤ V2 p := not_lt.1 hcon
    have hv : 0 < V1 p := hpos p ⟨hp.1.le, hp.2⟩
    have hk : 0 < V1 p * (a * r * σ) := by positivity
    set C := H r a σ φ p (V1 p) (V2 p) 1 0 with hC
    set s := (|r * V p - C| + 1) / (V1 p * (a * r * σ)) with hs
    have hs0 : 0 ≤ s := by positivity
    have hks : V1 p * (a * r * σ) * s = |r * V p - C| + 1 := by
      rw [hs]; field_simp
    have e : H r a σ φ p (V1 p) (V2 p) 1 s
        = C + V1 p * (a * r * σ) * s + V2 p * s ^ 2 / 2 := by
      rw [hC]; unfold H; ring
    have := hbdd p hp 1 s
    have h3 : 0 ≤ V2 p * s ^ 2 / 2 := by positivity
    have h4 := le_abs_self (r * V p - C)
    linarith
  have hanti : StrictAntiOn V1 (Icc 0 pbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx' := (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hx'.deriv]; exact hconc x hx
  intro p hp
  have h2 : V2 p < 0 := hconc p hp
  have hv : 0 < V1 p := hpos p ⟨hp.1.le, hp.2⟩
  have hpbar : 0 < pbar := lt_trans hp.1 hp.2
  have hlt : V1 p < 1 / φ := by
    have := hanti (left_mem_Icc.2 hpbar.le) (Ioo_subset_Icc_self hp) hp.1
    rwa [h0] at this
  have hc : 0 < 1 + p - φ * V1 p := by
    have : φ * V1 p < 1 := by
      have := mul_lt_mul_of_pos_left hlt hφ
      rwa [mul_one_div, div_self hφ.ne'] at this
    linarith [hp.1]
  have hD : 0 < Dn r a σ (V1 p) (V2 p) := by
    by_contra hcon
    have hD0 : Dn r a σ (V1 p) (V2 p) ≤ 0 := not_lt.1 hcon
    set C := H r a σ φ p (V1 p) (V2 p) 0 0 with hC
    set t := (|r * V p - C| + 1) / (1 + p - φ * V1 p) with ht
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hc.le
    have hct : (1 + p - φ * V1 p) * t = |r * V p - C| + 1 := by
      rw [ht]; field_simp
    have h2' := h2.ne
    have e : H r a σ φ p (V1 p) (V2 p) t (-(a * r * σ) * t * (V1 p / V2 p))
        = C + (1 + p - φ * V1 p) * t - Dn r a σ (V1 p) (V2 p) * t ^ 2 / 2 := by
      rw [hC]; unfold H Dn; field_simp; ring
    have := hbdd p hp t (-(a * r * σ) * t * (V1 p / V2 p))
    have h3 : Dn r a σ (V1 p) (V2 p) * t ^ 2 / 2 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hD0 (sq_nonneg t)
      linarith
    have h4 := le_abs_self (r * V p - C)
    linarith
  have hβ : 0 < βstar r a σ φ p (V1 p) (V2 p) := div_pos hc hD
  have hs : 0 < σstar r a σ φ p (V1 p) (V2 p) := by
    have hq : V1 p / V2 p < 0 := div_neg_of_pos_of_neg hv h2
    unfold σstar
    have : 0 < a * r * σ * βstar r a σ φ p (V1 p) (V2 p) := by positivity
    nlinarith [mul_neg_of_pos_of_neg this hq]
  have hdec := fun β s => H_decomp r a σ φ p (V1 p) (V2 p) β s h2.ne hD.ne'
  have hle : ∀ β s, H r a σ φ p (V1 p) (V2 p) β s
      ≤ H r a σ φ p (V1 p) (V2 p) (βstar r a σ φ p (V1 p) (V2 p))
          (σstar r a σ φ p (V1 p) (V2 p)) := by
    intro β s
    rw [hdec β s]
    have h3 := mul_nonneg hD.le (sq_nonneg (β - βstar r a σ φ p (V1 p) (V2 p)))
    have h4 := mul_nonpos_of_nonpos_of_nonneg h2.le
      (sq_nonneg (s + a * r * σ * β * (V1 p / V2 p)))
    linarith
  have hmax : H r a σ φ p (V1 p) (V2 p) (βstar r a σ φ p (V1 p) (V2 p))
      (σstar r a σ φ p (V1 p) (V2 p)) = r * V p := by
    apply le_antisymm (hbdd p hp _ _)
    apply (hHJB p hp).2
    rintro y ⟨x, rfl⟩
    exact hle x.1 x.2
  refine ⟨h2, hD, hβ, hs, hmax, ?_⟩
  intro β s he
  have h5 := hdec β s
  rw [he, hmax] at h5
  have h3 := mul_nonneg hD.le (sq_nonneg (β - βstar r a σ φ p (V1 p) (V2 p)))
  have h4 := mul_nonpos_of_nonpos_of_nonneg h2.le
    (sq_nonneg (s + a * r * σ * β * (V1 p / V2 p)))
  have e1 : (β - βstar r a σ φ p (V1 p) (V2 p)) ^ 2 = 0 := by
    have : Dn r a σ (V1 p) (V2 p) * (β - βstar r a σ φ p (V1 p) (V2 p)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD.ne'
    · exact h
  have hb : β = βstar r a σ φ p (V1 p) (V2 p) :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1)
  have e2 : (s + a * r * σ * β * (V1 p / V2 p)) ^ 2 = 0 := by
    have : V2 p * (s + a * r * σ * β * (V1 p / V2 p)) ^ 2 = 0 := by
      rw [e1] at h5 h3; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2.ne
    · exact h
  refine ⟨hb, ?_⟩
  have := pow_eq_zero_iff two_ne_zero |>.1 e2
  rw [hb] at this
  unfold σstar; linear_combination this

theorem sigma_ends (r a σ φ p v1 v2 : ℝ) (hφ : φ ≠ 0) :
    σstar r a σ φ 0 (1 / φ) v2 = 0 ∧ σstar r a σ φ p 0 v2 = 0 := by
  constructor
  · simp [σstar, βstar, hφ]
  · simp [σstar]

#print axioms sigma_pos
#print axioms sigma_ends
