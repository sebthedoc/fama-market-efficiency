import MV.T2Red2
import MV.T2Range

/-!
Medrano and Vives (2001), market orders, two rounds: for which parameters a linear equilibrium
exists, and that there is never more than one. Paper proof: `T2.md`.
-/

open Set

namespace MVT2

/-- The value of `γ` that belongs to a point where `c = 1`: `H/(1+H)`. -/
noncomputable def gammaAt (N e x : ℝ) : ℝ := HH N e x/(1+HH N e x)

section points
variable {N e : ℝ}

lemma pt_iff {γ x : ℝ} (hγ1 : γ < 1) :
    Pt N e γ x ↔ 0 < x ∧ x < 1 ∧ 0 < 1+cc N e x-2*x ∧ cc N e x < 1 ∧ GG N e x = γ/(1-γ) := by
  have hg : 0 < 1-γ := by linarith
  unfold Pt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    unfold GG; rw [div_eq_div_iff h3.ne' hg.ne']; linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    unfold GG at h5; rw [div_eq_div_iff h3.ne' hg.ne'] at h5; linarith

lemma gammaAt_mem (hN : 0 ≤ N) (he : 0 < e) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < gammaAt N e x ∧ gammaAt N e x < 1 := by
  have h := HH_pos hN he hx0 hx1
  unfold gammaAt
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

lemma lt_gammaAt (hN : 0 ≤ N) (he : 0 < e) {x γ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hγ1 : γ < 1) :
    γ < gammaAt N e x ↔ γ/(1-γ) < HH N e x := by
  have h := HH_pos hN he hx0 hx1
  have hg : 0 < 1-γ := by linarith
  unfold gammaAt
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ hg]
  constructor <;> intro h <;> linarith

lemma gammaAt_lt (hN : 0 ≤ N) (he : 0 < e) {x γ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hγ1 : γ < 1) :
    gammaAt N e x < γ ↔ HH N e x < γ/(1-γ) := by
  have h := HH_pos hN he hx0 hx1
  have hg : 0 < 1-γ := by linarith
  unfold gammaAt
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- `G` rises strictly between two points if `c ≤ 1` between them; the domain at the right end
is enough. -/
lemma GG_lt' (hN : 0 ≤ N) (he : 0 < e) {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1)
    (hy : 0 < 1+cc N e y-2*y) (hc : ∀ t ∈ Icc x y, cc N e t ≤ 1) : GG N e x < GG N e y :=
  GG_lt hN he hx0 hxy hy1
    (fun _ ht => dom_left hN he (hx0.trans_le ht.1) ht.2 hy) hc

/-- Below and at the threshold `c ≤ 1` everywhere, with equality only at `x = 1/(2+e)`. -/
lemma square_id (x : ℝ) : (1+e*x)^2 - 4*(1+e)*(x*(1-x)) = (1-(2+e)*x)^2 := by ring

lemma cc_le_one (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 ≤ 4*(1+e)) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : cc N e x ≤ 1 := by
  by_contra h
  have h1 : ¬ (cc N e x < 1 ∨ cc N e x = 1) := by
    rintro (h' | h') <;> linarith
  rw [cc_lt_one hN he hx0 hx1, cc_eq_one hN he hx0 hx1, ← le_iff_lt_or_eq] at h1
  have h2 := square_id (e := e) x
  have h3 : 0 ≤ x*(1-x) := mul_nonneg hx0.le (by linarith)
  have h4 := mul_le_mul_of_nonneg_right hD h3
  exact h1 (by nlinarith [sq_nonneg (1-(2+e)*x)])

/-- The facts about the two roots for `N² > 4(1+e)`. -/
lemma root_facts (hN : 0 < N) (he : 0 < e) (hD : 4*(1+e) < N^2) :
    0 < xLow N e ∧ xLow N e < xHigh N e ∧ xHigh N e < 1 ∧
    cc N e (xLow N e) = 1 ∧ cc N e (xHigh N e) = 1 ∧
    HH N e (xLow N e) < HH N e (xHigh N e) := by
  have hD' : 0 < N^2-4*(1+e) := by linarith
  obtain ⟨h1, h2, h3⟩ := roots_order hN he hD'
  have f1 := roots_factor hN hD'.le (xLow N e)
  have f2 := roots_factor hN hD'.le (xHigh N e)
  rw [sub_self, zero_mul, mul_zero] at f1
  rw [sub_self, mul_zero, mul_zero] at f2
  have c1 := (cc_eq_one hN.le he h1 (h2.trans h3)).mpr (by linarith)
  have c2 := (cc_eq_one hN.le he (h1.trans h2) h3).mpr (by linarith)
  refine ⟨h1, h2, h3, c1, c2, ?_⟩
  obtain ⟨a1, a2, -⟩ := zz_spec hN.le he (h2.trans h3)
  obtain ⟨b1, b2, -⟩ := zz_spec hN.le he h3
  have hg := gap_lt hN he h1 h2 h3 a1 a2 b1 b2 (by linarith) (by linarith)
    (zz_sq hN.le he (h2.trans h3)) (zz_sq hN.le he h3)
  unfold HH
  refine Real.sqrt_lt_sqrt ?_ hg
  have : 0 < 1 - zz N e (xLow N e) := by linarith
  have : 0 < zz N e (xLow N e) := by linarith
  positivity

/-- Where `c < 1` lies: outside the two roots. -/
lemma outside (hN : 0 < N) (he : 0 < e) (hD : 4*(1+e) < N^2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    cc N e x < 1 ↔ x < xLow N e ∨ xHigh N e < x := by
  have hD' : 0 < N^2-4*(1+e) := by linarith
  obtain ⟨h1, h2, h3⟩ := roots_order hN he hD'
  have f := roots_factor hN hD'.le x
  have hp : 0 < N^2+e^2 := by positivity
  rw [cc_lt_one hN.le he hx0 hx1, ← sub_pos, f, mul_pos_iff_of_pos_left hp]
  constructor
  · intro h
    by_contra hh
    push Not at hh
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1) (sub_nonpos.mpr hh.2)
    linarith
  · rintro (h | h)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)

/-- To the left of `x_a` the values of `G` are below `H(x_a)`, to the right of `x_b` above
`H(x_b)`. -/
lemma GG_left (hN : 0 < N) (he : 0 < e) (hD : 4*(1+e) < N^2) {x : ℝ} (hx0 : 0 < x)
    (hx : x < xLow N e) : GG N e x < HH N e (xLow N e) := by
  obtain ⟨h1, h2, h3, c1, c2, -⟩ := root_facts hN he hD
  have a1 := h2.trans h3
  rw [← GG_at_one a1 c1]
  refine GG_lt' hN.le he hx0 hx a1 (by rw [c1]; linarith) fun t ht => ?_
  rcases ht.2.eq_or_lt with h | h
  · rw [h, c1]
  · exact ((outside hN he hD (hx0.trans_le ht.1) (h.trans a1)).mpr (Or.inl h)).le

lemma GG_right (hN : 0 < N) (he : 0 < e) (hD : 4*(1+e) < N^2) {x : ℝ} (hx1 : x < 1)
    (hx : xHigh N e < x) (hd : 0 < 1+cc N e x-2*x) : HH N e (xHigh N e) < GG N e x := by
  obtain ⟨h1, h2, h3, c1, c2, -⟩ := root_facts hN he hD
  have b0 := h1.trans h2
  rw [← GG_at_one h3 c2]
  refine GG_lt' hN.le he b0 hx hx1 hd fun t ht => ?_
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, c2]
  · exact ((outside hN he hD (b0.trans h) (ht.2.trans_lt hx1)).mpr (Or.inr h)).le

/-- At two different points of the domain with `c < 1` the values of `G` differ. -/
lemma GG_lt_of_lt (hN : 0 ≤ N) (he : 0 < e) {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1)
    (hy : 0 < 1+cc N e y-2*y) (cx : cc N e x < 1) (cy : cc N e y < 1) :
    GG N e x < GG N e y := by
  rcases le_or_gt (N^2) (4*(1+e)) with hD | hD
  · exact GG_lt' hN he hx0 hxy hy1 hy fun t ht =>
      cc_le_one hN he hD (hx0.trans_le ht.1) (ht.2.trans_lt hy1)
  · have hN' : 0 < N := lt_of_le_of_ne hN (by rintro rfl; nlinarith)
    obtain ⟨h1, h2, h3, c1, c2, hH⟩ := root_facts hN' he hD
    have y0 := hx0.trans hxy
    have x1 := hxy.trans hy1
    rcases (outside hN' he hD hx0 x1).mp cx with a | a <;>
      rcases (outside hN' he hD y0 hy1).mp cy with b | b
    · exact GG_lt' hN he hx0 hxy hy1 hy fun t ht =>
        ((outside hN' he hD (hx0.trans_le ht.1) (ht.2.trans_lt hy1)).mpr
          (Or.inl (ht.2.trans_lt b))).le
    · exact ((GG_left hN' he hD hx0 a).trans hH).trans (GG_right hN' he hD hy1 b hy)
    · linarith
    · exact GG_lt' hN he hx0 hxy hy1 hy fun t ht =>
        ((outside hN' he hD (hx0.trans_le ht.1) (ht.2.trans_lt hy1)).mpr
          (Or.inr (a.trans_le ht.1))).le

lemma pt_unique (hN : 0 ≤ N) (he : 0 < e) {γ : ℝ} (hγ1 : γ < 1) (x y : ℝ)
    (hx : Pt N e γ x) (hy : Pt N e γ y) : x = y := by
  obtain ⟨x0, x1, xd, xc, xG⟩ := (pt_iff hγ1).mp hx
  obtain ⟨y0, y1, yd, yc, yG⟩ := (pt_iff hγ1).mp hy
  rcases lt_trichotomy x y with h | h | h
  · have := GG_lt_of_lt hN he x0 h y1 yd xc yc; linarith
  · exact h
  · have := GG_lt_of_lt hN he y0 h x1 xd yc xc; linarith

lemma pt_below (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 < 4*(1+e)) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ < 1) : ∃ x, Pt N e γ x := by
  have hg : 0 < 1-γ := by linarith
  obtain ⟨x, h1, h2, h3, h4⟩ := exists_any hN he (div_pos hγ hg)
  refine ⟨x, (pt_iff hγ1).mpr ⟨h1, h2, h3, ?_, h4⟩⟩
  rw [cc_lt_one hN he h1 h2]
  have h5 : 0 < x*(1-x) := mul_pos h1 (by linarith)
  have h6 := mul_lt_mul_of_pos_right hD h5
  nlinarith [square_id (e := e) x, sq_nonneg (1-(2+e)*x)]

lemma pt_equal (hN : 0 ≤ N) (he : 0 < e) (hD : N^2 = 4*(1+e)) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ < 1) : (∃ x, Pt N e γ x) ↔ γ ≠ gammaAt N e (1/(2+e)) := by
  have hg : 0 < 1-γ := by linarith
  have s0 : 0 < 1/(2+e) := by positivity
  have s1 : 1/(2+e) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have key : ∀ x, 0 < x → x < 1 → (cc N e x = 1 ↔ x = 1/(2+e)) := by
    intro x h1 h2
    rw [cc_eq_one hN he h1 h2, hD, ← sub_eq_zero, ← neg_eq_zero, neg_sub, square_id,
      sq_eq_zero_iff, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have cs := (key _ s0 s1).mpr rfl
  have hiff : γ = gammaAt N e (1/(2+e)) ↔ γ/(1-γ) = HH N e (1/(2+e)) := by
    have a := lt_gammaAt hN he s0 s1 hγ1
    have b := gammaAt_lt hN he s0 s1 hγ1
    constructor <;> intro h <;> apply le_antisymm <;> by_contra hh <;> rw [not_le] at hh
    · exact absurd (b.mpr hh) (by linarith)
    · exact absurd (a.mpr hh) (by linarith)
    · exact absurd (b.mp hh) (by linarith)
    · exact absurd (a.mp hh) (by linarith)
  constructor
  · rintro ⟨x, hx⟩ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (pt_iff hγ1).mp hx
    rw [hiff.mp h, ← GG_at_one s1 cs] at h5
    have hle : ∀ t, 0 < t → t < 1 → cc N e t ≤ 1 := fun t => cc_le_one hN he hD.le
    rcases lt_trichotomy x (1/(2+e)) with a | a | a
    · have := GG_lt' hN he h1 a s1 (by rw [cs]; linarith)
        fun t ht => hle t (h1.trans_le ht.1) (ht.2.trans_lt s1)
      linarith
    · rw [a, cs] at h4; linarith
    · have := GG_lt' hN he s0 a h2 h3 fun t ht => hle t (s0.trans_le ht.1) (ht.2.trans_lt h2)
      linarith
  · intro h
    obtain ⟨x, h1, h2, h3, h4⟩ := exists_any hN he (div_pos hγ hg)
    refine ⟨x, (pt_iff hγ1).mpr ⟨h1, h2, h3, lt_of_le_of_ne (cc_le_one hN he hD.le h1 h2) ?_, h4⟩⟩
    intro hc
    have hx := (key x h1 h2).mp hc
    rw [GG_at_one h2 hc, hx] at h4
    exact h (hiff.mpr h4.symm)

lemma pt_above (hN : 0 < N) (he : 0 < e) (hD : 4*(1+e) < N^2) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    (∃ x, Pt N e γ x) ↔ γ < gammaAt N e (xLow N e) ∨ gammaAt N e (xHigh N e) < γ := by
  have hg : 0 < 1-γ := by linarith
  obtain ⟨h1, h2, h3, c1, c2, hH⟩ := root_facts hN he hD
  have b0 := h1.trans h2
  have a1 := h2.trans h3
  rw [lt_gammaAt hN.le he h1 a1 hγ1, gammaAt_lt hN.le he b0 h3 hγ1]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x0, x1, xd, xc, xG⟩ := (pt_iff hγ1).mp hx
    rw [← xG]
    rcases (outside hN he hD x0 x1).mp xc with a | a
    · exact Or.inl (GG_left hN he hD x0 a)
    · exact Or.inr (GG_right hN he hD x1 a xd)
  · rintro (h | h)
    · obtain ⟨x, x0, xa, xd, xG⟩ := exists_left hN.le he (div_pos hγ hg) h1 a1 c1 h
      have x1 := xa.trans a1
      exact ⟨x, (pt_iff hγ1).mpr ⟨x0, x1, xd, (outside hN he hD x0 x1).mpr (Or.inl xa), xG⟩⟩
    · obtain ⟨x, xb, x1, xd, xG⟩ := exists_right hN.le he b0 h3 c2 h
      have x0 := b0.trans xb
      exact ⟨x, (pt_iff hγ1).mpr ⟨x0, x1, xd, (outside hN he hD x0 x1).mpr (Or.inr xb), xG⟩⟩

end points

/-- **Two rounds, market orders.** With `e = τε/τθ` and `N = (1-μ)(τε/ρ)√(τu/τθ)`:

(a) for all parameters there is at most one linear equilibrium;
(b) if `N < 2√(1+e)`, there is one for every `γ` in `(0,1)`;
(c) if `N = 2√(1+e)`, there is one for every `γ` in `(0,1)` except the single value
    `gammaAt N e (1/(2+e))`, which lies in `(0,1)`;
(d) if `N > 2√(1+e)`, there is none exactly for `γ` in the closed interval from
    `gammaAt N e (xLow N e)` to `gammaAt N e (xHigh N e)`, whose ends satisfy `0 < · < · < 1`. -/
theorem two_rounds {τθ τu τε ρ μ N e : ℝ} (hθ : 0 < τθ) (hu : 0 < τu) (hε : 0 < τε) (hρ : 0 < ρ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (he : e = τε/τθ) (hN : N = (1-μ)*(τε/ρ)*√(τu/τθ)) :
    (∀ γ, ∀ E F : LinearEquilibrium 2 τθ τu τε ρ μ γ, E.Same F) ∧
    (N < 2*√(1+e) → ∀ γ, 0 < γ → γ < 1 → Nonempty (LinearEquilibrium 2 τθ τu τε ρ μ γ)) ∧
    (N = 2*√(1+e) →
      (0 < gammaAt N e (1/(2+e)) ∧ gammaAt N e (1/(2+e)) < 1) ∧
      ∀ γ, 0 < γ → γ < 1 →
        (Nonempty (LinearEquilibrium 2 τθ τu τε ρ μ γ) ↔ γ ≠ gammaAt N e (1/(2+e)))) ∧
    (2*√(1+e) < N →
      (0 < gammaAt N e (xLow N e) ∧ gammaAt N e (xLow N e) < gammaAt N e (xHigh N e) ∧
        gammaAt N e (xHigh N e) < 1) ∧
      ∀ γ, 0 < γ → γ < 1 →
        (Nonempty (LinearEquilibrium 2 τθ τu τε ρ μ γ) ↔
          γ ∉ Icc (gammaAt N e (xLow N e)) (gammaAt N e (xHigh N e)))) := by
  have he0 : 0 < e := by rw [he]; positivity
  have hN0 : 0 ≤ N := by rw [hN]; exact nOf_nonneg hε hρ hμ1
  have eN : nOf τθ τu τε ρ μ = N := hN.symm
  have ee : eOf τθ τε = e := he.symm
  have hiff : ∀ γ, 0 < γ → γ < 1 →
      (Nonempty (LinearEquilibrium 2 τθ τu τε ρ μ γ) ↔ ∃ x, Pt N e γ x) := by
    intro γ h0 h1
    constructor
    · rintro ⟨E⟩
      obtain ⟨x, hx, -⟩ := E.reduce
      rw [eN, ee] at hx; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      rw [← eN, ← ee] at hx
      exact equilibrium_of_pt hθ hu hε hρ hμ hμ1 h0 h1 hx
  have hS := Real.sq_sqrt (by positivity : 0 ≤ 1+e)
  have hS0 : 0 < √(1+e) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ E F
    refine same_of_pt ?_ E F
    rw [eN, ee]
    exact pt_unique hN0 he0 E.hγ_lt
  · intro h γ h0 h1
    exact (hiff γ h0 h1).mpr (pt_below hN0 he0 (by nlinarith) h0 h1)
  · intro h
    refine ⟨gammaAt_mem hN0 he0 (by positivity) (by rw [div_lt_one (by positivity)]; linarith), ?_⟩
    intro γ h0 h1
    rw [hiff γ h0 h1]
    exact pt_equal hN0 he0 (by rw [h, mul_pow, hS]; ring) h0 h1
  · intro h
    have hN1 : 0 < N := by linarith
    have hD : 4*(1+e) < N^2 := by nlinarith
    obtain ⟨h1, h2, h3, c1, c2, hH⟩ := root_facts hN1 he0 hD
    have ga := gammaAt_mem hN0 he0 h1 (h2.trans h3)
    have gb := gammaAt_mem hN0 he0 (h1.trans h2) h3
    refine ⟨⟨ga.1, ?_, gb.2⟩, ?_⟩
    · rw [lt_gammaAt hN0 he0 (h1.trans h2) h3 ga.2]
      have hp := HH_pos hN0 he0 h1 (h2.trans h3)
      have : gammaAt N e (xLow N e)/(1-gammaAt N e (xLow N e)) = HH N e (xLow N e) := by
        unfold gammaAt; field_simp; ring
      rw [this]; exact hH
    · intro γ h0 h1'
      rw [hiff γ h0 h1', pt_above hN1 he0 hD h0 h1', mem_Icc, not_and_or, not_le, not_le]

end MVT2

#print axioms MVT2.two_rounds
