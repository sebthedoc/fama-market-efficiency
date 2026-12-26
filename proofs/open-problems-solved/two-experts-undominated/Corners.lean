import Main

/-!
# The corners `HH` and `LL` and the lower and left edges in closed form

Second file to `Main.lean` (same folder), whose definitions and theorems it uses.
Check: compile `Main.lean` to `Main.olean`, put its directory on `LEAN_PATH`, then run Lean
on this file.

* `HH_undom_iff`: the corner `HH` is strictly undominated exactly under linear thresholds.
* `LL_undom_iff`: the same for the corner `LL`.
* `proposition6`: Proposition 6 of Cheng and Börgers (printed p. 20) as a corollary.
* `undom_top_or_right`: if `(α_g - β_g) (α_b - β_b) ≤ 0`, every strictly undominated point
  has `d_g` or `d_b` at its upper end.

All four are stated for the printed order (all finite decision problems).
-/

namespace TwoExpertsUndominated

/-! ## Two lower bounds for `V` -/

lemma V_ge_M0 {P : Params} {x : Pt} (hx : Feasible P x) {t : ℝ} (ht : 0 ≤ t) :
    1 + t * (2 * M0 P x - 1) ≤ V P x t := by
  have key : ∀ p q : ℝ, 0 ≤ q → p - t * q + 2 * t * (if p = 0 then q else 0) ≤ |p - t * q| := by
    intro p q hq
    split_ifs with h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg ht hq)]; linarith
    · linarith [le_abs_self (p - t * q)]
  have h1 := key (p1 P x) (q1 P x) (q1_nonneg hx)
  have h2 := key (p2 P x) (q2 P x) (q2_nonneg hx)
  have h3 := key (p3 P x) (q3 P x) (q3_nonneg hx)
  have h4 := key (p4 P x) (q4 P x) (q4_nonneg hx)
  have hp : p1 P x + p2 P x + p3 P x + p4 P x = 1 := by unfold p1 p2 p3 p4; ring
  have hq : t * (q1 P x + q2 P x + q3 P x + q4 P x) = t := by unfold q1 q2 q3 q4; ring
  unfold V M0
  linarith

lemma V_ge_M1 {P : Params} {x : Pt} (hx : Feasible P x) (t : ℝ) :
    t + 2 * M1 P x - 1 ≤ V P x t := by
  have key : ∀ p q : ℝ, 0 ≤ p → t * q - p + 2 * (if q = 0 then p else 0) ≤ |p - t * q| := by
    intro p q hp
    split_ifs with h
    · rw [h, mul_zero, sub_zero, abs_of_nonneg hp]; linarith
    · linarith [neg_abs_le (p - t * q)]
  have h1 := key (p1 P x) (q1 P x) (p1_nonneg hx)
  have h2 := key (p2 P x) (q2 P x) (p2_nonneg hx)
  have h3 := key (p3 P x) (q3 P x) (p3_nonneg hx)
  have h4 := key (p4 P x) (q4 P x) (p4_nonneg hx)
  have hp : p1 P x + p2 P x + p3 P x + p4 P x = 1 := by unfold p1 p2 p3 p4; ring
  have hq : t * (q1 P x + q2 P x + q3 P x + q4 P x) = t := by unfold q1 q2 q3 q4; ring
  unfold V M1
  linarith

/-! ## The corner `HH` -/

lemma LL_boundary (P : Params) : Boundary P (LL P) :=
  ⟨LL_feasible P, fun h => lt_irrefl _ h.1⟩

lemma HH_boundary (P : Params) : Boundary P (HH P) :=
  ⟨HH_feasible P, fun h => lt_irrefl _ h.2.1⟩

lemma M1_HH {P : Params} (hg : 1 < P.ag + P.bg) (hb : 1 < P.ab + P.bb) :
    M1 P (HH P) = P.ag + P.bg - 1 := by
  have e1 : dgHi P = 1 - P.bg := min_eq_right (by linarith)
  have e2 : dbHi P = 1 - P.bb := min_eq_right (by linarith)
  have h2 : ¬ (P.bb - P.ab + (1 - P.bb) = 0) := by linarith [P.ab_lt]
  have h3 : ¬ (1 - P.bb = 0) := by linarith [P.bb_lt]
  have h4 : ¬ (P.ab - (1 - P.bb) = 0) := by linarith
  simp only [M1, HH, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, h2, h3, h4, sub_self, ite_true,
    ite_false]
  ring

/-- For state sums above one, `HL` dominates `HH` as soon as `M1` allows it. -/
lemma HL_HH_iff {P : Params} (hg : 1 < P.ag + P.bg) (hb : 1 < P.ab + P.bb) :
    StrictDom P (HL P) (HH P) ↔ M1 P (HH P) ≤ M1 P (HL P) := by
  constructor
  · exact fun h => M1_le_of_weakDom (HL_feasible P) (HH_feasible P) h.1
  · intro hM
    refine strictDom_of_M0_lt (HL_feasible P) (HH_feasible P)
      (weakDom_of_pos (HL_feasible P) (HH_feasible P) fun t ht => ?_)
      (M0_right_strictAnti rfl rfl (dbLo_lt_dbHi P))
    by_contra hbad
    push Not at hbad
    have hv := hbad
    rw [V_eq_f4 P (HL P) t, V_eq_f4 P (HH P) t] at hbad
    have h3 := three_gt_of_f4_lt_right (z_le_HL (HH_feasible P) ht.le) hbad
    have e1 : dgHi P = 1 - P.bg := min_eq_right (by linarith)
    have e2 : dbHi P = 1 - P.bb := min_eq_right (by linarith)
    have hv := (V_ge_M1 (HL_feasible P) t).trans_lt hv
    rw [M1_HH hg hb] at hM
    have hc4 : c4 P t < zVal (HH P) t := by
      unfold c4 zVal HH; rw [e1, e2]; nlinarith
    have h23 : zVal (HH P) t < c2 P t ∧ zVal (HH P) t < c3 P t := by
      rcases h3 with ⟨_, h, h'⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact ⟨h, h'⟩
      all_goals exact absurd h (not_lt.mpr hc4.le)
    obtain ⟨h2, h3'⟩ := h23
    unfold c2 zVal HH at h2; unfold c3 zVal HH at h3'; unfold c4 zVal HH at hc4
    unfold V p1 p2 p3 p4 q1 q2 q3 q4 HH at hv
    simp only [e1, e2] at h2 h3' hc4 hv
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)] at hv
    linarith

/-- The thresholds under which `HL` does not dominate `HH`. -/
def HHCond (P : Params) : Prop :=
  (P.bb < P.ab → 2 < P.ag + 2 * P.bg) ∧ (P.ab < P.bb → 2 < 2 * P.ag + P.bg) ∧
  (P.ab = P.bb → 3 < 2 * (P.ag + P.bg))

lemma HHCond_sum {P : Params} (h : HHCond P) : 1 < P.ag + P.bg := by
  rcases lt_trichotomy P.ab P.bb with hb | hb | hb
  · linarith [h.2.1 hb, P.ag_lt]
  · linarith [h.2.2 hb]
  · linarith [h.1 hb, P.bg_lt]

lemma not_HL_HH_iff {P : Params} (hg : 1 < P.ag + P.bg) (hb : 1 < P.ab + P.bb) :
    ¬ StrictDom P (HL P) (HH P) ↔ HHCond P := by
  rw [HL_HH_iff hg hb, M1_HH hg hb, not_le]
  have e1 : dgHi P = 1 - P.bg := min_eq_right (by linarith)
  unfold HHCond
  have hq1 : ¬ (1 - P.bb = 0) := by linarith [P.bb_lt]
  have hq1' : ¬ (1 - P.ab = 0) := by linarith [P.ab_lt]
  have hq4 : ¬ (P.ab = 0) := P.ab_pos.ne'
  have hq4' : ¬ (P.bb = 0) := P.bb_pos.ne'
  rcases lt_trichotomy P.ab P.bb with h | h | h
  · have e2 : dbLo P = 0 := max_eq_left (by linarith)
    have hq2 : ¬ (P.bb - P.ab = 0) := by linarith
    have hM : M1 P (HL P) = 1 - P.ag := by
      simp only [M1, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, sub_zero, add_zero, hq1, hq2,
        hq4, ite_true, ite_false]
      ring
    rw [hM]
    refine ⟨fun k => ⟨fun h' => absurd h h'.not_gt, fun _ => by linarith,
      fun h' => absurd h' h.ne⟩, fun k => by linarith [k.2.1 h]⟩
  · have e2 : dbLo P = 0 := max_eq_left (by linarith)
    have hq2 : P.bb - P.ab = 0 := by linarith
    have hM : M1 P (HL P) = 2 - P.ag - P.bg := by
      simp only [M1, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, sub_zero, add_zero, hq1, hq2,
        hq4, ite_true, ite_false]
      ring
    rw [hM]
    refine ⟨fun k => ⟨fun h' => absurd h h'.ne', fun h' => absurd h h'.ne,
      fun _ => by linarith⟩, fun k => by linarith [k.2.2 h]⟩
  · have e2 : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
    have hq3 : ¬ (P.ab - P.bb = 0) := by linarith
    have a1 : 1 - P.bb - (P.ab - P.bb) = 1 - P.ab := by ring
    have a2 : P.bb - P.ab + (P.ab - P.bb) = 0 := by ring
    have a4 : P.ab - (P.ab - P.bb) = P.bb := by ring
    have hM : M1 P (HL P) = 1 - P.bg := by
      simp only [M1, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, a1, a2, a4, hq1', hq3,
        hq4', ite_true, ite_false]
      ring
    rw [hM]
    refine ⟨fun k => ⟨fun _ => by linarith, fun h' => absurd h h'.not_gt,
      fun h' => absurd h' h.ne'⟩, fun k => by linarith [k.1 h]⟩

lemma LH_HH_swap (P : Params) :
    StrictDom P (LH P) (HH P) ↔ StrictDom (swapStates P) (HL (swapStates P)) (HH (swapStates P)) :=
  (swapStates_strictDom (LH_feasible P) (HH_feasible P)).symm

/-- **The corner `HH`.** For all admissible accuracies, `HH` is strictly undominated in the
printed order if and only if two linear thresholds hold, one for the accuracies in each
state; which form a threshold takes depends on the order of the accuracies in the other
state. -/
theorem HH_undom_iff (P : Params) :
    StrictlyUndomDecision P (HH P) ↔
      ((P.bb < P.ab → 2 < P.ag + 2 * P.bg) ∧ (P.ab < P.bb → 2 < 2 * P.ag + P.bg) ∧
        (P.ab = P.bb → 3 < 2 * (P.ag + P.bg))) ∧
      ((P.bg < P.ag → 2 < P.ab + 2 * P.bb) ∧ (P.ag < P.bg → 2 < 2 * P.ab + P.bb) ∧
        (P.ag = P.bg → 3 < 2 * (P.ab + P.bb))) := by
  show _ ↔ HHCond P ∧ HHCond (swapStates P)
  rw [← strictlyUndom_iff_decision, main_theorem]
  constructor
  · rintro ⟨_, h1, h2⟩
    have hg : 1 < P.ag + P.bg := by
      by_contra h; exact h1 (lemma3_HL_HH (not_lt.mp h))
    have hb : 1 < P.ab + P.bb := by
      by_contra h; exact h2 (lemma3_LH_HH (not_lt.mp h))
    rw [LH_HH_swap] at h2
    exact ⟨(not_HL_HH_iff hg hb).mp h1, (not_HL_HH_iff (P := swapStates P) hb hg).mp h2⟩
  · rintro ⟨h1, h2⟩
    have hg := HHCond_sum h1
    have hb : 1 < P.ab + P.bb := HHCond_sum h2
    refine ⟨HH_boundary P, (not_HL_HH_iff hg hb).mpr h1, ?_⟩
    rw [LH_HH_swap]
    exact (not_HL_HH_iff (P := swapStates P) hb hg).mpr h2

/-- **Proposition 6 of Cheng and Börgers (printed p. 20).** If all four accuracies lie in
`(2/3, 1)` and `(α_g - β_g) (α_b - β_b) ≠ 0`, then `HH` is strictly undominated. -/
theorem proposition6 (P : Params) (h1 : 2 / 3 < P.ag) (h2 : 2 / 3 < P.ab) (h3 : 2 / 3 < P.bg)
    (h4 : 2 / 3 < P.bb) (hne : (P.ag - P.bg) * (P.ab - P.bb) ≠ 0) :
    StrictlyUndomDecision P (HH P) := by
  have hg : P.ag ≠ P.bg := fun h => hne (by rw [h]; ring)
  have hb : P.ab ≠ P.bb := fun h => hne (by rw [h]; ring)
  exact (HH_undom_iff P).mpr
    ⟨⟨fun _ => by linarith, fun _ => by linarith, fun h => absurd h hb⟩,
     ⟨fun _ => by linarith, fun _ => by linarith, fun h => absurd h hg⟩⟩

/-! ## The corner `LL` -/

lemma M0_LL {P : Params} (hg : P.bg < P.ag) (hb : P.bb < P.ab) :
    M0 P (LL P) = P.ab - P.bb := by
  have e1 : dgLo P = P.ag - P.bg := max_eq_right (by linarith)
  have e2 : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
  have a1 : ¬ (P.ag - (P.ag - P.bg) = 0) := by linarith [P.bg_pos]
  have a2 : ¬ (P.ag - P.bg = 0) := by linarith
  have a3 : P.bg - P.ag + (P.ag - P.bg) = 0 := by ring
  have a4 : ¬ (1 - P.bg - (P.ag - P.bg) = 0) := by linarith [P.ag_lt]
  simp only [M0, LL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, a1, a2, a3, a4, ite_true, ite_false]
  ring

/-- If expert `A` is better in both states, `HL` dominates `LL` as soon as `M0` allows it. -/
lemma HL_LL_iff {P : Params} (hg : P.bg < P.ag) (hb : P.bb < P.ab) :
    StrictDom P (HL P) (LL P) ↔ M0 P (LL P) ≤ M0 P (HL P) := by
  constructor
  · exact fun h => M0_le_of_weakDom (HL_feasible P) (LL_feasible P) h.1
  · intro hM
    refine strictDom_of_M1_lt (HL_feasible P) (LL_feasible P)
      (weakDom_of_pos (HL_feasible P) (LL_feasible P) fun t ht => ?_)
      (M1_bot_strictMono rfl rfl (dgLo_lt_dgHi P))
    by_contra hbad
    push Not at hbad
    have hv := hbad
    rw [V_eq_f4 P (HL P) t, V_eq_f4 P (LL P) t] at hbad
    have h3 := three_gt_of_f4_lt_right (z_le_HL (LL_feasible P) ht.le) hbad
    have e1 : dgLo P = P.ag - P.bg := max_eq_right (by linarith)
    have e2 : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
    have hv := (V_ge_M0 (HL_feasible P) ht.le).trans_lt hv
    rw [M0_LL hg hb] at hM
    have hMt := mul_le_mul_of_nonneg_left hM ht.le
    have hc2 : c2 P t < zVal (LL P) t := by
      unfold c2 zVal LL; rw [e1, e2]; nlinarith
    have h134 : zVal (LL P) t < c1 P t ∧ zVal (LL P) t < c3 P t ∧ zVal (LL P) t < c4 P t := by
      rcases h3 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | h | ⟨h, _, _⟩
      · exact absurd h (not_lt.mpr hc2.le)
      · exact absurd h (not_lt.mpr hc2.le)
      · exact h
      · exact absurd h (not_lt.mpr hc2.le)
    obtain ⟨h1, h3', h4⟩ := h134
    unfold c1 zVal LL at h1; unfold c3 zVal LL at h3'; unfold c4 zVal LL at h4
    unfold c2 zVal LL at hc2
    unfold V p1 p2 p3 p4 q1 q2 q3 q4 LL at hv
    simp only [e1, e2] at h1 hc2 h3' h4 hv
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith)] at hv
    linarith

/-- Closed form of `¬ HL ≻ LL` when expert `A` is better in both states. -/
lemma not_HL_LL_iff {P : Params} (hg : P.bg < P.ag) (hb : P.bb < P.ab) :
    ¬ StrictDom P (HL P) (LL P) ↔
      (1 < P.ag + P.bg → 2 * P.bb < P.ab) ∧ (P.ag + P.bg < 1 → 1 + P.bb < 2 * P.ab) ∧
      (P.ag + P.bg = 1 → 1 + 2 * P.bb < 2 * P.ab) := by
  rw [HL_LL_iff hg hb, M0_LL hg hb, not_le]
  have e2 : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
  have n1 : ¬ (P.ag = 0) := P.ag_pos.ne'
  have n2 : ¬ (P.bg = 0) := P.bg_pos.ne'
  have n3 : ¬ (1 - P.ag = 0) := by linarith [P.ag_lt]
  have n4 : ¬ (1 - P.bg = 0) := by linarith [P.bg_lt]
  rcases lt_trichotomy (P.ag + P.bg) 1 with h | h | h
  · have e1 : dgHi P = P.ag := min_eq_left (by linarith)
    have a3 : P.bg - P.ag + P.ag = P.bg := by ring
    have a4 : ¬ (1 - P.bg - P.ag = 0) := by linarith
    have hM : M0 P (HL P) = 1 - P.ab := by
      simp only [M0, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, sub_self, a3, a4, n1, n2,
        ite_true, ite_false]
      ring
    rw [hM]
    exact ⟨fun k => ⟨fun h' => absurd h h'.not_gt, fun _ => by linarith,
      fun h' => absurd h' h.ne⟩, fun k => by linarith [k.2.1 h]⟩
  · have e1 : dgHi P = P.ag := min_eq_left (by linarith)
    have a3 : P.bg - P.ag + P.ag = P.bg := by ring
    have a4 : 1 - P.bg - P.ag = 0 := by linarith
    have hM : M0 P (HL P) = 1 - P.ab + P.bb := by
      simp only [M0, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, sub_self, a3, a4, n1, n2,
        ite_true, ite_false]
      ring
    rw [hM]
    exact ⟨fun k => ⟨fun h' => absurd h h'.ne', fun h' => absurd h h'.ne,
      fun _ => by linarith⟩, fun k => by linarith [k.2.2 h]⟩
  · have e1 : dgHi P = 1 - P.bg := min_eq_right (by linarith)
    have a1 : ¬ (P.ag - (1 - P.bg) = 0) := by linarith
    have a3 : P.bg - P.ag + (1 - P.bg) = 1 - P.ag := by ring
    have hM : M0 P (HL P) = P.bb := by
      simp only [M0, HL, p1, p2, p3, p4, q1, q2, q3, q4, e1, e2, sub_self, a1, a3, n3, n4,
        ite_true, ite_false]
      ring
    rw [hM]
    exact ⟨fun k => ⟨fun _ => by linarith, fun h' => absurd h h'.not_gt,
      fun h' => absurd h' h.ne'⟩, fun k => by linarith [k.1 h]⟩

lemma LH_LL_swap (P : Params) :
    StrictDom P (LH P) (LL P) ↔ StrictDom (swapStates P) (HL (swapStates P)) (LL (swapStates P)) :=
  (swapStates_strictDom (LH_feasible P) (LL_feasible P)).symm

/-- `LL` when expert `A` is strictly better in both states. -/
lemma LL_undom_iff_of_lt {P : Params} (hg : P.bg < P.ag) (hb : P.bb < P.ab) :
    StrictlyUndom P (LL P) ↔
      (P.ag + P.bg < 1 ∧ 2 * P.bg < P.ag ∧ 1 + P.bb < 2 * P.ab) ∨
      (P.ab + P.bb < 1 ∧ 2 * P.bb < P.ab ∧ 1 + P.bg < 2 * P.ag) := by
  have hs := not_HL_LL_iff (P := swapStates P) hb hg
  rw [main_theorem, LH_LL_swap, hs, not_HL_LL_iff hg hb]
  show Boundary P (LL P) ∧ _ ∧ ((1 < P.ab + P.bb → 2 * P.bg < P.ag) ∧
    (P.ab + P.bb < 1 → 1 + P.bg < 2 * P.ag) ∧ (P.ab + P.bb = 1 → 1 + 2 * P.bg < 2 * P.ag)) ↔ _
  have h1 := P.ag_lt
  have h2 := P.ab_lt
  have h3 := P.sumA
  have h4 := P.sumB
  constructor
  · rintro ⟨_, ⟨a1, a2, a3⟩, b1, b2, b3⟩
    rcases lt_trichotomy (P.ag + P.bg) 1 with h | h | h
    · exact Or.inl ⟨h, b1 (by linarith), a2 h⟩
    · have := a3 h; have := b1 (by linarith); exfalso; linarith
    · rcases lt_trichotomy (P.ab + P.bb) 1 with h' | h' | h'
      · exact Or.inr ⟨h', a1 h, b2 h'⟩
      · have := b3 h'; have := a1 h; exfalso; linarith
      · have := a1 h; have := b1 h'; exfalso; linarith
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact ⟨LL_boundary P, ⟨fun _ => by linarith, fun _ => c, fun _ => by linarith⟩,
        fun _ => b, fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨LL_boundary P, ⟨fun _ => b, fun _ => by linarith, fun _ => by linarith⟩,
        fun _ => by linarith, fun _ => c, fun _ => by linarith⟩

lemma LL_undom_swapExperts (P : Params) :
    StrictlyUndom (swapExperts P) (LL (swapExperts P)) ↔ StrictlyUndom P (LL P) := by
  rw [main_theorem, main_theorem, ← swapExperts_HL, ← swapExperts_LH, ← swapExperts_LL,
    swapExperts_strictDom, swapExperts_strictDom, swapExperts_LL]
  exact and_congr_left fun _ => ⟨fun _ => LL_boundary P, fun _ => LL_boundary _⟩

/-- **The corner `LL`.** For all admissible accuracies, `LL` is strictly undominated in the
printed order if and only if one of four systems of linear inequalities holds: one expert is
more than twice as accurate in a state whose two accuracies sum to less than one, and in the
other state the same expert is closer to one than to the other expert. -/
theorem LL_undom_iff (P : Params) :
    StrictlyUndomDecision P (LL P) ↔
      (P.ag + P.bg < 1 ∧ 2 * P.bg < P.ag ∧ 1 + P.bb < 2 * P.ab) ∨
      (P.ab + P.bb < 1 ∧ 2 * P.bb < P.ab ∧ 1 + P.bg < 2 * P.ag) ∨
      (P.ag + P.bg < 1 ∧ 2 * P.ag < P.bg ∧ 1 + P.ab < 2 * P.bb) ∨
      (P.ab + P.bb < 1 ∧ 2 * P.ab < P.bb ∧ 1 + P.ag < 2 * P.bg) := by
  rw [← strictlyUndom_iff_decision]
  have a1 := P.ag_pos
  have a2 := P.ab_pos
  have a3 := P.bg_pos
  have a4 := P.bb_pos
  have b1 := P.ag_lt
  have b2 := P.ab_lt
  have b3 := P.bg_lt
  have b4 := P.bb_lt
  by_cases hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0
  · constructor
    · intro h
      have h' := (main_theorem P _).mp h
      exact absurd (lemma5_LL hprod) (not_or.mpr ⟨h'.2.1, h'.2.2⟩)
    · intro h
      exfalso
      rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact absurd hprod (not_le.mpr (mul_pos (by linarith) (by linarith)))
      · exact absurd hprod (not_le.mpr (mul_pos (by linarith) (by linarith)))
      · exact absurd hprod (not_le.mpr (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
      · exact absurd hprod (not_le.mpr (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.mp hprod) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [LL_undom_iff_of_lt (by linarith) (by linarith)]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | ⟨_, h, _⟩ | ⟨_, h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; linarith
        · exfalso; linarith
    · rw [← LL_undom_swapExperts, LL_undom_iff_of_lt (P := swapExperts P)
        (show P.ag < P.bg by linarith) (show P.ab < P.bb by linarith)]
      show (P.bg + P.ag < 1 ∧ 2 * P.ag < P.bg ∧ 1 + P.ab < 2 * P.bb) ∨
        (P.bb + P.ab < 1 ∧ 2 * P.ab < P.bb ∧ 1 + P.ag < 2 * P.bg) ↔ _
      rw [add_comm P.bg P.ag, add_comm P.bb P.ab]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | h | h)
        · exfalso; linarith
        · exfalso; linarith
        · exact Or.inl h
        · exact Or.inr h

/-! ## The lower and the left edge when the accuracy differences have opposite signs -/

/-- Lower edge, `α_g ≥ β_g` and `α_b ≤ β_b`. -/
lemma lower_edge_norm {P : Params} {x : Pt} (hg : P.bg ≤ P.ag) (hb : P.ab ≤ P.bb)
    (hx : Feasible P x) (hdb : x.db = dbLo P) (h1 : dgLo P < x.dg) (h2 : x.dg < dgHi P) :
    StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  by_contra hno
  push Not at hno
  have hM0 : M0 P x = 0 := M0_eq_zero_of_dg_mid h1 h2
  have hbadR : ∃ t2 > 0, V P (HL P) t2 < V P x t2 := by
    by_contra h; push Not at h
    exact hno.1 (strictDom_of_M0_lt (HL_feasible P) hx (weakDom_of_pos (HL_feasible P) hx h)
      (by rw [hM0]; exact M0_HL_pos P))
  have hbadL : ∃ t1 > 0, V P (LH P) t1 < V P x t1 := by
    by_contra h; push Not at h
    exact hno.2 (strictDom_of_M0_lt (LH_feasible P) hx (weakDom_of_pos (LH_feasible P) hx h)
      (by rw [hM0]; exact M0_LH_pos P))
  obtain ⟨t2, ht2, hlt2⟩ := hbadR
  obtain ⟨t1, ht1, hlt1⟩ := hbadL
  have hv := hlt1
  have e1 : dgLo P = P.ag - P.bg := max_eq_right (by linarith)
  have e2 : dbLo P = 0 := max_eq_left (by linarith)
  have hc3 : ∀ t : ℝ, c3 P t < zVal x t := fun t => by
    unfold c3 zVal; rw [hdb, e2]; linarith
  rw [V_eq_f4 P (HL P) t2, V_eq_f4 P x t2] at hlt2
  rw [V_eq_f4 P (LH P) t1, V_eq_f4 P x t1] at hlt1
  have h3gt := three_gt_of_f4_lt_right (z_le_HL hx ht2.le) hlt2
  have h3lt := three_lt_of_f4_lt_left (z_LH_le hx ht1.le) hlt1
  -- at `t2` the centers 1, 2 and 4 lie to the right of `x`
  have hR : zVal x t2 < c1 P t2 ∧ zVal x t2 < c2 P t2 ∧ zVal x t2 < c4 P t2 := by
    rcases h3gt with ⟨_, _, h⟩ | h | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (hc3 t2).not_gt
    · exact h
    · exact absurd h (hc3 t2).not_gt
    · exact absurd h (hc3 t2).not_gt
  -- hence `t2 < t1`, and at `t1` the centers 1, 3 and 4 lie to the left, 2 to the right
  have ht : t2 ≤ t1 := by
    by_contra h
    have h := (not_le.mp h).le
    rcases h3lt with ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _, k⟩
    · exact hR.1.not_gt (c1_lt_z_mono hx h k)
    · exact hR.1.not_gt (c1_lt_z_mono hx h k)
    · exact hR.1.not_gt (c1_lt_z_mono hx h k)
    · exact hR.2.2.not_gt (c4_lt_z_mono hx h k)
  have hc2 := c2_gt_z_mono hx ht hR.2.1
  have hL : c1 P t1 < zVal x t1 ∧ c4 P t1 < zVal x t1 := by
    rcases h3lt with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨k, _, k'⟩ | ⟨k, _, _⟩
    · exact absurd k hc2.not_gt
    · exact absurd k hc2.not_gt
    · exact ⟨k, k'⟩
    · exact absurd k hc2.not_gt
  -- so `V` at `x` is at most the lower bound for `V` at `LH`
  have hv := (V_ge_M1 (LH_feasible P) t1).trans_lt hv
  have hF := LH_feasible P
  have hM1 : x.dg - (P.ag - P.bg) ≤ M1 P (LH P) := by
    have n1 := p1_nonneg hF
    have n2 := p2_nonneg hF
    have n3 := p3_nonneg hF
    have n4 := p4_nonneg hF
    have k1 : (0 : ℝ) ≤ if q1 P (LH P) = 0 then p1 P (LH P) else 0 := by split_ifs <;> linarith
    have k2 : (0 : ℝ) ≤ if q2 P (LH P) = 0 then p2 P (LH P) else 0 := by split_ifs <;> linarith
    have k3 : (0 : ℝ) ≤ if q3 P (LH P) = 0 then p3 P (LH P) else 0 := by split_ifs <;> linarith
    have k4 : (0 : ℝ) ≤ if q4 P (LH P) = 0 then p4 P (LH P) else 0 := by split_ifs <;> linarith
    have u1 : dgHi P ≤ P.ag := min_le_left _ _
    have u2 : dgHi P ≤ 1 - P.bg := min_le_right _ _
    unfold M1
    rcases le_total P.ab (1 - P.bb) with h | h
    · have e : q4 P (LH P) = 0 := by
        show P.ab - dbHi P = 0
        rw [show dbHi P = P.ab from min_eq_left h, sub_self]
      have e' : p4 P (LH P) = 1 - P.ag := by
        show 1 - P.bg - dgLo P = _
        rw [e1]; ring
      rw [if_pos e, e'] at k4 ⊢
      linarith
    · have e : q1 P (LH P) = 0 := by
        show 1 - P.bb - dbHi P = 0
        rw [show dbHi P = 1 - P.bb from min_eq_right h, sub_self]
      have e' : p1 P (LH P) = P.bg := by
        show P.ag - dgLo P = _
        rw [e1]; ring
      rw [if_pos e, e'] at k1 ⊢
      linarith
  have hc3' := hc3 t1
  obtain ⟨hc1, hc4⟩ := hL
  unfold c1 zVal at hc1; unfold c2 zVal at hc2; unfold c3 zVal at hc3'; unfold c4 zVal at hc4
  unfold V p1 p2 p3 p4 q1 q2 q3 q4 at hv
  simp only [hdb, e2] at hc1 hc2 hc3' hc4 hv
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonpos (by linarith)] at hv
  linarith

lemma swapExperts_feasible {P : Params} {x : Pt} (hx : Feasible P x) :
    Feasible (swapExperts P) (swapExpertsPt P x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [swapExperts_dgLo]; show _ ≤ x.dg + P.bg - P.ag; linarith
  · rw [swapExperts_dgHi]; show x.dg + P.bg - P.ag ≤ _; linarith
  · rw [swapExperts_dbLo]; show _ ≤ x.db + P.bb - P.ab; linarith
  · rw [swapExperts_dbHi]; show x.db + P.bb - P.ab ≤ _; linarith

/-- Lower edge, both sign patterns. -/
lemma lower_edge {P : Params} {x : Pt} (hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0)
    (hx : Feasible P x) (hdb : x.db = dbLo P) (h1 : dgLo P < x.dg) (h2 : x.dg < dgHi P) :
    StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  have hcases : (P.bg ≤ P.ag ∧ P.ab ≤ P.bb) ∨ (P.ag ≤ P.bg ∧ P.bb ≤ P.ab) := by
    rcases mul_nonpos_iff.mp hprod with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rcases hcases with ⟨hg, hb⟩ | ⟨hg, hb⟩
  · exact lower_edge_norm hg hb hx hdb h1 h2
  · have h := lower_edge_norm (P := swapExperts P) (x := swapExpertsPt P x) hg hb
      (swapExperts_feasible hx)
      (by rw [swapExperts_dbLo]; show x.db + P.bb - P.ab = _; rw [hdb])
      (by rw [swapExperts_dgLo]; show _ < x.dg + P.bg - P.ag; linarith)
      (by rw [swapExperts_dgHi]; show x.dg + P.bg - P.ag < _; linarith)
    rwa [← swapExperts_HL, ← swapExperts_LH, swapExperts_strictDom, swapExperts_strictDom] at h

/-- **Opposite signs.** If neither expert is strictly better in both states (or strictly worse
in both), that is `(α_g - β_g) (α_b - β_b) ≤ 0`, then every strictly undominated joint
distribution has the largest possible disagreement in at least one state: the corner `LL` and
the open lower and left edges contain none. -/
theorem undom_top_or_right (P : Params) (hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0) (x : Pt)
    (hx : StrictlyUndomDecision P x) : x.dg = dgHi P ∨ x.db = dbHi P := by
  rw [← strictlyUndom_iff_decision, main_theorem] at hx
  obtain ⟨⟨hF, hI⟩, hHL, hLH⟩ := hx
  by_contra hno
  push Not at hno
  have h2 : x.dg < dgHi P := lt_of_le_of_ne hF.2.1 hno.1
  have h4 : x.db < dbHi P := lt_of_le_of_ne hF.2.2.2 hno.2
  rcases eq_or_lt_of_le hF.1 with h1 | h1
  · rcases eq_or_lt_of_le hF.2.2.1 with h3 | h3
    · have : x = LL P := by ext <;> simp [LL, h1, h3]
      rw [this] at hHL hLH
      exact absurd (lemma5_LL hprod) (not_or.mpr ⟨hHL, hLH⟩)
    · have h := lower_edge (P := swapStates P) (x := swapStatesPt x)
        (by show (P.ab - P.bb) * (P.ag - P.bg) ≤ 0; linarith)
        (swapStates_feasible.mpr hF) h1.symm h3 h4
      rw [← swapStates_LH, ← swapStates_HL, swapStates_strictDom (LH_feasible P) hF,
        swapStates_strictDom (HL_feasible P) hF] at h
      exact absurd h (not_or.mpr ⟨hLH, hHL⟩)
  · rcases eq_or_lt_of_le hF.2.2.1 with h3 | h3
    · exact absurd (lower_edge hprod hF h3.symm h1 h2) (not_or.mpr ⟨hHL, hLH⟩)
    · exact hI ⟨h1, h2, h3, h4⟩

end TwoExpertsUndominated

#print axioms TwoExpertsUndominated.HH_undom_iff
#print axioms TwoExpertsUndominated.proposition6
#print axioms TwoExpertsUndominated.LL_undom_iff
#print axioms TwoExpertsUndominated.undom_top_or_right
