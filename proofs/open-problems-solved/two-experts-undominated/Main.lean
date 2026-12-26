import Mathlib

/-!
# Complete Characterization of Strictly Blackwell Undominated Joint Distributions
# of Two Binary Experts

Formalizes the main theorem of `PROOF.md` answering the open question in:
Y. Cheng and T. Börgers, *Diversity, Disagreement, and Information Aggregation*,
arXiv:2612.06946v1 (4 Dec 2026), Section 7 (printed p. 25 / PDF p. 26).

The print defines dominance by all finite decision problems (p. 27) and also works with mean
preserving spreads of the posterior. The proof here uses the function
`V P x t = ∑_{k=1}^4 |p_k - t q_k|` for thresholds `t ≥ 0`, which the print does not use.
Section 8 proves that, for two states, the order by `V` is the printed order
(`weakDom_iff_decision`), and Section 9 states the results for the printed order:
`main_theorem_decision` and `main_theorem_decision_explicit`.
-/

namespace TwoExpertsUndominated

/-- Admissible marginal accuracy parameters `(α_g, α_b, β_g, β_b)`. -/
structure Params where
  ag : ℝ
  ab : ℝ
  bg : ℝ
  bb : ℝ
  ag_pos : 0 < ag
  ag_lt : ag < 1
  ab_pos : 0 < ab
  ab_lt : ab < 1
  bg_pos : 0 < bg
  bg_lt : bg < 1
  bb_pos : 0 < bb
  bb_lt : bb < 1
  sumA : 1 < ag + ab
  sumB : 1 < bg + bb

/-- Disagreement probability pair `(d_g, d_b)`. -/
@[ext]
structure Pt where
  dg : ℝ
  db : ℝ

def dgLo (P : Params) : ℝ := max 0 (P.ag - P.bg)
def dgHi (P : Params) : ℝ := min P.ag (1 - P.bg)
def dbLo (P : Params) : ℝ := max 0 (P.ab - P.bb)
def dbHi (P : Params) : ℝ := min P.ab (1 - P.bb)

def Feasible (P : Params) (x : Pt) : Prop :=
  dgLo P ≤ x.dg ∧ x.dg ≤ dgHi P ∧ dbLo P ≤ x.db ∧ x.db ≤ dbHi P

def Interior (P : Params) (x : Pt) : Prop :=
  dgLo P < x.dg ∧ x.dg < dgHi P ∧ dbLo P < x.db ∧ x.db < dbHi P

def Boundary (P : Params) (x : Pt) : Prop :=
  Feasible P x ∧ ¬ Interior P x

def LL (P : Params) : Pt := ⟨dgLo P, dbLo P⟩
def HL (P : Params) : Pt := ⟨dgHi P, dbLo P⟩
def LH (P : Params) : Pt := ⟨dgLo P, dbHi P⟩
def HH (P : Params) : Pt := ⟨dgHi P, dbHi P⟩

/-- State `ω_g` probabilities on `(gg, gb, bg, bb)` as in Table 1 (p. 6). -/
noncomputable def p1 (P : Params) (x : Pt) : ℝ := P.ag - x.dg
noncomputable def p2 (_P : Params) (x : Pt) : ℝ := x.dg
noncomputable def p3 (P : Params) (x : Pt) : ℝ := P.bg - P.ag + x.dg
noncomputable def p4 (P : Params) (x : Pt) : ℝ := 1 - P.bg - x.dg

/-- State `ω_b` probabilities on `(gg, gb, bg, bb)` as in Table 1 (p. 6). -/
noncomputable def q1 (P : Params) (x : Pt) : ℝ := 1 - P.bb - x.db
noncomputable def q2 (P : Params) (x : Pt) : ℝ := P.bb - P.ab + x.db
noncomputable def q3 (_P : Params) (x : Pt) : ℝ := x.db
noncomputable def q4 (P : Params) (x : Pt) : ℝ := P.ab - x.db

noncomputable def pCoord (P : Params) (x : Pt) : Fin 4 → ℝ
  | 0 => p1 P x
  | 1 => p2 P x
  | 2 => p3 P x
  | 3 => p4 P x

noncomputable def qCoord (P : Params) (x : Pt) : Fin 4 → ℝ
  | 0 => q1 P x
  | 1 => q2 P x
  | 2 => q3 P x
  | 3 => q4 P x

/-- Decision-value function at threshold `t ≥ 0` (Blackwell order for two states). -/
noncomputable def V (P : Params) (x : Pt) (t : ℝ) : ℝ :=
  |p1 P x - t * q1 P x| + |p2 P x - t * q2 P x| +
  |p3 P x - t * q3 P x| + |p4 P x - t * q4 P x|

/-- Weak Blackwell dominance: `x` weakly dominates `y` iff `V x t ≥ V y t` for all `t ≥ 0`. -/
def WeakDom (P : Params) (x y : Pt) : Prop :=
  ∀ t : ℝ, 0 ≤ t → V P y t ≤ V P x t

/-- Strict Blackwell dominance: weak dominance with strict inequality at some `t ≥ 0`. -/
def StrictDom (P : Params) (x y : Pt) : Prop :=
  WeakDom P x y ∧ ∃ t : ℝ, 0 ≤ t ∧ V P y t < V P x t

/-- `x` is strictly Blackwell undominated among all feasible joint distributions. -/
def StrictlyUndom (P : Params) (x : Pt) : Prop :=
  Feasible P x ∧ ∀ y : Pt, Feasible P y → ¬ StrictDom P y x

/-- Boundary posterior mass at posterior `0` (`∑_{p_k = 0} q_k`). -/
noncomputable def M0 (P : Params) (x : Pt) : ℝ :=
  (if p1 P x = 0 then q1 P x else 0) +
  (if p2 P x = 0 then q2 P x else 0) +
  (if p3 P x = 0 then q3 P x else 0) +
  (if p4 P x = 0 then q4 P x else 0)

/-- Boundary posterior mass at posterior `1` (`∑_{q_k = 0} p_k`). -/
noncomputable def M1 (P : Params) (x : Pt) : ℝ :=
  (if q1 P x = 0 then p1 P x else 0) +
  (if q2 P x = 0 then p2 P x else 0) +
  (if q3 P x = 0 then p3 P x else 0) +
  (if q4 P x = 0 then p4 P x else 0)

/-- Finite kink check for weak Blackwell dominance `x ⪰ y`. -/
def WeakDomExplicit (P : Params) (x y : Pt) : Prop :=
  M0 P y ≤ M0 P x ∧
  M1 P y ≤ M1 P x ∧
  ∀ k : Fin 4, 0 < pCoord P x k → 0 < qCoord P x k →
    V P y (pCoord P x k / qCoord P x k) ≤ V P x (pCoord P x k / qCoord P x k)

/-- Finite kink check for strict Blackwell dominance `x ≻ y`. -/
def StrictDomExplicit (P : Params) (x y : Pt) : Prop :=
  WeakDomExplicit P x y ∧
  (M0 P y < M0 P x ∨ M1 P y < M1 P x ∨
    ∃ k : Fin 4, 0 < pCoord P y k ∧ 0 < qCoord P y k ∧
      V P y (pCoord P y k / qCoord P y k) < V P x (pCoord P y k / qCoord P y k))

/-! ## Section 1: Basic feasibility bounds and probability properties -/

lemma dgLo_lt_dgHi (P : Params) : dgLo P < dgHi P := by
  unfold dgLo dgHi
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  exact ⟨⟨P.ag_pos, by linarith [P.bg_lt]⟩, ⟨by linarith [P.bg_pos], by linarith [P.ag_lt]⟩⟩

lemma dbLo_lt_dbHi (P : Params) : dbLo P < dbHi P := by
  unfold dbLo dbHi
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  exact ⟨⟨P.ab_pos, by linarith [P.bb_lt]⟩, ⟨by linarith [P.bb_pos], by linarith [P.ab_lt]⟩⟩

lemma LL_feasible (P : Params) : Feasible P (LL P) := by
  have hg := le_of_lt (dgLo_lt_dgHi P)
  have hb := le_of_lt (dbLo_lt_dbHi P)
  exact ⟨le_rfl, hg, le_rfl, hb⟩

lemma HL_feasible (P : Params) : Feasible P (HL P) := by
  have hg := le_of_lt (dgLo_lt_dgHi P)
  have hb := le_of_lt (dbLo_lt_dbHi P)
  exact ⟨hg, le_rfl, le_rfl, hb⟩

lemma LH_feasible (P : Params) : Feasible P (LH P) := by
  have hg := le_of_lt (dgLo_lt_dgHi P)
  have hb := le_of_lt (dbLo_lt_dbHi P)
  exact ⟨le_rfl, hg, hb, le_rfl⟩

lemma HH_feasible (P : Params) : Feasible P (HH P) := by
  have hg := le_of_lt (dgLo_lt_dgHi P)
  have hb := le_of_lt (dbLo_lt_dbHi P)
  exact ⟨hg, le_rfl, hb, le_rfl⟩

lemma p1_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ p1 P x := by
  have := hx.2.1; unfold dgHi at this; unfold p1; linarith [min_le_left P.ag (1 - P.bg)]

lemma p2_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ p2 P x := by
  have := hx.1; unfold dgLo at this; unfold p2; linarith [le_max_left 0 (P.ag - P.bg)]

lemma p3_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ p3 P x := by
  have := hx.1; unfold dgLo at this; unfold p3; linarith [le_max_right 0 (P.ag - P.bg)]

lemma p4_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ p4 P x := by
  have := hx.2.1; unfold dgHi at this; unfold p4; linarith [min_le_right P.ag (1 - P.bg)]

lemma q1_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ q1 P x := by
  have := hx.2.2.2; unfold dbHi at this; unfold q1; linarith [min_le_right P.ab (1 - P.bb)]

lemma q2_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ q2 P x := by
  have := hx.2.2.1; unfold dbLo at this; unfold q2; linarith [le_max_right 0 (P.ab - P.bb)]

lemma q3_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ q3 P x := by
  have := hx.2.2.1; unfold dbLo at this; unfold q3; linarith [le_max_left 0 (P.ab - P.bb)]

lemma q4_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ q4 P x := by
  have := hx.2.2.2; unfold dbHi at this; unfold q4; linarith [min_le_left P.ab (1 - P.bb)]

lemma p_nonneg {P : Params} {x : Pt} (hx : Feasible P x) (k : Fin 4) : 0 ≤ pCoord P x k := by
  fin_cases k
  · exact p1_nonneg hx
  · exact p2_nonneg hx
  · exact p3_nonneg hx
  · exact p4_nonneg hx

lemma q_nonneg {P : Params} {x : Pt} (hx : Feasible P x) (k : Fin 4) : 0 ≤ qCoord P x k := by
  fin_cases k
  · exact q1_nonneg hx
  · exact q2_nonneg hx
  · exact q3_nonneg hx
  · exact q4_nonneg hx

lemma p_sum_one (P : Params) (x : Pt) :
    p1 P x + p2 P x + p3 P x + p4 P x = 1 := by
  unfold p1 p2 p3 p4; ring

lemma q_sum_one (P : Params) (x : Pt) :
    q1 P x + q2 P x + q3 P x + q4 P x = 1 := by
  unfold q1 q2 q3 q4; ring

lemma V_zero_eq_one {P : Params} {x : Pt} (hx : Feasible P x) : V P x 0 = 1 := by
  unfold V
  simp [abs_of_nonneg (p1_nonneg hx), abs_of_nonneg (p2_nonneg hx),
        abs_of_nonneg (p3_nonneg hx), abs_of_nonneg (p4_nonneg hx)]
  exact p_sum_one P x

lemma weakDom_of_pos {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (h : ∀ t : ℝ, 0 < t → V P y t ≤ V P x t) : WeakDom P x y := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [V_zero_eq_one hx, V_zero_eq_one hy]
  · exact h t hpos

lemma strictDom_trans {P : Params} {x y z : Pt}
    (hxy : StrictDom P x y) (hyz : WeakDom P y z) : StrictDom P x z := by
  refine ⟨fun t ht => le_trans (hyz t ht) (hxy.1 t ht), ?_⟩
  rcases hxy.2 with ⟨t, ht, hlt⟩
  exact ⟨t, ht, lt_of_le_of_lt (hyz t ht) hlt⟩

lemma strictDom_of_weak_trans {P : Params} {x y z : Pt}
    (hxy : WeakDom P x y) (hyz : StrictDom P y z) : StrictDom P x z := by
  refine ⟨fun t ht => le_trans (hyz.1 t ht) (hxy t ht), ?_⟩
  rcases hyz.2 with ⟨t, ht, hlt⟩
  exact ⟨t, ht, lt_of_lt_of_le hlt (hxy t ht)⟩

lemma strictDom_of_pos {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (hw : ∀ t : ℝ, 0 < t → V P y t ≤ V P x t)
    (hs : ∃ t : ℝ, 0 < t ∧ V P y t < V P x t) : StrictDom P x y := by
  refine ⟨weakDom_of_pos hx hy hw, ?_⟩
  rcases hs with ⟨t, ht, hlt⟩
  exact ⟨t, le_of_lt ht, hlt⟩

/-! ## Section 2: One-variable reduction `f4` and its elementary convexity/slope lemmas -/

/-- Sum of four absolute values `|z - a| + |z - b| + |z - c| + |z - d|`. -/
def f4 (a b c d z : ℝ) : ℝ := |z - a| + |z - b| + |z - c| + |z - d|

/-- Convexity of `f4`: if `z1 < z2 ≤ z3` and `f4 z1 ≤ f4 z2`, then `f4 z2 ≤ f4 z3`. -/
lemma f4_strict_convex_right {a b c d z1 z2 z3 : ℝ}
    (h12 : z1 < z2) (h23 : z2 ≤ z3) (hval : f4 a b c d z1 ≤ f4 a b c d z2) :
    f4 a b c d z2 ≤ f4 a b c d z3 := by
  rcases eq_or_lt_of_le h23 with rfl | h23'
  · exact le_rfl
  · have hsum_pos : 0 < z3 - z1 := by linarith
    set s := (z3 - z2) / (z3 - z1)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [div_le_one hsum_pos]; linarith
    have hz2 : z2 = s * z1 + (1 - s) * z3 := by
      dsimp [s]; field_simp; ring
    have hcvx : ∀ r : ℝ, |z2 - r| ≤ s * |z1 - r| + (1 - s) * |z3 - r| := fun r => by
      have heq : z2 - r = s * (z1 - r) + (1 - s) * (z3 - r) := by rw [hz2]; ring
      rw [heq]
      calc |s * (z1 - r) + (1 - s) * (z3 - r)|
          ≤ |s * (z1 - r)| + |(1 - s) * (z3 - r)| := abs_add_le _ _
        _ = s * |z1 - r| + (1 - s) * |z3 - r| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (show 0 ≤ 1 - s by linarith)]
    have hle : f4 a b c d z2 ≤ s * f4 a b c d z1 + (1 - s) * f4 a b c d z3 := by
      unfold f4
      linarith [hcvx a, hcvx b, hcvx c, hcvx d]
    have h1ms : 0 < 1 - s := by
      dsimp [s]; rw [sub_pos, div_lt_one hsum_pos]; linarith
    nlinarith

lemma f4_strict_convex_left {a b c d z1 z2 z3 : ℝ}
    (h12 : z1 ≤ z2) (h23 : z2 < z3) (hval : f4 a b c d z3 ≤ f4 a b c d z2) :
    f4 a b c d z2 ≤ f4 a b c d z1 := by
  have h := @f4_strict_convex_right (-a) (-b) (-c) (-d) (-z3) (-z2) (-z1)
    (by linarith) (by linarith)
  have hsym : ∀ u : ℝ, f4 (-a) (-b) (-c) (-d) (-u) = f4 a b c d u := fun u => by
    unfold f4
    simp only [sub_neg_eq_add, show ∀ r : ℝ, |-u + r| = |u - r| by intro r; rw [← abs_neg]; ring_nf]
  rw [hsym, hsym] at h
  have hres := h hval
  rw [← hsym z1]
  exact hres

lemma f4_convex_between {a b c d z1 z2 z3 : ℝ}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) :
    f4 a b c d z2 ≤ max (f4 a b c d z1) (f4 a b c d z3) := by
  rcases eq_or_lt_of_le h12 with rfl | h12'
  · exact le_max_left _ _
  rcases eq_or_lt_of_le h23 with rfl | h23'
  · exact le_max_right _ _
  have hsum_pos : 0 < z3 - z1 := by linarith
  set s := (z3 - z2) / (z3 - z1)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [div_le_one hsum_pos]; linarith
  have hz2 : z2 = s * z1 + (1 - s) * z3 := by dsimp [s]; field_simp; ring
  have hcvx : ∀ r : ℝ, |z2 - r| ≤ s * |z1 - r| + (1 - s) * |z3 - r| := fun r => by
    have heq : z2 - r = s * (z1 - r) + (1 - s) * (z3 - r) := by rw [hz2]; ring
    rw [heq]
    calc |s * (z1 - r) + (1 - s) * (z3 - r)|
        ≤ |s * (z1 - r)| + |(1 - s) * (z3 - r)| := abs_add_le _ _
      _ = s * |z1 - r| + (1 - s) * |z3 - r| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (show 0 ≤ 1 - s by linarith)]
  have hle : f4 a b c d z2 ≤ s * f4 a b c d z1 + (1 - s) * f4 a b c d z3 := by
    unfold f4; linarith [hcvx a, hcvx b, hcvx c, hcvx d]
  have hm1 := le_max_left (f4 a b c d z1) (f4 a b c d z3)
  have hm2 := le_max_right (f4 a b c d z1) (f4 a b c d z3)
  nlinarith

/-- Helper: for a single term `|w - r| - |z - r|` with `w ≥ z`, it equals `+(w-z)` if `r ≤ z`,
and is always `≥ -(w-z)`. -/
lemma abs_step_right_ge (r z w : ℝ) (hzw : z ≤ w) :
    (if r ≤ z then w - z else -(w - z)) ≤ |w - r| - |z - r| := by
  by_cases hr : r ≤ z
  · simp [hr, abs_of_nonneg (by linarith : 0 ≤ z - r), abs_of_nonneg (by linarith : 0 ≤ w - r)]
  · simp only [hr, ↓reduceIte]
    have h := abs_sub_abs_le_abs_sub (z - r) (w - r)
    rw [show z - r - (w - r) = -(w - z) by ring, abs_neg, abs_of_nonneg (show 0 ≤ w - z by linarith)] at h
    linarith

lemma abs_step_left_ge (r z w : ℝ) (hwz : w ≤ z) :
    (if z ≤ r then z - w else -(z - w)) ≤ |w - r| - |z - r| := by
  have h := abs_step_right_ge (-r) (-z) (-w) (by linarith)
  simp only [show -r ≤ -z ↔ z ≤ r by constructor <;> intro <;> linarith,
             show -w - -z = z - w by ring,
             show |-w - -r| = |w - r| by rw [← abs_neg]; ring_nf,
             show |-z - -r| = |z - r| by rw [← abs_neg]; ring_nf] at h
  exact h

/-- If at least 2 of `(a,b,c,d)` are `≤ z`, then `f4` is nondecreasing on `[z, ∞)`. -/
lemma f4_nondec_of_two_le {a b c d z w : ℝ} (hzw : z ≤ w)
    (h2 : (a ≤ z ∧ b ≤ z) ∨ (a ≤ z ∧ c ≤ z) ∨ (a ≤ z ∧ d ≤ z) ∨
          (b ≤ z ∧ c ≤ z) ∨ (b ≤ z ∧ d ≤ z) ∨ (c ≤ z ∧ d ≤ z)) :
    f4 a b c d z ≤ f4 a b c d w := by
  have ha := abs_step_right_ge a z w hzw
  have hb := abs_step_right_ge b z w hzw
  have hc := abs_step_right_ge c z w hzw
  have hd := abs_step_right_ge d z w hzw
  unfold f4
  rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
    (simp only [h1, h2', ↓reduceIte] at ha hb hc hd;
     by_cases x : a ≤ z <;> by_cases y : b ≤ z <;> by_cases u : c ≤ z <;> by_cases v : d ≤ z <;>
       simp only [x, y, u, v, ↓reduceIte] at ha hb hc hd <;> linarith)

/-- If at least 2 of `(a,b,c,d)` are `≥ z`, then `f4` is nonincreasing on `(-∞, z]`. -/
lemma f4_noninc_of_two_ge {a b c d z w : ℝ} (hwz : w ≤ z)
    (h2 : (z ≤ a ∧ z ≤ b) ∨ (z ≤ a ∧ z ≤ c) ∨ (z ≤ a ∧ z ≤ d) ∨
          (z ≤ b ∧ z ≤ c) ∨ (z ≤ b ∧ z ≤ d) ∨ (z ≤ c ∧ z ≤ d)) :
    f4 a b c d z ≤ f4 a b c d w := by
  have ha := abs_step_left_ge a z w hwz
  have hb := abs_step_left_ge b z w hwz
  have hc := abs_step_left_ge c z w hwz
  have hd := abs_step_left_ge d z w hwz
  unfold f4
  rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
    (simp only [h1, h2', ↓reduceIte] at ha hb hc hd;
     by_cases x : z ≤ a <;> by_cases y : z ≤ b <;> by_cases u : z ≤ c <;> by_cases v : z ≤ d <;>
       simp only [x, y, u, v, ↓reduceIte] at ha hb hc hd <;> linarith)

/-- Contrapositive: if `z ≤ w` and `f4 w < f4 z`, then at least 3 of `(a,b,c,d)` are `> z`. -/
lemma three_gt_of_f4_lt_right {a b c d z w : ℝ} (hzw : z ≤ w) (hlt : f4 a b c d w < f4 a b c d z) :
    (z < a ∧ z < b ∧ z < c) ∨ (z < a ∧ z < b ∧ z < d) ∨
    (z < a ∧ z < c ∧ z < d) ∨ (z < b ∧ z < c ∧ z < d) := by
  by_contra h
  push_neg at h
  have h2 : (a ≤ z ∧ b ≤ z) ∨ (a ≤ z ∧ c ≤ z) ∨ (a ≤ z ∧ d ≤ z) ∨
            (b ≤ z ∧ c ≤ z) ∨ (b ≤ z ∧ d ≤ z) ∨ (c ≤ z ∧ d ≤ z) := by
    by_cases ha : a ≤ z <;> by_cases hb : b ≤ z <;> by_cases hc : c ≤ z <;> by_cases hd : d ≤ z
    all_goals first
      | exact Or.inl ⟨ha, hb⟩
      | exact Or.inr (Or.inl ⟨ha, hc⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨ha, hd⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hd⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hd⟩))))
      | (exfalso; simp_all [not_le.mp])
  linarith [f4_nondec_of_two_le hzw h2]

/-- Contrapositive: if `w ≤ z` and `f4 w < f4 z`, then at least 3 of `(a,b,c,d)` are `< z`. -/
lemma three_lt_of_f4_lt_left {a b c d z w : ℝ} (hwz : w ≤ z) (hlt : f4 a b c d w < f4 a b c d z) :
    (a < z ∧ b < z ∧ c < z) ∨ (a < z ∧ b < z ∧ d < z) ∨
    (a < z ∧ c < z ∧ d < z) ∨ (b < z ∧ c < z ∧ d < z) := by
  by_contra h
  push_neg at h
  have h2 : (z ≤ a ∧ z ≤ b) ∨ (z ≤ a ∧ z ≤ c) ∨ (z ≤ a ∧ z ≤ d) ∨
            (z ≤ b ∧ z ≤ c) ∨ (z ≤ b ∧ z ≤ d) ∨ (z ≤ c ∧ z ≤ d) := by
    by_cases ha : z ≤ a <;> by_cases hb : z ≤ b <;> by_cases hc : z ≤ c <;> by_cases hd : z ≤ d
    all_goals first
      | exact Or.inl ⟨ha, hb⟩
      | exact Or.inr (Or.inl ⟨ha, hc⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨ha, hd⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hd⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hd⟩))))
      | (exfalso; simp_all [not_le.mp])
  linarith [f4_noninc_of_two_ge hwz h2]

/-- The 1-variable scalar `z(x; t) = d_g - t * d_b` and the four centers `c_1..c_4`. -/
def zVal (x : Pt) (t : ℝ) : ℝ := x.dg - t * x.db
def c1 (P : Params) (t : ℝ) : ℝ := P.ag - t * (1 - P.bb)
def c2 (P : Params) (t : ℝ) : ℝ := t * (P.bb - P.ab)
def c3 (P : Params) (_t : ℝ) : ℝ := P.ag - P.bg
def c4 (P : Params) (t : ℝ) : ℝ := (1 - P.bg) - t * P.ab

lemma V_eq_f4 (P : Params) (x : Pt) (t : ℝ) :
    V P x t = f4 (c1 P t) (c2 P t) (c3 P t) (c4 P t) (zVal x t) := by
  unfold V f4 p1 p2 p3 p4 q1 q2 q3 q4 c1 c2 c3 c4 zVal
  have h1 : |P.ag - x.dg - t * (1 - P.bb - x.db)| =
            |x.dg - t * x.db - (P.ag - t * (1 - P.bb))| := by
    rw [← abs_neg]; ring_nf
  have h2 : |x.dg - t * (P.bb - P.ab + x.db)| =
            |x.dg - t * x.db - t * (P.bb - P.ab)| := by ring_nf
  have h3 : |P.bg - P.ag + x.dg - t * x.db| =
            |x.dg - t * x.db - (P.ag - P.bg)| := by ring_nf
  have h4 : |1 - P.bg - x.dg - t * (P.ab - x.db)| =
            |x.dg - t * x.db - (1 - P.bg - t * P.ab)| := by
    rw [← abs_neg]; ring_nf
  rw [h1, h2, h3, h4]

/-- Upward-closure of center inequalities (Lemma 1). -/
lemma c1_lt_z_mono {P : Params} {x : Pt} (hx : Feasible P x) {t1 t2 : ℝ}
    (ht : t1 ≤ t2) (h : c1 P t1 < zVal x t1) : c1 P t2 < zVal x t2 := by
  have hq : 0 ≤ q1 P x := q1_nonneg hx
  unfold c1 zVal at h ⊢
  unfold q1 at hq
  nlinarith

lemma c4_lt_z_mono {P : Params} {x : Pt} (hx : Feasible P x) {t1 t2 : ℝ}
    (ht : t1 ≤ t2) (h : c4 P t1 < zVal x t1) : c4 P t2 < zVal x t2 := by
  have hq : 0 ≤ q4 P x := q4_nonneg hx
  unfold c4 zVal at h ⊢
  unfold q4 at hq
  nlinarith

lemma c2_gt_z_mono {P : Params} {x : Pt} (hx : Feasible P x) {t1 t2 : ℝ}
    (ht : t1 ≤ t2) (h : zVal x t1 < c2 P t1) : zVal x t2 < c2 P t2 := by
  have hq : 0 ≤ q2 P x := q2_nonneg hx
  unfold c2 zVal at h ⊢
  unfold q2 at hq
  nlinarith

lemma c3_gt_z_mono {P : Params} {x : Pt} (hx : Feasible P x) {t1 t2 : ℝ}
    (ht : t1 ≤ t2) (h : zVal x t1 < c3 P t1) : zVal x t2 < c3 P t2 := by
  have hq : 0 ≤ q3 P x := q3_nonneg hx
  unfold c3 zVal at h ⊢
  unfold q3 at hq
  nlinarith

lemma z_LH_le {P : Params} {x : Pt} (hx : Feasible P x) {t : ℝ} (ht : 0 ≤ t) :
    zVal (LH P) t ≤ zVal x t := by
  unfold zVal LH; nlinarith [hx.1, hx.2.2.2]

lemma z_le_HL {P : Params} {x : Pt} (hx : Feasible P x) {t : ℝ} (ht : 0 ≤ t) :
    zVal x t ≤ zVal (HL P) t := by
  unfold zVal HL; nlinarith [hx.2.1, hx.2.2.1]

/-! ## Section 3: Asymptotic behavior of `V` and monotonicity of `M0, M1` (Lemma 2) -/

lemma abs_near_zero {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h : p = 0 ∨ t * q ≤ p) :
    |p - t * q| = p + t * (2 * (if p = 0 then q else 0) - q) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, zero_sub, abs_neg, zero_add]
    rw [abs_of_nonneg (mul_nonneg ht hq)]; ring
  · rcases h with rfl | hle
    · contradiction
    · simp only [hp0, ↓reduceIte, mul_zero, zero_sub]
      rw [abs_of_nonneg (by linarith : 0 ≤ p - t * q)]; ring

lemma V_eq_near_zero {P : Params} {x : Pt} (hx : Feasible P x) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → V P x t = 1 + t * (2 * M0 P x - 1) := by
  have hbound : ∀ k : Fin 4, ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      pCoord P x k = 0 ∨ t * qCoord P x k ≤ pCoord P x k := fun k => by
    by_cases hp : pCoord P x k = 0
    · exact ⟨1, one_pos, fun _ _ _ => Or.inl hp⟩
    · have hp_pos : 0 < pCoord P x k := lt_of_le_of_ne (p_nonneg hx k) (Ne.symm hp)
      by_cases hq : qCoord P x k = 0
      · exact ⟨1, one_pos, fun t _ _ => Or.inr (by rw [hq, mul_zero]; exact le_of_lt hp_pos)⟩
      · have hq_pos : 0 < qCoord P x k := lt_of_le_of_ne (q_nonneg hx k) (Ne.symm hq)
        refine ⟨pCoord P x k / qCoord P x k, div_pos hp_pos hq_pos, fun t _ ht => Or.inr ?_⟩
        exact (le_div_iff₀ hq_pos).mp ht
  obtain ⟨e1, he1, h1⟩ := hbound 0
  obtain ⟨e2, he2, h2⟩ := hbound 1
  obtain ⟨e3, he3, h3⟩ := hbound 2
  obtain ⟨e4, he4, h4⟩ := hbound 3
  refine ⟨min (min e1 e2) (min e3 e4), by positivity, fun t ht0 hte => ?_⟩
  have t1 : t ≤ e1 := le_trans hte (le_trans (min_le_left _ _) (min_le_left _ _))
  have t2 : t ≤ e2 := le_trans hte (le_trans (min_le_left _ _) (min_le_right _ _))
  have t3 : t ≤ e3 := le_trans hte (le_trans (min_le_right _ _) (min_le_left _ _))
  have t4 : t ≤ e4 := le_trans hte (le_trans (min_le_right _ _) (min_le_right _ _))
  unfold V M0
  rw [abs_near_zero (p1_nonneg hx) (q1_nonneg hx) ht0 (h1 t ht0 t1),
      abs_near_zero (p2_nonneg hx) (q2_nonneg hx) ht0 (h2 t ht0 t2),
      abs_near_zero (p3_nonneg hx) (q3_nonneg hx) ht0 (h3 t ht0 t3),
      abs_near_zero (p4_nonneg hx) (q4_nonneg hx) ht0 (h4 t ht0 t4)]
  have hp_sum := p_sum_one P x
  have hq_sum := q_sum_one P x
  nlinarith

lemma abs_near_infty {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h : q = 0 ∨ p ≤ t * q) :
    |p - t * q| = t * q + 2 * (if q = 0 then p else 0) - p := by
  by_cases hq0 : q = 0
  · simp [hq0, abs_of_nonneg hp]; ring
  · rcases h with rfl | hle
    · contradiction
    · simp only [hq0, ↓reduceIte, mul_zero, sub_zero, add_zero]
      rw [abs_of_nonpos (by linarith : p - t * q ≤ 0)]; ring

lemma V_eq_near_infty {P : Params} {x : Pt} (hx : Feasible P x) :
    ∃ T > 0, ∀ t : ℝ, T ≤ t → V P x t = t + 2 * M1 P x - 1 := by
  have hbound : ∀ k : Fin 4, ∃ T > 0, ∀ t : ℝ, T ≤ t →
      qCoord P x k = 0 ∨ pCoord P x k ≤ t * qCoord P x k := fun k => by
    by_cases hq : qCoord P x k = 0
    · exact ⟨1, one_pos, fun _ _ => Or.inl hq⟩
    · have hq_pos : 0 < qCoord P x k := lt_of_le_of_ne (q_nonneg hx k) (Ne.symm hq)
      refine ⟨max 1 (pCoord P x k / qCoord P x k), lt_of_lt_of_le one_pos (le_max_left _ _),
        fun t ht => Or.inr ?_⟩
      exact (div_le_iff₀ hq_pos).mp (le_trans (le_max_right _ _) ht)
  obtain ⟨T1, hT1, h1⟩ := hbound 0
  obtain ⟨T2, hT2, h2⟩ := hbound 1
  obtain ⟨T3, hT3, h3⟩ := hbound 2
  obtain ⟨T4, hT4, h4⟩ := hbound 3
  refine ⟨max (max T1 T2) (max T3 T4), by positivity, fun t ht => ?_⟩
  have t1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have t2 : T2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have t3 : T3 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have t4 : T4 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have ht0 : 0 ≤ t := le_trans (le_of_lt hT1) t1
  unfold V M1
  rw [abs_near_infty (p1_nonneg hx) (q1_nonneg hx) ht0 (h1 t t1),
      abs_near_infty (p2_nonneg hx) (q2_nonneg hx) ht0 (h2 t t2),
      abs_near_infty (p3_nonneg hx) (q3_nonneg hx) ht0 (h3 t t3),
      abs_near_infty (p4_nonneg hx) (q4_nonneg hx) ht0 (h4 t t4)]
  have hp_sum := p_sum_one P x
  have hq_sum := q_sum_one P x
  nlinarith

lemma M0_le_of_weakDom {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (h : WeakDom P x y) : M0 P y ≤ M0 P x := by
  obtain ⟨ex, hex, hVx⟩ := V_eq_near_zero hx
  obtain ⟨ey, hey, hVy⟩ := V_eq_near_zero hy
  set t := min ex ey
  have ht_pos : 0 < t := lt_min hex hey
  have hle := h t (le_of_lt ht_pos)
  rw [hVx t (le_of_lt ht_pos) (min_le_left _ _), hVy t (le_of_lt ht_pos) (min_le_right _ _)] at hle
  nlinarith

lemma M1_le_of_weakDom {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (h : WeakDom P x y) : M1 P y ≤ M1 P x := by
  obtain ⟨Tx, hTx, hVx⟩ := V_eq_near_infty hx
  obtain ⟨Ty, hTy, hVy⟩ := V_eq_near_infty hy
  set t := max Tx Ty
  have ht0 : 0 ≤ t := le_of_lt (lt_of_lt_of_le hTx (le_max_left _ _))
  have hle := h t ht0
  rw [hVx t (le_max_left _ _), hVy t (le_max_right _ _)] at hle
  linarith

lemma strictDom_of_M0_lt {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (hw : WeakDom P x y) (hM : M0 P y < M0 P x) : StrictDom P x y := by
  obtain ⟨ex, hex, hVx⟩ := V_eq_near_zero hx
  obtain ⟨ey, hey, hVy⟩ := V_eq_near_zero hy
  set t := min ex ey
  have ht_pos : 0 < t := lt_min hex hey
  refine ⟨hw, t, le_of_lt ht_pos, ?_⟩
  rw [hVx t (le_of_lt ht_pos) (min_le_left _ _), hVy t (le_of_lt ht_pos) (min_le_right _ _)]
  nlinarith

lemma strictDom_of_M1_lt {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (hw : WeakDom P x y) (hM : M1 P y < M1 P x) : StrictDom P x y := by
  obtain ⟨Tx, hTx, hVx⟩ := V_eq_near_infty hx
  obtain ⟨Ty, hTy, hVy⟩ := V_eq_near_infty hy
  set t := max Tx Ty
  have ht0 : 0 ≤ t := le_of_lt (lt_of_lt_of_le hTx (le_max_left _ _))
  refine ⟨hw, t, ht0, ?_⟩
  rw [hVx t (le_max_left _ _), hVy t (le_max_right _ _)]
  linarith

lemma M0_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ M0 P x := by
  unfold M0
  have := q1_nonneg hx; have := q2_nonneg hx; have := q3_nonneg hx; have := q4_nonneg hx
  positivity

lemma M1_nonneg {P : Params} {x : Pt} (hx : Feasible P x) : 0 ≤ M1 P x := by
  unfold M1
  have := p1_nonneg hx; have := p2_nonneg hx; have := p3_nonneg hx; have := p4_nonneg hx
  positivity

lemma M0_eq_zero_of_dg_mid {P : Params} {x : Pt} (h1 : dgLo P < x.dg) (h2 : x.dg < dgHi P) :
    M0 P x = 0 := by
  have hp1 : p1 P x ≠ 0 := by
    unfold p1; unfold dgHi at h2; linarith [min_le_left P.ag (1 - P.bg)]
  have hp2 : p2 P x ≠ 0 := by
    unfold p2; unfold dgLo at h1; linarith [le_max_left 0 (P.ag - P.bg)]
  have hp3 : p3 P x ≠ 0 := by
    unfold p3; unfold dgLo at h1; linarith [le_max_right 0 (P.ag - P.bg)]
  have hp4 : p4 P x ≠ 0 := by
    unfold p4; unfold dgHi at h2; linarith [min_le_right P.ag (1 - P.bg)]
  unfold M0; simp [hp1, hp2, hp3, hp4]

lemma M1_eq_zero_of_db_mid {P : Params} {x : Pt} (h1 : dbLo P < x.db) (h2 : x.db < dbHi P) :
    M1 P x = 0 := by
  have hq1 : q1 P x ≠ 0 := by
    unfold q1; unfold dbHi at h2; linarith [min_le_right P.ab (1 - P.bb)]
  have hq2 : q2 P x ≠ 0 := by
    unfold q2; unfold dbLo at h1; linarith [le_max_right 0 (P.ab - P.bb)]
  have hq3 : q3 P x ≠ 0 := by
    unfold q3; unfold dbLo at h1; linarith [le_max_left 0 (P.ab - P.bb)]
  have hq4 : q4 P x ≠ 0 := by
    unfold q4; unfold dbHi at h2; linarith [min_le_left P.ab (1 - P.bb)]
  unfold M1; simp [hq1, hq2, hq3, hq4]

/-- Strict monotonicity of `M0` on the left edge `d_g = dgLo P`. -/
lemma M0_left_strictMono {P : Params} {x y : Pt}
    (hx : x.dg = dgLo P) (hy : y.dg = dgLo P) (hdb : x.db < y.db) :
    M0 P x < M0 P y := by
  have hp1x : p1 P x ≠ 0 := by
    rw [p1, hx]; linarith [dgLo_lt_dgHi P, min_le_left P.ag (1 - P.bg), show dgHi P = min P.ag (1 - P.bg) from rfl]
  have hp4x : p4 P x ≠ 0 := by
    rw [p4, hx]; linarith [dgLo_lt_dgHi P, min_le_right P.ag (1 - P.bg), show dgHi P = min P.ag (1 - P.bg) from rfl]
  have hp1y : p1 P y ≠ 0 := by
    rw [p1, hy]; linarith [dgLo_lt_dgHi P, min_le_left P.ag (1 - P.bg), show dgHi P = min P.ag (1 - P.bg) from rfl]
  have hp4y : p4 P y ≠ 0 := by
    rw [p4, hy]; linarith [dgLo_lt_dgHi P, min_le_right P.ag (1 - P.bg), show dgHi P = min P.ag (1 - P.bg) from rfl]
  unfold M0
  simp only [hp1x, hp4x, hp1y, hp4y, ↓reduceIte, zero_add, add_zero]
  rcases lt_trichotomy P.ag P.bg with hlt | heq | hgt
  · have hlo : dgLo P = 0 := max_eq_left (by linarith)
    have h2x : p2 P x = 0 := by unfold p2; linarith
    have h2y : p2 P y = 0 := by unfold p2; linarith
    have h3x : p3 P x ≠ 0 := by unfold p3; linarith
    have h3y : p3 P y ≠ 0 := by unfold p3; linarith
    simp [h2x, h2y, h3x, h3y, q2]; linarith
  · have hlo : dgLo P = 0 := by unfold dgLo; rw [heq, sub_self, max_self]
    have h2x : p2 P x = 0 := by unfold p2; linarith
    have h2y : p2 P y = 0 := by unfold p2; linarith
    have h3x : p3 P x = 0 := by unfold p3; linarith
    have h3y : p3 P y = 0 := by unfold p3; linarith
    simp [h2x, h2y, h3x, h3y, q2, q3]; linarith
  · have hlo : dgLo P = P.ag - P.bg := max_eq_right (by linarith)
    have h2x : p2 P x ≠ 0 := by unfold p2; linarith
    have h2y : p2 P y ≠ 0 := by unfold p2; linarith
    have h3x : p3 P x = 0 := by unfold p3; linarith
    have h3y : p3 P y = 0 := by unfold p3; linarith
    simp [h2x, h2y, h3x, h3y, q3]; linarith

/-- Strict antitonicity of `M0` on the right edge `d_g = dgHi P`. -/
lemma M0_right_strictAnti {P : Params} {x y : Pt}
    (hx : x.dg = dgHi P) (hy : y.dg = dgHi P) (hdb : x.db < y.db) :
    M0 P y < M0 P x := by
  have hp2x : p2 P x ≠ 0 := by
    rw [p2, hx]; linarith [dgLo_lt_dgHi P, le_max_left 0 (P.ag - P.bg), show dgLo P = max 0 (P.ag - P.bg) from rfl]
  have hp3x : p3 P x ≠ 0 := by
    rw [p3, hx]; linarith [dgLo_lt_dgHi P, le_max_right 0 (P.ag - P.bg), show dgLo P = max 0 (P.ag - P.bg) from rfl]
  have hp2y : p2 P y ≠ 0 := by
    rw [p2, hy]; linarith [dgLo_lt_dgHi P, le_max_left 0 (P.ag - P.bg), show dgLo P = max 0 (P.ag - P.bg) from rfl]
  have hp3y : p3 P y ≠ 0 := by
    rw [p3, hy]; linarith [dgLo_lt_dgHi P, le_max_right 0 (P.ag - P.bg), show dgLo P = max 0 (P.ag - P.bg) from rfl]
  unfold M0
  simp only [hp2x, hp3x, hp2y, hp3y, ↓reduceIte, add_zero]
  rcases lt_trichotomy (P.ag + P.bg) 1 with hlt | heq | hgt
  · have hhi : dgHi P = P.ag := min_eq_left (by linarith)
    have h1x : p1 P x = 0 := by unfold p1; linarith
    have h1y : p1 P y = 0 := by unfold p1; linarith
    have h4x : p4 P x ≠ 0 := by unfold p4; linarith
    have h4y : p4 P y ≠ 0 := by unfold p4; linarith
    simp [h1x, h1y, h4x, h4y, q1]; linarith
  · have hhi : dgHi P = P.ag := by unfold dgHi; rw [show 1 - P.bg = P.ag by linarith, min_self]
    have h1x : p1 P x = 0 := by unfold p1; linarith
    have h1y : p1 P y = 0 := by unfold p1; linarith
    have h4x : p4 P x = 0 := by unfold p4; linarith
    have h4y : p4 P y = 0 := by unfold p4; linarith
    simp [h1x, h1y, h4x, h4y, q1, q4]; linarith
  · have hhi : dgHi P = 1 - P.bg := min_eq_right (by linarith)
    have h1x : p1 P x ≠ 0 := by unfold p1; linarith
    have h1y : p1 P y ≠ 0 := by unfold p1; linarith
    have h4x : p4 P x = 0 := by unfold p4; linarith
    have h4y : p4 P y = 0 := by unfold p4; linarith
    simp [h1x, h1y, h4x, h4y, q4]; linarith

/-- Strict monotonicity of `M1` on the bottom edge `d_b = dbLo P`. -/
lemma M1_bot_strictMono {P : Params} {x y : Pt}
    (hx : x.db = dbLo P) (hy : y.db = dbLo P) (hdg : x.dg < y.dg) :
    M1 P x < M1 P y := by
  have hq1x : q1 P x ≠ 0 := by
    rw [q1, hx]; linarith [dbLo_lt_dbHi P, min_le_right P.ab (1 - P.bb), show dbHi P = min P.ab (1 - P.bb) from rfl]
  have hq4x : q4 P x ≠ 0 := by
    rw [q4, hx]; linarith [dbLo_lt_dbHi P, min_le_left P.ab (1 - P.bb), show dbHi P = min P.ab (1 - P.bb) from rfl]
  have hq1y : q1 P y ≠ 0 := by
    rw [q1, hy]; linarith [dbLo_lt_dbHi P, min_le_right P.ab (1 - P.bb), show dbHi P = min P.ab (1 - P.bb) from rfl]
  have hq4y : q4 P y ≠ 0 := by
    rw [q4, hy]; linarith [dbLo_lt_dbHi P, min_le_left P.ab (1 - P.bb), show dbHi P = min P.ab (1 - P.bb) from rfl]
  unfold M1
  simp only [hq1x, hq4x, hq1y, hq4y, ↓reduceIte, zero_add, add_zero]
  rcases lt_trichotomy P.ab P.bb with hlt | heq | hgt
  · have hlo : dbLo P = 0 := max_eq_left (by linarith)
    have h2x : q2 P x ≠ 0 := by unfold q2; linarith
    have h2y : q2 P y ≠ 0 := by unfold q2; linarith
    have h3x : q3 P x = 0 := by unfold q3; linarith
    have h3y : q3 P y = 0 := by unfold q3; linarith
    simp [h2x, h2y, h3x, h3y, p3]; linarith
  · have hlo : dbLo P = 0 := by unfold dbLo; rw [heq, sub_self, max_self]
    have h2x : q2 P x = 0 := by unfold q2; linarith
    have h2y : q2 P y = 0 := by unfold q2; linarith
    have h3x : q3 P x = 0 := by unfold q3; linarith
    have h3y : q3 P y = 0 := by unfold q3; linarith
    simp [h2x, h2y, h3x, h3y, p2, p3]; linarith
  · have hlo : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
    have h2x : q2 P x = 0 := by unfold q2; linarith
    have h2y : q2 P y = 0 := by unfold q2; linarith
    have h3x : q3 P x ≠ 0 := by unfold q3; linarith
    have h3y : q3 P y ≠ 0 := by unfold q3; linarith
    simp [h2x, h2y, h3x, h3y, p2]; linarith

/-- Strict antitonicity of `M1` on the top edge `d_b = dbHi P`. -/
lemma M1_top_strictAnti {P : Params} {x y : Pt}
    (hx : x.db = dbHi P) (hy : y.db = dbHi P) (hdg : x.dg < y.dg) :
    M1 P y < M1 P x := by
  have hq2x : q2 P x ≠ 0 := by
    rw [q2, hx]; linarith [dbLo_lt_dbHi P, le_max_right 0 (P.ab - P.bb), show dbLo P = max 0 (P.ab - P.bb) from rfl]
  have hq3x : q3 P x ≠ 0 := by
    rw [q3, hx]; linarith [dbLo_lt_dbHi P, le_max_left 0 (P.ab - P.bb), show dbLo P = max 0 (P.ab - P.bb) from rfl]
  have hq2y : q2 P y ≠ 0 := by
    rw [q2, hy]; linarith [dbLo_lt_dbHi P, le_max_right 0 (P.ab - P.bb), show dbLo P = max 0 (P.ab - P.bb) from rfl]
  have hq3y : q3 P y ≠ 0 := by
    rw [q3, hy]; linarith [dbLo_lt_dbHi P, le_max_left 0 (P.ab - P.bb), show dbLo P = max 0 (P.ab - P.bb) from rfl]
  unfold M1
  simp only [hq2x, hq3x, hq2y, hq3y, ↓reduceIte, add_zero]
  rcases lt_trichotomy (P.ab + P.bb) 1 with hlt | heq | hgt
  · have hhi : dbHi P = P.ab := min_eq_left (by linarith)
    have h1x : q1 P x ≠ 0 := by unfold q1; linarith
    have h1y : q1 P y ≠ 0 := by unfold q1; linarith
    have h4x : q4 P x = 0 := by unfold q4; linarith
    have h4y : q4 P y = 0 := by unfold q4; linarith
    simp [h1x, h1y, h4x, h4y, p4]; linarith
  · have hhi : dbHi P = P.ab := by unfold dbHi; rw [show 1 - P.bb = P.ab by linarith, min_self]
    have h1x : q1 P x = 0 := by unfold q1; linarith
    have h1y : q1 P y = 0 := by unfold q1; linarith
    have h4x : q4 P x = 0 := by unfold q4; linarith
    have h4y : q4 P y = 0 := by unfold q4; linarith
    simp [h1x, h1y, h4x, h4y, p1, p4]; linarith
  · have hhi : dbHi P = 1 - P.bb := min_eq_right (by linarith)
    have h1x : q1 P x = 0 := by unfold q1; linarith
    have h1y : q1 P y = 0 := by unfold q1; linarith
    have h4x : q4 P x ≠ 0 := by unfold q4; linarith
    have h4y : q4 P y ≠ 0 := by unfold q4; linarith
    simp [h1x, h1y, h4x, h4y, p1]; linarith

lemma M0_pos_of_L {P : Params} {x : Pt} (hx : Feasible P x) (hdg : x.dg = dgLo P) (hdb : dbLo P < x.db) :
    0 < M0 P x :=
  lt_of_le_of_lt (M0_nonneg (LL_feasible P)) (M0_left_strictMono rfl hdg hdb)

lemma M0_pos_of_R {P : Params} {x : Pt} (hx : Feasible P x) (hdg : x.dg = dgHi P) (hdb : x.db < dbHi P) :
    0 < M0 P x :=
  lt_of_le_of_lt (M0_nonneg (HH_feasible P)) (M0_right_strictAnti hdg rfl hdb)

lemma M1_pos_of_B {P : Params} {x : Pt} (hx : Feasible P x) (hdb : x.db = dbLo P) (hdg : dgLo P < x.dg) :
    0 < M1 P x :=
  lt_of_le_of_lt (M1_nonneg (LL_feasible P)) (M1_bot_strictMono rfl hdb hdg)

lemma M1_pos_of_T {P : Params} {x : Pt} (hx : Feasible P x) (hdb : x.db = dbHi P) (hdg : x.dg < dgHi P) :
    0 < M1 P x :=
  lt_of_le_of_lt (M1_nonneg (HH_feasible P)) (M1_top_strictAnti hdb rfl hdg)

lemma M0_HL_pos (P : Params) : 0 < M0 P (HL P) :=
  M0_pos_of_R (HL_feasible P) rfl (dbLo_lt_dbHi P)

lemma M1_HL_pos (P : Params) : 0 < M1 P (HL P) :=
  M1_pos_of_B (HL_feasible P) rfl (dgLo_lt_dgHi P)

lemma M0_LH_pos (P : Params) : 0 < M0 P (LH P) :=
  M0_pos_of_L (LH_feasible P) rfl (dbLo_lt_dbHi P)

lemma M1_LH_pos (P : Params) : 0 < M1 P (LH P) :=
  M1_pos_of_T (LH_feasible P) rfl (dgLo_lt_dgHi P)

/-! ## Section 4: Symmetries (expert exchange and state exchange) -/

def swapExperts (P : Params) : Params :=
  ⟨P.bg, P.bb, P.ag, P.ab, P.bg_pos, P.bg_lt, P.bb_pos, P.bb_lt,
   P.ag_pos, P.ag_lt, P.ab_pos, P.ab_lt, P.sumB, P.sumA⟩

def swapExpertsPt (P : Params) (x : Pt) : Pt :=
  ⟨x.dg + P.bg - P.ag, x.db + P.bb - P.ab⟩

lemma swapExperts_dgLo (P : Params) : dgLo (swapExperts P) = dgLo P + P.bg - P.ag := by
  unfold dgLo swapExperts
  rcases le_total P.ag P.bg with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma swapExperts_dgHi (P : Params) : dgHi (swapExperts P) = dgHi P + P.bg - P.ag := by
  unfold dgHi swapExperts
  rcases le_total (P.ag + P.bg) 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring

lemma swapExperts_dbLo (P : Params) : dbLo (swapExperts P) = dbLo P + P.bb - P.ab := by
  unfold dbLo swapExperts
  rcases le_total P.ab P.bb with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma swapExperts_dbHi (P : Params) : dbHi (swapExperts P) = dbHi P + P.bb - P.ab := by
  unfold dbHi swapExperts
  rcases le_total (P.ab + P.bb) 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring

lemma swapExperts_V (P : Params) (x : Pt) (t : ℝ) :
    V (swapExperts P) (swapExpertsPt P x) t = V P x t := by
  unfold V swapExperts swapExpertsPt p1 p2 p3 p4 q1 q2 q3 q4
  ring_nf

lemma swapExperts_LL (P : Params) : swapExpertsPt P (LL P) = LL (swapExperts P) := by
  ext <;> simp [swapExpertsPt, LL, swapExperts_dgLo, swapExperts_dbLo]

lemma swapExperts_HL (P : Params) : swapExpertsPt P (HL P) = HL (swapExperts P) := by
  ext <;> simp [swapExpertsPt, HL, swapExperts_dgHi, swapExperts_dbLo]

lemma swapExperts_LH (P : Params) : swapExpertsPt P (LH P) = LH (swapExperts P) := by
  ext <;> simp [swapExpertsPt, LH, swapExperts_dgLo, swapExperts_dbHi]

lemma swapExperts_strictDom (P : Params) (x y : Pt) :
    StrictDom (swapExperts P) (swapExpertsPt P x) (swapExpertsPt P y) ↔ StrictDom P x y := by
  simp [StrictDom, WeakDom, swapExperts_V]

def swapStates (P : Params) : Params :=
  ⟨P.ab, P.ag, P.bb, P.bg, P.ab_pos, P.ab_lt, P.ag_pos, P.ag_lt,
   P.bb_pos, P.bb_lt, P.bg_pos, P.bg_lt, by linarith [P.sumA], by linarith [P.sumB]⟩

def swapStatesPt (x : Pt) : Pt := ⟨x.db, x.dg⟩

lemma swapStates_dgLo (P : Params) : dgLo (swapStates P) = dbLo P := rfl
lemma swapStates_dgHi (P : Params) : dgHi (swapStates P) = dbHi P := rfl
lemma swapStates_dbLo (P : Params) : dbLo (swapStates P) = dgLo P := rfl
lemma swapStates_dbHi (P : Params) : dbHi (swapStates P) = dgHi P := rfl

lemma swapStates_feasible {P : Params} {x : Pt} :
    Feasible (swapStates P) (swapStatesPt x) ↔ Feasible P x := by
  unfold Feasible swapStatesPt
  rw [swapStates_dgLo, swapStates_dgHi, swapStates_dbLo, swapStates_dbHi]
  tauto

lemma swapStates_V_pos (P : Params) (x : Pt) {t : ℝ} (ht : 0 < t) :
    V (swapStates P) (swapStatesPt x) t = t * V P x (1 / t) := by
  unfold V swapStates swapStatesPt p1 p2 p3 p4 q1 q2 q3 q4
  have hterm : ∀ p q : ℝ, |q - t * p| = t * |p - (1 / t) * q| := fun p q => by
    have : q - t * p = -(t * (p - (1 / t) * q)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos ht]
  have h1 := hterm (P.ag - x.dg) (1 - P.bb - x.db)
  have h2 := hterm x.dg (P.bb - P.ab + x.db)
  have h3 := hterm (P.bg - P.ag + x.dg) x.db
  have h4 := hterm (1 - P.bg - x.dg) (P.ab - x.db)
  linarith

lemma swapStates_HL (P : Params) : swapStatesPt (HL P) = LH (swapStates P) := rfl
lemma swapStates_LH (P : Params) : swapStatesPt (LH P) = HL (swapStates P) := rfl

lemma swapStates_strictDom {P : Params} {x y : Pt}
    (hx : Feasible P x) (hy : Feasible P y) :
    StrictDom (swapStates P) (swapStatesPt x) (swapStatesPt y) ↔ StrictDom P x y := by
  constructor
  · intro ⟨hw, t0, ht0, hlt⟩
    refine ⟨weakDom_of_pos hx hy fun t ht => ?_, ?_⟩
    · have := hw (1 / t) (by positivity)
      rw [swapStates_V_pos P y (by positivity), swapStates_V_pos P x (by positivity)] at this
      have h1 : 1 / (1 / t) = t := one_div_one_div t
      rw [h1] at this
      nlinarith [show 0 < 1 / t by positivity]
    · by_cases ht0' : t0 = 0
      · exfalso
        have hx' := swapStates_feasible.mpr hx
        have hy' := swapStates_feasible.mpr hy
        rw [ht0', V_zero_eq_one hx', V_zero_eq_one hy'] at hlt
        exact lt_irrefl _ hlt
      · have hp0 : 0 < t0 := lt_of_le_of_ne ht0 (Ne.symm ht0')
        refine ⟨1 / t0, by positivity, ?_⟩
        rw [swapStates_V_pos P y hp0, swapStates_V_pos P x hp0] at hlt
        nlinarith
  · intro ⟨hw, t0, ht0, hlt⟩
    have hx' := swapStates_feasible.mpr hx
    have hy' := swapStates_feasible.mpr hy
    refine ⟨weakDom_of_pos hx' hy' fun t ht => ?_, ?_⟩
    · rw [swapStates_V_pos P y ht, swapStates_V_pos P x ht]
      exact mul_le_mul_of_nonneg_left (hw (1 / t) (by positivity)) (le_of_lt ht)
    · by_cases ht0' : t0 = 0
      · exfalso; rw [ht0', V_zero_eq_one hx, V_zero_eq_one hy] at hlt; exact lt_irrefl _ hlt
      · have hp0 : 0 < t0 := lt_of_le_of_ne ht0 (Ne.symm ht0')
        refine ⟨1 / t0, by positivity, ?_⟩
        rw [swapStates_V_pos P y (by positivity), swapStates_V_pos P x (by positivity)]
        rw [one_div_one_div]
        exact mul_lt_mul_of_pos_left hlt (by positivity)

/-! ## Section 5: Corner lemmas (Lemmas 3, 4, 5) -/

/-- Lemma 4 (SE convexity monotonicity). -/
lemma lemma4_SE {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (hdg : x.dg ≤ y.dg) (hdb : y.db ≤ x.db) (h : StrictDom P y x) :
    StrictDom P (HL P) x := by
  have hne : x.dg < y.dg ∨ y.db < x.db := by
    by_contra hcon
    push Not at hcon
    have heq : y = x := by ext <;> linarith
    rcases h.2 with ⟨t, _, hlt⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hw : WeakDom P (HL P) x := weakDom_of_pos (HL_feasible P) hx fun t ht => by
    have hz1 : zVal x t ≤ zVal y t := by unfold zVal; nlinarith
    have hz2 : zVal y t ≤ zVal (HL P) t := z_le_HL hy (le_of_lt ht)
    have hv := h.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (HL P) t]
    rcases eq_or_lt_of_le hz1 with heq | hlt
    · exfalso; unfold zVal at heq
      rcases hne with h1 | h2 <;> nlinarith
    · exact le_trans hv (f4_strict_convex_right hlt hz2 hv)
  refine ⟨hw, ?_⟩
  rcases h.2 with ⟨t, ht, hlt⟩
  refine ⟨t, ht, ?_⟩
  have hz1 : zVal x t ≤ zVal y t := by unfold zVal; nlinarith
  have hz2 : zVal y t ≤ zVal (HL P) t := z_le_HL hy ht
  have hv := h.1 t ht
  rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv hlt
  rw [V_eq_f4 P x t, V_eq_f4 P (HL P) t]
  rcases eq_or_lt_of_le hz1 with heq | h1
  · exfalso; rw [heq] at hlt; exact lt_irrefl _ hlt
  · exact lt_of_lt_of_le hlt (f4_strict_convex_right h1 hz2 hv)

/-- Lemma 4 (NW convexity monotonicity). -/
lemma lemma4_NW {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (hdg : y.dg ≤ x.dg) (hdb : x.db ≤ y.db) (h : StrictDom P y x) :
    StrictDom P (LH P) x := by
  have hne : y.dg < x.dg ∨ x.db < y.db := by
    by_contra hcon
    push Not at hcon
    have heq : y = x := by ext <;> linarith
    rcases h.2 with ⟨t, _, hlt⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hw : WeakDom P (LH P) x := weakDom_of_pos (LH_feasible P) hx fun t ht => by
    have hz1 : zVal (LH P) t ≤ zVal y t := z_LH_le hy (le_of_lt ht)
    have hz2 : zVal y t ≤ zVal x t := by unfold zVal; nlinarith
    have hv := h.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (LH P) t]
    rcases eq_or_lt_of_le hz2 with heq | hlt
    · exfalso; unfold zVal at heq
      rcases hne with h1 | h2 <;> nlinarith
    · exact le_trans hv (f4_strict_convex_left hz1 hlt hv)
  refine ⟨hw, ?_⟩
  rcases h.2 with ⟨t, ht, hlt⟩
  refine ⟨t, ht, ?_⟩
  have hz1 : zVal (LH P) t ≤ zVal y t := z_LH_le hy ht
  have hz2 : zVal y t ≤ zVal x t := by unfold zVal; nlinarith
  have hv := h.1 t ht
  rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv hlt
  rw [V_eq_f4 P x t, V_eq_f4 P (LH P) t]
  rcases eq_or_lt_of_le hz2 with heq | h2
  · exfalso; rw [heq] at hlt; exact lt_irrefl _ hlt
  · exact lt_of_lt_of_le hlt (f4_strict_convex_left hz1 h2 hv)

/-- Continuity of `t ↦ V P x t`. -/
lemma V_continuous (P : Params) (x : Pt) : Continuous (V P x) := by
  unfold V; fun_prop

/-- Helper: `|p - t q|` is convex in `t`. -/
lemma abs_affine_convex (p q a b t : ℝ) (ha : a ≤ t) (hb : t ≤ b) (hab : a < b) :
    let s := (b - t) / (b - a)
    |p - t * q| ≤ s * |p - a * q| + (1 - s) * |p - b * q| := by
  intro s
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have ht : t = s * a + (1 - s) * b := by dsimp [s]; field_simp; ring
  have heq : p - t * q = s * (p - a * q) + (1 - s) * (p - b * q) := by rw [ht]; ring
  rw [heq]
  calc |s * (p - a * q) + (1 - s) * (p - b * q)|
      ≤ |s * (p - a * q)| + |(1 - s) * (p - b * q)| := abs_add_le _ _
    _ = s * |p - a * q| + (1 - s) * |p - b * q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hs1]

/-- Helper: if `p - t * q` does not change sign on `[a, b]`, `|p - t * q|` is affine on `[a, b]`. -/
lemma abs_affine_linear {p q a b t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b)
    (hnokink : 0 < p → 0 < q → p / q ≤ a ∨ b ≤ p / q) :
    let s := (b - t) / (b - a)
    |p - t * q| = s * |p - a * q| + (1 - s) * |p - b * q| := by
  intro s
  have ht : t = s * a + (1 - s) * b := by dsimp [s]; field_simp; ring
  have heq : p - t * q = s * (p - a * q) + (1 - s) * (p - b * q) := by rw [ht]; ring
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  by_cases hp0 : p = 0
  · subst hp0
    have hta : 0 ≤ a * q := mul_nonneg ha hq
    have htt : 0 ≤ t * q := mul_nonneg (by linarith) hq
    have htb' : 0 ≤ b * q := mul_nonneg (by linarith) hq
    simp only [zero_sub, abs_neg]
    rw [abs_of_nonneg htt, abs_of_nonneg hta, abs_of_nonneg htb', ht]; ring
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    by_cases hq0 : q = 0
    · subst hq0; simp only [mul_zero, sub_zero, abs_of_nonneg hp]; ring
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      rcases hnokink hp_pos hq_pos with hle | hge
      · have ha0 : p - a * q ≤ 0 := by linarith [(div_le_iff₀ hq_pos).mp hle]
        have ht0 : p - t * q ≤ 0 := by nlinarith
        have hb0 : p - b * q ≤ 0 := by nlinarith
        rw [abs_of_nonpos ht0, abs_of_nonpos ha0, abs_of_nonpos hb0, heq]; ring
      · have hb0 : 0 ≤ p - b * q := by linarith [(le_div_iff₀ hq_pos).mp hge]
        have ht0 : 0 ≤ p - t * q := by nlinarith
        have ha0 : 0 ≤ p - a * q := by nlinarith
        rw [abs_of_nonneg ht0, abs_of_nonneg ha0, abs_of_nonneg hb0, heq]

/-- If `x` has no positive finite kink strictly inside `(a, b)`, then `V y ≤ V x` at `a, b`
implies `V y t ≤ V x t` for all `t ∈ [a, b]`. -/
lemma V_le_on_interval {P : Params} {x y : Pt} (hx : Feasible P x)
    {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hva : V P y a ≤ V P x a) (hvb : V P y b ≤ V P x b)
    (hnokink : ∀ k : Fin 4, 0 < pCoord P x k → 0 < qCoord P x k →
      pCoord P x k / qCoord P x k ≤ a ∨ b ≤ pCoord P x k / qCoord P x k) :
    V P y t ≤ V P x t := by
  rcases eq_or_lt_of_le hat with rfl | hat'
  · exact hva
  rcases eq_or_lt_of_le htb with rfl | htb'
  · exact hvb
  have hab : a < b := lt_trans hat' htb'
  set s := (b - t) / (b - a)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hVy : V P y t ≤ s * V P y a + (1 - s) * V P y b := by
    unfold V
    linarith [abs_affine_convex (p1 P y) (q1 P y) a b t (le_of_lt hat') (le_of_lt htb') hab,
              abs_affine_convex (p2 P y) (q2 P y) a b t (le_of_lt hat') (le_of_lt htb') hab,
              abs_affine_convex (p3 P y) (q3 P y) a b t (le_of_lt hat') (le_of_lt htb') hab,
              abs_affine_convex (p4 P y) (q4 P y) a b t (le_of_lt hat') (le_of_lt htb') hab]
  have hVx : V P x t = s * V P x a + (1 - s) * V P x b := by
    unfold V
    rw [abs_affine_linear (p1_nonneg hx) (q1_nonneg hx) ha hat htb hab (hnokink 0),
        abs_affine_linear (p2_nonneg hx) (q2_nonneg hx) ha hat htb hab (hnokink 1),
        abs_affine_linear (p3_nonneg hx) (q3_nonneg hx) ha hat htb hab (hnokink 2),
        abs_affine_linear (p4_nonneg hx) (q4_nonneg hx) ha hat htb hab (hnokink 3)]
    ring
  rw [hVx]
  nlinarith

/-- The finite set of positive finite kinks of `x`. -/
noncomputable def kinkSet (P : Params) (x : Pt) : Finset ℝ :=
  (Finset.univ.filter fun k : Fin 4 => 0 < pCoord P x k ∧ 0 < qCoord P x k).image
    (fun k => pCoord P x k / qCoord P x k)

lemma mem_kinkSet {P : Params} {x : Pt} {r : ℝ} :
    r ∈ kinkSet P x ↔ ∃ k : Fin 4, 0 < pCoord P x k ∧ 0 < qCoord P x k ∧
      pCoord P x k / qCoord P x k = r := by
  simp [kinkSet, and_assoc]

/-- Finite kink characterization: `WeakDom` is equivalent to `WeakDomExplicit`. -/
theorem weakDom_iff_explicit {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y) :
    WeakDom P x y ↔ WeakDomExplicit P x y := by
  constructor
  · intro h
    refine ⟨M0_le_of_weakDom hx hy h, M1_le_of_weakDom hx hy h, fun k hp hq => ?_⟩
    exact h _ (le_of_lt (div_pos hp hq))
  · rintro ⟨hM0, hM1, hkinks⟩ t ht
    set S := kinkSet P x
    set Sle := S.filter (· ≤ t)
    set Sgt := S.filter (t < ·)
    have hV_kink : ∀ r ∈ S, V P y r ≤ V P x r := fun r hr => by
      obtain ⟨k, hp, hq, rfl⟩ := mem_kinkSet.mp hr
      exact hkinks k hp hq
    obtain ⟨Tx, hTx, hVx_inf⟩ := V_eq_near_infty hx
    obtain ⟨Ty, hTy, hVy_inf⟩ := V_eq_near_infty hy
    have hV_zero : V P y 0 ≤ V P x 0 := by rw [V_zero_eq_one hx, V_zero_eq_one hy]
    by_cases hle_ne : Sle.Nonempty
    · set a := Sle.max' hle_ne
      have ha_mem : a ∈ S := (Finset.mem_filter.mp (Finset.max'_mem Sle hle_ne)).1
      have ha_le : a ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Sle hle_ne)).2
      have ha_nn : 0 ≤ a := by
        obtain ⟨k, hp, hq, heq⟩ := mem_kinkSet.mp ha_mem
        rw [← heq]; exact le_of_lt (div_pos hp hq)
      by_cases hgt_ne : Sgt.Nonempty
      · set b := Sgt.min' hgt_ne
        have hb_mem : b ∈ S := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt_ne)).1
        have hb_gt : t < b := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt_ne)).2
        exact V_le_on_interval hx ha_nn ha_le (le_of_lt hb_gt) (hV_kink a ha_mem) (hV_kink b hb_mem)
          fun k hp hq => by
            set r := pCoord P x k / qCoord P x k
            have hrS : r ∈ S := mem_kinkSet.mpr ⟨k, hp, hq, rfl⟩
            by_cases hrt : r ≤ t
            · exact Or.inl (Finset.le_max' Sle r (Finset.mem_filter.mpr ⟨hrS, hrt⟩))
            · exact Or.inr (Finset.min'_le Sgt r (Finset.mem_filter.mpr ⟨hrS, lt_of_not_ge hrt⟩))
      · rw [Finset.not_nonempty_iff_eq_empty] at hgt_ne
        set T := max (max t Tx) Ty
        have htT : t ≤ T := le_trans (le_max_left t Tx) (le_max_left _ Ty)
        have hVT : V P y T ≤ V P x T := by
          rw [hVx_inf T (le_trans (le_max_right t Tx) (le_max_left _ Ty)),
              hVy_inf T (le_max_right _ Ty)]
          linarith
        exact V_le_on_interval hx ha_nn ha_le htT (hV_kink a ha_mem) hVT
          fun k hp hq => by
            set r := pCoord P x k / qCoord P x k
            have hrS : r ∈ S := mem_kinkSet.mpr ⟨k, hp, hq, rfl⟩
            have hrt : r ≤ t := by
              by_contra hcon
              have : r ∈ Sgt := Finset.mem_filter.mpr ⟨hrS, lt_of_not_ge hcon⟩
              simp [hgt_ne] at this
            exact Or.inl (Finset.le_max' Sle r (Finset.mem_filter.mpr ⟨hrS, hrt⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hle_ne
      by_cases hgt_ne : Sgt.Nonempty
      · set b := Sgt.min' hgt_ne
        have hb_mem : b ∈ S := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt_ne)).1
        have hb_gt : t < b := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt_ne)).2
        exact V_le_on_interval hx le_rfl ht (le_of_lt hb_gt) hV_zero (hV_kink b hb_mem)
          fun k hp hq => by
            set r := pCoord P x k / qCoord P x k
            have hrS : r ∈ S := mem_kinkSet.mpr ⟨k, hp, hq, rfl⟩
            have hrt : t < r := by
              by_contra hcon
              have : r ∈ Sle := Finset.mem_filter.mpr ⟨hrS, le_of_not_gt hcon⟩
              simp [hle_ne] at this
            exact Or.inr (Finset.min'_le Sgt r (Finset.mem_filter.mpr ⟨hrS, hrt⟩))
      · rw [Finset.not_nonempty_iff_eq_empty] at hgt_ne
        set T := max (max t Tx) Ty
        have htT : t ≤ T := le_trans (le_max_left t Tx) (le_max_left _ Ty)
        have hVT : V P y T ≤ V P x T := by
          rw [hVx_inf T (le_trans (le_max_right t Tx) (le_max_left _ Ty)),
              hVy_inf T (le_max_right _ Ty)]
          linarith
        exact V_le_on_interval hx le_rfl ht htT hV_zero hVT
          fun k hp hq => by
            set r := pCoord P x k / qCoord P x k
            have hrS : r ∈ S := mem_kinkSet.mpr ⟨k, hp, hq, rfl⟩
            by_cases hrt : r ≤ t
            · have : r ∈ Sle := Finset.mem_filter.mpr ⟨hrS, hrt⟩
              simp [hle_ne] at this
            · have : r ∈ Sgt := Finset.mem_filter.mpr ⟨hrS, lt_of_not_ge hrt⟩
              simp [hgt_ne] at this

/-- Finite kink characterization: `StrictDom` is equivalent to `StrictDomExplicit`. -/
theorem strictDom_iff_explicit {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y) :
    StrictDom P x y ↔ StrictDomExplicit P x y := by
  constructor
  · rintro ⟨hw, t0, ht0, hlt⟩
    have hwE := (weakDom_iff_explicit hx hy).mp hw
    refine ⟨hwE, ?_⟩
    by_contra hno
    push Not at hno
    have hrevE : WeakDomExplicit P y x := ⟨hno.1, hno.2.1, hno.2.2⟩
    have hrev := (weakDom_iff_explicit hy hx).mpr hrevE
    linarith [hrev t0 ht0]
  · rintro ⟨hwE, hstrict⟩
    have hw := (weakDom_iff_explicit hx hy).mpr hwE
    rcases hstrict with hM0 | hM1 | ⟨k, hp, hq, hlt⟩
    · exact strictDom_of_M0_lt hx hy hw hM0
    · exact strictDom_of_M1_lt hx hy hw hM1
    · exact ⟨hw, pCoord P y k / qCoord P y k, le_of_lt (div_pos hp hq), hlt⟩

/-- Lemma 3: if `α_g + β_g ≤ 1`, then `HL` strictly dominates `HH`. -/
lemma lemma3_HL_HH {P : Params} (hsum : P.ag + P.bg ≤ 1) :
    StrictDom P (HL P) (HH P) := by
  have hdgHi : dgHi P = P.ag := min_eq_left (by linarith)
  have hdbHi : dbHi P = 1 - P.bb := min_eq_right (by linarith [P.sumA, P.sumB])
  have hDelta : 0 < dbHi P - dbLo P := sub_pos.mpr (dbLo_lt_dbHi P)
  have hM0 : M0 P (HH P) < M0 P (HL P) := M0_right_strictAnti rfl rfl (dbLo_lt_dbHi P)
  have hM1 : M1 P (HH P) < M1 P (HL P) := by
    have hq1 : q1 P (HH P) = 0 := by unfold q1 HH; rw [hdbHi]; ring
    have hp1 : p1 P (HH P) = 0 := by unfold p1 HH; rw [hdgHi]; ring
    have hq2 : q2 P (HH P) ≠ 0 := by unfold q2 HH; rw [hdbHi]; linarith [P.ab_lt]
    have hq3 : q3 P (HH P) ≠ 0 := by unfold q3 HH; rw [hdbHi]; linarith [P.bb_lt]
    have hq4 : q4 P (HH P) ≠ 0 := by unfold q4 HH; rw [hdbHi]; linarith [P.sumA, P.sumB]
    have hM1_HH : M1 P (HH P) = 0 := by
      unfold M1; simp only [hq1, hp1, hq2, hq3, hq4, ↓reduceIte, zero_add, add_zero]
    rw [hM1_HH]
    exact M1_HL_pos P
  rw [strictDom_iff_explicit (HL_feasible P) (HH_feasible P)]
  refine ⟨⟨le_of_lt hM0, le_of_lt hM1, fun k hp hq => ?_⟩, Or.inl hM0⟩
  set t := pCoord P (HL P) k / qCoord P (HL P) k
  have ht_pos : 0 < t := div_pos hp hq
  set Δ := dbHi P - dbLo P
  have hp1_0 : p1 P (HL P) = 0 := by unfold p1 HL; rw [hdgHi]; ring
  have hq1_HH : q1 P (HH P) = 0 := by unfold q1 HH; rw [hdbHi]; ring
  have hp1_HH : p1 P (HH P) = 0 := by unfold p1 HH; rw [hdgHi]; ring
  have hp2_eq : p2 P (HL P) = P.ag := by unfold p2 HL; rw [hdgHi]
  have hp3_eq : p3 P (HL P) = P.bg := by unfold p3 HL; rw [hdgHi]; ring
  have hp4_eq : p4 P (HL P) = 1 - P.ag - P.bg := by unfold p4 HL; rw [hdgHi]; ring
  have hp2_HH : p2 P (HH P) = P.ag := by unfold p2 HH; rw [hdgHi]
  have hp3_HH : p3 P (HH P) = P.bg := by unfold p3 HH; rw [hdgHi]; ring
  have hp4_HH : p4 P (HH P) = 1 - P.ag - P.bg := by unfold p4 HH; rw [hdgHi]; ring
  have hq1_HL : q1 P (HL P) = Δ := by unfold q1 HL; dsimp [Δ]; rw [hdbHi]
  rcases le_total P.ab P.bb with hle | hgt
  · have hdbLo : dbLo P = 0 := max_eq_left (by linarith)
    have hΔ_eq : Δ = 1 - P.bb := by dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq3_HL : q3 P (HL P) = 0 := by unfold q3 HL; rw [hdbLo]
    have hq2_HL : q2 P (HL P) = P.bb - P.ab := by unfold q2 HL; rw [hdbLo]; ring
    have hq4_HL : q4 P (HL P) = P.ab := by unfold q4 HL; rw [hdbLo]; ring
    have hq2_HH : q2 P (HH P) = P.bb - P.ab + Δ := by unfold q2 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq3_HH : q3 P (HH P) = Δ := by unfold q3 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq4_HH : q4 P (HH P) = P.ab - Δ := by unfold q4 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hV_HL : V P (HL P) t = t * Δ + |P.ag - t * (P.bb - P.ab)| + P.bg + |1 - P.ag - P.bg - t * P.ab| := by
      unfold V
      rw [hp1_0, hq1_HL, hp2_eq, hq2_HL, hp3_eq, hq3_HL, hp4_eq, hq4_HL]
      simp [abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta)), abs_of_pos P.bg_pos]
    have hV_HH : V P (HH P) t = |P.ag - t * (P.bb - P.ab) - t * Δ| + |P.bg - t * Δ| + |1 - P.ag - P.bg - t * P.ab + t * Δ| := by
      unfold V
      rw [hp1_HH, hq1_HH, hp2_HH, hq2_HH, hp3_HH, hq3_HH, hp4_HH, hq4_HH]
      have h1 : P.ag - t * (P.bb - P.ab + Δ) = P.ag - t * (P.bb - P.ab) - t * Δ := by ring
      have h2 : 1 - P.ag - P.bg - t * (P.ab - Δ) = 1 - P.ag - P.bg - t * P.ab + t * Δ := by ring
      simp [h1, h2]
    rw [hV_HL, hV_HH]
    fin_cases k
    · simp [pCoord, hp1_0] at hp
    · -- k = 1: t = ag / (bb - ab)
      have hq2_pos : 0 < P.bb - P.ab := by simpa [qCoord, hq2_HL] using hq
      have ht_eq : t * (P.bb - P.ab) = P.ag := by
        have : t = P.ag / (P.bb - P.ab) := by simp [t, pCoord, qCoord, hp2_eq, hq2_HL]
        rw [this]; field_simp
      rw [ht_eq, sub_self, abs_zero, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))]
      by_cases h3 : t * Δ ≤ P.bg
      · rw [abs_of_nonneg (by linarith : 0 ≤ P.bg - t * Δ)]
        have hdiff := abs_add_le (1 - P.ag - P.bg - t * P.ab) (t * Δ)
        rw [abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))] at hdiff
        linarith
      · push Not at h3
        have ht_gt_one : 1 < t := by
          have : t * (1 - P.bb) > P.bg := by rwa [← hΔ_eq]
          have h1bb : 0 < 1 - P.bb := by linarith [P.bb_lt]
          nlinarith [P.sumB]
        have h4_neg : 1 - P.ag - P.bg - t * P.ab + t * Δ ≤ 0 := by
          rw [hΔ_eq]
          have hpos : 0 < P.ab + P.bb - 1 := by linarith [P.sumA, P.sumB]
          have hlt : 1 - P.ag - P.bg < P.ab + P.bb - 1 := by linarith [P.sumA, P.sumB]
          have : 1 - P.ag - P.bg < t * (P.ab + P.bb - 1) := lt_trans hlt (by nlinarith)
          linarith
        rw [abs_of_neg (by linarith : P.bg - t * Δ < 0), abs_of_nonpos h4_neg,
            abs_of_neg (by linarith [mul_pos ht_pos hDelta] : 1 - P.ag - P.bg - t * P.ab < 0)]
        linarith [P.bg_pos]
    · simp [qCoord, hq3_HL] at hq
    · -- k = 3: t = (1 - ag - bg) / ab
      have ht_eq : t * P.ab = 1 - P.ag - P.bg := by
        have : t = (1 - P.ag - P.bg) / P.ab := by simp [t, pCoord, qCoord, hp4_eq, hq4_HL]
        rw [this]; exact div_mul_cancel₀ _ (ne_of_gt P.ab_pos)
      have ht_lt_one : t < 1 := by
        have hlt : 1 - P.ag - P.bg < P.ab := by linarith [P.sumA, P.bg_pos]
        exact (div_lt_one P.ab_pos).mpr hlt |> fun h => by
          have : t = (1 - P.ag - P.bg) / P.ab := by simp [t, pCoord, qCoord, hp4_eq, hq4_HL]
          rwa [this]
      have h3_pos : 0 ≤ P.bg - t * Δ := by
        rw [hΔ_eq]
        have h1 : t * (1 - P.bb) < 1 - P.bb := by
          exact mul_lt_of_lt_one_left (by linarith [P.bb_lt]) ht_lt_one
        linarith [P.sumB]
      rw [ht_eq, sub_self, abs_zero, zero_add,
          abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta)),
          abs_of_nonneg h3_pos]
      have htri := abs_sub_abs_le_abs_sub (P.ag - t * (P.bb - P.ab) - t * Δ) (P.ag - t * (P.bb - P.ab))
      rw [show P.ag - t * (P.bb - P.ab) - t * Δ - (P.ag - t * (P.bb - P.ab)) = -(t * Δ) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))] at htri
      linarith
  · -- Subcase ab > bb (swap signals 2 <-> 3, (ag,ab) <-> (bg,bb))
    have hdbLo : dbLo P = P.ab - P.bb := max_eq_right (by linarith)
    have hΔ_eq : Δ = 1 - P.ab := by dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq2_HL : q2 P (HL P) = 0 := by unfold q2 HL; rw [hdbLo]; ring
    have hq3_HL : q3 P (HL P) = P.ab - P.bb := by unfold q3 HL; rw [hdbLo]
    have hq4_HL : q4 P (HL P) = P.bb := by unfold q4 HL; rw [hdbLo]; ring
    have hq2_HH : q2 P (HH P) = Δ := by unfold q2 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq3_HH : q3 P (HH P) = P.ab - P.bb + Δ := by unfold q3 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hq4_HH : q4 P (HH P) = P.bb - Δ := by unfold q4 HH; dsimp [Δ]; rw [hdbHi, hdbLo]; ring
    have hV_HL : V P (HL P) t = t * Δ + P.ag + |P.bg - t * (P.ab - P.bb)| + |1 - P.ag - P.bg - t * P.bb| := by
      unfold V
      rw [hp1_0, hq1_HL, hp2_eq, hq2_HL, hp3_eq, hq3_HL, hp4_eq, hq4_HL]
      simp [abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta)), abs_of_pos P.ag_pos]
    have hV_HH : V P (HH P) t = |P.ag - t * Δ| + |P.bg - t * (P.ab - P.bb) - t * Δ| + |1 - P.ag - P.bg - t * P.bb + t * Δ| := by
      unfold V
      rw [hp1_HH, hq1_HH, hp2_HH, hq2_HH, hp3_HH, hq3_HH, hp4_HH, hq4_HH]
      have h1 : P.bg - t * (P.ab - P.bb + Δ) = P.bg - t * (P.ab - P.bb) - t * Δ := by ring
      have h2 : 1 - P.ag - P.bg - t * (P.bb - Δ) = 1 - P.ag - P.bg - t * P.bb + t * Δ := by ring
      simp [h1, h2]
    rw [hV_HL, hV_HH]
    fin_cases k
    · simp [pCoord, hp1_0] at hp
    · simp [qCoord, hq2_HL] at hq
    · -- k = 2: t = bg / (ab - bb)
      have hq3_pos : 0 < P.ab - P.bb := by simpa [qCoord, hq3_HL] using hq
      have ht_eq : t * (P.ab - P.bb) = P.bg := by
        have : t = P.bg / (P.ab - P.bb) := by simp [t, pCoord, qCoord, hp3_eq, hq3_HL]
        rw [this]; field_simp
      rw [ht_eq, sub_self, abs_zero, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))]
      by_cases h3 : t * Δ ≤ P.ag
      · rw [abs_of_nonneg (by linarith : 0 ≤ P.ag - t * Δ)]
        have hdiff := abs_add_le (1 - P.ag - P.bg - t * P.bb) (t * Δ)
        rw [abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))] at hdiff
        linarith
      · push Not at h3
        have ht_gt_one : 1 < t := by
          have h1 : P.ag < t * (1 - P.ab) := by rwa [← hΔ_eq]
          have h2 : 1 - P.ab < P.ag := by linarith [P.sumA]
          have h1ab : 0 < 1 - P.ab := by linarith [P.ab_lt]
          have h3' : 1 - P.ab < t * (1 - P.ab) := lt_trans h2 h1
          exact (lt_mul_iff_one_lt_left h1ab).mp (by linarith)
        have h4_neg : 1 - P.ag - P.bg - t * P.bb + t * Δ ≤ 0 := by
          rw [hΔ_eq]
          have hpos : 0 < P.ab + P.bb - 1 := by linarith [P.sumA, P.sumB]
          have hlt : 1 - P.ag - P.bg < P.ab + P.bb - 1 := by linarith [P.sumA, P.sumB]
          have hmul : P.ab + P.bb - 1 < t * (P.ab + P.bb - 1) :=
            lt_mul_of_one_lt_left hpos ht_gt_one
          linarith
        rw [abs_of_neg (by linarith : P.ag - t * Δ < 0), abs_of_nonpos h4_neg,
            abs_of_neg (by linarith [mul_pos ht_pos hDelta] : 1 - P.ag - P.bg - t * P.bb < 0)]
        linarith [P.ag_pos]
    · -- k = 3: t = (1 - ag - bg) / bb
      have ht_eq : t * P.bb = 1 - P.ag - P.bg := by
        have : t = (1 - P.ag - P.bg) / P.bb := by simp [t, pCoord, qCoord, hp4_eq, hq4_HL]
        rw [this]; exact div_mul_cancel₀ _ (ne_of_gt P.bb_pos)
      have ht_lt_one : t < 1 := by
        have hlt : 1 - P.ag - P.bg < P.bb := by linarith [P.sumB, P.ag_pos]
        exact (div_lt_one P.bb_pos).mpr hlt |> fun h => by
          have : t = (1 - P.ag - P.bg) / P.bb := by simp [t, pCoord, qCoord, hp4_eq, hq4_HL]
          rwa [this]
      have h3_pos : 0 ≤ P.ag - t * Δ := by
        rw [hΔ_eq]
        have h1 : t * (1 - P.ab) < 1 - P.ab :=
          mul_lt_of_lt_one_left (by linarith [P.ab_lt]) ht_lt_one
        linarith [P.sumA]
      rw [ht_eq, sub_self, abs_zero, zero_add,
          abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta)),
          abs_of_nonneg h3_pos]
      have htri := abs_sub_abs_le_abs_sub (P.bg - t * (P.ab - P.bb) - t * Δ) (P.bg - t * (P.ab - P.bb))
      rw [show P.bg - t * (P.ab - P.bb) - t * Δ - (P.bg - t * (P.ab - P.bb)) = -(t * Δ) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hDelta))] at htri
      linarith

/-- Lemma 3 (state exchange): if `α_b + β_b ≤ 1`, then `LH` strictly dominates `HH`. -/
lemma lemma3_LH_HH {P : Params} (hsum : P.ab + P.bb ≤ 1) :
    StrictDom P (LH P) (HH P) := by
  have h := @lemma3_HL_HH (swapStates P) hsum
  exact (swapStates_strictDom (LH_feasible P) (HH_feasible P)).mp h

/-- Helper for Lemma 5 assuming `α_g ≥ β_g` and `α_b ≤ β_b`. -/
private lemma lemma5_LL_norm {P : Params} (hg : P.bg ≤ P.ag) (hb : P.ab ≤ P.bb) :
    StrictDom P (HL P) (LL P) ∨ StrictDom P (LH P) (LL P) := by
  by_contra h
  push Not at h
  have hM1 : M1 P (LL P) < M1 P (HL P) := M1_bot_strictMono rfl rfl (dgLo_lt_dgHi P)
  have hM0 : M0 P (LL P) < M0 P (LH P) := M0_left_strictMono rfl rfl (dbLo_lt_dbHi P)
  have hbadR : ∃ t2 > 0, V P (HL P) t2 < V P (LL P) t2 := by
    by_contra hno; push Not at hno
    exact h.1 (strictDom_of_M1_lt (HL_feasible P) (LL_feasible P)
      (weakDom_of_pos (HL_feasible P) (LL_feasible P) hno) hM1)
  have hbadL : ∃ t1 > 0, V P (LH P) t1 < V P (LL P) t1 := by
    by_contra hno; push Not at hno
    exact h.2 (strictDom_of_M0_lt (LH_feasible P) (LL_feasible P)
      (weakDom_of_pos (LH_feasible P) (LL_feasible P) hno) hM0)
  obtain ⟨t2, ht2_pos, hlt2⟩ := hbadR
  obtain ⟨t1, ht1_pos, hlt1⟩ := hbadL
  have hdgLo : dgLo P = P.ag - P.bg := max_eq_right (by linarith)
  have hdbLo : dbLo P = 0 := max_eq_left (by linarith)
  have hc3_eq : ∀ t : ℝ, c3 P t = zVal (LL P) t := fun t => by
    unfold c3 zVal LL; rw [hdgLo, hdbLo]; ring
  rw [V_eq_f4 P (HL P) t2, V_eq_f4 P (LL P) t2] at hlt2
  rw [V_eq_f4 P (LH P) t1, V_eq_f4 P (LL P) t1] at hlt1
  have h3gt := three_gt_of_f4_lt_right (z_le_HL (LL_feasible P) (le_of_lt ht2_pos)) hlt2
  have h3lt := three_lt_of_f4_lt_left (z_LH_le (LL_feasible P) (le_of_lt ht1_pos)) hlt1
  have hc2_gt : zVal (LL P) t2 < c2 P t2 := by
    rcases h3gt with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨h2, _, _⟩
    · exact h2
    · exact h2
    · rw [hc3_eq] at h3; exact absurd h3 (lt_irrefl _)
    · exact h2
  have hc4_gt : zVal (LL P) t2 < c4 P t2 := by
    rcases h3gt with ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | ⟨_, _, h4⟩ | ⟨_, _, h4⟩
    · rw [hc3_eq] at h3; exact absurd h3 (lt_irrefl _)
    · exact h4
    · exact h4
    · exact h4
  have hc2_lt : c2 P t1 < zVal (LL P) t1 := by
    rcases h3lt with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨h2, _, _⟩
    · exact h2
    · exact h2
    · rw [hc3_eq] at h3; exact absurd h3 (lt_irrefl _)
    · exact h2
  have hc1_lt : c1 P t1 < zVal (LL P) t1 := by
    rcases h3lt with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h3, _⟩
    · exact h1
    · exact h1
    · exact h1
    · rw [hc3_eq] at h3; exact absurd h3 (lt_irrefl _)
  have ht2_lt1 : t2 < 1 := by
    unfold c4 zVal LL at hc4_gt; rw [hdgLo, hdbLo] at hc4_gt
    nlinarith [P.sumA, P.ab_pos]
  have ht1_gt1 : 1 < t1 := by
    unfold c1 zVal LL at hc1_lt; rw [hdgLo, hdbLo] at hc1_lt
    nlinarith [P.sumB, show 0 < 1 - P.bb by linarith [P.bb_lt]]
  unfold c2 zVal LL at hc2_gt hc2_lt; rw [hdgLo, hdbLo] at hc2_gt hc2_lt
  nlinarith

/-- Lemma 5: if `(α_g - β_g) * (α_b - β_b) ≤ 0`, then `HL` or `LH` strictly dominates `LL`. -/
lemma lemma5_LL {P : Params} (hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0) :
    StrictDom P (HL P) (LL P) ∨ StrictDom P (LH P) (LL P) := by
  by_cases hg : P.bg ≤ P.ag
  · by_cases hb : P.ab ≤ P.bb
    · exact lemma5_LL_norm hg hb
    · push Not at hb
      have hg_eq : P.ag = P.bg := by nlinarith
      have h := @lemma5_LL_norm (swapExperts P) (by simp [swapExperts, hg_eq])
        (by simp [swapExperts]; linarith)
      rw [← swapExperts_HL, ← swapExperts_LH, ← swapExperts_LL,
          swapExperts_strictDom, swapExperts_strictDom] at h
      exact h
  · push Not at hg
    have hb : P.bb ≤ P.ab := by nlinarith
    have h := @lemma5_LL_norm (swapExperts P) (by simp [swapExperts]; linarith)
      (by simp [swapExperts]; linarith)
    rw [← swapExperts_HL, ← swapExperts_LH, ← swapExperts_LL,
        swapExperts_strictDom, swapExperts_strictDom] at h
    exact h

/-! ## Section 6: Interior points and boundary sufficiency -/

/-- Helper: `c1 < z` and `c4 < z` together with `c2 > z` or `c3 > z` etc.
From 3 centers strictly `> z`, either `c2 > z` or `c3 > z` and both `c1, c4` cannot be `< z`. -/
private lemma two_le_of_not_three_gt {a b c d z : ℝ}
    (h : ¬ ((z < a ∧ z < b ∧ z < c) ∨ (z < a ∧ z < b ∧ z < d) ∨
            (z < a ∧ z < c ∧ z < d) ∨ (z < b ∧ z < c ∧ z < d))) :
    (a ≤ z ∧ b ≤ z) ∨ (a ≤ z ∧ c ≤ z) ∨ (a ≤ z ∧ d ≤ z) ∨
    (b ≤ z ∧ c ≤ z) ∨ (b ≤ z ∧ d ≤ z) ∨ (c ≤ z ∧ d ≤ z) := by
  by_cases ha : a ≤ z <;> by_cases hb : b ≤ z <;> by_cases hc : c ≤ z <;> by_cases hd : d ≤ z
  all_goals first
    | exact Or.inl ⟨ha, hb⟩
    | exact Or.inr (Or.inl ⟨ha, hc⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨ha, hd⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hd⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hd⟩))))
    | (exfalso; apply h; simp_all [not_le.mp])

private lemma two_ge_of_not_three_lt {a b c d z : ℝ}
    (h : ¬ ((a < z ∧ b < z ∧ c < z) ∨ (a < z ∧ b < z ∧ d < z) ∨
            (a < z ∧ c < z ∧ d < z) ∨ (b < z ∧ c < z ∧ d < z))) :
    (z ≤ a ∧ z ≤ b) ∨ (z ≤ a ∧ z ≤ c) ∨ (z ≤ a ∧ z ≤ d) ∨
    (z ≤ b ∧ z ≤ c) ∨ (z ≤ b ∧ z ≤ d) ∨ (z ≤ c ∧ z ≤ d) := by
  by_cases ha : z ≤ a <;> by_cases hb : z ≤ b <;> by_cases hc : z ≤ c <;> by_cases hd : z ≤ d
  all_goals first
    | exact Or.inl ⟨ha, hb⟩
    | exact Or.inr (Or.inl ⟨ha, hc⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨ha, hd⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hd⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hd⟩))))
    | (exfalso; apply h; simp_all [not_le.mp])

/-- Helper: given a boundary point `y` that weakly dominates an interior point `x`,
upgrade to strict dominance of `x` (by `y` itself, or by `HL`/`LH` via Lemmas 3/5). -/
private lemma upgrade_interior_strict {P : Params} {x y : Pt}
    (hx : Interior P x) (hy : Boundary P y) (hw : WeakDom P y x) :
    ∃ z : Pt, Feasible P z ∧ StrictDom P z x := by
  have hxF : Feasible P x := ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩
  have hM0x : M0 P x = 0 := M0_eq_zero_of_dg_mid hx.1 hx.2.1
  have hM1x : M1 P x = 0 := M1_eq_zero_of_db_mid hx.2.2.1 hx.2.2.2
  by_cases hM0 : 0 < M0 P y
  · exact ⟨y, hy.1, strictDom_of_M0_lt hy.1 hxF hw (by linarith)⟩
  by_cases hM1 : 0 < M1 P y
  · exact ⟨y, hy.1, strictDom_of_M1_lt hy.1 hxF hw (by linarith)⟩
  have hM0y : M0 P y = 0 := le_antisymm (le_of_not_gt hM0) (M0_nonneg hy.1)
  have hM1y : M1 P y = 0 := le_antisymm (le_of_not_gt hM1) (M1_nonneg hy.1)
  have hnotL : ¬ (y.dg = dgLo P ∧ dbLo P < y.db) := fun ⟨h1, h2⟩ =>
    ne_of_gt (M0_pos_of_L hy.1 h1 h2) hM0y
  have hnotR : ¬ (y.dg = dgHi P ∧ y.db < dbHi P) := fun ⟨h1, h2⟩ =>
    ne_of_gt (M0_pos_of_R hy.1 h1 h2) hM0y
  have hnotB : ¬ (y.db = dbLo P ∧ dgLo P < y.dg) := fun ⟨h1, h2⟩ =>
    ne_of_gt (M1_pos_of_B hy.1 h1 h2) hM1y
  have hnotT : ¬ (y.db = dbHi P ∧ y.dg < dgHi P) := fun ⟨h1, h2⟩ =>
    ne_of_gt (M1_pos_of_T hy.1 h1 h2) hM1y
  have hcorner : y = LL P ∨ y = HH P := by
    have hbd : y.dg = dgLo P ∨ y.dg = dgHi P ∨ y.db = dbLo P ∨ y.db = dbHi P := by
      by_contra hcon; push Not at hcon
      apply hy.2
      exact ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hcon.1), lt_of_le_of_ne hy.1.2.1 hcon.2.1,
             lt_of_le_of_ne hy.1.2.2.1 (Ne.symm hcon.2.2.1), lt_of_le_of_ne hy.1.2.2.2 hcon.2.2.2⟩
    rcases hbd with h | h | h | h
    · have hdb : y.db = dbLo P := by
        by_contra hne; exact hnotL ⟨h, lt_of_le_of_ne hy.1.2.2.1 (Ne.symm hne)⟩
      exact Or.inl (by ext <;> simp [LL, h, hdb])
    · have hdb : y.db = dbHi P := by
        by_contra hne; exact hnotR ⟨h, lt_of_le_of_ne hy.1.2.2.2 hne⟩
      exact Or.inr (by ext <;> simp [HH, h, hdb])
    · have hdg : y.dg = dgLo P := by
        by_contra hne; exact hnotB ⟨h, lt_of_le_of_ne hy.1.1 (Ne.symm hne)⟩
      exact Or.inl (by ext <;> simp [LL, h, hdg])
    · have hdg : y.dg = dgHi P := by
        by_contra hne; exact hnotT ⟨h, lt_of_le_of_ne hy.1.2.1 hne⟩
      exact Or.inr (by ext <;> simp [HH, h, hdg])
  rcases hcorner with rfl | rfl
  · have hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0 := by
      by_contra hpos; push Not at hpos
      rcases mul_pos_iff.mp hpos with ⟨hg, hb⟩ | ⟨hg, hb⟩
      · have hp2 : p2 P (LL P) ≠ 0 := by unfold p2 LL dgLo; rw [max_eq_right (by linarith)]; linarith
        have hq3 : q3 P (LL P) ≠ 0 := by unfold q3 LL dbLo; rw [max_eq_right (by linarith)]; linarith
        have hp3 : p3 P (LL P) = 0 := by unfold p3 LL dgLo; rw [max_eq_right (by linarith)]; ring
        have hq3_pos : 0 < q3 P (LL P) := lt_of_le_of_ne (q3_nonneg (LL_feasible P)) (Ne.symm hq3)
        have hM0_pos : 0 < M0 P (LL P) := by
          unfold M0
          have : 0 ≤ (if p1 P (LL P) = 0 then q1 P (LL P) else 0) := by split_ifs <;> linarith [q1_nonneg (LL_feasible P)]
          have : 0 ≤ (if p2 P (LL P) = 0 then q2 P (LL P) else 0) := by split_ifs <;> linarith [q2_nonneg (LL_feasible P)]
          have : 0 ≤ (if p4 P (LL P) = 0 then q4 P (LL P) else 0) := by split_ifs <;> linarith [q4_nonneg (LL_feasible P)]
          simp only [hp3, ↓reduceIte]; linarith
        linarith
      · have hq2 : q2 P (LL P) ≠ 0 := by unfold q2 LL dbLo; rw [max_eq_left (by linarith)]; linarith
        have hp2 : p2 P (LL P) = 0 := by unfold p2 LL dgLo; rw [max_eq_left (by linarith)]
        have hq2_pos : 0 < q2 P (LL P) := lt_of_le_of_ne (q2_nonneg (LL_feasible P)) (Ne.symm hq2)
        have hM0_pos : 0 < M0 P (LL P) := by
          unfold M0
          have : 0 ≤ (if p1 P (LL P) = 0 then q1 P (LL P) else 0) := by split_ifs <;> linarith [q1_nonneg (LL_feasible P)]
          have : 0 ≤ (if p3 P (LL P) = 0 then q3 P (LL P) else 0) := by split_ifs <;> linarith [q3_nonneg (LL_feasible P)]
          have : 0 ≤ (if p4 P (LL P) = 0 then q4 P (LL P) else 0) := by split_ifs <;> linarith [q4_nonneg (LL_feasible P)]
          simp only [hp2, ↓reduceIte]; linarith
        linarith
    rcases lemma5_LL hprod with h | h
    · exact ⟨HL P, HL_feasible P, strictDom_trans h hw⟩
    · exact ⟨LH P, LH_feasible P, strictDom_trans h hw⟩
  · have hsum : P.ag + P.bg ≤ 1 ∨ P.ab + P.bb ≤ 1 := by
      by_contra hcon; push Not at hcon
      have hdgHi : dgHi P = 1 - P.bg := min_eq_right (by linarith)
      have hdbHi : dbHi P = 1 - P.bb := min_eq_right (by linarith)
      have hp4 : p4 P (HH P) = 0 := by unfold p4 HH; rw [hdgHi]; ring
      have hq4_pos : 0 < q4 P (HH P) := by unfold q4 HH; rw [hdbHi]; linarith
      have hM0_pos : 0 < M0 P (HH P) := by
        unfold M0
        have : 0 ≤ (if p1 P (HH P) = 0 then q1 P (HH P) else 0) := by split_ifs <;> linarith [q1_nonneg (HH_feasible P)]
        have : 0 ≤ (if p2 P (HH P) = 0 then q2 P (HH P) else 0) := by split_ifs <;> linarith [q2_nonneg (HH_feasible P)]
        have : 0 ≤ (if p3 P (HH P) = 0 then q3 P (HH P) else 0) := by split_ifs <;> linarith [q3_nonneg (HH_feasible P)]
        simp only [hp4, ↓reduceIte]; linarith
      linarith
    rcases hsum with h | h
    · exact ⟨HL P, HL_feasible P, strictDom_trans (lemma3_HL_HH h) hw⟩
    · exact ⟨LH P, LH_feasible P, strictDom_trans (lemma3_LH_HH h) hw⟩

/-- Every interior point is strictly Blackwell dominated (direct proof, no Corollary 1 assumed). -/
lemma interior_not_strictlyUndom {P : Params} {x : Pt} (hx : Interior P x) :
    ¬ StrictlyUndom P x := by
  intro ⟨hxF, hno⟩
  let Rset : Set ℝ := {t | 0 < t ∧
    ((zVal x t < c1 P t ∧ zVal x t < c2 P t ∧ zVal x t < c3 P t) ∨
     (zVal x t < c1 P t ∧ zVal x t < c2 P t ∧ zVal x t < c4 P t) ∨
     (zVal x t < c1 P t ∧ zVal x t < c3 P t ∧ zVal x t < c4 P t) ∨
     (zVal x t < c2 P t ∧ zVal x t < c3 P t ∧ zVal x t < c4 P t))}
  let Wset : Set ℝ := {t | 0 < t ∧
    ((c1 P t < zVal x t ∧ c2 P t < zVal x t ∧ c3 P t < zVal x t) ∨
     (c1 P t < zVal x t ∧ c2 P t < zVal x t ∧ c4 P t < zVal x t) ∨
     (c1 P t < zVal x t ∧ c3 P t < zVal x t ∧ c4 P t < zVal x t) ∨
     (c2 P t < zVal x t ∧ c3 P t < zVal x t ∧ c4 P t < zVal x t))}
  -- Non-interleaving (Section 3 of PROOF.md)
  have hno_RWR : ∀ r ∈ Rset, ∀ w ∈ Wset, ∀ r' ∈ Rset, r < w → w < r' → False := by
    intro r hr w hw r' hr' hrw hwr'
    have h23_r : zVal x r < c2 P r ∨ zVal x r < c3 P r := by
      rcases hr.2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨h2, _, _⟩
      · exact Or.inl h2
      · exact Or.inl h2
      · exact Or.inr h3
      · exact Or.inl h2
    have h23_w : zVal x w < c2 P w ∨ zVal x w < c3 P w :=
      h23_r.imp (c2_gt_z_mono hxF (le_of_lt hrw)) (c3_gt_z_mono hxF (le_of_lt hrw))
    have h14_w : c1 P w < zVal x w ∧ c4 P w < zVal x w := by
      rcases hw.2 with ⟨_, h2, h3⟩ | ⟨h1, _, h4⟩ | ⟨h1, _, h4⟩ | ⟨h2, h3, _⟩
      · exfalso; rcases h23_w with h | h <;> linarith
      · exact ⟨h1, h4⟩
      · exact ⟨h1, h4⟩
      · exfalso; rcases h23_w with h | h <;> linarith
    have h1_r' := c1_lt_z_mono hxF (le_of_lt hwr') h14_w.1
    have h4_r' := c4_lt_z_mono hxF (le_of_lt hwr') h14_w.2
    rcases hr'.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h4⟩ <;> linarith
  have hno_WRW : ∀ w ∈ Wset, ∀ r ∈ Rset, ∀ w' ∈ Wset, w < r → r < w' → False := by
    intro w hw r hr w' hw' hwr hrw'
    have h14_w : c1 P w < zVal x w ∨ c4 P w < zVal x w := by
      rcases hw.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h4⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inr h4
    have h14_r : c1 P r < zVal x r ∨ c4 P r < zVal x r :=
      h14_w.imp (c1_lt_z_mono hxF (le_of_lt hwr)) (c4_lt_z_mono hxF (le_of_lt hwr))
    have h23_r : zVal x r < c2 P r ∧ zVal x r < c3 P r := by
      rcases hr.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩
      · exact ⟨h2, h3⟩
      · exfalso; rcases h14_r with h | h <;> linarith
      · exfalso; rcases h14_r with h | h <;> linarith
      · exact ⟨h2, h3⟩
    have h2_w' := c2_gt_z_mono hxF (le_of_lt hrw') h23_r.1
    have h3_w' := c3_gt_z_mono hxF (le_of_lt hrw') h23_r.2
    rcases hw'.2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨h2, _, _⟩ <;> linarith
  -- Actually, in `hno_RWR` above, case 2 (`h1, h2, h4`) directly gives `⟨h1, h4⟩`!
  -- Now construct a boundary point `y` that weakly dominates `x`:
  have hstep_W_empty : Wset = ∅ → False := fun hW => by
    let y : Pt := ⟨dgLo P, x.db⟩
    have hyB : Boundary P y := ⟨⟨le_rfl, le_of_lt (dgLo_lt_dgHi P), hxF.2.2.1, hxF.2.2.2⟩,
      fun hi => lt_irrefl _ hi.1⟩
    have hw : WeakDom P y x := weakDom_of_pos hyB.1 hxF fun t ht => by
      rw [V_eq_f4 P x t, V_eq_f4 P y t]
      have hnt : t ∉ Wset := by simp [hW]
      have h2 := two_ge_of_not_three_lt (fun h3 => hnt ⟨ht, h3⟩)
      exact f4_noninc_of_two_ge (by unfold zVal; dsimp [y]; nlinarith [hx.1]) h2
    obtain ⟨z, hzF, hdz⟩ := upgrade_interior_strict hx hyB hw
    exact hno z hzF hdz
  have hstep_R_empty : Rset = ∅ → False := fun hR => by
    let y : Pt := ⟨dgHi P, x.db⟩
    have hyB : Boundary P y := ⟨⟨le_of_lt (dgLo_lt_dgHi P), le_rfl, hxF.2.2.1, hxF.2.2.2⟩,
      fun hi => lt_irrefl _ hi.2.1⟩
    have hw : WeakDom P y x := weakDom_of_pos hyB.1 hxF fun t ht => by
      rw [V_eq_f4 P x t, V_eq_f4 P y t]
      have hnt : t ∉ Rset := by simp [hR]
      have h2 := two_le_of_not_three_gt (fun h3 => hnt ⟨ht, h3⟩)
      exact f4_nondec_of_two_le (by unfold zVal; dsimp [y]; nlinarith [hx.2.1]) h2
    obtain ⟨z, hzF, hdz⟩ := upgrade_interior_strict hx hyB hw
    exact hno z hzF hdz
  have hR_ne : Rset.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => hstep_R_empty h)
  have hW_ne : Wset.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => hstep_W_empty h)
  -- Either every r ∈ Rset is ≤ every w ∈ Wset, or vice versa:
  have hdisj : ∀ t, ¬ (t ∈ Rset ∧ t ∈ Wset) := fun t ⟨hr, hw⟩ => by
    rcases hr.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩ <;>
    rcases hw.2 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g4⟩ | ⟨g1, g3, g4⟩ | ⟨g2, g3, g4⟩ <;> linarith
  have hord : (∀ r ∈ Rset, ∀ w ∈ Wset, r ≤ w) ∨ (∀ w ∈ Wset, ∀ r ∈ Rset, w ≤ r) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨r1, hr1, w1, hw1, hwr1⟩, ⟨w2, hw2, r2, hr2, hrw2⟩⟩ := hcon
    by_cases h2 : w1 < r2
    · by_cases h3 : r2 < w2
      · exact hno_WRW w1 hw1 r2 hr2 w2 hw2 h2 h3
      · linarith
    · have hr2_le_w1 : r2 ≤ w1 := le_of_not_gt h2
      have hr2_lt_w1 : r2 < w1 := lt_of_le_of_ne hr2_le_w1 fun heq => hdisj r2 ⟨hr2, heq ▸ hw1⟩
      exact hno_RWR r2 hr2 w1 hw1 r1 hr1 hr2_lt_w1 hwr1
  rcases hord with hRW | hWR
  · -- Rset ≤ τ ≤ Wset: step y = x - s*(τ, 1) to boundary
    obtain ⟨w0, hw0⟩ := hW_ne
    have hbdd : BddAbove Rset := ⟨w0, fun r hr => hRW r hr w0 hw0⟩
    set τ := sSup Rset
    obtain ⟨r0, hr0⟩ := hR_ne
    have hτ_pos : 0 < τ := lt_of_lt_of_le hr0.1 (le_csSup hbdd hr0)
    have hR_le : ∀ r ∈ Rset, r ≤ τ := fun r hr => le_csSup hbdd hr
    have hW_ge : ∀ w ∈ Wset, τ ≤ w := fun w hw => csSup_le ⟨r0, hr0⟩ (fun r hr => hRW r hr w hw)
    set s := min ((x.dg - dgLo P) / τ) (x.db - dbLo P)
    have hs_pos : 0 < s := lt_min (div_pos (sub_pos.mpr hx.1) hτ_pos) (sub_pos.mpr hx.2.2.1)
    let y : Pt := ⟨x.dg - s * τ, x.db - s⟩
    have hyF : Feasible P y := by
      have hs1 : s * τ ≤ x.dg - dgLo P := (le_div_iff₀ hτ_pos).mp (min_le_left _ _)
      have hs2 : s ≤ x.db - dbLo P := min_le_right _ _
      exact ⟨by dsimp [y]; linarith, by dsimp [y]; nlinarith [hxF.2.1],
             by dsimp [y]; linarith, by dsimp [y]; linarith [hxF.2.2.2]⟩
    have hyB : Boundary P y := ⟨hyF, fun hi => by
      rcases min_cases ((x.dg - dgLo P) / τ) (x.db - dbLo P) with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hyeq : y.dg = dgLo P := by
          dsimp [y]; have : s = (x.dg - dgLo P) / τ := heq; rw [this]; field_simp; ring
        linarith [hi.1]
      · have hyeq : y.db = dbLo P := by
          dsimp [y]; have : s = x.db - dbLo P := heq; rw [this]; ring
        linarith [hi.2.2.1]⟩
    have hw : WeakDom P y x := weakDom_of_pos hyF hxF fun t ht => by
      rw [V_eq_f4 P x t, V_eq_f4 P y t]
      have hz_diff : zVal y t - zVal x t = s * (t - τ) := by unfold zVal; dsimp [y]; ring
      rcases lt_trichotomy t τ with hlt | heq | hgt
      · have hnt : t ∉ Wset := fun htw => by linarith [hW_ge t htw]
        exact f4_noninc_of_two_ge (by nlinarith) (two_ge_of_not_three_lt (fun h3 => hnt ⟨ht, h3⟩))
      · have : zVal y t = zVal x t := by rw [heq] at hz_diff ⊢; linarith
        rw [this]
      · have hnt : t ∉ Rset := fun htr => by linarith [hR_le t htr]
        exact f4_nondec_of_two_le (by nlinarith) (two_le_of_not_three_gt (fun h3 => hnt ⟨ht, h3⟩))
    obtain ⟨z, hzF, hdz⟩ := upgrade_interior_strict hx hyB hw
    exact hno z hzF hdz
  · -- Wset ≤ τ ≤ Rset: step y = x + s*(τ, 1) to boundary
    obtain ⟨r0, hr0⟩ := hR_ne
    have hbdd : BddAbove Wset := ⟨r0, fun w hw => hWR w hw r0 hr0⟩
    set τ := sSup Wset
    obtain ⟨w0, hw0⟩ := hW_ne
    have hτ_pos : 0 < τ := lt_of_lt_of_le hw0.1 (le_csSup hbdd hw0)
    have hW_le : ∀ w ∈ Wset, w ≤ τ := fun w hw => le_csSup hbdd hw
    have hR_ge : ∀ r ∈ Rset, τ ≤ r := fun r hr => csSup_le ⟨w0, hw0⟩ (fun w hw => hWR w hw r hr)
    set s := min ((dgHi P - x.dg) / τ) (dbHi P - x.db)
    have hs_pos : 0 < s := lt_min (div_pos (sub_pos.mpr hx.2.1) hτ_pos) (sub_pos.mpr hx.2.2.2)
    let y : Pt := ⟨x.dg + s * τ, x.db + s⟩
    have hyF : Feasible P y := by
      have hs1 : s * τ ≤ dgHi P - x.dg := (le_div_iff₀ hτ_pos).mp (min_le_left _ _)
      have hs2 : s ≤ dbHi P - x.db := min_le_right _ _
      exact ⟨by dsimp [y]; nlinarith [hxF.1], by dsimp [y]; linarith,
             by dsimp [y]; linarith [hxF.2.2.1], by dsimp [y]; linarith⟩
    have hyB : Boundary P y := ⟨hyF, fun hi => by
      rcases min_cases ((dgHi P - x.dg) / τ) (dbHi P - x.db) with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hyeq : y.dg = dgHi P := by
          dsimp [y]; have : s = (dgHi P - x.dg) / τ := heq; rw [this]; field_simp; ring
        linarith [hi.2.1]
      · have hyeq : y.db = dbHi P := by
          dsimp [y]; have : s = dbHi P - x.db := heq; rw [this]; ring
        linarith [hi.2.2.2]⟩
    have hw : WeakDom P y x := weakDom_of_pos hyF hxF fun t ht => by
      rw [V_eq_f4 P x t, V_eq_f4 P y t]
      have hz_diff : zVal y t - zVal x t = s * (τ - t) := by unfold zVal; dsimp [y]; ring
      rcases lt_trichotomy t τ with hlt | heq | hgt
      · have hnt : t ∉ Rset := fun htr => by linarith [hR_ge t htr]
        exact f4_nondec_of_two_le (by nlinarith) (two_le_of_not_three_gt (fun h3 => hnt ⟨ht, h3⟩))
      · have : zVal y t = zVal x t := by rw [heq] at hz_diff ⊢; linarith
        rw [this]
      · have hnt : t ∉ Wset := fun htw => by linarith [hW_le t htw]
        exact f4_noninc_of_two_ge (by nlinarith) (two_ge_of_not_three_lt (fun h3 => hnt ⟨ht, h3⟩))
    obtain ⟨z, hzF, hdz⟩ := upgrade_interior_strict hx hyB hw
    exact hno z hzF hdz

/-- Helper: by continuity of `V`, a strict inequality `V a t0 < V b t0` persists slightly to the right and left. -/
private lemma exists_gt_V_lt {P : Params} {a b : Pt} {t0 : ℝ} (h : V P a t0 < V P b t0) :
    ∃ t1 > t0, V P a t1 < V P b t1 := by
  have hcont : Continuous (fun t => V P b t - V P a t) := (V_continuous P b).sub (V_continuous P a)
  have hopen : IsOpen {t | 0 < V P b t - V P a t} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t0 (show 0 < V P b t0 - V P a t0 by linarith)
  refine ⟨t0 + δ / 2, by linarith, ?_⟩
  have hmem : t0 + δ / 2 ∈ Metric.ball t0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t0 + δ / 2 - t0 = δ / 2 by ring,
        abs_of_pos (show 0 < δ / 2 by linarith)]
    linarith
  have hpos : 0 < V P b (t0 + δ / 2) - V P a (t0 + δ / 2) := hball hmem
  linarith

private lemma exists_lt_V_lt {P : Params} {a b : Pt} {t0 : ℝ} (ht0 : 0 < t0) (h : V P a t0 < V P b t0) :
    ∃ t2, 0 < t2 ∧ t2 < t0 ∧ V P a t2 < V P b t2 := by
  have hcont : Continuous (fun t => V P b t - V P a t) := (V_continuous P b).sub (V_continuous P a)
  have hopen : IsOpen {t | 0 < V P b t - V P a t} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t0 (show 0 < V P b t0 - V P a t0 by linarith)
  set ε := min (δ / 2) (t0 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨t0 - ε, by linarith [min_le_right (δ / 2) (t0 / 2)], by linarith, ?_⟩
  have hmem : t0 - ε ∈ Metric.ball t0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t0 - ε - t0 = -ε by ring, abs_neg, abs_of_pos hε_pos]
    linarith [min_le_left (δ / 2) (t0 / 2)]
  have hpos : 0 < V P b (t0 - ε) - V P a (t0 - ε) := hball hmem
  linarith

/-- Crossing helper for top-type cases (Case 5a and Case 4 `HH` vs `LL`). -/
private lemma cross_top {P : Params} {x y : Pt}
    (hx : Feasible P x) (hy : Feasible P y)
    (hx_db : x.db = dbHi P) (hy_db : y.db = dbLo P) (hdy : y.dg < x.dg)
    (hM0_LH : M0 P x < M0 P (LH P)) (_hM1_LH : M1 P x < M1 P (LH P))
    (hM0_HL : M0 P x < M0 P (HL P)) (_hM1_HL : M1 P x < M1 P (HL P))
    (hcu : (q1 P x = 0 ∧ 0 < p1 P x) ∨ (q4 P x = 0 ∧ 0 < p4 P x))
    (hdom : StrictDom P y x) :
    StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  by_contra hcon
  push Not at hcon
  have hΔb : 0 < dbHi P - dbLo P := sub_pos.mpr (dbLo_lt_dbHi P)
  set tstar := (x.dg - y.dg) / (dbHi P - dbLo P)
  have htstar_pos : 0 < tstar := div_pos (by linarith) hΔb
  have hbadL : ∃ t1 > 0, V P (LH P) t1 < V P x t1 := by
    by_contra hno; push Not at hno
    exact hcon.2 (strictDom_of_M0_lt (LH_feasible P) hx (weakDom_of_pos (LH_feasible P) hx hno) hM0_LH)
  have hbadR : ∃ t2 > 0, V P (HL P) t2 < V P x t2 := by
    by_contra hno; push Not at hno
    exact hcon.1 (strictDom_of_M0_lt (HL_feasible P) hx (weakDom_of_pos (HL_feasible P) hx hno) hM0_HL)
  obtain ⟨t1₀, ht1₀_pos, hlt1₀⟩ := hbadL
  obtain ⟨t2₀, ht2₀_pos, hlt2₀⟩ := hbadR
  have hz_diff : ∀ t : ℝ, zVal y t - zVal x t = (t - tstar) * (dbHi P - dbLo P) := fun t => by
    unfold zVal; rw [hy_db, hx_db]; dsimp [tstar]; field_simp; ring
  have hLH_ge_le : ∀ t, 0 < t → t < tstar → V P x t ≤ V P (LH P) t := fun t ht hlt => by
    have hz1 : zVal (LH P) t ≤ zVal y t := z_LH_le hy (le_of_lt ht)
    have hz2 : zVal y t < zVal x t := by nlinarith [hz_diff t]
    have hv := hdom.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (LH P) t]
    exact le_trans hv (f4_strict_convex_left hz1 hz2 hv)
  have hHL_ge_ge : ∀ t, tstar < t → V P x t ≤ V P (HL P) t := fun t hgt => by
    have ht : 0 < t := lt_trans htstar_pos hgt
    have hz1 : zVal x t < zVal y t := by nlinarith [hz_diff t]
    have hz2 : zVal y t ≤ zVal (HL P) t := z_le_HL hy (le_of_lt ht)
    have hv := hdom.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (HL P) t]
    exact le_trans hv (f4_strict_convex_right hz1 hz2 hv)
  have ht1_ex : ∃ t1 > tstar, V P (LH P) t1 < V P x t1 := by
    have hge : tstar ≤ t1₀ := le_of_not_gt fun hlt => by linarith [hLH_ge_le t1₀ ht1₀_pos hlt]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact exists_gt_V_lt hlt1₀
    · exact ⟨t1₀, hgt, hlt1₀⟩
  have ht2_ex : ∃ t2, 0 < t2 ∧ t2 < tstar ∧ V P (HL P) t2 < V P x t2 := by
    have hle : t2₀ ≤ tstar := le_of_not_gt fun hgt => by linarith [hHL_ge_ge t2₀ hgt]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact exists_lt_V_lt htstar_pos hlt2₀
    · exact ⟨t2₀, ht2₀_pos, hlt, hlt2₀⟩
  obtain ⟨t1, ht1_gt, hlt1⟩ := ht1_ex
  obtain ⟨t2, ht2_pos, ht2_lt, hlt2⟩ := ht2_ex
  have ht1_pos : 0 < t1 := lt_trans htstar_pos ht1_gt
  have hlt2' : V P (HL P) t2 < V P y t2 := lt_of_lt_of_le hlt2 (hdom.1 t2 (le_of_lt ht2_pos))
  rw [V_eq_f4 P (HL P) t2, V_eq_f4 P y t2] at hlt2'
  have h3gt := three_gt_of_f4_lt_right (z_le_HL hy (le_of_lt ht2_pos)) hlt2'
  have h23_t2 : zVal y t2 < c2 P t2 ∨ zVal y t2 < c3 P t2 := by
    rcases h3gt with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨h2, _, _⟩
    · exact Or.inl h2
    · exact Or.inl h2
    · exact Or.inr h3
    · exact Or.inl h2
  have ht2_lt_t1 : t2 ≤ t1 := le_of_lt (lt_trans ht2_lt ht1_gt)
  have hzy_gt_zx : zVal x t1 < zVal y t1 := by nlinarith [hz_diff t1]
  have h23_t1 : zVal x t1 < c2 P t1 ∨ zVal x t1 < c3 P t1 :=
    h23_t2.imp (fun h => lt_trans hzy_gt_zx (c2_gt_z_mono hy ht2_lt_t1 h))
               (fun h => lt_trans hzy_gt_zx (c3_gt_z_mono hy ht2_lt_t1 h))
  have h14_t1 : zVal x t1 < c1 P t1 ∨ zVal x t1 < c4 P t1 := by
    rcases hcu with ⟨hq, hp⟩ | ⟨hq, hp⟩
    · left; unfold c1 zVal; unfold q1 at hq; unfold p1 at hp; nlinarith
    · right; unfold c4 zVal; unfold q4 at hq; unfold p4 at hp; nlinarith
  have h2ge : (zVal x t1 ≤ c1 P t1 ∧ zVal x t1 ≤ c2 P t1) ∨ (zVal x t1 ≤ c1 P t1 ∧ zVal x t1 ≤ c3 P t1) ∨
              (zVal x t1 ≤ c1 P t1 ∧ zVal x t1 ≤ c4 P t1) ∨ (zVal x t1 ≤ c2 P t1 ∧ zVal x t1 ≤ c3 P t1) ∨
              (zVal x t1 ≤ c2 P t1 ∧ zVal x t1 ≤ c4 P t1) ∨ (zVal x t1 ≤ c3 P t1 ∧ zVal x t1 ≤ c4 P t1) := by
    rcases h14_t1 with h1 | h4 <;> rcases h23_t1 with h2 | h3
    · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
    · exact Or.inr (Or.inl ⟨le_of_lt h1, le_of_lt h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_lt h2, le_of_lt h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_of_lt h3, le_of_lt h4⟩))))
  rw [V_eq_f4 P (LH P) t1, V_eq_f4 P x t1] at hlt1
  linarith [f4_noninc_of_two_ge (z_LH_le hx (le_of_lt ht1_pos)) h2ge]

/-- Crossing helper for bottom-type cases (Case 5b including `y = HH`, and Case 3 `LL` vs `HH`). -/
private lemma cross_bot {P : Params} {x y : Pt}
    (hx : Feasible P x) (hy : Feasible P y)
    (hx_db : x.db = dbLo P) (hy_db : y.db = dbHi P) (hdy : x.dg < y.dg)
    (hM0_LH : M0 P x < M0 P (LH P)) (_hM1_LH : M1 P x < M1 P (LH P))
    (hM0_HL : M0 P x < M0 P (HL P)) (_hM1_HL : M1 P x < M1 P (HL P))
    (hcb : (q2 P x = 0 ∧ 0 < p2 P x) ∨ (q3 P x = 0 ∧ 0 < p3 P x))
    (hdom : StrictDom P y x) :
    StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  by_contra hcon
  push Not at hcon
  have hΔb : 0 < dbHi P - dbLo P := sub_pos.mpr (dbLo_lt_dbHi P)
  set tstar := (y.dg - x.dg) / (dbHi P - dbLo P)
  have htstar_pos : 0 < tstar := div_pos (by linarith) hΔb
  have hbadR : ∃ t1 > 0, V P (HL P) t1 < V P x t1 := by
    by_contra hno; push Not at hno
    exact hcon.1 (strictDom_of_M0_lt (HL_feasible P) hx (weakDom_of_pos (HL_feasible P) hx hno) hM0_HL)
  have hbadL : ∃ t2 > 0, V P (LH P) t2 < V P x t2 := by
    by_contra hno; push Not at hno
    exact hcon.2 (strictDom_of_M0_lt (LH_feasible P) hx (weakDom_of_pos (LH_feasible P) hx hno) hM0_LH)
  obtain ⟨t1₀, ht1₀_pos, hlt1₀⟩ := hbadR
  obtain ⟨t2₀, ht2₀_pos, hlt2₀⟩ := hbadL
  have hz_diff : ∀ t : ℝ, zVal y t - zVal x t = (tstar - t) * (dbHi P - dbLo P) := fun t => by
    unfold zVal; rw [hy_db, hx_db]; dsimp [tstar]; field_simp; ring
  have hHL_ge_le : ∀ t, 0 < t → t < tstar → V P x t ≤ V P (HL P) t := fun t ht hlt => by
    have hz1 : zVal x t < zVal y t := by nlinarith [hz_diff t]
    have hz2 : zVal y t ≤ zVal (HL P) t := z_le_HL hy (le_of_lt ht)
    have hv := hdom.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (HL P) t]
    exact le_trans hv (f4_strict_convex_right hz1 hz2 hv)
  have hLH_ge_ge : ∀ t, tstar < t → V P x t ≤ V P (LH P) t := fun t hgt => by
    have ht : 0 < t := lt_trans htstar_pos hgt
    have hz1 : zVal (LH P) t ≤ zVal y t := z_LH_le hy (le_of_lt ht)
    have hz2 : zVal y t < zVal x t := by nlinarith [hz_diff t]
    have hv := hdom.1 t (le_of_lt ht)
    rw [V_eq_f4 P x t, V_eq_f4 P y t] at hv
    rw [V_eq_f4 P x t, V_eq_f4 P (LH P) t]
    exact le_trans hv (f4_strict_convex_left hz1 hz2 hv)
  have ht1_ex : ∃ t1 > tstar, V P (HL P) t1 < V P x t1 := by
    have hge : tstar ≤ t1₀ := le_of_not_gt fun hlt => by linarith [hHL_ge_le t1₀ ht1₀_pos hlt]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact exists_gt_V_lt hlt1₀
    · exact ⟨t1₀, hgt, hlt1₀⟩
  have ht2_ex : ∃ t2, 0 < t2 ∧ t2 < tstar ∧ V P (LH P) t2 < V P x t2 := by
    have hle : t2₀ ≤ tstar := le_of_not_gt fun hgt => by linarith [hLH_ge_ge t2₀ hgt]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact exists_lt_V_lt htstar_pos hlt2₀
    · exact ⟨t2₀, ht2₀_pos, hlt, hlt2₀⟩
  obtain ⟨t1, ht1_gt, hlt1⟩ := ht1_ex
  obtain ⟨t2, ht2_pos, ht2_lt, hlt2⟩ := ht2_ex
  have ht1_pos : 0 < t1 := lt_trans htstar_pos ht1_gt
  have hlt2' : V P (LH P) t2 < V P y t2 := lt_of_lt_of_le hlt2 (hdom.1 t2 (le_of_lt ht2_pos))
  rw [V_eq_f4 P (LH P) t2, V_eq_f4 P y t2] at hlt2'
  have h3lt := three_lt_of_f4_lt_left (z_LH_le hy (le_of_lt ht2_pos)) hlt2'
  have h14_t2 : c1 P t2 < zVal y t2 ∨ c4 P t2 < zVal y t2 := by
    rcases h3lt with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h4⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h4
  have ht2_lt_t1 : t2 ≤ t1 := le_of_lt (lt_trans ht2_lt ht1_gt)
  have hzy_lt_zx : zVal y t1 < zVal x t1 := by nlinarith [hz_diff t1]
  have h14_t1 : c1 P t1 < zVal x t1 ∨ c4 P t1 < zVal x t1 :=
    h14_t2.imp (fun h => lt_trans (c1_lt_z_mono hy ht2_lt_t1 h) hzy_lt_zx)
               (fun h => lt_trans (c4_lt_z_mono hy ht2_lt_t1 h) hzy_lt_zx)
  have h23_t1 : c2 P t1 < zVal x t1 ∨ c3 P t1 < zVal x t1 := by
    rcases hcb with ⟨hq, hp⟩ | ⟨hq, hp⟩
    · left; unfold c2 zVal; unfold q2 at hq; unfold p2 at hp; nlinarith
    · right; unfold c3 zVal; unfold q3 at hq; unfold p3 at hp; nlinarith
  have h2le : (c1 P t1 ≤ zVal x t1 ∧ c2 P t1 ≤ zVal x t1) ∨ (c1 P t1 ≤ zVal x t1 ∧ c3 P t1 ≤ zVal x t1) ∨
              (c1 P t1 ≤ zVal x t1 ∧ c4 P t1 ≤ zVal x t1) ∨ (c2 P t1 ≤ zVal x t1 ∧ c3 P t1 ≤ zVal x t1) ∨
              (c2 P t1 ≤ zVal x t1 ∧ c4 P t1 ≤ zVal x t1) ∨ (c3 P t1 ≤ zVal x t1 ∧ c4 P t1 ≤ zVal x t1) := by
    rcases h14_t1 with h1 | h4 <;> rcases h23_t1 with h2 | h3
    · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
    · exact Or.inr (Or.inl ⟨le_of_lt h1, le_of_lt h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_lt h2, le_of_lt h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_of_lt h3, le_of_lt h4⟩))))
  rw [V_eq_f4 P (HL P) t1, V_eq_f4 P x t1] at hlt1
  linarith [f4_nondec_of_two_le (z_le_HL hx (le_of_lt ht1_pos)) h2le]

/-- Boundary sufficiency helper for `T` and `B`. -/
private lemma boundary_TB_strictDom {P : Params} {x y : Pt}
    (hx : Feasible P x) (hy : Feasible P y)
    (hTB : (x.db = dbHi P ∧ dgLo P < x.dg ∧ x.dg < dgHi P) ∨
           (x.db = dbLo P ∧ dgLo P < x.dg ∧ x.dg < dgHi P))
    (hdom : StrictDom P y x) :
    StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  rcases hTB with ⟨hx_db, h1, h2⟩ | ⟨hx_db, h1, h2⟩
  · -- Case 5a: x ∈ T
    have hM0x : M0 P x = 0 := M0_eq_zero_of_dg_mid h1 h2
    have hM1x_pos : 0 < M1 P x := M1_pos_of_T hx hx_db h2
    by_cases hy_db : y.db = dbHi P
    · rcases le_total x.dg y.dg with hdg | hdg
      · exact Or.inl (lemma4_SE hx hy hdg (by rw [hy_db, hx_db]) hdom)
      · exact Or.inr (lemma4_NW hx hy hdg (by rw [hy_db, hx_db]) hdom)
    · have hy_lt : y.db < dbHi P := lt_of_le_of_ne hy.2.2.2 hy_db
      have hy_lo : y.db = dbLo P := by
        by_contra hne
        have hM1y : M1 P y = 0 := M1_eq_zero_of_db_mid (lt_of_le_of_ne hy.2.2.1 (Ne.symm hne)) hy_lt
        linarith [M1_le_of_weakDom hy hx hdom.1]
      rcases le_total x.dg y.dg with hdg | hdg
      · exact Or.inl (lemma4_SE hx hy hdg (by rw [hy_lo, hx_db]; exact le_of_lt (dbLo_lt_dbHi P)) hdom)
      · rcases eq_or_lt_of_le hdg with heq | hlt
        · exact Or.inl (lemma4_SE hx hy (le_of_eq heq.symm) (by rw [hy_lo, hx_db]; exact le_of_lt (dbLo_lt_dbHi P)) hdom)
        · have hM1_LH : M1 P x < M1 P (LH P) := M1_top_strictAnti rfl hx_db h1
          have hM1_HL : M1 P x < M1 P (HL P) :=
            lt_of_le_of_lt (M1_le_of_weakDom hy hx hdom.1)
              (M1_bot_strictMono hy_lo rfl (lt_of_lt_of_le hlt (le_of_lt h2)))
          have hcu : (q1 P x = 0 ∧ 0 < p1 P x) ∨ (q4 P x = 0 ∧ 0 < p4 P x) := by
            rcases le_total (P.ab + P.bb) 1 with hs | hs
            · right; refine ⟨?_, ?_⟩
              · unfold q4; rw [hx_db]; unfold dbHi; rw [min_eq_left (by linarith)]; ring
              · unfold p4; unfold dgHi at h2; linarith [min_le_right P.ag (1 - P.bg)]
            · left; refine ⟨?_, ?_⟩
              · unfold q1; rw [hx_db]; unfold dbHi; rw [min_eq_right (by linarith)]; ring
              · unfold p1; unfold dgHi at h2; linarith [min_le_left P.ag (1 - P.bg)]
          exact cross_top hx hy hx_db hy_lo hlt
            (by rw [hM0x]; exact M0_LH_pos P) hM1_LH
            (by rw [hM0x]; exact M0_HL_pos P) hM1_HL hcu hdom
  · -- Case 5b: x ∈ B
    have hM0x : M0 P x = 0 := M0_eq_zero_of_dg_mid h1 h2
    have hM1x_pos : 0 < M1 P x := M1_pos_of_B hx hx_db h1
    by_cases hy_db : y.db = dbLo P
    · rcases le_total x.dg y.dg with hdg | hdg
      · exact Or.inl (lemma4_SE hx hy hdg (by rw [hy_db, hx_db]) hdom)
      · exact Or.inr (lemma4_NW hx hy hdg (by rw [hy_db, hx_db]) hdom)
    · have hy_gt : dbLo P < y.db := lt_of_le_of_ne hy.2.2.1 (Ne.symm hy_db)
      have hy_hi : y.db = dbHi P := by
        by_contra hne
        have hM1y : M1 P y = 0 := M1_eq_zero_of_db_mid hy_gt (lt_of_le_of_ne hy.2.2.2 hne)
        linarith [M1_le_of_weakDom hy hx hdom.1]
      rcases le_total y.dg x.dg with hdg | hdg
      · exact Or.inr (lemma4_NW hx hy hdg (by rw [hy_hi, hx_db]; exact le_of_lt (dbLo_lt_dbHi P)) hdom)
      · rcases eq_or_lt_of_le hdg with heq | hlt
        · exact Or.inr (lemma4_NW hx hy (le_of_eq heq.symm) (by rw [hy_hi, hx_db]; exact le_of_lt (dbLo_lt_dbHi P)) hdom)
        · have hM1_HL : M1 P x < M1 P (HL P) := M1_bot_strictMono hx_db rfl h2
          have hM1_LH : M1 P x < M1 P (LH P) :=
            lt_of_le_of_lt (M1_le_of_weakDom hy hx hdom.1)
              (M1_top_strictAnti rfl hy_hi (lt_of_lt_of_le h1 (le_of_lt hlt)))
          have hcb : (q2 P x = 0 ∧ 0 < p2 P x) ∨ (q3 P x = 0 ∧ 0 < p3 P x) := by
            rcases le_total P.ab P.bb with hs | hs
            · right; refine ⟨?_, ?_⟩
              · unfold q3; rw [hx_db]; unfold dbLo; rw [max_eq_left (by linarith)]
              · unfold p3; unfold dgLo at h1; linarith [le_max_right 0 (P.ag - P.bg)]
            · left; refine ⟨?_, ?_⟩
              · unfold q2; rw [hx_db]; unfold dbLo; rw [max_eq_right (by linarith)]; ring
              · unfold p2; unfold dgLo at h1; linarith [le_max_left 0 (P.ag - P.bg)]
          exact cross_bot hx hy hx_db hy_hi hlt
            (by rw [hM0x]; exact M0_LH_pos P) hM1_LH
            (by rw [hM0x]; exact M0_HL_pos P) hM1_HL hcb hdom

/-- Boundary sufficiency: a boundary point is strictly dominated iff `HL` or `LH` strictly dominates it. -/
lemma boundary_strictDom_iff {P : Params} {x : Pt} (hx : Boundary P x) :
    (∃ y : Pt, Feasible P y ∧ StrictDom P y x) ↔
      StrictDom P (HL P) x ∨ StrictDom P (LH P) x := by
  constructor
  · rintro ⟨y, hy, hdom⟩
    have hbd : x.dg = dgLo P ∨ x.dg = dgHi P ∨ x.db = dbLo P ∨ x.db = dbHi P := by
      by_contra hcon; push Not at hcon
      apply hx.2
      exact ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hcon.1), lt_of_le_of_ne hx.1.2.1 hcon.2.1,
             lt_of_le_of_ne hx.1.2.2.1 (Ne.symm hcon.2.2.1), lt_of_le_of_ne hx.1.2.2.2 hcon.2.2.2⟩
    -- First handle the four corners explicitly
    by_cases hHL : x = HL P
    · subst hHL
      by_cases hydg : y.dg = dgHi P
      · by_cases hydb : y.db = dbLo P
        · exfalso; have : y = HL P := by ext <;> simp [HL, hydg, hydb]
          rcases hdom.2 with ⟨t, _, hlt⟩; rw [this] at hlt; exact lt_irrefl _ hlt
        · exfalso
          have hgt : dbLo P < y.db := lt_of_le_of_ne hy.2.2.1 (fun h => hydb h.symm)
          linarith [M0_le_of_weakDom hy (HL_feasible P) hdom.1,
                    M0_right_strictAnti (x := HL P) (y := y) rfl hydg hgt]
      · by_cases hydb : y.db = dbLo P
        · exfalso
          have hlt : y.dg < dgHi P := lt_of_le_of_ne hy.2.1 hydg
          linarith [M1_le_of_weakDom hy (HL_feasible P) hdom.1,
                    M1_bot_strictMono (x := y) (y := HL P) hydb rfl hlt]
        · have hy_lo : y.dg = dgLo P := by
            by_contra hne
            linarith [M0_eq_zero_of_dg_mid (lt_of_le_of_ne hy.1 (Ne.symm hne)) (lt_of_le_of_ne hy.2.1 hydg),
                      M0_le_of_weakDom hy (HL_feasible P) hdom.1, M0_HL_pos P]
          have hy_hi : y.db = dbHi P := by
            by_contra hne
            linarith [M1_eq_zero_of_db_mid (lt_of_le_of_ne hy.2.2.1 (Ne.symm hydb)) (lt_of_le_of_ne hy.2.2.2 hne),
                      M1_le_of_weakDom hy (HL_feasible P) hdom.1, M1_HL_pos P]
          have : y = LH P := by ext <;> simp [LH, hy_lo, hy_hi]
          exact Or.inr (this ▸ hdom)
    by_cases hLH : x = LH P
    · subst hLH
      have h := (swapStates_strictDom hy (LH_feasible P)).mpr hdom
      have hy' := swapStates_feasible.mpr hy
      by_cases hydg : y.db = dgHi (swapStates P)
      · by_cases hydb : y.dg = dbLo (swapStates P)
        · exfalso
          have : y = LH P := by
            ext
            · simpa [LH, swapStates_dbLo] using hydb
            · simpa [LH, swapStates_dgHi] using hydg
          rcases hdom.2 with ⟨t, _, hlt⟩; rw [this] at hlt; exact lt_irrefl _ hlt
        · exfalso
          have hgt : dbLo (swapStates P) < y.dg := lt_of_le_of_ne hy'.2.2.1 (fun h => hydb h.symm)
          linarith [M0_le_of_weakDom hy' (HL_feasible (swapStates P)) h.1,
                    M0_right_strictAnti (x := HL (swapStates P)) (y := swapStatesPt y) rfl hydg hgt]
      · by_cases hydb : y.dg = dbLo (swapStates P)
        · exfalso
          have hlt : y.db < dgHi (swapStates P) := lt_of_le_of_ne hy'.2.1 hydg
          linarith [M1_le_of_weakDom hy' (HL_feasible (swapStates P)) h.1,
                    M1_bot_strictMono (x := swapStatesPt y) (y := HL (swapStates P)) hydb rfl hlt]
        · have hy_lo : y.db = dgLo (swapStates P) := by
            by_contra hne
            linarith [M0_eq_zero_of_dg_mid (x := swapStatesPt y)
                        (lt_of_le_of_ne hy'.1 (fun h => hne h.symm))
                        (lt_of_le_of_ne hy'.2.1 hydg),
                      M0_le_of_weakDom hy' (HL_feasible (swapStates P)) h.1,
                      M0_HL_pos (swapStates P)]
          have hy_hi : y.dg = dbHi (swapStates P) := by
            by_contra hne
            linarith [M1_eq_zero_of_db_mid (x := swapStatesPt y)
                        (lt_of_le_of_ne hy'.2.2.1 (fun h => hydb h.symm))
                        (lt_of_le_of_ne hy'.2.2.2 hne),
                      M1_le_of_weakDom hy' (HL_feasible (swapStates P)) h.1,
                      M1_HL_pos (swapStates P)]
          have : y = HL P := by
            ext
            · simpa [HL, swapStates_dbHi] using hy_hi
            · simpa [HL, swapStates_dgLo] using hy_lo
          exact Or.inl (this ▸ hdom)
    by_cases hLL : x = LL P
    · subst hLL
      by_cases hprod : (P.ag - P.bg) * (P.ab - P.bb) ≤ 0
      · exact lemma5_LL hprod
      · push Not at hprod
        have hM0LL : 0 < M0 P (LL P) := by
          rcases mul_pos_iff.mp hprod with ⟨hg, hb⟩ | ⟨hg, hb⟩
          · have hp3 : p3 P (LL P) = 0 := by unfold p3 LL dgLo; rw [max_eq_right (by linarith)]; ring
            have hq3 : 0 < q3 P (LL P) := by unfold q3 LL dbLo; rw [max_eq_right (by linarith)]; linarith
            unfold M0
            have : 0 ≤ (if p1 P (LL P) = 0 then q1 P (LL P) else 0) := by split_ifs <;> linarith [q1_nonneg (LL_feasible P)]
            have : 0 ≤ (if p2 P (LL P) = 0 then q2 P (LL P) else 0) := by split_ifs <;> linarith [q2_nonneg (LL_feasible P)]
            have : 0 ≤ (if p4 P (LL P) = 0 then q4 P (LL P) else 0) := by split_ifs <;> linarith [q4_nonneg (LL_feasible P)]
            simp only [hp3, ↓reduceIte]; linarith
          · have hp2 : p2 P (LL P) = 0 := by unfold p2 LL dgLo; rw [max_eq_left (by linarith)]
            have hq2 : 0 < q2 P (LL P) := by unfold q2 LL dbLo; rw [max_eq_left (by linarith)]; linarith
            unfold M0
            have : 0 ≤ (if p1 P (LL P) = 0 then q1 P (LL P) else 0) := by split_ifs <;> linarith [q1_nonneg (LL_feasible P)]
            have : 0 ≤ (if p3 P (LL P) = 0 then q3 P (LL P) else 0) := by split_ifs <;> linarith [q3_nonneg (LL_feasible P)]
            have : 0 ≤ (if p4 P (LL P) = 0 then q4 P (LL P) else 0) := by split_ifs <;> linarith [q4_nonneg (LL_feasible P)]
            simp only [hp2, ↓reduceIte]; linarith
        have hM1LL : 0 < M1 P (LL P) := by
          rcases mul_pos_iff.mp hprod with ⟨hg, hb⟩ | ⟨hg, hb⟩
          · have hq2 : q2 P (LL P) = 0 := by unfold q2 LL dbLo; rw [max_eq_right (by linarith)]; ring
            have hp2 : 0 < p2 P (LL P) := by unfold p2 LL dgLo; rw [max_eq_right (by linarith)]; linarith
            unfold M1
            have : 0 ≤ (if q1 P (LL P) = 0 then p1 P (LL P) else 0) := by split_ifs <;> linarith [p1_nonneg (LL_feasible P)]
            have : 0 ≤ (if q3 P (LL P) = 0 then p3 P (LL P) else 0) := by split_ifs <;> linarith [p3_nonneg (LL_feasible P)]
            have : 0 ≤ (if q4 P (LL P) = 0 then p4 P (LL P) else 0) := by split_ifs <;> linarith [p4_nonneg (LL_feasible P)]
            simp only [hq2, ↓reduceIte]; linarith
          · have hq3 : q3 P (LL P) = 0 := by unfold q3 LL dbLo; rw [max_eq_left (by linarith)]
            have hp3 : 0 < p3 P (LL P) := by unfold p3 LL dgLo; rw [max_eq_left (by linarith)]; linarith
            unfold M1
            have : 0 ≤ (if q1 P (LL P) = 0 then p1 P (LL P) else 0) := by split_ifs <;> linarith [p1_nonneg (LL_feasible P)]
            have : 0 ≤ (if q2 P (LL P) = 0 then p2 P (LL P) else 0) := by split_ifs <;> linarith [p2_nonneg (LL_feasible P)]
            have : 0 ≤ (if q4 P (LL P) = 0 then p4 P (LL P) else 0) := by split_ifs <;> linarith [p4_nonneg (LL_feasible P)]
            simp only [hq3, ↓reduceIte]; linarith
        by_cases hydg : y.dg = dgLo P
        · exact Or.inr (lemma4_NW (LL_feasible P) hy (by rw [hydg]; exact le_rfl) hy.2.2.1 hdom)
        by_cases hydb : y.db = dbLo P
        · exact Or.inl (lemma4_SE (LL_feasible P) hy hy.1 (by rw [hydb]; exact le_rfl) hdom)
        have hy_hi1 : y.dg = dgHi P := by
          by_contra hne
          linarith [M0_eq_zero_of_dg_mid (lt_of_le_of_ne hy.1 (Ne.symm hydg)) (lt_of_le_of_ne hy.2.1 hne),
                    M0_le_of_weakDom hy (LL_feasible P) hdom.1]
        have hy_hi2 : y.db = dbHi P := by
          by_contra hne
          linarith [M1_eq_zero_of_db_mid (lt_of_le_of_ne hy.2.2.1 (Ne.symm hydb)) (lt_of_le_of_ne hy.2.2.2 hne),
                    M1_le_of_weakDom hy (LL_feasible P) hdom.1]
        have hyHH : y = HH P := by ext <;> simp [HH, hy_hi1, hy_hi2]
        subst hyHH
        have hcb : (q2 P (LL P) = 0 ∧ 0 < p2 P (LL P)) ∨ (q3 P (LL P) = 0 ∧ 0 < p3 P (LL P)) := by
          rcases mul_pos_iff.mp hprod with ⟨hg, hb⟩ | ⟨hg, hb⟩
          · left; exact ⟨by unfold q2 LL dbLo; rw [max_eq_right (by linarith)]; ring,
                         by unfold p2 LL dgLo; rw [max_eq_right (by linarith)]; linarith⟩
          · right; exact ⟨by unfold q3 LL dbLo; rw [max_eq_left (by linarith)],
                          by unfold p3 LL dgLo; rw [max_eq_left (by linarith)]; linarith⟩
        exact cross_bot (LL_feasible P) (HH_feasible P) rfl rfl (dgLo_lt_dgHi P)
          (M0_left_strictMono rfl rfl (dbLo_lt_dbHi P))
          (lt_of_le_of_lt (M1_le_of_weakDom (HH_feasible P) (LL_feasible P) hdom.1)
            (M1_top_strictAnti rfl rfl (dgLo_lt_dgHi P)))
          (lt_of_le_of_lt (M0_le_of_weakDom (HH_feasible P) (LL_feasible P) hdom.1)
            (M0_right_strictAnti rfl rfl (dbLo_lt_dbHi P)))
          (M1_bot_strictMono rfl rfl (dgLo_lt_dgHi P)) hcb hdom
    by_cases hHH : x = HH P
    · subst hHH
      by_cases hsumG : P.ag + P.bg ≤ 1
      · exact Or.inl (lemma3_HL_HH hsumG)
      by_cases hsumB : P.ab + P.bb ≤ 1
      · exact Or.inr (lemma3_LH_HH hsumB)
      push Not at hsumG hsumB
      have hM0HH : 0 < M0 P (HH P) := by
        have hp4 : p4 P (HH P) = 0 := by unfold p4 HH dgHi; rw [min_eq_right (by linarith)]; ring
        have hq4 : 0 < q4 P (HH P) := by unfold q4 HH dbHi; rw [min_eq_right (by linarith)]; linarith
        unfold M0
        have : 0 ≤ (if p1 P (HH P) = 0 then q1 P (HH P) else 0) := by split_ifs <;> linarith [q1_nonneg (HH_feasible P)]
        have : 0 ≤ (if p2 P (HH P) = 0 then q2 P (HH P) else 0) := by split_ifs <;> linarith [q2_nonneg (HH_feasible P)]
        have : 0 ≤ (if p3 P (HH P) = 0 then q3 P (HH P) else 0) := by split_ifs <;> linarith [q3_nonneg (HH_feasible P)]
        simp only [hp4, ↓reduceIte]; linarith
      have hM1HH : 0 < M1 P (HH P) := by
        have hq1 : q1 P (HH P) = 0 := by unfold q1 HH dbHi; rw [min_eq_right (by linarith)]; ring
        have hp1 : 0 < p1 P (HH P) := by unfold p1 HH dgHi; rw [min_eq_right (by linarith)]; linarith
        unfold M1
        have : 0 ≤ (if q2 P (HH P) = 0 then p2 P (HH P) else 0) := by split_ifs <;> linarith [p2_nonneg (HH_feasible P)]
        have : 0 ≤ (if q3 P (HH P) = 0 then p3 P (HH P) else 0) := by split_ifs <;> linarith [p3_nonneg (HH_feasible P)]
        have : 0 ≤ (if q4 P (HH P) = 0 then p4 P (HH P) else 0) := by split_ifs <;> linarith [p4_nonneg (HH_feasible P)]
        simp only [hq1, ↓reduceIte]; linarith
      by_cases hydb : y.db = dbHi P
      · exact Or.inr (lemma4_NW (HH_feasible P) hy hy.2.1 (by rw [hydb]; exact le_rfl) hdom)
      by_cases hydg : y.dg = dgHi P
      · exact Or.inl (lemma4_SE (HH_feasible P) hy (by rw [hydg]; exact le_rfl) hy.2.2.2 hdom)
      have hy_lo1 : y.dg = dgLo P := by
        by_contra hne
        linarith [M0_eq_zero_of_dg_mid (lt_of_le_of_ne hy.1 (Ne.symm hne)) (lt_of_le_of_ne hy.2.1 hydg),
                  M0_le_of_weakDom hy (HH_feasible P) hdom.1]
      have hy_lo2 : y.db = dbLo P := by
        by_contra hne
        linarith [M1_eq_zero_of_db_mid (lt_of_le_of_ne hy.2.2.1 (Ne.symm hne)) (lt_of_le_of_ne hy.2.2.2 hydb),
                  M1_le_of_weakDom hy (HH_feasible P) hdom.1]
      have hyLL : y = LL P := by ext <;> simp [LL, hy_lo1, hy_lo2]
      subst hyLL
      have hcu : (q1 P (HH P) = 0 ∧ 0 < p1 P (HH P)) ∨ (q4 P (HH P) = 0 ∧ 0 < p4 P (HH P)) :=
        Or.inl ⟨by unfold q1 HH dbHi; rw [min_eq_right (by linarith)]; ring,
                by unfold p1 HH dgHi; rw [min_eq_right (by linarith)]; linarith⟩
      exact cross_top (HH_feasible P) (LL_feasible P) rfl rfl (dgLo_lt_dgHi P)
        (lt_of_le_of_lt (M0_le_of_weakDom (LL_feasible P) (HH_feasible P) hdom.1)
          (M0_left_strictMono rfl rfl (dbLo_lt_dbHi P)))
        (M1_top_strictAnti rfl rfl (dgLo_lt_dgHi P))
        (M0_right_strictAnti rfl rfl (dbLo_lt_dbHi P))
        (lt_of_le_of_lt (M1_le_of_weakDom (LL_feasible P) (HH_feasible P) hdom.1)
          (M1_bot_strictMono rfl rfl (dgLo_lt_dgHi P))) hcu hdom
    -- Now x lies on one of the four open edges T, B, L, R:
    rcases hbd with hx_lo | hx_hi | hx_blo | hx_bhi
    · -- x ∈ L: state-exchange to B
      have hdb1 : dbLo P < x.db := lt_of_le_of_ne hx.1.2.2.1 (fun h => hLL (by ext <;> simp [LL, hx_lo, h.symm]))
      have hdb2 : x.db < dbHi P := lt_of_le_of_ne hx.1.2.2.2 (fun h => hLH (by ext <;> simp [LH, hx_lo, h]))
      have h' := boundary_TB_strictDom (swapStates_feasible.mpr hx.1) (swapStates_feasible.mpr hy)
        (Or.inr ⟨hx_lo, hdb1, hdb2⟩) ((swapStates_strictDom hy hx.1).mpr hdom)
      rcases h' with h1 | h2
      · exact Or.inr ((swapStates_strictDom (LH_feasible P) hx.1).mp h1)
      · exact Or.inl ((swapStates_strictDom (HL_feasible P) hx.1).mp h2)
    · -- x ∈ R: state-exchange to T
      have hdb1 : dbLo P < x.db := lt_of_le_of_ne hx.1.2.2.1 (fun h => hHL (by ext <;> simp [HL, hx_hi, h.symm]))
      have hdb2 : x.db < dbHi P := lt_of_le_of_ne hx.1.2.2.2 (fun h => hHH (by ext <;> simp [HH, hx_hi, h]))
      have h' := boundary_TB_strictDom (swapStates_feasible.mpr hx.1) (swapStates_feasible.mpr hy)
        (Or.inl ⟨hx_hi, hdb1, hdb2⟩) ((swapStates_strictDom hy hx.1).mpr hdom)
      rcases h' with h1 | h2
      · exact Or.inr ((swapStates_strictDom (LH_feasible P) hx.1).mp h1)
      · exact Or.inl ((swapStates_strictDom (HL_feasible P) hx.1).mp h2)
    · -- x ∈ B
      have hdg1 : dgLo P < x.dg := lt_of_le_of_ne hx.1.1 (fun h => hLL (by ext <;> simp [LL, h.symm, hx_blo]))
      have hdg2 : x.dg < dgHi P := lt_of_le_of_ne hx.1.2.1 (fun h => hHL (by ext <;> simp [HL, h, hx_blo]))
      exact boundary_TB_strictDom hx.1 hy (Or.inr ⟨hx_blo, hdg1, hdg2⟩) hdom
    · -- x ∈ T
      have hdg1 : dgLo P < x.dg := lt_of_le_of_ne hx.1.1 (fun h => hLH (by ext <;> simp [LH, h.symm, hx_bhi]))
      have hdg2 : x.dg < dgHi P := lt_of_le_of_ne hx.1.2.1 (fun h => hHH (by ext <;> simp [HH, h, hx_bhi]))
      exact boundary_TB_strictDom hx.1 hy (Or.inl ⟨hx_bhi, hdg1, hdg2⟩) hdom
  · rintro (h | h)
    · exact ⟨HL P, HL_feasible P, h⟩
    · exact ⟨LH P, LH_feasible P, h⟩

/-! ## Section 7: Main Theorems -/

/-- Main Theorem (boundary sufficiency): an admissible joint distribution `x` is
strictly Blackwell undominated iff it lies on the boundary and neither `HL` nor `LH`
strictly dominates it. -/
theorem main_theorem (P : Params) (x : Pt) :
    StrictlyUndom P x ↔ Boundary P x ∧ ¬ StrictDom P (HL P) x ∧ ¬ StrictDom P (LH P) x := by
  constructor
  · intro ⟨hfeas, hno⟩
    have hbd : Boundary P x := ⟨hfeas, fun hint => interior_not_strictlyUndom hint ⟨hfeas, hno⟩⟩
    exact ⟨hbd, hno (HL P) (HL_feasible P), hno (LH P) (LH_feasible P)⟩
  · intro ⟨hbd, hHL, hLH⟩
    refine ⟨hbd.1, fun y hy hdom => ?_⟩
    rcases (boundary_strictDom_iff hbd).mp ⟨y, hy, hdom⟩ with h | h
    · exact hHL h
    · exact hLH h

/-- Main Theorem (explicit finite list): `x` is strictly Blackwell undominated iff
it lies on the boundary and neither `HL` nor `LH` satisfies the finite list of
inequalities `StrictDomExplicit` (comparing `M0`, `M1`, and `V` at the at most
two positive finite kinks). -/
theorem main_theorem_explicit (P : Params) (x : Pt) :
    StrictlyUndom P x ↔
      Boundary P x ∧ ¬ StrictDomExplicit P (HL P) x ∧ ¬ StrictDomExplicit P (LH P) x := by
  rw [main_theorem]
  constructor
  · intro ⟨hbd, hHL, hLH⟩
    refine ⟨hbd, ?_, ?_⟩
    · rwa [← strictDom_iff_explicit (HL_feasible P) hbd.1]
    · rwa [← strictDom_iff_explicit (LH_feasible P) hbd.1]
  · intro ⟨hbd, hHL, hLH⟩
    refine ⟨hbd, ?_, ?_⟩
    · rwa [strictDom_iff_explicit (HL_feasible P) hbd.1]
    · rwa [strictDom_iff_explicit (LH_feasible P) hbd.1]

/-! ## Section 8: The printed Blackwell order (all finite decision problems)

The print (p. 27) says that one joint distribution dominates another if it is at least as
good in every finite decision problem. A decision problem is a finite nonempty set of actions
with a payoff in each of the two states; the prior weight of each state is absorbed in the
payoffs `a i` (state `ω_g`) and `b i` (state `ω_b`). The agent sees one of the four signal
pairs `k` and takes the best action. -/

/-- Expected value of `x` in the decision problem with actions `ι` and (prior-weighted)
payoffs `a i` in state `ω_g` and `b i` in state `ω_b`. -/
noncomputable def decisionValue (P : Params) (x : Pt) {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) : ℝ :=
  ∑ k : Fin 4, Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι => a i * pCoord P x k + b i * qCoord P x k)

/-- Weak Blackwell dominance as printed (p. 27): `x` is at least as good as `y` in every
finite decision problem. -/
def WeakDomDecision (P : Params) (x y : Pt) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a b : ι → ℝ),
    decisionValue P y a b ≤ decisionValue P x a b

/-- Strict Blackwell dominance as printed (footnote 5): dominance in one direction only. -/
def StrictDomDecision (P : Params) (x y : Pt) : Prop :=
  WeakDomDecision P x y ∧ ¬ WeakDomDecision P y x

/-- `x` is feasible and no feasible joint distribution strictly dominates it in the
printed order. -/
def StrictlyUndomDecision (P : Params) (x : Pt) : Prop :=
  Feasible P x ∧ ∀ y : Pt, Feasible P y → ¬ StrictDomDecision P y x

/-- Value of the best line `(a, b) ∈ S` at the point `(p, q)`. -/
noncomputable def lineMax (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (p q : ℝ) : ℝ :=
  S.sup' hS (fun i => i.1 * p + i.2 * q)

/-- One step of the induction: a finite set of lines is a single line on the quadrant, or it
is a smaller set of lines plus a multiple of the positive part of `p - s * q`. -/
lemma lineMax_step (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    (∃ a b : ℝ, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → lineMax S hS p q = a * p + b * q) ∨
    (∃ (T : Finset (ℝ × ℝ)) (hT : T.Nonempty) (c s : ℝ), T ⊂ S ∧ 0 ≤ c ∧ 0 ≤ s ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        lineMax S hS p q = lineMax T hT p q + c * max (p - s * q) 0) := by
  classical
  -- line `o`: largest first coordinate, and among those the largest second coordinate
  obtain ⟨m, hmS, hm⟩ := S.exists_max_image (fun i => i.1) hS
  obtain ⟨o, hoF, ho⟩ := (S.filter (fun i => i.1 = m.1)).exists_max_image (fun i => i.2)
    ⟨m, Finset.mem_filter.mpr ⟨hmS, rfl⟩⟩
  obtain ⟨hoS, ho1⟩ := Finset.mem_filter.mp hoF
  have hmax : ∀ i ∈ S, i.1 ≤ o.1 := fun i hi => by rw [ho1]; exact hm i hi
  have hlex : ∀ i ∈ S, o.2 < i.2 → i.1 < o.1 := fun i hi hlt => by
    refine lt_of_le_of_ne (hmax i hi) fun heq => ?_
    have := ho i (Finset.mem_filter.mpr ⟨hi, heq.trans ho1⟩)
    linarith
  by_cases hU : (S.filter (fun i => o.2 < i.2)).Nonempty
  · right
    -- line `j`: the first one to overtake `o` when `p / q` falls
    obtain ⟨j, hjF, hj⟩ := (S.filter (fun i => o.2 < i.2)).exists_max_image
      (fun i => (i.2 - o.2) / (o.1 - i.1)) hU
    obtain ⟨hjS, hj2⟩ := Finset.mem_filter.mp hjF
    have hj1 : j.1 < o.1 := hlex j hjS hj2
    have hd : 0 < o.1 - j.1 := by linarith
    set s := (j.2 - o.2) / (o.1 - j.1) with hs
    have hs0 : 0 < s := div_pos (by linarith) hd
    have hjs : j.2 - o.2 = s * (o.1 - j.1) := by rw [hs]; field_simp
    have hslope : ∀ i ∈ S, i.2 - o.2 ≤ s * (o.1 - i.1) := fun i hi => by
      by_cases h : o.2 < i.2
      · have h1 : 0 < o.1 - i.1 := by linarith [hlex i hi h]
        have h2 := hj i (Finset.mem_filter.mpr ⟨hi, h⟩)
        exact (div_le_iff₀ h1).mp h2
      · have := mul_nonneg hs0.le (sub_nonneg.mpr (hmax i hi))
        linarith [not_lt.mp h]
    set T := insert j (S.filter (fun i => i.1 < j.1)) with hTdef
    have hjT : j ∈ T := Finset.mem_insert_self _ _
    have hT : T.Nonempty := ⟨j, hjT⟩
    have hTS : T ⊆ S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hjS
      · exact (Finset.mem_filter.mp hi).1
    have hoT : o ∉ T := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · rw [h] at hj1; exact lt_irrefl _ hj1
      · linarith [(Finset.mem_filter.mp h).2]
    refine ⟨T, hT, o.1 - j.1, s, ⟨hTS, fun h => hoT (h hoS)⟩, hd.le, hs0.le, ?_⟩
    intro p q hp hq
    rcases le_total (s * q) p with hpq | hpq
    · -- here `o` is best in `S` and `j` is best in `T`
      have e1 : lineMax S hS p q = o.1 * p + o.2 * q := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi => ?_
          have h1 := mul_le_mul_of_nonneg_right (hslope i hi) hq
          have h2 := mul_le_mul_of_nonneg_left hpq (sub_nonneg.mpr (hmax i hi))
          nlinarith
        · exact Finset.le_sup' (fun i : ℝ × ℝ => i.1 * p + i.2 * q) hoS
      have e2 : lineMax T hT p q = j.1 * p + j.2 * q := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi => ?_
          have hij : i.1 ≤ j.1 := by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact le_rfl
            · exact (Finset.mem_filter.mp hi).2.le
          have h0 : i.2 - j.2 ≤ s * (j.1 - i.1) := by nlinarith [hslope i (hTS hi)]
          have h1 := mul_le_mul_of_nonneg_right h0 hq
          have h2 := mul_le_mul_of_nonneg_left hpq (sub_nonneg.mpr hij)
          nlinarith
        · exact Finset.le_sup' (fun i : ℝ × ℝ => i.1 * p + i.2 * q) hjT
      rw [e1, e2, max_eq_left (by linarith)]
      have : j.2 = o.2 + s * (o.1 - j.1) := by linarith
      rw [this]; ring
    · -- here every line of `S` outside `T` lies under `j`
      rw [max_eq_right (by linarith), mul_zero, add_zero]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi => ?_
        by_cases hij : i.1 < j.1
        · exact Finset.le_sup' (fun i : ℝ × ℝ => i.1 * p + i.2 * q)
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, hij⟩))
        · refine le_trans ?_ (Finset.le_sup' (fun i : ℝ × ℝ => i.1 * p + i.2 * q) hjT)
          have h0 : i.2 - j.2 ≤ s * (j.1 - i.1) := by nlinarith [hslope i hi]
          have h1 := mul_le_mul_of_nonneg_right h0 hq
          have h2 := mul_le_mul_of_nonneg_left hpq (sub_nonneg.mpr (not_lt.mp hij))
          show i.1 * p + i.2 * q ≤ j.1 * p + j.2 * q
          nlinarith
      · exact Finset.sup'_mono _ hTS hT
  · left
    refine ⟨o.1, o.2, fun p q hp hq => le_antisymm ?_ ?_⟩
    · refine Finset.sup'_le _ _ fun i hi => ?_
      have h2 : i.2 ≤ o.2 := by
        by_contra h
        exact hU ⟨i, Finset.mem_filter.mpr ⟨hi, not_le.mp h⟩⟩
      exact add_le_add (mul_le_mul_of_nonneg_right (hmax i hi) hp)
        (mul_le_mul_of_nonneg_right h2 hq)
    · exact Finset.le_sup' (fun i : ℝ × ℝ => i.1 * p + i.2 * q) hoS

lemma sum_pCoord (P : Params) (x : Pt) : ∑ k : Fin 4, pCoord P x k = 1 := by
  simp only [Fin.sum_univ_four, pCoord, p1, p2, p3, p4]; ring

lemma sum_qCoord (P : Params) (x : Pt) : ∑ k : Fin 4, qCoord P x k = 1 := by
  simp only [Fin.sum_univ_four, qCoord, q1, q2, q3, q4]; ring

lemma V_eq_sum (P : Params) (x : Pt) (t : ℝ) :
    V P x t = ∑ k : Fin 4, |pCoord P x k - t * qCoord P x k| := by
  simp only [Fin.sum_univ_four, pCoord, qCoord, V]

/-- The sum of a linear function over the four signal pairs does not depend on the point. -/
lemma sum_linear (P : Params) (x : Pt) (a b : ℝ) :
    ∑ k : Fin 4, (a * pCoord P x k + b * qCoord P x k) = a + b := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pCoord, sum_qCoord]
  ring

/-- The sum of the positive parts is half of `V` plus a term that does not depend on `x`. -/
lemma sum_posPart (P : Params) (x : Pt) (t : ℝ) :
    ∑ k : Fin 4, max (pCoord P x k - t * qCoord P x k) 0 = (V P x t + (1 - t)) / 2 := by
  have h : ∀ r : ℝ, max r 0 = (|r| + r) / 2 := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← V_eq_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_pCoord, sum_qCoord, mul_one]

/-- Dominance by `V` gives dominance for every finite set of lines. -/
lemma lineMax_sum_le {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y)
    (h : WeakDom P x y) (S : Finset (ℝ × ℝ)) : ∀ hS : S.Nonempty,
    ∑ k : Fin 4, lineMax S hS (pCoord P y k) (qCoord P y k) ≤
      ∑ k : Fin 4, lineMax S hS (pCoord P x k) (qCoord P x k) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases lineMax_step S hS with ⟨a, b, hab⟩ | ⟨T, hT, c, s, hTS, hc, hs, hstep⟩
    · rw [Finset.sum_congr rfl fun k _ => hab _ _ (p_nonneg hy k) (q_nonneg hy k),
        Finset.sum_congr rfl fun k _ => hab _ _ (p_nonneg hx k) (q_nonneg hx k),
        sum_linear, sum_linear]
    · rw [Finset.sum_congr rfl fun k _ => hstep _ _ (p_nonneg hy k) (q_nonneg hy k),
        Finset.sum_congr rfl fun k _ => hstep _ _ (p_nonneg hx k) (q_nonneg hx k),
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_posPart, sum_posPart]
      have h1 := ih T hTS hT
      have h2 := mul_le_mul_of_nonneg_left (h s hs) hc
      linarith

/-- The value of the two actions `(1, -t)` and `(-1, t)` is `V`. -/
lemma decisionValue_two (P : Params) (x : Pt) (t : ℝ) :
    decisionValue P x (fun i : Bool => if i then (1 : ℝ) else -1)
      (fun i : Bool => if i then -t else t) = V P x t := by
  rw [V_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    cases i
    · have := neg_le_abs (pCoord P x k - t * qCoord P x k)
      simp only [Bool.false_eq_true, ite_false]; linarith
    · have := le_abs_self (pCoord P x k - t * qCoord P x k)
      simp only [ite_true]; linarith
  · rw [abs_le']
    constructor
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ true))
      simp only [ite_true]; ring
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ false))
      simp only [Bool.false_eq_true, ite_false]; ring

/-- For two states, the order by `V` is the printed Blackwell order. -/
theorem weakDom_iff_decision {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y) :
    WeakDom P x y ↔ WeakDomDecision P x y := by
  classical
  constructor
  · intro h ι _ _ a b
    have hne : (Finset.univ.image (fun i : ι => (a i, b i))).Nonempty :=
      Finset.univ_nonempty.image _
    have key : ∀ z : Pt, decisionValue P z a b =
        ∑ k : Fin 4, lineMax _ hne (pCoord P z k) (qCoord P z k) := fun z =>
      Finset.sum_congr rfl fun k _ => by
        unfold lineMax; rw [Finset.sup'_image]; rfl
    rw [key x, key y]
    exact lineMax_sum_le hx hy h _ hne
  · intro h t _
    have := h Bool (fun i => if i then (1 : ℝ) else -1) (fun i => if i then -t else t)
    rwa [decisionValue_two, decisionValue_two] at this

/-- The strict orders agree as well. -/
theorem strictDom_iff_decision {P : Params} {x y : Pt} (hx : Feasible P x) (hy : Feasible P y) :
    StrictDom P x y ↔ StrictDomDecision P x y := by
  unfold StrictDomDecision StrictDom
  rw [← weakDom_iff_decision hx hy, ← weakDom_iff_decision hy hx]
  refine and_congr_right fun _ => ?_
  unfold WeakDom
  push Not
  rfl

theorem strictlyUndom_iff_decision (P : Params) (x : Pt) :
    StrictlyUndom P x ↔ StrictlyUndomDecision P x := by
  unfold StrictlyUndom StrictlyUndomDecision
  refine and_congr_right fun hx => forall_congr' fun y => ?_
  exact imp_congr_right fun hy => not_congr (strictDom_iff_decision hy hx)

/-! ## Section 9: The main theorems for the printed order -/

/-- **Main theorem, printed order.** For all admissible accuracies, a joint distribution is
strictly Blackwell undominated (all finite decision problems) if and only if it lies on the
boundary of the feasible rectangle and neither of the corners `HL`, `LH` strictly
dominates it. -/
theorem main_theorem_decision (P : Params) (x : Pt) :
    StrictlyUndomDecision P x ↔
      Boundary P x ∧ ¬ StrictDomDecision P (HL P) x ∧ ¬ StrictDomDecision P (LH P) x := by
  rw [← strictlyUndom_iff_decision, main_theorem]
  refine and_congr_right fun hb => ?_
  rw [strictDom_iff_decision (HL_feasible P) hb.1, strictDom_iff_decision (LH_feasible P) hb.1]

/-- **Main theorem, printed order, as an exact finite test.** Each comparison with a corner
is the finite list of inequalities `StrictDomExplicit`. -/
theorem main_theorem_decision_explicit (P : Params) (x : Pt) :
    StrictlyUndomDecision P x ↔
      Boundary P x ∧ ¬ StrictDomExplicit P (HL P) x ∧ ¬ StrictDomExplicit P (LH P) x := by
  rw [← strictlyUndom_iff_decision, main_theorem_explicit]

end TwoExpertsUndominated

#print axioms TwoExpertsUndominated.main_theorem
#print axioms TwoExpertsUndominated.main_theorem_explicit
#print axioms TwoExpertsUndominated.weakDom_iff_decision
#print axioms TwoExpertsUndominated.main_theorem_decision
#print axioms TwoExpertsUndominated.main_theorem_decision_explicit
