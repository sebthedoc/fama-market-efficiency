import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Wave 69 — Global Phase Boundary, Regime Partition & Monotone Participation Threshold

Standalone Lean 4 formalization (36th module) of the global phase-boundary geometry
underlying Witness 5 in `wave68-cmin-map/W68_GLOBAL_CMIN_MAP.md`:

1. **Piecewise value-envelope monotonicity, convexity, Lipschitz continuity & exact switching**:
   `valueEnv G_vis K_vis G_inv C = max (G_vis - C * K_vis) G_inv`
   - Antitone in `C` (on `ℝ` and on `Set.Ici 0`) for `K_vis ≥ 0`.
   - Convex in `C` (`ConvexOn ℝ Set.univ` and `ConvexOn ℝ (Set.Ici 0)`).
   - `K_vis`-Lipschitz: `|V(C₁) - V(C₂)| ≤ K_vis * |C₁ - C₂|` for `K_vis ≥ 0`,
     hence `1`-Lipschitz whenever `0 ≤ K_vis ≤ 1`.
   - Exact switching point `C_switch = (G_vis - G_inv) / K_vis` for `K_vis > 0`:
     visible branch strictly dominates below `C_switch`, invisible branch strictly
     dominates above `C_switch`, both coincide at `C_switch`.
   - Formulation B1 specialization (`K_vis = 1`): `C_switch = G_vis - G_inv = C_min`.

2. **Global regime partition covering all `C ≥ 0` with zero gaps and zero overlaps**:
   - Generic partition into Regime I `[0, C_min)`, Regime II `[C_min, C_flow)`,
     and Regime III `[C_flow, ∞)` for any `0 < C_min < C_flow`.
   - Exact pairwise disjointness, full coverage, and unique membership for all `C ≥ 0`.
   - Exact Witness 5 rational bounds (`ℚ` and lifted `ℝ`) proving the strict 9-boundary
     ordering `0 < C_min < K_vis < C_flow(0.22) < C_flow(0.20) < C_flow(0.18) < 0.05 < G_inv < G_vis`
     and interval-arithmetic consistency `G_vis - G_inv ∈ [C_min_lo, C_min_hi]`.

3. **Monotone participation threshold `z_IC(C, B)`**:
   - `zICSub G K D C B = max 0 ((G C - B - C * K) / D)` (budget/bonus `B` subtracted
     in the numerator; reduces at `B = 0` to `max 0 ((G C - C * K) / D)`).
   - `zICDiv G K D C B = max 0 ((G C - C * K) / D B)` (positive monotone denominator `D(B)`).
   - Nonnegativity, antitonicity in `C`, antitonicity in `B`, joint antitonicity in `(C, B)`,
     exact zero-deterrence characterization, and instantiation with `valueEnv`.

4. **Concrete semantic witnesses** over `ℝ` and `ℚ` (proved by `norm_num` / `linarith`,
   zero `native_decide`).

Strict hygiene: `set_option autoImplicit false`, zero `sorry`/`admit`/`axiom`/
`native_decide`/`unsafe`/`extern`/`sorryAx`.
-/

set_option autoImplicit false

namespace Wave69.GlobalPhaseBoundary

/-! ## Section 1: Piecewise Value-Envelope Monotonicity, Convexity & Switching -/

/-- Piecewise linear value envelope comparing the visible branch `G_vis - C * K_vis`
against the constant invisible floor `G_inv`. -/
def valueEnv (G_vis K_vis G_inv C : ℝ) : ℝ :=
  max (G_vis - C * K_vis) G_inv

/-- Exact switching point where the visible branch meets the invisible floor. -/
noncomputable def cSwitch (G_vis G_inv K_vis : ℝ) : ℝ :=
  (G_vis - G_inv) / K_vis

/-- Global antitonicity of `valueEnv` in `C` whenever `K_vis ≥ 0`. -/
theorem valueEnv_antitone (G_vis K_vis G_inv : ℝ) (hK : 0 ≤ K_vis) :
    Antitone (valueEnv G_vis K_vis G_inv) := by
  intro C₁ C₂ hC
  unfold valueEnv
  apply max_le_max_right
  nlinarith

/-- Antitonicity of `valueEnv` restricted to `C ≥ 0`. -/
theorem valueEnv_antitoneOn_nonneg (G_vis K_vis G_inv : ℝ) (hK : 0 ≤ K_vis) :
    AntitoneOn (valueEnv G_vis K_vis G_inv) (Set.Ici 0) :=
  (valueEnv_antitone G_vis K_vis G_inv hK).antitoneOn (Set.Ici 0)

/-- Pointwise lower bound by the invisible branch. -/
theorem valueEnv_ge_inv (G_vis K_vis G_inv C : ℝ) :
    G_inv ≤ valueEnv G_vis K_vis G_inv C :=
  le_max_right _ _

/-- Pointwise lower bound by the visible branch. -/
theorem valueEnv_ge_vis (G_vis K_vis G_inv C : ℝ) :
    G_vis - C * K_vis ≤ valueEnv G_vis K_vis G_inv C :=
  le_max_left _ _

/-- Convexity of `valueEnv` as a pointwise inequality for `t ∈ [0, 1]`. -/
theorem valueEnv_convex_ineq (G_vis K_vis G_inv C₁ C₂ t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    valueEnv G_vis K_vis G_inv (t * C₁ + (1 - t) * C₂) ≤
      t * valueEnv G_vis K_vis G_inv C₁ + (1 - t) * valueEnv G_vis K_vis G_inv C₂ := by
  unfold valueEnv
  apply max_le
  · have h1 : G_vis - C₁ * K_vis ≤ max (G_vis - C₁ * K_vis) G_inv := le_max_left _ _
    have h2 : G_vis - C₂ * K_vis ≤ max (G_vis - C₂ * K_vis) G_inv := le_max_left _ _
    nlinarith
  · have h1 : G_inv ≤ max (G_vis - C₁ * K_vis) G_inv := le_max_right _ _
    have h2 : G_inv ≤ max (G_vis - C₂ * K_vis) G_inv := le_max_right _ _
    nlinarith

/-- Global convexity of `valueEnv` over `ℝ`. -/
theorem valueEnv_convexOn_univ (G_vis K_vis G_inv : ℝ) :
    ConvexOn ℝ Set.univ (valueEnv G_vis K_vis G_inv) := by
  refine ⟨convex_univ, ?_⟩
  intro C₁ _ C₂ _ a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  simpa [smul_eq_mul] using
    valueEnv_convex_ineq G_vis K_vis G_inv C₁ C₂ a ha (by linarith)

/-- Convexity of `valueEnv` restricted to `C ≥ 0`. -/
theorem valueEnv_convexOn_nonneg (G_vis K_vis G_inv : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (valueEnv G_vis K_vis G_inv) :=
  (valueEnv_convexOn_univ G_vis K_vis G_inv).subset (Set.subset_univ _) (convex_Ici 0)

/-- Elementary `max` 1-Lipschitz inequality: `|max x z - max y z| ≤ |x - y|`. -/
lemma abs_max_sub_max_le (x y z : ℝ) : |max x z - max y z| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h1 : y ≤ x + |x - y| := by
      have := neg_abs_le (x - y)
      linarith
    have h3 : max y z ≤ max x z + |x - y| := by
      apply max_le
      · linarith [le_max_left x z]
      · linarith [le_max_right x z, abs_nonneg (x - y)]
    linarith
  · have h1 : x ≤ y + |x - y| := by
      have := le_abs_self (x - y)
      linarith
    have h3 : max x z ≤ max y z + |x - y| := by
      apply max_le
      · linarith [le_max_left y z]
      · linarith [le_max_right y z, abs_nonneg (x - y)]
    linarith

/-- `valueEnv` is `K_vis`-Lipschitz on `ℝ` for `K_vis ≥ 0`. -/
theorem valueEnv_lipschitz_K (G_vis K_vis G_inv C₁ C₂ : ℝ) (hK : 0 ≤ K_vis) :
    |valueEnv G_vis K_vis G_inv C₁ - valueEnv G_vis K_vis G_inv C₂| ≤
      K_vis * |C₁ - C₂| := by
  unfold valueEnv
  calc
    |max (G_vis - C₁ * K_vis) G_inv - max (G_vis - C₂ * K_vis) G_inv|
        ≤ |(G_vis - C₁ * K_vis) - (G_vis - C₂ * K_vis)| := abs_max_sub_max_le _ _ _
    _ = |-(K_vis * (C₁ - C₂))| := by ring_nf
    _ = |K_vis * (C₁ - C₂)| := abs_neg _
    _ = |K_vis| * |C₁ - C₂| := abs_mul _ _
    _ = K_vis * |C₁ - C₂| := by rw [abs_of_nonneg hK]

/-- Whenever `0 ≤ K_vis ≤ 1`, `valueEnv` is 1-Lipschitz on `ℝ`. -/
theorem valueEnv_one_lipschitz_of_le_one (G_vis K_vis G_inv C₁ C₂ : ℝ)
    (hK0 : 0 ≤ K_vis) (hK1 : K_vis ≤ 1) :
    |valueEnv G_vis K_vis G_inv C₁ - valueEnv G_vis K_vis G_inv C₂| ≤ |C₁ - C₂| := by
  calc
    |valueEnv G_vis K_vis G_inv C₁ - valueEnv G_vis K_vis G_inv C₂|
        ≤ K_vis * |C₁ - C₂| := valueEnv_lipschitz_K G_vis K_vis G_inv C₁ C₂ hK0
    _ ≤ 1 * |C₁ - C₂| := mul_le_mul_of_nonneg_right hK1 (abs_nonneg _)
    _ = |C₁ - C₂| := one_mul _

/-- At the switching point `C_switch = (G_vis - G_inv) / K_vis`, the visible branch
equals `G_inv` exactly. -/
theorem vis_branch_at_cSwitch (G_vis G_inv K_vis : ℝ) (hK : K_vis ≠ 0) :
    G_vis - cSwitch G_vis G_inv K_vis * K_vis = G_inv := by
  unfold cSwitch
  field_simp [hK]
  ring

/-- The two branches agree if and only if `C = C_switch` (for `K_vis > 0`). -/
theorem branch_eq_iff_cSwitch (G_vis G_inv K_vis C : ℝ) (hK : 0 < K_vis) :
    G_vis - C * K_vis = G_inv ↔ C = cSwitch G_vis G_inv K_vis := by
  unfold cSwitch
  constructor
  · intro h
    have hK0 : K_vis ≠ 0 := ne_of_gt hK
    field_simp [hK0]
    linarith
  · intro h
    subst h
    have hK0 : K_vis ≠ 0 := ne_of_gt hK
    field_simp [hK0]
    ring

/-- At `C_switch`, `valueEnv` evaluates to `G_inv`. -/
theorem valueEnv_at_cSwitch (G_vis G_inv K_vis : ℝ) (hK : K_vis ≠ 0) :
    valueEnv G_vis K_vis G_inv (cSwitch G_vis G_inv K_vis) = G_inv := by
  unfold valueEnv
  rw [vis_branch_at_cSwitch G_vis G_inv K_vis hK, max_self]

/-- For `C ≤ C_switch`, the visible branch is active. -/
theorem valueEnv_eq_vis_of_le_cSwitch (G_vis G_inv K_vis C : ℝ) (hK : 0 < K_vis)
    (hC : C ≤ cSwitch G_vis G_inv K_vis) :
    valueEnv G_vis K_vis G_inv C = G_vis - C * K_vis := by
  unfold valueEnv
  apply max_eq_left
  have hmul : C * K_vis ≤ cSwitch G_vis G_inv K_vis * K_vis :=
    mul_le_mul_of_nonneg_right hC (le_of_lt hK)
  have hsw : G_vis - cSwitch G_vis G_inv K_vis * K_vis = G_inv :=
    vis_branch_at_cSwitch G_vis G_inv K_vis (ne_of_gt hK)
  linarith

/-- For `C < C_switch`, the visible branch strictly dominates the invisible floor. -/
theorem vis_strictly_gt_inv_of_lt_cSwitch (G_vis G_inv K_vis C : ℝ) (hK : 0 < K_vis)
    (hC : C < cSwitch G_vis G_inv K_vis) :
    G_inv < G_vis - C * K_vis := by
  have hmul : C * K_vis < cSwitch G_vis G_inv K_vis * K_vis :=
    mul_lt_mul_of_pos_right hC hK
  have hsw : G_vis - cSwitch G_vis G_inv K_vis * K_vis = G_inv :=
    vis_branch_at_cSwitch G_vis G_inv K_vis (ne_of_gt hK)
  linarith

/-- For `C ≥ C_switch`, the invisible floor is active. -/
theorem valueEnv_eq_inv_of_ge_cSwitch (G_vis G_inv K_vis C : ℝ) (hK : 0 < K_vis)
    (hC : cSwitch G_vis G_inv K_vis ≤ C) :
    valueEnv G_vis K_vis G_inv C = G_inv := by
  unfold valueEnv
  apply max_eq_right
  have hmul : cSwitch G_vis G_inv K_vis * K_vis ≤ C * K_vis :=
    mul_le_mul_of_nonneg_right hC (le_of_lt hK)
  have hsw : G_vis - cSwitch G_vis G_inv K_vis * K_vis = G_inv :=
    vis_branch_at_cSwitch G_vis G_inv K_vis (ne_of_gt hK)
  linarith

/-- For `C > C_switch`, the invisible floor strictly dominates the visible branch. -/
theorem vis_strictly_lt_inv_of_gt_cSwitch (G_vis G_inv K_vis C : ℝ) (hK : 0 < K_vis)
    (hC : cSwitch G_vis G_inv K_vis < C) :
    G_vis - C * K_vis < G_inv := by
  have hmul : cSwitch G_vis G_inv K_vis * K_vis < C * K_vis :=
    mul_lt_mul_of_pos_right hC hK
  have hsw : G_vis - cSwitch G_vis G_inv K_vis * K_vis = G_inv :=
    vis_branch_at_cSwitch G_vis G_inv K_vis (ne_of_gt hK)
  linarith

/-- Strict decrease across `C_switch`: any `C₁ < C_switch` strictly beats any `C₂ ≥ C_switch`. -/
theorem valueEnv_strict_drop_across_cSwitch (G_vis G_inv K_vis C₁ C₂ : ℝ) (hK : 0 < K_vis)
    (h1 : C₁ < cSwitch G_vis G_inv K_vis) (h2 : cSwitch G_vis G_inv K_vis ≤ C₂) :
    valueEnv G_vis K_vis G_inv C₂ < valueEnv G_vis K_vis G_inv C₁ := by
  rw [valueEnv_eq_inv_of_ge_cSwitch G_vis G_inv K_vis C₂ hK h2,
      valueEnv_eq_vis_of_le_cSwitch G_vis G_inv K_vis C₁ hK (le_of_lt h1)]
  exact vis_strictly_gt_inv_of_lt_cSwitch G_vis G_inv K_vis C₁ hK h1

/-- Positivity of `C_switch` when `G_inv < G_vis` and `K_vis > 0`. -/
theorem cSwitch_pos (G_vis G_inv K_vis : ℝ) (hG : G_inv < G_vis) (hK : 0 < K_vis) :
    0 < cSwitch G_vis G_inv K_vis :=
  div_pos (sub_pos.mpr hG) hK

/-- Formulation B1 specialization (`K_vis = 1`): switches exactly at `C_min = G_vis - G_inv`. -/
theorem b1_cSwitch_eq_diff (G_vis G_inv : ℝ) :
    cSwitch G_vis G_inv 1 = G_vis - G_inv := by
  simp [cSwitch]

/-- Rational counterpart of the piecewise value envelope. -/
def valueEnvQ (G_vis K_vis G_inv C : ℚ) : ℚ :=
  max (G_vis - C * K_vis) G_inv

/-- Exact rational switching point. -/
def cSwitchQ (G_vis G_inv K_vis : ℚ) : ℚ :=
  (G_vis - G_inv) / K_vis

theorem valueEnvQ_antitone (G_vis K_vis G_inv : ℚ) (hK : 0 ≤ K_vis) :
    Antitone (valueEnvQ G_vis K_vis G_inv) := by
  intro C₁ C₂ hC
  unfold valueEnvQ
  apply max_le_max_right
  nlinarith

theorem vis_branchQ_at_cSwitchQ (G_vis G_inv K_vis : ℚ) (hK : K_vis ≠ 0) :
    G_vis - cSwitchQ G_vis G_inv K_vis * K_vis = G_inv := by
  unfold cSwitchQ
  field_simp [hK]
  ring

/-! ## Section 2: Global Regime Partition & Exact Witness 5 Rational Bounds -/

/-- Regime I: `0 ≤ C < C_min` (visible linear HJB optimum / pre-switching). -/
def inRegimeI (C_min C : ℝ) : Prop := 0 ≤ C ∧ C < C_min

/-- Regime II: `C_min ≤ C < C_flow` (narrow coupled band). -/
def inRegimeII (C_min C_flow C : ℝ) : Prop := C_min ≤ C ∧ C < C_flow

/-- Regime III: `C ≥ C_flow` (`Q`-invisible `H²` + `gaussodd`). -/
def inRegimeIII (C_flow C : ℝ) : Prop := C_flow ≤ C

/-- Full coverage of `[0, ∞)` by Regimes I, II, III. -/
theorem regime_cover (C_min C_flow C : ℝ) (hC : 0 ≤ C) :
    inRegimeI C_min C ∨ inRegimeII C_min C_flow C ∨ inRegimeIII C_flow C := by
  by_cases h1 : C < C_min
  · exact Or.inl ⟨hC, h1⟩
  · push Not at h1
    by_cases h2 : C < C_flow
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · push Not at h2
      exact Or.inr (Or.inr h2)

/-- Disjointness of Regimes I and II. -/
theorem regime_disjoint_I_II (C_min C_flow C : ℝ) :
    ¬ (inRegimeI C_min C ∧ inRegimeII C_min C_flow C) := by
  rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  linarith

/-- Disjointness of Regimes II and III. -/
theorem regime_disjoint_II_III (C_min C_flow C : ℝ) :
    ¬ (inRegimeII C_min C_flow C ∧ inRegimeIII C_flow C) := by
  rintro ⟨⟨_, h1⟩, h2⟩
  unfold inRegimeIII at h2
  linarith

/-- Disjointness of Regimes I and III (given `C_min < C_flow`). -/
theorem regime_disjoint_I_III (C_min C_flow C : ℝ) (hlt : C_min < C_flow) :
    ¬ (inRegimeI C_min C ∧ inRegimeIII C_flow C) := by
  rintro ⟨⟨_, h1⟩, h2⟩
  unfold inRegimeIII at h2
  linarith

/-- Every `C ≥ 0` belongs to **exactly one** of Regimes I, II, III (zero gaps, zero overlaps). -/
theorem regime_unique_partition (C_min C_flow C : ℝ)
    (hlt : C_min < C_flow) (hC : 0 ≤ C) :
    (inRegimeI C_min C ∧ ¬ inRegimeII C_min C_flow C ∧ ¬ inRegimeIII C_flow C) ∨
    (¬ inRegimeI C_min C ∧ inRegimeII C_min C_flow C ∧ ¬ inRegimeIII C_flow C) ∨
    (¬ inRegimeI C_min C ∧ ¬ inRegimeII C_min C_flow C ∧ inRegimeIII C_flow C) := by
  rcases regime_cover C_min C_flow C hC with hI | hII | hIII
  · refine Or.inl ⟨hI, ?_, ?_⟩
    · intro hII; exact regime_disjoint_I_II C_min C_flow C ⟨hI, hII⟩
    · intro hIII; exact regime_disjoint_I_III C_min C_flow C hlt ⟨hI, hIII⟩
  · refine Or.inr (Or.inl ⟨?_, hII, ?_⟩)
    · intro hI; exact regime_disjoint_I_II C_min C_flow C ⟨hI, hII⟩
    · intro hIII; exact regime_disjoint_II_III C_min C_flow C ⟨hII, hIII⟩
  · refine Or.inr (Or.inr ⟨?_, ?_, hIII⟩)
    · intro hI; exact regime_disjoint_I_III C_min C_flow C hlt ⟨hI, hIII⟩
    · intro hII; exact regime_disjoint_II_III C_min C_flow C ⟨hII, hIII⟩

/-- Set-level partition identity: `[0, ∞) = [0, C_min) ∪ [C_min, C_flow) ∪ [C_flow, ∞)`. -/
theorem regime_set_union_eq (C_min C_flow : ℝ) (h0 : 0 < C_min) (hlt : C_min < C_flow) :
    Set.Ici 0 = Set.Ico 0 C_min ∪ Set.Ico C_min C_flow ∪ Set.Ici C_flow := by
  ext C
  simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
  constructor
  · intro hC
    rcases regime_cover C_min C_flow C hC with hI | hII | hIII
    · exact Or.inl (Or.inl hI)
    · exact Or.inl (Or.inr hII)
    · exact Or.inr hIII
  · rintro ((⟨hC, _⟩ | ⟨hC, _⟩) | hC) <;> linarith

/-- Pairwise disjointness at the set level. -/
theorem regime_set_disjoint_I_II (C_min C_flow : ℝ) :
    Disjoint (Set.Ico 0 C_min) (Set.Ico C_min C_flow) := by
  rw [Set.disjoint_left]
  intro C h1 h2
  exact regime_disjoint_I_II C_min C_flow C ⟨h1, h2⟩

theorem regime_set_disjoint_II_III (C_min C_flow : ℝ) :
    Disjoint (Set.Ico C_min C_flow) (Set.Ici C_flow) := by
  rw [Set.disjoint_left]
  intro C h1 h2
  exact regime_disjoint_II_III C_min C_flow C ⟨h1, h2⟩

theorem regime_set_disjoint_I_III (C_min C_flow : ℝ) (hlt : C_min < C_flow) :
    Disjoint (Set.Ico 0 C_min) (Set.Ici C_flow) := by
  rw [Set.disjoint_left]
  intro C h1 h2
  exact regime_disjoint_I_III C_min C_flow C hlt ⟨h1, h2⟩

/-! ### Exact Witness 5 Rational Enclosures (`wave68-cmin-map/W68_GLOBAL_CMIN_MAP.md`) -/

def w5CminLoQ : ℚ := 2641 / 1000000
def w5CminHiQ : ℚ := 2642 / 1000000
def w5KvisLoQ : ℚ := 3045 / 1000000
def w5KvisHiQ : ℚ := 3046 / 1000000
def w5Cflow022LoQ : ℚ := 36308 / 1000000
def w5Cflow022HiQ : ℚ := 36309 / 1000000
def w5Cflow020LoQ : ℚ := 39517 / 1000000
def w5Cflow020HiQ : ℚ := 39518 / 1000000
def w5Cflow018LoQ : ℚ := 42704 / 1000000
def w5Cflow018HiQ : ℚ := 42705 / 1000000
def w5BenchQ : ℚ := 1 / 20
def w5GinvLoQ : ℚ := 101486 / 1000000
def w5GinvHiQ : ℚ := 101487 / 1000000
def w5GvisLoQ : ℚ := 104128 / 1000000
def w5GvisHiQ : ℚ := 104129 / 1000000

/-- Exact `ℚ` proof of the strict 9-boundary separation for Witness 5:
`0 < C_min < K_vis < C_flow(0.22) < C_flow(0.20) < C_flow(0.18) < 0.05 < G_inv < G_vis`. -/
theorem w5_nine_boundary_order_Q :
    (0 : ℚ) < w5CminLoQ ∧
    w5CminHiQ < w5KvisLoQ ∧
    w5KvisHiQ < w5Cflow022LoQ ∧
    w5Cflow022HiQ < w5Cflow020LoQ ∧
    w5Cflow020HiQ < w5Cflow018LoQ ∧
    w5Cflow018HiQ < w5BenchQ ∧
    w5BenchQ < w5GinvLoQ ∧
    w5GinvHiQ < w5GvisLoQ := by
  unfold w5CminLoQ w5CminHiQ w5KvisLoQ w5KvisHiQ
    w5Cflow022LoQ w5Cflow022HiQ w5Cflow020LoQ w5Cflow020HiQ
    w5Cflow018LoQ w5Cflow018HiQ w5BenchQ w5GinvLoQ w5GinvHiQ w5GvisLoQ
  norm_num

/-- Exact interval-arithmetic consistency: `G_vis - G_inv` bracket contains
`[w5CminLoQ, w5CminHiQ]`. -/
theorem w5_cmin_interval_consistent_Q :
    w5GvisLoQ - w5GinvHiQ ≤ w5CminLoQ ∧ w5CminHiQ ≤ w5GvisHiQ - w5GinvLoQ := by
  unfold w5GvisLoQ w5GvisHiQ w5GinvLoQ w5GinvHiQ w5CminLoQ w5CminHiQ
  norm_num

/-- Structure certifying a real Witness 5 parameter tuple lying inside the exact
rational enclosures. -/
structure W5Params where
  cMin : ℝ
  kVis : ℝ
  cFlow022 : ℝ
  cFlow020 : ℝ
  cFlow018 : ℝ
  gInv : ℝ
  gVis : ℝ
  hcMin_lo : (w5CminLoQ : ℝ) ≤ cMin
  hcMin_hi : cMin ≤ (w5CminHiQ : ℝ)
  hkVis_lo : (w5KvisLoQ : ℝ) ≤ kVis
  hkVis_hi : kVis ≤ (w5KvisHiQ : ℝ)
  hcFlow022_lo : (w5Cflow022LoQ : ℝ) ≤ cFlow022
  hcFlow022_hi : cFlow022 ≤ (w5Cflow022HiQ : ℝ)
  hcFlow020_lo : (w5Cflow020LoQ : ℝ) ≤ cFlow020
  hcFlow020_hi : cFlow020 ≤ (w5Cflow020HiQ : ℝ)
  hcFlow018_lo : (w5Cflow018LoQ : ℝ) ≤ cFlow018
  hcFlow018_hi : cFlow018 ≤ (w5Cflow018HiQ : ℝ)
  hgInv_lo : (w5GinvLoQ : ℝ) ≤ gInv
  hgInv_hi : gInv ≤ (w5GinvHiQ : ℝ)
  hgVis_lo : (w5GvisLoQ : ℝ) ≤ gVis
  hgVis_hi : gVis ≤ (w5GvisHiQ : ℝ)

/-- Every real realization of Witness 5 satisfies the strict 9-boundary ordering. -/
theorem w5_nine_boundary_order (p : W5Params) :
    0 < p.cMin ∧
    p.cMin < p.kVis ∧
    p.kVis < p.cFlow022 ∧
    p.cFlow022 < p.cFlow020 ∧
    p.cFlow020 < p.cFlow018 ∧
    p.cFlow018 < (w5BenchQ : ℝ) ∧
    (w5BenchQ : ℝ) < p.gInv ∧
    p.gInv < p.gVis := by
  have hQ := w5_nine_boundary_order_Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < (w5CminLoQ : ℝ) := by exact_mod_cast hQ.1
    linarith [p.hcMin_lo]
  · have : (w5CminHiQ : ℝ) < (w5KvisLoQ : ℝ) := by exact_mod_cast hQ.2.1
    linarith [p.hcMin_hi, p.hkVis_lo]
  · have : (w5KvisHiQ : ℝ) < (w5Cflow022LoQ : ℝ) := by exact_mod_cast hQ.2.2.1
    linarith [p.hkVis_hi, p.hcFlow022_lo]
  · have : (w5Cflow022HiQ : ℝ) < (w5Cflow020LoQ : ℝ) := by exact_mod_cast hQ.2.2.2.1
    linarith [p.hcFlow022_hi, p.hcFlow020_lo]
  · have : (w5Cflow020HiQ : ℝ) < (w5Cflow018LoQ : ℝ) := by exact_mod_cast hQ.2.2.2.2.1
    linarith [p.hcFlow020_hi, p.hcFlow018_lo]
  · have : (w5Cflow018HiQ : ℝ) < (w5BenchQ : ℝ) := by exact_mod_cast hQ.2.2.2.2.2.1
    linarith [p.hcFlow018_hi]
  · have : (w5BenchQ : ℝ) < (w5GinvLoQ : ℝ) := by exact_mod_cast hQ.2.2.2.2.2.2.1
    linarith [p.hgInv_lo]
  · have : (w5GinvHiQ : ℝ) < (w5GvisLoQ : ℝ) := by exact_mod_cast hQ.2.2.2.2.2.2.2
    linarith [p.hgInv_hi, p.hgVis_lo]

/-- Exact Witness 5 global regime partition covering all `C ≥ 0` with zero gaps or overlaps. -/
theorem w5_regime_unique_partition (p : W5Params) (C : ℝ) (hC : 0 ≤ C) :
    (inRegimeI p.cMin C ∧ ¬ inRegimeII p.cMin p.cFlow018 C ∧ ¬ inRegimeIII p.cFlow018 C) ∨
    (¬ inRegimeI p.cMin C ∧ inRegimeII p.cMin p.cFlow018 C ∧ ¬ inRegimeIII p.cFlow018 C) ∨
    (¬ inRegimeI p.cMin C ∧ ¬ inRegimeII p.cMin p.cFlow018 C ∧ inRegimeIII p.cFlow018 C) := by
  have hord := w5_nine_boundary_order p
  have hlt : p.cMin < p.cFlow018 := by linarith [hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1]
  exact regime_unique_partition p.cMin p.cFlow018 C hlt hC

/-- For every Witness 5 realization, `C = 0.05` lies strictly inside Regime III. -/
theorem w5_bench_in_regimeIII (p : W5Params) :
    inRegimeIII p.cFlow018 (w5BenchQ : ℝ) := by
  exact le_of_lt (w5_nine_boundary_order p).2.2.2.2.2.1

/-- For every Witness 5 realization, `0 < kVis ≤ 1`, so `valueEnv` is literally 1-Lipschitz. -/
theorem w5_valueEnv_one_lipschitz (p : W5Params) (C₁ C₂ : ℝ) :
    |valueEnv p.gVis p.kVis p.gInv C₁ - valueEnv p.gVis p.kVis p.gInv C₂| ≤ |C₁ - C₂| := by
  have hK0 : 0 ≤ p.kVis := by
    have hlo : (0 : ℝ) < (w5KvisLoQ : ℝ) := by unfold w5KvisLoQ; norm_num
    linarith [p.hkVis_lo]
  have hK1 : p.kVis ≤ 1 := by
    have hhi : (w5KvisHiQ : ℝ) ≤ 1 := by unfold w5KvisHiQ; norm_num
    linarith [p.hkVis_hi]
  exact valueEnv_one_lipschitz_of_le_one p.gVis p.kVis p.gInv C₁ C₂ hK0 hK1

/-! ## Section 3: Monotone Participation Threshold `z_IC(C, B)` -/

/-- Participation threshold with budget/penalty `B` entering additively in the numerator:
`zICSub G K D C B = max 0 ((G C - B - C * K) / D)`.
At `B = 0`, this equals `max 0 ((G C - C * K) / D)`. -/
noncomputable def zICSub (G : ℝ → ℝ) (K D C B : ℝ) : ℝ :=
  max 0 ((G C - B - C * K) / D)

/-- Participation threshold with budget parameter `B` entering via a positive
monotone detector denominator `D B`: `zICDiv G K D C B = max 0 ((G C - C * K) / D B)`. -/
noncomputable def zICDiv (G : ℝ → ℝ) (K : ℝ) (D : ℝ → ℝ) (C B : ℝ) : ℝ :=
  max 0 ((G C - C * K) / D B)

/-- Nonnegativity of `zICSub`. -/
theorem zICSub_nonneg (G : ℝ → ℝ) (K D C B : ℝ) :
    0 ≤ zICSub G K D C B :=
  le_max_left _ _

/-- Reduction at `B = 0`. -/
theorem zICSub_zero_B (G : ℝ → ℝ) (K D C : ℝ) :
    zICSub G K D C 0 = max 0 ((G C - C * K) / D) := by
  simp [zICSub]

/-- Exact zero-deterrence characterization for `zICSub` when `D > 0`. -/
theorem zICSub_eq_zero_iff (G : ℝ → ℝ) (K D C B : ℝ) (hD : 0 < D) :
    zICSub G K D C B = 0 ↔ G C ≤ B + C * K := by
  unfold zICSub
  rw [max_eq_left_iff, div_nonpos_iff]
  constructor
  · rintro (⟨_, hD0⟩ | ⟨hnum, _⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, le_of_lt hD⟩

/-- Antitonicity of `zICSub` in `C` (when `G` is antitone, `K ≥ 0`, `D > 0`). -/
theorem zICSub_antitone_C (G : ℝ → ℝ) (K D B : ℝ)
    (hG : Antitone G) (hK : 0 ≤ K) (hD : 0 < D) :
    Antitone (fun C => zICSub G K D C B) := by
  intro C₁ C₂ hC
  unfold zICSub
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (le_of_lt hD)
  have hGC : G C₂ ≤ G C₁ := hG hC
  have hCK : C₁ * K ≤ C₂ * K := mul_le_mul_of_nonneg_right hC hK
  linarith

/-- Antitonicity of `zICSub` in `B` (when `D > 0`). -/
theorem zICSub_antitone_B (G : ℝ → ℝ) (K D C : ℝ) (hD : 0 < D) :
    Antitone (fun B => zICSub G K D C B) := by
  intro B₁ B₂ hB
  unfold zICSub
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (le_of_lt hD)
  linarith

/-- Joint antitonicity of `zICSub` in `(C, B)`. -/
theorem zICSub_joint_antitone (G : ℝ → ℝ) (K D C₁ C₂ B₁ B₂ : ℝ)
    (hG : Antitone G) (hK : 0 ≤ K) (hD : 0 < D)
    (hC : C₁ ≤ C₂) (hB : B₁ ≤ B₂) :
    zICSub G K D C₂ B₂ ≤ zICSub G K D C₁ B₁ := by
  calc
    zICSub G K D C₂ B₂ ≤ zICSub G K D C₂ B₁ := zICSub_antitone_B G K D C₂ hD hB
    _ ≤ zICSub G K D C₁ B₁ := zICSub_antitone_C G K D B₁ hG hK hD hC

/-- Nonnegativity of `zICDiv`. -/
theorem zICDiv_nonneg (G : ℝ → ℝ) (K : ℝ) (D : ℝ → ℝ) (C B : ℝ) :
    0 ≤ zICDiv G K D C B :=
  le_max_left _ _

/-- Antitonicity of `zICDiv` in `C` (when `G` is antitone, `K ≥ 0`, `D B > 0`). -/
theorem zICDiv_antitone_C (G : ℝ → ℝ) (K : ℝ) (D : ℝ → ℝ) (B : ℝ)
    (hG : Antitone G) (hK : 0 ≤ K) (hDB : 0 < D B) :
    Antitone (fun C => zICDiv G K D C B) := by
  intro C₁ C₂ hC
  unfold zICDiv
  apply max_le_max_left
  apply div_le_div_of_nonneg_right _ (le_of_lt hDB)
  have hGC : G C₂ ≤ G C₁ := hG hC
  have hCK : C₁ * K ≤ C₂ * K := mul_le_mul_of_nonneg_right hC hK
  linarith

/-- Antitonicity of `zICDiv` in `B` when `D` is positive and monotone nondecreasing
(and the numerator is nonnegative; when the numerator is negative both sides equal `0`). -/
theorem zICDiv_antitone_B (G : ℝ → ℝ) (K : ℝ) (D : ℝ → ℝ) (C B₁ B₂ : ℝ)
    (hDpos : 0 < D B₁) (hDmono : D B₁ ≤ D B₂) :
    zICDiv G K D C B₂ ≤ zICDiv G K D C B₁ := by
  unfold zICDiv
  by_cases hnum : 0 ≤ G C - C * K
  · apply max_le_max_left
    exact div_le_div_of_nonneg_left hnum hDpos hDmono
  · push Not at hnum
    have hD2 : 0 < D B₂ := lt_of_lt_of_le hDpos hDmono
    have h1 : (G C - C * K) / D B₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hnum) (le_of_lt hDpos)
    have h2 : (G C - C * K) / D B₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hnum) (le_of_lt hD2)
    rw [max_eq_left h1, max_eq_left h2]

/-- Joint antitonicity of `zICDiv` in `(C, B)`. -/
theorem zICDiv_joint_antitone (G : ℝ → ℝ) (K : ℝ) (D : ℝ → ℝ) (C₁ C₂ B₁ B₂ : ℝ)
    (hG : Antitone G) (hK : 0 ≤ K) (hDpos : 0 < D B₁) (hDmono : D B₁ ≤ D B₂)
    (hC : C₁ ≤ C₂) :
    zICDiv G K D C₂ B₂ ≤ zICDiv G K D C₁ B₁ := by
  calc
    zICDiv G K D C₂ B₂ ≤ zICDiv G K D C₂ B₁ := zICDiv_antitone_B G K D C₂ B₁ B₂ hDpos hDmono
    _ ≤ zICDiv G K D C₁ B₁ := zICDiv_antitone_C G K D B₁ hG hK hDpos hC

/-- Direct instantiation: using `valueEnv` as `G(C)` yields a jointly antitone
participation threshold `zICSub`. -/
theorem zICSub_valueEnv_joint_antitone (G_vis K_vis G_inv K D C₁ C₂ B₁ B₂ : ℝ)
    (hKvis : 0 ≤ K_vis) (hK : 0 ≤ K) (hD : 0 < D)
    (hC : C₁ ≤ C₂) (hB : B₁ ≤ B₂) :
    zICSub (valueEnv G_vis K_vis G_inv) K D C₂ B₂ ≤
      zICSub (valueEnv G_vis K_vis G_inv) K D C₁ B₁ :=
  zICSub_joint_antitone (valueEnv G_vis K_vis G_inv) K D C₁ C₂ B₁ B₂
    (valueEnv_antitone G_vis K_vis G_inv hKvis) hK hD hC hB

/-! ## Section 4: Concrete Semantic Witnesses (`ℝ` and `ℚ`, zero `native_decide`) -/

/-- Witness 1: Exact switching behavior of `valueEnv` with `G_vis = 1/5`, `K_vis = 1/2`,
`G_inv = 1/10`, so `C_switch = 1/5`. -/
theorem witness_envelope_switch :
    cSwitch (1 / 5) (1 / 10) (1 / 2) = 1 / 5 ∧
    valueEnv (1 / 5) (1 / 2) (1 / 10) (1 / 10) = 3 / 20 ∧
    valueEnv (1 / 5) (1 / 2) (1 / 10) (1 / 5) = 1 / 10 ∧
    valueEnv (1 / 5) (1 / 2) (1 / 10) (3 / 10) = 1 / 10 := by
  unfold cSwitch valueEnv
  norm_num

/-- Witness 2: Formulation B1 (`K_vis = 1`) rational Witness 5 midpoint switch. -/
theorem witness_b1_switch_Q :
    cSwitchQ (104128 / 1000000) (101487 / 1000000) 1 = 2641 / 1000000 ∧
    valueEnvQ (104128 / 1000000) 1 (101487 / 1000000) 0 = 104128 / 1000000 ∧
    valueEnvQ (104128 / 1000000) 1 (101487 / 1000000) (2641 / 1000000) = 101487 / 1000000 ∧
    valueEnvQ (104128 / 1000000) 1 (101487 / 1000000) (1 / 20) = 101487 / 1000000 := by
  unfold cSwitchQ valueEnvQ
  norm_num

/-- Witness 3: Concrete points placed in Regimes I, II, and III using Witness 5 bounds. -/
theorem witness_w5_regime_placement :
    inRegimeI (w5CminLoQ : ℝ) (1 / 1000) ∧
    inRegimeII (w5CminHiQ : ℝ) (w5Cflow018LoQ : ℝ) (2 / 100) ∧
    inRegimeIII (w5Cflow018HiQ : ℝ) (1 / 20) := by
  unfold inRegimeI inRegimeII inRegimeIII w5CminLoQ w5CminHiQ w5Cflow018LoQ w5Cflow018HiQ
  norm_num

/-- Witness 4: Concrete strict antitonicity and deterrence of `zICSub`. -/
theorem witness_zICSub_monotone :
    zICSub (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (1 / 2) 0 0 = 2 / 5 ∧
    zICSub (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (1 / 2) (1 / 10) 0 = 7 / 25 ∧
    zICSub (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (1 / 2) 0 (1 / 20) = 3 / 10 ∧
    zICSub (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (1 / 2) 1 0 = 0 := by
  unfold zICSub valueEnv
  norm_num

/-- Witness 5: Concrete strict antitonicity of `zICDiv` in `B`. -/
theorem witness_zICDiv_monotone :
    zICDiv (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (fun B => 1 + B) 0 0 = 1 / 5 ∧
    zICDiv (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (fun B => 1 + B) 0 1 = 1 / 10 ∧
    zICDiv (valueEnv (1 / 5) (1 / 2) (1 / 10)) (1 / 10) (fun B => 1 + B) 1 0 = 0 := by
  unfold zICDiv valueEnv
  norm_num

end Wave69.GlobalPhaseBoundary

/-! ## Axiom Audit -/

#print axioms Wave69.GlobalPhaseBoundary.valueEnv_antitone
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_antitoneOn_nonneg
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_convexOn_univ
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_convexOn_nonneg
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_lipschitz_K
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_one_lipschitz_of_le_one
#print axioms Wave69.GlobalPhaseBoundary.branch_eq_iff_cSwitch
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_at_cSwitch
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_eq_vis_of_le_cSwitch
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_eq_inv_of_ge_cSwitch
#print axioms Wave69.GlobalPhaseBoundary.valueEnv_strict_drop_across_cSwitch
#print axioms Wave69.GlobalPhaseBoundary.b1_cSwitch_eq_diff
#print axioms Wave69.GlobalPhaseBoundary.valueEnvQ_antitone
#print axioms Wave69.GlobalPhaseBoundary.regime_cover
#print axioms Wave69.GlobalPhaseBoundary.regime_unique_partition
#print axioms Wave69.GlobalPhaseBoundary.regime_set_union_eq
#print axioms Wave69.GlobalPhaseBoundary.w5_nine_boundary_order_Q
#print axioms Wave69.GlobalPhaseBoundary.w5_cmin_interval_consistent_Q
#print axioms Wave69.GlobalPhaseBoundary.w5_nine_boundary_order
#print axioms Wave69.GlobalPhaseBoundary.w5_regime_unique_partition
#print axioms Wave69.GlobalPhaseBoundary.w5_bench_in_regimeIII
#print axioms Wave69.GlobalPhaseBoundary.w5_valueEnv_one_lipschitz
#print axioms Wave69.GlobalPhaseBoundary.zICSub_eq_zero_iff
#print axioms Wave69.GlobalPhaseBoundary.zICSub_joint_antitone
#print axioms Wave69.GlobalPhaseBoundary.zICDiv_joint_antitone
#print axioms Wave69.GlobalPhaseBoundary.zICSub_valueEnv_joint_antitone
#print axioms Wave69.GlobalPhaseBoundary.witness_envelope_switch
#print axioms Wave69.GlobalPhaseBoundary.witness_b1_switch_Q
#print axioms Wave69.GlobalPhaseBoundary.witness_w5_regime_placement
#print axioms Wave69.GlobalPhaseBoundary.witness_zICSub_monotone
#print axioms Wave69.GlobalPhaseBoundary.witness_zICDiv_monotone
