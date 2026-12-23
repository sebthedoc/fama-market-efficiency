import Mathlib

/-!
# Module #53: `RationalPartitionG3.lean` (T4P-G3 Contiguous Rational Partition Checker)

Formalizes the standalone rational partition checker and soundness bridge for the
T4P-G3 continuum certificate `W121-T4P-G3-800` covering `[9/50, 11/50]` (`[0.18, 0.22]`)
with 800 exact uniform tiles of width `1/20000` (`5e-5`), gap `0/1`, and strict negative
upper margin `max_D_ub_b < 0` on every tile (worst tile index 217:
`[3817/20000, 1909/10000]`, `max_D_ub_b = -2.154087429e-11`).

Contents:
1. **Executable contiguous rational partition checker**
   `checkChain : List (ℚ × ℚ × ℚ) → ℚ → ℚ → Bool`
   checking exact endpoint equality (`a = lo`), strict positive width (`a < b`),
   strict negative margin (`m < 0`), and recursive contiguity to `hi`.
2. **Characterization & structural properties**:
   exact `Bool ↔ Prop` equivalence (`checkChain_iff`), endpoint ordering
   (`checkChain_le`), nonemptiness when `lo < hi`, exact total-width / zero-gap
   conservation (`sumWidths_eq`), universal strict negative margins
   (`checkChain_margins_neg`), singleton lemma, and shard concatenation
   (`checkChain_append`).
3. **Rational and real interval soundness theorems**:
   - `checkChain_cover_rat` / `checkChain_sound_rat`
   - `checkChain_enclosure_neg_rat`
   - `checkChain_cover_real` / `checkChain_sound_real`
   - `checkChain_enclosure_neg_real`
   (under explicit local enclosure hypothesis `D x ≤ (t.2.2 : ℝ)` on each tile).
4. **Canonical G3 domain constants, worst-tile Lean discharge, and negative witnesses**:
   exact domain `[9/50, 11/50]`, `800 × (1/20000) = 1/25`, exact worst tile
   `[3817/20000, 1909/10000]` with margin `-2154087429 / 10^20`, plus its
   3-tile canonical neighborhood (`216, 217, 218`), and kernel-verified rejection
   witnesses for all 5 mutation classes (missing tile, shifted endpoint, gap,
   non-positive margin, swapped order).

Strictly self-contained; zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
-/

set_option autoImplicit false

namespace Fama.RationalPartitionG3

/-! ## Section 1: Executable Contiguous Rational Partition Checker -/

/-- Exact validity predicate for a single rational partition tile `(a, b, m)`:
strictly positive width (`a < b`) and strictly negative margin upper bound (`m < 0`). -/
def tileValid (t : ℚ × ℚ × ℚ) : Prop :=
  t.1 < t.2.1 ∧ t.2.2 < 0

/-- Executable checker verifying that `tiles` forms an exact, gap-free, overlap-free,
strictly positive-width contiguous rational partition of `[lo, hi]` with strictly negative
margin `m < 0` on every tile. -/
def checkChain : List (ℚ × ℚ × ℚ) → ℚ → ℚ → Bool
  | [], lo, hi => decide (lo = hi)
  | (a, b, m) :: rest, lo, hi =>
      decide (a = lo) && decide (a < b) && decide (m < 0) && checkChain rest b hi

/-- Sum of tile widths `∑ (b - a)` over a list of tiles. -/
def sumWidths : List (ℚ × ℚ × ℚ) → ℚ
  | [] => 0
  | (a, b, _) :: rest => (b - a) + sumWidths rest

/-- Total gap measure between `hi - lo` and the sum of tile widths. -/
def gapMeasure (tiles : List (ℚ × ℚ × ℚ)) (lo hi : ℚ) : ℚ :=
  (hi - lo) - sumWidths tiles

/-- Declarative inductive specification of a valid contiguous rational chain. -/
inductive IsChain : List (ℚ × ℚ × ℚ) → ℚ → ℚ → Prop where
  | nil (x : ℚ) : IsChain [] x x
  | cons {a b m lo hi : ℚ} {rest : List (ℚ × ℚ × ℚ)}
      (ha : a = lo) (hab : a < b) (hm : m < 0)
      (hrest : IsChain rest b hi) :
      IsChain ((a, b, m) :: rest) lo hi

/-! ## Section 2: Characterization & Structural Properties -/

theorem checkChain_iff (tiles : List (ℚ × ℚ × ℚ)) (lo hi : ℚ) :
    checkChain tiles lo hi = true ↔ IsChain tiles lo hi := by
  induction tiles generalizing lo with
  | nil =>
      simp only [checkChain, decide_eq_true_eq]
      constructor
      · intro h; subst h; exact IsChain.nil lo
      · intro h; cases h; rfl
  | cons t rest ih =>
      rcases t with ⟨a, b, m⟩
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨⟨⟨ha, hab⟩, hm⟩, hrest⟩
        exact IsChain.cons ha hab hm hrest
      · intro h
        cases h with
        | cons ha hab hm hrest =>
            exact ⟨⟨⟨ha, hab⟩, hm⟩, hrest⟩

theorem checkChain_le {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) : lo ≤ hi := by
  rw [checkChain_iff] at h
  induction h with
  | nil x => exact le_refl x
  | cons ha hab _ _ ih =>
      subst ha
      exact le_trans (le_of_lt hab) ih

theorem checkChain_nonempty_of_lt {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) (hlt : lo < hi) : tiles ≠ [] := by
  intro hempty
  subst hempty
  simp only [checkChain, decide_eq_true_eq] at h
  exact ne_of_lt hlt h

theorem checkChain_sumWidths {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) :
    sumWidths tiles = hi - lo := by
  rw [checkChain_iff] at h
  induction h with
  | nil x =>
      simp [sumWidths]
  | cons ha _ _ _ ih =>
      subst ha
      simp only [sumWidths, ih]
      ring

theorem checkChain_gap_zero {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) :
    gapMeasure tiles lo hi = 0 := by
  simp [gapMeasure, checkChain_sumWidths h]

theorem checkChain_all_valid {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) :
    ∀ t ∈ tiles, tileValid t := by
  rw [checkChain_iff] at h
  induction h with
  | nil _ =>
      intro t ht
      cases ht
  | cons _ hab hm _ ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ⟨hab, hm⟩
      · exact ih t hmem

theorem checkChain_margins_neg {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (h : checkChain tiles lo hi = true) :
    ∀ t ∈ tiles, t.2.2 < 0 := by
  intro t ht
  exact (checkChain_all_valid h t ht).2

theorem checkChain_singleton (a b m : ℚ) :
    checkChain [(a, b, m)] a b = true ↔ a < b ∧ m < 0 := by
  simp [checkChain, Bool.and_eq_true, decide_eq_true_eq]

theorem checkChain_append {t₁ t₂ : List (ℚ × ℚ × ℚ)} {lo mid hi : ℚ}
    (h₁ : checkChain t₁ lo mid = true)
    (h₂ : checkChain t₂ mid hi = true) :
    checkChain (t₁ ++ t₂) lo hi = true := by
  rw [checkChain_iff] at h₁ h₂ ⊢
  induction h₁ with
  | nil x => exact h₂
  | cons ha hab hm _ ih => exact IsChain.cons ha hab hm (ih h₂)

/-! ## Section 3: Rational & Real Interval Soundness Theorems -/

/-- Rational coverage: for any non-degenerate valid chain (`lo < hi`), every rational
`v ∈ [lo, hi]` lies in at least one valid tile `t ∈ tiles` with `t.1 < t.2.1` and `t.2.2 < 0`. -/
theorem checkChain_cover_rat {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi) :
    ∀ v : ℚ, lo ≤ v → v ≤ hi →
      ∃ t ∈ tiles, t.1 ≤ v ∧ v ≤ t.2.1 ∧ t.1 < t.2.1 ∧ t.2.2 < 0 := by
  rw [checkChain_iff] at hchain
  induction hchain with
  | nil x =>
      exact absurd hlt (lt_irrefl x)
  | @cons a b m lo hi rest ha hab hm hrest ih =>
      subst ha
      intro v hlv hvh
      by_cases hvb : v ≤ b
      · exact ⟨(a, b, m), List.mem_cons_self, hlv, hvb, hab, hm⟩
      · have hbv : b ≤ v := le_of_not_ge hvb
        have hbhi : b ≤ hi := checkChain_le ((checkChain_iff rest b hi).mpr hrest)
        have hlt_rest : b < hi := lt_of_lt_of_le (lt_of_not_ge hvb) hvh
        obtain ⟨t, htmem, ht1, ht2, htw, htm⟩ := ih hlt_rest v hbv hvh
        exact ⟨t, List.mem_cons_of_mem _ htmem, ht1, ht2, htw, htm⟩

/-- Rational soundness theorem: if `checkChain tiles lo hi = true` (with `lo < hi`) and
every valid tile `t ∈ tiles` implies `P v` for all `v ∈ [t.1, t.2.1]`, then `P v` holds
for all rational `v ∈ [lo, hi]`. -/
theorem checkChain_sound_rat (P : ℚ → Prop)
    {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi)
    (hlocal : ∀ t ∈ tiles, t.1 < t.2.1 → t.2.2 < 0 →
      ∀ v : ℚ, t.1 ≤ v → v ≤ t.2.1 → P v) :
    ∀ v : ℚ, lo ≤ v → v ≤ hi → P v := by
  intro v hlv hvh
  obtain ⟨t, htmem, ht1, ht2, htw, htm⟩ := checkChain_cover_rat hchain hlt v hlv hvh
  exact hlocal t htmem htw htm v ht1 ht2

/-- Rational negative-enclosure corollary: if `D v ≤ t.2.2` holds on every tile of a
verified chain, then `D v < 0` for every rational `v ∈ [lo, hi]`. -/
theorem checkChain_enclosure_neg_rat (D : ℚ → ℚ)
    {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi)
    (hencl : ∀ t ∈ tiles, t.1 < t.2.1 →
      ∀ v : ℚ, t.1 ≤ v → v ≤ t.2.1 → D v ≤ t.2.2) :
    ∀ v : ℚ, lo ≤ v → v ≤ hi → D v < 0 := by
  exact checkChain_sound_rat (fun v => D v < 0) hchain hlt fun t ht htw htm v hv1 hv2 =>
    lt_of_le_of_lt (hencl t ht htw v hv1 hv2) htm

/-- Real coverage: for any non-degenerate valid chain (`lo < hi`), every real number
`x ∈ [(lo : ℝ), (hi : ℝ)]` lies in at least one valid tile `t ∈ tiles`. -/
theorem checkChain_cover_real {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
      ∃ t ∈ tiles, (t.1 : ℝ) ≤ x ∧ x ≤ (t.2.1 : ℝ) ∧ t.1 < t.2.1 ∧ t.2.2 < 0 := by
  rw [checkChain_iff] at hchain
  induction hchain with
  | nil x =>
      exact absurd hlt (lt_irrefl x)
  | @cons a b m lo hi rest ha hab hm hrest ih =>
      subst ha
      intro x hax hxh
      by_cases hxb : x ≤ (b : ℝ)
      · exact ⟨(a, b, m), List.mem_cons_self, hax, hxb, hab, hm⟩
      · have hbx : (b : ℝ) ≤ x := le_of_not_ge hxb
        have hlt_real : (b : ℝ) < (hi : ℝ) := lt_of_lt_of_le (lt_of_not_ge hxb) hxh
        have hlt_rest : b < hi := by exact_mod_cast hlt_real
        obtain ⟨t, htmem, ht1, ht2, htw, htm⟩ := ih hlt_rest x hbx hxh
        exact ⟨t, List.mem_cons_of_mem _ htmem, ht1, ht2, htw, htm⟩

/-- Real interval soundness theorem: if `checkChain tiles lo hi = true` (with `lo < hi`)
and every valid tile `t ∈ tiles` yields `P x` on `[(t.1 : ℝ), (t.2.1 : ℝ)]`, then
`P x` holds for all real `x ∈ [(lo : ℝ), (hi : ℝ)]`. -/
theorem checkChain_sound_real (P : ℝ → Prop)
    {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi)
    (hlocal : ∀ t ∈ tiles, t.1 < t.2.1 → t.2.2 < 0 →
      ∀ x : ℝ, (t.1 : ℝ) ≤ x → x ≤ (t.2.1 : ℝ) → P x) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → P x := by
  intro x hlx hxh
  obtain ⟨t, htmem, ht1, ht2, htw, htm⟩ := checkChain_cover_real hchain hlt x hlx hxh
  exact hlocal t htmem htw htm x ht1 ht2

/-- G3 real enclosure corollary: if an interval-certified upper bound guarantees
`D x ≤ (t.2.2 : ℝ)` for every real `x ∈ [(t.1 : ℝ), (t.2.1 : ℝ)]` on each tile of a
verified chain, then `D x < 0` for every real `x ∈ [(lo : ℝ), (hi : ℝ)]`. -/
theorem checkChain_enclosure_neg_real (D : ℝ → ℝ)
    {tiles : List (ℚ × ℚ × ℚ)} {lo hi : ℚ}
    (hchain : checkChain tiles lo hi = true) (hlt : lo < hi)
    (hencl : ∀ t ∈ tiles, t.1 < t.2.1 →
      ∀ x : ℝ, (t.1 : ℝ) ≤ x → x ≤ (t.2.1 : ℝ) → D x ≤ (t.2.2 : ℝ)) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → D x < 0 := by
  exact checkChain_sound_real (fun x => D x < 0) hchain hlt fun t ht htw htm x hx1 hx2 => by
    have hm_real : (t.2.2 : ℝ) < 0 := by exact_mod_cast htm
    exact lt_of_le_of_lt (hencl t ht htw x hx1 hx2) hm_real

/-! ## Section 4: Canonical G3 Domain, Worst-Tile Discharge & Negative Witnesses -/

/-- Exact lower endpoint of the T4P-G3 continuum domain (`0.18`). -/
def g3Lo : ℚ := 9 / 50

/-- Exact upper endpoint of the T4P-G3 continuum domain (`0.22`). -/
def g3Hi : ℚ := 11 / 50

/-- Exact uniform tile width (`5e-5`). -/
def g3Dv : ℚ := 1 / 20000

/-- Exact total covered measure (`0.04`). -/
def g3ExpectedWidth : ℚ := 1 / 25

theorem g3_domain_lt : g3Lo < g3Hi := by
  norm_num [g3Lo, g3Hi]

theorem g3_domain_width : g3Hi - g3Lo = g3ExpectedWidth := by
  norm_num [g3Lo, g3Hi, g3ExpectedWidth]

theorem g3_grid_count : (800 : ℚ) * g3Dv = g3Hi - g3Lo := by
  norm_num [g3Lo, g3Hi, g3Dv]

/-- Canonical tile 216 (immediately before the worst tile). -/
def tile216 : ℚ × ℚ × ℚ :=
  (477 / 2500, 3817 / 20000, -4804792109 / 100000000000000000)

/-- Exact worst-margin canonical tile (index 217): `[3817/20000, 1909/10000]`. -/
def worstTileLo : ℚ := 3817 / 20000

/-- Upper endpoint of the worst-margin canonical tile (index 217). -/
def worstTileHi : ℚ := 1909 / 10000

/-- Exact rational form of `max_D_ub_b = -2.154087429e-11` on tile 217. -/
def worstTileMargin : ℚ := -2154087429 / 100000000000000000000

/-- Single worst canonical tile `(lo, hi, max_D_ub_b)`. -/
def worstTile : ℚ × ℚ × ℚ :=
  (worstTileLo, worstTileHi, worstTileMargin)

/-- Canonical tile 218 (immediately after the worst tile). -/
def tile218 : ℚ × ℚ × ℚ :=
  (1909 / 10000, 3819 / 20000, -3147268933 / 50000000000000000)

/-- Three-tile canonical neighborhood surrounding the worst tile. -/
def worstNeighborhood : List (ℚ × ℚ × ℚ) :=
  [tile216, worstTile, tile218]

theorem worstTile_lt : worstTileLo < worstTileHi := by
  norm_num [worstTileLo, worstTileHi]

theorem worstTile_width : worstTileHi - worstTileLo = g3Dv := by
  norm_num [worstTileLo, worstTileHi, g3Dv]

theorem worstTile_in_g3 : g3Lo ≤ worstTileLo ∧ worstTileHi ≤ g3Hi := by
  constructor <;> norm_num [g3Lo, g3Hi, worstTileLo, worstTileHi]

theorem worstTile_margin_neg : worstTileMargin < 0 := by
  norm_num [worstTileMargin]

/-- Formal Lean discharge of the single worst G3 tile chain check. -/
theorem worstTile_checkChain :
    checkChain [worstTile] worstTileLo worstTileHi = true := by
  rw [show [worstTile] = [(worstTileLo, worstTileHi, worstTileMargin)] from rfl,
      checkChain_singleton]
  exact ⟨worstTile_lt, worstTile_margin_neg⟩

theorem worstTile_gap_zero :
    gapMeasure [worstTile] worstTileLo worstTileHi = 0 :=
  checkChain_gap_zero worstTile_checkChain

/-- Formal Lean discharge of the 3-tile canonical neighborhood around tile 217. -/
theorem worstNeighborhood_checkChain :
    checkChain worstNeighborhood (477 / 2500) (3819 / 20000) = true := by
  simp only [worstNeighborhood, tile216, worstTile, tile218,
             worstTileLo, worstTileHi, worstTileMargin,
             checkChain, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

/-- Soundness instantiation on the single worst canonical tile over `ℝ`. -/
theorem worstTile_enclosure_neg_real (D : ℝ → ℝ)
    (hencl : ∀ x : ℝ, (worstTileLo : ℝ) ≤ x → x ≤ (worstTileHi : ℝ) →
      D x ≤ (worstTileMargin : ℝ)) :
    ∀ x : ℝ, (worstTileLo : ℝ) ≤ x → x ≤ (worstTileHi : ℝ) → D x < 0 := by
  refine checkChain_enclosure_neg_real D worstTile_checkChain worstTile_lt ?_
  intro t ht _ x hx1 hx2
  rw [List.mem_singleton] at ht
  subst ht
  exact hencl x hx1 hx2

/-! ### Kernel-Verified Negative Witnesses (5 Failure Modes) -/

/-- Rejection witness 1 (missing tile): empty list fails on non-degenerate `[3817/20000, 1909/10000]`. -/
theorem reject_missing_tile :
    checkChain [] worstTileLo worstTileHi = false := by
  simp only [checkChain, decide_eq_false_iff_not]
  exact ne_of_lt worstTile_lt

/-- Rejection witness 2 (shifted endpoint): shifting `worstTileLo` by `+1/100000` fails. -/
theorem reject_shifted_endpoint :
    checkChain [(worstTileLo + 1 / 100000, worstTileHi, worstTileMargin)]
      worstTileLo worstTileHi = false := by
  simp only [checkChain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; left; left
  norm_num [worstTileLo]

/-- Rejection witness 3 (gap): positive gap between tile 216 and shifted tile 217 fails. -/
theorem reject_gap :
    checkChain [tile216, (worstTileLo + 1 / 100000, worstTileHi, worstTileMargin)]
      (477 / 2500) worstTileHi = false := by
  simp only [tile216, checkChain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  left; left; left
  norm_num [worstTileLo]

/-- Rejection witness 4 (non-positive margin): zero margin `0` fails strict negativity check. -/
theorem reject_zero_margin :
    checkChain [(worstTileLo, worstTileHi, 0)] worstTileLo worstTileHi = false := by
  simp only [checkChain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; right
  norm_num

/-- Rejection witness 4b (positive margin): positive margin `+1/10^12` fails. -/
theorem reject_positive_margin :
    checkChain [(worstTileLo, worstTileHi, 1 / 1000000000000)]
      worstTileLo worstTileHi = false := by
  simp only [checkChain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; right
  norm_num

/-- Rejection witness 5 (swapped order): swapping adjacent tiles 216 and 217 fails. -/
theorem reject_swapped_order :
    checkChain [worstTile, tile216] (477 / 2500) worstTileHi = false := by
  simp only [worstTile, worstTileLo, checkChain, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; left; left
  norm_num

end Fama.RationalPartitionG3
