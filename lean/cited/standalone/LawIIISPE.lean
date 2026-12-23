/-
# Track D4: Law III Sequential Entry (SPE) vs. Simultaneous Pure & Symmetric Mixed Nash

Standalone end-to-end Lean 4 formalization of the observed-entry equilibrium-selection
results in `Theorem T(E)` (Wave 2 `SPE_VS_NASH.md`):

## Economic primitives
- Finite pool size `N : ℕ` with `2 ≤ N`.
- Gross per-entrant profit sequence `π : ℕ → ℝ` (1-indexed: `π n` is each entrant's
  gross profit when `n` players enter), satisfying:
  - `∀ n, 1 ≤ n → n ≤ N → 0 < π n`
  - `StrictAntiOn π (Set.Icc 1 N)`
  - `π (N + 1) = 0` (convention `π_{N+1} = 0`; `π_0 = +∞` is encoded in `inRegion`).
- Entry cost `k > 0`.
- Non-knife-edge cost region `m ∈ {0, ..., N}` (`inRegion m`):
  - `m = 0`: `π 1 < k` (no entry),
  - `1 ≤ m ≤ N - 1`: `π (m + 1) < k < π m` (interior region),
  - `m = N`: `0 = π (N + 1) < k < π N` (full entry).

## Main results
1. **Sequential entry (SPE) via backward induction:**
   Define the exact backward-induction outcome `biTotalCount` and the sequential
   strategy subgame-perfect equilibrium predicate `IsSPE`. In every non-knife-edge
   region `m ∈ {0, ..., N}`:
   - `biTotalCount g g.N 0 = m`,
   - every pure `σ` satisfying `IsSPE g σ` coincides with the unique strategy
     `σ* i j = decide (j < m)` at every node `i < N, j ≤ i`,
   - the unique SPE outcome has exact entrant count `m`: the first `m` movers
     enter and the remaining `N - m` stay out.
2. **Simultaneous pure Nash equilibria:**
   For pure profiles represented as entrant subsets `S : Finset (Fin g.N)`, in every
   non-knife-edge region `m ∈ {0, ..., N}`:
   - `IsPureNE g S ↔ S.card = m`,
   - the exact number of pure Nash equilibria is `Nat.choose g.N m`.
3. **Symmetric mixed Nash equilibrium:**
   For `g.expectedEntryGross p = ∑ j ∈ range N, C(N-1, j) p^j (1-p)^(N-1-j) π(j+1)`:
   - `g(0) = π 1` and `g(1) = π N`,
   - `g` is continuous on `ℝ` and strictly decreasing on `[0, 1]` (proved via the
     exact Bernstein derivative identity and `StrictAntiOn π`),
   - for every `k ∈ (π N, π 1)`, there exists a unique symmetric mixed Nash
     equilibrium `p* ∈ (0, 1)` solving `g(p*) = k`, and neither pure `p = 0` nor
     `p = 1` is a symmetric NE.
4. **`N = 2` variance comparison (`V_2^{mix}(z)` vs `V^{SPE}(z)`):**
   In the observed-entry limit (`π₁ = Gmax`, `π₂ = 0`, `z = k / Gmax ∈ (0, 1)`):
   - equilibrium mixing `p* = 1 - z` gives `V_2^{mix}(z) = (z² + 2z) / 3`,
   - `V^{SPE}(z) = 1 / 3`,
   - exact crossover `z* = √2 - 1 ∈ (0, 1)`:
     - `V_2^{mix}(z*) = V^{SPE}(z*)`,
     - `V^{SPE}(z) < V_2^{mix}(z) ↔ √2 - 1 < z` (for `z ≥ 0`),
     - `V_2^{mix}(z) < V^{SPE}(z) ↔ z < √2 - 1` (for `z ≥ 0`).
5. Bundled headline theorem `lawIII_spe_headline`.

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawIIISPE

open Set

/-! ### Primitives of the `N`-player observed-entry game -/

/-- An `N`-player entry game with strictly decreasing 1-indexed gross profits
`π 1 > π 2 > ... > π N > 0 = π (N + 1)` and entry cost `k > 0`. -/
structure EntryGameN where
  N : ℕ
  hN : 2 ≤ N
  π : ℕ → ℝ
  k : ℝ
  hk_pos : 0 < k
  hπ_pos : ∀ n, 1 ≤ n → n ≤ N → 0 < π n
  hπ_strictAnti : StrictAntiOn π (Icc 1 N)
  hπ_succ_zero : π (N + 1) = 0

namespace EntryGameN

lemma hπ_strictAnti_ext (g : EntryGameN) : StrictAntiOn g.π (Icc 1 (g.N + 1)) := by
  intro a ha b hb hab
  by_cases hbN : b ≤ g.N
  · exact g.hπ_strictAnti ⟨ha.1, le_trans (le_of_lt hab) hbN⟩ ⟨hb.1, hbN⟩ hab
  · have hb_eq : b = g.N + 1 := le_antisymm hb.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hbN))
    have haN : a ≤ g.N := by omega
    rw [hb_eq, g.hπ_succ_zero]
    exact g.hπ_pos a ha.1 haN

/-- Non-knife-edge cost region `m ∈ {0, ..., N}`:
- `m = 0`: `π 1 < k`,
- `1 ≤ m ≤ N - 1`: `π (m + 1) < k < π m`,
- `m = N`: `0 = π (N + 1) < k < π N`. -/
def inRegion (g : EntryGameN) (m : ℕ) : Prop :=
  m ≤ g.N ∧ (m = 0 ∨ g.k < g.π m) ∧ g.π (m + 1) < g.k

lemma k_lt_π_of_lt_m (g : EntryGameN) {m n : ℕ} (hm : g.inRegion m) (hnm : n < m) :
    g.k < g.π (n + 1) := by
  have hm0 : m ≠ 0 := by omega
  have hk_lt_m : g.k < g.π m := hm.2.1.resolve_left hm0
  have hle : g.π m ≤ g.π (n + 1) :=
    g.hπ_strictAnti.antitoneOn ⟨by omega, by have := hm.1; omega⟩ ⟨by omega, hm.1⟩ (by omega)
  exact lt_of_lt_of_le hk_lt_m hle

lemma π_lt_k_of_m_le (g : EntryGameN) {m n : ℕ} (hm : g.inRegion m)
    (hmn : m ≤ n) (hnN : n ≤ g.N) :
    g.π (n + 1) < g.k := by
  have hle : g.π (n + 1) ≤ g.π (m + 1) :=
    g.hπ_strictAnti_ext.antitoneOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  exact lt_of_le_of_lt hle hm.2.2

/-! ### Part (a): Sequential entry (SPE) via backward induction -/

/-- Exact backward-induction final entrant count starting from `j` prior
entrants with `r` players remaining (including the current mover). -/
noncomputable def biTotalCount (g : EntryGameN) : ℕ → ℕ → ℕ
  | 0, j => j
  | r + 1, j =>
      let cEnter := biTotalCount g r (j + 1)
      let cOut   := biTotalCount g r j
      if g.k < g.π cEnter then cEnter else cOut

/-- Backward-induction entry action at a node with `r + 1` remaining players
(after the current mover, `r`) and `j` prior entrants. -/
noncomputable def biEnter (g : EntryGameN) (r j : ℕ) : Bool :=
  decide (g.k < g.π (biTotalCount g r (j + 1)))

/-- Outcome count when following a sequential strategy profile `σ i j`
from player index `i` with `r` players remaining and `j` prior entrants. -/
def seqOutcome (σ : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | _, 0, j => j
  | i, r + 1, j =>
      if σ i j then seqOutcome σ (i + 1) r (j + 1)
      else seqOutcome σ (i + 1) r j

/-- Exact backward-induction characterization in any non-knife-edge region `m`:
starting with `j` prior entrants and `r` players remaining (`j + r ≤ N`),
the final entrant count equals `max j (min m (j + r))`. -/
theorem biTotalCount_eq_max_min (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    ∀ r j : ℕ, j + r ≤ g.N → g.biTotalCount r j = max j (min m (j + r))
  | 0, j, _ => by
      simp [biTotalCount]
  | r + 1, j, hjr => by
      have ihE := g.biTotalCount_eq_max_min hm r (j + 1) (by omega)
      have ihO := g.biTotalCount_eq_max_min hm r j (by omega)
      by_cases hjm : j < m
      · have hcE_eq : max (j + 1) (min m (j + 1 + r)) = min m (j + (r + 1)) := by omega
        have hlt_m : min m (j + (r + 1)) - 1 < m := by omega
        have hpos : 1 ≤ min m (j + (r + 1)) := by omega
        have hk_lt : g.k < g.π (min m (j + (r + 1))) := by
          have := g.k_lt_π_of_lt_m hm hlt_m
          have heq : min m (j + (r + 1)) - 1 + 1 = min m (j + (r + 1)) := by omega
          rwa [heq] at this
        simp only [biTotalCount, ihE, hcE_eq, hk_lt, ↓reduceIte]
        omega
      · have hcE_eq : max (j + 1) (min m (j + 1 + r)) = j + 1 := by omega
        have hπ_lt : g.π (j + 1) < g.k :=
          g.π_lt_k_of_m_le hm (by omega) (by omega)
        simp only [biTotalCount, ihE, ihO, hcE_eq, not_lt_of_gt hπ_lt, ↓reduceIte]
        omega

/-- Starting from `0` prior entrants with all `N` players remaining,
backward induction produces exact entrant count `m`. -/
theorem biTotalCount_start_eq (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    g.biTotalCount g.N 0 = m := by
  rw [g.biTotalCount_eq_max_min hm g.N 0 (by omega)]
  have := hm.1
  omega

/-- Pure subgame-perfect equilibrium (SPE) predicate for sequential entry:
at every decision node `(i, j)` (`i < N`, `j ≤ i`), player `i`'s action `σ i j`
is a weak best response given the continuation outcome under `σ`. -/
def IsSPE (g : EntryGameN) (σ : ℕ → ℕ → Bool) : Prop :=
  ∀ i j, i < g.N → j ≤ i →
    let cEnter := seqOutcome σ (i + 1) (g.N - 1 - i) (j + 1)
    (σ i j = true → g.k ≤ g.π cEnter) ∧
    (σ i j = false → g.π cEnter ≤ g.k)

/-- Canonical threshold strategy: enter iff fewer than `m` prior players entered. -/
def thresholdStrategy (m : ℕ) : ℕ → ℕ → Bool :=
  fun _ j => decide (j < m)

lemma seqOutcome_thresholdStrategy (m : ℕ) :
    ∀ r i j : ℕ, seqOutcome (thresholdStrategy m) i r j = max j (min m (j + r))
  | 0, _, j => by
      simp [seqOutcome]
  | r + 1, i, j => by
      by_cases hjm : j < m
      · have ih := seqOutcome_thresholdStrategy m r (i + 1) (j + 1)
        simp only [seqOutcome, thresholdStrategy, hjm, decide_true, ↓reduceIte, ih]
        omega
      · have ih := seqOutcome_thresholdStrategy m r (i + 1) j
        simp only [seqOutcome, thresholdStrategy, hjm, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih]
        omega

/-- In any non-knife-edge region `m`, the threshold strategy `j ↦ decide (j < m)`
is an SPE. -/
theorem isSPE_thresholdStrategy (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    g.IsSPE (thresholdStrategy m) := by
  intro i j hi hji
  simp only [seqOutcome_thresholdStrategy]
  by_cases hjm : j < m
  · have hcE : max (j + 1) (min m (j + 1 + (g.N - 1 - i))) = min m (j + 1 + (g.N - 1 - i)) := by
      omega
    have hk_lt : g.k < g.π (min m (j + 1 + (g.N - 1 - i))) := by
      have := g.k_lt_π_of_lt_m hm (n := min m (j + 1 + (g.N - 1 - i)) - 1) (by omega)
      have heq : min m (j + 1 + (g.N - 1 - i)) - 1 + 1 = min m (j + 1 + (g.N - 1 - i)) := by omega
      rwa [heq] at this
    rw [hcE]
    constructor
    · intro _; exact le_of_lt hk_lt
    · intro h; simp [thresholdStrategy, hjm] at h
  · have hcE : max (j + 1) (min m (j + 1 + (g.N - 1 - i))) = j + 1 := by omega
    have hπ_lt : g.π (j + 1) < g.k := g.π_lt_k_of_m_le hm (by omega) (by omega)
    rw [hcE]
    constructor
    · intro h; simp [thresholdStrategy, hjm] at h
    · intro _; exact le_of_lt hπ_lt

/-- Backward-induction uniqueness: in any non-knife-edge region `m`, every pure
SPE `σ` agrees with `thresholdStrategy m` at every node `(i, j)` and has
continuation outcome `max j (min m (j + r))`. -/
theorem isSPE_eq_thresholdStrategy (g : EntryGameN) {m : ℕ} (hm : g.inRegion m)
    {σ : ℕ → ℕ → Bool} (hσ : g.IsSPE σ) :
    ∀ r, r ≤ g.N → ∀ j, j ≤ g.N - r →
      seqOutcome σ (g.N - r) r j = max j (min m (j + r)) ∧
      (∀ _hr : 0 < r, σ (g.N - r) j = decide (j < m))
  | 0, _, j, _ => by
      refine ⟨by simp [seqOutcome], fun hr => (Nat.not_lt_zero 0 hr).elim⟩
  | r + 1, hrN, j, hj => by
      have ih := g.isSPE_eq_thresholdStrategy hm hσ r (by omega)
      have hidx_lt : g.N - (r + 1) < g.N := by omega
      have hidx_succ : g.N - (r + 1) + 1 = g.N - r := by omega
      have hrem : g.N - 1 - (g.N - (r + 1)) = r := by omega
      have hnode := hσ (g.N - (r + 1)) j hidx_lt hj
      have hcE_eq : seqOutcome σ (g.N - (r + 1) + 1) (g.N - 1 - (g.N - (r + 1))) (j + 1) =
          max (j + 1) (min m (j + 1 + r)) := by
        rw [hidx_succ, hrem]
        exact (ih (j + 1) (by omega)).1
      have hcO_eq : seqOutcome σ (g.N - r) r j = max j (min m (j + r)) :=
        (ih j (by omega)).1
      have hact : σ (g.N - (r + 1)) j = decide (j < m) := by
        by_cases hjm : j < m
        · have hcE_val : max (j + 1) (min m (j + 1 + r)) = min m (j + 1 + r) := by omega
          have hk_lt : g.k < g.π (min m (j + 1 + r)) := by
            have := g.k_lt_π_of_lt_m hm (n := min m (j + 1 + r) - 1) (by omega)
            have heq : min m (j + 1 + r) - 1 + 1 = min m (j + 1 + r) := by omega
            rwa [heq] at this
          rw [hcE_eq, hcE_val] at hnode
          cases hs : σ (g.N - (r + 1)) j
          · linarith [hnode.2 hs]
          · simp [hjm]
        · have hcE_val : max (j + 1) (min m (j + 1 + r)) = j + 1 := by omega
          have hπ_lt : g.π (j + 1) < g.k := g.π_lt_k_of_m_le hm (by omega) (by omega)
          rw [hcE_eq, hcE_val] at hnode
          cases hs : σ (g.N - (r + 1)) j
          · simp [hjm]
          · linarith [hnode.1 hs]
      refine ⟨?_, fun _ => hact⟩
      simp only [seqOutcome, hact, hidx_succ]
      by_cases hjm : j < m
      · have hE := (ih (j + 1) (by omega)).1
        simp only [hjm, decide_true, ↓reduceIte, hE]
        omega
      · simp only [hjm, decide_false, Bool.false_eq_true, ↓reduceIte, hcO_eq]
        omega

/-- **Unique SPE outcome in region `m`:** every pure SPE yields exact total
entrant count `m`, and the canonical threshold strategy exists and is an SPE. -/
theorem spe_unique_outcome (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    g.IsSPE (thresholdStrategy m) ∧
    (∀ σ, g.IsSPE σ → seqOutcome σ 0 g.N 0 = m) ∧
    (∀ σ, g.IsSPE σ → ∀ i j, i < g.N → j ≤ i → σ i j = decide (j < m)) := by
  refine ⟨g.isSPE_thresholdStrategy hm, ?_, ?_⟩
  · intro σ hσ
    have h := (g.isSPE_eq_thresholdStrategy hm hσ g.N le_rfl 0 (by omega)).1
    simp only [Nat.sub_self, zero_add, Nat.zero_max] at h
    rw [h]
    exact min_eq_left hm.1
  · intro σ hσ i j hi hji
    have hr : g.N - i ≤ g.N := Nat.sub_le _ _
    have hidx : g.N - (g.N - i) = i := by omega
    have h := (g.isSPE_eq_thresholdStrategy hm hσ (g.N - i) hr j (by omega)).2 (by omega)
    rwa [hidx] at h

/-- On the equilibrium path of the unique SPE in region `m`, the first `m`
movers enter and the remaining `N - m` movers stay out. -/
def onPathEntrants (σ : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List Bool
  | _, 0, _ => []
  | i, r + 1, j =>
      let a := σ i j
      a :: onPathEntrants σ (i + 1) r (if a then j + 1 else j)

theorem onPathEntrants_unique (g : EntryGameN) {m : ℕ} (hm : g.inRegion m)
    {σ : ℕ → ℕ → Bool} (hσ : g.IsSPE σ) :
    (onPathEntrants σ 0 g.N 0).count true = m := by
  have hagree := (g.spe_unique_outcome hm).2.2 σ hσ
  have hcount : ∀ r, r ≤ g.N → ∀ j, j ≤ g.N - r →
      (onPathEntrants σ (g.N - r) r j).count true = max j (min m (j + r)) - j := by
    intro r
    induction r with
    | zero =>
        intro _ j _
        simp [onPathEntrants]
    | succ r ih =>
        intro hrN j hj
        have hidx_lt : g.N - (r + 1) < g.N := by omega
        have hidx_succ : g.N - (r + 1) + 1 = g.N - r := by omega
        have hact : σ (g.N - (r + 1)) j = decide (j < m) := hagree _ _ hidx_lt hj
        simp only [onPathEntrants, hact, hidx_succ]
        by_cases hjm : j < m
        · have hrec := ih (by omega) (j + 1) (by omega)
          simp only [hjm, decide_true, ↓reduceIte, List.count_cons_self, hrec]
          omega
        · have hrec := ih (by omega) j (by omega)
          simp only [hjm, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.count_cons_of_ne (by decide : false ≠ true), hrec]
          omega
  have h := hcount g.N le_rfl 0 (by omega)
  simp only [Nat.sub_self, zero_add, Nat.zero_max, Nat.sub_zero] at h
  rw [h]
  exact min_eq_left hm.1

/-! ### Part (b): Simultaneous pure Nash equilibria -/

/-- Pure Nash equilibrium predicate for simultaneous entry, represented by the
finset `S : Finset (Fin g.N)` of entrants. -/
def IsPureNE (g : EntryGameN) (S : Finset (Fin g.N)) : Prop :=
  (∀ i ∈ S, g.k ≤ g.π S.card) ∧
  (∀ i ∉ S, g.π (S.card + 1) ≤ g.k)

/-- In any non-knife-edge region `m ∈ {0, ..., N}`, a pure profile `S` is a
simultaneous Nash equilibrium **iff** `S.card = m`. -/
theorem isPureNE_iff_card_eq (g : EntryGameN) {m : ℕ} (hm : g.inRegion m)
    (S : Finset (Fin g.N)) :
    g.IsPureNE S ↔ S.card = m := by
  constructor
  · rintro ⟨hin, hout⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hS_lt_N : S.card < g.N := lt_of_lt_of_le hlt hm.1
      have hne_univ : S ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ, Fintype.card_fin] at hS_lt_N
        exact lt_irrefl _ hS_lt_N
      have hex : ∃ i : Fin g.N, i ∉ S := by
        by_contra hall
        push Not at hall
        exact hne_univ (Finset.eq_univ_of_forall hall)
      obtain ⟨i, hi⟩ := hex
      have hle := hout i hi
      have hk_lt := g.k_lt_π_of_lt_m hm hlt
      linarith
    · have hpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le m) hgt
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hle := hin i hi
      have hcard_le : S.card ≤ g.N := by
        calc S.card ≤ (Finset.univ : Finset (Fin g.N)).card := Finset.card_le_univ S
          _ = g.N := by rw [Finset.card_univ, Fintype.card_fin]
      have hπ_lt := g.π_lt_k_of_m_le hm (n := S.card - 1) (by omega) (by omega)
      have heq : S.card - 1 + 1 = S.card := by omega
      rw [heq] at hπ_lt
      linarith
  · intro hcard
    dsimp [IsPureNE]
    rw [hcard]
    constructor
    · intro i hi
      have hm_pos : 0 < m := hcard ▸ Finset.card_pos.mpr ⟨i, hi⟩
      exact le_of_lt (hm.2.1.resolve_left (Nat.ne_of_gt hm_pos))
    · intro _ _
      exact le_of_lt hm.2.2

open Classical in
/-- Exact pure NE set equals `Finset.univ.powersetCard m`. -/
theorem pureNE_finset_eq (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    Finset.univ.filter (fun S : Finset (Fin g.N) => g.IsPureNE S) =
      Finset.univ.powersetCard m := by
  ext S
  simp [Finset.mem_powersetCard, g.isPureNE_iff_card_eq hm S]

open Classical in
/-- **Exact count of simultaneous pure Nash equilibria:** `Nat.choose g.N m`. -/
theorem card_pureNE (g : EntryGameN) {m : ℕ} (hm : g.inRegion m) :
    (Finset.univ.filter (fun S : Finset (Fin g.N) => g.IsPureNE S)).card =
      Nat.choose g.N m := by
  rw [g.pureNE_finset_eq hm, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Part (c): Symmetric mixed Nash equilibrium -/

/-- Bernstein polynomial associated to a sequence `f : ℕ → ℝ` of degree `n`. -/
noncomputable def bernsteinPoly (n : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * f j

/-- Expected gross payoff from entering when each of the `N - 1` rivals enters
independently with probability `p`. -/
noncomputable def expectedEntryGross (g : EntryGameN) (p : ℝ) : ℝ :=
  bernsteinPoly (g.N - 1) (fun j => g.π (j + 1)) p

lemma expectedEntryGross_eq_sum (g : EntryGameN) (p : ℝ) :
    g.expectedEntryGross p =
      ∑ j ∈ Finset.range g.N,
        (Nat.choose (g.N - 1) j : ℝ) * p ^ j * (1 - p) ^ (g.N - 1 - j) * g.π (j + 1) := by
  unfold expectedEntryGross bernsteinPoly
  have h : g.N - 1 + 1 = g.N := Nat.sub_add_cancel (by have := g.hN; omega : 1 ≤ g.N)
  rw [h]

lemma bernsteinPoly_zero (n : ℕ) (f : ℕ → ℝ) :
    bernsteinPoly n f 0 = f 0 := by
  unfold bernsteinPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [zero_pow hj0]
  · intro h; simp at h

lemma bernsteinPoly_one (n : ℕ) (f : ℕ → ℝ) :
    bernsteinPoly n f 1 = f n := by
  unfold bernsteinPoly
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    have hlt : j < n := by
      have : j < n + 1 := Finset.mem_range.mp hj
      omega
    have hsub : n - j ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro h; simp at h

theorem expectedEntryGross_zero (g : EntryGameN) :
    g.expectedEntryGross 0 = g.π 1 := by
  exact bernsteinPoly_zero (g.N - 1) (fun j => g.π (j + 1))

theorem expectedEntryGross_one (g : EntryGameN) :
    g.expectedEntryGross 1 = g.π g.N := by
  rw [expectedEntryGross, bernsteinPoly_one]
  congr 1
  have := g.hN
  omega

lemma continuous_bernsteinPoly (n : ℕ) (f : ℕ → ℝ) :
    Continuous (bernsteinPoly n f) := by
  unfold bernsteinPoly
  fun_prop

theorem continuous_expectedEntryGross (g : EntryGameN) :
    Continuous g.expectedEntryGross :=
  continuous_bernsteinPoly (g.N - 1) (fun j => g.π (j + 1))

/-- Exact derivative of a Bernstein polynomial of degree `n + 1` (Abel summation). -/
lemma hasDerivAt_bernsteinPoly_succ (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (bernsteinPoly (n + 1) f)
      (((n + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * (f (j + 1) - f j)) p := by
  have hterm : ∀ j ∈ Finset.range (n + 2),
      HasDerivAt (fun x : ℝ => (Nat.choose (n + 1) j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j) * f j)
        ((Nat.choose (n + 1) j : ℝ) *
          (((j : ℝ) * p ^ (j - 1)) * (1 - p) ^ (n + 1 - j) -
            p ^ j * (((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1))) * f j) p := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ => x ^ j) ((j : ℝ) * p ^ (j - 1)) p :=
      hasDerivAt_pow j p
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
      ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 1 - j))
        ((((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1)) * (-1)) p :=
      (hasDerivAt_pow (n + 1 - j) (1 - p)).comp p hsub
    have h12 := (h1.mul h2).const_mul (Nat.choose (n + 1) j : ℝ)
    have h123 := h12.mul_const (f j)
    refine (h123.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp; ring)
  have hsum : HasDerivAt (bernsteinPoly (n + 1) f)
      (∑ j ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) j : ℝ) *
          (((j : ℝ) * p ^ (j - 1)) * (1 - p) ^ (n + 1 - j) -
            p ^ j * (((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1))) * f j) p :=
    HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  -- Split into positive (`j * C(n+1, j)`) and negative (`(n+1-j) * C(n+1, j)`) sums
  have hsplit :
      ∑ j ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) j : ℝ) *
          (((j : ℝ) * p ^ (j - 1)) * (1 - p) ^ (n + 1 - j) -
            p ^ j * (((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1))) * f j =
      (∑ j ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) j * j : ℕ) : ℝ) * p ^ (j - 1) * (1 - p) ^ (n + 1 - j) * f j) -
      (∑ j ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) j * (n + 1 - j) : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j - 1) * f j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    push_cast
    ring
  rw [hsplit]
  have hpos :
      ∑ j ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) j * j : ℕ) : ℝ) * p ^ (j - 1) * (1 - p) ^ (n + 1 - j) * f j =
      ((n + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * f (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hch : Nat.choose (n + 1) (j + 1) * (j + 1) = (n + 1) * Nat.choose n j := by
      have := Nat.add_one_mul_choose_eq n j
      linarith
    have hsub : n + 1 - (j + 1) = n - j := by omega
    have hsub1 : j + 1 - 1 = j := by omega
    rw [hch, hsub, hsub1]
    push_cast
    ring
  have hneg :
      ∑ j ∈ Finset.range (n + 2),
        ((Nat.choose (n + 1) j * (n + 1 - j) : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j - 1) * f j =
      ((n + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * f j := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have hch : Nat.choose (n + 1) j * (n + 1 - j) = (n + 1) * Nat.choose n j := by
      have h1 := Nat.choose_succ_right_eq (n + 1) j
      -- Better: prove via `Nat.choose_mul_succ_eq` or direct identity
      have h2 := Nat.add_one_mul_choose_eq n (n - j)
      have hsym1 : Nat.choose (n + 1) j = Nat.choose (n + 1) (n - j + 1) := by
        rw [← Nat.choose_symm (by omega : j ≤ n + 1)]
        congr 1; omega
      have hsym2 : Nat.choose n j = Nat.choose n (n - j) :=
        (Nat.choose_symm hjn).symm
      rw [hsym1, hsym2, show n + 1 - j = n - j + 1 by omega]
      linarith
    have hsub : n + 1 - j - 1 = n - j := by omega
    rw [hch, hsub]
    push_cast
    ring
  rw [hpos, hneg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- `expectedEntryGross` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_expectedEntryGross (g : EntryGameN) :
    StrictAntiOn g.expectedEntryGross (Icc (0 : ℝ) 1) := by
  have hN2 : 2 ≤ g.N := g.hN
  let n : ℕ := g.N - 2
  have hN1 : g.N - 1 = n + 1 := by omega
  have hcont : ContinuousOn g.expectedEntryGross (Icc (0 : ℝ) 1) :=
    g.continuous_expectedEntryGross.continuousOn
  have hderiv_neg : ∀ p ∈ interior (Icc (0 : ℝ) 1), deriv g.expectedEntryGross p < 0 := by
    intro p hp
    rw [interior_Icc] at hp
    have hd : HasDerivAt g.expectedEntryGross
        (((n + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) *
              (g.π (j + 2) - g.π (j + 1))) p := by
      unfold expectedEntryGross
      rw [hN1]
      exact hasDerivAt_bernsteinPoly_succ n (fun j => g.π (j + 1)) p
    rw [hd.deriv]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    refine Finset.sum_neg ?_ (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have hch_pos : (0 : ℝ) < (Nat.choose n j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hjn)
    have hdiff_neg : g.π (j + 2) - g.π (j + 1) < 0 := by
      have hanti := g.hπ_strictAnti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega : j + 1 < j + 2)
      linarith
    have hcoeff_pos : 0 < (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      have hp_pos : 0 < p := hp.1
      have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp.2
      positivity
    exact mul_neg_of_pos_of_neg hcoeff_pos hdiff_neg
  exact strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont hderiv_neg

/-- Symmetric mixed Nash equilibrium predicate for the `N`-player entry game. -/
def IsSymMixedNE (g : EntryGameN) (p : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧
  ∀ q ∈ Icc (0 : ℝ) 1,
    q * (g.expectedEntryGross p - g.k) ≤ p * (g.expectedEntryGross p - g.k)

theorem zero_not_isSymMixedNE (g : EntryGameN) (hk1 : g.k < g.π 1) :
    ¬ g.IsSymMixedNE 0 := by
  rintro ⟨_, hbr⟩
  have h1 := hbr 1 ⟨zero_le_one, le_rfl⟩
  rw [g.expectedEntryGross_zero] at h1
  linarith

theorem one_not_isSymMixedNE (g : EntryGameN) (hkN : g.π g.N < g.k) :
    ¬ g.IsSymMixedNE 1 := by
  rintro ⟨_, hbr⟩
  have h0 := hbr 0 ⟨le_rfl, zero_le_one⟩
  rw [g.expectedEntryGross_one] at h0
  linarith

theorem isSymMixedNE_iff_indiff_of_interior (g : EntryGameN)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    g.IsSymMixedNE p ↔ g.expectedEntryGross p = g.k := by
  constructor
  · rintro ⟨_, hbr⟩
    set m : ℝ := g.expectedEntryGross p - g.k
    have h0 : 0 ≤ p * m := by simpa [m] using hbr 0 ⟨le_rfl, zero_le_one⟩
    have h1 : m ≤ p * m := by simpa [m] using hbr 1 ⟨zero_le_one, le_rfl⟩
    have hle : m ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hp.2)
    have hge : 0 ≤ m := nonneg_of_mul_nonneg_right h0 hp.1
    linarith
  · intro hind
    refine ⟨⟨le_of_lt hp.1, le_of_lt hp.2⟩, ?_⟩
    intro q _
    simp [hind]

/-- **Existence and uniqueness of the symmetric mixed Nash equilibrium:**
for every `k ∈ (π N, π 1)`, there exists a unique `p* ∈ [0, 1]` solving
`expectedEntryGross p* = k`; it lies strictly in `(0, 1)`, is the unique
symmetric NE, and neither pure `p = 0` nor `p = 1` is a symmetric NE. -/
theorem existsUnique_symMixedNE (g : EntryGameN)
    (hkN : g.π g.N < g.k) (hk1 : g.k < g.π 1) :
    (∃! p, p ∈ Ioo (0 : ℝ) 1 ∧ g.expectedEntryGross p = g.k) ∧
    (∃! p, g.IsSymMixedNE p) ∧
    (¬ g.IsSymMixedNE 0 ∧ ¬ g.IsSymMixedNE 1) := by
  have hk_mem : g.k ∈ Icc (g.expectedEntryGross 1) (g.expectedEntryGross 0) := by
    rw [g.expectedEntryGross_one, g.expectedEntryGross_zero]
    exact ⟨le_of_lt hkN, le_of_lt hk1⟩
  have hIVT : g.k ∈ g.expectedEntryGross '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      g.continuous_expectedEntryGross.continuousOn hk_mem
  obtain ⟨pstar, hpstar_Icc, hpstar_eq⟩ := hIVT
  have hp0 : pstar ≠ 0 := by
    intro h; subst h; rw [g.expectedEntryGross_zero] at hpstar_eq; linarith
  have hp1 : pstar ≠ 1 := by
    intro h; subst h; rw [g.expectedEntryGross_one] at hpstar_eq; linarith
  have hpstar_Ioo : pstar ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hpstar_Icc.1 (Ne.symm hp0), lt_of_le_of_ne hpstar_Icc.2 hp1⟩
  have huniq_eq : ∀ p ∈ Icc (0 : ℝ) 1, g.expectedEntryGross p = g.k → p = pstar := by
    intro p hp hpeq
    exact g.strictAntiOn_expectedEntryGross.injOn hp hpstar_Icc (by rw [hpeq, hpstar_eq])
  have hno0 := g.zero_not_isSymMixedNE hk1
  have hno1 := g.one_not_isSymMixedNE hkN
  refine ⟨⟨pstar, ⟨hpstar_Ioo, hpstar_eq⟩, ?_⟩, ⟨pstar, ?_, ?_⟩, ⟨hno0, hno1⟩⟩
  · rintro p ⟨hp, hpeq⟩
    exact huniq_eq p ⟨le_of_lt hp.1, le_of_lt hp.2⟩ hpeq
  · exact (g.isSymMixedNE_iff_indiff_of_interior hpstar_Ioo).mpr hpstar_eq
  · intro p hpNE
    have hp0' : p ≠ 0 := fun h => hno0 (h ▸ hpNE)
    have hp1' : p ≠ 1 := fun h => hno1 (h ▸ hpNE)
    have hpIoo : p ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hpNE.1.1 (Ne.symm hp0'), lt_of_le_of_ne hpNE.1.2 hp1'⟩
    have hpeq := (g.isSymMixedNE_iff_indiff_of_interior hpIoo).mp hpNE
    exact huniq_eq p hpNE.1 hpeq

end EntryGameN

/-! ### Part (d): `N = 2` observed-entry variance comparison (`V_2^{mix}(z)` vs `V^{SPE}(z)`) -/

/-- Normalized limiting expected posterior variance for `N = 2` symmetric mixed Nash:
`V_2^{mix}(z) = (z² + 2z) / 3`. -/
noncomputable def V2mix (z : ℝ) : ℝ := (z ^ 2 + 2 * z) / 3

/-- Normalized limiting posterior variance for sequential entry (SPE) and pure Nash:
`V^{SPE}(z) = 1 / 3`. -/
noncomputable def Vspe (_z : ℝ) : ℝ := 1 / 3

/-- Exact `N = 2` binomial expectation at the equilibrium mixing probability `p* = 1 - z`
(from `π₁ = Gmax`, `π₂ = 0`, `z = k / Gmax`):
`(1 - p*)² · 1 + 2 p* (1 - p*) · (1/3) + p*² · 0 = (z² + 2z) / 3 = V2mix z`. -/
theorem V2mix_eq_binom_expectation (z : ℝ) :
    (1 - (1 - z)) ^ 2 * (1 : ℝ) + 2 * (1 - z) * (1 - (1 - z)) * (1 / 3) + (1 - z) ^ 2 * 0 =
      V2mix z := by
  unfold V2mix
  ring

/-- Exact crossover threshold `z* = √2 - 1`. -/
noncomputable def zStar2 : ℝ := Real.sqrt 2 - 1

lemma zStar2_mem_Ioo : zStar2 ∈ Ioo (0 : ℝ) 1 := by
  unfold zStar2
  constructor
  · have h : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have h : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := by
  norm_num

theorem V2mix_at_zStar2 : V2mix zStar2 = Vspe zStar2 := by
  unfold V2mix Vspe zStar2
  nlinarith [sq_sqrt_two]

theorem Vspe_lt_V2mix_iff {z : ℝ} (hz : 0 ≤ z) :
    Vspe z < V2mix z ↔ zStar2 < z := by
  unfold Vspe V2mix zStar2
  have hfac : (z ^ 2 + 2 * z) / 3 - 1 / 3 = ((z + 1) ^ 2 - 2) / 3 := by ring
  have hpos : 0 < z + 1 := by linarith
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h1 : 2 < (z + 1) ^ 2 := by linarith
    have h2 : Real.sqrt 2 ^ 2 < (z + 1) ^ 2 := by rwa [sq_sqrt_two]
    nlinarith
  · intro h
    have h1 : Real.sqrt 2 < z + 1 := by linarith
    have h2 : Real.sqrt 2 ^ 2 < (z + 1) ^ 2 := by nlinarith
    rw [sq_sqrt_two] at h2
    linarith

theorem V2mix_lt_Vspe_iff {z : ℝ} (hz : 0 ≤ z) :
    V2mix z < Vspe z ↔ z < zStar2 := by
  unfold Vspe V2mix zStar2
  have hpos : 0 < z + 1 := by linarith
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h1 : (z + 1) ^ 2 < 2 := by linarith
    have h2 : (z + 1) ^ 2 < Real.sqrt 2 ^ 2 := by rwa [sq_sqrt_two]
    nlinarith
  · intro h
    have h1 : z + 1 < Real.sqrt 2 := by linarith
    have h2 : (z + 1) ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith
    rw [sq_sqrt_two] at h2
    linarith

/-! ### Part (e): Bundled headline theorem -/

open Classical in
/-- **Headline Theorem: Law III Sequential Entry (SPE) vs. Pure & Mixed Nash (`Theorem T(E)`).**
Bundles for any `N`-player strictly decreasing entry game `g` (`N ≥ 2`):
1. In every non-knife-edge region `m ∈ {0, ..., N}`:
   - backward induction produces exact entrant count `m`,
   - a unique pure SPE strategy profile exists (`j ↦ decide (j < m)`), with
     exact entrant count `m` on the equilibrium path,
   - a pure profile `S : Finset (Fin g.N)` is a simultaneous pure NE iff `S.card = m`,
     so the exact count of pure NE is `Nat.choose g.N m`.
2. For every `k ∈ (π N, π 1)`:
   - there is a unique symmetric mixed NE `p* ∈ (0, 1)` solving `expectedEntryGross p* = k`,
   - neither pure `p = 0` nor `p = 1` is a symmetric NE.
3. For the `N = 2` observed-entry limit (`z = k / Gmax ≥ 0`):
   - `V2mix z = (z² + 2z) / 3` matches the binomial expectation at `p* = 1 - z`,
   - `Vspe z = 1 / 3`,
   - exact crossover `zStar2 = √2 - 1 ∈ (0, 1)` with `V2mix zStar2 = Vspe zStar2`,
     `Vspe z < V2mix z ↔ zStar2 < z`, and `V2mix z < Vspe z ↔ z < zStar2`. -/
theorem lawIII_spe_headline (g : EntryGameN) :
    (∀ m, g.inRegion m →
      g.biTotalCount g.N 0 = m ∧
      g.IsSPE (EntryGameN.thresholdStrategy m) ∧
      (∀ σ, g.IsSPE σ → EntryGameN.seqOutcome σ 0 g.N 0 = m) ∧
      (∀ σ, g.IsSPE σ → (EntryGameN.onPathEntrants σ 0 g.N 0).count true = m) ∧
      (∀ S : Finset (Fin g.N), g.IsPureNE S ↔ S.card = m) ∧
      (Finset.univ.filter (fun S : Finset (Fin g.N) => g.IsPureNE S)).card = Nat.choose g.N m) ∧
    (g.π g.N < g.k → g.k < g.π 1 →
      (∃! p, p ∈ Ioo (0 : ℝ) 1 ∧ g.expectedEntryGross p = g.k) ∧
      (∃! p, g.IsSymMixedNE p) ∧
      (¬ g.IsSymMixedNE 0 ∧ ¬ g.IsSymMixedNE 1)) ∧
    (zStar2 ∈ Ioo (0 : ℝ) 1 ∧
      V2mix zStar2 = Vspe zStar2 ∧
      (∀ z : ℝ, (1 - (1 - z)) ^ 2 * (1 : ℝ) +
          2 * (1 - z) * (1 - (1 - z)) * (1 / 3) + (1 - z) ^ 2 * 0 = V2mix z) ∧
      (∀ z : ℝ, 0 ≤ z → (Vspe z < V2mix z ↔ zStar2 < z)) ∧
      (∀ z : ℝ, 0 ≤ z → (V2mix z < Vspe z ↔ z < zStar2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hspe, huniq, _⟩ := g.spe_unique_outcome hm
    exact ⟨g.biTotalCount_start_eq hm,
      hspe,
      huniq,
      fun σ hσ => g.onPathEntrants_unique hm hσ,
      g.isPureNE_iff_card_eq hm,
      g.card_pureNE hm⟩
  · intro hkN hk1
    exact g.existsUnique_symMixedNE hkN hk1
  · exact ⟨zStar2_mem_Ioo, V2mix_at_zStar2, V2mix_eq_binom_expectation,
      fun _ hz => Vspe_lt_V2mix_iff hz,
      fun _ hz => V2mix_lt_Vspe_iff hz⟩

end Fama.TrackD.LawIIISPE
