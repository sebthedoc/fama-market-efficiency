import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Yang and Brandenburger (arXiv:2605.30017v2), Section 5.3, p. 11:
# Theorem 4 holds without certainty reflection.

We formalize Definitions 1, 2, 3, 4, 6, 7, 11, and 12 from
Erya Yang and Adam Brandenburger, "Conditional Probability Spaces and the Structure of Agreement",
arXiv:2605.30017v2 (22 Jul 2026), and prove Theorem 4 with certainty reflection removed
(keeping all other hypotheses verbatim).
We also prove the stronger variant where the common-knowledge recursion starts at `K_A(E), K_B(E)`,
and give a finite non-vacuity witness that satisfies all hypotheses while failing certainty reflection.
-/

namespace YangBrandenburger

open scoped BigOperators

/-- Definition 1 (Yang & Brandenburger, p. 3): a finite conditional probability space `(G, p)`
whose conditioning family `G` consists of nonempty subsets of `Ω`, covers `Ω`, and is closed
under unions and nonempty intersections, with concentration and the chain rule. -/
structure CPS (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  /-- Family of conditioning events `G ⊆ 2^Ω`. -/
  G : Set (Finset Ω)
  /-- Every conditioning event is nonempty. -/
  nonempty : ∀ g ∈ G, g.Nonempty
  /-- `G` covers `Ω`: every state lies in at least one conditioning event. -/
  cover : ∀ ω : Ω, ∃ g ∈ G, ω ∈ g
  /-- `G` is closed under binary unions. -/
  union_closed : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ∪ g₂ ∈ G
  /-- `G` is closed under nonempty binary intersections. -/
  inter_closed : ∀ g₁ ∈ G, ∀ g₂ ∈ G, (g₁ ∩ g₂).Nonempty → g₁ ∩ g₂ ∈ G
  /-- Point-mass function `p g ω = p_g({ω})` associated with each conditioning event `g`. -/
  p : Finset Ω → Ω → ℝ
  /-- Non-negativity of each probability measure. -/
  p_nonneg : ∀ g ∈ G, ∀ ω : Ω, 0 ≤ p g ω
  /-- Total mass 1 of each probability measure. -/
  p_sum_one : ∀ g ∈ G, ∑ ω : Ω, p g ω = 1
  /-- Concentration (Definition 1(i)): `p_g(g) = 1` for every `g ∈ G`. -/
  concentration : ∀ g ∈ G, ∑ ω ∈ g, p g ω = 1
  /-- Chain rule (Definition 1(ii)): `p_g(E) = p_g(f) * p_f(E)` for `E ⊆ f ⊆ g`, `f, g ∈ G`. -/
  chain_rule : ∀ g ∈ G, ∀ f ∈ G, f ⊆ g → ∀ E : Finset Ω, E ⊆ f →
    (∑ ω ∈ E, p g ω) = (∑ ω ∈ f, p g ω) * (∑ ω ∈ E, p f ω)

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Probability of an event `E` under `p_g`: `p_g(E) = ∑_{ω ∈ E} p_g({ω})`. -/
noncomputable def CPS.prob (c : CPS Ω) (g E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, c.p g ω

lemma CPS.prob_nonneg (c : CPS Ω) {g : Finset Ω} (hg : g ∈ c.G) (E : Finset Ω) :
    0 ≤ c.prob g E :=
  Finset.sum_nonneg (fun ω _ => c.p_nonneg g hg ω)

lemma CPS.prob_le_one (c : CPS Ω) {g : Finset Ω} (hg : g ∈ c.G) (E : Finset Ω) :
    c.prob g E ≤ 1 := by
  calc c.prob g E = ∑ ω ∈ E, c.p g ω := rfl
    _ ≤ ∑ ω : Ω, c.p g ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun ω _ _ => c.p_nonneg g hg ω)
    _ = 1 := c.p_sum_one g hg

lemma CPS.prob_mono (c : CPS Ω) {g : Finset Ω} (hg : g ∈ c.G) {E F : Finset Ω} (hEF : E ⊆ F) :
    c.prob g E ≤ c.prob g F :=
  Finset.sum_le_sum_of_subset_of_nonneg hEF (fun ω _ _ => c.p_nonneg g hg ω)

/-- Equation (1), p. 3: the `G`-atom `m(ω) = ⋂ {g ∈ G | ω ∈ g}` containing `ω`. -/
noncomputable def CPS.atom (c : CPS Ω) (ω : Ω) : Finset Ω :=
  by
    classical
    exact Finset.univ.filter (fun ω' => ∀ g ∈ c.G, ω ∈ g → ω' ∈ g)

lemma CPS.mem_atom (c : CPS Ω) (ω : Ω) : ω ∈ c.atom ω := by
  classical
  simp [CPS.atom]

lemma CPS.atom_subset_of_mem (c : CPS Ω) {g : Finset Ω} (hg : g ∈ c.G) {ω : Ω} (hω : ω ∈ g) :
    c.atom ω ⊆ g := by
  classical
  intro ω' hω'
  simp only [CPS.atom, Finset.mem_filter, Finset.mem_univ, true_and] at hω'
  exact hω' g hg hω

/-- Helper: finite nonempty intersection of sets in `G` that all contain `ω` belongs to `G`. -/
private lemma inter_finset_mem_G (c : CPS Ω) (ω : Ω) :
    ∀ (S : Finset (Finset Ω)), S.Nonempty → (∀ g ∈ S, g ∈ c.G ∧ ω ∈ g) →
      ∃ h ∈ c.G, ω ∈ h ∧ ∀ ω', ω' ∈ h ↔ ∀ g ∈ S, ω' ∈ g := by
  intro S hne hS
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    have ⟨haG, hωa⟩ := hS a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hS' : ∀ g ∈ s, g ∈ c.G ∧ ω ∈ g := fun g hg => hS g (Finset.mem_insert_of_mem hg)
      obtain ⟨h, hhG, hωh, hh_iff⟩ := ih hs hS'
      refine ⟨a ∩ h, c.inter_closed a haG h hhG ⟨ω, Finset.mem_inter.mpr ⟨hωa, hωh⟩⟩,
        Finset.mem_inter.mpr ⟨hωa, hωh⟩, ?_⟩
      intro ω'
      simp only [Finset.mem_inter, Finset.mem_insert, hh_iff, forall_eq_or_imp]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, haG, hωa, ?_⟩
      intro ω'
      simp

/-- Covering implies `m(ω) ≠ ∅` and closure under nonempty intersections implies `m(ω) ∈ G`. -/
lemma CPS.atom_mem_G (c : CPS Ω) (ω : Ω) : c.atom ω ∈ c.G := by
  classical
  let S : Finset (Finset Ω) := Finset.univ.filter (fun g : Finset Ω => g ∈ c.G ∧ ω ∈ g)
  have hS_ne : S.Nonempty := by
    obtain ⟨g, hgG, hωg⟩ := c.cover ω
    exact ⟨g, by simp [S, hgG, hωg]⟩
  have hS_mem : ∀ g ∈ S, g ∈ c.G ∧ ω ∈ g := by
    intro g hg
    simpa [S] using hg
  obtain ⟨h, hhG, _, hh_iff⟩ := inter_finset_mem_G c ω S hS_ne hS_mem
  have h_eq : h = c.atom ω := by
    ext ω'
    rw [hh_iff]
    simp only [S, CPS.atom, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [← h_eq]
  exact hhG

/-- Monotonicity of atoms: if `y ∈ m(x)`, then `m(y) ⊆ m(x)`. -/
lemma CPS.atom_mono (c : CPS Ω) {x y : Ω} (hy : y ∈ c.atom x) :
    c.atom y ⊆ c.atom x :=
  c.atom_subset_of_mem (c.atom_mem_G x) hy

/-- Definition 6 (p. 4): `(G, p)` is 1-closed if every subset `E` of a conditioning event `g ∈ G`
with `p_g(E) = 1` is already in `G`. (The reverse inclusion `G ⊆ E` follows from concentration.) -/
def CPS.IsOneClosed (c : CPS Ω) : Prop :=
  ∀ g ∈ c.G, ∀ E : Finset Ω, E ⊆ g → c.prob g E = 1 → E ∈ c.G

/-- Definition 2 (p. 3): certainty operator `C_i(E) = {ω : p_{m_i(ω)}(E) = 1}`. -/
noncomputable def CPS.certainty (c : CPS Ω) (E : Finset Ω) : Finset Ω :=
  by
    classical
    exact Finset.univ.filter (fun ω => c.prob (c.atom ω) E = 1)

lemma CPS.mem_certainty (c : CPS Ω) (E : Finset Ω) (ω : Ω) :
    ω ∈ c.certainty E ↔ c.prob (c.atom ω) E = 1 := by
  classical
  simp [CPS.certainty]

/-- Definition 11 / Equation (65) (pp. 9–10): knowledge operator `K_i(E) = {ω : m_i(ω) ⊆ E}`. -/
noncomputable def CPS.knowledge (c : CPS Ω) (E : Finset Ω) : Finset Ω :=
  by
    classical
    exact Finset.univ.filter (fun ω => c.atom ω ⊆ E)

lemma CPS.mem_knowledge (c : CPS Ω) (E : Finset Ω) (ω : Ω) :
    ω ∈ c.knowledge E ↔ c.atom ω ⊆ E := by
  classical
  simp [CPS.knowledge]

/-- Definition 4 (p. 3): certainty reflection (included only to verify its failure in the witness). -/
def CPS.CertaintyReflection (c : CPS Ω) : Prop :=
  by
    classical
    exact ∀ (E : Finset Ω) (q : ℝ) (ω : Ω),
      c.prob (c.atom ω) E = q →
      c.prob (c.atom ω) (Finset.univ.filter (fun ω' => c.prob (c.atom ω') E = q)) = 1

/-- Definition 7 (p. 5): `E` is saturated if `ω ∈ E → m(ω) ⊆ E`. -/
def CPS.IsSaturated (c : CPS Ω) (E : Finset Ω) : Prop :=
  ∀ ω ∈ E, c.atom ω ⊆ E

/-- Common-certainty recursion for `q_A = q_B = 1` (Equations (3)–(4), p. 3). -/
noncomputable def seqC (cA cB : CPS Ω) (E : Finset Ω) : ℕ → Finset Ω × Finset Ω
  | 0 => (cA.certainty E, cB.certainty E)
  | n + 1 =>
    let (An, Bn) := seqC cA cB E n
    (An ∩ cA.certainty Bn, Bn ∩ cB.certainty An)

/-- `A^n` in Equations (3)–(4) for `q_A = q_B = 1`. -/
noncomputable def A_n (cA cB : CPS Ω) (E : Finset Ω) (n : ℕ) : Finset Ω := (seqC cA cB E n).1

/-- `B^n` in Equations (3)–(4) for `q_A = q_B = 1`. -/
noncomputable def B_n (cA cB : CPS Ω) (E : Finset Ω) (n : ℕ) : Finset Ω := (seqC cA cB E n).2

/-- Definition 3 / Equation (5) (p. 3): `ω ∈ C^∞` for `q_A = q_B = 1`. -/
def InCInf (cA cB : CPS Ω) (E : Finset Ω) (ω : Ω) : Prop :=
  (∀ n : ℕ, ω ∈ A_n cA cB E n) ∧ (∀ n : ℕ, ω ∈ B_n cA cB E n)

/-- Common-knowledge recursion for `q_A = q_B = 1` (Equations (66)–(67), p. 10),
starting at `A^{K,0} = A^0` and `B^{K,0} = B^0`. -/
noncomputable def seqK (cA cB : CPS Ω) (E : Finset Ω) : ℕ → Finset Ω × Finset Ω
  | 0 => (cA.certainty E, cB.certainty E)
  | n + 1 =>
    let (AKn, BKn) := seqK cA cB E n
    (AKn ∩ cA.knowledge BKn, BKn ∩ cB.knowledge AKn)

/-- `A^{K,n}` in Equations (66)–(67) for `q_A = q_B = 1`. -/
noncomputable def AK_n (cA cB : CPS Ω) (E : Finset Ω) (n : ℕ) : Finset Ω := (seqK cA cB E n).1

/-- `B^{K,n}` in Equations (66)–(67) for `q_A = q_B = 1`. -/
noncomputable def BK_n (cA cB : CPS Ω) (E : Finset Ω) (n : ℕ) : Finset Ω := (seqK cA cB E n).2

/-- Definition 12 / Equation (68) (p. 10): `ω ∈ K^∞` for `q_A = q_B = 1`. -/
def InKInf (cA cB : CPS Ω) (E : Finset Ω) (ω : Ω) : Prop :=
  (∀ n : ℕ, ω ∈ AK_n cA cB E n) ∧ (∀ n : ℕ, ω ∈ BK_n cA cB E n)

/-- Stronger common-knowledge recursion starting at `K_A(E)` and `K_B(E)`. -/
noncomputable def seqKStrong (cA cB : CPS Ω) (E : Finset Ω) : ℕ → Finset Ω × Finset Ω
  | 0 => (cA.knowledge E, cB.knowledge E)
  | n + 1 =>
    let (AKn, BKn) := seqKStrong cA cB E n
    (AKn ∩ cA.knowledge BKn, BKn ∩ cB.knowledge AKn)

def InKInfStrong (cA cB : CPS Ω) (E : Finset Ω) (ω : Ω) : Prop :=
  (∀ n : ℕ, ω ∈ (seqKStrong cA cB E n).1) ∧ (∀ n : ℕ, ω ∈ (seqKStrong cA cB E n).2)

/-- Lemma 1 (p. 5), which uses only 1-closedness and concentration (no certainty reflection):
if `ω ∈ E` and `p_{m(ω)}(E) = 1`, then `m(ω) ⊆ E`. -/
lemma lemma1_atom_subset (c : CPS Ω) (hclosed : c.IsOneClosed)
    {E : Finset Ω} {ω : Ω} (hωE : ω ∈ E) (hprob : c.prob (c.atom ω) E = 1) :
    c.atom ω ⊆ E := by
  let m := c.atom ω
  have hmG : m ∈ c.G := c.atom_mem_G ω
  have hm_prob : c.prob m m = 1 := c.concentration m hmG
  have hinter_prob : c.prob m (m ∩ E) = 1 := by
    have hunion : c.prob m (m ∪ E) + c.prob m (m ∩ E) = c.prob m m + c.prob m E := by
      unfold CPS.prob
      exact Finset.sum_union_inter
    have hle : c.prob m (m ∪ E) ≤ 1 := c.prob_le_one hmG (m ∪ E)
    have hge : c.prob m (m ∩ E) ≤ 1 := c.prob_le_one hmG (m ∩ E)
    linarith
  have hinter_G : m ∩ E ∈ c.G := hclosed m hmG (m ∩ E) Finset.inter_subset_left hinter_prob
  have hω_inter : ω ∈ m ∩ E := Finset.mem_inter.mpr ⟨c.mem_atom ω, hωE⟩
  have hsub : m ⊆ m ∩ E := c.atom_subset_of_mem hinter_G hω_inter
  exact hsub.trans Finset.inter_subset_right

/-- Core new observation: without certainty reflection, `J = C^∞ ∩ E` is saturated for Alice. -/
lemma CInf_inter_E_saturated_A (cA cB : CPS Ω) (hA : cA.IsOneClosed) (E : Finset Ω)
    {x y : Ω} (hxC : InCInf cA cB E x) (hxE : x ∈ E) (hy : y ∈ cA.atom x) :
    InCInf cA cB E y ∧ y ∈ E := by
  have hxA0 : cA.prob (cA.atom x) E = 1 := (cA.mem_certainty E x).mp (hxC.1 0)
  have hmE : cA.atom x ⊆ E := lemma1_atom_subset cA hA hxE hxA0
  have hyE : y ∈ E := hmE hy
  have hmy_sub_mx : cA.atom y ⊆ cA.atom x := cA.atom_mono hy
  have hmy_G : cA.atom y ∈ cA.G := cA.atom_mem_G y
  have hyA0 : y ∈ A_n cA cB E 0 := by
    change y ∈ cA.certainty E
    rw [cA.mem_certainty]
    have h1 : 1 ≤ cA.prob (cA.atom y) E := by
      calc (1 : ℝ) = cA.prob (cA.atom y) (cA.atom y) := (cA.concentration _ hmy_G).symm
        _ ≤ cA.prob (cA.atom y) E := cA.prob_mono hmy_G (hmy_sub_mx.trans hmE)
    exact le_antisymm (cA.prob_le_one hmy_G E) h1
  have hmB : ∀ n : ℕ, cA.atom x ⊆ B_n cA cB E n := by
    intro n
    have hx_step : x ∈ A_n cA cB E (n + 1) := hxC.1 (n + 1)
    change x ∈ A_n cA cB E n ∩ cA.certainty (B_n cA cB E n) at hx_step
    have hxCB : cA.prob (cA.atom x) (B_n cA cB E n) = 1 :=
      (cA.mem_certainty (B_n cA cB E n) x).mp (Finset.mem_inter.mp hx_step).2
    exact lemma1_atom_subset cA hA (hxC.2 n) hxCB
  have hyB : ∀ n : ℕ, y ∈ B_n cA cB E n := fun n => hmB n hy
  have hyCB : ∀ n : ℕ, y ∈ cA.certainty (B_n cA cB E n) := by
    intro n
    rw [cA.mem_certainty]
    have h1 : 1 ≤ cA.prob (cA.atom y) (B_n cA cB E n) := by
      calc (1 : ℝ) = cA.prob (cA.atom y) (cA.atom y) := (cA.concentration _ hmy_G).symm
        _ ≤ cA.prob (cA.atom y) (B_n cA cB E n) := cA.prob_mono hmy_G (hmy_sub_mx.trans (hmB n))
    exact le_antisymm (cA.prob_le_one hmy_G (B_n cA cB E n)) h1
  have hyA : ∀ n : ℕ, y ∈ A_n cA cB E n := by
    intro n
    induction n with
    | zero => exact hyA0
    | succ n ih =>
      change y ∈ A_n cA cB E n ∩ cA.certainty (B_n cA cB E n)
      exact Finset.mem_inter.mpr ⟨ih, hyCB n⟩
  exact ⟨⟨hyA, hyB⟩, hyE⟩

/-- Symmetric observation: without certainty reflection, `J = C^∞ ∩ E` is saturated for Bob. -/
lemma CInf_inter_E_saturated_B (cA cB : CPS Ω) (hB : cB.IsOneClosed) (E : Finset Ω)
    {x y : Ω} (hxC : InCInf cA cB E x) (hxE : x ∈ E) (hy : y ∈ cB.atom x) :
    InCInf cA cB E y ∧ y ∈ E := by
  have hxB0 : cB.prob (cB.atom x) E = 1 := (cB.mem_certainty E x).mp (hxC.2 0)
  have hmE : cB.atom x ⊆ E := lemma1_atom_subset cB hB hxE hxB0
  have hyE : y ∈ E := hmE hy
  have hmy_sub_mx : cB.atom y ⊆ cB.atom x := cB.atom_mono hy
  have hmy_G : cB.atom y ∈ cB.G := cB.atom_mem_G y
  have hyB0 : y ∈ B_n cA cB E 0 := by
    change y ∈ cB.certainty E
    rw [cB.mem_certainty]
    have h1 : 1 ≤ cB.prob (cB.atom y) E := by
      calc (1 : ℝ) = cB.prob (cB.atom y) (cB.atom y) := (cB.concentration _ hmy_G).symm
        _ ≤ cB.prob (cB.atom y) E := cB.prob_mono hmy_G (hmy_sub_mx.trans hmE)
    exact le_antisymm (cB.prob_le_one hmy_G E) h1
  have hmA : ∀ n : ℕ, cB.atom x ⊆ A_n cA cB E n := by
    intro n
    have hx_step : x ∈ B_n cA cB E (n + 1) := hxC.2 (n + 1)
    change x ∈ B_n cA cB E n ∩ cB.certainty (A_n cA cB E n) at hx_step
    have hxCA : cB.prob (cB.atom x) (A_n cA cB E n) = 1 :=
      (cB.mem_certainty (A_n cA cB E n) x).mp (Finset.mem_inter.mp hx_step).2
    exact lemma1_atom_subset cB hB (hxC.1 n) hxCA
  have hyA : ∀ n : ℕ, y ∈ A_n cA cB E n := fun n => hmA n hy
  have hyCA : ∀ n : ℕ, y ∈ cB.certainty (A_n cA cB E n) := by
    intro n
    rw [cB.mem_certainty]
    have h1 : 1 ≤ cB.prob (cB.atom y) (A_n cA cB E n) := by
      calc (1 : ℝ) = cB.prob (cB.atom y) (cB.atom y) := (cB.concentration _ hmy_G).symm
        _ ≤ cB.prob (cB.atom y) (A_n cA cB E n) := cB.prob_mono hmy_G (hmy_sub_mx.trans (hmA n))
    exact le_antisymm (cB.prob_le_one hmy_G (A_n cA cB E n)) h1
  have hyB : ∀ n : ℕ, y ∈ B_n cA cB E n := by
    intro n
    induction n with
    | zero => exact hyB0
    | succ n ih =>
      change y ∈ B_n cA cB E n ∩ cB.certainty (A_n cA cB E n)
      exact Finset.mem_inter.mpr ⟨ih, hyCA n⟩
  exact ⟨⟨hyA, hyB⟩, hyE⟩

/-- **Main Theorem (Theorem 4 of Yang & Brandenburger, arXiv:2605.30017v2, without certainty reflection).**
Suppose `(G_A, p_A)` and `(G_B, p_B)` are finite 1-closed CPSs (no certainty reflection assumed).
If an event `E` is common certainty at `ω` (`ω ∈ C^∞`) and `ω ∈ E`, then `E` is common knowledge at `ω` (`ω ∈ K^∞`). -/
theorem theorem4_without_certainty_reflection
    (cA cB : CPS Ω) (hA : cA.IsOneClosed) (hB : cB.IsOneClosed)
    (E : Finset Ω) (ω : Ω) (hC : InCInf cA cB E ω) (hE : ω ∈ E) :
    InKInf cA cB E ω := by
  have hstep : ∀ n : ℕ, ∀ x : Ω, InCInf cA cB E x → x ∈ E →
      x ∈ AK_n cA cB E n ∧ x ∈ BK_n cA cB E n := by
    intro n
    induction n with
    | zero =>
      intro x hxC _
      exact ⟨hxC.1 0, hxC.2 0⟩
    | succ n ih =>
      intro x hxC hxE
      have ⟨hxAK, hxBK⟩ := ih x hxC hxE
      have hxKA : x ∈ cA.knowledge (BK_n cA cB E n) := by
        rw [cA.mem_knowledge]
        intro y hy
        have ⟨hyC, hyE⟩ := CInf_inter_E_saturated_A cA cB hA E hxC hxE hy
        exact (ih y hyC hyE).2
      have hxKB : x ∈ cB.knowledge (AK_n cA cB E n) := by
        rw [cB.mem_knowledge]
        intro y hy
        have ⟨hyC, hyE⟩ := CInf_inter_E_saturated_B cA cB hB E hxC hxE hy
        exact (ih y hyC hyE).1
      exact ⟨Finset.mem_inter.mpr ⟨hxAK, hxKA⟩, Finset.mem_inter.mpr ⟨hxBK, hxKB⟩⟩
  exact ⟨fun n => (hstep n ω hC hE).1, fun n => (hstep n ω hC hE).2⟩

/-- Stronger variant: the same conclusion holds even if the common-knowledge recursion starts at
`A'^{K,0} = K_A(E)` and `B'^{K,0} = K_B(E)`. -/
theorem theorem4_strong_common_knowledge
    (cA cB : CPS Ω) (hA : cA.IsOneClosed) (hB : cB.IsOneClosed)
    (E : Finset Ω) (ω : Ω) (hC : InCInf cA cB E ω) (hE : ω ∈ E) :
    InKInfStrong cA cB E ω := by
  have hstep : ∀ n : ℕ, ∀ x : Ω, InCInf cA cB E x → x ∈ E →
      x ∈ (seqKStrong cA cB E n).1 ∧ x ∈ (seqKStrong cA cB E n).2 := by
    intro n
    induction n with
    | zero =>
      intro x hxC hxE
      refine ⟨?_, ?_⟩
      · change x ∈ cA.knowledge E
        rw [cA.mem_knowledge]
        exact lemma1_atom_subset cA hA hxE ((cA.mem_certainty E x).mp (hxC.1 0))
      · change x ∈ cB.knowledge E
        rw [cB.mem_knowledge]
        exact lemma1_atom_subset cB hB hxE ((cB.mem_certainty E x).mp (hxC.2 0))
    | succ n ih =>
      intro x hxC hxE
      have ⟨hxAK, hxBK⟩ := ih x hxC hxE
      have hxKA : x ∈ cA.knowledge (seqKStrong cA cB E n).2 := by
        rw [cA.mem_knowledge]
        intro y hy
        have ⟨hyC, hyE⟩ := CInf_inter_E_saturated_A cA cB hA E hxC hxE hy
        exact (ih y hyC hyE).2
      have hxKB : x ∈ cB.knowledge (seqKStrong cA cB E n).1 := by
        rw [cB.mem_knowledge]
        intro y hy
        have ⟨hyC, hyE⟩ := CInf_inter_E_saturated_B cA cB hB E hxC hxE hy
        exact (ih y hyC hyE).1
      exact ⟨Finset.mem_inter.mpr ⟨hxAK, hxKA⟩, Finset.mem_inter.mpr ⟨hxBK, hxKB⟩⟩
  exact ⟨fun n => (hstep n ω hC hE).1, fun n => (hstep n ω hC hE).2⟩

/-! ## Non-vacuity witness

`Ω = Fin 2`, `G = {{0}, {0, 1}}`, `p_{0} = (1, 0)`, `p_{0,1} = (1/2, 1/2)`.
This CPS is 1-closed, non-partition (`m(0) = {0} ⊊ {0, 1} = m(1)`), and **fails** certainty reflection.
With `E = {0}` and `ω = 0`, all hypotheses of `theorem4_without_certainty_reflection` hold. -/

private noncomputable def witnessP (g : Finset (Fin 2)) (ω : Fin 2) : ℝ :=
  if g = {0} then (if ω = 0 then 1 else 0) else (1 : ℝ) / 2

private noncomputable def witnessCPS : CPS (Fin 2) where
  G := { {0}, Finset.univ }
  nonempty := by
    intro g hg
    rcases hg with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  cover := by
    intro ω
    exact ⟨Finset.univ, Or.inr rfl, Finset.mem_univ ω⟩
  union_closed := by
    intro g₁ hg₁ g₂ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · right; simp
  inter_closed := by
    intro g₁ hg₁ g₂ hg₂ _
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · left; simp
    · left; simp
    · left; simp
    · right; simp
  p := witnessP
  p_nonneg := by
    intro g _ ω
    unfold witnessP
    split_ifs <;> norm_num
  p_sum_one := by
    intro g hg
    rcases hg with rfl | rfl
    · simp [witnessP]
    · have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
      simp [witnessP, hne]
  concentration := by
    intro g hg
    rcases hg with rfl | rfl
    · simp [witnessP]
    · have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
      simp [witnessP, hne]
  chain_rule := by
    intro g hg f hf hfg E hEf
    rcases hg with rfl | rfl <;> rcases hf with rfl | rfl
    · simp [witnessP]
    · exfalso
      have h1 : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 1
      have h1' : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hfg h1
      simp at h1'
    · have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
      have hcases : E = ∅ ∨ E = {0} := by
        by_cases h0 : (0 : Fin 2) ∈ E
        · right; ext x; constructor
          · exact fun hx => hEf hx
          · intro hx; simp at hx; subst hx; exact h0
        · left; ext x; constructor
          · intro hx; have := hEf hx; simp at this; subst this; exact absurd hx h0
          · intro hx; simp at hx
      rcases hcases with rfl | rfl
      · simp [witnessP, hne]
      · simp [witnessP, hne]
    · have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
      simp [witnessP, hne]

private lemma witnessCPS_isOneClosed : witnessCPS.IsOneClosed := by
  intro g hg E hEg hprob
  rcases hg with rfl | rfl
  · by_cases h0 : (0 : Fin 2) ∈ E
    · left; ext x; constructor
      · exact fun hx => hEg hx
      · intro hx; simp at hx; subst hx; exact h0
    · exfalso
      have hE : E = ∅ := by
        ext x; constructor
        · intro hx; have := hEg hx; simp at this; subst this; exact absurd hx h0
        · intro hx; simp at hx
      subst hE
      simp [CPS.prob] at hprob
  · have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    have hcard : (E.card : ℝ) * ((1 : ℝ) / 2) = 1 := by
      simpa [CPS.prob, witnessCPS, witnessP, hne] using hprob
    have hcard2 : E.card = 2 := by
      have : (E.card : ℝ) = 2 := by linarith
      exact_mod_cast this
    have hEuniv : E = Finset.univ :=
      Finset.eq_univ_of_card E (by simpa using hcard2)
    right; exact hEuniv

private lemma witnessCPS_atom_zero : witnessCPS.atom 0 = {0} := by
  ext x
  constructor
  · intro hx
    exact witnessCPS.atom_subset_of_mem (Or.inl rfl) (by simp) hx
  · intro hx
    simp at hx; subst hx
    exact witnessCPS.mem_atom 0

private lemma witnessCPS_atom_one : witnessCPS.atom 1 = Finset.univ := by
  ext x
  constructor
  · intro _; exact Finset.mem_univ x
  · intro _
    classical
    simp only [CPS.atom, Finset.mem_filter, Finset.mem_univ, true_and]
    intro g hg h1g
    rcases hg with rfl | rfl
    · simp at h1g
    · exact Finset.mem_univ x

private lemma witnessCPS_not_CR : ¬ witnessCPS.CertaintyReflection := by
  intro hCR
  have hprob1 : witnessCPS.prob (witnessCPS.atom 1) {0} = (1 : ℝ) / 2 := by
    have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    rw [witnessCPS_atom_one]
    simp [CPS.prob, witnessCPS, witnessP, hne]
  have h := hCR {0} ((1 : ℝ) / 2) 1 hprob1
  let F : Finset (Fin 2) := by
    classical
    exact Finset.univ.filter (fun ω' : Fin 2 =>
      witnessCPS.prob (witnessCPS.atom ω') {0} = (1 : ℝ) / 2)
  have h0_not : (0 : Fin 2) ∉ F := by
    classical
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [witnessCPS_atom_zero]
    simp [CPS.prob, witnessCPS, witnessP]
  have hsub : F ⊆ ({1} : Finset (Fin 2)) := by
    intro ω' hω'
    fin_cases ω'
    · exact absurd hω' h0_not
    · simp
  have hle : witnessCPS.prob (witnessCPS.atom 1) F ≤ (1 : ℝ) / 2 := by
    calc witnessCPS.prob (witnessCPS.atom 1) F
        ≤ witnessCPS.prob (witnessCPS.atom 1) {1} :=
          witnessCPS.prob_mono (witnessCPS.atom_mem_G 1) hsub
      _ = (1 : ℝ) / 2 := by
          have hne : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
          rw [witnessCPS_atom_one]
          simp [CPS.prob, witnessCPS, witnessP, hne]
  change witnessCPS.prob (witnessCPS.atom 1) F = 1 at h
  linarith

/-- Helper: `0 ∈ A^n` and `0 ∈ B^n` for all `n` in the witness CPS with `E = {0}`. -/
private lemma witness_zero_in_CInf : InCInf witnessCPS witnessCPS {0} 0 := by
  have h0_mem : ∀ n : ℕ, (0 : Fin 2) ∈ A_n witnessCPS witnessCPS {0} n ∧
      (0 : Fin 2) ∈ B_n witnessCPS witnessCPS {0} n := by
    intro n
    induction n with
    | zero =>
      have hc : (0 : Fin 2) ∈ witnessCPS.certainty {0} := by
        rw [witnessCPS.mem_certainty, witnessCPS_atom_zero]
        simp [CPS.prob, witnessCPS, witnessP]
      exact ⟨hc, hc⟩
    | succ n ih =>
      have hstepA : (0 : Fin 2) ∈ witnessCPS.certainty (B_n witnessCPS witnessCPS {0} n) := by
        rw [witnessCPS.mem_certainty, witnessCPS_atom_zero]
        have hsub : ({0} : Finset (Fin 2)) ⊆ B_n witnessCPS witnessCPS {0} n := by
          intro x hx; simp at hx; subst hx; exact ih.2
        have h1 : 1 ≤ witnessCPS.prob {0} (B_n witnessCPS witnessCPS {0} n) := by
          calc (1 : ℝ) = witnessCPS.prob {0} {0} := by simp [CPS.prob, witnessCPS, witnessP]
            _ ≤ witnessCPS.prob {0} (B_n witnessCPS witnessCPS {0} n) :=
              witnessCPS.prob_mono (Or.inl rfl) hsub
        exact le_antisymm (witnessCPS.prob_le_one (Or.inl rfl) _) h1
      have hstepB : (0 : Fin 2) ∈ witnessCPS.certainty (A_n witnessCPS witnessCPS {0} n) := by
        rw [witnessCPS.mem_certainty, witnessCPS_atom_zero]
        have hsub : ({0} : Finset (Fin 2)) ⊆ A_n witnessCPS witnessCPS {0} n := by
          intro x hx; simp at hx; subst hx; exact ih.1
        have h1 : 1 ≤ witnessCPS.prob {0} (A_n witnessCPS witnessCPS {0} n) := by
          calc (1 : ℝ) = witnessCPS.prob {0} {0} := by simp [CPS.prob, witnessCPS, witnessP]
            _ ≤ witnessCPS.prob {0} (A_n witnessCPS witnessCPS {0} n) :=
              witnessCPS.prob_mono (Or.inl rfl) hsub
        exact le_antisymm (witnessCPS.prob_le_one (Or.inl rfl) _) h1
      exact ⟨Finset.mem_inter.mpr ⟨ih.1, hstepA⟩, Finset.mem_inter.mpr ⟨ih.2, hstepB⟩⟩
  exact ⟨fun n => (h0_mem n).1, fun n => (h0_mem n).2⟩

/-- Non-vacuity witness: all hypotheses of `theorem4_without_certainty_reflection` are simultaneously
satisfied on `Fin 2` with a CPS that is 1-closed, non-partition, and fails certainty reflection. -/
theorem example_nonvacuous :
    ∃ (cA cB : CPS (Fin 2)) (E : Finset (Fin 2)) (ω : Fin 2),
      cA.IsOneClosed ∧ cB.IsOneClosed ∧
      ¬ cA.CertaintyReflection ∧ ¬ cB.CertaintyReflection ∧
      InCInf cA cB E ω ∧ ω ∈ E ∧ InKInf cA cB E ω :=
  ⟨witnessCPS, witnessCPS, {0}, 0,
    witnessCPS_isOneClosed, witnessCPS_isOneClosed,
    witnessCPS_not_CR, witnessCPS_not_CR,
    witness_zero_in_CInf, by simp,
    theorem4_without_certainty_reflection witnessCPS witnessCPS
      witnessCPS_isOneClosed witnessCPS_isOneClosed {0} 0 witness_zero_in_CInf (by simp)⟩

#print axioms theorem4_without_certainty_reflection
#print axioms theorem4_strong_common_knowledge
#print axioms example_nonvacuous

end YangBrandenburger
