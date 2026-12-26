import Mathlib

/-!
# Agreement Theorem Without Certainty Reflection

Complete, assumption-free Lean 4 / Mathlib formalization resolving the open question of
Erya Yang and Adam Brandenburger, *"Conditional Probability Spaces and the Structure of Agreement"*,
arXiv:2605.30017v2 [math.PR] (22 Jul 2026), Section 5.3 (*Certainty Reflection*), p. 11:

> "Certainty reflection is used in two places in the paper. First, it is one of the hypotheses of
> our Agreement Theorem, appearing as a condition for Lemma 3, which establishes saturation.
> We do not know if our Agreement Theorem remains true or fails without this condition."

**Answer:** **YES**: Theorem 1 (the Agreement Theorem) remains true on every finite state space
`Ω` without certainty reflection (Definition 4).

Every definition below is taken directly from `arXiv:2605.30017v2`:
- `CPS Ω`: Definition 1 (finite state space, nonempty conditioning events `G`, closure under
  binary unions and nonempty binary intersections, covering `Ω`, probability measures `p G`
  satisfying concentration and the chain rule).
- `CPS.atom`: eq. (1), `m_i(x) = ⋂ {G ∈ G_i : x ∈ G}`.
- `CPS.cert`: Definition 2, `C_i(F) = {x : p_{m_i(x)}(F) = 1}`.
- `A_seq`, `B_seq`, `C_inf`: eqs. (3)–(5) and Definition 3 (common certainty of `(q_A, q_B)` for `E`).
- `meetAtom`: `m(ω) = ⋂ {G ∈ G_A ∩ G_B : ω ∈ G}`.
- `LocallyConsistent`: Definition 5 (`p_{m(ω)}^A = p_{m(ω)}^B`).
- `CPS.OneClosed`: Definition 6 (`∀ G ∈ G_i, ∀ F ⊆ G, p_G(F) = 1 → F ∈ G_i`).
- `CPS.CertaintyReflection`: Definition 4 (defined ONLY to witness in `nonvacuity_example`
  that our theorem applies strictly beyond certainty-reflection CPSs!).
- **Main theorem:** `agreement_without_certainty_reflection`.
- **Non-vacuity:** `nonvacuity_example` (2-state 1-closed locally consistent pair failing
  certainty reflection, satisfying every hypothesis of the main theorem).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace YangBrandenburger2026

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Measure of an event `F` under a point-mass function `μ : Ω → ℝ`. -/
def prob (μ : Ω → ℝ) (F : Finset Ω) : ℝ := ∑ z ∈ F, μ z

/-- Definition 1 (Yang & Brandenburger 2026, arXiv:2605.30017v2):
    A finite conditional probability space `(G, p)` whose conditioning family `G` consists of
    nonempty subsets of `Ω`, covers `Ω`, and is closed under binary unions and nonempty binary
    intersections, with probability measures `p G` satisfying concentration and the chain rule. -/
structure CPS (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  G : Finset (Finset Ω)
  nonempty_mem : ∀ H ∈ G, H.Nonempty
  union_mem : ∀ H₁ ∈ G, ∀ H₂ ∈ G, H₁ ∪ H₂ ∈ G
  inter_mem : ∀ H₁ ∈ G, ∀ H₂ ∈ G, (H₁ ∩ H₂).Nonempty → H₁ ∩ H₂ ∈ G
  cover : ∀ x : Ω, ∃ H ∈ G, x ∈ H
  p : Finset Ω → Ω → ℝ
  p_nonneg : ∀ H ∈ G, ∀ z : Ω, 0 ≤ p H z
  p_sum_one : ∀ H ∈ G, ∑ z : Ω, p H z = 1
  concentration : ∀ H ∈ G, prob (p H) H = 1
  chain_rule : ∀ H₁ ∈ G, ∀ H₂ ∈ G, H₁ ⊆ H₂ → ∀ E : Finset Ω, E ⊆ H₁ →
    prob (p H₂) E = prob (p H₂) H₁ * prob (p H₁) E

namespace CPS

variable (c : CPS Ω)

/-- Points outside `H ∈ G` have zero probability under `p H`. -/
lemma p_zero_outside {H : Finset Ω} (hH : H ∈ c.G) {z : Ω} (hz : z ∉ H) :
    c.p H z = 0 := by
  have hsum : ∑ w ∈ H, c.p H w + ∑ w ∈ Hᶜ, c.p H w = ∑ w : Ω, c.p H w :=
    Finset.sum_add_sum_compl H (c.p H)
  have hcompl : ∑ w ∈ Hᶜ, c.p H w = 0 := by
    have h1 := c.p_sum_one H hH
    have h2 : ∑ w ∈ H, c.p H w = 1 := c.concentration H hH
    linarith
  have hmem : z ∈ Hᶜ := Finset.mem_compl.mpr hz
  exact le_antisymm
    (calc c.p H z ≤ ∑ w ∈ Hᶜ, c.p H w :=
            Finset.single_le_sum (fun w _ => c.p_nonneg H hH w) hmem
        _ = 0 := hcompl)
    (c.p_nonneg H hH z)

/-- For any event `E`, `prob (p H) E = prob (p H) (E ∩ H)`. -/
lemma prob_inter_self {H : Finset Ω} (hH : H ∈ c.G) (E : Finset Ω) :
    prob (c.p H) E = prob (c.p H) (E ∩ H) := by
  unfold prob
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun z hz hnot => ?_
  have hzH : z ∉ H := fun h => hnot (Finset.mem_inter.mpr ⟨hz, h⟩)
  exact c.p_zero_outside hH hzH

/-- `prob (p H) E` is monotone in `E`. -/
lemma prob_mono {H : Finset Ω} (hH : H ∈ c.G) {E₁ E₂ : Finset Ω} (h : E₁ ⊆ E₂) :
    prob (c.p H) E₁ ≤ prob (c.p H) E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun z _ _ => c.p_nonneg H hH z)

/-- `prob (p H) E ≤ 1`. -/
lemma prob_le_one {H : Finset Ω} (hH : H ∈ c.G) (E : Finset Ω) :
    prob (c.p H) E ≤ 1 := by
  rw [← c.p_sum_one H hH]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
    (fun z _ _ => c.p_nonneg H hH z)

/-- Finite closure under nonempty intersections of a nonempty finset of members of `c.G`. -/
lemma finset_biInf_mem (S : Finset (Finset Ω)) (hS_ne : S.Nonempty) (hS_sub : S ⊆ c.G)
    (h_inter_ne : (S.inf' hS_ne id).Nonempty) :
    S.inf' hS_ne id ∈ c.G := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS_ne Finset.not_nonempty_empty
  | insert a T ha ih =>
    by_cases hT : T.Nonempty
    · have hinf : (insert a T).inf' (Finset.insert_nonempty a T) id = a ∩ T.inf' hT id := by
        simp [Finset.inf'_insert hT]
      rw [hinf] at h_inter_ne ⊢
      have haG : a ∈ c.G := hS_sub (Finset.mem_insert_self a T)
      have hTG : T ⊆ c.G := fun x hx => hS_sub (Finset.mem_insert_of_mem hx)
      have hT_inter_ne : (T.inf' hT id).Nonempty := h_inter_ne.mono Finset.inter_subset_right
      exact c.inter_mem a haG _ (ih hT hTG hT_inter_ne) h_inter_ne
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simpa using hS_sub (Finset.mem_singleton_self a)

/-- The finite collection of conditioning events containing `x`. -/
def containing (x : Ω) : Finset (Finset Ω) := c.G.filter (fun H => x ∈ H)

lemma containing_nonempty (x : Ω) : (c.containing x).Nonempty := by
  obtain ⟨H, hH, hx⟩ := c.cover x
  exact ⟨H, Finset.mem_filter.mpr ⟨hH, hx⟩⟩

/-- Equation (1): The `G`-atom containing `x`, `m(x) = ⋂ {H ∈ G : x ∈ H}`. -/
def atom (x : Ω) : Finset Ω :=
  (c.containing x).inf' (c.containing_nonempty x) id

lemma mem_atom (x : Ω) : x ∈ c.atom x := by
  rw [atom, Finset.mem_inf']
  intro H hH
  exact (Finset.mem_filter.mp hH).2

lemma atom_subset_of_mem {H : Finset Ω} (hH : H ∈ c.G) {x : Ω} (hx : x ∈ H) :
    c.atom x ⊆ H :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨hH, hx⟩)

lemma atom_mem (x : Ω) : c.atom x ∈ c.G := by
  refine c.finset_biInf_mem (c.containing x) (c.containing_nonempty x)
    (Finset.filter_subset _ _) ⟨x, c.mem_atom x⟩

/-- If `y ∈ atom x`, then `atom y ⊆ atom x`. -/
lemma atom_mono {x y : Ω} (hy : y ∈ c.atom x) : c.atom y ⊆ c.atom x :=
  c.atom_subset_of_mem (c.atom_mem x) hy

/-- A nonempty union of atoms lies in `c.G`. -/
lemma biUnion_atoms_mem {U : Finset Ω} (hU : U.Nonempty) :
    U.biUnion c.atom ∈ c.G := by
  induction U using Finset.induction_on with
  | empty => exact absurd hU Finset.not_nonempty_empty
  | insert a T ha ih =>
    by_cases hT : T.Nonempty
    · rw [Finset.biUnion_insert]
      exact c.union_mem _ (c.atom_mem a) _ (ih hT)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simpa using c.atom_mem a

/-- Definition 2: Certainty operator `C(F) = {x : p_{m(x)}(F) = 1}`. -/
def cert (F : Finset Ω) : Finset Ω :=
  Finset.univ.filter (fun x => prob (c.p (c.atom x)) F = 1)

lemma mem_cert {F : Finset Ω} {x : Ω} :
    x ∈ c.cert F ↔ prob (c.p (c.atom x)) F = 1 := by
  simp [cert]

/-- Definition 6: `1`-closedness. Every event `F ⊆ H ∈ G` with `p_H(F) = 1` lies in `G`. -/
def OneClosed : Prop :=
  ∀ H ∈ c.G, ∀ F : Finset Ω, F ⊆ H → prob (c.p H) F = 1 → F ∈ c.G

/-- Support of `p H`: `{z ∈ H : p H z > 0}`. -/
def supp (H : Finset Ω) : Finset Ω := H.filter (fun z => 0 < c.p H z)

lemma supp_subset (H : Finset Ω) : c.supp H ⊆ H := Finset.filter_subset _ _

lemma prob_supp {H : Finset Ω} (hH : H ∈ c.G) : prob (c.p H) (c.supp H) = 1 := by
  rw [← c.concentration H hH]
  unfold prob
  refine Finset.sum_subset (c.supp_subset H) fun z hz hnot => ?_
  have hle : ¬ 0 < c.p H z := fun hpos => hnot (Finset.mem_filter.mpr ⟨hz, hpos⟩)
  exact le_antisymm (not_lt.mp hle) (c.p_nonneg H hH z)

lemma supp_nonempty {H : Finset Ω} (hH : H ∈ c.G) : (c.supp H).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := c.prob_supp hH
  simp [h, prob] at this

lemma supp_mem_of_oneClosed (h1 : c.OneClosed) {H : Finset Ω} (hH : H ∈ c.G) :
    c.supp H ∈ c.G :=
  h1 H hH (c.supp H) (c.supp_subset H) (c.prob_supp hH)

/-- On any `G ∈ c.G` contained in `c.supp H`, `p_H(G) > 0`. -/
lemma prob_pos_of_subset_supp {H G : Finset Ω} (hH : H ∈ c.G) (hG_ne : G.Nonempty)
    (hG_sub : G ⊆ c.supp H) : 0 < prob (c.p H) G := by
  obtain ⟨z, hz⟩ := hG_ne
  have hz_pos : 0 < c.p H z := (Finset.mem_filter.mp (hG_sub hz)).2
  exact hz_pos.trans_le (Finset.single_le_sum (fun w _ => c.p_nonneg H hH w) hz)

/-- If `G ⊆ c.supp H` and `p_G(F) = 1`, then `G ⊆ F` (full support on `G`). -/
lemma subset_of_prob_one_on_supp {H G F : Finset Ω} (hH : H ∈ c.G) (hG : G ∈ c.G)
    (hG_sub : G ⊆ c.supp H) (hp : prob (c.p G) F = 1) : G ⊆ F := by
  intro z hz
  by_contra hzF
  have hz_pos : 0 < c.p H z := (Finset.mem_filter.mp (hG_sub hz)).2
  have hchain := c.chain_rule G hG H hH (hG_sub.trans (c.supp_subset H)) {z}
    (Finset.singleton_subset_iff.mpr hz)
  have hGz_zero : c.p G z = 0 := by
    have hcomp : prob (c.p G) (F ∩ G) = 1 := by rwa [← c.prob_inter_self hG F]
    have hsub : {z} ⊆ G \ F := by
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact Finset.mem_sdiff.mpr ⟨hz, hzF⟩
    have hsum : prob (c.p G) (F ∩ G) + prob (c.p G) (G \ F) = prob (c.p G) G := by
      unfold prob
      rw [← Finset.sum_union]
      · congr 1; ext w; simp [and_comm]
        by_cases hw : w ∈ G <;> by_cases hwf : w ∈ F <;> simp [hw, hwf]
      · exact Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hdiff0 : prob (c.p G) (G \ F) = 0 := by linarith [c.concentration G hG]
    exact le_antisymm
      (calc c.p G z = prob (c.p G) {z} := by simp [prob]
          _ ≤ prob (c.p G) (G \ F) := c.prob_mono hG hsub
          _ = 0 := hdiff0)
      (c.p_nonneg G hG z)
  simp [prob, hGz_zero] at hchain
  linarith

/-- Definition 4 (for non-vacuity check only; NOT assumed in the main theorem). -/
def CertaintyReflection : Prop :=
  ∀ (E : Finset Ω) (q : ℝ) (x : Ω),
    prob (c.p (c.atom x)) E = q →
    prob (c.p (c.atom x)) (Finset.univ.filter (fun y => prob (c.p (c.atom y)) E = q)) = 1

/-- Weighted inclusion-exclusion lemma (Lemmas 5–6 of `arXiv:2605.30017v2`, in linear form).
    For any modular valuation `L` vanishing on every `c.G`-atom contained in `G ∈ c.G`,
    we have `L(G) = 0`. -/
lemma modular_vanishes_of_atoms (L : Finset Ω → ℝ)
    (h_empty : L ∅ = 0)
    (h_inc_exc : ∀ F₁ F₂ : Finset Ω, L (F₁ ∪ F₂) = L F₁ + L F₂ - L (F₁ ∩ F₂)) :
    ∀ (k : ℕ) (G : Finset Ω), G ∈ c.G →
      (G.image c.atom).card ≤ k →
      (∀ x ∈ G, L (c.atom x) = 0) →
      L G = 0 := by
  intro k
  induction k with
  | zero =>
    intro G hG hcard _
    have hG_ne := c.nonempty_mem G hG
    have : (G.image c.atom).Nonempty := hG_ne.image c.atom
    have hpos : 0 < (G.image c.atom).card := Finset.card_pos.mpr this
    omega
  | succ k ih =>
    intro G hG hcard hvan
    let atomsG : Finset (Finset Ω) := G.image c.atom
    have hG_ne := c.nonempty_mem G hG
    have hatoms_ne : atomsG.Nonempty := hG_ne.image c.atom
    by_cases h1 : atomsG.card = 1
    · obtain ⟨μ, hμ_eq⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hxG⟩ := hG_ne
      have hax : c.atom x = μ := by
        have : c.atom x ∈ atomsG := Finset.mem_image_of_mem c.atom hxG
        rwa [hμ_eq, Finset.mem_singleton] at this
      have hG_eq : G = c.atom x := by
        apply Finset.Subset.antisymm
        · intro y hy
          have hay : c.atom y = μ := by
            have : c.atom y ∈ atomsG := Finset.mem_image_of_mem c.atom hy
            rwa [hμ_eq, Finset.mem_singleton] at this
          rw [hax, ← hay]
          exact c.mem_atom y
        · exact c.atom_subset_of_mem hG hxG
      rw [hG_eq]
      exact hvan x hxG
    · -- Pick an atom μK of maximum cardinality in atomsG
      obtain ⟨μK, hμK_mem, hμK_max⟩ := Finset.exists_max_image atomsG Finset.card hatoms_ne
      let rest : Finset (Finset Ω) := atomsG.erase μK
      have hrest_card : rest.card ≤ k := by
        have hce : rest.card = atomsG.card - 1 := by
          simpa [rest] using Finset.card_erase_of_mem hμK_mem
        have hle : atomsG.card ≤ k + 1 := hcard
        omega
      have hrest_ne : rest.Nonempty := by
        have hgt : 1 < atomsG.card := by
          have := Finset.card_pos.mpr hatoms_ne
          omega
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hμK_mem]; omega)
      -- Let U = ⋃_{μ ∈ rest} μ
      let U : Finset Ω := rest.biUnion id
      have hU_mem : U ∈ c.G := by
        -- Prove by induction on rest
        have hmem_of : ∀ S : Finset (Finset Ω), S.Nonempty → (∀ μ ∈ S, μ ∈ c.G) →
            S.biUnion id ∈ c.G := by
          intro S hS hSG
          induction S using Finset.induction_on with
          | empty => exact absurd hS Finset.not_nonempty_empty
          | insert a T ha ihT =>
            by_cases hT : T.Nonempty
            · rw [Finset.biUnion_insert]
              exact c.union_mem a (hSG a (Finset.mem_insert_self a T)) _
                (ihT hT fun μ hμ => hSG μ (Finset.mem_insert_of_mem hμ))
            · rw [Finset.not_nonempty_iff_eq_empty] at hT
              subst hT
              simpa using hSG a (Finset.mem_singleton_self a)
        refine hmem_of rest hrest_ne fun μ hμ => ?_
        have hμ_in : μ ∈ atomsG := Finset.mem_of_mem_erase hμ
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hμ_in
        exact c.atom_mem x
      have hU_sub : U ⊆ G := by
        intro z hz
        obtain ⟨μ, hμ_r, hzμ⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hμ_r)
        exact c.atom_subset_of_mem hG hxG hzμ
      have hμK_memG : μK ∈ c.G := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hμK_mem
        exact c.atom_mem x
      have hμK_sub : μK ⊆ G := by
        obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hμK_mem
        exact c.atom_subset_of_mem hG hxG
      have hG_eq : G = U ∪ μK := by
        apply Finset.Subset.antisymm
        · intro z hz
          by_cases h : c.atom z = μK
          · exact Finset.mem_union_right _ (h ▸ c.mem_atom z)
          · have hmem : c.atom z ∈ rest :=
              Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem c.atom hz⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c.atom z, hmem, c.mem_atom z⟩)
        · exact Finset.union_subset hU_sub hμK_sub
      -- Show every atom of a point in U lies in rest (by maximality of μK)
      have hatom_in_rest : ∀ z ∈ U, c.atom z ∈ rest := by
        intro z hz
        obtain ⟨μ, hμ_r, hzμ⟩ := Finset.mem_biUnion.mp hz
        have hμ_in : μ ∈ atomsG := Finset.mem_of_mem_erase hμ_r
        have hμ_G : μ ∈ c.G := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hμ_in
          exact c.atom_mem x
        have haz_sub : c.atom z ⊆ μ := c.atom_subset_of_mem hμ_G hzμ
        have hne : c.atom z ≠ μK := by
          intro heq
          have hle : μK.card ≤ μ.card := heq ▸ Finset.card_le_card haz_sub
          have hge : μ.card ≤ μK.card := hμK_max μ hμ_in
          have hcard_eq : μ.card = μK.card := le_antisymm hge hle
          have hμ_eq : μ = μK := (Finset.eq_of_subset_of_card_le (heq ▸ haz_sub) hcard_eq.le).symm
          exact (Finset.mem_erase.mp hμ_r).1 hμ_eq
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem c.atom (hU_sub hz)⟩
      have hU_atoms_sub : U.image c.atom ⊆ rest := by
        intro μ hμ
        obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hμ
        exact hatom_in_rest z hzU
      have hLU : L U = 0 :=
        ih U hU_mem ((Finset.card_le_card hU_atoms_sub).trans hrest_card)
          (fun x hx => hvan x (hU_sub hx))
      have hLμK : L μK = 0 := by
        obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hμK_mem
        exact hvan x hxG
      have hLinter : L (U ∩ μK) = 0 := by
        by_cases hne : (U ∩ μK).Nonempty
        · have hinter_G : U ∩ μK ∈ c.G := c.inter_mem U hU_mem μK hμK_memG hne
          have hinter_atoms : (U ∩ μK).image c.atom ⊆ rest := by
            intro μ hμ
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hμ
            exact hatom_in_rest z (Finset.mem_inter.mp hz).1
          exact ih (U ∩ μK) hinter_G ((Finset.card_le_card hinter_atoms).trans hrest_card)
            (fun x hx => hvan x (hU_sub (Finset.mem_inter.mp hx).1))
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, h_empty]
      rw [hG_eq, h_inc_exc U μK, hLU, hLμK, hLinter]
      ring

end CPS

/-- Equation (3)–(4): Common-certainty recursion `(A^n, B^n)` for `(qA, qB)` and event `E`. -/
def AB_seq (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) : ℕ → Finset Ω × Finset Ω
  | 0 =>
    (Finset.univ.filter (fun x => prob (A.p (A.atom x)) E = qA),
     Finset.univ.filter (fun x => prob (B.p (B.atom x)) E = qB))
  | n + 1 =>
    let prev := AB_seq A B E qA qB n
    (prev.1 ∩ A.cert prev.2, prev.2 ∩ B.cert prev.1)

def A_seq (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) (n : ℕ) : Finset Ω :=
  (AB_seq A B E qA qB n).1

def B_seq (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) (n : ℕ) : Finset Ω :=
  (AB_seq A B E qA qB n).2

/-- Equation (5): Common certainty `C^∞ = (⋂_n A^n) ∩ (⋂_n B^n)`. -/
def C_inf (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) : Set Ω :=
  {x : Ω | (∀ n, x ∈ A_seq A B E qA qB n) ∧ (∀ n, x ∈ B_seq A B E qA qB n)}

lemma A_seq_antitone (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) :
    ∀ n, A_seq A B E qA qB (n + 1) ⊆ A_seq A B E qA qB n :=
  fun _ => Finset.inter_subset_left

lemma B_seq_antitone (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) :
    ∀ n, B_seq A B E qA qB (n + 1) ⊆ B_seq A B E qA qB n :=
  fun _ => Finset.inter_subset_left

lemma A_seq_sub_of_le (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) {m n : ℕ} (h : m ≤ n) :
    A_seq A B E qA qB n ⊆ A_seq A B E qA qB m := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact (A_seq_antitone A B E qA qB _).trans ih

lemma B_seq_sub_of_le (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) {m n : ℕ} (h : m ≤ n) :
    B_seq A B E qA qB n ⊆ B_seq A B E qA qB m := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact (B_seq_antitone A B E qA qB _).trans ih

/-- On a finite state space, the decreasing sequence `(A^n, B^n)` stabilizes in finitely many steps. -/
lemma AB_seq_stabilizes (A B : CPS Ω) (E : Finset Ω) (qA qB : ℝ) :
    ∃ N : ℕ, A_seq A B E qA qB (N + 1) = A_seq A B E qA qB N ∧
             B_seq A B E qA qB (N + 1) = B_seq A B E qA qB N := by
  by_contra h
  push Not at h
  have hdec : ∀ n : ℕ,
      (A_seq A B E qA qB (n + 1)).card + (B_seq A B E qA qB (n + 1)).card <
      (A_seq A B E qA qB n).card + (B_seq A B E qA qB n).card := by
    intro n
    have hAle := Finset.card_le_card (A_seq_antitone A B E qA qB n)
    have hBle := Finset.card_le_card (B_seq_antitone A B E qA qB n)
    by_cases hA : A_seq A B E qA qB (n + 1) = A_seq A B E qA qB n
    · have hB : B_seq A B E qA qB (n + 1) ≠ B_seq A B E qA qB n := h n hA
      have hBlt : (B_seq A B E qA qB (n + 1)).card < (B_seq A B E qA qB n).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨B_seq_antitone A B E qA qB n, hB⟩)
      omega
    · have hAlt : (A_seq A B E qA qB (n + 1)).card < (A_seq A B E qA qB n).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨A_seq_antitone A B E qA qB n, hA⟩)
      omega
  have hbound : ∀ n : ℕ,
      (A_seq A B E qA qB n).card + (B_seq A B E qA qB n).card + n ≤
      (A_seq A B E qA qB 0).card + (B_seq A B E qA qB 0).card := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := hdec n; omega
  have := hbound ((A_seq A B E qA qB 0).card + (B_seq A B E qA qB 0).card + 1)
  omega

/-- The meet family `G_A ∧ G_B = G_A ∩ G_B`. -/
def meetFamily (A B : CPS Ω) : Finset (Finset Ω) := A.G ∩ B.G

lemma meet_containing_nonempty (A B : CPS Ω) (ω : Ω) :
    ((meetFamily A B).filter (fun H => ω ∈ H)).Nonempty := by
  refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨?_, Finset.mem_univ ω⟩⟩
  have hA_univ : Finset.univ ∈ A.G := by
    have hne : (Finset.univ : Finset Ω).Nonempty := ⟨ω, Finset.mem_univ ω⟩
    have heq : (Finset.univ : Finset Ω).biUnion A.atom = Finset.univ := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨z, A.mem_atom z⟩
    rw [← heq]; exact A.biUnion_atoms_mem hne
  have hB_univ : Finset.univ ∈ B.G := by
    have hne : (Finset.univ : Finset Ω).Nonempty := ⟨ω, Finset.mem_univ ω⟩
    have heq : (Finset.univ : Finset Ω).biUnion B.atom = Finset.univ := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨z, B.mem_atom z⟩
    rw [← heq]; exact B.biUnion_atoms_mem hne
  exact Finset.mem_inter.mpr ⟨hA_univ, hB_univ⟩

/-- The `(G_A ∧ G_B)`-atom `m(ω)` containing `ω`. -/
def meetAtom (A B : CPS Ω) (ω : Ω) : Finset Ω :=
  ((meetFamily A B).filter (fun H => ω ∈ H)).inf' (meet_containing_nonempty A B ω) id

lemma mem_meetAtom (A B : CPS Ω) (ω : Ω) : ω ∈ meetAtom A B ω := by
  rw [meetAtom, Finset.mem_inf']
  intro H hH
  exact (Finset.mem_filter.mp hH).2

lemma meetAtom_subset_of_mem (A B : CPS Ω) {H : Finset Ω}
    (hHA : H ∈ A.G) (hHB : H ∈ B.G) {ω : Ω} (hω : ω ∈ H) :
    meetAtom A B ω ⊆ H :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hHA, hHB⟩, hω⟩)

lemma meetAtom_mem_A (A B : CPS Ω) (ω : Ω) : meetAtom A B ω ∈ A.G := by
  refine A.finset_biInf_mem ((meetFamily A B).filter (fun H => ω ∈ H))
    (meet_containing_nonempty A B ω) ?_ ⟨ω, mem_meetAtom A B ω⟩
  intro H hH
  exact (Finset.mem_inter.mp (Finset.mem_filter.mp hH).1).1

lemma meetAtom_mem_B (A B : CPS Ω) (ω : Ω) : meetAtom A B ω ∈ B.G := by
  refine B.finset_biInf_mem ((meetFamily A B).filter (fun H => ω ∈ H))
    (meet_containing_nonempty A B ω) ?_ ⟨ω, mem_meetAtom A B ω⟩
  intro H hH
  exact (Finset.mem_inter.mp (Finset.mem_filter.mp hH).1).2

/-- Definition 5: Local consistency at `ω` (`p_{m(ω)}^A = p_{m(ω)}^B`). -/
def LocallyConsistent (A B : CPS Ω) (ω : Ω) : Prop :=
  A.p (meetAtom A B ω) = B.p (meetAtom A B ω)

/-- **Main Theorem (Yang & Brandenburger 2026, Theorem 1, WITHOUT certainty reflection).**
    On any finite state space `Ω`, if `(G_A, p_A)` and `(G_B, p_B)` are `1`-closed CPSs,
    `ω ∈ C^∞` for `(q_A, q_B)` and event `E`, and local consistency holds at `ω`,
    then `q_A = q_B`. -/
theorem agreement_without_certainty_reflection
    (A B : CPS Ω)
    (h1A : A.OneClosed) (h1B : B.OneClosed)
    (E : Finset Ω) (qA qB : ℝ) (ω : Ω)
    (hC : ω ∈ C_inf A B E qA qB)
    (hLC : LocallyConsistent A B ω) :
    qA = qB := by
  -- Step 1: Stabilize (A^n, B^n) at some finite N.
  obtain ⟨N, hNA, hNB⟩ := AB_seq_stabilizes A B E qA qB
  set Ainf := A_seq A B E qA qB N
  set Binf := B_seq A B E qA qB N
  have hAinf_sub0 : Ainf ⊆ A_seq A B E qA qB 0 := A_seq_sub_of_le A B E qA qB (Nat.zero_le N)
  have hBinf_sub0 : Binf ⊆ B_seq A B E qA qB 0 := B_seq_sub_of_le A B E qA qB (Nat.zero_le N)
  have hAinf_cert : ∀ x ∈ Ainf, prob (A.p (A.atom x)) Binf = 1 := by
    intro x hx
    have : x ∈ A_seq A B E qA qB (N + 1) := hNA.symm ▸ hx
    exact A.mem_cert.mp (Finset.mem_inter.mp this).2
  have hBinf_cert : ∀ y ∈ Binf, prob (B.p (B.atom y)) Ainf = 1 := by
    intro y hy
    have : y ∈ B_seq A B E qA qB (N + 1) := hNB.symm ▸ hy
    exact B.mem_cert.mp (Finset.mem_inter.mp this).2
  have hωA : ω ∈ Ainf := hC.1 N
  have hωB : ω ∈ Binf := hC.2 N
  -- Step 2: Let H = m(ω) and S = supp(p_H). Then S ∈ G_A ∩ G_B.
  set H := meetAtom A B ω
  have hHA : H ∈ A.G := meetAtom_mem_A A B ω
  have hHB : H ∈ B.G := meetAtom_mem_B A B ω
  have hωH : ω ∈ H := mem_meetAtom A B ω
  have hprob_eq : A.p H = B.p H := hLC
  set S := A.supp H
  have hS_eqB : B.supp H = S := by
    simp only [CPS.supp, S, hprob_eq]
  have hS_sub : S ⊆ H := A.supp_subset H
  have hSA : S ∈ A.G := A.supp_mem_of_oneClosed h1A hHA
  have hSB : S ∈ B.G := by rw [← hS_eqB]; exact B.supp_mem_of_oneClosed h1B hHB
  -- Step 3: U = Ainf ∩ S equals V = Binf ∩ S, and is both A-saturated and B-saturated.
  set U := Ainf ∩ S
  set V := Binf ∩ S
  have hU_to_V : ∀ x ∈ U, A.atom x ⊆ V := by
    intro x hx
    have hxA : x ∈ Ainf := (Finset.mem_inter.mp hx).1
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
    have hax_sub : A.atom x ⊆ S := A.atom_subset_of_mem hSA hxS
    have hax_B : A.atom x ⊆ Binf :=
      A.subset_of_prob_one_on_supp hHA (A.atom_mem x) hax_sub (hAinf_cert x hxA)
    exact Finset.subset_inter hax_B hax_sub
  have hV_to_U : ∀ y ∈ V, B.atom y ⊆ U := by
    intro y hy
    have hyB : y ∈ Binf := (Finset.mem_inter.mp hy).1
    have hyS : y ∈ S := (Finset.mem_inter.mp hy).2
    have hay_sub : B.atom y ⊆ S := B.atom_subset_of_mem hSB hyS
    have hay_A : B.atom y ⊆ Ainf :=
      B.subset_of_prob_one_on_supp hHB (B.atom_mem y) (hS_eqB.symm ▸ hay_sub) (hBinf_cert y hyB)
    exact Finset.subset_inter hay_A hay_sub
  have hUV : U = V := by
    apply Finset.Subset.antisymm
    · intro x hx; exact hU_to_V x hx (A.mem_atom x)
    · intro y hy; exact hV_to_U y hy (B.mem_atom y)
  have hU_Asat : ∀ x ∈ U, A.atom x ⊆ U := fun x hx => hUV ▸ hU_to_V x hx
  have hU_Bsat : ∀ y ∈ U, B.atom y ⊆ U := fun y hy => hV_to_U y (hUV ▸ hy)
  -- Step 4: U is nonempty.
  have hU_ne : U.Nonempty := by
    by_cases hωS : ω ∈ S
    · exact ⟨ω, Finset.mem_inter.mpr ⟨hωA, hωS⟩⟩
    · by_cases hTA_ne : (A.atom ω ∩ S).Nonempty
      · set TA := A.atom ω ∩ S
        have hTA_mem : TA ∈ A.G := A.inter_mem _ (A.atom_mem ω) S hSA hTA_ne
        have hTA_sub_a : TA ⊆ A.atom ω := Finset.inter_subset_left
        have hTA_sub_S : TA ⊆ S := Finset.inter_subset_right
        have ha_sub_H : A.atom ω ⊆ H := A.atom_subset_of_mem hHA hωH
        have hpTA_pos : 0 < prob (A.p H) TA := A.prob_pos_of_subset_supp hHA hTA_ne hTA_sub_S
        have hp_atom_eq : prob (A.p H) (A.atom ω) = prob (A.p H) TA := by
          rw [A.prob_inter_self hHA (A.atom ω)]
          unfold prob
          symm
          refine Finset.sum_subset (fun z hz =>
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hS_sub (Finset.mem_inter.mp hz).2⟩)
            fun z hz hnot => by
              have hzS : z ∉ S := fun h => hnot (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, h⟩)
              have hle : ¬ 0 < A.p H z := fun hpos =>
                hzS (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).2, hpos⟩)
              exact le_antisymm (not_lt.mp hle) (A.p_nonneg H hHA z)
        have hchain := A.chain_rule (A.atom ω) (A.atom_mem ω) H hHA ha_sub_H TA hTA_sub_a
        have hpTA_one : prob (A.p (A.atom ω)) TA = 1 := by
          rw [hp_atom_eq] at hchain
          nlinarith
        have hcertB : prob (A.p (A.atom ω)) Binf = 1 := hAinf_cert ω hωA
        -- TA ∩ Binf must be nonempty since both have prob 1 under p_{atom ω}
        have h_inter_ne : (TA ∩ Binf).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hunion : prob (A.p (A.atom ω)) (TA ∪ Binf) =
              prob (A.p (A.atom ω)) TA + prob (A.p (A.atom ω)) Binf := by
            unfold prob
            rw [Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr hempty)]
          have hle1 := A.prob_le_one (A.atom_mem ω) (TA ∪ Binf)
          linarith
        obtain ⟨z, hz⟩ := h_inter_ne
        have hzV : z ∈ V := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,
          hTA_sub_S (Finset.mem_inter.mp hz).1⟩
        exact ⟨z, hUV ▸ hzV⟩
      · by_cases hTB_ne : (B.atom ω ∩ S).Nonempty
        · set TB := B.atom ω ∩ S
          have hTB_mem : TB ∈ B.G := B.inter_mem _ (B.atom_mem ω) S hSB hTB_ne
          have hTB_sub_a : TB ⊆ B.atom ω := Finset.inter_subset_left
          have hTB_sub_S : TB ⊆ S := Finset.inter_subset_right
          have ha_sub_H : B.atom ω ⊆ H := B.atom_subset_of_mem hHB hωH
          have hpTB_pos : 0 < prob (B.p H) TB :=
            B.prob_pos_of_subset_supp hHB hTB_ne (hS_eqB.symm ▸ hTB_sub_S)
          have hp_atom_eq : prob (B.p H) (B.atom ω) = prob (B.p H) TB := by
            rw [B.prob_inter_self hHB (B.atom ω)]
            unfold prob
            symm
            refine Finset.sum_subset (fun z hz => by
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hS_sub (Finset.mem_inter.mp hz).2⟩)
              fun z hz hnot => by
                have hzS : z ∉ S := fun h => hnot (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, h⟩)
                have hzSB : z ∉ B.supp H := by rwa [hS_eqB]
                have hle : ¬ 0 < B.p H z := fun hpos =>
                  hzSB (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).2, hpos⟩)
                exact le_antisymm (not_lt.mp hle) (B.p_nonneg H hHB z)
          have hchain := B.chain_rule (B.atom ω) (B.atom_mem ω) H hHB ha_sub_H TB hTB_sub_a
          have hpTB_one : prob (B.p (B.atom ω)) TB = 1 := by
            rw [hp_atom_eq] at hchain
            nlinarith
          have hcertA : prob (B.p (B.atom ω)) Ainf = 1 := hBinf_cert ω hωB
          have h_inter_ne : (TB ∩ Ainf).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hunion : prob (B.p (B.atom ω)) (TB ∪ Ainf) =
                prob (B.p (B.atom ω)) TB + prob (B.p (B.atom ω)) Ainf := by
              unfold prob
              rw [Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr hempty)]
            have hle1 := B.prob_le_one (B.atom_mem ω) (TB ∪ Ainf)
            linarith
          obtain ⟨z, hz⟩ := h_inter_ne
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,
            hTB_sub_S (Finset.mem_inter.mp hz).1⟩⟩
        · -- Impossible case: both A.atom ω and B.atom ω are disjoint from S.
          exfalso
          have hSω_sub : S ∪ {ω} ⊆ H :=
            Finset.union_subset hS_sub (Finset.singleton_subset_iff.mpr hωH)
          have hSω_pA : prob (A.p H) (S ∪ {ω}) = 1 :=
            le_antisymm (A.prob_le_one hHA _)
              ((A.prob_supp hHA).symm.le.trans (A.prob_mono hHA Finset.subset_union_left))
          have hSω_pB : prob (B.p H) (S ∪ {ω}) = 1 :=
            le_antisymm (B.prob_le_one hHB _)
              ((by rw [← hS_eqB]; exact B.prob_supp hHB : prob (B.p H) S = 1).symm.le.trans
                (B.prob_mono hHB Finset.subset_union_left))
          have hSω_A : S ∪ {ω} ∈ A.G := h1A H hHA (S ∪ {ω}) hSω_sub hSω_pA
          have hSω_B : S ∪ {ω} ∈ B.G := h1B H hHB (S ∪ {ω}) hSω_sub hSω_pB
          have hH_eq : H = S ∪ {ω} :=
            Finset.Subset.antisymm (meetAtom_subset_of_mem A B hSω_A hSω_B (by simp)) hSω_sub
          have ha_eq : A.atom ω = {ω} := by
            apply Finset.Subset.antisymm
            · intro z hz
              have hzH : z ∈ S ∪ {ω} := hH_eq ▸ A.atom_subset_of_mem hHA hωH hz
              rcases Finset.mem_union.mp hzH with hzS | hzw
              · exfalso; exact hTA_ne ⟨z, Finset.mem_inter.mpr ⟨hz, hzS⟩⟩
              · exact hzw
            · exact Finset.singleton_subset_iff.mpr (A.mem_atom ω)
          have hb_eq : B.atom ω = {ω} := by
            apply Finset.Subset.antisymm
            · intro z hz
              have hzH : z ∈ S ∪ {ω} := hH_eq ▸ B.atom_subset_of_mem hHB hωH hz
              rcases Finset.mem_union.mp hzH with hzS | hzw
              · exfalso; exact hTB_ne ⟨z, Finset.mem_inter.mpr ⟨hz, hzS⟩⟩
              · exact hzw
            · exact Finset.singleton_subset_iff.mpr (B.mem_atom ω)
          have hsingle_A : {ω} ∈ A.G := ha_eq ▸ A.atom_mem ω
          have hsingle_B : {ω} ∈ B.G := hb_eq ▸ B.atom_mem ω
          have hH_single : H = {ω} :=
            Finset.Subset.antisymm (meetAtom_subset_of_mem A B hsingle_A hsingle_B (by simp))
              (Finset.singleton_subset_iff.mpr hωH)
          obtain ⟨s, hs⟩ := A.supp_nonempty hHA
          have hs_eq : s = ω := Finset.mem_singleton.mp (hH_single ▸ hS_sub hs)
          exact hωS (hs_eq ▸ hs)
  -- Step 5: U ∈ G_A ∩ G_B, apply weighted inclusion-exclusion for both agents.
  have hU_eqA : U = U.biUnion A.atom := by
    apply Finset.Subset.antisymm
    · intro x hx; exact Finset.mem_biUnion.mpr ⟨x, hx, A.mem_atom x⟩
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
      exact hU_Asat x hx hzx
  have hU_eqB : U = U.biUnion B.atom := by
    apply Finset.Subset.antisymm
    · intro y hy; exact Finset.mem_biUnion.mpr ⟨y, hy, B.mem_atom y⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
      exact hU_Bsat y hy hzy
  have hUA : U ∈ A.G := hU_eqA ▸ A.biUnion_atoms_mem hU_ne
  have hUB : U ∈ B.G := hU_eqB ▸ B.biUnion_atoms_mem hU_ne
  have hU_subS : U ⊆ S := Finset.inter_subset_right
  -- Linear functional L_i(F) = p_H(F ∩ E) - q_i * p_H(F)
  let LA : Finset Ω → ℝ := fun F => prob (A.p H) (F ∩ E) - qA * prob (A.p H) F
  let LB : Finset Ω → ℝ := fun F => prob (A.p H) (F ∩ E) - qB * prob (A.p H) F
  have hLA_inc : ∀ F₁ F₂ : Finset Ω, LA (F₁ ∪ F₂) = LA F₁ + LA F₂ - LA (F₁ ∩ F₂) := by
    intro F₁ F₂
    simp only [LA, prob]
    have h1 := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := A.p H)
    have h2 := Finset.sum_union_inter (s₁ := F₁ ∩ E) (s₂ := F₂ ∩ E) (f := A.p H)
    have hu : (F₁ ∪ F₂) ∩ E = (F₁ ∩ E) ∪ (F₂ ∩ E) := Finset.union_inter_distrib_right F₁ F₂ E
    have hi : (F₁ ∩ F₂) ∩ E = (F₁ ∩ E) ∩ (F₂ ∩ E) := by ext z; simp [and_left_comm, and_comm]
    rw [hu, hi]
    have h2' : ∑ x ∈ F₁ ∩ E ∪ F₂ ∩ E, A.p H x =
        ∑ x ∈ F₁ ∩ E, A.p H x + ∑ x ∈ F₂ ∩ E, A.p H x - ∑ x ∈ F₁ ∩ E ∩ (F₂ ∩ E), A.p H x := by linarith
    have h1' : ∑ x ∈ F₁ ∪ F₂, A.p H x =
        ∑ x ∈ F₁, A.p H x + ∑ x ∈ F₂, A.p H x - ∑ x ∈ F₁ ∩ F₂, A.p H x := by linarith
    rw [h2', h1']; ring
  have hLB_inc : ∀ F₁ F₂ : Finset Ω, LB (F₁ ∪ F₂) = LB F₁ + LB F₂ - LB (F₁ ∩ F₂) := by
    intro F₁ F₂
    simp only [LB, prob]
    have h1 := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := A.p H)
    have h2 := Finset.sum_union_inter (s₁ := F₁ ∩ E) (s₂ := F₂ ∩ E) (f := A.p H)
    have hu : (F₁ ∪ F₂) ∩ E = (F₁ ∩ E) ∪ (F₂ ∩ E) := Finset.union_inter_distrib_right F₁ F₂ E
    have hi : (F₁ ∩ F₂) ∩ E = (F₁ ∩ E) ∩ (F₂ ∩ E) := by ext z; simp [and_left_comm, and_comm]
    rw [hu, hi]
    have h2' : ∑ x ∈ F₁ ∩ E ∪ F₂ ∩ E, A.p H x =
        ∑ x ∈ F₁ ∩ E, A.p H x + ∑ x ∈ F₂ ∩ E, A.p H x - ∑ x ∈ F₁ ∩ E ∩ (F₂ ∩ E), A.p H x := by linarith
    have h1' : ∑ x ∈ F₁ ∪ F₂, A.p H x =
        ∑ x ∈ F₁, A.p H x + ∑ x ∈ F₂, A.p H x - ∑ x ∈ F₁ ∩ F₂, A.p H x := by linarith
    rw [h2', h1']; ring
  have hLA_atoms : ∀ x ∈ U, LA (A.atom x) = 0 := by
    intro x hx
    have hx0 : x ∈ A_seq A B E qA qB 0 := hAinf_sub0 (Finset.mem_inter.mp hx).1
    have hqx : prob (A.p (A.atom x)) E = qA := (Finset.mem_filter.mp hx0).2
    have hsub : A.atom x ⊆ H := (hU_Asat x hx).trans (hU_subS.trans hS_sub)
    have hchain := A.chain_rule (A.atom x) (A.atom_mem x) H hHA hsub
      (A.atom x ∩ E) Finset.inter_subset_left
    have hpe : prob (A.p (A.atom x)) (A.atom x ∩ E) = qA := by
      rw [Finset.inter_comm, ← A.prob_inter_self (A.atom_mem x) E, hqx]
    rw [hpe] at hchain
    simp only [LA]; linarith
  have hLB_atoms : ∀ y ∈ U, LB (B.atom y) = 0 := by
    intro y hy
    have hy0 : y ∈ B_seq A B E qA qB 0 := hBinf_sub0 (hUV ▸ hy |> fun h => (Finset.mem_inter.mp h).1)
    have hqy : prob (B.p (B.atom y)) E = qB := (Finset.mem_filter.mp hy0).2
    have hsub : B.atom y ⊆ H := (hU_Bsat y hy).trans (hU_subS.trans hS_sub)
    have hchain := B.chain_rule (B.atom y) (B.atom_mem y) H hHB hsub
      (B.atom y ∩ E) Finset.inter_subset_left
    have hpe : prob (B.p (B.atom y)) (B.atom y ∩ E) = qB := by
      rw [Finset.inter_comm, ← B.prob_inter_self (B.atom_mem y) E, hqy]
    rw [hpe, ← hprob_eq] at hchain
    simp only [LB]; linarith
  have hLA_U : LA U = 0 :=
    A.modular_vanishes_of_atoms LA (by simp [LA, prob]) hLA_inc
      (U.image A.atom).card U hUA le_rfl hLA_atoms
  have hLB_U : LB U = 0 :=
    B.modular_vanishes_of_atoms LB (by simp [LB, prob]) hLB_inc
      (U.image B.atom).card U hUB le_rfl hLB_atoms
  have hpU_pos : 0 < prob (A.p H) U := A.prob_pos_of_subset_supp hHA hU_ne hU_subS
  simp only [LA, LB] at hLA_U hLB_U
  have heq : qA * prob (A.p H) U = qB * prob (A.p H) U := by linarith
  exact mul_right_cancel₀ hpU_pos.ne' heq

/-!
## Non-Vacuity Example

A concrete 2-state pair `(exA, exB)` on `Fin 2` satisfying:
- all CPS axioms, `1`-closedness, and local consistency at every state;
- **neither** agent satisfies certainty reflection (Definition 4);
- state `0` is in `C^∞` for `E = {0, 1}`, `qA = 1`, `qB = 1`, so all hypotheses of
  `agreement_without_certainty_reflection` are jointly satisfiable strictly outside the scope
  of the source's Theorem 1.
-/

private def exGA : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
private def exGB : Finset (Finset (Fin 2)) := {{1}, {0, 1}}

private def expA (H : Finset (Fin 2)) (z : Fin 2) : ℝ :=
  if H = {0} then (if z = 0 then 1 else 0) else 1 / 2

private def expB (H : Finset (Fin 2)) (z : Fin 2) : ℝ :=
  if H = {1} then (if z = 1 then 1 else 0) else 1 / 2

private def exA : CPS (Fin 2) where
  G := exGA
  nonempty_mem := by
    intro H hH
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> decide
  union_mem := by
    intro H₁ h₁ H₂ h₂
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ ⊢
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
  inter_mem := by
    intro H₁ h₁ H₂ h₂ _
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ ⊢
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
  cover := by
    intro x
    exact ⟨{0, 1}, by simp [exGA], by fin_cases x <;> decide⟩
  p := expA
  p_nonneg := by
    intro H hH z
    simp only [expA]
    split_ifs <;> norm_num
  p_sum_one := by
    intro H hH
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> simp [expA]
  concentration := by
    intro H hH
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> simp [prob, expA]
  chain_rule := by
    intro H₁ h₁ H₂ h₂ hsub E hE
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · simp [prob, expA]
    · have : E = ∅ ∨ E = {0} := by
        by_cases h0 : (0 : Fin 2) ∈ E
        · right; apply Finset.Subset.antisymm hE (Finset.singleton_subset_iff.mpr h0)
        · left; apply Finset.eq_empty_of_forall_notMem; intro z hz
          have := Finset.mem_singleton.mp (hE hz); exact h0 (this ▸ hz)
      rcases this with rfl | rfl
      · simp [prob, expA]
      · simp only [prob, expA, Finset.sum_singleton, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
          ↓reduceIte, mul_one]
    · exfalso; have := hsub (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))); simp at this
    · have h : prob (expA {0, 1}) {0, 1} = 1 := by simp [prob, expA]
      rw [h, one_mul]

private def exB : CPS (Fin 2) where
  G := exGB
  nonempty_mem := by
    intro H hH
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> decide
  union_mem := by
    intro H₁ h₁ H₂ h₂
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ ⊢
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
  inter_mem := by
    intro H₁ h₁ H₂ h₂ _
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ ⊢
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
  cover := by
    intro x
    exact ⟨{0, 1}, by simp [exGB], by fin_cases x <;> decide⟩
  p := expB
  p_nonneg := by
    intro H hH z
    simp only [expB]
    split_ifs <;> norm_num
  p_sum_one := by
    intro H hH
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> simp [expB]
  concentration := by
    intro H hH
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> simp [prob, expB]
  chain_rule := by
    intro H₁ h₁ H₂ h₂ hsub E hE
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · simp [prob, expB]
    · have : E = ∅ ∨ E = {1} := by
        by_cases h1 : (1 : Fin 2) ∈ E
        · right; apply Finset.Subset.antisymm hE (Finset.singleton_subset_iff.mpr h1)
        · left; apply Finset.eq_empty_of_forall_notMem; intro z hz
          have := Finset.mem_singleton.mp (hE hz); exact h1 (this ▸ hz)
      rcases this with rfl | rfl
      · simp [prob, expB]
      · simp only [prob, expB, Finset.sum_singleton, show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
          ↓reduceIte, mul_one]
    · exfalso; have := hsub (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))); simp at this
    · have h : prob (expB {0, 1}) {0, 1} = 1 := by simp [prob, expB]
      rw [h, one_mul]

/-- Both `exA` and `exB` are `1`-closed, locally consistent at `0`, and `exA` fails
    certainty reflection. -/
theorem nonvacuity_example :
    exA.OneClosed ∧ exB.OneClosed ∧
    ¬ exA.CertaintyReflection ∧
    LocallyConsistent exA exB 0 ∧
    (0 : Fin 2) ∈ C_inf exA exB {0, 1} 1 1 := by
  have h1A : exA.OneClosed := by
    intro H hH F hF hp
    change H ∈ exGA at hH
    change F ∈ exGA
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at hH ⊢
    rcases hH with rfl | rfl
    · left
      by_cases h0 : (0 : Fin 2) ∈ F
      · exact Finset.Subset.antisymm hF (Finset.singleton_subset_iff.mpr h0)
      · exfalso
        have : F = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
          h0 ((Finset.mem_singleton.mp (hF hz)) ▸ hz)
        simp [this, prob] at hp
    · right
      apply Finset.Subset.antisymm hF
      intro z _
      by_contra hzF
      have hsub : F ⊆ {z}ᶜ := fun w hw => by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro h; exact hzF (h ▸ hw)
      have hle := exA.prob_mono (show ({0, 1} : Finset (Fin 2)) ∈ exA.G from by change _ ∈ exGA; simp [exGA]) hsub
      have hhalf : prob (exA.p {0, 1}) ({z}ᶜ) = 1 / 2 := by
        fin_cases z <;> simp [prob, exA, expA, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide] <;> decide
      linarith
  have h1B : exB.OneClosed := by
    intro H hH F hF hp
    change H ∈ exGB at hH
    change F ∈ exGB
    simp only [exGB, Finset.mem_insert, Finset.mem_singleton] at hH ⊢
    rcases hH with rfl | rfl
    · left
      by_cases h1 : (1 : Fin 2) ∈ F
      · exact Finset.Subset.antisymm hF (Finset.singleton_subset_iff.mpr h1)
      · exfalso
        have : F = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
          h1 ((Finset.mem_singleton.mp (hF hz)) ▸ hz)
        simp [this, prob] at hp
    · right
      apply Finset.Subset.antisymm hF
      intro z _
      by_contra hzF
      have hsub : F ⊆ {z}ᶜ := fun w hw => by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro h; exact hzF (h ▸ hw)
      have hle := exB.prob_mono (show ({0, 1} : Finset (Fin 2)) ∈ exB.G from by change _ ∈ exGB; simp [exGB]) hsub
      have hhalf : prob (exB.p {0, 1}) ({z}ᶜ) = 1 / 2 := by
        fin_cases z <;> simp [prob, exB, expB] <;> decide
      linarith
  have hmemA0 : ({0} : Finset (Fin 2)) ∈ exA.G := by change _ ∈ exGA; simp [exGA]
  have hmemA01 : ({0, 1} : Finset (Fin 2)) ∈ exA.G := by change _ ∈ exGA; simp [exGA]
  have hmemB01 : ({0, 1} : Finset (Fin 2)) ∈ exB.G := by change _ ∈ exGB; simp [exGB]
  have haA0 : exA.atom 0 = {0} :=
    Finset.Subset.antisymm (exA.atom_subset_of_mem hmemA0 (by decide))
      (Finset.singleton_subset_iff.mpr (exA.mem_atom 0))
  have haA1 : exA.atom 1 = {0, 1} := by
    apply Finset.Subset.antisymm (exA.atom_subset_of_mem hmemA01 (by decide))
    have hmem : exA.atom 1 ∈ exGA := exA.atom_mem 1
    simp only [exGA, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exfalso; have := exA.mem_atom 1; rw [h] at this; simp at this
    · rw [h]
  have hnoCR : ¬ exA.CertaintyReflection := by
    intro hCR
    have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    have hp1 : prob (exA.p (exA.atom 1)) {0} = 1 / 2 := by
      rw [haA1]; simp [prob, exA, expA, hne]
    have h := hCR {0} (1 / 2) 1 hp1
    have hset : Finset.univ.filter (fun y : Fin 2 => prob (exA.p (exA.atom y)) {0} = 1 / 2) = {1} := by
      ext y; fin_cases y
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change prob (exA.p (exA.atom 0)) {0} = 1 / 2 ↔ (0 : Fin 2) = 1
        rw [haA0]; simp [prob, exA, expA]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change prob (exA.p (exA.atom 1)) {0} = 1 / 2 ↔ (1 : Fin 2) = 1
        exact ⟨fun _ => rfl, fun _ => hp1⟩
    rw [hset, haA1] at h
    simp [prob, exA, expA, hne] at h
  have hmeet : meetAtom exA exB 0 = {0, 1} := by
    apply Finset.Subset.antisymm
      (meetAtom_subset_of_mem exA exB hmemA01 hmemB01 (by decide))
    have hA : meetAtom exA exB 0 ∈ exGA := meetAtom_mem_A exA exB 0
    have hB : meetAtom exA exB 0 ∈ exGB := meetAtom_mem_B exA exB 0
    simp only [exGA, exGB, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with h | h
    · rcases hB with h' | h'
      · rw [h] at h'; exact absurd h' (by decide)
      · rw [h] at h'; exact absurd h' (by decide)
    · rw [h]
  have hLC : LocallyConsistent exA exB 0 := by
    unfold LocallyConsistent; rw [hmeet]; ext z
    simp [exA, exB, expA, expB, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
          show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide]
  have hC : (0 : Fin 2) ∈ C_inf exA exB {0, 1} 1 1 := by
    have huniv_eq : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have hseq : ∀ n, A_seq exA exB {0, 1} 1 1 n = Finset.univ ∧
                     B_seq exA exB {0, 1} 1 1 n = Finset.univ := by
      intro n
      induction n with
      | zero =>
        constructor
        · ext x
          simp only [A_seq, AB_seq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, huniv_eq]
          exact exA.p_sum_one _ (exA.atom_mem x)
        · ext x
          simp only [B_seq, AB_seq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, huniv_eq]
          exact exB.p_sum_one _ (exB.atom_mem x)
      | succ n ih =>
        constructor
        · simp only [A_seq, AB_seq, show (AB_seq exA exB {0, 1} 1 1 n).1 = Finset.univ from ih.1,
            show (AB_seq exA exB {0, 1} 1 1 n).2 = Finset.univ from ih.2]
          ext x
          simp only [Finset.mem_inter, Finset.mem_univ, true_and, CPS.mem_cert, iff_true]
          change ∑ z : Fin 2, exA.p (exA.atom x) z = 1
          exact exA.p_sum_one _ (exA.atom_mem x)
        · simp only [B_seq, AB_seq, show (AB_seq exA exB {0, 1} 1 1 n).1 = Finset.univ from ih.1,
            show (AB_seq exA exB {0, 1} 1 1 n).2 = Finset.univ from ih.2]
          ext x
          simp only [Finset.mem_inter, Finset.mem_univ, true_and, CPS.mem_cert, iff_true]
          change ∑ z : Fin 2, exB.p (exB.atom x) z = 1
          exact exB.p_sum_one _ (exB.atom_mem x)
    exact ⟨fun n => by rw [(hseq n).1]; simp, fun n => by rw [(hseq n).2]; simp⟩
  exact ⟨h1A, h1B, hnoCR, hLC, hC⟩

end YangBrandenburger2026

-- Axiom audit:
#print axioms YangBrandenburger2026.agreement_without_certainty_reflection
#print axioms YangBrandenburger2026.nonvacuity_example
