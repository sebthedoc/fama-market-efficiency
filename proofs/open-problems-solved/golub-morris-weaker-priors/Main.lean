/-
Formalization of our proof for Golub and Morris,
"Expectations, Networks, and Conventions", arXiv:2009.13802v1,
Section 8.3.1, pp. 36–37 (with context on pp. 9, 19–21, 34–37, 49–55).

This proves the exact ε / δ bound under the generalized definition of δ
(the minimum nonzero value of η_1(t_1 | θ), and as a corollary also the
minimum nonzero value over all agents i), with γ_min := min_{γ_ij > 0} γ_ij
in the prefactor (just as in eq. (17) of Proposition 5) and B̂ irreducible.
Consequently:
- The conjecture sentence on p. 37 holds (in fact with exponent κ = 1).
- The necessity sentence on p. 37 is FALSE under this reading: a bound
  depending on ε and generalized δ solely through ε / δ does exist.

Proof structure: uses the self-contained cut-flow perturbation lemma (Lemma P)
applied directly to x(s) = p(s) / p̂(s): no passage times, no Cho and Meyer,
no assumed external theorems.
-/

import Mathlib

open scoped BigOperators

namespace GolubMorrisWeakerPriors

/-- Disjoint union of all agents' signal sets: `S = ⊔_{i ∈ N} T i`. -/
abbrev Sig {N : Type*} (T : N → Type*) := Σ i : N, T i

/-- Reachability along a nonempty directed path of strictly positive entries. -/
def Reachable {α : Type*} (P : α → α → ℝ) : α → α → Prop :=
  Relation.TransGen (fun u v => 0 < P u v)

/-- A matrix `P` on `α` is irreducible if every state can reach every other state
along a nonempty directed path of strictly positive entries. -/
def IsIrreducible {α : Type*} (P : α → α → ℝ) : Prop :=
  ∀ u v : α, Reachable P u v

/-- Row-stochastic matrix with nonnegative entries whose rows sum to 1. -/
def IsRowStoch {α : Type*} [Fintype α] (P : α → α → ℝ) : Prop :=
  (∀ u v, 0 ≤ P u v) ∧ (∀ u, ∑ v, P u v = 1)

/-- Probability vector `p : α → ℝ` (nonnegative, sums to 1). -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1)

/-- `p` is a stationary distribution of `P`: probability vector with `p P = p`. -/
def IsStationary {α : Type*} [Fintype α] (P : α → α → ℝ) (p : α → ℝ) : Prop :=
  IsProbVec p ∧ ∀ v, ∑ u, p u * P u v = p v

/-- Network `Γ : N → N → ℝ`: row-stochastic with zero diagonal (Section 2.2, p. 9; Section 3.1.1, p. 12). -/
structure IsNetwork {N : Type*} [Fintype N] (Γ : N → N → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Γ i j
  row_sum : ∀ i, ∑ j, Γ i j = 1
  diag_zero : ∀ i, Γ i i = 0

/-- Full-support priors `ρ : N → Θ → ℝ` over the state space `Θ` (Section 8.1, p. 34). -/
structure IsFullSupportPriors {N Θ : Type*} [Fintype Θ] (ρ : N → Θ → ℝ) : Prop where
  pos : ∀ i θ, 0 < ρ i θ
  sum_one : ∀ i, ∑ θ, ρ i θ = 1

/-- Conditional signal distributions `η i : Θ → T i → ℝ` (Section 8.1, p. 34). -/
structure IsSignalStructure {N Θ : Type*} {T : N → Type*} [∀ i, Fintype (T i)]
    (η : (i : N) → Θ → T i → ℝ) : Prop where
  nonneg : ∀ i θ t, 0 ≤ η i θ t
  sum_one : ∀ i θ, ∑ t, η i θ t = 1

/-- Prior marginal probability of signal `t` for agent `i`: `μ_i(t) = ∑_θ η_i(t | θ) ρ_i(θ)`. -/
noncomputable def sigMarginal {N Θ : Type*} {T : N → Type*} [Fintype Θ]
    (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ) (i : N) (t : T i) : ℝ :=
  ∑ θ, η i θ t * ρ i θ

/-- Interim belief over states by Bayes' rule: `π_i(θ | t) = η_i(t | θ) ρ_i(θ) / μ_i(t)`. -/
noncomputable def piTheta {N Θ : Type*} {T : N → Type*} [Fintype Θ]
    (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ) (i : N) (t : T i) (θ : Θ) : ℝ :=
  η i θ t * ρ i θ / sigMarginal ρ η i t

/-- Interim belief over agent `j`'s signal `tj` given agent `i`'s signal `t`:
`π_i(tj | t) = ∑_θ η_j(tj | θ) π_i(θ | t)` (Section 8.1, p. 34; Appendix B.1, p. 53). -/
noncomputable def piSig {N Θ : Type*} {T : N → Type*} [Fintype Θ]
    (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ)
    (i : N) (t : T i) (j : N) (tj : T j) : ℝ :=
  ∑ θ, η j θ tj * piTheta ρ η i t θ

/-- The interaction structure matrix `B = B_{π, Γ}` on `S = ⊔_i T_i` (eq. (9), p. 19):
`B(t_i, t_j) = γ_{ij} π_i(t_j | t_i)`. -/
noncomputable def Bmat {N Θ : Type*} {T : N → Type*} [Fintype Θ]
    (Γ : N → N → ℝ) (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ) :
    Sig T → Sig T → ℝ :=
  fun ⟨i, t⟩ ⟨j, tj⟩ => Γ i j * piSig ρ η i t j tj

/-- Prior expectation `E^{ρ_i}[y] = ∑_θ ρ_i(θ) y(θ)`. -/
noncomputable def priorExp {N Θ : Type*} [Fintype Θ]
    (ρ : N → Θ → ℝ) (i : N) (y : Θ → ℝ) : ℝ :=
  ∑ θ, ρ i θ * y θ

/-- Interim expectation `E_i[y | t] = ∑_θ π_i(θ | t) y(θ)`. -/
noncomputable def interimExp {N Θ : Type*} {T : N → Type*} [Fintype Θ]
    (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ) (y : Θ → ℝ) (s : Sig T) : ℝ :=
  ∑ θ, piTheta ρ η s.1 s.2 θ * y θ

/-- Consensus expectation `c(y; B_π, F_π) = ∑_{s ∈ S} p(s) E_i[y | s]` (eq. (13), p. 21). -/
noncomputable def consensusExp {N Θ : Type*} {T : N → Type*} [Fintype N] [Fintype Θ]
    [∀ i, Fintype (T i)]
    (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ)
    (p : Sig T → ℝ) (y : Θ → ℝ) : ℝ :=
  ∑ s : Sig T, p s * interimExp ρ η y s

/-- Definition 4 (p. 35): `η_i` is at most `ε`-noisy, with a bijection `θ ↦ sigOf θ`
(comment: the paper's Lemma 4 on p. 53 also uses that every signal `t_i ∈ T_i` is
`sigOf θ` for some `θ`, i.e. `sigOf` is bijective). -/
structure IsEpsNoisy {Θ Ti : Type*} (ηi : Θ → Ti → ℝ) (ε : ℝ) where
  sigOf : Θ ≃ Ti
  high : ∀ θ, 1 - ε ≤ ηi θ (sigOf θ)
  low : ∀ θ θ', θ' ≠ θ → ηi θ' (sigOf θ) ≤ ε

/-- Artificial rounded signal structure `η̂` (Section 8.3, p. 36):
keeps `η i1` unchanged, and for every `i ≠ i1` sets `η̂ i θ t = 1` iff `t = sigOf i θ`. -/
noncomputable def etaHat {N Θ : Type*} {T : N → Type*} [DecidableEq N] [∀ i, DecidableEq (T i)]
    (i1 : N) (η : (i : N) → Θ → T i → ℝ) (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i) :
    (i : N) → Θ → T i → ℝ :=
  fun i θ t =>
    if h : i = i1 then η i θ t
    else if t = sigOf i h θ then 1 else 0

/-! ### Helper lemmas -/

/-- Any irreducible matrix on a finite set with a nonempty proper subset `U` has a positive
edge leaving `U`. -/
lemma exists_edge_out {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → α → ℝ} (hIrr : IsIrreducible P) {U : Finset α}
    (hU_ne : U.Nonempty) (hUc_ne : Uᶜ.Nonempty) :
    ∃ u ∈ U, ∃ v ∈ Uᶜ, 0 < P u v := by
  rcases hU_ne with ⟨a, ha⟩
  rcases hUc_ne with ⟨b, hb⟩
  have hreach : Relation.TransGen (fun u v => 0 < P u v) a b := hIrr a b
  have haux : ∀ {x y : α}, Relation.TransGen (fun u v => 0 < P u v) x y →
      x ∈ U → y ∉ U → ∃ u ∈ U, ∃ v ∈ Uᶜ, 0 < P u v := by
    intro x y hxy
    refine Relation.TransGen.head_induction_on hxy ?_ ?_
    · intro x hstep hx hy
      exact ⟨x, hx, y, Finset.mem_compl.mpr hy, hstep⟩
    · intro x m hstep _ ih hx hy
      by_cases hm : m ∈ U
      · exact ih hm hy
      · exact ⟨x, hx, m, Finset.mem_compl.mpr hm, hstep⟩
  exact haux hreach ha (Finset.mem_compl.mp hb)

/-- Gap lemma for a finite real-valued function: if `x a - x b > (card α - 1) * d` with `d ≥ 0`,
then there exist `u, v` with `x u - x v > d` and no value of `x` strictly between `x v` and `x u`. -/
lemma exists_large_gap {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℝ) (d : ℝ) (hd : 0 ≤ d) {a b : α}
    (hgap : ((Fintype.card α : ℝ) - 1) * d < x a - x b) :
    ∃ u v : α, x v < x u ∧ d < x u - x v ∧ ∀ s : α, x s ≤ x v ∨ x u ≤ x s := by
  classical
  -- Consider the finite set of values of `x` in the closed interval `[x b, x a]`.
  let vals : Finset ℝ := (Finset.univ.image x).filter (fun t => x b ≤ t ∧ t ≤ x a)
  have hvals_card : vals.card ≤ Fintype.card α := by
    calc vals.card ≤ (Finset.univ.image x).card := Finset.card_filter_le _ _
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card α := Finset.card_univ
  -- Sort `vals` in strictly increasing order.
  let L : List ℝ := vals.sort (· ≤ ·)
  have hlen : L.length = vals.card := Finset.length_sort (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup vals (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
      lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp (Finset.pairwise_sort vals (· ≤ ·)) i j hi hj hij)
        (fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
          simp only [Fin.mk.injEq] at this
          omega))
  -- Helper: on any strictly increasing list `L`, if `L.getLast - L.head > (L.length - 1) * d`,
  -- then some adjacent pair differs by more than `d`.
  have hlist : ∀ l : List ℝ, l.Pairwise (· < ·) →
      ∀ (hl : l ≠ []),
      ((l.length : ℝ) - 1) * d < l.getLast hl - l.head hl →
      ∃ i : ℕ, ∃ (hi : i + 1 < l.length),
        l[i] < l[i + 1] ∧ d < l[i + 1] - l[i] := by
    intro l
    induction l with
    | nil => intro _ hne; exact absurd rfl hne
    | cons r t ih =>
      intro hpw _ hbig
      cases t with
      | nil =>
        simp at hbig
      | cons s t' =>
        have hrs : r < s := (List.pairwise_cons.mp hpw).1 s (by simp)
        have hpw_t : (s :: t').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        by_cases hrsd : d < s - r
        · exact ⟨0, by simp, hrs, hrsd⟩
        · have hle : s - r ≤ d := not_lt.mp hrsd
          have hbig_t : (((s :: t').length : ℝ) - 1) * d <
              (s :: t').getLast (by simp) - (s :: t').head (by simp) := by
            have hlast : (r :: s :: t').getLast (by simp) = (s :: t').getLast (by simp) := by
              simp
            have hhead : (r :: s :: t').head (by simp) = r := rfl
            have hhead_t : (s :: t').head (by simp) = s := rfl
            have hlen_eq : ((r :: s :: t').length : ℝ) = ((s :: t').length : ℝ) + 1 := by
              simp
            rw [hlast, hhead, hlen_eq] at hbig
            rw [hhead_t]
            linarith
          rcases ih hpw_t (by simp) hbig_t with ⟨i, hi, hlt_i, hd_i⟩
          exact ⟨i + 1, by simpa using hi, by simpa using hlt_i, by simpa using hd_i⟩
  have hba : x b ≤ x a := by
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
    nlinarith
  have hmem_a : x a ∈ vals := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ a),
    hba, le_rfl⟩
  have hmem_b : x b ∈ vals := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ b),
    le_rfl, hba⟩
  have hL_ne : L ≠ [] := by
    intro h
    have : x a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmem_a
    simp [h] at this
  have hhead_eq : L.head hL_ne = x b := by
    have hmem : L.head hL_ne ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.head_mem hL_ne)
    have h1 : x b ≤ L.head hL_ne := (Finset.mem_filter.mp hmem).2.1
    have h2 : L.head hL_ne ≤ x b := by
      have hbm : x b ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmem_b
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hbm
      rw [← hj_eq, List.head_eq_getElem hL_ne]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) 0 j (List.length_pos_of_ne_nil hL_ne) hj hpos)
    linarith
  have hlast_eq : L.getLast hL_ne = x a := by
    have hmem : L.getLast hL_ne ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hL_ne)
    have h1 : L.getLast hL_ne ≤ x a := (Finset.mem_filter.mp hmem).2.2
    have h2 : x a ≤ L.getLast hL_ne := by
      have ham : x a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmem_a
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ham
      rw [← hj_eq, List.getLast_eq_getElem hL_ne]
      rcases eq_or_lt_of_le (show j ≤ L.length - 1 by omega) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) j (L.length - 1) hj (by omega) hlt)
    linarith
  have hL_big : ((L.length : ℝ) - 1) * d < L.getLast hL_ne - L.head hL_ne := by
    rw [hlast_eq, hhead_eq]
    have hle_card : (L.length : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast (hlen.symm ▸ hvals_card)
    nlinarith
  rcases hlist L hsorted hL_ne hL_big with ⟨i, hi, hlt_i, hd_i⟩
  have hv_mem : L[i] ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := L) (by omega))
  have hu_mem : L[i + 1] ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv_mem).1
  obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu_mem).1
  refine ⟨u, v, by linarith, by linarith, ?_⟩
  intro s
  rw [hv_eq, hu_eq]
  by_contra hnot
  push Not at hnot
  have h1 : L[i] < x s := hnot.1
  have h2 : x s < L[i + 1] := hnot.2
  have hs_in_vals : x s ∈ vals := by
    have hv_lo : x b ≤ L[i] := (Finset.mem_filter.mp hv_mem).2.1
    have hu_hi : L[i + 1] ≤ x a := (Finset.mem_filter.mp hu_mem).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ s),
      by linarith, by linarith⟩
  have hs_in_L : x s ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hs_in_vals
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hs_in_L
  have hidx_lt : i < j := by
    by_contra hle
    have hji : j ≤ i := not_lt.mp hle
    have : L[j] ≤ L[i] := by
      rcases eq_or_lt_of_le hji with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) j i hj (by omega) hlt)
    linarith
  have hidx_gt : i + 1 < j := by
    have : i + 1 ≠ j := by
      intro heq
      subst heq
      linarith
    omega
  have : L[i + 1] < L[j] := (List.pairwise_iff_getElem.mp hsorted) (i + 1) j hi hj hidx_gt
  linarith

/-- **Lemma P (Self-contained cut-flow perturbation bound).**
Let `P` be an irreducible row-stochastic matrix on a finite type `α` with strictly positive
stationary distribution `q`, and let `α₀ > 0` satisfy `q u * P u v ≥ α₀` whenever `P u v > 0`.
If `p` is a probability vector with `p = p (P + E)` and every row sum of `|E|` is at most `e`,
then for every `s`, `|p s / q s - 1| ≤ (card α - 1) * e / α₀`. -/
theorem lemma_P {α : Type*} [Fintype α] [DecidableEq α]
    (P E : α → α → ℝ) (q p : α → ℝ) (α₀ e : ℝ)
    (hP_nn : ∀ u v, 0 ≤ P u v)
    (hP_row : ∀ u, ∑ v, P u v = 1)
    (hP_irr : IsIrreducible P)
    (hq_pos : ∀ s, 0 < q s)
    (hq_stat : IsStationary P q)
    (hα₀_pos : 0 < α₀)
    (hα₀ : ∀ u v, 0 < P u v → α₀ ≤ q u * P u v)
    (hp_prob : IsProbVec p)
    (hpeq : ∀ v, ∑ u, p u * (P u v + E u v) = p v)
    (he_nn : 0 ≤ e)
    (he : ∀ u, ∑ v, |E u v| ≤ e) :
    ∀ s : α, |p s / q s - 1| ≤ ((Fintype.card α : ℝ) - 1) * e / α₀ := by
  let x : α → ℝ := fun s => p s / q s
  let f : α → α → ℝ := fun u v => q u * P u v
  -- Step 1: For any nonempty proper subset U, Φ(U) * (x u - x v) ≤ e when U is above the gap.
  have hcut : ∀ (u v : α), x v < x u → (∀ s, x s ≤ x v ∨ x u ≤ x s) →
      x u - x v ≤ e / α₀ := by
    intro u v hvu hsplit
    let U : Finset α := Finset.univ.filter (fun s => x u ≤ x s)
    have hu_mem : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩
    have hv_mem : v ∈ Uᶜ := by
      rw [Finset.mem_compl, Finset.mem_filter]
      intro h; linarith [h.2]
    have hU_ne : U.Nonempty := ⟨u, hu_mem⟩
    have hUc_ne : Uᶜ.Nonempty := ⟨v, hv_mem⟩
    -- Cut flow identity for q
    have hflow_eq : ∑ s ∈ U, ∑ w ∈ Uᶜ, f s w = ∑ w ∈ Uᶜ, ∑ s ∈ U, f w s := by
      have h1 : ∑ s ∈ U, q s = ∑ s ∈ U, ∑ w ∈ U, f s w + ∑ s ∈ U, ∑ w ∈ Uᶜ, f s w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro s _
        have hrow : ∑ w : α, f s w = q s := by
          calc ∑ w : α, q s * P s w = q s * ∑ w : α, P s w := by rw [← Finset.mul_sum]
            _ = q s := by rw [hP_row s, mul_one]
        rw [← hrow, ← Finset.sum_add_sum_compl U (fun w => f s w)]
      have h2 : ∑ s ∈ U, q s = ∑ w ∈ U, ∑ s ∈ U, f w s + ∑ w ∈ Uᶜ, ∑ s ∈ U, f w s := by
        have hcol : ∑ s ∈ U, q s = ∑ s ∈ U, ∑ w : α, f w s := by
          refine Finset.sum_congr rfl ?_
          intro s _; exact (hq_stat.2 s).symm
        rw [hcol]
        calc ∑ s ∈ U, ∑ w : α, f w s
            = ∑ s ∈ U, (∑ w ∈ U, f w s + ∑ w ∈ Uᶜ, f w s) := by
              refine Finset.sum_congr rfl ?_; intro s _
              exact (Finset.sum_add_sum_compl U (fun w => f w s)).symm
          _ = ∑ s ∈ U, ∑ w ∈ U, f w s + ∑ s ∈ U, ∑ w ∈ Uᶜ, f w s := Finset.sum_add_distrib
          _ = ∑ w ∈ U, ∑ s ∈ U, f w s + ∑ w ∈ Uᶜ, ∑ s ∈ U, f w s := by
              rw [Finset.sum_comm (s := U) (t := U), Finset.sum_comm (s := U) (t := Uᶜ)]
      linarith
    -- Cut flow lower bound Φ(U) ≥ α₀
    have hflow_ge : α₀ ≤ ∑ s ∈ U, ∑ w ∈ Uᶜ, f s w := by
      rcases exists_edge_out hP_irr hU_ne hUc_ne with ⟨s₀, hs₀, w₀, hw₀, hpos⟩
      have hf_nn : ∀ s w, 0 ≤ f s w := fun s w => mul_nonneg (le_of_lt (hq_pos s)) (hP_nn s w)
      calc α₀ ≤ f s₀ w₀ := hα₀ s₀ w₀ hpos
        _ ≤ ∑ w ∈ Uᶜ, f s₀ w := Finset.single_le_sum (fun w _ => hf_nn s₀ w) hw₀
        _ ≤ ∑ s ∈ U, ∑ w ∈ Uᶜ, f s w :=
          Finset.single_le_sum (fun s _ => Finset.sum_nonneg (fun w _ => hf_nn s w)) hs₀
    -- Sum of (p E) over U is at most e
    have hE_sum : ∑ s ∈ U, ∑ w : α, p w * E w s ≤ e := by
      calc ∑ s ∈ U, ∑ w : α, p w * E w s
          = ∑ w : α, p w * ∑ s ∈ U, E w s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_; intro w _
            rw [Finset.mul_sum]
        _ ≤ ∑ w : α, p w * ∑ s ∈ U, |E w s| := by
            refine Finset.sum_le_sum ?_; intro w _
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun s _ => le_abs_self (E w s))) (hp_prob.1 w)
        _ ≤ ∑ w : α, p w * ∑ s : α, |E w s| := by
            refine Finset.sum_le_sum ?_; intro w _
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg (fun s => abs_nonneg (E w s))) (hp_prob.1 w)
        _ ≤ ∑ w : α, p w * e := by
            refine Finset.sum_le_sum ?_; intro w _
            exact mul_le_mul_of_nonneg_left (he w) (hp_prob.1 w)
        _ = e := by rw [← Finset.sum_mul, hp_prob.2, one_mul]
    -- Cancellation identity: ∑_{s∈U, w∈Uᶜ} x s f s w - ∑_{w∈Uᶜ, s∈U} x w f w s = ∑_{s∈U} (p E) s
    have hcancel :
        ∑ s ∈ U, ∑ w ∈ Uᶜ, x s * f s w - ∑ w ∈ Uᶜ, ∑ s ∈ U, x w * f w s =
        ∑ s ∈ U, ∑ w : α, p w * E w s := by
      have hpf : ∀ w s, p w * P w s = x w * f w s := by
        intro w s
        simp only [x, f]
        have hqne : q w ≠ 0 := ne_of_gt (hq_pos w)
        field_simp [hqne]
      have hrow_p : ∀ s ∈ U, p s = ∑ w : α, p w * P w s + ∑ w : α, p w * E w s := by
        intro s _
        have hs := hpeq s
        have : ∑ w : α, p w * (P w s + E w s) = ∑ w : α, p w * P w s + ∑ w : α, p w * E w s := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun w _ => by ring)
        linarith
      have hlhs_p : ∑ s ∈ U, p s = ∑ s ∈ U, ∑ w : α, x s * f s w := by
        refine Finset.sum_congr rfl ?_; intro s _
        have : ∑ w : α, x s * f s w = x s * ∑ w : α, f s w := by rw [← Finset.mul_sum]
        have hrow : ∑ w : α, f s w = q s := by
          calc ∑ w : α, q s * P s w = q s * ∑ w : α, P s w := by rw [← Finset.mul_sum]
            _ = q s := by rw [hP_row s, mul_one]
        rw [this, hrow]
        simp only [x]
        have hqne : q s ≠ 0 := ne_of_gt (hq_pos s)
        field_simp [hqne]
      have hsplit_out : ∑ s ∈ U, ∑ w : α, x s * f s w =
          ∑ s ∈ U, ∑ w ∈ U, x s * f s w + ∑ s ∈ U, ∑ w ∈ Uᶜ, x s * f s w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun s _ => (Finset.sum_add_sum_compl U _).symm)
      have hsplit_in : ∑ s ∈ U, ∑ w : α, p w * P w s =
          ∑ s ∈ U, ∑ w ∈ U, x w * f w s + ∑ w ∈ Uᶜ, ∑ s ∈ U, x w * f w s := by
        have : ∑ s ∈ U, ∑ w : α, p w * P w s = ∑ s ∈ U, ∑ w : α, x w * f w s :=
          Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun w _ => hpf w s))
        rw [this]
        calc ∑ s ∈ U, ∑ w : α, x w * f w s
            = ∑ s ∈ U, (∑ w ∈ U, x w * f w s + ∑ w ∈ Uᶜ, x w * f w s) :=
              Finset.sum_congr rfl (fun s _ => (Finset.sum_add_sum_compl U _).symm)
          _ = ∑ s ∈ U, ∑ w ∈ U, x w * f w s + ∑ s ∈ U, ∑ w ∈ Uᶜ, x w * f w s := Finset.sum_add_distrib
          _ = ∑ s ∈ U, ∑ w ∈ U, x w * f w s + ∑ w ∈ Uᶜ, ∑ s ∈ U, x w * f w s := by
              rw [Finset.sum_comm (s := U) (t := Uᶜ)]
      have hdiag_eq : ∑ s ∈ U, ∑ w ∈ U, x s * f s w = ∑ s ∈ U, ∑ w ∈ U, x w * f w s :=
        Finset.sum_comm
      have hsum_eq : ∑ s ∈ U, p s =
          ∑ s ∈ U, ∑ w : α, p w * P w s + ∑ s ∈ U, ∑ w : α, p w * E w s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hrow_p
      linarith
    -- Bound the cut difference from below by Φ(U) * (x u - x v)
    have hf_nn : ∀ s w, 0 ≤ f s w := fun s w => mul_nonneg (le_of_lt (hq_pos s)) (hP_nn s w)
    have hlow_out : x u * (∑ s ∈ U, ∑ w ∈ Uᶜ, f s w) ≤ ∑ s ∈ U, ∑ w ∈ Uᶜ, x s * f s w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_; intro s hs
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_; intro w _
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hs).2 (hf_nn s w)
    have hhi_in : ∑ w ∈ Uᶜ, ∑ s ∈ U, x w * f w s ≤ x v * (∑ w ∈ Uᶜ, ∑ s ∈ U, f w s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_; intro w hw
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_; intro s _
      have hw_not : ¬ x u ≤ x w := by
        intro h
        exact (Finset.mem_compl.mp hw) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
      have hw_le : x w ≤ x v := (hsplit w).resolve_right hw_not
      exact mul_le_mul_of_nonneg_right hw_le (hf_nn w s)
    have hmul_bound : α₀ * (x u - x v) ≤ e := by
      have h1 : (x u - x v) * (∑ s ∈ U, ∑ w ∈ Uᶜ, f s w) ≤ e := by
        rw [← hflow_eq] at hhi_in
        linarith
      have h2 : α₀ * (x u - x v) ≤ (∑ s ∈ U, ∑ w ∈ Uᶜ, f s w) * (x u - x v) :=
        mul_le_mul_of_nonneg_right hflow_ge (by linarith)
      linarith
    exact (le_div_iff₀' hα₀_pos).mpr hmul_bound
  -- Step 2: By the gap lemma, x a - x b ≤ (card α - 1) * (e / α₀) for all a, b.
  have hdiff : ∀ a b : α, x a - x b ≤ ((Fintype.card α : ℝ) - 1) * e / α₀ := by
    intro a b
    by_contra hbig
    push Not at hbig
    have hbig' : ((Fintype.card α : ℝ) - 1) * (e / α₀) < x a - x b := by
      simpa [mul_div_assoc] using hbig
    rcases exists_large_gap x (e / α₀) (div_nonneg he_nn (le_of_lt hα₀_pos)) hbig' with
      ⟨u, v, hvu, hgt, hsplit⟩
    linarith [hcut u v hvu hsplit]
  -- Step 3: Since ∑ q s * x s = 1 = ∑ q s and q s > 0, there exist s_lo with x s_lo ≤ 1
  -- and s_hi with 1 ≤ x s_hi.
  have hsum_qx : ∑ s : α, q s * x s = 1 := by
    have : ∀ s : α, q s * x s = p s := by
      intro s; simp only [x]
      have hqne : q s ≠ 0 := ne_of_gt (hq_pos s)
      field_simp [hqne]
    simp_rw [this]
    exact hp_prob.2
  have hex_lo : ∃ s₀ : α, x s₀ ≤ 1 := by
    by_contra hall; push Not at hall
    have hlt : ∑ s : α, q s * 1 < ∑ s : α, q s * x s := by
      have hne : (Finset.univ : Finset α).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have := hp_prob.2
        simp [h] at this
      exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (le_of_lt (hall s)) (le_of_lt (hq_pos s)))
        (let ⟨s0, hs0⟩ := hne; ⟨s0, hs0, mul_lt_mul_of_pos_left (hall s0) (hq_pos s0)⟩)
    simp only [mul_one, hq_stat.1.2, hsum_qx] at hlt
    linarith
  have hex_hi : ∃ s₁ : α, 1 ≤ x s₁ := by
    by_contra hall; push Not at hall
    have hlt : ∑ s : α, q s * x s < ∑ s : α, q s * 1 := by
      have hne : (Finset.univ : Finset α).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have := hp_prob.2
        simp [h] at this
      exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (le_of_lt (hall s)) (le_of_lt (hq_pos s)))
        (let ⟨s0, hs0⟩ := hne; ⟨s0, hs0, mul_lt_mul_of_pos_left (hall s0) (hq_pos s0)⟩)
    simp only [mul_one, hq_stat.1.2, hsum_qx] at hlt
    linarith
  intro s
  rcases hex_lo with ⟨s₀, hs₀⟩
  rcases hex_hi with ⟨s₁, hs₁⟩
  rw [abs_le]
  constructor
  · have := hdiff s₁ s
    linarith
  · have := hdiff s s₀
    linarith

/-- Helper: every positive entry of a network `Γ` yields a lower bound on its stationary distribution:
`c j ≥ γmin ^ (card N - 1) / card N`. -/
lemma stationary_min_lower_bound {N : Type*} [Fintype N] [DecidableEq N]
    {Γ : N → N → ℝ} (hΓ_nn : ∀ i j, 0 ≤ Γ i j)
    (hΓ_irr : IsIrreducible Γ)
    {γmin : ℝ} (hγmin_pos : 0 < γmin) (hγmin_le : γmin ≤ 1)
    (hγmin : ∀ i j, 0 < Γ i j → γmin ≤ Γ i j)
    {c : N → ℝ} (hc : IsStationary Γ c) :
    ∀ j : N, γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ) ≤ c j := by
  -- For any reachable pair (i, j), there is a simple path of length ≤ card N - 1,
  -- giving c i * γmin ^ (card N - 1) ≤ c j.
  have hstep : ∀ u v : N, 0 < Γ u v → c u * γmin ≤ c v := by
    intro u v hpos
    calc c u * γmin ≤ c u * Γ u v := mul_le_mul_of_nonneg_left (hγmin u v hpos) (hc.1.1 u)
      _ ≤ ∑ w : N, c w * Γ w v :=
        Finset.single_le_sum (fun w _ => mul_nonneg (hc.1.1 w) (hΓ_nn w v)) (Finset.mem_univ u)
      _ = c v := hc.2 v
  have hpath : ∀ (i j : N), ∃ k : ℕ, k ≤ Fintype.card N - 1 ∧ c i * γmin ^ k ≤ c j := by
    intro i j
    -- Collect the length of a shortest path from i to j via TransGen.
    have hex_len : ∃ k : ℕ, 1 ≤ k ∧ c i * γmin ^ k ≤ c j := by
      have hreach := hΓ_irr i j
      induction hreach with
      | single h => exact ⟨1, le_rfl, by simpa using hstep _ _ h⟩
      | tail _ h ih =>
        rcases ih with ⟨k, hk, hle⟩
        refine ⟨k + 1, by omega, ?_⟩
        calc c i * γmin ^ (k + 1) = (c i * γmin ^ k) * γmin := by ring
          _ ≤ c _ * γmin := mul_le_mul_of_nonneg_right hle (le_of_lt hγmin_pos)
          _ ≤ c _ := hstep _ _ h
    -- Actually, prove by strong induction on list length that any path has a duplicate-free subpath.
    have hsimple : ∀ (a b : N), Relation.TransGen (fun u v => 0 < Γ u v) a b →
        ∃ (l : List N), l.Nodup ∧ l.head? = some a ∧ l.getLast? = some b ∧
          ∀ (t : ℕ) (ht : t + 1 < l.length), 0 < Γ l[t] l[t + 1] := by
      intro a b hab
      -- Standard shortest-walk lemma using Nat.find on walk lengths.
      have hwalk_exists : ∀ {x y : N}, Relation.TransGen (fun u v => 0 < Γ u v) x y →
          ∃ w : List N, w ≠ [] ∧ w.head? = some x ∧ w.getLast? = some y ∧
            ∀ (t : ℕ) (ht : t + 1 < w.length), 0 < Γ w[t] w[t + 1] := by
        intro x y hxy
        induction hxy with
        | single h =>
          refine ⟨[x, _], by simp, rfl, rfl, ?_⟩
          intro t ht
          have ht0 : t = 0 := by simp at ht; omega
          subst ht0; exact h
        | tail _ h ih =>
          rename_i m z _
          rcases ih with ⟨w, hwne, hwh, hwl, hwe⟩
          refine ⟨w ++ [z], by simp, ?_, by simp, ?_⟩
          · rw [List.head?_append_of_ne_nil _ hwne, hwh]
          · intro t ht
            by_cases hlt : t + 1 < w.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hwe t hlt
            · have ht_eq : t = w.length - 1 := by simp at ht; omega
              have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hwne
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hm : w[t] = m := by
                have hbl : w[w.length - 1]? = some m := List.getLast?_eq_getElem?.symm.trans hwl
                rw [List.getElem?_eq_getElem (by omega)] at hbl
                simpa [ht_eq] using Option.some.inj hbl
              have hz : ([z] : List N)[t + 1 - w.length]'(by simp; omega) = z := by
                simp [ht_eq]
              simpa [hm, hz]
      classical
      let P_len : ℕ → Prop := fun n =>
        ∃ w : List N, w.length = n ∧ w ≠ [] ∧ w.head? = some a ∧ w.getLast? = some b ∧
          ∀ (t : ℕ) (ht : t + 1 < w.length), 0 < Γ w[t] w[t + 1]
      have hP_ex : ∃ n, P_len n := by
        rcases hwalk_exists hab with ⟨w, hwne, hwh, hwl, hwe⟩
        exact ⟨w.length, w, rfl, hwne, hwh, hwl, hwe⟩
      let n₀ := Nat.find hP_ex
      rcases Nat.find_spec hP_ex with ⟨w, hwlen, hwne, hwh, hwl, hwe⟩
      refine ⟨w, ?_, hwh, hwl, hwe⟩
      by_contra hnd
      have hinj := mt List.nodup_iff_injective_getElem.mpr hnd
      rw [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨p₁, p₂, heq_val, hne_idx⟩
      have hlt_pair : ∃ (p q : Fin w.length), p.val < q.val ∧ w[p.val] = w[q.val] := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_idx) with hlt | hgt
        · exact ⟨p₁, p₂, hlt, heq_val⟩
        · exact ⟨p₂, p₁, hgt, heq_val.symm⟩
      rcases hlt_pair with ⟨p, q, hpq, hwpq⟩
      let w' : List N := w.take (p.val + 1) ++ w.drop (q.val + 1)
      have hw'_len : w'.length < n₀ := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        omega
      have hw'_ne : w' ≠ [] := by
        intro h
        have hlen0 : w'.length = 0 := by simp [h]
        simp only [w', List.length_append, List.length_take, List.length_drop] at hlen0
        omega
      have hw'_h : w'.head? = some a := by
        rw [List.head?_append_of_ne_nil]
        · rw [List.head?_take, ite_eq_right (by omega), hwh]
        · intro h
          have : (w.take (p.val + 1)).length = 0 := by simp [h]
          rw [List.length_take_of_le (by omega)] at this
          omega
      have hw'_l : w'.getLast? = some b := by
        by_cases hdrop : w.drop (q.val + 1) = []
        · have hq_last : q.val = w.length - 1 := by
            simp [List.drop_eq_nil_iff] at hdrop; omega
          simp only [w', hdrop, List.append_nil]
          rw [List.getLast?_eq_getElem?]
          have hlast_take : (w.take (p.val + 1)).length - 1 = p.val := by
            rw [List.length_take_of_le (by omega)]; omega
          rw [hlast_take, List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; omega)]
          rw [List.getElem_take, hwpq]
          have hbl : w[w.length - 1]? = some b := List.getLast?_eq_getElem?.symm.trans hwl
          rw [List.getElem?_eq_getElem (by omega)] at hbl
          simpa [hq_last] using hbl
        · rw [List.getLast?_append_of_ne_nil _ hdrop]
          have hd_len : 0 < (w.drop (q.val + 1)).length := List.length_pos_of_ne_nil hdrop
          rw [List.getLast?_eq_getElem?]
          have hidx_eq : q.val + 1 + ((w.drop (q.val + 1)).length - 1) = w.length - 1 := by
            have := hd_len
            rw [List.length_drop] at this ⊢; omega
          rw [List.getElem?_eq_getElem (by omega), List.getElem_drop]
          have hbl : w[w.length - 1]? = some b := List.getLast?_eq_getElem?.symm.trans hwl
          rw [List.getElem?_eq_getElem (by omega)] at hbl
          have hval : w[q.val + 1 + ((w.drop (q.val + 1)).length - 1)]'(by
              have := hd_len; rw [List.length_drop] at this ⊢; omega) = w[w.length - 1]'(by omega) := by
            congr 1
          exact (congrArg some hval).trans hbl
      have hw'_e : ∀ (t : ℕ) (ht : t + 1 < w'.length), 0 < Γ w'[t] w'[t + 1] := by
        intro t ht
        have htl : (w.take (p.val + 1)).length = p.val + 1 := List.length_take_of_le (by omega)
        by_cases h1 : t + 1 < p.val + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
          exact hwe t (by omega)
        · by_cases h2 : t = p.val
          · subst h2
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop, hwpq]
            have : p.val + 1 - (w.take (p.val + 1)).length = 0 := by omega
            simp only [this, add_zero]
            exact hwe q.val (by simp only [w', List.length_append, htl, List.length_drop] at ht; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have hbound : q.val + 1 + (t - (p.val + 1)) + 1 < w.length := by
              simp only [w', List.length_append, htl, List.length_drop] at ht; omega
            have hstep_w := hwe (q.val + 1 + (t - (p.val + 1))) hbound
            have hidx_eq : q.val + 1 + (t + 1 - (p.val + 1)) = q.val + 1 + (t - (p.val + 1)) + 1 := by omega
            simpa only [htl, hidx_eq] using hstep_w
      exact Nat.find_min hP_ex hw'_len ⟨w', rfl, hw'_ne, hw'_h, hw'_l, hw'_e⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨0, Nat.zero_le _, by simp⟩
    · rcases hsimple i j (hΓ_irr i j) with ⟨l, hnd, hlh, hll, hle⟩
      have hlen_le : l.length ≤ Fintype.card N := hnd.length_le_card
      have hne : l ≠ [] := by intro h; simp [h] at hlh
      have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hbound : ∀ (t : ℕ) (ht : t < l.length), c i * γmin ^ t ≤ c l[t] := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : l[0] = i := by
            have hbl : l[0]? = some i := List.head?_eq_getElem?.symm.trans hlh
            rw [List.getElem?_eq_getElem hlen_pos] at hbl
            exact Option.some.inj hbl
          simp [h0]
        | succ t ih =>
          intro ht
          calc c i * γmin ^ (t + 1) = (c i * γmin ^ t) * γmin := by ring
            _ ≤ c l[t] * γmin := mul_le_mul_of_nonneg_right (ih (by omega)) (le_of_lt hγmin_pos)
            _ ≤ c l[t + 1] := hstep l[t] l[t + 1] (hle t ht)
      refine ⟨l.length - 1, by omega, ?_⟩
      have hlast_eq : l[l.length - 1] = j := by
        have hbl : l[l.length - 1]? = some j := List.getLast?_eq_getElem?.symm.trans hll
        rw [List.getElem?_eq_getElem (by omega)] at hbl
        exact Option.some.inj hbl
      simpa [hlast_eq] using hbound (l.length - 1) (by omega)
  intro j
  have hle_all : ∀ i : N, c i * γmin ^ (Fintype.card N - 1) ≤ c j := by
    intro i
    rcases hpath i j with ⟨k, hk, hle⟩
    have hpow : γmin ^ (Fintype.card N - 1) ≤ γmin ^ k :=
      pow_le_pow_of_le_one (le_of_lt hγmin_pos) hγmin_le hk
    calc c i * γmin ^ (Fintype.card N - 1) ≤ c i * γmin ^ k :=
          mul_le_mul_of_nonneg_left hpow (hc.1.1 i)
      _ ≤ c j := hle
  have hsum : γmin ^ (Fintype.card N - 1) ≤ (Fintype.card N : ℝ) * c j := by
    calc γmin ^ (Fintype.card N - 1) = (∑ i : N, c i) * γmin ^ (Fintype.card N - 1) := by
          rw [hc.1.2, one_mul]
      _ = ∑ i : N, c i * γmin ^ (Fintype.card N - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : N, c j := Finset.sum_le_sum (fun i _ => hle_all i)
      _ = (Fintype.card N : ℝ) * c j := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card N : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  exact (div_le_iff₀' hcard_pos).mpr hsum

/-- Existence of a stationary distribution for any finite row-stochastic matrix
on a nonempty finite type, proved via Cesàro averages and compactness of `[0, 1]^N`. -/
lemma exists_stationary {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : α → α → ℝ) (hP : IsRowStoch P) :
    ∃ p : α → ℝ, IsStationary P p := by
  classical
  let i0 : α := Classical.arbitrary α
  let step : (α → ℝ) → (α → ℝ) := fun x v => ∑ u : α, x u * P u v
  let seq : ℕ → (α → ℝ) := fun k => step^[k] (fun i => if i = i0 then (1 : ℝ) else 0)
  have hprob_step : ∀ x : α → ℝ, IsProbVec x → IsProbVec (step x) := by
    intro x hx
    refine ⟨fun v => Finset.sum_nonneg (fun u _ => mul_nonneg (hx.1 u) (hP.1 u v)), ?_⟩
    calc ∑ v : α, ∑ u : α, x u * P u v
        = ∑ u : α, ∑ v : α, x u * P u v := Finset.sum_comm
      _ = ∑ u : α, x u * ∑ v : α, P u v :=
          Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ u : α, x u := by simp [hP.2]
      _ = 1 := hx.2
  have hseq_prob : ∀ k : ℕ, IsProbVec (seq k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => by simp only [seq, Function.iterate_zero_apply]; split_ifs <;> norm_num, ?_⟩
      simp [seq]
    | succ k ih =>
      have : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      rw [this]
      exact hprob_step (seq k) ih
  let avg : ℕ → (α → ℝ) := fun n v =>
    (∑ k ∈ Finset.range (n + 1), seq k v) / ((n : ℝ) + 1)
  have havg_mem : ∀ n : ℕ, avg n ∈ Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro n v _
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun k _ => (hseq_prob k).1 v)) (le_of_lt hden_pos)
    · have hsum_le : ∑ k ∈ Finset.range (n + 1), seq k v ≤ (n : ℝ) + 1 := by
        calc ∑ k ∈ Finset.range (n + 1), seq k v
            ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := Finset.sum_le_sum (fun k _ => by
              calc seq k v ≤ ∑ u : α, seq k u :=
                    Finset.single_le_sum (fun u _ => (hseq_prob k).1 u) (Finset.mem_univ v)
                _ = 1 := (hseq_prob k).2)
          _ = (n : ℝ) + 1 := by simp
      exact (div_le_one hden_pos).mpr hsum_le
  have hcomp : IsCompact (Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨c, hc_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq havg_mem
  have havg_sum : ∀ n : ℕ, ∑ v : α, avg n v = 1 := by
    intro n
    have hden_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc ∑ v : α, (∑ k ∈ Finset.range (n + 1), seq k v) / ((n : ℝ) + 1)
        = (∑ v : α, ∑ k ∈ Finset.range (n + 1), seq k v) / ((n : ℝ) + 1) :=
          (Finset.sum_div _ _ _).symm
      _ = (∑ k ∈ Finset.range (n + 1), ∑ v : α, seq k v) / ((n : ℝ) + 1) := by
          rw [Finset.sum_comm]
      _ = (∑ _k ∈ Finset.range (n + 1), (1 : ℝ)) / ((n : ℝ) + 1) := by
          simp_rw [(hseq_prob _).2]
      _ = 1 := by simp [hden_ne]
  have hsum_tendsto : ∀ (g : ℕ → α → ℝ) (l : α → ℝ),
      Filter.Tendsto g Filter.atTop (nhds l) →
      ∀ s : Finset α, Filter.Tendsto (fun n => ∑ v ∈ s, g n v) Filter.atTop (nhds (∑ v ∈ s, l v)) := by
    intro g l hg s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((tendsto_pi_nhds.mp hg) a).add ih
  have hc_prob : IsProbVec c := by
    refine ⟨fun v => (hc_mem v (Set.mem_univ v)).1, ?_⟩
    have hlim_sum : Filter.Tendsto (fun n => ∑ v : α, avg (φ n) v) Filter.atTop
        (nhds (∑ v : α, c v)) :=
      hsum_tendsto (avg ∘ φ) c hφ_lim Finset.univ
    have hconst : (fun n => ∑ v : α, avg (φ n) v) = fun _ => (1 : ℝ) := by
      funext n; exact havg_sum (φ n)
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hc_stat : ∀ v : α, ∑ u : α, c u * P u v = c v := by
    intro v
    have hdiff_eq : ∀ n : ℕ,
        step (avg n) v - avg n v = (seq (n + 1) v - seq 0 v) / ((n : ℝ) + 1) := by
      intro n
      have htel : ∑ k ∈ Finset.range (n + 1), (seq (k + 1) v - seq k v) =
          seq (n + 1) v - seq 0 v := Finset.sum_range_sub (fun k => seq k v) (n + 1)
      have hstep_avg : step (avg n) v =
          (∑ k ∈ Finset.range (n + 1), seq (k + 1) v) / ((n : ℝ) + 1) := by
        calc ∑ u : α, ((∑ k ∈ Finset.range (n + 1), seq k u) / ((n : ℝ) + 1)) * P u v
            = ∑ u : α, (∑ k ∈ Finset.range (n + 1), seq k u * P u v) / ((n : ℝ) + 1) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [div_mul_eq_mul_div, Finset.sum_mul]
          _ = (∑ u : α, ∑ k ∈ Finset.range (n + 1), seq k u * P u v) / ((n : ℝ) + 1) :=
              (Finset.sum_div _ _ _).symm
          _ = (∑ k ∈ Finset.range (n + 1), ∑ u : α, seq k u * P u v) / ((n : ℝ) + 1) := by
              rw [Finset.sum_comm]
          _ = (∑ k ∈ Finset.range (n + 1), seq (k + 1) v) / ((n : ℝ) + 1) := by
              congr 1; refine Finset.sum_congr rfl (fun k _ => ?_)
              exact (congrFun (Function.iterate_succ_apply' step k _) v).symm
      rw [hstep_avg]
      simp only [avg]
      rw [← sub_div, ← Finset.sum_sub_distrib, htel]
    have hdiff_lim_lhs : Filter.Tendsto (fun n => step (avg (φ n)) v - avg (φ n) v)
        Filter.atTop (nhds (step c v - c v)) := by
      have hsum_step : Filter.Tendsto (fun n => ∑ u : α, avg (φ n) u * P u v)
          Filter.atTop (nhds (∑ u : α, c u * P u v)) := by
        refine (by
          have : ∀ s : Finset α, Filter.Tendsto (fun n => ∑ u ∈ s, avg (φ n) u * P u v)
              Filter.atTop (nhds (∑ u ∈ s, c u * P u v)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using tendsto_const_nhds
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (((tendsto_pi_nhds.mp hφ_lim) a).mul_const (P a v)).add ih
          exact this Finset.univ)
      exact hsum_step.sub ((tendsto_pi_nhds.mp hφ_lim) v)
    have hdiff_lim_zero : Filter.Tendsto (fun n => step (avg (φ n)) v - avg (φ n) v)
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hlim2 : Filter.Tendsto (fun n : ℕ => 2 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      exact squeeze_zero_norm (fun n => by
        rw [hdiff_eq (φ n), Real.norm_eq_abs, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < (φ n : ℝ) + 1)]
        have hnum : |seq (φ n + 1) v - seq 0 v| ≤ 2 := by
          have h1 : seq (φ n + 1) v ≤ 1 := by
            calc seq (φ n + 1) v ≤ ∑ u : α, seq (φ n + 1) u :=
                  Finset.single_le_sum (fun u _ => (hseq_prob (φ n + 1)).1 u) (Finset.mem_univ v)
              _ = 1 := (hseq_prob (φ n + 1)).2
          have h2 : seq 0 v ≤ 1 := by
            calc seq 0 v ≤ ∑ u : α, seq 0 u :=
                  Finset.single_le_sum (fun u _ => (hseq_prob 0).1 u) (Finset.mem_univ v)
              _ = 1 := (hseq_prob 0).2
          have h3 := (hseq_prob (φ n + 1)).1 v
          have h4 := (hseq_prob 0).1 v
          rw [abs_le]; constructor <;> linarith
        exact div_le_div_of_nonneg_right hnum (by positivity)) hlim2
    have hzero : step c v - c v = 0 := tendsto_nhds_unique hdiff_lim_lhs hdiff_lim_zero
    linarith
  exact ⟨c, hc_prob, hc_stat⟩

/-- Helper: `etaHat` is a valid signal structure. -/
lemma isSignalStructure_etaHat {N Θ : Type*} {T : N → Type*}
    [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N) (η : (i : N) → Θ → T i → ℝ) (hη : IsSignalStructure η)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i) :
    IsSignalStructure (etaHat i1 η sigOf) := by
  refine ⟨?_, ?_⟩
  · intro i θ t
    simp only [etaHat]
    split_ifs with h1 h2
    · exact hη.nonneg i θ t
    · norm_num
    · norm_num
  · intro i θ
    simp only [etaHat]
    split_ifs with h1
    · exact hη.sum_one i θ
    · simp

/-- Helper: `piTheta` for `etaHat` at `i ≠ i1` is a point mass at `sigOf.symm t`. -/
lemma piTheta_etaHat_other {N Θ : Type*} {T : N → Type*}
    [Fintype Θ] [DecidableEq Θ] [DecidableEq N] [∀ i, DecidableEq (T i)]
    (i1 : N) (ρ : N → Θ → ℝ) (hρ : IsFullSupportPriors ρ)
    (η : (i : N) → Θ → T i → ℝ)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i)
    {i : N} (hi : i ≠ i1) (t : T i) (θ : Θ) :
    piTheta ρ (etaHat i1 η sigOf) i t θ =
      if θ = (sigOf i hi).symm t then 1 else 0 := by
  have hiff : ∀ θ' : Θ, t = sigOf i hi θ' ↔ θ' = (sigOf i hi).symm t := by
    intro θ'
    constructor
    · intro h; rw [h, Equiv.symm_apply_apply]
    · intro h; rw [h, Equiv.apply_symm_apply]
  have hmu : sigMarginal ρ (etaHat i1 η sigOf) i t = ρ i ((sigOf i hi).symm t) := by
    simp only [sigMarginal, etaHat, dite_eq_right hi, hiff]
    simp
  simp only [piTheta, hmu, etaHat, dite_eq_right hi, hiff]
  split_ifs with hθ
  · rw [hθ, one_mul, div_self (ne_of_gt (hρ.pos i _))]
  · simp

/-- Helper: `piSig` for `etaHat` from `i ≠ i1` to `j` equals `etaHat j ((sigOf i hi).symm t) tj`. -/
lemma piSig_etaHat_other {N Θ : Type*} {T : N → Type*}
    [Fintype Θ] [DecidableEq Θ] [DecidableEq N] [∀ i, DecidableEq (T i)]
    (i1 : N) (ρ : N → Θ → ℝ) (hρ : IsFullSupportPriors ρ)
    (η : (i : N) → Θ → T i → ℝ)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i)
    {i : N} (hi : i ≠ i1) (t : T i) (j : N) (tj : T j) :
    piSig ρ (etaHat i1 η sigOf) i t j tj =
      etaHat i1 η sigOf j ((sigOf i hi).symm t) tj := by
  simp only [piSig, piTheta_etaHat_other i1 ρ hρ η sigOf hi]
  simp

/-- Helper: if `B̂` is irreducible, then `sigMarginal ρ η i1 t > 0` for every `t : T i1`. -/
lemma sigMarginal_pos_of_Bhat_irr {N Θ : Type*} {T : N → Type*}
    [Fintype N] [DecidableEq N] [Fintype Θ] [DecidableEq Θ]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N) (Γ : N → N → ℝ) (hΓ : IsNetwork Γ)
    (ρ : N → Θ → ℝ) (hρ : IsFullSupportPriors ρ)
    (η : (i : N) → Θ → T i → ℝ) (hη : IsSignalStructure η)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i)
    (hBhat_irr : IsIrreducible (Bmat Γ ρ (etaHat i1 η sigOf))) :
    ∀ t : T i1, 0 < sigMarginal ρ η i1 t := by
  intro t
  -- From hBhat_irr ⟨i1, t⟩ ⟨i1, t⟩, there is a positive edge entering ⟨i1, t⟩.
  have hreach := hBhat_irr ⟨i1, t⟩ ⟨i1, t⟩
  have hex_in : ∃ u : Sig T, 0 < Bmat Γ ρ (etaHat i1 η sigOf) u ⟨i1, t⟩ := by
    cases hreach with
    | single h => exact ⟨⟨i1, t⟩, h⟩
    | tail _ h => exact ⟨_, h⟩
  rcases hex_in with ⟨⟨k, tk⟩, hpos⟩
  have hk_ne : k ≠ i1 := by
    intro h
    subst h
    simp [Bmat, hΓ.diag_zero] at hpos
  simp only [Bmat, piSig_etaHat_other i1 ρ hρ η sigOf hk_ne, etaHat, dif_pos rfl] at hpos
  have hη_pos : 0 < η i1 ((sigOf k hk_ne).symm tk) t :=
    pos_of_mul_pos_right hpos (hΓ.nonneg k i1)
  have hterm_pos : 0 < η i1 ((sigOf k hk_ne).symm tk) t * ρ i1 ((sigOf k hk_ne).symm tk) :=
    mul_pos hη_pos (hρ.pos i1 _)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun θ _ => mul_nonneg (hη.nonneg i1 θ t) (le_of_lt (hρ.pos i1 θ)))
      (Finset.mem_univ _))

/-- Helper: if `B̂` is irreducible, then `Γ` is irreducible. -/
lemma gamma_irreducible_of_Bhat_irr {N Θ : Type*} {T : N → Type*}
    [Fintype N] [DecidableEq N] [Fintype Θ] [DecidableEq Θ]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N) (Γ : N → N → ℝ) (hΓ : IsNetwork Γ)
    (ρ : N → Θ → ℝ) (hρ : IsFullSupportPriors ρ)
    (η : (i : N) → Θ → T i → ℝ) (hη : IsSignalStructure η)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i)
    (hBhat_irr : IsIrreducible (Bmat Γ ρ (etaHat i1 η sigOf))) :
    IsIrreducible Γ := by
  have hΘ_ne : Nonempty Θ := by
    by_contra h
    have hempty : IsEmpty Θ := not_nonempty_iff.mp h
    have := hρ.sum_one i1
    simp at this
  let θ0 : Θ := Classical.arbitrary Θ
  have hTi_ne : ∀ i : N, Nonempty (T i) := by
    intro i
    by_contra h
    have hempty : IsEmpty (T i) := not_nonempty_iff.mp h
    have := hη.sum_one i θ0
    simp at this
  have hηHat := isSignalStructure_etaHat i1 η hη sigOf
  have hpi_nn : ∀ (i : N) (t : T i) (j : N) (tj : T j),
      0 ≤ piSig ρ (etaHat i1 η sigOf) i t j tj := by
    intro i t j tj
    refine Finset.sum_nonneg (fun θ _ => mul_nonneg (hηHat.nonneg j θ tj) ?_)
    refine div_nonneg (mul_nonneg (hηHat.nonneg i θ t) (le_of_lt (hρ.pos i θ))) ?_
    exact Finset.sum_nonneg (fun θ' _ => mul_nonneg (hηHat.nonneg i θ' t) (le_of_lt (hρ.pos i θ')))
  intro i j
  have hi : T i := Classical.arbitrary (T i)
  have hj : T j := Classical.arbitrary (T j)
  have hreach := hBhat_irr ⟨i, hi⟩ ⟨j, hj⟩
  have hmap : ∀ {u v : Sig T},
      Relation.TransGen (fun a b => 0 < Bmat Γ ρ (etaHat i1 η sigOf) a b) u v →
      Relation.TransGen (fun a b => 0 < Γ a b) u.1 v.1 := by
    intro u v huv
    induction huv with
    | single hab =>
      exact Relation.TransGen.single (pos_of_mul_pos_left hab (hpi_nn _ _ _ _))
    | tail _ hstep ih =>
      exact Relation.TransGen.tail ih (pos_of_mul_pos_left hstep (hpi_nn _ _ _ _))
  exact hmap hreach

/-- Helper: `B̂` is row-stochastic whenever every `sigMarginal` is positive (in particular, when `B̂` is irreducible). -/
lemma Bmat_etaHat_rowStoch {N Θ : Type*} {T : N → Type*}
    [Fintype N] [DecidableEq N] [Fintype Θ] [DecidableEq Θ]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N) (Γ : N → N → ℝ) (hΓ : IsNetwork Γ)
    (ρ : N → Θ → ℝ) (hρ : IsFullSupportPriors ρ)
    (η : (i : N) → Θ → T i → ℝ) (hη : IsSignalStructure η)
    (sigOf : (i : N) → i ≠ i1 → Θ ≃ T i)
    (hmu_pos : ∀ t : T i1, 0 < sigMarginal ρ η i1 t) :
    IsRowStoch (Bmat Γ ρ (etaHat i1 η sigOf)) := by
  have hηHat := isSignalStructure_etaHat i1 η hη sigOf
  have hmuHat_pos : ∀ (i : N) (t : T i), 0 < sigMarginal ρ (etaHat i1 η sigOf) i t := by
    intro i t
    by_cases hi : i = i1
    · subst hi
      simpa [sigMarginal, etaHat] using hmu_pos t
    · simp only [sigMarginal, etaHat, dif_neg hi]
      have hiff : ∀ θ' : Θ, t = sigOf i hi θ' ↔ θ' = (sigOf i hi).symm t := by
        intro θ'; constructor
        · intro h; rw [h, Equiv.symm_apply_apply]
        · intro h; rw [h, Equiv.apply_symm_apply]
      simp_rw [hiff]
      simpa using hρ.pos i ((sigOf i hi).symm t)
  refine ⟨?_, ?_⟩
  · intro ⟨i, t⟩ ⟨j, tj⟩
    refine mul_nonneg (hΓ.nonneg i j) ?_
    refine Finset.sum_nonneg (fun θ _ => mul_nonneg (hηHat.nonneg j θ tj) ?_)
    exact div_nonneg (mul_nonneg (hηHat.nonneg i θ t) (le_of_lt (hρ.pos i θ)))
      (le_of_lt (hmuHat_pos i t))
  · intro ⟨i, t⟩
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : N, ∑ tj : T j, piSig ρ (etaHat i1 η sigOf) i t j tj = 1 := by
      intro j
      calc ∑ tj : T j, ∑ θ : Θ, etaHat i1 η sigOf j θ tj * piTheta ρ (etaHat i1 η sigOf) i t θ
          = ∑ θ : Θ, ∑ tj : T j, etaHat i1 η sigOf j θ tj * piTheta ρ (etaHat i1 η sigOf) i t θ :=
            Finset.sum_comm
        _ = ∑ θ : Θ, (∑ tj : T j, etaHat i1 η sigOf j θ tj) * piTheta ρ (etaHat i1 η sigOf) i t θ :=
            Finset.sum_congr rfl (fun θ _ => (Finset.sum_mul _ _ _).symm)
        _ = ∑ θ : Θ, piTheta ρ (etaHat i1 η sigOf) i t θ := by simp [hηHat.sum_one]
        _ = (∑ θ : Θ, etaHat i1 η sigOf i θ t * ρ i θ) / sigMarginal ρ (etaHat i1 η sigOf) i t :=
            (Finset.sum_div _ _ _).symm
        _ = 1 := div_self (ne_of_gt (hmuHat_pos i t))
    calc ∑ j : N, ∑ tj : T j, Γ i j * piSig ρ (etaHat i1 η sigOf) i t j tj
        = ∑ j : N, Γ i j * ∑ tj : T j, piSig ρ (etaHat i1 η sigOf) i t j tj :=
          Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ j : N, Γ i j := by simp [hinner]
      _ = 1 := hΓ.row_sum i

/-- **Main Theorem (Golub and Morris, arXiv:2009.13802v1, Section 8.3.1, p. 37).**
Under generalized `δ` (lower bound on all nonzero values of `η i1`), fixed
`γ_min := min { Γ i j : Γ i j > 0 }`, `ρ_min := min_{i, θ} ρ i θ`, `B̂` irreducible,
and agents `i ≠ i1` at most `ε`-noisy (`0 < ε < 1/2`), every stationary distribution
`p` of `B` satisfies an explicit `O(ε / δ)` bound with constant depending only on
`(|N|, |Θ|, |S|, γ_min, ρ_min)`.

(This proves the conjecture sentence on p. 37 with `κ = 1`, and disproves the
necessity sentence under this reading.) -/
theorem weaker_priors_eps_over_delta
    {N Θ : Type*} {T : N → Type*}
    [Fintype N] [DecidableEq N] [Fintype Θ] [DecidableEq Θ]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N)
    (Γ : N → N → ℝ) (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ)
    (hΓ : IsNetwork Γ)
    (hρ : IsFullSupportPriors ρ)
    (hη : IsSignalStructure η)
    (ε δ γmin ρmin : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδ : ∀ θ t, 0 < η i1 θ t → δ ≤ η i1 θ t)
    (hγmin_pos : 0 < γmin) (hγmin_le : γmin ≤ 1)
    (hγmin : ∀ i j, 0 < Γ i j → γmin ≤ Γ i j)
    (hρmin_pos : 0 < ρmin)
    (hρmin : ∀ i θ, ρmin ≤ ρ i θ)
    (noisy : (i : N) → (hi : i ≠ i1) → IsEpsNoisy (η i) ε)
    (hBhat_irr : IsIrreducible (Bmat Γ ρ (etaHat i1 η (fun i hi => (noisy i hi).sigOf))))
    (p : Sig T → ℝ) (hp : IsStationary (Bmat Γ ρ η) p)
    (y : Θ → ℝ) (ymax : ℝ) (hymax_nonneg : 0 ≤ ymax) (hy : ∀ θ, |y θ| ≤ ymax) :
    |consensusExp ρ η p y - priorExp ρ i1 y| ≤
      (4 * (Fintype.card N : ℝ) * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 *
          ((Fintype.card (Sig T) : ℝ) - 1) / (γmin ^ Fintype.card N * ρmin ^ 2) +
        2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin) * ymax * (ε / δ) := by
  let sigOf : (i : N) → i ≠ i1 → Θ ≃ T i := fun i hi => (noisy i hi).sigOf
  let ηH := etaHat i1 η sigOf
  let BH := Bmat Γ ρ ηH
  let B := Bmat Γ ρ η
  have hηH : IsSignalStructure ηH := isSignalStructure_etaHat i1 η hη sigOf
  have hmu1_pos : ∀ t : T i1, 0 < sigMarginal ρ η i1 t :=
    sigMarginal_pos_of_Bhat_irr i1 Γ hΓ ρ hρ η hη sigOf hBhat_irr
  have hBH_rs : IsRowStoch BH := Bmat_etaHat_rowStoch i1 Γ hΓ ρ hρ η hη sigOf hmu1_pos
  have hΓ_irr : IsIrreducible Γ := gamma_irreducible_of_Bhat_irr i1 Γ hΓ ρ hρ η hη sigOf hBhat_irr
  haveI : Nonempty N := ⟨i1⟩
  -- Step 1: Stationary distribution c of Γ, and c_min lower bound
  obtain ⟨c, hc_stat⟩ := exists_stationary Γ ⟨hΓ.nonneg, hΓ.row_sum⟩
  have hc_min : ∀ j : N, γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ) ≤ c j :=
    stationary_min_lower_bound hΓ.nonneg hΓ_irr hγmin_pos hγmin_le hγmin hc_stat
  have hN_pos : (0 : ℝ) < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i1⟩
  have hc_pos : ∀ j : N, 0 < c j := fun j =>
    lt_of_lt_of_le (div_pos (pow_pos hγmin_pos _) hN_pos) (hc_min j)
  -- Step 2: Exact stationary distribution pHat of BH
  let pHat : Sig T → ℝ := fun ⟨i, t⟩ =>
    if h : i = i1 then c i1 * sigMarginal ρ η i1 (h ▸ t)
    else c i * ρ i1 ((sigOf i h).symm t)
  have hpHat_pos : ∀ s : Sig T, 0 < pHat s := by
    intro ⟨i, t⟩
    simp only [pHat]
    split_ifs with h
    · exact mul_pos (hc_pos i1) (hmu1_pos (h ▸ t))
    · exact mul_pos (hc_pos i) (hρ.pos i1 _)
  have hpHat_prob : IsProbVec pHat := by
    refine ⟨fun s => le_of_lt (hpHat_pos s), ?_⟩
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : N, ∑ t : T i, pHat ⟨i, t⟩ = c i := by
      intro i
      by_cases h : i = i1
      · subst h
        simp only [pHat, dif_pos rfl]
        rw [← Finset.mul_sum]
        have hsum_mu : ∑ t : T i, sigMarginal ρ η i t = 1 := by
          simp only [sigMarginal]
          rw [Finset.sum_comm]
          calc ∑ θ : Θ, ∑ t : T i, η i θ t * ρ i θ
              = ∑ θ : Θ, (∑ t : T i, η i θ t) * ρ i θ :=
                Finset.sum_congr rfl (fun θ _ => (Finset.sum_mul _ _ _).symm)
            _ = ∑ θ : Θ, ρ i θ := by simp [hη.sum_one]
            _ = 1 := hρ.sum_one i
        rw [hsum_mu, mul_one]
      · simp only [pHat, dif_neg h]
        rw [← Finset.mul_sum]
        have hsum_eq : ∑ t : T i, ρ i1 ((sigOf i h).symm t) = ∑ θ : Θ, ρ i1 θ :=
          Equiv.sum_comp (sigOf i h).symm (ρ i1)
        rw [hsum_eq, hρ.sum_one i1, mul_one]
    simp_rw [hinner]
    exact hc_stat.1.2
  have hηH_self : ∀ (θ' : Θ) (t' : T i1), ηH i1 θ' t' = η i1 θ' t' := fun θ' t' => by
    simp [ηH, etaHat]
  have hmuH_self : ∀ (t' : T i1), sigMarginal ρ ηH i1 t' = sigMarginal ρ η i1 t' := fun t' => by
    simp only [sigMarginal, hηH_self]
  have hpiThetaH_self : ∀ (t' : T i1) (θ' : Θ),
      piTheta ρ ηH i1 t' θ' = piTheta ρ η i1 t' θ' := fun t' θ' => by
    simp only [piTheta, hηH_self, hmuH_self]
  have hpHat_stat : IsStationary BH pHat := by
    refine ⟨hpHat_prob, ?_⟩
    intro ⟨j, tj⟩
    rw [Fintype.sum_sigma]
    by_cases hj : j = i1
    · have hterm : ∀ i : N, ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ =
          c i * Γ i j * sigMarginal ρ η i1 (hj ▸ tj) := by
        intro i
        by_cases hi : i = i1
        · subst hi; subst hj; simp [BH, Bmat, hΓ.diag_zero]
        · calc ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩
              = ∑ t : T i, (c i * ρ i1 ((sigOf i hi).symm t)) *
                  (Γ i j * η i1 ((sigOf i hi).symm t) (hj ▸ tj)) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                have hps : piSig ρ ηH i t j tj = ηH j ((sigOf i hi).symm t) tj :=
                  piSig_etaHat_other i1 ρ hρ η sigOf hi t j tj
                simp only [pHat, dite_eq_right hi, BH, Bmat, hps]
                subst hj
                rw [hηH_self]
            _ = c i * Γ i j * ∑ t : T i, η i1 ((sigOf i hi).symm t) (hj ▸ tj) *
                  ρ i1 ((sigOf i hi).symm t) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun t _ => by ring)
            _ = c i * Γ i j * sigMarginal ρ η i1 (hj ▸ tj) := by
                congr 1
                exact Equiv.sum_comp (sigOf i hi).symm (fun θ => η i1 θ (hj ▸ tj) * ρ i1 θ)
      calc ∑ i : N, ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩
          = ∑ i : N, c i * Γ i j * sigMarginal ρ η i1 (hj ▸ tj) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : N, c i * Γ i j) * sigMarginal ρ η i1 (hj ▸ tj) :=
            (Finset.sum_mul _ _ _).symm
        _ = c j * sigMarginal ρ η i1 (hj ▸ tj) := by rw [hc_stat.2 j]
        _ = pHat ⟨j, tj⟩ := by subst hj; simp [pHat]
    · simp only [pHat, dite_eq_right hj]
      let θj : Θ := (sigOf j hj).symm tj
      have hterm : ∀ i : N, ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ =
          c i * Γ i j * ρ i1 θj := by
        intro i
        by_cases hi : i = i1
        · subst hi
          have hsum_t : ∑ t : T i, sigMarginal ρ η i t * piSig ρ ηH i t j tj = ρ i θj := by
            have hsimp : ∀ t : T i, sigMarginal ρ η i t * piSig ρ ηH i t j tj =
                η i θj t * ρ i θj := by
              intro t
              have hmu_ne : sigMarginal ρ η i t ≠ 0 := ne_of_gt (hmu1_pos t)
              have hiff : ∀ θ : Θ, tj = sigOf j hj θ ↔ θ = θj := by
                intro θ; constructor
                · intro h; simp only [θj]; rw [h, Equiv.symm_apply_apply]
                · intro h; simp only [θj] at h; rw [h, Equiv.apply_symm_apply]
              have hηH_s : ∀ θ' : Θ, ηH i θ' t = η i θ' t := fun θ' => hηH_self θ' t
              have hmuH : sigMarginal ρ ηH i t = sigMarginal ρ η i t := hmuH_self t
              simp only [piSig, piTheta, hmuH, hηH_s, ηH, etaHat, dite_eq_right hj, hiff]
              calc sigMarginal ρ η i t * ∑ θ : Θ, (if θ = θj then (1 : ℝ) else 0) *
                      (η i θ t * ρ i θ / sigMarginal ρ η i t)
                  = sigMarginal ρ η i t * (η i θj t * ρ i θj / sigMarginal ρ η i t) := by
                    simp
                _ = η i θj t * ρ i θj := mul_div_cancel₀ _ hmu_ne
            simp_rw [hsimp]
            rw [← Finset.sum_mul, hη.sum_one i θj, one_mul]
          calc ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩
              = ∑ t : T i, (c i * sigMarginal ρ η i t) * (Γ i j * piSig ρ ηH i t j tj) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                simp only [pHat, dite_eq_left rfl, BH, Bmat]
            _ = c i * Γ i j * ∑ t : T i, sigMarginal ρ η i t * piSig ρ ηH i t j tj := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun t _ => by ring)
            _ = c i * Γ i j * ρ i θj := by rw [hsum_t]
        · calc ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩
              = ∑ t : T i, (c i * ρ i1 ((sigOf i hi).symm t)) *
                  (Γ i j * (if tj = sigOf j hj ((sigOf i hi).symm t) then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                simp only [pHat, dite_eq_right hi, BH, Bmat,
                  piSig_etaHat_other i1 ρ hρ η sigOf hi, ηH, etaHat, dite_eq_right hj]
            _ = c i * Γ i j * ∑ t : T i, ρ i1 ((sigOf i hi).symm t) *
                  (if (sigOf i hi).symm t = θj then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                have hiff : tj = sigOf j hj ((sigOf i hi).symm t) ↔ (sigOf i hi).symm t = θj := by
                  constructor
                  · intro h; simp only [θj]; rw [h, Equiv.symm_apply_apply]
                  · intro h; simp only [θj] at h; rw [h, Equiv.apply_symm_apply]
                simp only [hiff]; ring
            _ = c i * Γ i j * ∑ θ : Θ, ρ i1 θ * (if θ = θj then (1 : ℝ) else 0) := by
                congr 1
                exact Equiv.sum_comp (sigOf i hi).symm
                  (fun θ => ρ i1 θ * (if θ = θj then (1 : ℝ) else 0))
            _ = c i * Γ i j * ρ i1 θj := by
                simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      calc ∑ i : N, ∑ t : T i, pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩
          = ∑ i : N, c i * Γ i j * ρ i1 θj := Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : N, c i * Γ i j) * ρ i1 θj := (Finset.sum_mul _ _ _).symm
        _ = c j * ρ i1 θj := by rw [hc_stat.2 j]
  -- Step 3: Exact edge weight lower bound α₀ ≤ pHat u * BH u v for every positive edge
  let α₀ : ℝ := γmin ^ Fintype.card N * ρmin * δ / (Fintype.card N : ℝ)
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀ : ∀ u v : Sig T, 0 < BH u v → α₀ ≤ pHat u * BH u v := by
    intro ⟨i, t⟩ ⟨j, tj⟩ hpos
    have hc_ge : γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ) ≤ c i := hc_min i
    have hΓ_pos : 0 < Γ i j := by
      have hpi_nn : 0 ≤ piSig ρ ηH i t j tj := by
        refine Finset.sum_nonneg (fun θ _ => mul_nonneg (hηH.nonneg j θ tj) ?_)
        refine div_nonneg (mul_nonneg (hηH.nonneg i θ t) (le_of_lt (hρ.pos i θ))) ?_
        exact Finset.sum_nonneg (fun θ' _ => mul_nonneg (hηH.nonneg i θ' t) (le_of_lt (hρ.pos i θ')))
      exact pos_of_mul_pos_left hpos hpi_nn
    have hΓ_ge : γmin ≤ Γ i j := hγmin i j hΓ_pos
    have hN_ge1 : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨i1⟩
    have hpow_eq : γmin ^ Fintype.card N = γmin ^ (Fintype.card N - 1) * γmin := by
      rw [← pow_succ, Nat.sub_add_cancel hN_ge1]
    have hbase : α₀ = (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin * ρmin * δ := by
      simp only [α₀, hpow_eq]; ring
    by_cases hi : i = i1
    · subst hi
      have hj_ne : j ≠ i := by
        intro h; subst h; simp [BH, Bmat, hΓ.diag_zero] at hpos
      let θj : Θ := (sigOf j hj_ne).symm tj
      have hprod : pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ = c i * Γ i j * ρ i θj * η i θj t := by
        have hmu_ne : sigMarginal ρ η i t ≠ 0 := ne_of_gt (hmu1_pos t)
        have hiff : ∀ θ : Θ, tj = sigOf j hj_ne θ ↔ θ = θj := by
          intro θ; constructor
          · intro h; simp only [θj]; rw [h, Equiv.symm_apply_apply]
          · intro h; simp only [θj] at h; rw [h, Equiv.apply_symm_apply]
        have hηH_s : ∀ θ' : Θ, ηH i θ' t = η i θ' t := fun θ' => hηH_self θ' t
        have hmuH : sigMarginal ρ ηH i t = sigMarginal ρ η i t := hmuH_self t
        simp only [pHat, dite_eq_left rfl, BH, Bmat, piSig, piTheta, hmuH, hηH_s,
          ηH, etaHat, dite_eq_right hj_ne, hiff]
        calc c i * sigMarginal ρ η i t *
                (Γ i j * ∑ θ : Θ, (if θ = θj then (1 : ℝ) else 0) *
                  (η i θ t * ρ i θ / sigMarginal ρ η i t))
            = c i * Γ i j * (sigMarginal ρ η i t * (η i θj t * ρ i θj / sigMarginal ρ η i t)) := by
              simp; ring
          _ = c i * Γ i j * ρ i θj * η i θj t := by
              rw [mul_div_cancel₀ _ hmu_ne]; ring
      rw [hprod, hbase]
      have hη_pos : 0 < η i θj t := by
        have h1 : 0 < c i * Γ i j * ρ i θj * η i θj t := by
          rw [← hprod]; exact mul_pos (hpHat_pos ⟨i, t⟩) hpos
        have hcgr : 0 < c i * Γ i j * ρ i θj :=
          mul_pos (mul_pos (hc_pos i) hΓ_pos) (hρ.pos i θj)
        exact pos_of_mul_pos_right h1 (le_of_lt hcgr)
      have hη_ge : δ ≤ η i θj t := hδ θj t hη_pos
      have hc_nn : 0 ≤ c i := le_of_lt (hc_pos i)
      have h1 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin ≤ c i * Γ i j :=
        mul_le_mul hc_ge hΓ_ge (le_of_lt hγmin_pos) hc_nn
      have h2 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin * ρmin ≤
          c i * Γ i j * ρ i θj :=
        mul_le_mul h1 (hρmin i θj) (le_of_lt hρmin_pos) (le_of_lt (mul_pos (hc_pos i) hΓ_pos))
      exact mul_le_mul h2 hη_ge (le_of_lt hδ_pos)
        (le_of_lt (mul_pos (mul_pos (hc_pos i) hΓ_pos) (hρ.pos i θj)))
    · by_cases hj : j = i1
      · have hprod : pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ =
            c i * Γ i j * ρ i1 ((sigOf i hi).symm t) * η i1 ((sigOf i hi).symm t) (hj ▸ tj) := by
          have hps : piSig ρ ηH i t j tj = ηH j ((sigOf i hi).symm t) tj :=
            piSig_etaHat_other i1 ρ hρ η sigOf hi t j tj
          simp only [pHat, dite_eq_right hi, BH, Bmat, hps]
          subst hj
          rw [hηH_self]; ring
        rw [hprod, hbase]
        have hη_pos : 0 < η i1 ((sigOf i hi).symm t) (hj ▸ tj) := by
          have h1 : 0 < c i * Γ i j * ρ i1 ((sigOf i hi).symm t) *
              η i1 ((sigOf i hi).symm t) (hj ▸ tj) := by
            rw [← hprod]; exact mul_pos (hpHat_pos ⟨i, t⟩) hpos
          have hcgr : 0 < c i * Γ i j * ρ i1 ((sigOf i hi).symm t) :=
            mul_pos (mul_pos (hc_pos i) hΓ_pos) (hρ.pos i1 _)
          exact pos_of_mul_pos_right h1 (le_of_lt hcgr)
        have hη_ge : δ ≤ η i1 ((sigOf i hi).symm t) (hj ▸ tj) := hδ _ _ hη_pos
        have h1 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin ≤ c i * Γ i j :=
          mul_le_mul hc_ge hΓ_ge (le_of_lt hγmin_pos) (le_of_lt (hc_pos i))
        have h2 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin * ρmin ≤
            c i * Γ i j * ρ i1 ((sigOf i hi).symm t) :=
          mul_le_mul h1 (hρmin i1 _) (le_of_lt hρmin_pos) (le_of_lt (mul_pos (hc_pos i) hΓ_pos))
        exact mul_le_mul h2 hη_ge (le_of_lt hδ_pos)
          (le_of_lt (mul_pos (mul_pos (hc_pos i) hΓ_pos) (hρ.pos i1 _)))
      · have hprod : pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ =
            c i * Γ i j * ρ i1 ((sigOf i hi).symm t) *
              (if tj = sigOf j hj ((sigOf i hi).symm t) then (1 : ℝ) else 0) := by
          simp only [pHat, dite_eq_right hi, BH, Bmat,
            piSig_etaHat_other i1 ρ hρ η sigOf hi, ηH, etaHat, dite_eq_right hj]
          ring
        have hteq : tj = sigOf j hj ((sigOf i hi).symm t) := by
          by_contra hne
          have h0 : pHat ⟨i, t⟩ * BH ⟨i, t⟩ ⟨j, tj⟩ = 0 := by
            rw [hprod, ite_eq_right hne, mul_zero]
          have := mul_pos (hpHat_pos ⟨i, t⟩) hpos
          linarith
        rw [hprod, ite_eq_left hteq, hbase]
        have h1 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin ≤ c i * Γ i j :=
          mul_le_mul hc_ge hΓ_ge (le_of_lt hγmin_pos) (le_of_lt (hc_pos i))
        have h2 : (γmin ^ (Fintype.card N - 1) / (Fintype.card N : ℝ)) * γmin * ρmin ≤
            c i * Γ i j * ρ i1 ((sigOf i hi).symm t) :=
          mul_le_mul h1 (hρmin i1 _) (le_of_lt hρmin_pos) (le_of_lt (mul_pos (hc_pos i) hΓ_pos))
        exact mul_le_mul h2 hδ_le (le_of_lt hδ_pos)
          (le_of_lt (mul_pos (mul_pos (hc_pos i) hΓ_pos) (hρ.pos i1 _)))
  -- Step 4: Self-contained proof of Lemma 4 (perturbation of interim beliefs and B)
  have hΔ_sum_bound : ∀ (i : N) (t : T i),
      ∑ θ : Θ, |piTheta ρ η i t θ - piTheta ρ ηH i t θ| ≤
        4 * (Fintype.card Θ : ℝ) * ε / ρmin := by
    intro i t
    by_cases hi : i = i1
    · subst hi
      simp_rw [hpiThetaH_self t, sub_self, abs_zero]
      simp only [Finset.sum_const_zero]
      positivity
    · let θt : Θ := (sigOf i hi).symm t
      have ht_eq : t = sigOf i hi θt := (Equiv.apply_symm_apply _ _).symm
      have hη_high : 1 - ε ≤ η i θt t := by rw [ht_eq]; exact (noisy i hi).high θt
      have hη_low : ∀ θ' : Θ, θ' ≠ θt → η i θ' t ≤ ε := by
        intro θ' hne; rw [ht_eq]; exact (noisy i hi).low θt θ' hne
      have hmu_ge : ρmin / 2 ≤ sigMarginal ρ η i t := by
        have : (1 : ℝ) / 2 ≤ 1 - ε := by linarith
        calc ρmin / 2 ≤ (1 - ε) * ρmin := by nlinarith
          _ ≤ η i θt t * ρ i θt :=
              mul_le_mul hη_high (hρmin i θt) (le_of_lt hρmin_pos) (by linarith)
          _ ≤ ∑ θ' : Θ, η i θ' t * ρ i θ' :=
              Finset.single_le_sum
                (fun θ' _ => mul_nonneg (hη.nonneg i θ' t) (le_of_lt (hρ.pos i θ')))
                (Finset.mem_univ θt)
      have hmu_pos : 0 < sigMarginal ρ η i t := lt_of_lt_of_le (by positivity) hmu_ge
      have hpi_nn : ∀ θ' : Θ, 0 ≤ piTheta ρ η i t θ' := fun θ' =>
        div_nonneg (mul_nonneg (hη.nonneg i θ' t) (le_of_lt (hρ.pos i θ'))) (le_of_lt hmu_pos)
      have hpi_sum1 : ∑ θ' : Θ, piTheta ρ η i t θ' = 1 := by
        simp only [piTheta]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hmu_pos)
      have hpi_le_other : ∀ θ' : Θ, θ' ≠ θt → piTheta ρ η i t θ' ≤ 2 * ε / ρmin := by
        intro θ' hne
        have hρ_le1' : ρ i θ' ≤ 1 := by
          calc ρ i θ' ≤ ∑ θ'' : Θ, ρ i θ'' :=
                Finset.single_le_sum (fun θ'' _ => le_of_lt (hρ.pos i θ'')) (Finset.mem_univ θ')
            _ = 1 := hρ.sum_one i
        have hnum : η i θ' t * ρ i θ' ≤ ε := by
          calc η i θ' t * ρ i θ' ≤ ε * 1 :=
                mul_le_mul (hη_low θ' hne) hρ_le1' (le_of_lt (hρ.pos i θ')) (le_of_lt hε_pos)
            _ = ε := mul_one ε
        calc piTheta ρ η i t θ' = η i θ' t * ρ i θ' / sigMarginal ρ η i t := rfl
          _ ≤ ε / (ρmin / 2) := div_le_div₀ (le_of_lt hε_pos) hnum (by positivity) hmu_ge
          _ = 2 * ε / ρmin := by ring
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun θ' => |piTheta ρ η i t θ' - piTheta ρ ηH i t θ'|) (Finset.mem_univ θt)
      have hother_sum : ∑ θ' ∈ Finset.univ.erase θt, |piTheta ρ η i t θ' - piTheta ρ ηH i t θ'| =
          ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ' := by
        refine Finset.sum_congr rfl (fun θ' hθ' => ?_)
        rw [piTheta_etaHat_other i1 ρ hρ η sigOf hi, ite_eq_right (Finset.ne_of_mem_erase hθ'),
            sub_zero, abs_of_nonneg (hpi_nn θ')]
      have hself_eq : |piTheta ρ η i t θt - piTheta ρ ηH i t θt| =
          ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ' := by
        rw [piTheta_etaHat_other i1 ρ hρ η sigOf hi, ite_eq_left rfl]
        have hsp := Finset.add_sum_erase Finset.univ (fun θ' => piTheta ρ η i t θ') (Finset.mem_univ θt)
        have hnn : 0 ≤ ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ' :=
          Finset.sum_nonneg (fun θ' _ => hpi_nn θ')
        rw [abs_of_nonpos (by linarith)]; linarith
      have hrest : ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ' ≤
          (Fintype.card Θ : ℝ) * (2 * ε / ρmin) := by
        calc ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ'
            ≤ ∑ _θ' ∈ Finset.univ.erase θt, (2 * ε / ρmin) :=
              Finset.sum_le_sum (fun θ' hθ' => hpi_le_other θ' (Finset.ne_of_mem_erase hθ'))
          _ = ((Finset.univ.erase θt).card : ℝ) * (2 * ε / ρmin) := by simp
          _ ≤ (Fintype.card Θ : ℝ) * (2 * ε / ρmin) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_erase_le.trans (by rw [Finset.card_univ]))
      have hsum_eq : ∑ θ' : Θ, |piTheta ρ η i t θ' - piTheta ρ ηH i t θ'| =
          2 * ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ' := by
        rw [← hsplit, hself_eq, hother_sum]; ring
      rw [hsum_eq]
      calc 2 * ∑ θ' ∈ Finset.univ.erase θt, piTheta ρ η i t θ'
          ≤ 2 * ((Fintype.card Θ : ℝ) * (2 * ε / ρmin)) := by linarith
        _ = 4 * (Fintype.card Θ : ℝ) * ε / ρmin := by ring
  have hH_bound : ∀ (j : N) (θ : Θ) (tj : T j), |η j θ tj - ηH j θ tj| ≤ ε := by
    intro j θ tj
    by_cases hj : j = i1
    · subst hj
      rw [hηH_self θ tj, sub_self, abs_zero]
      exact le_of_lt hε_pos
    · let θt : Θ := (sigOf j hj).symm tj
      have htj_eq : tj = sigOf j hj θt := (Equiv.apply_symm_apply _ _).symm
      simp only [ηH, etaHat, dite_eq_right hj]
      by_cases hθ : θ = θt
      · rw [hθ, ite_eq_left htj_eq]
        have h1 : 1 - ε ≤ η j θt tj := by rw [htj_eq]; exact (noisy j hj).high θt
        have h2 : η j θt tj ≤ 1 := by
          calc η j θt tj ≤ ∑ t' : T j, η j θt t' :=
                Finset.single_le_sum (fun t' _ => hη.nonneg j θt t') (Finset.mem_univ tj)
            _ = 1 := hη.sum_one j θt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hne_tj : tj ≠ sigOf j hj θ := by
          intro h; apply hθ
          exact ((sigOf j hj).injective (htj_eq.symm.trans h)).symm
        rw [ite_eq_right hne_tj, sub_zero, abs_of_nonneg (hη.nonneg j θ tj)]
        rw [htj_eq]; exact (noisy j hj).low θt θ hθ
  have hcardS_ge2 : (2 : ℝ) ≤ (Fintype.card (Sig T) : ℝ) := by
    have hne_i : ∃ j0 : N, j0 ≠ i1 := by
      by_contra hall; push Not at hall
      have := hΓ.row_sum i1
      have hzero : ∀ j : N, Γ i1 j = 0 := fun j => by rw [hall j, hΓ.diag_zero]
      simp [hzero] at this
    rcases hne_i with ⟨j0, hj0⟩
    haveI : Nonempty Θ := by
      by_contra h; haveI := not_nonempty_iff.mp h
      have := hρ.sum_one i1; simp at this
    haveI : Nonempty (T i1) := by
      by_contra h; haveI := not_nonempty_iff.mp h
      have := hη.sum_one i1 (Classical.arbitrary Θ); simp at this
    haveI : Nonempty (T j0) := by
      by_contra h; haveI := not_nonempty_iff.mp h
      have := hη.sum_one j0 (Classical.arbitrary Θ); simp at this
    have h1 : (⟨i1, Classical.arbitrary (T i1)⟩ : Sig T) ≠
        ⟨j0, Classical.arbitrary (T j0)⟩ := fun h => hj0 (congrArg Sigma.fst h).symm
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨_, _, h1⟩
  have hpiSig_bound : ∀ (i : N) (t : T i) (j : N) (tj : T j),
      |piSig ρ η i t j tj - piSig ρ ηH i t j tj| ≤
        4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin := by
    intro i t j tj
    have hρ_le1 : ρmin ≤ 1 := by
      haveI : Nonempty Θ := by
        by_contra h; haveI := not_nonempty_iff.mp h
        have := hρ.sum_one i1; simp at this
      calc ρmin ≤ ρ i1 (Classical.arbitrary Θ) := hρmin i1 _
        _ ≤ ∑ θ : Θ, ρ i1 θ :=
            Finset.single_le_sum (fun θ _ => le_of_lt (hρ.pos i1 θ)) (Finset.mem_univ _)
        _ = 1 := hρ.sum_one i1
    have htri : |piSig ρ η i t j tj - piSig ρ ηH i t j tj| ≤
        ∑ θ : Θ, (|piTheta ρ η i t θ - piTheta ρ ηH i t θ| + |η j θ tj - ηH j θ tj|) := by
      simp only [piSig]
      rw [← Finset.sum_sub_distrib]
      calc |∑ θ : Θ, (η j θ tj * piTheta ρ η i t θ - ηH j θ tj * piTheta ρ ηH i t θ)|
          ≤ ∑ θ : Θ, |η j θ tj * piTheta ρ η i t θ - ηH j θ tj * piTheta ρ ηH i t θ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ : Θ, (|piTheta ρ η i t θ - piTheta ρ ηH i t θ| + |η j θ tj - ηH j θ tj|) := by
            refine Finset.sum_le_sum (fun θ _ => ?_)
            have hη_le1 : η j θ tj ≤ 1 := by
              calc η j θ tj ≤ ∑ t' : T j, η j θ t' :=
                    Finset.single_le_sum (fun t' _ => hη.nonneg j θ t') (Finset.mem_univ tj)
                _ = 1 := hη.sum_one j θ
            have hpiH_le1 : piTheta ρ ηH i t θ ≤ 1 := by
              by_cases hi : i = i1
              · subst hi
                rw [hpiThetaH_self t θ]
                have hmup := hmu1_pos t
                have hnum : η i θ t * ρ i θ ≤ sigMarginal ρ η i t :=
                  Finset.single_le_sum
                    (fun θ' _ => mul_nonneg (hη.nonneg i θ' t) (le_of_lt (hρ.pos i θ')))
                    (Finset.mem_univ θ)
                exact (div_le_one hmup).mpr hnum
              · rw [piTheta_etaHat_other i1 ρ hρ η sigOf hi]
                split_ifs <;> norm_num
            have hpiH_nn : 0 ≤ piTheta ρ ηH i t θ := by
              refine div_nonneg (mul_nonneg (hηH.nonneg i θ t) (le_of_lt (hρ.pos i θ))) ?_
              exact Finset.sum_nonneg (fun θ' _ => mul_nonneg (hηH.nonneg i θ' t) (le_of_lt (hρ.pos i θ')))
            calc |η j θ tj * piTheta ρ η i t θ - ηH j θ tj * piTheta ρ ηH i t θ|
                = |η j θ tj * (piTheta ρ η i t θ - piTheta ρ ηH i t θ) +
                    (η j θ tj - ηH j θ tj) * piTheta ρ ηH i t θ| := by ring_nf
              _ ≤ |η j θ tj * (piTheta ρ η i t θ - piTheta ρ ηH i t θ)| +
                    |(η j θ tj - ηH j θ tj) * piTheta ρ ηH i t θ| := abs_add_le _ _
              _ = η j θ tj * |piTheta ρ η i t θ - piTheta ρ ηH i t θ| +
                    |η j θ tj - ηH j θ tj| * piTheta ρ ηH i t θ := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hη.nonneg j θ tj), abs_of_nonneg hpiH_nn]
              _ ≤ 1 * |piTheta ρ η i t θ - piTheta ρ ηH i t θ| +
                    |η j θ tj - ηH j θ tj| * 1 := by
                  gcongr
              _ = |piTheta ρ η i t θ - piTheta ρ ηH i t θ| + |η j θ tj - ηH j θ tj| := by ring
    have hsum_H : ∑ θ : Θ, |η j θ tj - ηH j θ tj| ≤ (Fintype.card Θ : ℝ) * ε := by
      calc ∑ θ : Θ, |η j θ tj - ηH j θ tj|
          ≤ ∑ _θ : Θ, ε := Finset.sum_le_sum (fun θ _ => hH_bound j θ tj)
        _ = (Fintype.card Θ : ℝ) * ε := by simp
    have h1 : (Fintype.card Θ : ℝ) * ε ≤ (Fintype.card Θ : ℝ) * ε / ρmin := by
      rw [le_div_iff₀ hρmin_pos]
      nlinarith [show (0 : ℝ) ≤ (Fintype.card Θ : ℝ) * ε by positivity]
    calc |piSig ρ η i t j tj - piSig ρ ηH i t j tj|
        ≤ ∑ θ : Θ, |piTheta ρ η i t θ - piTheta ρ ηH i t θ| +
            ∑ θ : Θ, |η j θ tj - ηH j θ tj| := by
          rwa [Finset.sum_add_distrib] at htri
      _ ≤ 4 * (Fintype.card Θ : ℝ) * ε / ρmin + (Fintype.card Θ : ℝ) * ε / ρmin := by
          linarith [hΔ_sum_bound i t]
      _ = 5 * (Fintype.card Θ : ℝ) * ε / ρmin := by ring
      _ ≤ 4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hρmin_pos)
          have hpos : 0 ≤ (Fintype.card Θ : ℝ) * ε := by positivity
          nlinarith
  -- Step 5: Row-sum bound on |E| = |B - BH|
  let E : Sig T → Sig T → ℝ := fun u v => B u v - BH u v
  let e : ℝ := 4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 * ε / ρmin
  have he_nn : 0 ≤ e := by positivity
  have he : ∀ u : Sig T, ∑ v : Sig T, |E u v| ≤ e := by
    intro ⟨i, t⟩
    calc ∑ v : Sig T, |E ⟨i, t⟩ v|
        ≤ ∑ _v : Sig T, (4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin) := by
          refine Finset.sum_le_sum (fun ⟨j, tj⟩ _ => ?_)
          simp only [E, B, BH, Bmat]
          rw [← mul_sub, abs_mul, abs_of_nonneg (hΓ.nonneg i j)]
          have hγ_le1 : Γ i j ≤ 1 := by
            calc Γ i j ≤ ∑ j' : N, Γ i j' :=
                  Finset.single_le_sum (fun j' _ => hΓ.nonneg i j') (Finset.mem_univ j)
              _ = 1 := hΓ.row_sum i
          calc Γ i j * |piSig ρ η i t j tj - piSig ρ ηH i t j tj|
              ≤ 1 * (4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin) :=
                mul_le_mul hγ_le1 (hpiSig_bound i t j tj) (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
      _ = (Fintype.card (Sig T) : ℝ) *
            (4 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin) := by simp
      _ = e := by simp only [e]; ring
  -- Step 6: Apply Lemma P directly to x(s) = p(s) / pHat(s)
  have hpeq : ∀ v : Sig T, ∑ u : Sig T, p u * (BH u v + E u v) = p v := by
    intro v
    have : ∀ u : Sig T, BH u v + E u v = B u v := fun u => by simp only [E]; ring
    simp_rw [this]
    exact hp.2 v
  have hP_bound : ∀ s : Sig T, |p s / pHat s - 1| ≤
      4 * (Fintype.card N : ℝ) * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 *
        ((Fintype.card (Sig T) : ℝ) - 1) / (γmin ^ Fintype.card N * ρmin ^ 2) * (ε / δ) := by
    intro s
    have hlem := lemma_P BH E pHat p α₀ e hBH_rs.1 hBH_rs.2 hBhat_irr hpHat_pos hpHat_stat
      hα₀_pos hα₀ hp.1 hpeq he_nn he s
    calc |p s / pHat s - 1| ≤ ((Fintype.card (Sig T) : ℝ) - 1) * e / α₀ := hlem
      _ = 4 * (Fintype.card N : ℝ) * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 *
            ((Fintype.card (Sig T) : ℝ) - 1) / (γmin ^ Fintype.card N * ρmin ^ 2) * (ε / δ) := by
          simp only [e, α₀]
          have h1 : γmin ≠ 0 := ne_of_gt hγmin_pos
          have h2 : ρmin ≠ 0 := ne_of_gt hρmin_pos
          have h3 : δ ≠ 0 := ne_of_gt hδ_pos
          have h4 : (Fintype.card N : ℝ) ≠ 0 := ne_of_gt hN_pos
          field_simp [h1, h2, h3, h4]
  -- Step 7: consensusExp ρ ηH pHat y = priorExp ρ i1 y
  have hcons_hat : consensusExp ρ ηH pHat y = priorExp ρ i1 y := by
    simp only [consensusExp]
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : N, ∑ t : T i, pHat ⟨i, t⟩ * interimExp ρ ηH y ⟨i, t⟩ =
        c i * priorExp ρ i1 y := by
      intro i
      by_cases hi : i = i1
      · subst hi
        have hterm : ∀ t : T i, pHat ⟨i, t⟩ * interimExp ρ ηH y ⟨i, t⟩ =
            c i * ∑ θ : Θ, η i θ t * (ρ i θ * y θ) := by
          intro t
          have hmu_ne : sigMarginal ρ η i t ≠ 0 := ne_of_gt (hmu1_pos t)
          simp only [pHat, dite_eq_left rfl, interimExp, hpiThetaH_self t]
          simp only [piTheta]
          calc c i * sigMarginal ρ η i t * ∑ θ : Θ, η i θ t * ρ i θ / sigMarginal ρ η i t * y θ
              = c i * ∑ θ : Θ, sigMarginal ρ η i t * (η i θ t * ρ i θ / sigMarginal ρ η i t * y θ) := by
                rw [mul_assoc, Finset.mul_sum]
            _ = c i * ∑ θ : Θ, η i θ t * (ρ i θ * y θ) := by
                congr 1; refine Finset.sum_congr rfl (fun θ _ => ?_)
                rw [← mul_assoc, mul_div_cancel₀ _ hmu_ne]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        simp only [priorExp]
        refine Finset.sum_congr rfl (fun θ _ => ?_)
        rw [← Finset.sum_mul, hη.sum_one i θ, one_mul]
      · simp only [pHat, dif_neg hi, interimExp, ηH,
          piTheta_etaHat_other i1 ρ hρ η sigOf hi]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        calc ∑ t : T i, c i * ρ i1 ((sigOf i hi).symm t) * y ((sigOf i hi).symm t)
            = c i * ∑ t : T i, ρ i1 ((sigOf i hi).symm t) * y ((sigOf i hi).symm t) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
          _ = c i * priorExp ρ i1 y := by
              congr 1
              exact Equiv.sum_comp (sigOf i hi).symm (fun θ => ρ i1 θ * y θ)
    simp_rw [hinner]
    rw [← Finset.sum_mul, hc_stat.1.2, one_mul]
  -- Step 8: Combine both terms of consensusExp ρ η p y - consensusExp ρ ηH pHat y
  rw [← hcons_hat]
  have hsplit : consensusExp ρ η p y - consensusExp ρ ηH pHat y =
      ∑ s : Sig T, (p s - pHat s) * interimExp ρ ηH y s +
      ∑ s : Sig T, p s * (interimExp ρ η y s - interimExp ρ ηH y s) := by
    simp only [consensusExp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hsplit]
  have hIhat_le : ∀ s : Sig T, |interimExp ρ ηH y s| ≤ ymax := by
    intro ⟨i, t⟩
    simp only [interimExp]
    have hpiH_nn : ∀ θ : Θ, 0 ≤ piTheta ρ ηH i t θ := fun θ =>
      div_nonneg (mul_nonneg (hηH.nonneg i θ t) (le_of_lt (hρ.pos i θ)))
        (Finset.sum_nonneg (fun θ' _ => mul_nonneg (hηH.nonneg i θ' t) (le_of_lt (hρ.pos i θ'))))
    have hpiH_sum : ∑ θ : Θ, piTheta ρ ηH i t θ = 1 := by
      by_cases hi : i = i1
      · subst hi
        simp_rw [hpiThetaH_self t, piTheta]
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt (hmu1_pos t))
      · have hpt : ∀ θ : Θ, piTheta ρ ηH i t θ = if θ = (sigOf i hi).symm t then 1 else 0 :=
          piTheta_etaHat_other i1 ρ hρ η sigOf hi t
        simp_rw [hpt]
        simp
    calc |∑ θ : Θ, piTheta ρ ηH i t θ * y θ|
        ≤ ∑ θ : Θ, |piTheta ρ ηH i t θ * y θ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ θ : Θ, piTheta ρ ηH i t θ * |y θ| :=
          Finset.sum_congr rfl (fun θ _ => by rw [abs_mul, abs_of_nonneg (hpiH_nn θ)])
      _ ≤ ∑ θ : Θ, piTheta ρ ηH i t θ * ymax :=
          Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left (hy θ) (hpiH_nn θ))
      _ = ymax := by rw [← Finset.sum_mul, hpiH_sum, one_mul]
  let C1 : ℝ := 4 * (Fintype.card N : ℝ) * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 *
    ((Fintype.card (Sig T) : ℝ) - 1) / (γmin ^ Fintype.card N * ρmin ^ 2)
  have hC1_nn : 0 ≤ C1 := by
    have hΘ_ne : Nonempty Θ := by
      by_contra h; haveI := not_nonempty_iff.mp h
      have := hρ.sum_one i1; simp at this
    have hTi_ne : Nonempty (T i1) := by
      by_contra h; haveI := not_nonempty_iff.mp h
      have := hη.sum_one i1 (Classical.arbitrary Θ); simp at this
    have hcardS_ge1 : (1 : ℝ) ≤ (Fintype.card (Sig T) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨i1, Classical.arbitrary (T i1)⟩ : Sig T)⟩
    have hsub : 0 ≤ (Fintype.card (Sig T) : ℝ) - 1 := by linarith
    positivity
  have hterm1 : |∑ s : Sig T, (p s - pHat s) * interimExp ρ ηH y s| ≤ C1 * ymax * (ε / δ) := by
    calc |∑ s : Sig T, (p s - pHat s) * interimExp ρ ηH y s|
        ≤ ∑ s : Sig T, |(p s - pHat s) * interimExp ρ ηH y s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Sig T, |p s / pHat s - 1| * pHat s * |interimExp ρ ηH y s| := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hp_ne : pHat s ≠ 0 := ne_of_gt (hpHat_pos s)
          have hsub : p s - pHat s = (p s / pHat s - 1) * pHat s := by field_simp [hp_ne]
          rw [abs_mul, hsub, abs_mul, abs_of_pos (hpHat_pos s)]
      _ ≤ ∑ s : Sig T, (C1 * (ε / δ)) * pHat s * ymax := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          have h1 : |p s / pHat s - 1| * pHat s ≤ (C1 * (ε / δ)) * pHat s :=
            mul_le_mul_of_nonneg_right (hP_bound s) (le_of_lt (hpHat_pos s))
          exact mul_le_mul h1 (hIhat_le s) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hC1_nn (div_nonneg (le_of_lt hε_pos) (le_of_lt hδ_pos)))
              (le_of_lt (hpHat_pos s)))
      _ = (C1 * (ε / δ)) * (∑ s : Sig T, pHat s) * ymax := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = C1 * ymax * (ε / δ) := by rw [hpHat_prob.2, mul_one]; ring
  have hterm2 : |∑ s : Sig T, p s * (interimExp ρ η y s - interimExp ρ ηH y s)| ≤
      2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ymax * (ε / δ) := by
    have hIdiff : ∀ s : Sig T, |interimExp ρ η y s - interimExp ρ ηH y s| ≤
        2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ymax * (ε / δ) := by
      intro ⟨i, t⟩
      have hcardS_ge1 : (1 : ℝ) ≤ (Fintype.card (Sig T) : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨i, t⟩ : Sig T)⟩
      have hε_le : ε ≤ ε / δ := by
        rw [le_div_iff₀ hδ_pos]; nlinarith
      calc |interimExp ρ η y ⟨i, t⟩ - interimExp ρ ηH y ⟨i, t⟩|
          = |∑ θ : Θ, (piTheta ρ η i t θ - piTheta ρ ηH i t θ) * y θ| := by
            simp only [interimExp, ← Finset.sum_sub_distrib, sub_mul]
        _ ≤ ∑ θ : Θ, |(piTheta ρ η i t θ - piTheta ρ ηH i t θ) * y θ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ : Θ, |piTheta ρ η i t θ - piTheta ρ ηH i t θ| * ymax :=
            Finset.sum_le_sum (fun θ _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy θ) (abs_nonneg _))
        _ = (∑ θ : Θ, |piTheta ρ η i t θ - piTheta ρ ηH i t θ|) * ymax :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * (Fintype.card Θ : ℝ) * ε / ρmin) * ymax :=
            mul_le_mul_of_nonneg_right (hΔ_sum_bound i t) hymax_nonneg
        _ ≤ 2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ymax * (ε / δ) := by
            have h1 : 4 * (Fintype.card Θ : ℝ) * ε / ρmin ≤
                2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * (ε / δ) := by
              have h2 : 4 * (Fintype.card Θ : ℝ) * ε / ρmin ≤
                  2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hρmin_pos)
                have hpos : 0 ≤ (Fintype.card Θ : ℝ) * ε := by positivity
                nlinarith
              calc 4 * (Fintype.card Θ : ℝ) * ε / ρmin
                  ≤ 2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) * ε / ρmin := h2
                _ = 2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ε := by ring
                _ ≤ 2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * (ε / δ) :=
                    mul_le_mul_of_nonneg_left hε_le (by positivity)
            calc (4 * (Fintype.card Θ : ℝ) * ε / ρmin) * ymax
                ≤ (2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * (ε / δ)) * ymax :=
                  mul_le_mul_of_nonneg_right h1 hymax_nonneg
              _ = _ := by ring
    calc |∑ s : Sig T, p s * (interimExp ρ η y s - interimExp ρ ηH y s)|
        ≤ ∑ s : Sig T, |p s * (interimExp ρ η y s - interimExp ρ ηH y s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Sig T, p s * |interimExp ρ η y s - interimExp ρ ηH y s| :=
          Finset.sum_congr rfl (fun s _ => by rw [abs_mul, abs_of_nonneg (hp.1.1 s)])
      _ ≤ ∑ s : Sig T, p s *
            (2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ymax * (ε / δ)) :=
          Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hIdiff s) (hp.1.1 s))
      _ = _ := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  calc |∑ s : Sig T, (p s - pHat s) * interimExp ρ ηH y s +
          ∑ s : Sig T, p s * (interimExp ρ η y s - interimExp ρ ηH y s)|
      ≤ |∑ s : Sig T, (p s - pHat s) * interimExp ρ ηH y s| +
          |∑ s : Sig T, p s * (interimExp ρ η y s - interimExp ρ ηH y s)| := abs_add_le _ _
    _ ≤ C1 * ymax * (ε / δ) +
          2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin * ymax * (ε / δ) :=
        add_le_add hterm1 hterm2
    _ = _ := by simp only [C1]; ring

/-- **Corollary (all-agents `δ` reading).**
If `δ` is instead taken to be the minimum nonzero value of `η i θ t` over *all* agents `i ∈ N`
(the literal subscript on p. 37 of arXiv:2009.13802v1), the exact same bound holds because
`∀ θ t, 0 < η i1 θ t → δ ≤ η i1 θ t` is implied immediately. -/
theorem weaker_priors_eps_over_delta_all_agents
    {N Θ : Type*} {T : N → Type*}
    [Fintype N] [DecidableEq N] [Fintype Θ] [DecidableEq Θ]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (i1 : N)
    (Γ : N → N → ℝ) (ρ : N → Θ → ℝ) (η : (i : N) → Θ → T i → ℝ)
    (hΓ : IsNetwork Γ)
    (hρ : IsFullSupportPriors ρ)
    (hη : IsSignalStructure η)
    (ε δ γmin ρmin : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδ_all : ∀ i θ t, 0 < η i θ t → δ ≤ η i θ t)
    (hγmin_pos : 0 < γmin) (hγmin_le : γmin ≤ 1)
    (hγmin : ∀ i j, 0 < Γ i j → γmin ≤ Γ i j)
    (hρmin_pos : 0 < ρmin)
    (hρmin : ∀ i θ, ρmin ≤ ρ i θ)
    (noisy : (i : N) → (hi : i ≠ i1) → IsEpsNoisy (η i) ε)
    (hBhat_irr : IsIrreducible (Bmat Γ ρ (etaHat i1 η (fun i hi => (noisy i hi).sigOf))))
    (p : Sig T → ℝ) (hp : IsStationary (Bmat Γ ρ η) p)
    (y : Θ → ℝ) (ymax : ℝ) (hymax_nonneg : 0 ≤ ymax) (hy : ∀ θ, |y θ| ≤ ymax) :
    |consensusExp ρ η p y - priorExp ρ i1 y| ≤
      (4 * (Fintype.card N : ℝ) * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) ^ 2 *
          ((Fintype.card (Sig T) : ℝ) - 1) / (γmin ^ Fintype.card N * ρmin ^ 2) +
        2 * (Fintype.card Θ : ℝ) * (Fintype.card (Sig T) : ℝ) / ρmin) * ymax * (ε / δ) :=
  weaker_priors_eps_over_delta i1 Γ ρ η hΓ hρ hη ε δ γmin ρmin
    hε_pos hε_lt hδ_pos hδ_le (hδ_all i1) hγmin_pos hγmin_le hγmin
    hρmin_pos hρmin noisy hBhat_irr p hp y ymax hymax_nonneg hy

/-- **Non-vacuity example:** 2 agents (`Fin 2`), 2 states (`Fin 2`), 2 signals per agent,
complete network `Γ = [[0, 1], [1, 0]]`, uniform priors `ρ = 1/2`,
`η 0 = [[1, 0], [1/2, 1/2]]` (non-full-support, `δ = 1/2`),
`η 1 = [[3/4, 1/4], [1/4, 3/4]]` (`ε = 1/4`-noisy). All hypotheses of
`weaker_priors_eps_over_delta` are jointly satisfied. -/
theorem example_satisfies_hypotheses :
    ∃ (Γ : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → Fin 2 → ℝ) (η : (i : Fin 2) → Fin 2 → Fin 2 → ℝ)
      (noisy : (i : Fin 2) → (hi : i ≠ 0) → IsEpsNoisy (η i) (1 / 4 : ℝ))
      (p : Sig (fun _ : Fin 2 => Fin 2) → ℝ),
      IsNetwork Γ ∧ IsFullSupportPriors ρ ∧ IsSignalStructure η ∧
      (∀ θ t, 0 < η 0 θ t → (1 / 2 : ℝ) ≤ η 0 θ t) ∧
      (∀ i j, 0 < Γ i j → (1 : ℝ) ≤ Γ i j) ∧
      (∀ i θ, (1 / 2 : ℝ) ≤ ρ i θ) ∧
      IsIrreducible (Bmat Γ ρ (etaHat 0 η (fun i hi => (noisy i hi).sigOf))) ∧
      IsStationary (Bmat Γ ρ η) p := by
  let Γ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  let ρ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
  let η : (i : Fin 2) → Fin 2 → Fin 2 → ℝ := fun i θ t =>
    if i = 0 then
      if θ = 0 then (if t = 0 then 1 else 0) else 1 / 2
    else
      if θ = t then 3 / 4 else 1 / 4
  let noisy : (i : Fin 2) → (hi : i ≠ 0) → IsEpsNoisy (η i) (1 / 4 : ℝ) := fun i hi =>
    { sigOf := Equiv.refl (Fin 2)
      high := fun θ => by fin_cases i <;> fin_cases θ <;> simp [η] at hi ⊢ <;> norm_num
      low := fun θ θ' hne => by
        fin_cases i <;> fin_cases θ <;> fin_cases θ' <;> simp [η] at hi hne ⊢ <;> norm_num }
  have hΓ : IsNetwork Γ :=
    { nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp [Γ]
      row_sum := fun i => by fin_cases i <;> simp [Γ, Fin.sum_univ_two]
      diag_zero := fun i => by simp [Γ] }
  have hρ : IsFullSupportPriors ρ :=
    { pos := fun _ _ => by norm_num [ρ]
      sum_one := fun _ => by simp [ρ] }
  have hη : IsSignalStructure η :=
    { nonneg := fun i θ t => by fin_cases i <;> fin_cases θ <;> fin_cases t <;> simp [η] <;> norm_num
      sum_one := fun i θ => by fin_cases i <;> fin_cases θ <;> simp [η, Fin.sum_univ_two] <;> norm_num }
  have hδ : ∀ θ t, 0 < η 0 θ t → (1 / 2 : ℝ) ≤ η 0 θ t := by
    intro θ t hpos; fin_cases θ <;> fin_cases t <;> simp [η] at hpos ⊢ <;> norm_num
  have hγ : ∀ i j, 0 < Γ i j → (1 : ℝ) ≤ Γ i j := by
    intro i j hpos; fin_cases i <;> fin_cases j <;> simp [Γ] at hpos ⊢
  have hρmin : ∀ i θ, (1 / 2 : ℝ) ≤ ρ i θ := fun _ _ => le_rfl
  let sigOf : (i : Fin 2) → i ≠ 0 → Fin 2 ≃ Fin 2 := fun i hi => (noisy i hi).sigOf
  have hBhat_irr : IsIrreducible (Bmat Γ ρ (etaHat 0 η sigOf)) := by
    -- Positive edges form a connected bipartite graph:
    -- (0,0) ↔ (1,0), (0,0) ↔ (1,1), (0,1) ↔ (1,1).
    have he : ∀ (u v : Sig (fun _ : Fin 2 => Fin 2)),
        ((u = ⟨0, 0⟩ ∧ v = ⟨1, 0⟩) ∨ (u = ⟨1, 0⟩ ∧ v = ⟨0, 0⟩) ∨
         (u = ⟨0, 0⟩ ∧ v = ⟨1, 1⟩) ∨ (u = ⟨1, 1⟩ ∧ v = ⟨0, 0⟩) ∨
         (u = ⟨0, 1⟩ ∧ v = ⟨1, 1⟩) ∨ (u = ⟨1, 1⟩ ∧ v = ⟨0, 1⟩)) →
        0 < Bmat Γ ρ (etaHat 0 η sigOf) u v := by
      intro u v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [Bmat, piSig, piTheta, sigMarginal, etaHat, Γ, ρ, η, sigOf, noisy, Fin.sum_univ_two]
    have step01 : ∀ (a b : Sig (fun _ : Fin 2 => Fin 2)),
        0 < Bmat Γ ρ (etaHat 0 η sigOf) a b → Reachable (Bmat Γ ρ (etaHat 0 η sigOf)) a b :=
      fun _ _ h => Relation.TransGen.single h
    intro u v
    have h00_10 := he ⟨0, 0⟩ ⟨1, 0⟩ (by simp)
    have h10_00 := he ⟨1, 0⟩ ⟨0, 0⟩ (by simp)
    have h00_11 := he ⟨0, 0⟩ ⟨1, 1⟩ (by simp)
    have h11_00 := he ⟨1, 1⟩ ⟨0, 0⟩ (by simp)
    have h01_11 := he ⟨0, 1⟩ ⟨1, 1⟩ (by simp)
    have h11_01 := he ⟨1, 1⟩ ⟨0, 1⟩ (by simp)
    have hto00 : ∀ a : Sig (fun _ : Fin 2 => Fin 2),
        Reachable (Bmat Γ ρ (etaHat 0 η sigOf)) a ⟨0, 0⟩ := by
      intro ⟨i, t⟩
      fin_cases i <;> fin_cases t
      · exact Relation.TransGen.tail (step01 _ _ h00_10) h10_00
      · exact Relation.TransGen.tail (step01 _ _ h01_11) h11_00
      · exact step01 _ _ h10_00
      · exact step01 _ _ h11_00
    have hfrom00 : ∀ b : Sig (fun _ : Fin 2 => Fin 2),
        Reachable (Bmat Γ ρ (etaHat 0 η sigOf)) ⟨0, 0⟩ b := by
      intro ⟨j, tj⟩
      fin_cases j <;> fin_cases tj
      · exact Relation.TransGen.tail (step01 _ _ h00_10) h10_00
      · exact Relation.TransGen.tail (step01 _ _ h00_11) h11_01
      · exact step01 _ _ h00_10
      · exact step01 _ _ h00_11
    exact Relation.TransGen.trans (hto00 u) (hfrom00 v)
  have hB_rs : IsRowStoch (Bmat Γ ρ η) := by
    refine ⟨?_, ?_⟩
    · intro ⟨i, t⟩ ⟨j, tj⟩
      have hΓnn : 0 ≤ Γ i j := hΓ.nonneg i j
      have hηnn : ∀ a b c, 0 ≤ η a b c := hη.nonneg
      have hmu_pos : 0 < sigMarginal ρ η i t := by
        fin_cases i <;> fin_cases t <;> norm_num [sigMarginal, ρ, η, Fin.sum_univ_two]
      refine mul_nonneg hΓnn (Finset.sum_nonneg (fun θ _ => mul_nonneg (hηnn j θ tj) ?_))
      exact div_nonneg (mul_nonneg (hηnn i θ t) (le_of_lt (hρ.pos i θ))) (le_of_lt hmu_pos)
    · intro ⟨i, t⟩
      fin_cases i <;> fin_cases t <;>
        norm_num [Bmat, piSig, piTheta, sigMarginal, Γ, ρ, η, Fintype.sum_sigma, Fin.sum_univ_two]
  obtain ⟨p, hp⟩ := exists_stationary (Bmat Γ ρ η) hB_rs
  exact ⟨Γ, ρ, η, noisy, p, hΓ, hρ, hη, hδ, hγ, hρmin, hBhat_irr, hp⟩

#print axioms weaker_priors_eps_over_delta
#print axioms weaker_priors_eps_over_delta_all_agents
#print axioms example_satisfies_hypotheses

end GolubMorrisWeakerPriors
