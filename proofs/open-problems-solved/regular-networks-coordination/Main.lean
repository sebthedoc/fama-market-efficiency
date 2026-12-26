import Mathlib

/-!
# Exact optimality of regular networks for coordination fails

Formalization of `PROOF.md`: for `N = 9`, `|E| = 18` (`K = 4`), there exist `0 < θ < 1/2`,
`β > 0`, and a connected irregular simple graph `H` on `Fin 9` with 18 edges whose stationary
probability of the all-ones profile strictly exceeds that of every 4-regular simple graph `R`
on `Fin 9`.

No `sorry`, no custom `axiom`, no `native_decide`.
-/

namespace RegularNetworksCoordination

open Finset

/-- Potential function from `CARD.md`:
`Φ_A(a) = (1/2) aᵀ A a - θ 1ᵀ A a + (θ/2) 1ᵀ A 1`
for a simple graph `G` on `Fin N` and action profile `a : Fin N → Bool` (`true` = 1, `false` = 0). -/
noncomputable def potential {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : ℝ) (a : Fin N → Bool) : ℝ :=
  let x : Fin N → ℝ := fun i => if a i then 1 else 0
  (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then x i * x j else 0)
    - θ * (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then x j else 0)
    + (θ / 2) * (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (1 : ℝ) else 0)

/-- Stationary probability `μ_G(a | β) = exp(β Φ_G(a)) / Σ_{a'} exp(β Φ_G(a'))`. -/
noncomputable def mu {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ β : ℝ) (a : Fin N → Bool) : ℝ :=
  Real.exp (β * potential G θ a) / ∑ a' : Fin N → Bool, Real.exp (β * potential G θ a')

/-! ### Section 1: Reduction to cut and volume -/

/-- Number of edges between `{i | a i = false}` and `{i | a i = true}`. -/
noncomputable def cutVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a : Fin N → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0

/-- Sum of degrees of vertices with `a i = false`. -/
noncomputable def volVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j ∧ a i = false then (1 : ℝ) else 0

/-- Partition function `Z_G(θ, β) = 1 / μ_G(1 | β)`. -/
noncomputable def ZVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ β : ℝ) : ℝ :=
  ∑ a : Fin N → Bool, Real.exp (-β * (cutVal G a / 2 + (1 / 2 - θ) * volVal G a))

lemma cutVal_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (a : Fin N → Bool) :
    0 ≤ cutVal G a := by
  unfold cutVal
  positivity

lemma volVal_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (a : Fin N → Bool) :
    0 ≤ volVal G a := by
  unfold volVal
  positivity

lemma ZVal_pos {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (θ β : ℝ) :
    0 < ZVal G θ β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, mem_univ _⟩

lemma potential_diff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : ℝ) (a : Fin N → Bool) :
    potential G θ (fun _ => true) - potential G θ a =
      cutVal G a / 2 + (1 / 2 - θ) * volVal G a := by
  have hsym : ∀ f : Fin N → Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then f i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then f j i else 0) := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj j i from fun h' => h h'.symm]
  have hvol_sym : volVal G a =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        if G.Adj i j then ((if a i then (0 : ℝ) else 1) + (if a j then (0 : ℝ) else 1)) else 0 := by
    have h1 : volVal G a =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (if a i then (0 : ℝ) else 1) else 0 := by
      unfold volVal
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      cases a i <;> by_cases h : G.Adj i j <;> simp [h]
    have h2 : volVal G a =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (if a j then (0 : ℝ) else 1) else 0 := by
      rw [h1]
      exact hsym (fun i _ => if a i then (0 : ℝ) else 1)
    have hadd : volVal G a + volVal G a =
        ∑ i : Fin N, ∑ j : Fin N,
          if G.Adj i j then ((if a i then (0 : ℝ) else 1) + (if a j then (0 : ℝ) else 1)) else 0 := by
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [h2]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    linarith
  have hsum_lin :
      ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) -
      ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (if a j then (1 : ℝ) else 0) else 0) =
      volVal G a := by
    rw [← Finset.sum_sub_distrib]
    have : ∑ i : Fin N, (∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) -
        ∑ j : Fin N, (if G.Adj i j then (if a j then (1 : ℝ) else 0) else 0)) =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (if a j then (0 : ℝ) else 1) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases a j <;> by_cases h : G.Adj i j <;> simp [h]
    rw [this, hsym (fun _ j => if a j then (0 : ℝ) else 1)]
    unfold volVal
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases a i <;> by_cases h : G.Adj i j <;> simp [h]
  unfold potential
  simp only [↓reduceIte, mul_one]
  have hdiff_eq :
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) -
        θ * ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) +
        θ / 2 * ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) -
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          (if G.Adj i j then (if a i then (1 : ℝ) else 0) * (if a j then (1 : ℝ) else 0) else 0) -
        θ * ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (if a j then (1 : ℝ) else 0) else 0) +
        θ / 2 * ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0)) =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) -
        ∑ i : Fin N, ∑ j : Fin N,
          (if G.Adj i j then (if a i then (1 : ℝ) else 0) * (if a j then (1 : ℝ) else 0) else 0)) -
      θ * volVal G a := by
    rw [← hsum_lin]; ring
  rw [hdiff_eq, hvol_sym]
  unfold cutVal
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · cases a i <;> cases a j <;> simp [h] <;> ring
  · simp [h]

lemma mu_allOnes_eq_inv_ZVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ β : ℝ) :
    mu G θ β (fun _ => true) = (ZVal G θ β)⁻¹ := by
  unfold mu ZVal
  have hpos : 0 < Real.exp (β * potential G θ (fun _ => true)) := Real.exp_pos _
  have hZ : ∑ a' : Fin N → Bool, Real.exp (β * potential G θ a') =
      Real.exp (β * potential G θ (fun _ => true)) *
        ∑ a' : Fin N → Bool, Real.exp (-β * (cutVal G a' / 2 + (1 / 2 - θ) * volVal G a')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Real.exp_add]
    congr 1
    rw [← potential_diff G θ a']
    ring
  rw [hZ, div_mul_eq_div_div, div_self hpos.ne', one_div]

/-- For every connected simple graph on at least 2 vertices and every `θ < 1/2`,
the all-ones profile is the unique maximiser of the potential. -/
theorem allOnes_unique_max {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hconn : G.Connected) {θ : ℝ} (hθ : θ < 1 / 2)
    (a : Fin N → Bool) (ha : a ≠ fun _ => true) :
    potential G θ a < potential G θ (fun _ => true) := by
  have hex : ∃ v : Fin N, a v = false := by
    by_contra hall
    push Not at hall
    apply ha; funext v
    cases h : a v
    · exact absurd h (hall v)
    · rfl
  obtain ⟨v, hv⟩ := hex
  have hex_u : ∃ u : Fin N, u ≠ v := by
    by_cases h0 : (⟨0, by omega⟩ : Fin N) = v
    · exact ⟨⟨1, by omega⟩, fun h => by
        have hv' := congr_arg Fin.val (h.trans h0.symm)
        simp at hv'⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨u, huv⟩ := hex_u
  obtain ⟨p⟩ := hconn.preconnected v u
  have hex_nbr : ∃ w : Fin N, G.Adj v w := by
    cases p with
    | nil => exact absurd rfl huv.symm
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  obtain ⟨w, hvw⟩ := hex_nbr
  have hvol_pos : 1 ≤ volVal G a := by
    unfold volVal
    have hterm : (1 : ℝ) ≤ ∑ j : Fin N, if G.Adj v j ∧ a v = false then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = (if G.Adj v w ∧ a v = false then (1 : ℝ) else 0) := by simp [hvw, hv]
        _ ≤ ∑ j : Fin N, if G.Adj v j ∧ a v = false then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j => if G.Adj v j ∧ a v = false then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> linarith) (mem_univ w)
    calc (1 : ℝ) ≤ ∑ j : Fin N, if G.Adj v j ∧ a v = false then (1 : ℝ) else 0 := hterm
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j ∧ a i = false then (1 : ℝ) else 0 :=
        Finset.single_le_sum
          (f := fun i => ∑ j : Fin N, if G.Adj i j ∧ a i = false then (1 : ℝ) else 0)
          (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> linarith) (mem_univ v)
  have hcut_nn : 0 ≤ cutVal G a := cutVal_nonneg G a
  have hdiff := potential_diff G θ a
  nlinarith

lemma sum_adj_eq_twice_edges {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
  have hdeg : ∀ i : Fin N,
      ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext j; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma volVal_le_twice_edges {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a : Fin N → Bool) :
    volVal G a ≤ 2 * (G.edgeFinset.card : ℝ) := by
  rw [← sum_adj_eq_twice_edges]
  unfold volVal
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : G.Adj i j
  · cases a i <;> simp [h]
  · simp [h]

/-! ### Section 2: Sign representation and moments of the cut -/

/-- Sign map: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

/-- `∑_a ∏_{i ∈ s} sgn (a i)` is `2^N` if `s = ∅` and `0` otherwise. -/
lemma sum_prod_sgn_eq {N : ℕ} (s : Finset (Fin N)) :
    ∑ a : Fin N → Bool, ∏ i ∈ s, sgn (a i) = if s = ∅ then (2 : ℝ) ^ N else 0 := by
  by_cases hs : s = ∅
  · subst hs
    simp [Fintype.card_pi]
  ring
  · rw [ite_eq_right hs]
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun a => Function.update a v (!a v)
    have hinv : Function.Involutive flip := by
      intro a; funext i
      by_cases hi : i = v
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hneg : ∀ a : Fin N → Bool,
        ∏ i ∈ s, sgn (flip a i) = -(∏ i ∈ s, sgn (a i)) := by
      intro a
      rw [← Finset.mul_prod_erase s _ hv, ← Finset.mul_prod_erase s _ hv]
      have hrest : ∏ i ∈ s.erase v, sgn (flip a i) = ∏ i ∈ s.erase v, sgn (a i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ v := (Finset.mem_erase.mp hi).1
        simp [flip, hne]
      rw [hrest]
      have hflipv : sgn (flip a v) = -sgn (a v) := by
        simp only [flip, Function.update_self]
        cases a v <;> norm_num [sgn]
      rw [hflipv, neg_mul]
    have hsum_eq : ∑ a : Fin N → Bool, ∏ i ∈ s, sgn (a i) =
        ∑ a : Fin N → Bool, ∏ i ∈ s, sgn (flip a i) :=
      (Equiv.sum_comp hinv.toPerm (fun a => ∏ i ∈ s, sgn (a i))).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

lemma prod_sgn_mul_symmDiff {N : ℕ} (A B : Finset (Fin N)) (a : Fin N → Bool) :
    (∏ i ∈ A, sgn (a i)) * (∏ i ∈ B, sgn (a i)) =
      ∏ i ∈ symmDiff A B, sgn (a i) := by
  have hAB : (A ∩ B) ∪ (A \ B) = A := by ext x; simp
  have hBA : (A ∩ B) ∪ (B \ A) = B := by ext x; simp; tauto
  have hd1 : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hd3 : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hprodA : ∏ i ∈ A, sgn (a i) =
      (∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ A \ B, sgn (a i)) := by
    rw [← Finset.prod_union hd1, hAB]
  have hprodB : ∏ i ∈ B, sgn (a i) =
      (∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ B \ A, sgn (a i)) := by
    rw [← Finset.prod_union hd2, hBA]
  have hsq : (∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ A ∩ B, sgn (a i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgn_mul_self (a i)
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [hprodA, hprodB, hsd, Finset.prod_union hd3]
  calc (∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ A \ B, sgn (a i)) *
        ((∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ B \ A, sgn (a i)))
      = ((∏ i ∈ A ∩ B, sgn (a i)) * (∏ i ∈ A ∩ B, sgn (a i))) *
        ((∏ i ∈ A \ B, sgn (a i)) * (∏ i ∈ B \ A, sgn (a i))) := by ring
    _ = (∏ i ∈ A \ B, sgn (a i)) * (∏ i ∈ B \ A, sgn (a i)) := by rw [hsq, one_mul]

/-- `X_G(a) = ∑_{e ∈ E(G)} ∏_{i ∈ e} sgn (a i)`. -/
noncomputable def XVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a : Fin N → Bool) : ℝ :=
  ∑ e ∈ G.edgeFinset, ∏ i ∈ e.toFinset, sgn (a i)

lemma cutVal_eq_sub_XVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (a : Fin N → Bool) :
    cutVal G a = ((G.edgeFinset.card : ℝ) - XVal G a) / 2 := by
  have hX : XVal G a =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        if G.Adj i j then sgn (a i) * sgn (a j) else 0 := by
    have h1 : ∑ e ∈ G.edgeFinset, 2 * (∏ i ∈ e.toFinset, sgn (a i)) =
        ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then sgn (a i) * sgn (a j) else 0 := by
      have hsym : ∀ e : Sym2 (Fin N), e ∈ G.edgeFinset →
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => s(p.1, p.2) = e),
            sgn (a p.1) * sgn (a p.2) =
          2 * ∏ i ∈ e.toFinset, sgn (a i) := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have hne : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
          have hfilt : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => s(p.1, p.2) = s(u, v)) =
              {(u, v), (v, u)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
              Prod.mk.injEq, Sym2.eq_iff]
          rw [hfilt, Finset.sum_pair (by intro h; exact hne (congr_arg Prod.fst h))]
          have htf : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_iff]
          rw [htf, Finset.prod_pair hne]
          ring
      calc ∑ e ∈ G.edgeFinset, 2 * ∏ i ∈ e.toFinset, sgn (a i)
          = ∑ e ∈ G.edgeFinset,
              ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => s(p.1, p.2) = e),
                sgn (a p.1) * sgn (a p.2) :=
            Finset.sum_congr rfl fun e he => (hsym e he).symm
        _ = ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => s(p.1, p.2) ∈ G.edgeFinset),
              sgn (a p.1) * sgn (a p.2) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext p; simp
            · intro e₁ _ e₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        _ = ∑ p : Fin N × Fin N, if G.Adj p.1 p.2 then sgn (a p.1) * sgn (a p.2) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => by simp [SimpleGraph.mem_edgeFinset]
        _ = ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then sgn (a i) * sgn (a j) else 0 :=
            Fintype.sum_prod_type _
    unfold XVal
    rw [← h1, ← Finset.mul_sum]
    ring
  rw [hX]
  have hcard : (G.edgeFinset.card : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (1 : ℝ) else 0 := by
    rw [sum_adj_eq_twice_edges]; ring
  rw [hcard]
  unfold cutVal
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  have : ∀ i j : Fin N,
      (if G.Adj i j then (1 : ℝ) else 0) -
        (if G.Adj i j then sgn (a i) * sgn (a j) else 0) =
      2 * (if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0) := by
    intro i j
    by_cases h : G.Adj i j
    · cases a i <;> cases a j <;> simp [h, sgn] <;> norm_num
    · simp [h]
  simp_rw [this, ← Finset.mul_sum]
  ring

lemma sum_XVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, XVal G a = 0 := by
  unfold XVal
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [sum_prod_sgn_eq]
  have hne : e.toFinset ≠ ∅ := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro h
      have : u ∈ s(u, v).toFinset := by simp [Sym2.mem_iff]
      rw [h] at this; exact absurd this (Finset.notMem_empty u)
  simp [hne]

lemma sum_XVal_sq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, XVal G a ^ 2 = (2 : ℝ) ^ N * (G.edgeFinset.card : ℝ) := by
  have hsq : ∀ a : Fin N → Bool, XVal G a ^ 2 =
      ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset,
        ∏ i ∈ symmDiff e₁.toFinset e₂.toFinset, sgn (a i) := by
    intro a
    unfold XVal
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => prod_sgn_mul_symmDiff _ _ a
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have : ∀ e₁ ∈ G.edgeFinset,
      ∑ a : Fin N → Bool, ∑ e₂ ∈ G.edgeFinset,
        ∏ i ∈ symmDiff e₁.toFinset e₂.toFinset, sgn (a i) = (2 : ℝ) ^ N := by
    intro e₁ he₁
    rw [Finset.sum_comm]
    simp_rw [sum_prod_sgn_eq]
    have hiff : ∀ e₂ : Sym2 (Fin N),
        symmDiff e₁.toFinset e₂.toFinset = ∅ ↔ e₂ = e₁ := by
      intro e₂
      constructor
      · intro h
        have heq : e₁.toFinset = e₂.toFinset := symmDiff_eq_bot.mp h
        have : e₁ = e₂ := by
          induction e₁ using Sym2.inductionOn with
          | _ u v =>
            induction e₂ using Sym2.inductionOn with
            | _ x y =>
              have hx : x ∈ s(u, v) := by
                have : x ∈ s(x, y).toFinset := by simp [Sym2.mem_iff]
                rw [← heq] at this; simpa using this
              have hy : y ∈ s(u, v) := by
                have : y ∈ s(x, y).toFinset := by simp [Sym2.mem_iff]
                rw [← heq] at this; simpa using this
              have hu : u ∈ s(x, y) := by
                have : u ∈ s(u, v).toFinset := by simp [Sym2.mem_iff]
                rw [heq] at this; simpa using this
              have hv : v ∈ s(x, y) := by
                have : v ∈ s(u, v).toFinset := by simp [Sym2.mem_iff]
                rw [heq] at this; simpa using this
              simp only [Sym2.mem_iff] at hx hy hu hv
              rw [Sym2.eq_iff]
              by_cases hxy : x = y
              · subst hxy
                have : u = x ∧ v = x := by simpa using And.intro hu hv
                left; exact this
              · rcases hx with h1 | h1 <;> rcases hy with h2 | h2
                · exfalso; exact hxy (h1.trans h2.symm)
                · exact Or.inl ⟨h1.symm, h2.symm⟩
                · exact Or.inr ⟨h2.symm, h1.symm⟩
                · exfalso; exact hxy (h1.trans h2.symm)
        exact this.symm
      · intro h; subst h; simp
    simp_rw [hiff]
    simp [he₁]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_XVal_cube_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, XVal G a ^ 3 =
      (2 : ℝ) ^ N *
        ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset, ∑ e₃ ∈ G.edgeFinset,
          if symmDiff e₁.toFinset e₂.toFinset = e₃.toFinset then (1 : ℝ) else 0 := by
  have hcube : ∀ a : Fin N → Bool, XVal G a ^ 3 =
      ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset, ∑ e₃ ∈ G.edgeFinset,
        ∏ i ∈ symmDiff (symmDiff e₁.toFinset e₂.toFinset) e₃.toFinset, sgn (a i) := by
    intro a
    unfold XVal
    rw [pow_succ, sq, Finset.sum_mul]
    calc (∑ e₁ ∈ G.edgeFinset, (∏ i ∈ e₁.toFinset, sgn (a i)) *
            ∑ e₂ ∈ G.edgeFinset, ∏ i ∈ e₂.toFinset, sgn (a i)) *
          ∑ e₃ ∈ G.edgeFinset, ∏ i ∈ e₃.toFinset, sgn (a i)
        = ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset,
            ((∏ i ∈ e₁.toFinset, sgn (a i)) * (∏ i ∈ e₂.toFinset, sgn (a i))) *
            ∑ e₃ ∈ G.edgeFinset, ∏ i ∈ e₃.toFinset, sgn (a i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
      _ = ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset, ∑ e₃ ∈ G.edgeFinset,
            ∏ i ∈ symmDiff (symmDiff e₁.toFinset e₂.toFinset) e₃.toFinset, sgn (a i) := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₃ _ => ?_
          rw [prod_sgn_mul_symmDiff, prod_sgn_mul_symmDiff]
  simp_rw [hcube]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₃ _ => ?_
  rw [sum_prod_sgn_eq]
  simp

lemma sum_cutVal_sq_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, cutVal G a ^ 2 =
      (2 : ℝ) ^ N * ((G.edgeFinset.card : ℝ) ^ 2 + (G.edgeFinset.card : ℝ)) / 4 := by
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have h1 : ∀ a : Fin N → Bool, cutVal G a ^ 2 = (m ^ 2 - 2 * m * XVal G a + XVal G a ^ 2) / 4 := by
    intro a; rw [cutVal_eq_sub_XVal]; ring
  simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_XVal, sum_XVal_sq]
  simp [Fintype.card_pi]
  ring

lemma sum_cutVal {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, cutVal G a = (2 : ℝ) ^ N * (G.edgeFinset.card : ℝ) / 2 := by
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have h1 : ∀ a : Fin N → Bool, cutVal G a = (m - XVal G a) / 2 := fun a => cutVal_eq_sub_XVal G a
  simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, sum_XVal]
  simp [Fintype.card_pi]

lemma sum_cutVal_cube_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ a : Fin N → Bool, cutVal G a ^ 3 =
      (2 : ℝ) ^ N * ((G.edgeFinset.card : ℝ) ^ 3 + 3 * (G.edgeFinset.card : ℝ) ^ 2) / 8 -
      (1 / 8 : ℝ) * ∑ a : Fin N → Bool, XVal G a ^ 3 := by
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have h1 : ∀ a : Fin N → Bool,
      cutVal G a ^ 3 = (m ^ 3 - 3 * m ^ 2 * XVal G a + 3 * m * XVal G a ^ 2 - XVal G a ^ 3) / 8 := by
    intro a; rw [cutVal_eq_sub_XVal]; ring
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_XVal, sum_XVal_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [m]
  ring

/-! ### Main theorems (to be proved below) -/

/-! ### Section 3a: The irregular bipartite graph `H` (`K_{4,5}` minus `{0,4}` and `{1,5}`) -/

/-- Adjacency predicate for `H`: `K_{4,5}` with edges `{0,4}` and `{1,5}` removed. -/
def HAdj (i j : Fin 9) : Bool :=
  ((i.val < 4 && 4 ≤ j.val) || (j.val < 4 && 4 ≤ i.val)) &&
  !((i.val == 0 && j.val == 4) || (i.val == 4 && j.val == 0) ||
    (i.val == 1 && j.val == 5) || (i.val == 5 && j.val == 1))

/-- The connected irregular bipartite graph `H` on 9 vertices and 18 edges. -/
def graphH : SimpleGraph (Fin 9) where
  Adj i j := HAdj i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

instance : DecidableRel graphH.Adj := fun i j => inferInstanceAs (Decidable (HAdj i j = true))

lemma graphH_card_edges : graphH.edgeFinset.card = 18 := by
  have hsum : ∑ i : Fin 9, graphH.degree i = 36 := by
    have hdeg : ∀ i : Fin 9, graphH.degree i =
        (Finset.univ.filter (fun j : Fin 9 => HAdj i j = true)).card := by
      intro i
      rw [← graphH.card_neighborFinset_eq_degree]
      congr 1; ext j; rw [SimpleGraph.mem_neighborFinset]; simp [graphH]
    simp_rw [hdeg]; decide
  have h := graphH.sum_degrees_eq_twice_card_edges
  omega

lemma graphH_not_regular : ¬ ∃ d : ℕ, graphH.IsRegularOfDegree d := by
  have h2 : graphH.degree 2 = 5 := by
    rw [← graphH.card_neighborFinset_eq_degree]
    have : graphH.neighborFinset 2 = Finset.univ.filter (fun j : Fin 9 => HAdj 2 j = true) := by
      ext j; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; simp [graphH]
    rw [this]; decide
  have h4 : graphH.degree 4 = 3 := by
    rw [← graphH.card_neighborFinset_eq_degree]
    have : graphH.neighborFinset 4 = Finset.univ.filter (fun j : Fin 9 => HAdj 4 j = true) := by
      ext j; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; simp [graphH]
    rw [this]; decide
  rintro ⟨d, hd⟩
  have h2d := hd 2
  have h4d := hd 4
  omega

lemma graphH_connected : graphH.Connected := by
  have hreach2 : ∀ v : Fin 9, graphH.Reachable 2 v := by
    intro v
    fin_cases v
    · exact (SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 6)).trans
        (SimpleGraph.Adj.reachable (by decide : graphH.Adj 6 0))
    · exact (SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 6)).trans
        (SimpleGraph.Adj.reachable (by decide : graphH.Adj 6 1))
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 6)).trans
        (SimpleGraph.Adj.reachable (by decide : graphH.Adj 6 3))
    · exact SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 4)
    · exact SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 5)
    · exact SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 6)
    · exact SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 7)
    · exact SimpleGraph.Adj.reachable (by decide : graphH.Adj 2 8)
  exact ⟨fun u v => (hreach2 u).symm.trans (hreach2 v)⟩

lemma graphH_bipartite {i j : Fin 9} (h : graphH.Adj i j) :
    (i.val < 4 ↔ 4 ≤ j.val) := by
  change HAdj i j = true at h
  simp only [HAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;> constructor <;> intro _ <;> omega

lemma XVal_cube_graphH : ∑ a : Fin 9 → Bool, XVal graphH a ^ 3 = 0 := by
  rw [sum_XVal_cube_eq]
  have hzero : ∀ e₁ ∈ graphH.edgeFinset, ∀ e₂ ∈ graphH.edgeFinset, ∀ e₃ ∈ graphH.edgeFinset,
      symmDiff e₁.toFinset e₂.toFinset ≠ e₃.toFinset := by
    intro e₁ he₁ e₂ he₂ e₃ he₃ heq
    let L : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => i.val < 4)
    have hedge_card : ∀ e ∈ graphH.edgeFinset, (e.toFinset ∩ L).card = 1 := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : graphH.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hbip := graphH_bipartite hadj
        have htf : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_iff]
        rw [htf]
        by_cases hu : u.val < 4
        · have hv : ¬ v.val < 4 := by have := hbip.mp hu; omega
          have : ({u, v} ∩ L : Finset (Fin 9)) = {u} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_filter, mem_univ, true_and, L]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hv
            · rintro rfl; exact ⟨Or.inl rfl, hu⟩
          rw [this, Finset.card_singleton]
        · have hv : v.val < 4 := by by_contra h; exact hu (hbip.mpr (by omega))
          have : ({u, v} ∩ L : Finset (Fin 9)) = {v} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_filter, mem_univ, true_and, L]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; exact absurd hx hu; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hv⟩
          rw [this, Finset.card_singleton]
    have hpar : ∀ A B : Finset (Fin 9),
        (symmDiff A B ∩ L).card + 2 * ((A ∩ L) ∩ (B ∩ L)).card =
          (A ∩ L).card + (B ∩ L).card := by
      intro A B
      have hsd : symmDiff A B ∩ L = symmDiff (A ∩ L) (B ∩ L) := by
        ext x; simp [Finset.mem_symmDiff]; tauto
      rw [hsd]
      set X := A ∩ L
      set Y := B ∩ L
      have hd1 : Disjoint (X \ Y) (Y \ X) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hsd_card : (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
        have : symmDiff X Y = (X \ Y) ∪ (Y \ X) := rfl
        rw [this, Finset.card_union_of_disjoint hd1]
      have hX : (X \ Y).card + (X ∩ Y).card = X.card := by
        have hdis : Disjoint (X \ Y) (X ∩ Y) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        have hun : (X \ Y) ∪ (X ∩ Y) = X := by ext x; simp
        rw [← Finset.card_union_of_disjoint hdis, hun]
      have hY : (Y \ X).card + (X ∩ Y).card = Y.card := by
        have hdis : Disjoint (Y \ X) (X ∩ Y) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
        have hun : (Y \ X) ∪ (X ∩ Y) = Y := by ext x; simp; tauto
        rw [← Finset.card_union_of_disjoint hdis, hun]
      omega
    have h1 := hedge_card e₁ he₁
    have h2 := hedge_card e₂ he₂
    have h3 := hedge_card e₃ he₃
    have hp := hpar e₁.toFinset e₂.toFinset
    rw [heq, h1, h2, h3] at hp
    omega
  have : ∑ e₁ ∈ graphH.edgeFinset, ∑ e₂ ∈ graphH.edgeFinset, ∑ e₃ ∈ graphH.edgeFinset,
      (if symmDiff e₁.toFinset e₂.toFinset = e₃.toFinset then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun e₁ he₁ => Finset.sum_eq_zero fun e₂ he₂ =>
      Finset.sum_eq_zero fun e₃ he₃ => by simp [hzero e₁ he₁ e₂ he₂ e₃ he₃]
  rw [this, mul_zero]

/-! ### Section 3b: Every 4-regular graph on 9 vertices has a triangle -/

lemma regular4_has_triangle (R : SimpleGraph (Fin 9)) [DecidableRel R.Adj]
    (hreg : R.IsRegularOfDegree 4) :
    ∃ u v w : Fin 9, R.Adj u v ∧ R.Adj v w ∧ R.Adj u w := by
  by_contra htf
  push Not at htf
  have hmem : ∀ x y : Fin 9, y ∈ R.neighborFinset x ↔ R.Adj x y :=
    fun x y => R.mem_neighborFinset x y
  let u : Fin 9 := 0
  have hNu_card : (R.neighborFinset u).card = 4 := by
    rw [R.card_neighborFinset_eq_degree]; exact hreg u
  obtain ⟨v, hv_Nu⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset u).card)
  have huv : R.Adj u v := (hmem _ _).mp hv_Nu
  have hNv_card : (R.neighborFinset v).card = 4 := by
    rw [R.card_neighborFinset_eq_degree]; exact hreg v
  have hu_Nv : u ∈ R.neighborFinset v := (hmem _ _).mpr huv.symm
  have hdisjN : Disjoint (R.neighborFinset u) (R.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact htf u v x huv ((hmem _ _).mp hxv) ((hmem _ _).mp hxu)
  let Au : Finset (Fin 9) := (R.neighborFinset u).erase v
  let Av : Finset (Fin 9) := (R.neighborFinset v).erase u
  have hAu_card : Au.card = 3 := by
    rw [Finset.card_erase_of_mem hv_Nu, hNu_card]
  have hAv_card : Av.card = 3 := by
    rw [Finset.card_erase_of_mem hu_Nv, hNv_card]
  have hdisjA : Disjoint Au Av :=
    hdisjN.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hcompl_card : (Finset.univ \ (R.neighborFinset u ∪ R.neighborFinset v)).card = 1 := by
    have hun_card : (R.neighborFinset u ∪ R.neighborFinset v).card = 8 := by
      rw [Finset.card_union_of_disjoint hdisjN, hNu_card, hNv_card]
    have hadd := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (R.neighborFinset u ∪ R.neighborFinset v))
    rw [Finset.card_univ, Fintype.card_fin, hun_card] at hadd
    omega
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp
    (by omega : 0 < (Finset.univ \ (R.neighborFinset u ∪ R.neighborFinset v)).card)
  have hw_not_Nu : w ∉ R.neighborFinset u := by
    intro h; exact (Finset.mem_sdiff.mp hw_mem).2 (Finset.mem_union_left _ h)
  have hw_not_Nv : w ∉ R.neighborFinset v := by
    intro h; exact (Finset.mem_sdiff.mp hw_mem).2 (Finset.mem_union_right _ h)
  have hwu : ¬ R.Adj u w := fun h => hw_not_Nu ((hmem _ _).mpr h)
  have hwv : ¬ R.Adj v w := fun h => hw_not_Nv ((hmem _ _).mpr h)
  have hw_ne_u : w ≠ u := fun h => hw_not_Nv (h ▸ hu_Nv)
  have hw_ne_v : w ≠ v := fun h => hw_not_Nu (h ▸ hv_Nu)
  have hw_not_Au : w ∉ Au := fun h => hw_not_Nu (Finset.mem_of_mem_erase h)
  have hw_not_Av : w ∉ Av := fun h => hw_not_Nv (Finset.mem_of_mem_erase h)
  have hcover : ∀ x : Fin 9, x = u ∨ x = v ∨ x = w ∨ x ∈ Au ∨ x ∈ Av := by
    intro x
    by_cases h1 : x = u; · exact Or.inl h1
    by_cases h2 : x = v; · exact Or.inr (Or.inl h2)
    by_cases h3 : x ∈ R.neighborFinset u
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨h2, h3⟩))))
    by_cases h4 : x ∈ R.neighborFinset v
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h1, h4⟩))))
    · have hxs : x ∈ Finset.univ \ (R.neighborFinset u ∪ R.neighborFinset v) := by
        simp [h3, h4]
      have heq_w : x = w := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl_card
        have hx' : x = z := by rwa [hz, Finset.mem_singleton] at hxs
        have hw' : w = z := by rwa [hz, Finset.mem_singleton] at hw_mem
        exact hx'.trans hw'.symm
      exact Or.inr (Or.inr (Or.inl heq_w))
  -- For any x ∈ Au, its 4 neighbors are u, possibly w, and the rest in Av.
  have hdeg_Au : ∀ x ∈ Au,
      (R.neighborFinset x ∩ Av).card + (if R.Adj x w then 1 else 0) = 3 := by
    intro x hx
    have hux : R.Adj u x := (hmem _ _).mp (Finset.mem_of_mem_erase hx)
    have hsub : R.neighborFinset x ⊆ insert u (insert w Av) := by
      intro y hy
      have hxy : R.Adj x y := (hmem _ _).mp hy
      rcases hcover y with rfl | hy | rfl | hyAu | hyAv
      · simp
      · exfalso; rw [hy] at hxy; exact htf u v x huv hxy.symm hux
      · simp
      · exfalso; exact htf u x y hux hxy ((hmem _ _).mp (Finset.mem_of_mem_erase hyAu))
      · simp [hyAv]
    have hcard_x : (R.neighborFinset x).card = 4 := by
      rw [R.card_neighborFinset_eq_degree]; exact hreg x
    have hu_in : u ∈ R.neighborFinset x := (hmem _ _).mpr hux.symm
    have hrest : (R.neighborFinset x).erase u ⊆ insert w Av := by
      intro y hy
      have hy' := hsub (Finset.mem_of_mem_erase hy)
      simp only [Finset.mem_insert] at hy'
      rcases hy' with rfl | rfl | hyAv
      · exact absurd rfl (Finset.mem_erase.mp hy).1
      · simp
      · simp [hyAv]
    have hrest_card : ((R.neighborFinset x).erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu_in, hcard_x]
    have hpart : (R.neighborFinset x).erase u =
        (R.neighborFinset x ∩ Av) ∪ (if R.Adj x w then {w} else ∅) := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ⟨hne, hy⟩
        have hy' := hrest (Finset.mem_erase.mpr ⟨hne, hy⟩)
        simp only [Finset.mem_insert] at hy'
        rcases hy' with hyw | hyAv
        · right; rw [hyw] at hy ⊢; have hxw : R.Adj x w := (hmem _ _).mp hy; simp [hxw]
        · left; exact ⟨hy, hyAv⟩
      · rintro (⟨hy, hyAv⟩ | hwy)
        · exact ⟨(Finset.mem_erase.mp hyAv).1, hy⟩
        · split_ifs at hwy with hxw
          · rw [Finset.mem_singleton.mp hwy]
            exact ⟨hw_ne_u, (hmem _ _).mpr hxw⟩
          · simp at hwy
    have hdisj_p : Disjoint (R.neighborFinset x ∩ Av) (if R.Adj x w then {w} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        rw [Finset.mem_singleton.mp hy2] at hy1
        exact hw_not_Av (Finset.mem_inter.mp hy1).2
      · simp
    rw [← hrest_card, hpart, Finset.card_union_of_disjoint hdisj_p]
    split_ifs <;> simp
  -- Symmetrically, for any y ∈ Av.
  have hdeg_Av : ∀ y ∈ Av,
      (R.neighborFinset y ∩ Au).card + (if R.Adj y w then 1 else 0) = 3 := by
    intro y hy
    have hvy : R.Adj v y := (hmem _ _).mp (Finset.mem_of_mem_erase hy)
    have hsub : R.neighborFinset y ⊆ insert v (insert w Au) := by
      intro x hx
      have hyx : R.Adj y x := (hmem _ _).mp hx
      rcases hcover x with rfl | rfl | rfl | hxAu | hxAv
      · exfalso; exact htf u v y huv hvy hyx.symm
      · simp
      · simp
      · simp [hxAu]
      · exfalso; exact htf v y x hvy hyx ((hmem _ _).mp (Finset.mem_of_mem_erase hxAv))
    have hcard_y : (R.neighborFinset y).card = 4 := by
      rw [R.card_neighborFinset_eq_degree]; exact hreg y
    have hv_in : v ∈ R.neighborFinset y := (hmem _ _).mpr hvy.symm
    have hrest : (R.neighborFinset y).erase v ⊆ insert w Au := by
      intro x hx
      have hx' := hsub (Finset.mem_of_mem_erase hx)
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | rfl | hxAu
      · exact absurd rfl (Finset.mem_erase.mp hx).1
      · simp
      · simp [hxAu]
    have hrest_card : ((R.neighborFinset y).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hv_in, hcard_y]
    have hpart : (R.neighborFinset y).erase v =
        (R.neighborFinset y ∩ Au) ∪ (if R.Adj y w then {w} else ∅) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ⟨hne, hx⟩
        have hx' := hrest (Finset.mem_erase.mpr ⟨hne, hx⟩)
        simp only [Finset.mem_insert] at hx'
        rcases hx' with hxw | hxAu
        · right; rw [hxw] at hx ⊢; have hyw : R.Adj y w := (hmem _ _).mp hx; simp [hyw]
        · left; exact ⟨hx, hxAu⟩
      · rintro (⟨hx, hxAu⟩ | hwx)
        · exact ⟨(Finset.mem_erase.mp hxAu).1, hx⟩
        · split_ifs at hwx with hyw
          · rw [Finset.mem_singleton.mp hwx]
            exact ⟨hw_ne_v, (hmem _ _).mpr hyw⟩
          · simp at hwx
    have hdisj_p : Disjoint (R.neighborFinset y ∩ Au) (if R.Adj y w then {w} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton.mp hx2] at hx1
        exact hw_not_Au (Finset.mem_inter.mp hx1).2
      · simp
    rw [← hrest_card, hpart, Finset.card_union_of_disjoint hdisj_p]
    split_ifs <;> simp
  -- Double count edges between Au and Av.
  have hsum_u : (∑ x ∈ Au, (R.neighborFinset x ∩ Av).card) + (R.neighborFinset w ∩ Au).card = 9 := by
    have h1 := Finset.sum_congr rfl hdeg_Au
    rw [Finset.sum_add_distrib, Finset.sum_const, hAu_card] at h1
    have h2 : ∑ x ∈ Au, (if R.Adj x w then 1 else 0) = (R.neighborFinset w ∩ Au).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext x
      simp [SimpleGraph.mem_neighborFinset, R.adj_comm, and_comm]
    rw [h2] at h1
    simpa using h1
  have hsum_v : (∑ y ∈ Av, (R.neighborFinset y ∩ Au).card) + (R.neighborFinset w ∩ Av).card = 9 := by
    have h1 := Finset.sum_congr rfl hdeg_Av
    rw [Finset.sum_add_distrib, Finset.sum_const, hAv_card] at h1
    have h2 : ∑ y ∈ Av, (if R.Adj y w then 1 else 0) = (R.neighborFinset w ∩ Av).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y
      simp [SimpleGraph.mem_neighborFinset, R.adj_comm, and_comm]
    rw [h2] at h1
    simpa using h1
  have heq_e : ∑ x ∈ Au, (R.neighborFinset x ∩ Av).card = ∑ y ∈ Av, (R.neighborFinset y ∩ Au).card := by
    have hl : ∑ x ∈ Au, (R.neighborFinset x ∩ Av).card =
        ∑ x ∈ Au, ∑ y ∈ Av, (if R.Adj x y then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hr : ∑ y ∈ Av, (R.neighborFinset y ∩ Au).card =
        ∑ y ∈ Av, ∑ x ∈ Au, (if R.Adj y x then 1 else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      simp [R.adj_comm]
  have hw_sum : (R.neighborFinset w ∩ Au).card + (R.neighborFinset w ∩ Av).card = 4 := by
    have hpart : R.neighborFinset w = (R.neighborFinset w ∩ Au) ∪ (R.neighborFinset w ∩ Av) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        have hwx : R.Adj w x := (hmem _ _).mp hx
        rcases hcover x with rfl | rfl | rfl | hxAu | hxAv
        · exact absurd hwx.symm hwu
        · exact absurd hwx.symm hwv
        · exact absurd hwx (R.loopless.irrefl _)
        · exact Or.inl ⟨hx, hxAu⟩
        · exact Or.inr ⟨hx, hxAv⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd : Disjoint (R.neighborFinset w ∩ Au) (R.neighborFinset w ∩ Av) :=
      hdisjA.mono Finset.inter_subset_right Finset.inter_subset_right
    have hc : (R.neighborFinset w).card = 4 := by
      rw [R.card_neighborFinset_eq_degree]; exact hreg w
    have hun := Finset.card_union_of_disjoint hd
    rw [← hpart, hc] at hun
    exact hun.symm
  have hwu_card : (R.neighborFinset w ∩ Au).card = 2 := by omega
  have hwv_card : (R.neighborFinset w ∩ Av).card = 2 := by omega
  -- Pick a ∈ Au adjacent to w; its 2 neighbors in Av must overlap w's 2 neighbors in Av.
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset w ∩ Au).card)
  have haw : R.Adj a w := ((hmem _ _).mp (Finset.mem_inter.mp ha_mem).1).symm
  have ha_Au : a ∈ Au := (Finset.mem_inter.mp ha_mem).2
  have ha_Av_card : (R.neighborFinset a ∩ Av).card = 2 := by
    have := hdeg_Au a ha_Au
    simp [haw] at this
    exact this
  have hcard_inter : 0 < ((R.neighborFinset a ∩ Av) ∩ (R.neighborFinset w ∩ Av)).card := by
    have hun_sub : (R.neighborFinset a ∩ Av) ∪ (R.neighborFinset w ∩ Av) ⊆ Av :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hun_le : ((R.neighborFinset a ∩ Av) ∪ (R.neighborFinset w ∩ Av)).card ≤ 3 :=
      (Finset.card_le_card hun_sub).trans hAv_card.le
    have hincl := Finset.card_union_add_card_inter (R.neighborFinset a ∩ Av) (R.neighborFinset w ∩ Av)
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_inter
  have hab : R.Adj a b := (hmem _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
  have hwb : R.Adj w b := (hmem _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1
  exact htf a w b haw hwb hab

lemma XVal_cube_ge_six (R : SimpleGraph (Fin 9)) [DecidableRel R.Adj]
    (htri : ∃ u v w : Fin 9, R.Adj u v ∧ R.Adj v w ∧ R.Adj u w) :
    6 * (2 : ℝ) ^ 9 ≤ ∑ a : Fin 9 → Bool, XVal R a ^ 3 := by
  rw [sum_XVal_cube_eq]
  obtain ⟨u, v, w, huv, hvw, huw⟩ := htri
  have hne_uv : u ≠ v := R.ne_of_adj huv
  have hne_vw : v ≠ w := R.ne_of_adj hvw
  have hne_uw : u ≠ w := R.ne_of_adj huw
  let e₁ : Sym2 (Fin 9) := s(u, v)
  let e₂ : Sym2 (Fin 9) := s(v, w)
  let e₃ : Sym2 (Fin 9) := s(u, w)
  have he₁ : e₁ ∈ R.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have he₂ : e₂ ∈ R.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
  have he₃ : e₃ ∈ R.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
  have hd12 : e₁ ≠ e₂ := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_uv h1
    · exact hne_uw h1
  have hd13 : e₁ ≠ e₃ := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne_vw h2
    · exact hne_uw h1
  have hd23 : e₂ ≠ e₃ := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_uv h1.symm
    · exact hne_uw h2.symm
  have hsd12 : symmDiff e₁.toFinset e₂.toFinset = e₃.toFinset := by
    ext x; simp [e₁, e₂, e₃, Finset.mem_symmDiff, Sym2.mem_iff]
    constructor
    · rintro (⟨rfl | rfl, hx1, hx2⟩ | ⟨rfl | rfl, hx1, hx2⟩)
      · exact Or.inl rfl
      · exact absurd rfl hx1
      · exact absurd rfl hx2
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, hne_uv, hne_uw⟩
      · exact Or.inr ⟨Or.inr rfl, hne_uw.symm, hne_vw.symm⟩
  have hsd13 : symmDiff e₁.toFinset e₃.toFinset = e₂.toFinset := by
    rw [← hsd12]; ext x; simp
  have hsd23 : symmDiff e₂.toFinset e₃.toFinset = e₁.toFinset := by
    rw [← hsd12]; ext x; simp [Finset.mem_symmDiff]; tauto
  have hsd_sym : ∀ A B : Finset (Fin 9), symmDiff A B = symmDiff B A := fun A B => symmDiff_comm A B
  let f : Sym2 (Fin 9) × Sym2 (Fin 9) × Sym2 (Fin 9) → ℝ := fun t =>
    if symmDiff t.1.toFinset t.2.1.toFinset = t.2.2.toFinset then (1 : ℝ) else 0
  let E3 := R.edgeFinset ×ˢ (R.edgeFinset ×ˢ R.edgeFinset)
  let T : Finset (Sym2 (Fin 9) × Sym2 (Fin 9) × Sym2 (Fin 9)) :=
    {(e₁, e₂, e₃), (e₁, e₃, e₂), (e₂, e₁, e₃), (e₂, e₃, e₁), (e₃, e₁, e₂), (e₃, e₂, e₁)}
  have hT_sub : T ⊆ E3 := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [E3, he₁, he₂, he₃]
  have hT_val : ∀ t ∈ T, f t = 1 := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [f]; rw [hsd12]; simp
    · dsimp [f]; rw [hsd13]; simp
    · dsimp [f]; rw [hsd_sym, hsd12]; simp
    · dsimp [f]; rw [hsd23]; simp
    · dsimp [f]; rw [hsd_sym, hsd13]; simp
    · dsimp [f]; rw [hsd_sym, hsd23]; simp
  have hT_card : T.card = 6 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [hd12, hd13, hd23, hd12.symm, hd13.symm, hd23.symm]
  have hsum_ge : (6 : ℝ) ≤ ∑ e₁ ∈ R.edgeFinset, ∑ e₂ ∈ R.edgeFinset, ∑ e₃ ∈ R.edgeFinset,
      if symmDiff e₁.toFinset e₂.toFinset = e₃.toFinset then (1 : ℝ) else 0 := by
    have hprod : ∑ e₁ ∈ R.edgeFinset, ∑ e₂ ∈ R.edgeFinset, ∑ e₃ ∈ R.edgeFinset,
        (if symmDiff e₁.toFinset e₂.toFinset = e₃.toFinset then (1 : ℝ) else 0) =
        ∑ t ∈ E3, f t := by
      simp only [E3, Finset.sum_product, f]
    rw [hprod]
    calc (6 : ℝ) = ∑ t ∈ T, f t := by
          rw [Finset.sum_congr rfl hT_val, Finset.sum_const, hT_card]; norm_num
      _ ≤ ∑ t ∈ E3, f t :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun t _ _ => by dsimp [f]; split_ifs <;> linarith
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ 9 := by positivity
  nlinarith

/-! ### Section 4: Taylor bound, `ZVal` comparison, and main theorems -/

lemma taylor_exp_neg_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)| ≤ (5 / 96 : ℝ) * x ^ 4 := by
  have hb := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, (-x) ^ m / (m.factorial : ℝ) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hsum] at hb
  have hrhs : |-x| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ) : ℝ)) =
      (5 / 96 : ℝ) * x ^ 4 := by
    rw [abs_neg, abs_of_nonneg hx0]
    norm_num [Nat.factorial]
    ring
  have heq : ((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ)) = (5 / 96 : ℝ) := by
    norm_num [Nat.factorial]
  rw [abs_neg, abs_of_nonneg hx0] at hb
  convert hb using 1
  norm_num [Nat.factorial]
  ring

lemma ZVal_half_diff_ge (R : SimpleGraph (Fin 9)) [DecidableRel R.Adj]
    (hreg : R.IsRegularOfDegree 4) {β : ℝ} (hβ : 0 < β) (hβ1 : 9 * β ≤ 1) :
    8 * β ^ 3 - 2 * 512 * (5 / 96 : ℝ) * (9 * β) ^ 4 ≤
      ZVal R (1 / 2) β - ZVal graphH (1 / 2) β := by
  have hR_edges : R.edgeFinset.card = 18 := by
    have h := R.sum_degrees_eq_twice_card_edges
    have hsum : ∑ i : Fin 9, R.degree i = 36 := by
      calc ∑ i : Fin 9, R.degree i = ∑ _i : Fin 9, 4 := Finset.sum_congr rfl fun i _ => hreg i
        _ = 36 := by decide
    omega
  have hcut_le : ∀ (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj],
      G.edgeFinset.card = 18 → ∀ a : Fin 9 → Bool, cutVal G a ≤ 18 := by
    intro G _ hE a
    unfold cutVal
    have h1 : ∑ i : Fin 9, ∑ j : Fin 9, (if G.Adj i j ∧ a i ≠ a j then (1 : ℝ) else 0) ≤
        ∑ i : Fin 9, ∑ j : Fin 9, (if G.Adj i j then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        by_cases h : G.Adj i j <;> split_ifs <;> simp_all
    rw [sum_adj_eq_twice_edges, hE] at h1
    push_cast at h1
    linarith
  have happrox : ∀ (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj],
      G.edgeFinset.card = 18 →
      |ZVal G (1 / 2) β -
        ∑ a : Fin 9 → Bool, (1 - (β * cutVal G a / 2)
          + (β * cutVal G a / 2) ^ 2 / 2 - (β * cutVal G a / 2) ^ 3 / 6)| ≤
      512 * (5 / 96 : ℝ) * (9 * β) ^ 4 := by
    intro G _ hE
    have hZ : ZVal G (1 / 2) β = ∑ a : Fin 9 → Bool, Real.exp (-(β * cutVal G a / 2)) := by
      unfold ZVal; refine Finset.sum_congr rfl fun a _ => by congr 1; ring
    rw [hZ, ← Finset.sum_sub_distrib]
    calc |∑ a : Fin 9 → Bool, (Real.exp (-(β * cutVal G a / 2)) -
            (1 - β * cutVal G a / 2 + (β * cutVal G a / 2) ^ 2 / 2
              - (β * cutVal G a / 2) ^ 3 / 6))|
        ≤ ∑ a : Fin 9 → Bool, |Real.exp (-(β * cutVal G a / 2)) -
            (1 - β * cutVal G a / 2 + (β * cutVal G a / 2) ^ 2 / 2
              - (β * cutVal G a / 2) ^ 3 / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 9 → Bool, (5 / 96 : ℝ) * (9 * β) ^ 4 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hc0 : 0 ≤ β * cutVal G a / 2 := by
            have := cutVal_nonneg G a; positivity
          have hc_le : β * cutVal G a / 2 ≤ 9 * β := by
            have := mul_le_mul_of_nonneg_left (hcut_le G hE a) hβ.le
            linarith
          have hc1 : β * cutVal G a / 2 ≤ 1 := hc_le.trans hβ1
          refine (taylor_exp_neg_bound hc0 hc1).trans ?_
          have hpow : (β * cutVal G a / 2) ^ 4 ≤ (9 * β) ^ 4 :=
            pow_le_pow_left₀ hc0 hc_le 4
          linarith
      _ = 512 * (5 / 96 : ℝ) * (9 * β) ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
  have hpoly_diff :
      (∑ a : Fin 9 → Bool, (1 - β * cutVal R a / 2
        + (β * cutVal R a / 2) ^ 2 / 2 - (β * cutVal R a / 2) ^ 3 / 6)) -
      (∑ a : Fin 9 → Bool, (1 - β * cutVal graphH a / 2
        + (β * cutVal graphH a / 2) ^ 2 / 2 - (β * cutVal graphH a / 2) ^ 3 / 6)) =
      (β ^ 3 / 384) * ((∑ a : Fin 9 → Bool, XVal R a ^ 3) -
        (∑ a : Fin 9 → Bool, XVal graphH a ^ 3)) := by
    have hpoly : ∀ (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj],
        ∑ a : Fin 9 → Bool, (1 - β * cutVal G a / 2
          + (β * cutVal G a / 2) ^ 2 / 2 - (β * cutVal G a / 2) ^ 3 / 6) =
        512 - (β / 2) * ∑ a, cutVal G a + (β ^ 2 / 8) * ∑ a, cutVal G a ^ 2
          - (β ^ 3 / 48) * ∑ a, cutVal G a ^ 3 := by
      intro G _
      have hterm : ∀ a : Fin 9 → Bool,
          1 - β * cutVal G a / 2 + (β * cutVal G a / 2) ^ 2 / 2 - (β * cutVal G a / 2) ^ 3 / 6 =
          1 - (β / 2) * cutVal G a + (β ^ 2 / 8) * cutVal G a ^ 2
            - (β ^ 3 / 48) * cutVal G a ^ 3 := fun a => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hpoly R, hpoly graphH, sum_cutVal R, sum_cutVal graphH,
        sum_cutVal_sq_eq R, sum_cutVal_sq_eq graphH,
        sum_cutVal_cube_eq R, sum_cutVal_cube_eq graphH,
        hR_edges, graphH_card_edges]
    ring
  have hX_diff : 6 * (2 : ℝ) ^ 9 ≤
      (∑ a : Fin 9 → Bool, XVal R a ^ 3) - (∑ a : Fin 9 → Bool, XVal graphH a ^ 3) := by
    rw [XVal_cube_graphH, sub_zero]
    exact XVal_cube_ge_six R (regular4_has_triangle R hreg)
  have hlead : 8 * β ^ 3 ≤
      (β ^ 3 / 384) * ((∑ a : Fin 9 → Bool, XVal R a ^ 3) -
        (∑ a : Fin 9 → Bool, XVal graphH a ^ 3)) := by
    have hcoeff : 0 ≤ β ^ 3 / 384 := by positivity
    have := mul_le_mul_of_nonneg_left hX_diff hcoeff
    norm_num at this ⊢
    linarith
  have hR_err := (abs_le.mp (happrox R hR_edges)).1
  have hH_err := (abs_le.mp (happrox graphH graphH_card_edges)).2
  linarith

lemma ZVal_theta_shift (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hE : G.edgeFinset.card = 18) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    0 ≤ ZVal G (1 / 2) β - ZVal G (1 / 2 - η) β ∧
    ZVal G (1 / 2) β - ZVal G (1 / 2 - η) β ≤ 512 * 36 * β * η := by
  unfold ZVal
  rw [← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun a _ => ?_
    have : -β * (cutVal G a / 2 + (1 / 2 - (1 / 2 - η)) * volVal G a) ≤
        -β * (cutVal G a / 2 + (1 / 2 - 1 / 2) * volVal G a) := by
      have hterm : 0 ≤ β * η * volVal G a := mul_nonneg (mul_nonneg hβ hη) (volVal_nonneg G a)
      linarith
    linarith [Real.exp_le_exp.mpr this]
  · calc ∑ a : Fin 9 → Bool,
          (Real.exp (-β * (cutVal G a / 2 + (1 / 2 - 1 / 2) * volVal G a)) -
           Real.exp (-β * (cutVal G a / 2 + (1 / 2 - (1 / 2 - η)) * volVal G a)))
        ≤ ∑ _a : Fin 9 → Bool, 36 * β * η := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hc := cutVal_nonneg G a
          have hv0 := volVal_nonneg G a
          have hv_le : volVal G a ≤ 36 := by
            have := volVal_le_twice_edges G a; rw [hE] at this; norm_num at this; linarith
          have hfac : Real.exp (-β * (cutVal G a / 2 + (1 / 2 - 1 / 2) * volVal G a)) -
              Real.exp (-β * (cutVal G a / 2 + (1 / 2 - (1 / 2 - η)) * volVal G a)) =
              Real.exp (-β * (cutVal G a / 2)) * (1 - Real.exp (-(β * η * volVal G a))) := by
            have heq : -β * (cutVal G a / 2 + (1 / 2 - (1 / 2 - η)) * volVal G a) =
                -β * (cutVal G a / 2) + -(β * η * volVal G a) := by ring
            have heq0 : -β * (cutVal G a / 2 + (1 / 2 - 1 / 2) * volVal G a) =
                -β * (cutVal G a / 2) := by ring
            rw [heq0, heq, Real.exp_add]; ring
          rw [hfac]
          have he1 : Real.exp (-β * (cutVal G a / 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have := mul_nonneg hβ hc; linarith)
          have he2 : 1 - Real.exp (-(β * η * volVal G a)) ≤ β * η * volVal G a := by
            linarith [Real.add_one_le_exp (-(β * η * volVal G a))]
          have hβηv : 0 ≤ β * η * volVal G a := mul_nonneg (mul_nonneg hβ hη) hv0
          have he3 : 0 ≤ 1 - Real.exp (-(β * η * volVal G a)) := by
            linarith [Real.exp_le_one_iff.mpr (by linarith : -(β * η * volVal G a) ≤ 0)]
          calc Real.exp (-β * (cutVal G a / 2)) * (1 - Real.exp (-(β * η * volVal G a)))
              ≤ 1 * (β * η * volVal G a) := mul_le_mul he1 he2 he3 zero_le_one
            _ = β * η * volVal G a := one_mul _
            _ ≤ β * η * 36 := mul_le_mul_of_nonneg_left hv_le (mul_nonneg hβ hη)
            _ = 36 * β * η := by ring
      _ = 512 * 36 * β * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring

private lemma combine_bounds {R0 H0 R1 H1 c1 c2 : ℝ}
    (h1 : c1 ≤ R0 - H0) (h2 : R0 - R1 ≤ c2) (h3 : 0 ≤ H0 - H1) (h4 : 0 < c1 - c2) :
    H1 < R1 := by linarith

private lemma mu_lt_of_ZVal_lt {N : ℕ} (G₁ G₂ : SimpleGraph (Fin N))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (θ β : ℝ)
    (h : ZVal G₂ θ β < ZVal G₁ θ β) :
    mu G₁ θ β (fun _ => true) < mu G₂ θ β (fun _ => true) := by
  rw [mu_allOnes_eq_inv_ZVal, mu_allOnes_eq_inv_ZVal]
  exact inv_strictAnti₀ (ZVal_pos G₂ θ β) h

private lemma mu_dec_eq {N : ℕ} (G : SimpleGraph (Fin N))
    (d₁ d₂ : DecidableRel G.Adj) (θ β : ℝ) (a : Fin N → Bool) :
    @mu N G d₁ θ β a = @mu N G d₂ θ β a := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  subst h; rfl

section FinalAssembly

attribute [local irreducible] potential mu ZVal

private lemma num_ineq_pos :
    (0 : ℝ) <
      8 * ((10 : ℝ)⁻¹ ^ 5) ^ 3 - 2 * 512 * (5 / 96 : ℝ) * (9 * (10 : ℝ)⁻¹ ^ 5) ^ 4
        - 512 * 36 * (10 : ℝ)⁻¹ ^ 5 * (10 : ℝ)⁻¹ ^ 15 := by
  norm_num

private lemma irregular_beats_aux (R : SimpleGraph (Fin 9)) [DecidableRel R.Adj]
    (hreg : R.IsRegularOfDegree 4) :
    mu R ((1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15) ((10 : ℝ)⁻¹ ^ 5) (fun _ => true) <
      mu graphH ((1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15) ((10 : ℝ)⁻¹ ^ 5) (fun _ => true) := by
  have hR_edges : R.edgeFinset.card = 18 := by
    have h := R.sum_degrees_eq_twice_card_edges
    have hsum : ∑ i : Fin 9, R.degree i = 36 := by
      calc ∑ i : Fin 9, R.degree i = ∑ _i : Fin 9, 4 := Finset.sum_congr rfl fun i _ => hreg i
        _ = 36 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    omega
  have hβ0 : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 5 := by positivity
  have hβ1 : 9 * ((10 : ℝ)⁻¹ ^ 5) ≤ 1 := by norm_num
  have hη0 : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 15 := by positivity
  have hhalf := ZVal_half_diff_ge R hreg hβ0 hβ1
  have hshR := (ZVal_theta_shift R hR_edges hβ0.le hη0).2
  have hshH := (ZVal_theta_shift graphH graphH_card_edges hβ0.le hη0).1
  have hZ_lt : ZVal graphH ((1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15) ((10 : ℝ)⁻¹ ^ 5) <
      ZVal R ((1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15) ((10 : ℝ)⁻¹ ^ 5) :=
    combine_bounds hhalf hshR hshH num_ineq_pos
  exact mu_lt_of_ZVal_lt R graphH ((1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15) ((10 : ℝ)⁻¹ ^ 5) hZ_lt

/-- Main theorem: with 9 agents and 18 links there exist `0 < θ < 1/2`, `β > 0`, and a connected
irregular graph `H` with 18 edges that has strictly larger stationary probability of the all-ones
profile than every 4-regular graph `R` on `Fin 9`. -/
theorem irregular_beats_all_4regular :
    ∃ (θ β : ℝ) (H : SimpleGraph (Fin 9)) (_ : DecidableRel H.Adj),
      0 < θ ∧ θ < 1 / 2 ∧ 0 < β ∧
      H.Connected ∧ H.edgeFinset.card = 18 ∧
      (¬ ∃ d : ℕ, H.IsRegularOfDegree d) ∧
      ∀ (R : SimpleGraph (Fin 9)) [DecidableRel R.Adj],
        R.IsRegularOfDegree 4 →
        mu R θ β (fun _ => true) < mu H θ β (fun _ => true) :=
  ⟨(1 / 2 : ℝ) - (10 : ℝ)⁻¹ ^ 15, (10 : ℝ)⁻¹ ^ 5, graphH, inferInstance,
    by norm_num, by norm_num, by positivity,
    graphH_connected, graphH_card_edges, graphH_not_regular,
    fun R _ hreg => irregular_beats_aux R hreg⟩

/-- The circulant graph `C_9(1, 2)`: a connected 4-regular simple graph on `Fin 9` with 18 edges. -/
private def circAdj (i j : Fin 9) : Bool :=
  let d := (i.val + 9 - j.val) % 9
  d == 1 || d == 2 || d == 7 || d == 8

private def circ9 : SimpleGraph (Fin 9) where
  Adj i j := circAdj i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance : DecidableRel circ9.Adj := fun i j => inferInstanceAs (Decidable (circAdj i j = true))

private lemma circ9_reg : circ9.IsRegularOfDegree 4 := by
  intro i
  rw [← circ9.card_neighborFinset_eq_degree]
  have : circ9.neighborFinset i = Finset.univ.filter (fun j : Fin 9 => circAdj i j = true) := by
    ext j; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; simp [circ9]
  rw [this]; revert i; decide

private lemma circ9_edges : circ9.edgeFinset.card = 18 := by
  have h := circ9.sum_degrees_eq_twice_card_edges
  have hsum : ∑ i : Fin 9, circ9.degree i = 36 := by
    calc ∑ i : Fin 9, circ9.degree i = ∑ _i : Fin 9, 4 := Finset.sum_congr rfl fun i _ => circ9_reg i
      _ = 36 := by decide
  omega

private lemma circ9_connected : circ9.Connected := by
  have hstep : ∀ i : Fin 9, circ9.Adj i ⟨(i.val + 1) % 9, Nat.mod_lt _ (by omega)⟩ := by
    decide
  have hreach0 : ∀ k : ℕ, (hk : k < 9) → circ9.Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := SimpleGraph.Adj.reachable (hstep ⟨k, by omega⟩)
      have heq : (⟨(k + 1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = ⟨k + 1, hk⟩ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt hk]
      rw [heq] at h2
      exact h1.trans h2
  exact ⟨fun u v => (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)⟩

/-- Negation of the general claim that for all `N`, edge count `m`, `θ ∈ (0, 1/2)`, and `β > 0`,
some connected regular graph maximizes `μ_G(1 | β)` among connected graphs with `m` edges whenever
`2m = NK` and a connected `K`-regular graph exists. -/
theorem not_regular_always_optimal :
    ¬ ∀ (N m K : ℕ) (θ β : ℝ),
      2 * m = N * K → 0 < θ → θ < 1 / 2 → 0 < β →
      (∃ (R : SimpleGraph (Fin N)) (_ : DecidableRel R.Adj),
        R.Connected ∧ R.IsRegularOfDegree K ∧ R.edgeFinset.card = m) →
      ∃ (R : SimpleGraph (Fin N)) (_ : DecidableRel R.Adj),
        R.Connected ∧ R.IsRegularOfDegree K ∧ R.edgeFinset.card = m ∧
        ∀ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          G.Connected → G.edgeFinset.card = m →
          mu G θ β (fun _ => true) ≤ mu R θ β (fun _ => true) := by
  intro hall
  obtain ⟨θ, β, H, hdecH, hθ0, hθ1, hβ0, hHconn, hHedges, _, hHbeats⟩ :=
    irregular_beats_all_4regular
  obtain ⟨R, hdecR, _, hRreg, _, hRmax⟩ :=
    hall 9 18 4 θ β (by norm_num) hθ0 hθ1 hβ0 ⟨circ9, inferInstance, circ9_connected, circ9_reg, circ9_edges⟩
  let : DecidableRel R.Adj := hdecR
  let : DecidableRel H.Adj := hdecH
  have hlt : mu R θ β (fun _ => true) < mu H θ β (fun _ => true) := hHbeats R hRreg
  have hle : mu H θ β (fun _ => true) ≤ mu R θ β (fun _ => true) := hRmax H hdecH hHconn hHedges
  exact absurd hlt (not_lt.mpr hle)

end FinalAssembly

end RegularNetworksCoordination

#print axioms RegularNetworksCoordination.irregular_beats_all_4regular
#print axioms RegularNetworksCoordination.not_regular_always_optimal
#print axioms RegularNetworksCoordination.allOnes_unique_max
