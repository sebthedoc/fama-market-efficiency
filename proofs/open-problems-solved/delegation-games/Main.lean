/-
Bloembergen, Grossi, Lackner, "On Rational Delegations in Liquid Democracy" (AAAI 2019; arXiv 1802.08020v4),
p. 8: "The existence of NE in general delegation games remains an interesting open problem."
pp. 13-14: "A general NE existence theorem is the main open question."
Answer: yes, every delegation game has a pure strategy Nash equilibrium.
The theorem to read is `Delegation.exists_pure_nash` at the end, with the definitions before it.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.EquivFin

open Classical

namespace Delegation

/-! ### A combinatorial lemma: agents who agree on the order of the gurus -/

/-- `d` is a profile on `S` without cycles, `g` its guru map, and no agent of `S` gains by changing. -/
structure Stable {V : Type*} (S : Finset V) (R : V → V → Prop) (θ w : V → ℝ)
    (d g : V → V) (r : V → ℕ) : Prop where
  dmem : ∀ i ∈ S, d i ∈ S
  gmem : ∀ i ∈ S, g i ∈ S
  edge : ∀ i ∈ S, d i = i ∨ R i (d i)
  self : ∀ i ∈ S, d i = i → g i = i
  step : ∀ i ∈ S, d i ≠ i → r (d i) < r i ∧ g (d i) = g i
  fix : ∀ i ∈ S, d (g i) = g i
  vote : ∀ i ∈ S, d i ≠ i → θ i ≤ w (g i)
  best : ∀ i ∈ S, ∀ j ∈ S, R i j → g j ≠ i → w (g j) ≤ if d i = i then θ i else w (g i)

/-- The tree of all who reach `A` by links of `Q`. -/
lemma exists_tree {V : Type*} (Q : V → V → Prop) (A : V) :
    ∃ (d : V → V) (r : V → ℕ), d A = A ∧ ∀ i, Relation.ReflTransGen Q i A → i ≠ A →
      Q i (d i) ∧ Relation.ReflTransGen Q (d i) A ∧ r (d i) < r i := by
  let P : ℕ → V → Prop := fun n => Nat.rec (fun i => i = A) (fun _ p i => ∃ j, Q i j ∧ p j) n
  have hP : ∀ i, Relation.ReflTransGen Q i A → ∃ n, P n i := by
    intro i h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, h, hn⟩
  have hP' : ∀ n i, P n i → Relation.ReflTransGen Q i A := by
    intro n
    induction n with
    | zero => intro i h; have : i = A := h; rw [this]
    | succ n ih => rintro i ⟨j, hj, h⟩; exact Relation.ReflTransGen.head hj (ih j h)
  let r : V → ℕ := fun i => sInf {n | P n i}
  have key : ∀ i, Relation.ReflTransGen Q i A → i ≠ A →
      ∃ j, Q i j ∧ Relation.ReflTransGen Q j A ∧ r j < r i := by
    intro i h hi
    have hs : P (r i) i := Nat.sInf_mem (s := {n | P n i}) (hP i h)
    rcases hn : r i with _ | n
    · rw [hn] at hs; exact absurd hs hi
    · rw [hn] at hs
      obtain ⟨j, hj, hjn⟩ := hs
      have h2 : r j ≤ n := Nat.sInf_le (s := {n | P n j}) hjn
      exact ⟨j, hj, hP' n j hjn, by omega⟩
  refine ⟨fun i => if h : Relation.ReflTransGen Q i A ∧ i ≠ A then
    Classical.choose (key i h.1 h.2) else A, r, by simp, ?_⟩
  intro i h hi
  have := Classical.choose_spec (key i h hi)
  simpa [h, hi] using this

lemma exists_stable {V : Type*} (R : V → V → Prop) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ θ w : V → ℝ, ∃ d g r, Stable S R θ w d g r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro S hS θ w
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, id, fun _ => 0, by constructor <;> simp⟩
  obtain ⟨A, hA, hmax⟩ := S.exists_max_image w hne
  let Q : V → V → Prop := fun i j => i ∈ S ∧ j ∈ S ∧ R i j ∧ θ i < w A
  let T : Finset V := S.filter fun i => Relation.ReflTransGen Q i A
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hAT : A ∈ T := Finset.mem_filter.2 ⟨hA, Relation.ReflTransGen.refl⟩
  have hout : ∀ i ∈ S, i ∉ T → ∀ j ∈ T, R i j → w A ≤ θ i := by
    intro i hi hiT j hj hR
    by_contra hlt
    exact hiT (Finset.mem_filter.2 ⟨hi, Relation.ReflTransGen.head
      ⟨hi, hTS hj, hR, not_le.1 hlt⟩ (Finset.mem_filter.1 hj).2⟩)
  by_cases hT : T = S
  · obtain ⟨d, r, hdA, hd⟩ := exists_tree Q A
    have hr : ∀ i ∈ S, Relation.ReflTransGen Q i A := fun i hi =>
      (Finset.mem_filter.1 (hT ▸ hi : i ∈ T)).2
    refine ⟨d, fun _ => A, r, ⟨?_, fun _ _ => hA, ?_, ?_, ?_, fun _ _ => hdA, ?_, ?_⟩⟩
    · intro i hi
      by_cases h : i = A
      · rw [h, hdA]; exact hA
      · exact (hd i (hr i hi) h).1.2.1
    · intro i hi
      by_cases h : i = A
      · left; rw [h, hdA]
      · exact Or.inr (hd i (hr i hi) h).1.2.2.1
    · intro i hi h
      by_contra hne'
      have := (hd i (hr i hi) (fun h' => hne' h'.symm)).2.2
      rw [h] at this; exact lt_irrefl _ this
    · intro i hi h
      have hiA : i ≠ A := fun h' => h (by rw [h', hdA])
      exact ⟨(hd i (hr i hi) hiA).2.2, rfl⟩
    · intro i hi h
      have hiA : i ≠ A := fun h' => h (by rw [h', hdA])
      exact (hd i (hr i hi) hiA).1.2.2.2.le
    · intro i hi j _ _ hne'
      have hiA : i ≠ A := fun h' => hne' h'.symm
      have hdi : d i ≠ i := fun h => by
        have := (hd i (hr i hi) hiA).2.2
        rw [h] at this; exact lt_irrefl _ this
      simp [hdi]
  -- the rest of the crowd plays first
  have hTlt : T.card < n := hS ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hTS, hT⟩)
  have hUlt : (S \ T).card < n := by
    rw [← hS]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => by
      have : A ∈ S \ T := by rw [h]; exact hA
      exact (Finset.mem_sdiff.1 this).2 hAT⟩)
  obtain ⟨d₁, g₁, r₁, h₁⟩ := IH _ hUlt (S \ T) rfl θ w
  let O : V → Prop := fun i => ∃ j ∈ S \ T, R i j ∧ θ i < w (g₁ j)
  have hb : ∀ i, ∃ b, O i → (b ∈ S \ T ∧ R i b ∧ θ i < w (g₁ b) ∧
      ∀ j ∈ S \ T, R i j → w (g₁ j) ≤ w (g₁ b)) := by
    intro i
    by_cases hO : O i
    · obtain ⟨j₀, hj₀, hR₀, hθ₀⟩ := hO
      obtain ⟨b, hb, hbm⟩ := ((S \ T).filter (R i)).exists_max_image (fun j => w (g₁ j))
        ⟨j₀, Finset.mem_filter.2 ⟨hj₀, hR₀⟩⟩
      have hb' := Finset.mem_filter.1 hb
      exact ⟨b, fun _ => ⟨hb'.1, hb'.2,
        lt_of_lt_of_le hθ₀ (hbm j₀ (Finset.mem_filter.2 ⟨hj₀, hR₀⟩)),
        fun j hj hR => hbm j (Finset.mem_filter.2 ⟨hj, hR⟩)⟩⟩
    · exact ⟨i, fun h => absurd h hO⟩
  choose b hb using hb
  -- each agent of T carries along his best offer from outside
  let θ' : V → ℝ := fun i => if O i then w (g₁ (b i)) else θ i
  let w' : V → ℝ := fun i => if O i then w (g₁ (b i)) else w i
  obtain ⟨d₂, g₂, r₂, h₂⟩ := IH _ hTlt T rfl θ' w'
  let d : V → V := fun i => if i ∈ T then (if d₂ i = i ∧ O i then b i else d₂ i) else d₁ i
  let g : V → V := fun i => if i ∈ T then (if O (g₂ i) then g₁ (b (g₂ i)) else g₂ i) else g₁ i
  let M : ℕ := (S \ T).sup r₁
  let r : V → ℕ := fun i => if i ∈ T then M + 1 + r₂ i else r₁ i
  have hwg : ∀ i ∈ T, w (g i) = w' (g₂ i) := by
    intro i hi
    by_cases h : O (g₂ i) <;> simp [g, w', hi, h]
  have hU : ∀ {i}, i ∈ S \ T → i ∈ S ∧ i ∉ T := fun h => Finset.mem_sdiff.1 h
  have hθ : ∀ i, θ i ≤ θ' i := by
    intro i
    by_cases h : O i
    · simp only [θ', h, ite_true]; exact (hb i h).2.2.1.le
    · simp [θ', h]
  have hgS : ∀ i ∈ S, g i ∈ S := by
    intro i hi
    by_cases hiT : i ∈ T
    · by_cases h : O (g₂ i)
      · simp only [g, hiT, h, ite_true]
        exact (hU (h₁.gmem _ (hb _ h).1)).1
      · simp only [g, hiT, h, ite_true, ite_false]
        exact hTS (h₂.gmem i hiT)
    · simp only [g, hiT, ite_false]
      exact (hU (h₁.gmem i (Finset.mem_sdiff.2 ⟨hi, hiT⟩))).1
  have hu : ∀ i ∈ T, (if d i = i then θ i else w (g i)) = if d₂ i = i then θ' i else w' (g₂ i) := by
    intro i hi
    by_cases h2 : d₂ i = i
    · have hg2 := h₂.self i hi h2
      by_cases h : O i
      · have hbi : b i ≠ i := fun h' => (hU (hb i h).1).2 (h'.symm ▸ hi)
        simp [d, hi, h2, h, hbi, hwg i hi, hg2, w', θ']
      · simp [d, hi, h2, h, θ']
    · simp [d, hi, h2, hwg i hi]
  refine ⟨d, g, r, ⟨?_, hgS, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    by_cases hiT : i ∈ T
    · by_cases h : d₂ i = i ∧ O i
      · simp only [d, hiT, h, ite_true, and_self]
        exact (hU (hb i h.2).1).1
      · simp only [d, hiT, h, ite_true, ite_false]
        exact hTS (h₂.dmem i hiT)
    · simp only [d, hiT, ite_false]
      exact (hU (h₁.dmem i (Finset.mem_sdiff.2 ⟨hi, hiT⟩))).1
  · intro i hi
    by_cases hiT : i ∈ T
    · by_cases h : d₂ i = i ∧ O i
      · right
        have : d i = b i := by simp [d, hiT, h]
        rw [this]; exact (hb i h.2).2.1
      · have : d i = d₂ i := by simp only [d, hiT, h, ite_true, ite_false]
        rw [this]; exact h₂.edge i hiT
    · have : d i = d₁ i := by simp [d, hiT]
      rw [this]; exact h₁.edge i (Finset.mem_sdiff.2 ⟨hi, hiT⟩)
  · intro i hi hdi
    by_cases hiT : i ∈ T
    · by_cases h : d₂ i = i ∧ O i
      · have h' : d i = b i := by simp [d, hiT, h]
        exact absurd hiT ((h'.symm.trans hdi) ▸ (hU (hb i h.2).1).2)
      · have h' : d i = d₂ i := by simp only [d, hiT, h, ite_true, ite_false]
        have h2 : d₂ i = i := h' ▸ hdi
        have hO : ¬ O i := fun hO => h ⟨h2, hO⟩
        simp [g, hiT, h₂.self i hiT h2, hO]
    · have h' : d i = d₁ i := by simp [d, hiT]
      simp only [g, hiT, ite_false]
      exact h₁.self i (Finset.mem_sdiff.2 ⟨hi, hiT⟩) (h' ▸ hdi)
  · intro i hi hdi
    by_cases hiT : i ∈ T
    · by_cases h : d₂ i = i ∧ O i
      · have h' : d i = b i := by simp [d, hiT, h]
        have hbU := (hb i h.2).1
        have hbT := (hU hbU).2
        rw [h']
        refine ⟨?_, by simp [g, hiT, hbT, h₂.self i hiT h.1, h.2]⟩
        have : r₁ (b i) ≤ M := Finset.le_sup (f := r₁) hbU
        simp only [r, hiT, hbT, ite_true, ite_false]; omega
      · have h' : d i = d₂ i := by simp only [d, hiT, h, ite_true, ite_false]
        have h2 : d₂ i ≠ i := h' ▸ hdi
        have hd2 := h₂.dmem i hiT
        obtain ⟨hr, hg⟩ := h₂.step i hiT h2
        rw [h']
        refine ⟨by simp only [r, hiT, hd2, ite_true]; omega, by simp [g, hiT, hd2, hg]⟩
    · have hiU := Finset.mem_sdiff.2 ⟨hi, hiT⟩
      have h' : d i = d₁ i := by simp [d, hiT]
      have h1 := (hU (h₁.dmem i hiU)).2
      rw [h'] at hdi ⊢
      simpa [r, g, hiT, h1] using h₁.step i hiU hdi
  · intro i hi
    by_cases hiT : i ∈ T
    · have hg2 := h₂.gmem i hiT
      by_cases h : O (g₂ i)
      · have hbU := (hb _ h).1
        have : g i = g₁ (b (g₂ i)) := by simp [g, hiT, h]
        rw [this]
        have hn := (hU (h₁.gmem _ hbU)).2
        simp only [d, hn, ite_false]
        exact h₁.fix _ hbU
      · have : g i = g₂ i := by simp [g, hiT, h]
        rw [this]
        simp [d, hg2, h, h₂.fix i hiT]
    · have hiU := Finset.mem_sdiff.2 ⟨hi, hiT⟩
      have : g i = g₁ i := by simp [g, hiT]
      rw [this]
      have hn := (hU (h₁.gmem _ hiU)).2
      simp only [d, hn, ite_false]
      exact h₁.fix _ hiU
  · intro i hi hdi
    by_cases hiT : i ∈ T
    · have := hu i hiT
      rw [ite_eq_right hdi] at this
      rw [this]
      by_cases h2 : d₂ i = i
      · rw [ite_eq_left h2]; exact hθ i
      · rw [ite_eq_right h2]; exact (hθ i).trans (h₂.vote i hiT h2)
    · have hiU := Finset.mem_sdiff.2 ⟨hi, hiT⟩
      have h' : d i = d₁ i := by simp [d, hiT]
      have : g i = g₁ i := by simp [g, hiT]
      rw [this]; exact h₁.vote i hiU (h' ▸ hdi)
  · intro i hi j hj hR hgj
    by_cases hiT : i ∈ T
    · rw [hu i hiT]
      have hlow : θ' i ≤ if d₂ i = i then θ' i else w' (g₂ i) := by
        by_cases h2 : d₂ i = i
        · simp [h2]
        · rw [ite_eq_right h2]; exact h₂.vote i hiT h2
      by_cases hjT : j ∈ T
      · rw [hwg j hjT]
        by_cases hg : g₂ j = i
        · by_cases hO : O i
          · have : w' (g₂ j) = θ' i := by simp [w', θ', hg, hO]
            rw [this]; exact hlow
          · exact absurd (by simp [g, hjT, hg, hO]) hgj
        · exact h₂.best i hiT j hjT hR hg
      · have hjU := Finset.mem_sdiff.2 ⟨hj, hjT⟩
        have hgj' : g j = g₁ j := by simp [g, hjT]
        rw [hgj']
        refine le_trans ?_ hlow
        by_cases hO : O i
        · simp only [θ', hO, ite_true]; exact (hb i hO).2.2.2 j hjU hR
        · simp only [θ', hO, ite_false]
          by_contra hlt
          exact hO ⟨j, hjU, hR, not_le.1 hlt⟩
    · have hiU := Finset.mem_sdiff.2 ⟨hi, hiT⟩
      have hdi : d i = d₁ i := by simp [d, hiT]
      have hgi : g i = g₁ i := by simp [g, hiT]
      rw [hdi, hgi]
      by_cases hjT : j ∈ T
      · have h1 : w (g j) ≤ w A := hmax _ (hgS j hj)
        have h2 := hout i hi hiT j hjT hR
        refine (h1.trans h2).trans ?_
        by_cases h : d₁ i = i
        · simp [h]
        · rw [ite_eq_right h]; exact h₁.vote i hiU h
      · have hgj' : g j = g₁ j := by simp [g, hjT]
        rw [hgj'] at hgj ⊢
        exact h₁.best i hiU j (Finset.mem_sdiff.2 ⟨hj, hjT⟩) hR hgj

/-! ### The delegation games of the paper -/

/-- A delegation game. The types of the agents are independent; `t i` is the probability that the type of
`i` is 1. `q i` is the accuracy of `i`, `e i` the effort of voting, `R i j` says that `j` is a neighbour. -/
structure Game (N : Type*) where
  t : N → ℝ
  q : N → ℝ
  e : N → ℝ
  R : N → N → Prop
  t_nonneg : ∀ i, 0 ≤ t i
  t_le_one : ∀ i, t i ≤ 1
  q_ge : ∀ i, 1 / 2 ≤ q i
  q_le_one : ∀ i, q i ≤ 1
  e_nonneg : ∀ i, 0 ≤ e i
  worth : ∀ i, 1 / 2 ≤ q i - e i

variable {N : Type*}

/-- `p i j`: the probability that two different agents `i` and `j` are of the same type. -/
def Game.p (G : Game N) (i j : N) : ℝ := G.t i * G.t j + (1 - G.t i) * (1 - G.t j)

/-- `g` is the guru of `i` in the profile `d`: following the delegations from `i` leads to `g`, who votes. -/
def IsGuru (d : N → N) (i g : N) : Prop := d g = g ∧ ∃ k : ℕ, d^[k] i = g

/-- The utility of `i` in the profile `d`: accuracy minus effort for a voter; for an agent who delegates, the
chance that the vote of the guru agrees with the type of `i`, and 1/2 if the delegations run into a cycle. -/
noncomputable def Game.u (G : Game N) (d : N → N) (i : N) : ℝ :=
  if d i = i then G.q i - G.e i
  else if h : ∃ g, IsGuru d i g then
    G.q h.choose * G.p i h.choose + (1 - G.q h.choose) * (1 - G.p i h.choose)
  else 1 / 2

/-- A profile is allowed if everybody votes (`d i = i`) or delegates to a neighbour. -/
def Game.Allowed (G : Game N) (d : N → N) : Prop := ∀ i, d i = i ∨ G.R i (d i)

/-- A pure strategy Nash equilibrium: no agent gains by voting or by delegating to another neighbour. -/
def Game.IsNash (G : Game N) (d : N → N) : Prop :=
  G.Allowed d ∧ ∀ i j, (j = i ∨ G.R i j) → G.u (Function.update d i j) i ≤ G.u d i

lemma guru_unique {d : N → N} {i g g' : N} (h : IsGuru d i g) (h' : IsGuru d i g') : g = g' := by
  obtain ⟨hg, k, hk⟩ := h
  obtain ⟨hg', k', hk'⟩ := h'
  have a : d^[k' + k] i = g := by
    rw [Function.iterate_add_apply, hk]; exact Function.iterate_fixed hg k'
  have b : d^[k + k'] i = g' := by
    rw [Function.iterate_add_apply, hk']; exact Function.iterate_fixed hg' k
  rw [← a, ← b, Nat.add_comm]

lemma u_guru (G : Game N) {d : N → N} {i g : N} (hi : d i ≠ i) (h : IsGuru d i g) :
    G.u d i = G.q g * G.p i g + (1 - G.q g) * (1 - G.p i g) := by
  have hex : ∃ g, IsGuru d i g := ⟨g, h⟩
  have : hex.choose = g := guru_unique hex.choose_spec h
  unfold Game.u
  rw [ite_eq_right hi, dite_eq_left hex, this]

/-- If `i` turns to `j` and then has a guru, this guru is the guru of `j` before the change. -/
lemma guru_update {d : N → N} {i j g : N} (hj : j ≠ i) (h : IsGuru (Function.update d i j) i g) :
    g ≠ i ∧ IsGuru d j g := by
  set d' := Function.update d i j with hd'
  have hdi : d' i = j := by simp [hd']
  have hoff : ∀ x, x ≠ i → d' x = d x := fun x hx => by simp [hd', hx]
  obtain ⟨hg, hex⟩ := h
  have hgi : g ≠ i := fun h => hj (by rw [← hdi, ← h, hg])
  refine ⟨hgi, by rw [← hoff g hgi, hg], ?_⟩
  have hk := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → d'^[m] i ≠ g := fun m hm => Nat.find_min hex hm
  set k := Nat.find hex
  have hk0 : k ≠ 0 := fun h0 => hgi (by rw [h0] at hk; exact hk.symm)
  have avoid : ∀ m, 0 < m → m ≤ k → d'^[m] i ≠ i := by
    intro m hm hmk h
    refine hmin (k - m) (by omega) ?_
    have : d'^[(k - m) + m] i = g := by rw [Nat.sub_add_cancel hmk]; exact hk
    rwa [Function.iterate_add_apply, h] at this
  have same : ∀ m, m + 1 ≤ k → d'^[m + 1] i = d^[m] j := by
    intro m
    induction m with
    | zero => intro _; simpa using hdi
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', hoff _ (avoid (m + 1) (by omega) (by omega)),
        ih (by omega), Function.iterate_succ_apply']
  refine ⟨k - 1, ?_⟩
  rw [← same (k - 1) (by omega), Nat.sub_add_cancel (by omega)]; exact hk

/-- **Every delegation game with finitely many agents has a pure strategy Nash equilibrium.** -/
theorem exists_pure_nash [Finite N] (G : Game N) : ∃ d : N → N, G.IsNash d := by
  have := Fintype.ofFinite N
  -- signs of the leanings: the two camps, and those who lean nowhere
  let c : N → ℝ := fun i => 2 * G.t i - 1
  let a : N → ℝ := fun i => 2 * G.q i - 1
  let v : N → ℝ := fun i => 2 * (G.q i - G.e i) - 1
  have hv : ∀ i, 0 ≤ v i := fun i => by have := G.worth i; simp only [v]; linarith
  have ha : ∀ i, 0 ≤ a i := fun i => by have := G.q_ge i; simp only [a]; linarith
  have hacc : ∀ i g, G.q g * G.p i g + (1 - G.q g) * (1 - G.p i g) = 1 / 2 + c i * (c g * a g) / 2 := by
    intro i g; simp only [Game.p, c, a]; ring
  let P : Finset N := Finset.univ.filter fun i => 0 < c i
  let M : Finset N := Finset.univ.filter fun i => c i < 0
  have mP : ∀ i, i ∈ P ↔ 0 < c i := fun i => by simp [P]
  have mM : ∀ i, i ∈ M ↔ c i < 0 := fun i => by simp [M]
  let θ : N → ℝ := fun i => v i / |c i|
  let w : N → ℝ := fun i => |c i| * a i
  obtain ⟨d₁, g₁, r₁, h₁⟩ := exists_stable G.R _ P rfl θ w
  obtain ⟨d₂, g₂, r₂, h₂⟩ := exists_stable G.R _ M rfl θ w
  -- facts that hold in either camp
  let d : N → N := fun i => if i ∈ P then d₁ i else if i ∈ M then d₂ i else i
  have hPM : ∀ i, i ∈ M → i ∉ P := fun i h h' => by
    have := (mM i).1 h; have := (mP i).1 h'; linarith
  have d1 : ∀ i ∈ P, d i = d₁ i := fun i h => by simp [d, h]
  have d2 : ∀ i ∈ M, d i = d₂ i := fun i h => by simp [d, h, hPM i h]
  have guru : ∀ (S : Finset N) (d' g' : N → N) (r' : N → ℕ), Stable S G.R θ w d' g' r' →
      (∀ i ∈ S, d i = d' i) → ∀ n, ∀ i ∈ S, r' i ≤ n → IsGuru d i (g' i) := by
    intro S d' g' r' hS hd n
    induction n with
    | zero =>
      intro i hi hr
      by_cases h : d' i = i
      · rw [hS.self i hi h]; exact ⟨by rw [hd i hi, h], 0, rfl⟩
      · have := (hS.step i hi h).1; omega
    | succ n ih =>
      intro i hi hr
      by_cases h : d' i = i
      · rw [hS.self i hi h]; exact ⟨by rw [hd i hi, h], 0, rfl⟩
      · obtain ⟨hlt, hg⟩ := hS.step i hi h
        obtain ⟨hf, k, hk⟩ := ih (d' i) (hS.dmem i hi) (by omega)
        rw [hg] at hf hk
        exact ⟨hf, k + 1, by rw [Function.iterate_succ_apply, hd i hi]; exact hk⟩
  have camp : ∀ (S : Finset N) (d' g' : N → N) (r' : N → ℕ), Stable S G.R θ w d' g' r' →
      (∀ i ∈ S, d i = d' i) → (∀ i ∈ S, ∀ j ∈ S, 0 < c i * c j) →
      (∀ i ∈ S, ∀ j, j ∉ S → c i * c j ≤ 0) →
      (∀ j, j ∉ S → ∀ g, IsGuru d j g → g ∉ S) →
      ∀ i ∈ S, ∀ j, G.R i j → j ≠ i → G.u (Function.update d i j) i ≤ G.u d i := by
    intro S d' g' r' hS hd hpos hneg hsep i hi j hR hj
    have hci : c i ≠ 0 := fun h => by have := hpos i hi i hi; rw [h] at this; simp at this
    have habs : 0 < |c i| := abs_pos.2 hci
    have hval : ∀ g ∈ S, c i * (c g * a g) = |c i| * w g := by
      intro g hg
      have : c i * c g = |c i| * |c g| := by rw [← abs_mul, abs_of_pos (hpos i hi g hg)]
      simp only [w]; rw [← mul_assoc, this, mul_assoc]
    have hθv : |c i| * θ i = v i := by simp only [θ]; field_simp
    have hgi := guru S d' g' r' hS hd _ i hi le_rfl
    -- the utility in the profile, in the scale of the lemma
    have hui : G.u d i = 1 / 2 + |c i| * (if d' i = i then θ i else w (g' i)) / 2 := by
      by_cases h : d' i = i
      · rw [ite_eq_left h, hθv]
        unfold Game.u
        rw [ite_eq_left (by rw [hd i hi, h])]
        simp only [v]; ring
      · rw [ite_eq_right h, u_guru G (by rw [hd i hi]; exact h) hgi, hacc, hval _ (hS.gmem i hi)]
    have hlow : 1 / 2 ≤ G.u d i := by
      have hθ0 : 0 ≤ θ i := div_nonneg (hv i) (abs_nonneg _)
      have : 0 ≤ (if d' i = i then θ i else w (g' i)) := by
        split_ifs
        · exact hθ0
        · exact mul_nonneg (abs_nonneg _) (ha _)
      rw [hui]; have := mul_nonneg habs.le this; linarith
    have hne : Function.update d i j i ≠ i := by simpa using hj
    by_cases hex : ∃ g, IsGuru (Function.update d i j) i g
    · obtain ⟨g, hg⟩ := hex
      obtain ⟨hgi', hgj⟩ := guru_update hj hg
      rw [u_guru G hne hg, hacc]
      by_cases hjS : j ∈ S
      · have hgg : g = g' j := guru_unique hgj (guru S d' g' r' hS hd _ j hjS le_rfl)
        rw [hgg, hval _ (hS.gmem j hjS), hui]
        have := hS.best i hi j hjS hR (hgg ▸ hgi')
        have := mul_le_mul_of_nonneg_left this habs.le
        linarith
      · have h1 := hneg i hi g (hsep j hjS g hgj)
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (ha g)
        have : c i * (c g * a g) = c i * c g * a g := by ring
        linarith
    · unfold Game.u at hlow ⊢
      rw [ite_eq_right hne, dite_eq_right hex]
      exact hlow
  have sepG : ∀ S : Finset N, (∀ x, x ∉ S → d x ∉ S) → ∀ j, j ∉ S → ∀ g, IsGuru d j g → g ∉ S := by
    rintro S hS j hj g ⟨_, k, hk⟩
    have : ∀ k, d^[k] j ∉ S := by
      intro k
      induction k with
      | zero => exact hj
      | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
    exact hk ▸ this k
  have sP : ∀ x, x ∉ P → d x ∉ P := by
    intro x hx
    by_cases hxM : x ∈ M
    · rw [d2 x hxM]; exact hPM _ (h₂.dmem x hxM)
    · simp [d, hx, hxM]
  have sM : ∀ x, x ∉ M → d x ∉ M := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [d1 x hxP]; exact fun h => hPM _ h (h₁.dmem x hxP)
    · simp [d, hx, hxP]
  refine ⟨d, ?_, ?_⟩
  · intro i
    by_cases hP : i ∈ P
    · rw [d1 i hP]; exact h₁.edge i hP
    · by_cases hM : i ∈ M
      · rw [d2 i hM]; exact h₂.edge i hM
      · left; simp [d, hP, hM]
  -- voting instead: the case j = i
  have voteP : ∀ i, G.q i - G.e i ≤ G.u d i := by
    intro i
    by_cases hdi : d i = i
    · unfold Game.u; rw [ite_eq_left hdi]
    have gen : ∀ (S : Finset N) (d' g' : N → N) (r' : N → ℕ), Stable S G.R θ w d' g' r' →
        (∀ i ∈ S, d i = d' i) → (∀ i ∈ S, ∀ j ∈ S, 0 < c i * c j) → i ∈ S →
        G.q i - G.e i ≤ G.u d i := by
      intro S d' g' r' hS hd hpos hi
      have hci : c i ≠ 0 := fun h => by have := hpos i hi i hi; rw [h] at this; simp at this
      have habs : 0 < |c i| := abs_pos.2 hci
      have hθv : |c i| * θ i = v i := by simp only [θ]; field_simp
      have h := hS.vote i hi (hd i hi ▸ hdi)
      rw [u_guru G hdi (guru S d' g' r' hS hd _ i hi le_rfl), hacc]
      have e1 : c i * c (g' i) = |c i| * |c (g' i)| := by
        rw [← abs_mul, abs_of_pos (hpos i hi _ (hS.gmem i hi))]
      have e2 : c i * (c (g' i) * a (g' i)) = |c i| * w (g' i) := by
        simp only [w]; rw [← mul_assoc, e1, mul_assoc]
      have := mul_le_mul_of_nonneg_left h habs.le
      rw [hθv] at this
      rw [e2]; simp only [v] at this; linarith
    by_cases hP : i ∈ P
    · exact gen P d₁ g₁ r₁ h₁ d1 (fun i hi j hj => mul_pos ((mP i).1 hi) ((mP j).1 hj)) hP
    · by_cases hM : i ∈ M
      · exact gen M d₂ g₂ r₂ h₂ d2
          (fun i hi j hj => mul_pos_of_neg_of_neg ((mM i).1 hi) ((mM j).1 hj)) hM
      · exact absurd (by simp [d, hP, hM]) hdi
  intro i j hj
  by_cases hji : j = i
  · have : G.u (Function.update d i j) i = G.q i - G.e i := by
      unfold Game.u; rw [ite_eq_left (by simp [hji])]
    rw [this]; exact voteP i
  have hR : G.R i j := hj.resolve_left hji
  by_cases hP : i ∈ P
  · exact camp P d₁ g₁ r₁ h₁ d1 (fun i hi j hj => mul_pos ((mP i).1 hi) ((mP j).1 hj))
      (fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos ((mP i).1 hi).le
        (not_lt.1 fun h => hj ((mP j).2 h))) (sepG P sP) i hP j hR hji
  · by_cases hM : i ∈ M
    · exact camp M d₂ g₂ r₂ h₂ d2
        (fun i hi j hj => mul_pos_of_neg_of_neg ((mM i).1 hi) ((mM j).1 hj))
        (fun i hi j hj => mul_nonpos_of_nonpos_of_nonneg ((mM i).1 hi).le
          (not_lt.1 fun h => hj ((mM j).2 h))) (sepG M sM) i hM j hR hji
    · -- an agent who leans nowhere gets 1/2 from everybody
      have hc : c i = 0 := le_antisymm (not_lt.1 fun h => hP ((mP i).2 h))
        (not_lt.1 fun h => hM ((mM i).2 h))
      have hne : Function.update d i j i ≠ i := by simpa using hji
      refine le_trans ?_ ((G.worth i).trans (voteP i))
      by_cases hex : ∃ g, IsGuru (Function.update d i j) i g
      · obtain ⟨g, hg⟩ := hex
        rw [u_guru G hne hg, hacc, hc]; simp
      · unfold Game.u; rw [ite_eq_right hne, dite_eq_right hex]

end Delegation

#print axioms Delegation.exists_pure_nash
