import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset Relation Filter Topology

namespace MinClearing

set_option linter.unusedSectionVars false

open Classical

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]

/-! ### The model of Hoefer and Wilhelmi, Section 2 -/

/-- A financial network: `e` is a debt of `src e` to `dst e` of size `c e`; `b` external assets. -/
structure Net (V E : Type) where
  src : E → V
  dst : E → V
  b : V → ℝ
  c : E → ℝ
  b_nonneg : ∀ v, 0 ≤ b v
  c_pos : ∀ e, 0 < c e

/-- What `v` receives and what it pays under the flow `f`. -/
noncomputable def inn (N : Net V E) (f : E → ℝ) (v : V) : ℝ := ∑ e, if N.dst e = v then f e else 0
noncomputable def out (N : Net V E) (f : E → ℝ) (v : V) : ℝ := ∑ e, if N.src e = v then f e else 0

/-- Total assets, which every bank wants to be large. -/
noncomputable def assets (N : Net V E) (f : E → ℝ) (v : V) : ℝ := N.b v + inn N f v

/-- A strategy profile: `a e x` is paid on `e` when the debtor has assets `x`. Conditions (1)-(3). -/
structure IsStrat (N : Net V E) (a : E → ℝ → ℝ) : Prop where
  mono : ∀ e, Monotone (a e)
  range : ∀ e x, 0 ≤ a e x ∧ a e x ≤ N.c e
  spend : ∀ v x, 0 ≤ x → out N (fun e => a e x) v = min x (out N N.c v)

noncomputable def Feasible (N : Net V E) (a : E → ℝ → ℝ) (f : E → ℝ) : Prop :=
  ∀ e, f e = a e (assets N f (N.src e))

/-- Min-clearing: the least feasible flow. -/
noncomputable def Clearing (N : Net V E) (a : E → ℝ → ℝ) (f : E → ℝ) : Prop := IsLeast {f | Feasible N a f} f

/-- No coalition has a deviation, to any strategies at all, after which each member has more. -/
noncomputable def StrongEq (N : Net V E) (a : E → ℝ → ℝ) (f : E → ℝ) : Prop :=
  Clearing N a f ∧ ¬ ∃ (C : Set V) (a' : E → ℝ → ℝ) (f' : E → ℝ), C.Nonempty ∧ IsStrat N a' ∧
    (∀ e, N.src e ∉ C → a' e = a e) ∧ Clearing N a' f' ∧ ∀ v ∈ C, assets N f v < assets N f' v

/-- `A` is a suitable way to pay the amounts `σ`: monotone, spends all, ends at `σ`. -/
structure Suitable (N : Net V E) (σ : E → ℝ) (A : E → ℝ → ℝ) : Prop where
  mono : ∀ e, MonotoneOn (A e) (Set.Icc 0 (out N σ (N.src e)))
  zero : ∀ e, A e 0 = 0
  full : ∀ e, A e (out N σ (N.src e)) = σ e
  spend : ∀ v x, 0 ≤ x → x ≤ out N σ v → out N (fun e => A e x) v = x

/-- Strategy with ONE vector of thresholds `τ`: first `τ` by `A`, then the rest `c - τ` by `B`. -/
noncomputable def thr (N : Net V E) (τ : E → ℝ) (A B : E → ℝ → ℝ) (e : E) (x : ℝ) : ℝ :=
  A e (max 0 (min x (out N τ (N.src e)))) +
    B e (max 0 (min (x - out N τ (N.src e)) (out N (fun e => N.c e - τ e) (N.src e))))

/-! ### Sums -/

lemma inn_add (N : Net V E) (f g : E → ℝ) (t : ℝ) (v : V) :
    inn N (fun e => f e + t * g e) v = inn N f v + t * inn N g v := by
  unfold inn; rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring

lemma out_add (N : Net V E) (f g : E → ℝ) (t : ℝ) (v : V) :
    out N (fun e => f e + t * g e) v = out N f v + t * out N g v := by
  unfold out; rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring

lemma out_sub (N : Net V E) (f g : E → ℝ) (v : V) :
    out N (fun e => f e - g e) v = out N f v - out N g v := by
  have := out_add N f g (-1) v
  simpa [sub_eq_add_neg] using this

noncomputable def one (e₀ : E) (e : E) : ℝ := if e = e₀ then 1 else 0

lemma inn_one (N : Net V E) (e₀ : E) (v : V) :
    inn N (one e₀) v = if N.dst e₀ = v then 1 else 0 := by
  unfold inn one
  rw [sum_eq_single e₀ (fun e _ h => by simp [h]) (by simp)]; simp

lemma out_one (N : Net V E) (e₀ : E) (v : V) :
    out N (one e₀) v = if N.src e₀ = v then 1 else 0 := by
  unfold out one
  rw [sum_eq_single e₀ (fun e _ h => by simp [h]) (by simp)]; simp

lemma inn_mono (N : Net V E) {f g : E → ℝ} (h : ∀ e, f e ≤ g e) (v : V) : inn N f v ≤ inn N g v :=
  sum_le_sum fun e _ => by split_ifs <;> simp [h e]

lemma out_mono (N : Net V E) {f g : E → ℝ} (h : ∀ e, f e ≤ g e) (v : V) : out N f v ≤ out N g v :=
  sum_le_sum fun e _ => by split_ifs <;> simp [h e]

lemma inn_nonneg (N : Net V E) {f : E → ℝ} (h : ∀ e, 0 ≤ f e) (v : V) : 0 ≤ inn N f v :=
  sum_nonneg fun e _ => by split_ifs <;> simp [h e]

lemma out_nonneg (N : Net V E) {f : E → ℝ} (h : ∀ e, 0 ≤ f e) (v : V) : 0 ≤ out N f v :=
  sum_nonneg fun e _ => by split_ifs <;> simp [h e]

lemma sum_inn (N : Net V E) (f : E → ℝ) (C : Finset V) :
    ∑ v ∈ C, inn N f v = ∑ e, if N.dst e ∈ C then f e else 0 := by
  unfold inn; rw [sum_comm]; exact sum_congr rfl fun e _ => by simp

lemma sum_out (N : Net V E) (f : E → ℝ) (C : Finset V) :
    ∑ v ∈ C, out N f v = ∑ e, if N.src e ∈ C then f e else 0 := by
  unfold out; rw [sum_comm]; exact sum_congr rfl fun e _ => by simp

/-! ### Banks that money can reach -/

noncomputable def Edge (N : Net V E) (x y : V) : Prop := ∃ e, N.src e = x ∧ N.dst e = y
noncomputable def Reach (N : Net V E) (v : V) : Prop := ∃ u, 0 < N.b u ∧ ReflTransGen (Edge N) u v

lemma Reach.edge {N : Net V E} {e : E} (h : Reach N (N.src e)) : Reach N (N.dst e) := by
  obtain ⟨u, hu, hp⟩ := h
  exact ⟨u, hu, hp.tail ⟨e, rfl, rfl⟩⟩

/-- `f` respects assets, and unsaturated debts of reachable banks go up in the ranking `ρ`. -/
structure Good (N : Net V E) (f : E → ℝ) (ρ : V → ℕ) : Prop where
  nonneg : ∀ e, 0 ≤ f e
  le : ∀ e, f e ≤ N.c e
  off : ∀ e, ¬ Reach N (N.src e) → f e = 0
  bal : ∀ v, out N f v ≤ assets N f v
  rank : ∀ e, Reach N (N.src e) → f e < N.c e → ρ (N.src e) < ρ (N.dst e)

noncomputable def Unsat (N : Net V E) (f : E → ℝ) (x y : V) : Prop :=
  ∃ e, N.src e = x ∧ N.dst e = y ∧ Reach N x ∧ f e < N.c e

lemma walk (N : Net V E) (f : E → ℝ) {u v : V} (h : TransGen (Unsat N f) u v) :
    ∃ g : E → ℝ, (∀ e, 0 ≤ g e) ∧ (∀ e, 0 < g e → Reach N (N.src e) ∧ f e < N.c e) ∧
      0 < ∑ e, g e ∧
      ∀ w, inn N g w - out N g w = (if v = w then 1 else 0) - (if u = w then 1 else 0) := by
  have base : ∀ {x y : V}, Unsat N f x y → ∃ e₀ : E, N.src e₀ = x ∧ N.dst e₀ = y ∧
      ∀ e, 0 < one e₀ e → Reach N (N.src e) ∧ f e < N.c e := by
    rintro x y ⟨e₀, h1, h2, h3, h4⟩
    refine ⟨e₀, h1, h2, fun e he => ?_⟩
    have : e = e₀ := by by_contra hne; simp [one, hne] at he
    subst this; exact ⟨h1 ▸ h3, h4⟩
  have o0 : ∀ e₀ e : E, 0 ≤ one e₀ e := fun e₀ e => by unfold one; split_ifs <;> norm_num
  have o1 : ∀ e₀ : E, ∑ e, one e₀ e = 1 := fun e₀ => by simp [one]
  induction h with
  | single h =>
    obtain ⟨e₀, h1, h2, h3⟩ := base h
    exact ⟨one e₀, o0 e₀, h3, by rw [o1]; norm_num, fun w => by rw [inn_one, out_one, h1, h2]⟩
  | tail _ h ih =>
    obtain ⟨g, g0, g1, g2, g3⟩ := ih
    obtain ⟨e₀, h1, h2, h3⟩ := base h
    refine ⟨fun e => g e + 1 * one e₀ e, fun e => by have := g0 e; have := o0 e₀ e; linarith,
      fun e he => ?_, ?_, fun w => ?_⟩
    · rcases (g0 e).lt_or_eq with h' | h'
      · exact g1 e h'
      · exact h3 e (by linarith)
    · rw [sum_add_distrib, ← mul_sum, o1]; linarith
    · rw [inn_add, out_add, inn_one, out_one, h1, h2]; linarith [g3 w]

lemma inn_cont (N : Net V E) (v : V) : Continuous fun f : E → ℝ => inn N f v := by
  unfold inn
  exact continuous_finsetSum _ fun e _ => by
    split_ifs
    · exact continuous_apply e
    · exact continuous_const

lemma out_cont (N : Net V E) (v : V) : Continuous fun f : E → ℝ => out N f v := by
  unfold out
  exact continuous_finsetSum _ fun e _ => by
    split_ifs
    · exact continuous_apply e
    · exact continuous_const

/-- A flow with the largest total has no unsaturated cycle, so it can be ranked. -/
lemma exists_good (N : Net V E) : ∃ f ρ, Good N f ρ := by
  let K : Set (E → ℝ) := Set.pi Set.univ (fun e => Set.Icc 0 (N.c e)) ∩
    ({f | ∀ e, ¬ Reach N (N.src e) → f e = 0} ∩ {f | ∀ v, out N f v ≤ assets N f v})
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun e => isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply e) continuous_const
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_le (out_cont N v)
        (continuous_const.add (inn_cont N v))
  have h0 : (fun _ => 0 : E → ℝ) ∈ K := by
    refine ⟨fun e _ => ⟨le_rfl, (N.c_pos e).le⟩, fun e _ => rfl, fun v => ?_⟩
    simpa [out, assets, inn] using N.b_nonneg v
  obtain ⟨f, ⟨hf1, hf2, hf3⟩, hmax⟩ := hK.exists_isMaxOn ⟨_, h0⟩
    (f := fun f : E → ℝ => ∑ e, f e)
    (continuous_finsetSum _ fun e _ => continuous_apply e).continuousOn
  have f0 : ∀ e, 0 ≤ f e := fun e => (hf1 e trivial).1
  have f1 : ∀ e, f e ≤ N.c e := fun e => (hf1 e trivial).2
  have acyc : ∀ v, ¬ TransGen (Unsat N f) v v := by
    intro v hv
    obtain ⟨g, g0, g1, g2, g3⟩ := walk N f hv
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, f e + t * g e ≤ N.c e := by
      rw [eventually_all]
      intro e
      rcases (g0 e).lt_or_eq with h | h
      · have hc : Continuous fun t : ℝ => f e + t * g e := by fun_prop
        have : ∀ᶠ t in 𝓝 (0 : ℝ), f e + t * g e < N.c e := by
          apply hc.continuousAt.eventually_lt continuousAt_const
          simpa using (g1 e h).2
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
      · exact Eventually.of_forall fun t => by rw [← h]; simpa using f1 e
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have mem : (fun e => f e + t * g e) ∈ K := by
      refine ⟨fun e _ => ⟨by have := f0 e; have := mul_nonneg ht0.le (g0 e); linarith, ht e⟩,
        fun e he => ?_, fun w => ?_⟩
      · have : g e = 0 := by
          rcases (g0 e).lt_or_eq with h | h
          · exact absurd (g1 e h).1 he
          · exact h.symm
        simp [this, hf2 e he]
      · have h3 := g3 w
        have h4 : out N f w ≤ N.b w + inn N f w := hf3 w
        show out N _ w ≤ N.b w + inn N _ w
        rw [out_add, inn_add]
        have : inn N g w = out N g w := by linarith
        rw [this]; linarith
    have := hmax mem
    have h5 : ∑ e, f e + t * ∑ e, g e ≤ ∑ e, f e := by
      rw [mul_sum, ← sum_add_distrib]; exact this
    nlinarith [mul_pos ht0 g2]
  refine ⟨f, fun v => (univ.filter fun u => TransGen (Unsat N f) u v).card, f0, f1, hf2, hf3,
    fun e he hlt => card_lt_card ?_⟩
  have hU : Unsat N f (N.src e) (N.dst e) := ⟨e, rfl, rfl, he, hlt⟩
  rw [Finset.ssubset_iff_of_subset fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.tail hU]
  exact ⟨N.src e, by simpa using TransGen.single hU, by simpa using acyc _⟩

/-- Reachable banks that pay out all their assets under `f`. -/
noncomputable def tight (N : Net V E) (f : E → ℝ) : Finset V :=
  univ.filter fun v => Reach N v ∧ out N f v = assets N f v

/-- Thresholds that leave every reachable bank a strict surplus, with no unsaturated cycle. -/
lemma exists_strict (N : Net V E) :
    ∃ f ρ, Good N f ρ ∧ ∀ v, Reach N v → out N f v < assets N f v := by
  suffices H : ∀ n f ρ, Good N f ρ → (tight N f).card = n →
      ∃ f ρ, Good N f ρ ∧ ∀ v, Reach N v → out N f v < assets N f v by
    obtain ⟨f, ρ, h⟩ := exists_good N
    exact H _ f ρ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f ρ hg hn
  set C := tight N f with hC
  have memC : ∀ v, v ∈ C ↔ Reach N v ∧ out N f v = assets N f v := fun v => by
    simp [hC, tight]
  have gap : ∀ v, Reach N v → v ∉ C → out N f v < assets N f v := fun v hv hvC =>
    lt_of_le_of_ne (hg.bal v) fun h => hvC ((memC v).mpr ⟨hv, h⟩)
  by_cases hne : C = ∅
  · exact ⟨f, ρ, hg, fun v hv => gap v hv (by simp [hne])⟩
  -- moving a little money on one debt
  have move : ∀ (e₀ : E) (t : ℝ) (ρ' : V → ℕ) (w : V), w ∈ C → Reach N (N.src e₀) →
      0 ≤ f e₀ + t → f e₀ + t ≤ N.c e₀ →
      (∀ e, Reach N (N.src e) → f e + t * one e₀ e < N.c e → ρ' (N.src e) < ρ' (N.dst e)) →
      (∀ v, v ∉ C → out N f v ≤ assets N f v →
        out N f v + t * out N (one e₀) v ≤ assets N f v + t * inn N (one e₀) v) →
      (∀ v, Reach N v → v ∉ C →
        out N f v + t * out N (one e₀) v < assets N f v + t * inn N (one e₀) v) →
      (∀ v ∈ C, out N f v + t * out N (one e₀) v ≤ assets N f v + t * inn N (one e₀) v) →
      out N f w + t * out N (one e₀) w < assets N f w + t * inn N (one e₀) w →
      ∃ f ρ, Good N f ρ ∧ ∀ v, Reach N v → out N f v < assets N f v := by
    intro e₀ t ρ' w hw hr h1 h2 h3 h4 h5 h6 h7
    have as : ∀ v, assets N (fun e => f e + t * one e₀ e) v
        = assets N f v + t * inn N (one e₀) v := fun v => by
      unfold assets; rw [inn_add]; ring
    have val : ∀ e, e ≠ e₀ → f e + t * one e₀ e = f e := fun e he => by simp [one, he]
    have val0 : f e₀ + t * one e₀ e₀ = f e₀ + t := by simp [one]
    refine ih _ ?_ (fun e => f e + t * one e₀ e) ρ' ⟨fun e => ?_, fun e => ?_, fun e he => ?_,
      fun v => ?_, h3⟩ rfl
    · rw [← hn]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, hw, fun hbad => ?_⟩
        simp only [tight, mem_filter, mem_univ, true_and] at hbad
        rw [out_add, as] at hbad
        exact h7.ne hbad.2
      · intro v hv
        simp only [tight, mem_filter, mem_univ, true_and] at hv
        rw [out_add, as] at hv
        by_contra hvC
        exact (h5 v hv.1 hvC).ne hv.2
    · by_cases he : e = e₀
      · subst he; rw [val0]; exact h1
      · rw [val e he]; exact hg.nonneg e
    · by_cases he : e = e₀
      · subst he; rw [val0]; exact h2
      · rw [val e he]; exact hg.le e
    · by_cases h : e = e₀
      · subst h; exact absurd hr he
      · rw [val e h]; exact hg.off e he
    · rw [out_add, as]
      by_cases hv : v ∈ C
      · exact h6 v hv
      · exact h4 v hv (hg.bal v)
  by_cases hin : ∃ e, Reach N (N.src e) ∧ N.src e ∉ C ∧ N.dst e ∈ C ∧ f e < N.c e
  · -- a debt into the tight set can be paid a little more
    obtain ⟨e, he1, he2, he3, he4⟩ := hin
    have g := gap _ he1 he2
    have hsd : N.src e ≠ N.dst e := fun h => he2 (h ▸ he3)
    set t := min (N.c e - f e) ((assets N f (N.src e) - out N f (N.src e)) / 2) with ht
    have t0 : 0 < t := lt_min (by linarith) (by linarith)
    have t1 : t ≤ N.c e - f e := min_le_left _ _
    have t2 : t ≤ (assets N f (N.src e) - out N f (N.src e)) / 2 := min_le_right _ _
    have o0 : ∀ e', 0 ≤ one e e' := fun e' => by unfold one; split_ifs <;> norm_num
    refine move e t ρ (N.dst e) he3 he1 (by linarith [hg.nonneg e]) (by linarith)
      (fun e' h1 h2 => hg.rank e' h1 (by nlinarith [mul_nonneg t0.le (o0 e')]))
      (fun v _ hb => ?_) (fun v hr hv => ?_) (fun v hv => ?_) ?_
    · rw [out_one, inn_one]
      by_cases hs : N.src e = v
      · subst hs; simp [hsd.symm]; linarith
      · by_cases hd : N.dst e = v <;> simp [hs, hd] <;> linarith
    · have := gap v hr hv
      rw [out_one, inn_one]
      by_cases hs : N.src e = v
      · subst hs; simp [hsd.symm]; linarith
      · by_cases hd : N.dst e = v <;> simp [hs, hd] <;> linarith
    · have := hg.bal v
      have hs : N.src e ≠ v := fun h => he2 (h ▸ hv)
      rw [out_one, inn_one]
      by_cases hd : N.dst e = v <;> simp [hs, hd] <;> linarith
    · have := hg.bal (N.dst e)
      rw [out_one, inn_one]; simp [hsd]; linarith
  · -- all debts into the tight set are paid in full: put it first in the ranking
    have sat : ∀ e, Reach N (N.src e) → N.src e ∉ C → N.dst e ∈ C → f e = N.c e :=
      fun e h1 h2 h3 => le_antisymm (hg.le e) (not_lt.mp fun h => hin ⟨e, h1, h2, h3, h⟩)
    have hout : ∃ e, N.src e ∈ C ∧ N.dst e ∉ C ∧ 0 < f e := by
      by_contra hno
      have hz : ∀ e, N.src e ∈ C → N.dst e ∉ C → f e = 0 := fun e h1 h2 =>
        le_antisymm (not_lt.mp fun h => hno ⟨e, h1, h2, h⟩) (hg.nonneg e)
      have eq : ∑ v ∈ C, out N f v = ∑ v ∈ C, N.b v + ∑ v ∈ C, inn N f v := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v hv => ((memC v).mp hv).2
      rw [sum_out, sum_inn] at eq
      have dif : ∑ e, ((if N.dst e ∈ C then f e else 0) - (if N.src e ∈ C then f e else 0))
          = ∑ e, if N.dst e ∈ C ∧ N.src e ∉ C then f e else 0 :=
        sum_congr rfl fun e _ => by
          by_cases h1 : N.src e ∈ C <;> by_cases h2 : N.dst e ∈ C <;> simp [h1, h2]
          exact hz e h1 h2
      rw [sum_sub_distrib] at dif
      have nb : 0 ≤ ∑ v ∈ C, N.b v := sum_nonneg fun v _ => N.b_nonneg v
      have t0 : ∀ e ∈ univ, 0 ≤ if N.dst e ∈ C ∧ N.src e ∉ C then f e else 0 := fun e _ => by
        split_ifs; exacts [hg.nonneg e, le_rfl]
      have ni := sum_nonneg t0
      have b0 : ∑ v ∈ C, N.b v = 0 := by linarith
      have i0 : ∑ e, (if N.dst e ∈ C ∧ N.src e ∉ C then f e else 0) = 0 := by linarith
      have b0' := (sum_eq_zero_iff_of_nonneg fun v _ => N.b_nonneg v).mp b0
      have i0' := (sum_eq_zero_iff_of_nonneg t0).mp i0
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨u, hu, hp⟩ := ((memC v).mp hv).1
      have never : ∀ x, ReflTransGen (Edge N) u x → x ∉ C := by
        intro x hx
        induction hx with
        | refl => intro h; exact hu.ne' (b0' u h)
        | tail hy he ihx =>
          intro h
          obtain ⟨e, h1, h2⟩ := he
          subst h1; subst h2
          have h3 := i0' e (mem_univ e)
          rw [ite_eq_left ⟨h, ihx⟩, sat e ⟨u, hu, hy⟩ ihx h] at h3
          exact (N.c_pos e).ne' h3
      exact never v hp hv
    obtain ⟨e, he1, he2, he3⟩ := hout
    have hr := ((memC _).mp he1).1
    have g := gap _ hr.edge he2
    have hsd : N.src e ≠ N.dst e := fun h => he2 (h ▸ he1)
    let M := ∑ v, ρ v + 1
    have hM : ∀ v, ρ v < M := fun v =>
      Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v))
    set t := min (f e) ((assets N f (N.dst e) - out N f (N.dst e)) / 2) with ht
    have t0 : 0 < t := lt_min he3 (by linarith)
    have t1 : t ≤ f e := min_le_left _ _
    have t2 : t ≤ (assets N f (N.dst e) - out N f (N.dst e)) / 2 := min_le_right _ _
    refine move e (-t) (fun v => if v ∈ C then ρ v else ρ v + M) (N.src e) he1 hr (by linarith)
      (by linarith [hg.le e]) (fun e' h1 h2 => ?_)
      (fun v _ hb => ?_) (fun v hr hv => ?_) (fun v hv => ?_) ?_
    · by_cases a1 : N.src e' ∈ C <;> by_cases a2 : N.dst e' ∈ C <;> simp only [a1, a2, ite_true,
        ite_false]
      · have : e' ≠ e := fun h => he2 (h ▸ a2)
        exact hg.rank e' h1 (by simpa [one, this] using h2)
      · have := hM (N.src e'); omega
      · have : e' ≠ e := fun h => a1 (h ▸ he1)
        have h3 := sat e' h1 a1 a2
        simp [one, this, h3] at h2
      · have : e' ≠ e := fun h => a1 (h ▸ he1)
        have := hg.rank e' h1 (by simpa [one, this] using h2)
        omega
    · rw [out_one, inn_one]
      by_cases hd : N.dst e = v
      · subst hd; simp [hsd]; linarith
      · by_cases hs : N.src e = v <;> simp [hs, hd] <;> linarith
    · have := gap v hr hv
      rw [out_one, inn_one]
      by_cases hd : N.dst e = v
      · subst hd; simp [hsd]; linarith
      · by_cases hs : N.src e = v <;> simp [hs, hd] <;> linarith
    · have := hg.bal v
      have hd : N.dst e ≠ v := fun h => he2 (h ▸ hv)
      rw [out_one, inn_one]
      by_cases hs : N.src e = v <;> simp [hs, hd] <;> linarith
    · have := hg.bal (N.src e)
      rw [out_one, inn_one]; simp [hsd.symm]; linarith

/-! ### Least feasible flows -/

lemma assets_mono (N : Net V E) {f g : E → ℝ} (h : ∀ e, f e ≤ g e) (v : V) :
    assets N f v ≤ assets N g v := by unfold assets; linarith [inn_mono N h v]

lemma assets_nonneg (N : Net V E) {f : E → ℝ} (h : ∀ e, 0 ≤ f e) (v : V) : 0 ≤ assets N f v := by
  unfold assets; linarith [inn_nonneg N h v, N.b_nonneg v]

/-- Below every flow `g ≥ 0` that pays at least what the strategies ask lies a feasible one. -/
lemma exists_below (N : Net V E) {a : E → ℝ → ℝ} (ha : IsStrat N a) :
    ∃ m, Feasible N a m ∧
      ∀ g : E → ℝ, (∀ e, 0 ≤ g e) → (∀ e, a e (assets N g (N.src e)) ≤ g e) → ∀ e, m e ≤ g e := by
  let S : Set (E → ℝ) := {g | (∀ e, 0 ≤ g e) ∧ ∀ e, a e (assets N g (N.src e)) ≤ g e}
  have hc : N.c ∈ S := ⟨fun e => (N.c_pos e).le, fun e => (ha.range e _).2⟩
  let m : E → ℝ := fun e => sInf ((fun g : E → ℝ => g e) '' S)
  have bd : ∀ e, BddBelow ((fun g : E → ℝ => g e) '' S) := fun e =>
    ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact hg.1 e⟩
  have le : ∀ g ∈ S, ∀ e, m e ≤ g e := fun g hg e => csInf_le (bd e) ⟨g, hg, rfl⟩
  have m0 : ∀ e, 0 ≤ m e := fun e =>
    le_csInf ⟨_, N.c, hc, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hg.1 e)
  have pre : ∀ e, a e (assets N m (N.src e)) ≤ m e := fun e =>
    le_csInf ⟨_, N.c, hc, rfl⟩ (by
      rintro _ ⟨g, hg, rfl⟩
      exact (ha.mono e (assets_mono N (le g hg) _)).trans (hg.2 e))
  have post : ∀ e, m e ≤ a e (assets N m (N.src e)) :=
    le (fun e => a e (assets N m (N.src e))) ⟨fun e => (ha.range e _).1, fun e =>
      ha.mono e (assets_mono N pre _)⟩
  exact ⟨m, fun e => le_antisymm (post e) (pre e), fun g h1 h2 => le g ⟨h1, h2⟩⟩

lemma feas_nonneg {N : Net V E} {a : E → ℝ → ℝ} (ha : IsStrat N a) {f : E → ℝ}
    (hf : Feasible N a f) (e : E) : 0 ≤ f e := by rw [hf e]; exact (ha.range e _).1

lemma feas_pre {N : Net V E} {a : E → ℝ → ℝ} {f : E → ℝ}
    (hf : Feasible N a f) (e : E) : a e (assets N f (N.src e)) ≤ f e := (hf e).ge

/-- Every profile has a min-clearing state. -/
lemma exists_clearing (N : Net V E) {a : E → ℝ → ℝ} (ha : IsStrat N a) : ∃ f, Clearing N a f := by
  obtain ⟨m, h1, h2⟩ := exists_below N ha
  exact ⟨m, h1, fun g hg => h2 g (feas_nonneg ha hg) (feas_pre hg)⟩

/-- In a min-clearing state only banks that external money can reach pay anything. -/
lemma clearing_off {N : Net V E} {a : E → ℝ → ℝ} (ha : IsStrat N a) {f : E → ℝ}
    (hf : Clearing N a f) (e : E) (he : ¬ Reach N (N.src e)) : f e = 0 := by
  obtain ⟨m, h1, h2⟩ := exists_below N ha
  have f0 := feas_nonneg ha hf.1
  let g : E → ℝ := fun e => if Reach N (N.src e) then f e else 0
  have g0 : ∀ e, 0 ≤ g e := fun e => by simp only [g]; split_ifs; exacts [f0 e, le_rfl]
  have gf : ∀ e, g e ≤ f e := fun e => by simp only [g]; split_ifs; exacts [le_rfl, f0 e]
  have hm := h2 g g0 fun e => by
    by_cases h : Reach N (N.src e)
    · have : g e = f e := by simp [g, h]
      rw [this]; exact (ha.mono e (assets_mono N gf _)).trans (feas_pre hf.1 e)
    · have b0 : N.b (N.src e) = 0 := le_antisymm
        (not_lt.mp fun hb => h ⟨_, hb, ReflTransGen.refl⟩) (N.b_nonneg _)
      have i0 : inn N g (N.src e) = 0 := sum_eq_zero fun e' _ => by
        by_cases hd : N.dst e' = N.src e
        · have : ¬ Reach N (N.src e') := fun h' => h (hd ▸ h'.edge)
          simp [g, this]
        · simp [hd]
      have s := ha.spend (N.src e) 0 le_rfl
      rw [min_eq_left (out_nonneg N (fun e => (N.c_pos e).le) _)] at s
      have := (sum_eq_zero_iff_of_nonneg (fun e' _ => by
        split_ifs; exacts [(ha.range e' _).1, le_rfl])).mp s e (mem_univ e)
      have a0 : a e 0 = 0 := by simpa using this
      have : assets N g (N.src e) = 0 := by unfold assets; rw [b0, i0, add_zero]
      rw [this, a0]; exact g0 e
  have h3 : f e ≤ m e := hf.2 h1 e
  have h4 := hm e
  have : g e = 0 := by simp [g, he]
  linarith [f0 e]

/-! ### Strategies with one vector of thresholds -/

lemma suit_nonneg {N : Net V E} {σ : E → ℝ} {A : E → ℝ → ℝ} (hA : Suitable N σ A)
    (hσ : ∀ e, 0 ≤ σ e) (e : E) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ out N σ (N.src e)) :
    0 ≤ A e y ∧ A e y ≤ σ e := by
  have hT := out_nonneg N hσ (N.src e)
  constructor
  · rw [← hA.zero e]; exact hA.mono e ⟨le_rfl, hT⟩ ⟨h0, h1⟩ h0
  · rw [← hA.full e]; exact hA.mono e ⟨h0, h1⟩ ⟨hT, le_rfl⟩ h1

lemma thr_strat {N : Net V E} {τ : E → ℝ} {A B : E → ℝ → ℝ} (h0 : ∀ e, 0 ≤ τ e)
    (h1 : ∀ e, τ e ≤ N.c e) (hA : Suitable N τ A) (hB : Suitable N (fun e => N.c e - τ e) B) :
    IsStrat N (thr N τ A B) := by
  have hr : ∀ e, 0 ≤ N.c e - τ e := fun e => sub_nonneg.mpr (h1 e)
  have clip : ∀ {T : ℝ}, 0 ≤ T → ∀ x, max 0 (min x T) ∈ Set.Icc 0 T := fun hT x =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have T0 : ∀ v, 0 ≤ out N τ v := out_nonneg N h0
  have R0 : ∀ v, 0 ≤ out N (fun e => N.c e - τ e) v := out_nonneg N hr
  refine ⟨fun e x y hxy => ?_, fun e x => ?_, fun v x hx => ?_⟩
  · unfold thr
    exact add_le_add
      (hA.mono e (clip (T0 _) x) (clip (T0 _) y) (max_le_max le_rfl (min_le_min hxy le_rfl)))
      (hB.mono e (clip (R0 _) _) (clip (R0 _) _)
        (max_le_max le_rfl (min_le_min (by linarith) le_rfl)))
  · have a := suit_nonneg hA h0 e (clip (T0 _) x).1 (clip (T0 _) x).2
    have b := suit_nonneg hB hr e (clip (R0 (N.src e)) (x - out N τ (N.src e))).1
      (clip (R0 _) (x - out N τ (N.src e))).2
    unfold thr
    exact ⟨add_nonneg a.1 b.1, by linarith [a.2, b.2]⟩
  · have e1 : out N (fun e => thr N τ A B e x) v
        = out N (fun e => A e (max 0 (min x (out N τ v)))) v
          + out N (fun e => B e (max 0 (min (x - out N τ v)
              (out N (fun e => N.c e - τ e) v)))) v := by
      unfold out
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : N.src e = v
      · subst h; simp [thr, out]
      · simp [h]
    rw [e1, hA.spend v _ (clip (T0 v) x).1 (clip (T0 v) x).2,
      hB.spend v _ (clip (R0 v) _).1 (clip (R0 v) _).2, out_sub]
    have := T0 v
    have := R0 v
    rw [out_sub] at this
    rcases le_total x (out N τ v) with h | h
    · rw [min_eq_left h, max_eq_right hx, min_eq_left (by linarith : x - out N τ v ≤ _),
        max_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (T0 v)]
      rcases le_total x (out N N.c v) with h' | h'
      · rw [min_eq_left (by linarith : x - out N τ v ≤ _), max_eq_right (by linarith),
          min_eq_left h']; ring
      · rw [min_eq_right (by linarith : _ ≤ x - out N τ v), max_eq_right (by linarith),
          min_eq_right h']; ring

/-- With a strict surplus at every reachable bank the first class is paid in full. -/
lemma first_class {N : Net V E} {τ : E → ℝ} {A B : E → ℝ → ℝ} (h0 : ∀ e, 0 ≤ τ e)
    (h1 : ∀ e, τ e ≤ N.c e) (hoff : ∀ e, ¬ Reach N (N.src e) → τ e = 0)
    (hst : ∀ v, Reach N v → out N τ v < assets N τ v)
    (hA : Suitable N τ A) (hB : Suitable N (fun e => N.c e - τ e) B) {f : E → ℝ}
    (hf : Feasible N (thr N τ A B) f) (e : E) : τ e ≤ f e := by
  have hs := thr_strat h0 h1 hA hB
  have f0 := feas_nonneg hs hf
  have hr : ∀ e, 0 ≤ N.c e - τ e := fun e => sub_nonneg.mpr (h1 e)
  let d : E → ℝ := fun e => max 0 (τ e - f e)
  have d0 : ∀ e, 0 ≤ d e := fun e => le_max_left _ _
  have rich : ∀ e, out N τ (N.src e) ≤ assets N f (N.src e) → τ e ≤ f e := by
    intro e h
    rw [hf e]; unfold thr
    rw [min_eq_right h, max_eq_right (out_nonneg N h0 _), hA.full e]
    have := (suit_nonneg hB hr e (y := max 0 (min (assets N f (N.src e) - out N τ (N.src e))
      (out N (fun e => N.c e - τ e) (N.src e)))) (le_max_left _ _)
      (max_le (out_nonneg N hr _) (min_le_right _ _))).1
    linarith
  have poor : ∀ e, assets N f (N.src e) < out N τ (N.src e) → f e ≤ τ e := by
    intro e h
    have hx := assets_nonneg N f0 (N.src e)
    rw [hf e]; unfold thr
    rw [min_eq_left h.le, max_eq_right hx,
      max_eq_left ((min_le_left _ _).trans (by linarith)), hB.zero e, add_zero]
    exact (suit_nonneg hA h0 e hx h.le).2
  have node : ∀ v, out N d v ≤ inn N d v ∧
      (assets N f v < out N τ v → out N d v < inn N d v) := by
    intro v
    by_cases h : assets N f v < out N τ v
    · have hR : Reach N v := by
        by_contra hv
        have : out N τ v = 0 := sum_eq_zero fun e _ => by
          by_cases he : N.src e = v
          · simp [he, hoff e (he ▸ hv)]
          · simp [he]
        linarith [assets_nonneg N f0 v]
      have e1 : out N d v = out N τ v - out N f v := by
        rw [← out_sub]; unfold out
        refine sum_congr rfl fun e _ => ?_
        by_cases he : N.src e = v
        · subst he; simp only [d, ite_true]; exact max_eq_right (by linarith [poor e h])
        · simp [he]
      have e2 : out N f v = assets N f v := by
        have h3 := hs.spend v _ (assets_nonneg N f0 v)
        rw [min_eq_left (h.le.trans (out_mono N h1 v))] at h3
        rw [← h3]; unfold out
        refine sum_congr rfl fun e _ => ?_
        by_cases he : N.src e = v
        · subst he; simp only [ite_true]; exact hf e
        · simp [he]
      have e3 : inn N τ v - inn N f v ≤ inn N d v := by
        have h4 := inn_mono N (f := fun e => τ e + (-1) * f e) (g := d) (fun e => by
          simp only [d]; exact (le_of_eq (by ring)).trans (le_max_right _ _)) v
        rw [inn_add] at h4; linarith
      have h5 := hst v hR
      have h6 : out N d v < inn N d v := by
        rw [e1, e2]; unfold assets at h5 ⊢; linarith
      exact ⟨h6.le, fun _ => h6⟩
    · refine ⟨?_, fun h' => absurd h' h⟩
      have : out N d v = 0 := sum_eq_zero fun e _ => by
        by_cases he : N.src e = v
        · subst he; simp only [d, ite_true]
          exact max_eq_left (by linarith [rich e (not_lt.mp h)])
        · simp [he]
      rw [this]; exact inn_nonneg N d0 v
  apply rich
  by_contra h
  have lt : ∑ v, out N d v < ∑ v, inn N d v :=
    sum_lt_sum (fun v _ => (node v).1) ⟨N.src e, mem_univ _, (node _).2 (not_le.mp h)⟩
  rw [sum_out, sum_inn] at lt
  simp at lt

/-- **One vector of thresholds per bank is enough.** In every network there are thresholds `τ` such
that, in whatever monotone way the banks pay inside the two classes, the min-clearing state is a
strong equilibrium, even against deviations to arbitrary strategies. -/
theorem single_threshold (N : Net V E) :
    ∃ τ : E → ℝ, (∀ e, 0 ≤ τ e ∧ τ e ≤ N.c e) ∧
      ∀ A B, Suitable N τ A → Suitable N (fun e => N.c e - τ e) B →
        IsStrat N (thr N τ A B) ∧ ∃ f, StrongEq N (thr N τ A B) f := by
  obtain ⟨τ, ρ, hg, hst⟩ := exists_strict N
  refine ⟨τ, fun e => ⟨hg.nonneg e, hg.le e⟩, fun A B hA hB => ?_⟩
  have hs := thr_strat hg.nonneg hg.le hA hB
  obtain ⟨f, hf⟩ := exists_clearing N hs
  refine ⟨hs, f, hf, ?_⟩
  rintro ⟨C, a', f', ⟨v₀, hv₀⟩, ha', heq, hf', himp⟩
  -- take a bank that gained and is lowest in the ranking
  let G : Finset V := univ.filter fun v => assets N f v < assets N f' v
  have hG : G.Nonempty := ⟨v₀, by simpa [G] using himp v₀ hv₀⟩
  obtain ⟨v, hv, hmin⟩ := G.exists_min_image ρ hG
  have hv : assets N f v < assets N f' v := by simpa [G] using hv
  obtain ⟨e, he, hlt⟩ : ∃ e, N.dst e = v ∧ f e < f' e := by
    by_contra hno
    have : inn N f' v ≤ inn N f v := sum_le_sum fun e _ => by
      by_cases h : N.dst e = v
      · simp only [h, ite_true]; exact not_lt.mp fun h' => hno ⟨e, h, h'⟩
      · simp [h]
    unfold assets at hv; linarith
  have hR : Reach N (N.src e) := by
    by_contra h
    have := clearing_off ha' hf' e h
    linarith [feas_nonneg hs hf.1 e]
  have hc : f e < N.c e := hlt.trans_le (by rw [hf'.1 e]; exact (ha'.range e _).2)
  have up := hg.rank e hR
    ((first_class hg.nonneg hg.le hg.off hst hA hB hf.1 e).trans_lt hc)
  have hu : assets N f (N.src e) < assets N f' (N.src e) := by
    by_cases h : N.src e ∈ C
    · exact himp _ h
    · by_contra h'
      have := (hs.mono e) (not_lt.mp h')
      rw [← hf.1 e, ← heq e h, ← hf'.1 e] at this
      linarith
  have := hmin (N.src e) (by simpa [G] using hu)
  rw [he] at up; omega

end

end MinClearing

#print axioms MinClearing.single_threshold
#print axioms MinClearing.exists_clearing
