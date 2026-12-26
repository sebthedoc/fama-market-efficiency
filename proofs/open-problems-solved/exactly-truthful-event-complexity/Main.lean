import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.IntervalCases

/-!
Frongillo, Gomez, Thilagar, Waggoner, "Efficient Competitions and Online Learning with Strategic
Forecasters" (arXiv 2102.08358v2): the best known exactly truthful forecaster selection needs
Θ(n log n) events. A knockout bracket on disjoint random blocks of events is strictly truthful and
(ε,δ)-accurate with 26000 n (1 + ln(1/δ)) / ε² events.
-/

open Finset

namespace Knockout

noncomputable section

/-! ### One match: majority of independent points -/

variable {τ : Type*} [DecidableEq τ]

/-- Payoff of a set `S` of points won out of the block `B`. -/
def g (B S : Finset τ) : ℝ := if B.card < 2 * S.card then 1 else if 2 * S.card = B.card then 1/2 else 0

/-- Probability of winning the match when point `t` is won with probability `f t`. -/
def W (B : Finset τ) (f : τ → ℝ) : ℝ :=
  ∑ S ∈ B.powerset, g B S * ((∏ t ∈ S, f t) * ∏ t ∈ B \ S, (1 - f t))

lemma g_nonneg (B S : Finset τ) : 0 ≤ g B S := by unfold g; split_ifs <;> norm_num
lemma g_le_one (B S : Finset τ) : g B S ≤ 1 := by unfold g; split_ifs <;> norm_num

lemma mass_one (B : Finset τ) (f : τ → ℝ) :
    ∑ S ∈ B.powerset, (∏ t ∈ S, f t) * ∏ t ∈ B \ S, (1 - f t) = 1 := by
  rw [← prod_add]; simp

lemma term_nonneg {B S : Finset τ} {f : τ → ℝ} (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1) (hS : S ⊆ B) :
    0 ≤ (∏ t ∈ S, f t) * ∏ t ∈ B \ S, (1 - f t) :=
  mul_nonneg (prod_nonneg fun t ht => (h t (hS ht)).1)
    (prod_nonneg fun t ht => by linarith [(h t (mem_sdiff.1 ht).1).2])

lemma W_nonneg {B : Finset τ} {f : τ → ℝ} (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1) : 0 ≤ W B f :=
  sum_nonneg fun S hS => mul_nonneg (g_nonneg _ _) (term_nonneg h (mem_powerset.1 hS))

lemma W_le_one {B : Finset τ} {f : τ → ℝ} (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1) : W B f ≤ 1 := by
  refine le_trans (sum_le_sum fun S hS =>
    mul_le_of_le_one_left (term_nonneg h (mem_powerset.1 hS)) (g_le_one _ _)) (le_of_eq (mass_one B f))

lemma W_compl (B : Finset τ) (f : τ → ℝ) : W B (fun t => 1 - f t) = 1 - W B f := by
  have key : W B (fun t => 1 - f t) =
      ∑ S ∈ B.powerset, (1 - g B S) * ((∏ t ∈ S, f t) * ∏ t ∈ B \ S, (1 - f t)) := by
    unfold W
    refine sum_nbij' (fun S => B \ S) (fun S => B \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _; exact mem_powerset.2 sdiff_subset
    · intro S _; exact mem_powerset.2 sdiff_subset
    · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
    · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
    · intro S hS
      have hS' := mem_powerset.1 hS
      have hc := card_sdiff_of_subset hS'
      have hle := card_le_card hS'
      have hg : g B S = 1 - g B (B \ S) := by
        unfold g; rw [hc]
        split_ifs <;> first | (exfalso; omega) | norm_num
      simp only [sub_sub_cancel, Finset.sdiff_sdiff_eq_self hS']
      rw [hg]; ring
  rw [key, W]
  simp only [sub_mul, one_mul]
  rw [sum_sub_distrib, mass_one]

lemma W_split (B : Finset τ) (f : τ → ℝ) {a : τ} (ha : a ∈ B) :
    W B f = f a * (∑ S ∈ (B.erase a).powerset, g B (insert a S) *
        ((∏ t ∈ S, f t) * ∏ t ∈ B.erase a \ S, (1 - f t)))
      + (1 - f a) * ∑ S ∈ (B.erase a).powerset, g B S *
        ((∏ t ∈ S, f t) * ∏ t ∈ B.erase a \ S, (1 - f t)) := by
  have hB : insert a (B.erase a) = B := insert_erase ha
  unfold W
  conv_lhs => rw [show B.powerset = (insert a (B.erase a)).powerset by rw [hB]]
  rw [sum_powerset_insert (notMem_erase a B), mul_sum, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => notMem_erase a B (mem_powerset.1 hS h)
    have e : B \ insert a S = B.erase a \ S := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [prod_insert haS, e]; ring
  · refine sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => notMem_erase a B (mem_powerset.1 hS h)
    have e : B \ S = insert a (B.erase a \ S) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x = a
        · exact Or.inl hx
        · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
      · rintro (rfl | ⟨⟨_, h1⟩, h2⟩)
        exacts [⟨ha, haS⟩, ⟨h1, h2⟩]
    have hn : a ∉ B.erase a \ S := fun h => notMem_erase a B (mem_sdiff.1 h).1
    rw [e, prod_insert hn]; ring

lemma g_mono (B S : Finset τ) (a : τ) : g B S ≤ g B (insert a S) := by
  have h := card_le_card (subset_insert a S)
  unfold g
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Raising one point probability raises the chance to win; strictly if the others are inside (0,1). -/
lemma W_step {B : Finset τ} {f f' : τ → ℝ} {a : τ} (ha : a ∈ B)
    (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1) (he : ∀ t ∈ B, t ≠ a → f' t = f t) (hle : f a ≤ f' a) :
    W B f ≤ W B f' ∧ ((∀ t ∈ B, 0 < f t ∧ f t < 1) → f a < f' a → W B f < W B f') := by
  have hsub : ∀ S ∈ (B.erase a).powerset,
      (∏ t ∈ S, f' t) * ∏ t ∈ B.erase a \ S, (1 - f' t)
        = (∏ t ∈ S, f t) * ∏ t ∈ B.erase a \ S, (1 - f t) := by
    intro S hS
    congr 1
    · refine prod_congr rfl fun t ht => ?_
      have := mem_erase.1 (mem_powerset.1 hS ht)
      exact he t this.2 this.1
    · refine prod_congr rfl fun t ht => ?_
      have := mem_erase.1 (mem_sdiff.1 ht).1
      rw [he t this.2 this.1]
  set V1 := ∑ S ∈ (B.erase a).powerset, g B (insert a S) *
    ((∏ t ∈ S, f t) * ∏ t ∈ B.erase a \ S, (1 - f t)) with hV1
  set V0 := ∑ S ∈ (B.erase a).powerset, g B S *
    ((∏ t ∈ S, f t) * ∏ t ∈ B.erase a \ S, (1 - f t)) with hV0
  have e1 : W B f = f a * V1 + (1 - f a) * V0 := W_split B f ha
  have e2 : W B f' = f' a * V1 + (1 - f' a) * V0 := by
    rw [W_split B f' ha, hV1, hV0]
    congr 1
    · congr 1; exact sum_congr rfl fun S hS => by rw [hsub S hS]
    · congr 1; exact sum_congr rfl fun S hS => by rw [hsub S hS]
  have h' : ∀ t ∈ B.erase a, 0 ≤ f t ∧ f t ≤ 1 := fun t ht => h t (mem_erase.1 ht).2
  have hV : V0 ≤ V1 := sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_right (g_mono B S a) (term_nonneg h' (mem_powerset.1 hS))
  have ediff : W B f' - W B f = (f' a - f a) * (V1 - V0) := by rw [e1, e2]; ring
  constructor
  · have := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hV)
    linarith
  · intro hint hlt
    have hpos : V0 < V1 := by
      have hc : (B.card - 1) / 2 ≤ (B.erase a).card := by
        rw [card_erase_of_mem ha]; omega
      obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hc
      refine sum_lt_sum (fun T hT => mul_le_mul_of_nonneg_right (g_mono B T a)
        (term_nonneg h' (mem_powerset.1 hT))) ⟨S, mem_powerset.2 hS, ?_⟩
      have haS : a ∉ S := fun hx => notMem_erase a B (hS hx)
      have hB : 1 ≤ B.card := card_pos.2 ⟨a, ha⟩
      refine mul_lt_mul_of_pos_right ?_ (mul_pos (prod_pos fun t ht => ?_) (prod_pos fun t ht => ?_))
      · have c2 := card_insert_of_notMem haS
        unfold g; rw [c2]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · exact (hint t (mem_erase.1 (hS ht)).2).1
      · have := (hint t (mem_erase.1 (mem_sdiff.1 ht).1).2).2; linarith
    have := mul_pos (sub_pos.2 hlt) (sub_pos.2 hpos)
    linarith

lemma W_mono {B : Finset τ} {f f' : τ → ℝ} (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1)
    (h' : ∀ t ∈ B, 0 ≤ f' t ∧ f' t ≤ 1) (hle : ∀ t ∈ B, f t ≤ f' t) : W B f ≤ W B f' := by
  have key : ∀ C : Finset τ, C ⊆ B → W B f ≤ W B (fun t => if t ∈ C then f' t else f t) := by
    intro C
    induction C using Finset.induction with
    | empty => intro _; simp
    | insert a C haC ih =>
      intro hC
      have haB : a ∈ B := hC (mem_insert_self _ _)
      refine le_trans (ih fun x hx => hC (mem_insert_of_mem hx)) (W_step (a := a) haB ?_ ?_ ?_).1
      · intro t ht; split_ifs; exacts [h' t ht, h t ht]
      · intro t _ hta; simp [mem_insert, hta]
      · simp only [haC, if_false, mem_insert_self, if_true]; exact hle a haB
  refine le_trans (key B Subset.rfl) (le_of_eq ?_)
  unfold W
  refine sum_congr rfl fun S hS => ?_
  congr 2
  · exact prod_congr rfl fun t ht => by simp [mem_powerset.1 hS ht]
  · exact prod_congr rfl fun t ht => by simp [(mem_sdiff.1 ht).1]

/-- Winning is possible and losing is possible when every point is uncertain. -/
lemma W_pos {B : Finset τ} {f : τ → ℝ} (h : ∀ t ∈ B, 0 < f t ∧ f t < 1) : 0 < W B f := by
  have h' : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1 := fun t ht => ⟨(h t ht).1.le, (h t ht).2.le⟩
  refine sum_pos' (fun S hS => mul_nonneg (g_nonneg _ _) (term_nonneg h' (mem_powerset.1 hS)))
    ⟨B, mem_powerset.2 Subset.rfl, mul_pos ?_ (mul_pos (prod_pos fun t ht => (h t ht).1) (by simp))⟩
  unfold g
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma W_chernoff {B : Finset τ} {f : τ → ℝ} (h : ∀ t ∈ B, 0 ≤ f t ∧ f t ≤ 1) {l : ℝ} (hl : 0 ≤ l) :
    W B f ≤ ∏ t ∈ B, (f t * Real.exp l + (1 - f t) * Real.exp (-l)) := by
  rw [prod_add]
  refine sum_le_sum fun S hS => ?_
  have hS' := mem_powerset.1 hS
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  have hg : g B S ≤ Real.exp l ^ S.card * Real.exp (-l) ^ (B \ S).card := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, card_sdiff_of_subset hS']
    have hle := card_le_card hS'
    have e : (S.card : ℝ) * l + ((B.card - S.card : ℕ) : ℝ) * (-l)
        = l * (2 * (S.card : ℝ) - B.card) := by rw [Nat.cast_sub hle]; ring
    rw [e]
    have hpos : ∀ x : ℝ, 0 ≤ x → 1 ≤ Real.exp x := fun x hx => Real.one_le_exp hx
    unfold g
    split_ifs with h1 h2
    · refine hpos _ (mul_nonneg hl ?_)
      have : (B.card : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast h1
      linarith
    · refine le_trans (by norm_num) (hpos _ (mul_nonneg hl ?_))
      have : 2 * (S.card : ℝ) = B.card := by exact_mod_cast h2
      linarith
    · exact (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right hg (term_nonneg h hS')) (le_of_eq ?_)
  ring

/-! ### Independent coordinates -/

variable {m : ℕ} {β : Type*} [Fintype β]

/-- Expectation under independent coordinates with weights `w t`. -/
def Ex (w : Fin m → β → ℝ) (F : (Fin m → β) → ℝ) : ℝ := ∑ x, (∏ t, w t (x t)) * F x

lemma Ex_prod (w : Fin m → β → ℝ) (h : Fin m → β → ℝ) :
    Ex w (fun x => ∏ t, h t (x t)) = ∏ t, ∑ b, w t b * h t b := by
  unfold Ex
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib]

lemma Ex_one (w : Fin m → β → ℝ) (hw : ∀ t, ∑ b, w t b = 1) : Ex w (fun _ => 1) = 1 := by
  have := Ex_prod w (fun _ _ => 1)
  simpa [hw] using this

lemma Ex_add (w : Fin m → β → ℝ) (F G : (Fin m → β) → ℝ) :
    Ex w (fun x => F x + G x) = Ex w F + Ex w G := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma Ex_const_mul (w : Fin m → β → ℝ) (c : ℝ) (F : (Fin m → β) → ℝ) :
    Ex w (fun x => c * F x) = c * Ex w F := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Ex_sum {ι : Type*} (w : Fin m → β → ℝ) (s : Finset ι) (F : ι → (Fin m → β) → ℝ) :
    Ex w (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Ex w (F i) := by
  unfold Ex; rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [mul_sum]

lemma Ex_mono {w : Fin m → β → ℝ} (hw : ∀ t b, 0 ≤ w t b) {F G : (Fin m → β) → ℝ}
    (h : ∀ x, F x ≤ G x) : Ex w F ≤ Ex w G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun t _ => hw t _)

/-- `F` looks only at the coordinates in `S`. -/
def Dep (S : Finset (Fin m)) (F : (Fin m → β) → ℝ) : Prop :=
  ∀ x y, (∀ t ∈ S, x t = y t) → F x = F y

lemma Ex_indep [Nonempty β] (w : Fin m → β → ℝ) (hw : ∀ t, ∑ b, w t b = 1) (S : Finset (Fin m))
    (F G : (Fin m → β) → ℝ) (hF : Dep S F) (hG : Dep Sᶜ G) :
    Ex w (fun x => F x * G x) = Ex w F * Ex w G := by
  classical
  let p : Fin m → Prop := fun t => t ∈ S
  let e := (Equiv.piEquivPiSubtypeProd p (fun _ => β)).symm
  obtain ⟨b0⟩ := ‹Nonempty β›
  let F' : ({t // p t} → β) → ℝ := fun u => F (e (u, fun _ => b0))
  let G' : ({t // ¬ p t} → β) → ℝ := fun v => G (e (fun _ => b0, v))
  have eF : ∀ u v, F (e (u, v)) = F' u := by
    intro u v
    refine hF _ _ fun t ht => ?_
    simp [e, p, ht, Equiv.piEquivPiSubtypeProd]
  have eG : ∀ u v, G (e (u, v)) = G' v := by
    intro u v
    refine hG _ _ fun t ht => ?_
    have : t ∉ S := mem_compl.1 ht
    simp [e, p, this, Equiv.piEquivPiSubtypeProd]
  have eP : ∀ u v, (∏ t, w t (e (u, v) t))
      = (∏ t : {t // p t}, w t.1 (u t)) * ∏ t : {t // ¬ p t}, w t.1 (v t) := by
    intro u v
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine prod_congr (by congr!) fun t _ => ?_
      have : t.1 ∈ S := t.2
      simp [e, p, this, Equiv.piEquivPiSubtypeProd]
    · refine prod_congr (by congr!) fun t _ => ?_
      have : t.1 ∉ S := t.2
      simp [e, p, this, Equiv.piEquivPiSubtypeProd]
  have split : ∀ H : (Fin m → β) → ℝ, Ex w H = ∑ u, ∑ v, (∏ t, w t (e (u, v) t)) * H (e (u, v)) := by
    intro H
    unfold Ex
    rw [← e.sum_comp, Fintype.sum_prod_type]
  have su : ∑ u : ({t // p t} → β), ∏ t : {t // p t}, w t.1 (u t) = 1 := by
    rw [← Fintype.prod_sum (fun (t : {t // p t}) b => w t.1 b)]
    exact prod_eq_one fun t _ => hw _
  have sv : ∑ v : ({t // ¬ p t} → β), ∏ t : {t // ¬ p t}, w t.1 (v t) = 1 := by
    rw [← Fintype.prod_sum (fun (t : {t // ¬ p t}) b => w t.1 b)]
    exact prod_eq_one fun t _ => hw _
  have hFG : Ex w (fun x => F x * G x)
      = (∑ u, (∏ t : {t // p t}, w t.1 (u t)) * F' u)
        * ∑ v, (∏ t : {t // ¬ p t}, w t.1 (v t)) * G' v := by
    rw [split, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [eP, eF, eG]; ring
  have hF1 : Ex w F = ∑ u, (∏ t : {t // p t}, w t.1 (u t)) * F' u := by
    rw [split]
    refine sum_congr rfl fun u _ => ?_
    simp only [eP, eF]
    rw [← sum_mul, ← mul_sum, sv, mul_one]
  have hG1 : Ex w G = ∑ v, (∏ t : {t // ¬ p t}, w t.1 (v t)) * G' v := by
    rw [split, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [eP, eG]
    rw [← sum_mul, ← sum_mul, su, one_mul]
  rw [hFG, hF1, hG1]

lemma Ex_prod_indep [Nonempty β] {κ : Type*} [DecidableEq κ] (w : Fin m → β → ℝ)
    (hw : ∀ t, ∑ b, w t b = 1) (K : Finset κ) (D : κ → Finset (Fin m))
    (F : κ → (Fin m → β) → ℝ) (hF : ∀ k ∈ K, Dep (D k) (F k))
    (hD : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (D k) (D l)) :
    Ex w (fun x => ∏ k ∈ K, F k x) = ∏ k ∈ K, Ex w (F k) := by
  induction K using Finset.induction with
  | empty => simpa using Ex_one w hw
  | insert a K ha ih =>
    have h1 : (fun x => ∏ k ∈ insert a K, F k x) = fun x => F a x * ∏ k ∈ K, F k x := by
      funext x; rw [prod_insert ha]
    rw [h1, prod_insert ha, Ex_indep w hw (D a), ih]
    · exact fun k hk => hF k (mem_insert_of_mem hk)
    · exact fun k hk l hl => hD k (mem_insert_of_mem hk) l (mem_insert_of_mem hl)
    · exact hF a (mem_insert_self _ _)
    · intro x y hxy
      refine prod_congr rfl fun k hk => hF k (mem_insert_of_mem hk) x y fun t ht => hxy t ?_
      have hne : k ≠ a := fun h => ha (h ▸ hk)
      have := hD k (mem_insert_of_mem hk) a (mem_insert_self _ _) hne
      exact mem_compl.2 (Finset.disjoint_left.1 this ht)

/-! ### The bracket -/

/-- Quadratic score. -/
def S (q : ℝ) (y : Bool) : ℝ := 1 - ((if y then 1 else 0) - q) ^ 2

lemma S_mem {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (y : Bool) : 0 ≤ S q y ∧ S q y ≤ 1 := by
  unfold S
  have h1 : 0 ≤ (1 - q)^2 ∧ (1 - q)^2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hq.1, hq.2]⟩
  have h0 : 0 ≤ (0 - q)^2 ∧ (0 - q)^2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hq.1, hq.2]⟩
  cases y
  · simp only [Bool.false_eq_true, ite_false]; constructor <;> linarith [h0.1, h0.2]
  · simp only [ite_true]; constructor <;> linarith [h1.1, h1.2]

variable {n : ℕ} (r : Fin n → Fin m → ℝ)

/-- Probability that the point of event `t` goes to `a` in a match of `a` against `b`. -/
def pt (a b : Fin n) (t : Fin m) (y : Bool) : ℝ := 1/2 + (S (r a t) y - S (r b t) y) / 4

variable {r}

lemma pt_mem (hr : ∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) (a b : Fin n) (t : Fin m) (y : Bool) :
    0 < pt r a b t y ∧ pt r a b t y < 1 := by
  unfold pt
  have h1 := S_mem (hr a t) y
  have h2 := S_mem (hr b t) y
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The nodes: round `k < L` has `2^(L-1-k)` matches. -/
abbrev Node (L : ℕ) := Σ k : Fin L, Fin (2 ^ (L - 1 - (k : ℕ)))

/-- Events of the match `j` of round `k`. -/
def block {L : ℕ} (A : Fin m → Option (Node L)) (k j : ℕ) : Finset (Fin m) :=
  univ.filter fun t => ∃ v : Node L, A t = some v ∧ (v.1 : ℕ) = k ∧ (v.2 : ℕ) = j

variable (r) in
/-- `q(a,b)`: probability that `a` beats `b` in match `j` of round `k`. -/
def q {L : ℕ} (A : Fin m → Option (Node L)) (y : Fin m → Bool) (k j : ℕ) (a b : Fin n) : ℝ :=
  W (block A k j) fun t => pt r a b t (y t)

variable (r) in
/-- `win k j c`: probability that `c` comes out of subtree `j` of height `k`. -/
def win {L : ℕ} (A : Fin m → Option (Node L)) (y : Fin m → Bool) : ℕ → ℕ → Fin n → ℝ
  | 0, j, c => if (c : ℕ) = j then 1 else 0
  | k+1, j, c =>
      win A y k (2*j) c * ((∑ b, win A y k (2*j+1) b * q r A y k j c b)
        + (1 - ∑ b, win A y k (2*j+1) b))
      + win A y k (2*j+1) c * ((∑ b, win A y k (2*j) b * q r A y k j c b)
        + (1 - ∑ b, win A y k (2*j) b))

variable {L : ℕ} {A : Fin m → Option (Node L)} {y : Fin m → Bool}

lemma q_mem (hr : ∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) (k j : ℕ) (a b : Fin n) :
    0 < q r A y k j a b ∧ q r A y k j a b ≤ 1 :=
  ⟨W_pos fun t _ => pt_mem hr a b t (y t),
    W_le_one fun t _ => ⟨(pt_mem hr a b t (y t)).1.le, (pt_mem hr a b t (y t)).2.le⟩⟩

lemma q_add (k j : ℕ) (a b : Fin n) : q r A y k j a b + q r A y k j b a = 1 := by
  have e : (fun t => pt r b a t (y t)) = fun t => 1 - pt r a b t (y t) := by
    funext t; unfold pt; ring
  unfold q; rw [e, W_compl]; ring

/-- Only the forecasters in the slots of a subtree can come out of it. -/
lemma win_support : ∀ (k j : ℕ) (c : Fin n), (c : ℕ) / 2 ^ k ≠ j → win r A y k j c = 0 := by
  intro k
  induction k with
  | zero => intro j c h; simp only [pow_zero, Nat.div_one] at h; simp [win, h]
  | succ k ih =>
    intro j c h
    have e : (c : ℕ) / 2 ^ (k+1) = (c : ℕ) / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e] at h
    rw [win, ih (2*j) c (by omega), ih (2*j+1) c (by omega)]
    ring

/-- The slot range of subtree `j` of height `k` contains a forecaster. -/
def mass (A : Fin m → Option (Node L)) (y : Fin m → Bool) (r : Fin n → Fin m → ℝ) (k j : ℕ) : ℝ :=
  ∑ c, win r A y k j c

lemma match_total (k j : ℕ) (X Z : Fin n → ℝ) :
    (∑ c, X c * ((∑ b, Z b * q r A y k j c b) + (1 - ∑ b, Z b)))
      + (∑ c, Z c * ((∑ b, X b * q r A y k j c b) + (1 - ∑ b, X b)))
      = (∑ c, X c) + (∑ c, Z c) - (∑ c, X c) * (∑ c, Z c) := by
  have h : (∑ c, X c * (∑ b, Z b * q r A y k j c b))
      + (∑ c, Z c * (∑ b, X b * q r A y k j c b)) = (∑ c, X c) * (∑ c, Z c) := by
    have h2 : (∑ c, Z c * (∑ b, X b * q r A y k j c b))
        = ∑ c, ∑ b, X c * (Z b * q r A y k j b c) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h2]
    rw [sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have := q_add (r := r) (A := A) (y := y) k j c b
    linear_combination (X c * Z b) * this
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  linear_combination h

/-- A subtree whose first slot is a forecaster puts out exactly one; otherwise none. -/
lemma mass_eq (k : ℕ) : ∀ j, mass A y r k j = if j * 2 ^ k < n then 1 else 0 := by
  induction k with
  | zero =>
    intro j
    simp only [mass, win, pow_zero, mul_one]
    split_ifs with h
    · rw [sum_eq_single (⟨j, h⟩ : Fin n)]
      · simp
      · intro c _ hc; rw [if_neg]; exact fun e => hc (Fin.ext e)
      · simp
    · exact sum_eq_zero fun c _ => if_neg (by omega)
  | succ k ih =>
    intro j
    have : mass A y r (k+1) j
        = mass A y r k (2*j) + mass A y r k (2*j+1) - mass A y r k (2*j) * mass A y r k (2*j+1) := by
      simp only [mass, win, sum_add_distrib]
      exact match_total k j _ _
    rw [this, ih, ih]
    have e1 : 2 * j * 2 ^ k = j * 2 ^ (k+1) := by rw [pow_succ]; ring
    have e2 : (2 * j + 1) * 2 ^ k = j * 2 ^ (k+1) + 2 ^ k := by rw [pow_succ]; ring
    rw [e1, e2]
    by_cases h1 : j * 2 ^ (k+1) + 2 ^ k < n
    · have h2 : j * 2 ^ (k+1) < n := lt_of_le_of_lt (Nat.le_add_right _ _) h1
      simp [h1, h2]
    · by_cases h2 : j * 2 ^ (k+1) < n <;> simp [h1, h2]

lemma win_nonneg (hr : ∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) :
    ∀ (k j : ℕ) (c : Fin n), 0 ≤ win r A y k j c := by
  intro k
  induction k with
  | zero => intro j c; simp only [win]; split_ifs <;> norm_num
  | succ k ih =>
    intro j c
    have side : ∀ j', 0 ≤ (∑ b, win r A y k j' b * q r A y k j c b) + (1 - ∑ b, win r A y k j' b) := by
      intro j'
      have h1 : 0 ≤ ∑ b, win r A y k j' b * q r A y k j c b :=
        sum_nonneg fun b _ => mul_nonneg (ih _ _) (q_mem hr _ _ _ _).1.le
      have h2 := mass_eq (r := r) (A := A) (y := y) k j'
      unfold mass at h2
      have h3 : (∑ b, win r A y k j' b) ≤ 1 := by rw [h2]; split_ifs <;> norm_num
      linarith
    exact add_nonneg (mul_nonneg (ih _ _) (side _)) (mul_nonneg (ih _ _) (side _))

/-- The other child. -/
def sib (s : ℕ) : ℕ := if s % 2 = 0 then s + 1 else s - 1

variable (r) in
/-- Chance that `i` passes round `k`, given that it got there. -/
def adv (A : Fin m → Option (Node L)) (y : Fin m → Bool) (i : Fin n) (k : ℕ) : ℝ :=
  (∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b * q r A y k ((i:ℕ) / 2^(k+1)) i b)
    + (1 - ∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b)

lemma win_step (i : Fin n) (k : ℕ) :
    win r A y (k+1) ((i:ℕ) / 2^(k+1)) i = win r A y k ((i:ℕ) / 2^k) i * adv r A y i k := by
  have e : (i : ℕ) / 2 ^ (k+1) = (i : ℕ) / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold adv sib
  rw [e, win]
  rcases Nat.mod_two_eq_zero_or_one ((i:ℕ) / 2^k) with h | h
  · have h0 : 2 * ((i:ℕ) / 2 ^ k / 2) = (i:ℕ) / 2 ^ k := by omega
    have z : win r A y k (2 * ((i:ℕ) / 2 ^ k / 2) + 1) i = 0 := win_support _ _ _ (by omega)
    rw [z, h0, if_pos h]; ring
  · have h1 : 2 * ((i:ℕ) / 2 ^ k / 2) + 1 = (i:ℕ) / 2 ^ k := by omega
    have h2 : 2 * ((i:ℕ) / 2 ^ k / 2) = (i:ℕ) / 2 ^ k - 1 := by omega
    have z : win r A y k (2 * ((i:ℕ) / 2 ^ k / 2)) i = 0 := win_support _ _ _ (by omega)
    rw [z, h1, h2, if_neg (by omega : ¬ (i:ℕ) / 2^k % 2 = 0)]; ring

lemma win_eq_prod (i : Fin n) (K : ℕ) :
    win r A y K ((i:ℕ) / 2^K) i = ∏ k ∈ range K, adv r A y i k := by
  induction K with
  | zero => simp [win]
  | succ K ih => rw [prod_range_succ, win_step, ih]

/-! ### What a subtree looks at -/

/-- Events of all matches inside subtree `j` of height `k`. -/
def under (A : Fin m → Option (Node L)) (k j : ℕ) : Finset (Fin m) :=
  univ.filter fun t => ∃ v : Node L, A t = some v ∧ (v.1 : ℕ) < k ∧ (v.2 : ℕ) / 2 ^ (k - 1 - v.1) = j

lemma under_child (k j j' : ℕ) (h : j' / 2 = j) : under A k j' ⊆ under A (k+1) j := by
  intro t ht
  simp only [under, mem_filter, mem_univ, true_and] at ht ⊢
  obtain ⟨v, hv, hk, hj⟩ := ht
  refine ⟨v, hv, by omega, ?_⟩
  have : k + 1 - 1 - (v.1:ℕ) = (k - 1 - (v.1:ℕ)) + 1 := by omega
  rw [this, pow_succ, ← Nat.div_div_eq_div_mul, hj, h]

lemma block_under (k j : ℕ) : block A k j ⊆ under A (k+1) j := by
  intro t ht
  simp only [under, block, mem_filter, mem_univ, true_and] at ht ⊢
  obtain ⟨v, hv, hk, hj⟩ := ht
  refine ⟨v, hv, by omega, ?_⟩
  have : k + 1 - 1 - (v.1:ℕ) = 0 := by omega
  rw [this, pow_zero, Nat.div_one, hj]

lemma q_dep (k j : ℕ) (a b : Fin n) (y' : Fin m → Bool) (h : ∀ t ∈ block A k j, y t = y' t) :
    q r A y k j a b = q r A y' k j a b := by
  unfold q W
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.1 hS
  congr 2
  · exact prod_congr rfl fun t ht => by dsimp only; rw [h t (hS' ht)]
  · exact prod_congr rfl fun t ht => by dsimp only; rw [h t (mem_sdiff.1 ht).1]

lemma win_dep : ∀ (k j : ℕ) (c : Fin n) (y y' : Fin m → Bool),
    (∀ t ∈ under A k j, y t = y' t) → win r A y k j c = win r A y' k j c := by
  intro k
  induction k with
  | zero => intro j c y y' _; simp [win]
  | succ k ih =>
    intro j c y y' h
    have c1 : ∀ j', j' / 2 = j → ∀ d, win r A y k j' d = win r A y' k j' d := fun j' hj d =>
      ih j' d y y' fun t ht => h t (under_child k j j' hj ht)
    have c2 : ∀ a b, q r A y k j a b = q r A y' k j a b := fun a b =>
      q_dep k j a b y' fun t ht => h t (block_under k j ht)
    simp only [win, c1 (2*j) (by omega), c1 (2*j+1) (by omega), c2]

/-- Events that round `k` of the path of `i` looks at. -/
def path (A : Fin m → Option (Node L)) (i : Fin n) (k : ℕ) : Finset (Fin m) :=
  block A k ((i:ℕ) / 2^(k+1)) ∪ under A k (sib ((i:ℕ) / 2^k))

lemma adv_dep (i : Fin n) (k : ℕ) : Dep (path A i k) (fun y => adv r A y i k) := by
  intro y y' h
  have h1 : ∀ b, win r A y k (sib ((i:ℕ) / 2^k)) b = win r A y' k (sib ((i:ℕ) / 2^k)) b := fun b =>
    win_dep _ _ _ _ _ fun t ht => h t (mem_union_right _ ht)
  have h2 : ∀ b, q r A y k ((i:ℕ) / 2^(k+1)) i b = q r A y' k ((i:ℕ) / 2^(k+1)) i b := fun b =>
    q_dep _ _ _ _ _ fun t ht => h t (mem_union_left _ ht)
  simp only [adv, h1, h2]

lemma path_disjoint (i : Fin n) {k l : ℕ} (hkl : k < l) : Disjoint (path A i k) (path A i l) := by
  rw [disjoint_left]
  intro t ht ht'
  -- what an event of round `k` of the path looks like
  have low : ∀ k', t ∈ path A i k' → ∃ v : Node L, A t = some v ∧
      (((v.1:ℕ) = k' ∧ (v.2:ℕ) = (i:ℕ) / 2^(k'+1)) ∨
       ((v.1:ℕ) < k' ∧ (v.2:ℕ) / 2 ^ (k' - 1 - v.1) = sib ((i:ℕ) / 2^k'))) := by
    intro k' h
    simp only [path, mem_union, block, under, mem_filter, mem_univ, true_and] at h
    rcases h with ⟨v, hv, h1, h2⟩ | ⟨v, hv, h1, h2⟩
    exacts [⟨v, hv, Or.inl ⟨h1, h2⟩⟩, ⟨v, hv, Or.inr ⟨h1, h2⟩⟩]
  obtain ⟨v, hv, hk⟩ := low k ht
  obtain ⟨v', hv', hl⟩ := low l ht'
  have : v = v' := Option.some.inj (hv.symm.trans hv')
  subst this
  have sib2 : ∀ s, sib s / 2 = s / 2 := by intro s; unfold sib; split_ifs <;> omega
  have sibne : ∀ s, sib s ≠ s := by intro s; unfold sib; split_ifs <;> omega
  have dd : ∀ a b : ℕ, (i:ℕ) / 2 ^ a / 2 ^ b = (i:ℕ) / 2 ^ (a + b) := fun a b => by
    rw [pow_add, Nat.div_div_eq_div_mul]
  -- the event lies under the own node `(k, i / 2^(k+1))` or under its sibling subtree
  have hv1 : (v.1:ℕ) ≤ k := by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have anc : (v.2:ℕ) / 2 ^ (k - (v.1:ℕ)) = (i:ℕ) / 2^(k+1) := by
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : k - (v.1:ℕ) = 0 := by omega
      rw [this, pow_zero, Nat.div_one]; exact h2
    · have : k - (v.1:ℕ) = (k - 1 - (v.1:ℕ)) + 1 := by omega
      rw [this, pow_succ, ← Nat.div_div_eq_div_mul, h2, sib2, pow_succ, Nat.div_div_eq_div_mul]
  have anc' : ∀ d, (v.2:ℕ) / 2 ^ (k - (v.1:ℕ) + d) = (i:ℕ) / 2^(k+1+d) := by
    intro d
    rw [pow_add, ← Nat.div_div_eq_div_mul, anc, dd]
  rcases hl with ⟨h1, _⟩ | ⟨h1, h2⟩
  · omega
  · have : l - 1 - (v.1:ℕ) = (k - (v.1:ℕ)) + (l - 1 - k) := by omega
    rw [this, anc' (l - 1 - k)] at h2
    have e : k + 1 + (l - 1 - k) = l := by omega
    rw [e] at h2
    exact sibne _ h2.symm

/-! ### The mechanism -/

/-- Share of the events given to one match of round `k`. -/
def share (L k : ℕ) : ℝ := (4/5) ^ k / 5 / 2 ^ (L - 1 - k)

/-- Probability that an event goes to a given match, or to none. -/
def rho (L : ℕ) : Option (Node L) → ℝ
  | some v => share L v.1
  | none => 1 - ∑ v : Node L, share L v.1

lemma share_pos (L k : ℕ) : 0 < share L k := by unfold share; positivity

lemma share_total (L : ℕ) : ∑ v : Node L, share L v.1 ≤ 1 := by
  rw [Fintype.sum_sigma]
  have e : ∀ k : Fin L, (∑ _j : Fin (2 ^ (L - 1 - (k:ℕ))), share L k) = (4/5 : ℝ) ^ (k:ℕ) / 5 := by
    intro k
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold share; push_cast; field_simp
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun k => (4/5 : ℝ) ^ k / 5), ← Finset.sum_div,
    geom_sum_eq (by norm_num : (4/5:ℝ) ≠ 1)]
  have : (0:ℝ) ≤ (4/5) ^ L := by positivity
  rw [div_le_one (by norm_num), div_le_iff_of_neg (by norm_num)]
  linarith

lemma rho_nonneg (L : ℕ) (o : Option (Node L)) : 0 ≤ rho L o := by
  cases o with
  | none => exact sub_nonneg.2 (share_total L)
  | some v => exact (share_pos _ _).le

lemma rho_sum (L : ℕ) : ∑ o, rho L o = 1 := by
  rw [Fintype.sum_option]; simp only [rho]; ring

/-- The number of rounds. -/
def rounds (n : ℕ) : ℕ := Nat.clog 2 n

/-- The knockout mechanism: probability that `i` is selected on reports `r` and outcomes `y`. -/
def M (r : Fin n → Fin m → ℝ) (y : Fin m → Bool) (i : Fin n) : ℝ :=
  Ex (fun _ : Fin m => rho (rounds n)) fun A => win r A y (rounds n) 0 i

lemma n_le (n : ℕ) : n ≤ 2 ^ rounds n := Nat.le_pow_clog one_lt_two n

lemma M_nonneg (hr : ∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) (i : Fin n) : 0 ≤ M r y i := by
  unfold M
  refine sum_nonneg fun A _ => mul_nonneg (prod_nonneg fun _ _ => rho_nonneg _ _) ?_
  exact win_nonneg hr _ _ _

/-- Exactly one winner. -/
lemma M_sum (hn : 0 < n) (r : Fin n → Fin m → ℝ) (y : Fin m → Bool) : ∑ i, M r y i = 1 := by
  unfold M
  rw [← Ex_sum]
  have : (fun A : Fin m → Option (Node (rounds n)) => ∑ i, win r A y (rounds n) 0 i)
      = fun _ => 1 := by
    funext A
    have := mass_eq (r := r) (A := A) (y := y) (rounds n) 0
    simpa [mass, hn] using this
  rw [this]
  exact Ex_one _ fun _ => rho_sum _

/-! ### Truthfulness -/

/-- Weights of independent events with probabilities `p`. -/
def bw (p : Fin m → ℝ) (t : Fin m) (b : Bool) : ℝ := if b then p t else 1 - p t

lemma bw_sum (p : Fin m → ℝ) (t : Fin m) : ∑ b, bw p t b = 1 := by simp [bw]

lemma bw_nonneg {p : Fin m → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (t : Fin m) (b : Bool) :
    0 ≤ bw p t b := by
  unfold bw; split_ifs; exacts [(hp t).1, by linarith [(hp t).2]]

lemma Ex_W (p : Fin m → ℝ) (B : Finset (Fin m)) (f : Fin m → Bool → ℝ) :
    Ex (bw p) (fun y => W B fun t => f t (y t)) = W B fun t => ∑ b, bw p t b * f t b := by
  unfold W
  rw [Ex_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.1 hS
  rw [Ex_const_mul]
  congr 1
  let h : Fin m → Bool → ℝ := fun t b => (if t ∈ S then f t b else 1) * (if t ∈ B \ S then 1 - f t b else 1)
  have key : ∀ z : Fin m → ℝ, (∀ t, z t = (if t ∈ S then ∑ b, bw p t b * f t b else 1)
        * (if t ∈ B \ S then 1 - ∑ b, bw p t b * f t b else 1)) →
      ∏ t, z t = (∏ t ∈ S, ∑ b, bw p t b * f t b) * ∏ t ∈ B \ S, (1 - ∑ b, bw p t b * f t b) := by
    intro z hz
    simp only [hz, prod_mul_distrib, Fintype.prod_ite_mem]
  have e1 : (fun y : Fin m → Bool => (∏ t ∈ S, f t (y t)) * ∏ t ∈ B \ S, (1 - f t (y t)))
      = fun y => ∏ t, h t (y t) := by
    funext y; simp only [h, prod_mul_distrib, Fintype.prod_ite_mem]
  rw [e1, Ex_prod]
  refine key _ fun t => ?_
  by_cases h1 : t ∈ S
  · have h2 : t ∉ B \ S := fun hx => (mem_sdiff.1 hx).2 h1
    simp [h, h1, h2]
  · by_cases h2 : t ∈ B \ S
    · have h2' := mem_sdiff.1 h2
      simp only [h, h1, h2, if_true, if_false, one_mul]
      simp only [bw, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; ring
    · simp only [h, if_neg h1, if_neg h2, mul_one]; exact bw_sum p t

/-- Expected point probability under the belief of `a`. -/
def mpt (p : Fin m → ℝ) (r : Fin n → Fin m → ℝ) (a b : Fin n) (t : Fin m) : ℝ :=
  ∑ x, bw p t x * pt r a b t x

lemma mpt_eq (p : Fin m → ℝ) (r : Fin n → Fin m → ℝ) (a b : Fin n) (t : Fin m) :
    mpt p r a b t = 1/2 + ((r b t - p t)^2 - (r a t - p t)^2) / 4 := by
  simp only [mpt, bw, pt, S, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; ring

lemma mpt_mem {p : Fin m → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    (hr : ∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) (a b : Fin n) (t : Fin m) :
    0 < mpt p r a b t ∧ mpt p r a b t < 1 := by
  have h1 : (r a t - p t)^2 ≤ 1 := by
    have := hr a t; have := hp t; nlinarith
  have h2 : (r b t - p t)^2 ≤ 1 := by
    have := hr b t; have := hp t; nlinarith
  rw [mpt_eq]
  constructor <;> nlinarith [sq_nonneg (r a t - p t), sq_nonneg (r b t - p t)]

/-- Expected chance of passing round `k`, under the belief of `i`. -/
lemma Ex_adv (p : Fin m → ℝ) (i : Fin n) (k : ℕ) (A : Fin m → Option (Node L)) :
    Ex (bw p) (fun y => adv r A y i k)
      = (∑ b, Ex (bw p) (fun y => win r A y k (sib ((i:ℕ) / 2^k)) b)
            * W (block A k ((i:ℕ) / 2^(k+1))) (mpt p r i b))
        + (1 - ∑ b, Ex (bw p) (fun y => win r A y k (sib ((i:ℕ) / 2^k)) b)) := by
  unfold adv
  have hdis : ∀ b, Ex (bw p) (fun y => win r A y k (sib ((i:ℕ) / 2^k)) b
        * q r A y k ((i:ℕ) / 2^(k+1)) i b)
      = Ex (bw p) (fun y => win r A y k (sib ((i:ℕ) / 2^k)) b)
        * W (block A k ((i:ℕ) / 2^(k+1))) (mpt p r i b) := by
    intro b
    have hW : Ex (bw p) (fun y => q r A y k ((i:ℕ) / 2^(k+1)) i b)
        = W (block A k ((i:ℕ) / 2^(k+1))) (mpt p r i b) := Ex_W p _ (pt r i b)
    rw [← hW]
    refine Ex_indep (bw p) (bw_sum p) (under A k (sib ((i:ℕ) / 2^k))) _ _
      (fun y y' h => win_dep _ _ _ _ _ h) ?_
    intro y y' h
    refine q_dep _ _ _ _ _ fun t ht => h t (mem_compl.2 fun hu => ?_)
    have sib2 : ∀ s, sib s / 2 = s / 2 := by intro s; unfold sib; split_ifs <;> omega
    simp only [block, under, mem_filter, mem_univ, true_and] at ht hu
    obtain ⟨v, hv, h1, _⟩ := ht
    obtain ⟨v', hv', h2, _⟩ := hu
    have : v = v' := Option.some.inj (hv.symm.trans hv')
    subst this
    omega
  have e : (fun y => (∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b * q r A y k ((i:ℕ) / 2^(k+1)) i b)
        + (1 - ∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b))
      = fun y => (∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b * q r A y k ((i:ℕ) / 2^(k+1)) i b)
        + (1 + (-1) * ∑ b, win r A y k (sib ((i:ℕ) / 2^k)) b) := by
    funext y; ring
  rw [e, Ex_add, Ex_add, Ex_const_mul, Ex_sum, Ex_sum, Ex_one _ (bw_sum p)]
  simp only [hdis]
  ring

/-- Expected probability of being selected: the rounds multiply. -/
lemma Ex_win (p : Fin m → ℝ) (i : Fin n) (hi : (i:ℕ) / 2^L = 0) (A : Fin m → Option (Node L)) :
    Ex (bw p) (fun y => win r A y L 0 i) = ∏ k ∈ range L, Ex (bw p) (fun y => adv r A y i k) := by
  have e : (fun y => win r A y L 0 i) = fun y => ∏ k ∈ range L, adv r A y i k := by
    funext y; rw [← win_eq_prod, hi]
  rw [e]
  refine Ex_prod_indep (bw p) (bw_sum p) _ (path A i) _ (fun k _ => adv_dep i k) ?_
  intro k _ l _ hkl
  rcases lt_or_gt_of_ne hkl with h | h
  exacts [path_disjoint i h, (path_disjoint i h).symm]

/-- `i`'s probability of selection under its own belief. -/
def U (p : Fin m → ℝ) (r : Fin n → Fin m → ℝ) (i : Fin n) : ℝ := Ex (bw p) fun y => M r y i

lemma U_eq (p : Fin m → ℝ) (i : Fin n) : U p r i
    = Ex (fun _ : Fin m => rho (rounds n)) fun A =>
        Ex (bw p) fun y => win r A y (rounds n) 0 i := by
  unfold U M Ex
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
lemma strict_truthful (hn : 2 ≤ n) (p r' : Fin n → Fin m → ℝ) (i : Fin n)
    (hp : ∀ j t, 0 ≤ p j t ∧ p j t ≤ 1) (hr : ∀ j t, 0 ≤ r' j t ∧ r' j t ≤ 1)
    (hi : r' i = p i) (s : Fin m → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (hne : s ≠ p i) :
    U (p i) (Function.update r' i s) i < U (p i) r' i := by
  set r2 := Function.update r' i s with hr2def
  have hr2 : ∀ j t, 0 ≤ r2 j t ∧ r2 j t ≤ 1 := by
    intro j t
    by_cases h : j = i
    · subst h; simp [hr2def, hs t]
    · simp [hr2def, h, hr j t]
  set L := rounds n with hL
  have hL0 : 0 < L := Nat.clog_pos one_lt_two hn
  have hiL : (i:ℕ) / 2^L = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le i.2 (n_le n))
  have hother : ∀ b : Fin n, b ≠ i → r2 b = r' b := fun b hb => by simp [hr2def, hb]
  -- subtrees that do not contain `i` ignore `i`'s report
  have hwin : ∀ (A : Fin m → Option (Node L)) (y : Fin m → Bool) (k j : ℕ), (i:ℕ) / 2^k ≠ j →
      ∀ c, win r2 A y k j c = win r' A y k j c := by
    intro A y k
    induction k with
    | zero => intro j _ c; simp [win]
    | succ k ih =>
      intro j hj c
      have e : (i : ℕ) / 2 ^ (k+1) = (i : ℕ) / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [e] at hj
      have h1 := ih (2*j) (by omega)
      have h2 := ih (2*j+1) (by omega)
      have hq : ∀ a b : Fin n, a ≠ i → b ≠ i → q r2 A y k j a b = q r' A y k j a b := by
        intro a b ha hb
        have : (fun t => pt r2 a b t (y t)) = fun t => pt r' a b t (y t) := by
          funext t; simp [pt, hother a ha, hother b hb]
        unfold q; rw [this]
      have hz : ∀ j', (j' = 2*j ∨ j' = 2*j+1) → win r' A y k j' i = 0 := fun j' hj' =>
        win_support _ _ _ (by omega)
      have term : ∀ (j1 j2 : ℕ), (j1 = 2*j ∨ j1 = 2*j+1) → (j2 = 2*j ∨ j2 = 2*j+1) →
          win r' A y k j1 c * ((∑ b, win r' A y k j2 b * q r2 A y k j c b)
              + (1 - ∑ b, win r' A y k j2 b))
          = win r' A y k j1 c * ((∑ b, win r' A y k j2 b * q r' A y k j c b)
              + (1 - ∑ b, win r' A y k j2 b)) := by
        intro j1 j2 hj1 hj2
        by_cases hc : c = i
        · rw [hc, hz j1 hj1, zero_mul, zero_mul]
        · congr 2
          refine sum_congr rfl fun b _ => ?_
          by_cases hb : b = i
          · rw [hb, hz j2 hj2, zero_mul, zero_mul]
          · rw [hq c b hc hb]
      simp only [win, h1, h2]
      rw [term (2*j) (2*j+1) (Or.inl rfl) (Or.inr rfl), term (2*j+1) (2*j) (Or.inr rfl) (Or.inl rfl)]
  have sibne : ∀ s : ℕ, s ≠ sib s := by intro s; unfold sib; split_ifs <;> omega
  -- expected point probabilities: the truth is best
  have hmpt : ∀ b : Fin n, b ≠ i → ∀ t, mpt (p i) r2 i b t ≤ mpt (p i) r' i b t ∧
      (s t ≠ p i t → mpt (p i) r2 i b t < mpt (p i) r' i b t) := by
    intro b hb t
    rw [mpt_eq, mpt_eq, hother b hb, hi]
    have e : r2 i t = s t := by simp [hr2def]
    rw [e]
    constructor
    · nlinarith [sq_nonneg (s t - p i t)]
    · intro h
      have : 0 < (s t - p i t)^2 := by
        have := sub_ne_zero.2 h; positivity
      nlinarith
  set E := fun (r : Fin n → Fin m → ℝ) (A : Fin m → Option (Node L)) (k : ℕ) =>
    Ex (bw (p i)) (fun y => adv r A y i k) with hE
  have hform : ∀ (A : Fin m → Option (Node L)) (k : ℕ),
      let w := fun b => Ex (bw (p i)) (fun y => win r' A y k (sib ((i:ℕ) / 2^k)) b)
      (∀ b, 0 ≤ w b) ∧ w i = 0 ∧ (∑ b, w b) = (if sib ((i:ℕ) / 2^k) * 2^k < n then 1 else 0) ∧
      E r' A k = (∑ b, w b * W (block A k ((i:ℕ) / 2^(k+1))) (mpt (p i) r' i b)) + (1 - ∑ b, w b) ∧
      E r2 A k = (∑ b, w b * W (block A k ((i:ℕ) / 2^(k+1))) (mpt (p i) r2 i b)) + (1 - ∑ b, w b) := by
    intro A k w
    have hw2 : ∀ b, Ex (bw (p i)) (fun y => win r2 A y k (sib ((i:ℕ) / 2^k)) b) = w b := by
      intro b
      refine congrArg _ (funext fun y => ?_)
      exact hwin A y k _ (sibne _) b
    refine ⟨fun b => ?_, ?_, ?_, ?_, ?_⟩
    · exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun t _ => bw_nonneg (hp i) _ _)
        (win_nonneg hr _ _ _)
    · have : (fun y => win r' A y k (sib ((i:ℕ) / 2^k)) i) = fun _ => (0:ℝ) * 0 := by
        funext y; rw [win_support _ _ _ (sibne _), mul_zero]
      simp only [w, this, Ex_const_mul, zero_mul]
      try simp [Ex]
    · simp only [w]
      rw [← Ex_sum]
      have : (fun y => ∑ b, win r' A y k (sib ((i:ℕ) / 2^k)) b)
          = fun _ => (if sib ((i:ℕ) / 2^k) * 2^k < n then (1:ℝ) else 0) * 1 := by
        funext y; rw [mul_one]; exact mass_eq (r := r') (A := A) (y := y) k _
      rw [this, Ex_const_mul, Ex_one _ (bw_sum _), mul_one]
    · exact Ex_adv (p i) i k A
    · simp only [hE, Ex_adv (p i) i k A, hw2]
  have hmem : ∀ (r : Fin n → Fin m → ℝ), (∀ j t, 0 ≤ r j t ∧ r j t ≤ 1) → ∀ (b : Fin n)
      (B : Finset (Fin m)), ∀ t ∈ B, 0 ≤ mpt (p i) r i b t ∧ mpt (p i) r i b t ≤ 1 :=
    fun r h b B t _ => ⟨(mpt_mem (hp i) h i b t).1.le, (mpt_mem (hp i) h i b t).2.le⟩
  have hle : ∀ A k, E r2 A k ≤ E r' A k ∧ 0 < E r2 A k := by
    intro A k
    obtain ⟨h0, hii, hsum, e1, e2⟩ := hform A k
    set w := fun b => Ex (bw (p i)) (fun y => win r' A y k (sib ((i:ℕ) / 2^k)) b) with hw
    have hsum1 : (∑ b, w b) ≤ 1 := by rw [hsum]; split_ifs <;> norm_num
    constructor
    · rw [e1, e2]
      refine add_le_add (sum_le_sum fun b _ => ?_) le_rfl
      by_cases hb : b = i
      · rw [hb, hii]; simp
      · exact mul_le_mul_of_nonneg_left (W_mono (hmem r2 hr2 b _) (hmem r' hr b _)
          fun t _ => (hmpt b hb t).1) (h0 b)
    · rw [e2]
      have hpos : ∀ b, 0 < W (block A k ((i:ℕ) / 2^(k+1))) (mpt (p i) r2 i b) :=
        fun b => W_pos fun t _ => mpt_mem (hp i) hr2 i b t
      rcases lt_or_eq_of_le hsum1 with h | h
      · have : 0 ≤ ∑ b, w b * W (block A k ((i:ℕ) / 2^(k+1))) (mpt (p i) r2 i b) :=
          sum_nonneg fun b _ => mul_nonneg (h0 b) (hpos b).le
        linarith
      · rw [h, sub_self, add_zero]
        obtain ⟨b, _, hb⟩ : ∃ b ∈ univ, (0:ℝ) < w b := by
          by_contra hc
          have : (∑ b, w b) ≤ 0 := sum_nonpos fun b hb => not_lt.1 fun hlt => hc ⟨b, hb, hlt⟩
          linarith
        exact sum_pos' (fun b _ => mul_nonneg (h0 b) (hpos b).le)
          ⟨b, mem_univ _, mul_pos hb (hpos b)⟩
  -- an event on which the reports differ, sent to the final
  obtain ⟨t0, ht0⟩ : ∃ t, s t ≠ p i t := Function.ne_iff.1 hne
  set f := L - 1 with hf
  have hfL : f < L := by omega
  have hfin : (i:ℕ) / 2^(f+1) = 0 := by
    have : f + 1 = L := by omega
    rw [this]; exact hiL
  have hsibn : sib ((i:ℕ) / 2^f) * 2^f < n := by
    have hhalf : 2^f < n := by
      rw [hf, hL]; exact Nat.pow_pred_clog_lt_self 2 hn
    have hlt2 : (i:ℕ) / 2^f < 2 := by
      have : (i:ℕ) / 2^f / 2 = 0 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hfin
      omega
    rcases Nat.lt_or_ge ((i:ℕ) / 2^f) 1 with h | h
    · have e : (i:ℕ) / 2^f = 0 := Nat.lt_one_iff.1 h
      have : sib ((i:ℕ) / 2^f) = 1 := by rw [e]; rfl
      rw [this, one_mul]; exact hhalf
    · have e : (i:ℕ) / 2^f = 1 := le_antisymm (Nat.le_of_lt_succ hlt2) h
      have : sib ((i:ℕ) / 2^f) = 0 := by rw [e]; rfl
      rw [this, zero_mul]; omega
  have hv : (0:ℕ) < 2 ^ (L - 1 - f) := by positivity
  set v : Node L := ⟨⟨f, hfL⟩, ⟨0, hv⟩⟩ with hvdef
  set A0 : Fin m → Option (Node L) := fun _ => some v with hA0
  have hblock : t0 ∈ block A0 f ((i:ℕ) / 2^(f+1)) := by
    simp only [block, mem_filter, mem_univ, true_and]
    exact ⟨v, rfl, rfl, hfin.symm⟩
  have hstrict : E r2 A0 f < E r' A0 f := by
    obtain ⟨h0, hii, hsum, e1, e2⟩ := hform A0 f
    set w := fun b => Ex (bw (p i)) (fun y => win r' A0 y f (sib ((i:ℕ) / 2^f)) b) with hw
    rw [if_pos hsibn] at hsum
    obtain ⟨b0, _, hb0⟩ : ∃ b ∈ univ, (0:ℝ) < w b := by
      by_contra hc
      have : (∑ b, w b) ≤ 0 := sum_nonpos fun b hb => not_lt.1 fun hlt => hc ⟨b, hb, hlt⟩
      linarith
    have hb0i : b0 ≠ i := fun h => by rw [h, hii] at hb0; exact lt_irrefl _ hb0
    rw [e1, e2]
    refine add_lt_add_of_lt_of_le (sum_lt_sum (fun b _ => ?_) ⟨b0, mem_univ _, ?_⟩) le_rfl
    · by_cases hb : b = i
      · rw [hb, hii]; simp
      · exact mul_le_mul_of_nonneg_left (W_mono (hmem r2 hr2 b _) (hmem r' hr b _)
          fun t _ => (hmpt b hb t).1) (h0 b)
    · refine mul_lt_mul_of_pos_left ?_ hb0
      -- raise the other events first, then `t0` strictly
      set B := block A0 f ((i:ℕ) / 2^(f+1))
      set mid := Function.update (mpt (p i) r' i b0) t0 (mpt (p i) r2 i b0 t0) with hmid
      have hmidmem : ∀ t ∈ B, 0 < mid t ∧ mid t < 1 := by
        intro t _
        by_cases h : t = t0
        · subst h; simp only [hmid, Function.update_self]; exact mpt_mem (hp i) hr2 i b0 t
        · simp only [hmid, Function.update_of_ne h]; exact mpt_mem (hp i) hr i b0 t
      have hmidmem' : ∀ t ∈ B, 0 ≤ mid t ∧ mid t ≤ 1 :=
        fun t ht => ⟨(hmidmem t ht).1.le, (hmidmem t ht).2.le⟩
      have s1 : W B (mpt (p i) r2 i b0) ≤ W B mid := by
        refine W_mono (hmem r2 hr2 b0 _) hmidmem' fun t _ => ?_
        by_cases h : t = t0
        · subst h; simp [hmid]
        · simp only [hmid, Function.update_of_ne h]; exact (hmpt b0 hb0i t).1
      have s2 : W B mid < W B (mpt (p i) r' i b0) := by
        refine (W_step (a := t0) hblock hmidmem' (fun t _ h => ?_) ?_).2 hmidmem ?_
        · simp [hmid, Function.update_of_ne h]
        · simp only [hmid, Function.update_self]; exact (hmpt b0 hb0i t0).1
        · simp only [hmid, Function.update_self]; exact (hmpt b0 hb0i t0).2 ht0
      exact lt_of_le_of_lt s1 s2
  have hwinA : ∀ (r : Fin n → Fin m → ℝ) A,
      Ex (bw (p i)) (fun y => win r A y L 0 i) = ∏ k ∈ range L, E r A k :=
    fun r A => Ex_win (p i) i hiL A
  rw [U_eq, U_eq, ← hL]
  unfold Ex
  change (∑ A, (∏ t : Fin m, rho L (A t)) * Ex (bw (p i)) (fun y => win r2 A y L 0 i))
    < ∑ A, (∏ t : Fin m, rho L (A t)) * Ex (bw (p i)) (fun y => win r' A y L 0 i)
  simp only [hwinA]
  refine sum_lt_sum (fun A _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun k _ => (hle A k).2.le) fun k _ => (hle A k).1)
    (prod_nonneg fun _ _ => rho_nonneg _ _)) ⟨A0, mem_univ _, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (prod_pos fun _ _ => share_pos _ _)
  exact prod_lt_prod₀ (fun k _ => (hle A0 k).2) (fun k _ => (hle A0 k).1)
    ⟨f, mem_range.2 hfL, hstrict⟩

/-! ### Accuracy -/

/-- Accuracy of the beliefs `p` against the truth `θ` (Definition 4). -/
def acc (θ p : Fin m → ℝ) : ℝ := 1 - (∑ t, (p t - θ t)^2) / m

/-- Error budget of round `k`. -/
def eps (e : ℝ) (k : ℕ) : ℝ := e / 6 * (5/6) ^ k

/-- A match between forecasters more than `ε_k` apart rarely goes to the worse one. -/
lemma upset (θ : Fin m → ℝ) (p : Fin n → Fin m → ℝ) (hθ : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1)
    (hp : ∀ j t, 0 ≤ p j t ∧ p j t ≤ 1) (hm : 0 < m) (k j : ℕ) (a b : Fin n)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hgap : e < acc θ (p a) - acc θ (p b))
    (hk : k < L) (hj : j < 2 ^ (L - 1 - k)) :
    Ex (fun _ : Fin m => rho L) (fun A => Ex (bw θ) fun y => q p A y k j b a)
      ≤ Real.exp (-(m * share L k * e^2 / 16)) := by
  set l := e / 4 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  set v : Node L := ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ with hv
  set d : Fin m → ℝ := fun t => (p b t - θ t)^2 - (p a t - θ t)^2 with hd
  set z : Fin m → ℝ := fun t => Real.cosh l - d t / 2 * Real.sinh l with hz
  -- Chernoff bound and independence of the events
  have h1 : ∀ A : Fin m → Option (Node L), Ex (bw θ) (fun y => q p A y k j b a)
      ≤ ∏ t, (if A t = some v then z t else 1) := by
    intro A
    have hblock : ∀ t, t ∈ block A k j ↔ A t = some v := by
      intro t
      simp only [block, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨v', h, h2, h3⟩
        have : v' = v := by
          obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := v'
          simp only at h2 h3; subst h2; subst h3; rfl
        rw [h, this]
      · intro h; exact ⟨v, h, rfl, rfl⟩
    set h : Fin m → Bool → ℝ := fun t x =>
      if A t = some v then pt p b a t x * Real.exp l + (1 - pt p b a t x) * Real.exp (-l) else 1
    have s1 : Ex (bw θ) (fun y => q p A y k j b a) ≤ Ex (bw θ) (fun y => ∏ t, h t (y t)) := by
      refine Ex_mono (bw_nonneg hθ) fun y => ?_
      have := W_chernoff (B := block A k j) (f := fun t => pt p b a t (y t))
        (fun t _ => ⟨(pt_mem hp b a t (y t)).1.le, (pt_mem hp b a t (y t)).2.le⟩) hl0.le
      refine le_trans this (le_of_eq ?_)
      simp only [h, ← hblock, Fintype.prod_ite_mem]
    refine le_trans s1 (le_of_eq ?_)
    rw [Ex_prod]
    refine prod_congr rfl fun t _ => ?_
    by_cases hc : A t = some v
    · simp only [h, hc, if_true, hz, hd, bw, pt, S, Fintype.sum_bool, Bool.false_eq_true, if_false,
        Real.cosh_eq, Real.sinh_eq]
      ring
    · simp only [h, if_neg hc, mul_one]; exact bw_sum θ t
  have h2 : Ex (fun _ : Fin m => rho L) (fun A => Ex (bw θ) fun y => q p A y k j b a)
      ≤ ∏ t, ∑ o, rho L o * (if o = some v then z t else 1) := by
    refine le_trans (Ex_mono (fun _ o => rho_nonneg L o) h1) (le_of_eq ?_)
    exact Ex_prod _ (fun t o => if o = some v then z t else 1)
  have h3 : ∀ t, (∑ o, rho L o * (if o = some v then z t else 1)) = 1 + share L k * (z t - 1) := by
    intro t
    have e1 : ∀ o : Option (Node L), rho L o * (if o = some v then z t else 1)
        = rho L o + (if o = some v then rho L o * (z t - 1) else 0) := by
      intro o; split_ifs <;> ring
    simp only [e1, sum_add_distrib, rho_sum, sum_ite_eq' univ (some v), mem_univ, if_true]
    rfl
  have hzpos : ∀ t, 0 ≤ z t := by
    intro t
    have hdt : -1 ≤ d t ∧ d t ≤ 1 := by
      have := hp a t; have := hp b t; have := hθ t
      have u : (p b t - θ t)^2 ≤ 1 := by nlinarith
      have w : (p a t - θ t)^2 ≤ 1 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (p a t - θ t), sq_nonneg (p b t - θ t)]
    have hs : 0 ≤ Real.sinh l := by
      rw [Real.sinh_nonneg_iff]; exact hl0.le
    have hcs : Real.sinh l ≤ Real.cosh l := (Real.sinh_lt_cosh l).le
    have : d t / 2 * Real.sinh l ≤ Real.sinh l := by nlinarith [hdt.1, hdt.2]
    simp only [hz]; linarith
  have h4 : ∀ t, 0 ≤ 1 + share L k * (z t - 1) ∧
      1 + share L k * (z t - 1) ≤ Real.exp (share L k * (z t - 1)) := by
    intro t
    have hs1 : share L k ≤ 1 := by
      have h5 := single_le_sum (s := (univ : Finset (Node L))) (f := fun v => share L v.1)
        (fun v _ => (share_pos L _).le) (mem_univ v)
      exact le_trans h5 (share_total L)
    have := share_pos L k
    have := hzpos t
    constructor
    · nlinarith
    · rw [add_comm]; exact Real.add_one_le_exp _
  refine le_trans h2 ?_
  simp only [h3]
  refine le_trans (prod_le_prod₀ (fun t _ => (h4 t).1) fun t _ => (h4 t).2) ?_
  rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
  have hsum : ∑ t, (z t - 1) = m * (Real.cosh l - 1) - (∑ t, d t) / 2 * Real.sinh l := by
    have : ∀ t, z t - 1 = (Real.cosh l - 1) - d t * (Real.sinh l / 2) := by
      intro t; simp only [hz]; ring
    simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
    ring
  have hD : (m:ℝ) * e < ∑ t, d t := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have : acc θ (p a) - acc θ (p b) = (∑ t, d t) / m := by
      unfold acc; simp only [hd, sum_sub_distrib]; ring
    rw [this, lt_div_iff₀ hm'] at hgap
    linarith
  have hcosh : Real.cosh l - 1 ≤ l^2 := by
    have c1 := Real.cosh_le_exp_half_sq l
    have c2 : l^2/2 ≤ 1 := by nlinarith
    have c3 := Real.abs_exp_sub_one_le (x := l^2/2) (by rw [abs_of_nonneg (by positivity)]; exact c2)
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ l^2/2)] at c3
    have := le_abs_self (Real.exp (l^2/2) - 1)
    linarith
  have hsinh : l ≤ Real.sinh l := Real.self_le_sinh_iff.2 hl0.le
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∑ t, (z t - 1) ≤ -(m * e^2 / 16) := by
    rw [hsum]
    have a1 : (m:ℝ) * (Real.cosh l - 1) ≤ m * l^2 := mul_le_mul_of_nonneg_left hcosh hm0
    have a2 : (m:ℝ) * e / 2 * l ≤ (∑ t, d t) / 2 * Real.sinh l := by
      refine mul_le_mul (by linarith) hsinh hl0.le ?_
      have : 0 ≤ (m:ℝ) * e := mul_nonneg hm0 he.le
      linarith
    have a3 : (m:ℝ) * l^2 - m * e / 2 * l = -(m * e^2 / 16) := by rw [hl]; ring
    linarith
  have := mul_le_mul_of_nonneg_left key (share_pos L k).le
  linarith

/-- The mass of forecasters worse than the best by more than the budget grows round by round. -/
lemma bad_step (p : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) (hp : ∀ j t, 0 ≤ p j t ∧ p j t ≤ 1)
    (i : Fin n) (e E : ℝ) (he : 0 ≤ e) (k : ℕ) :
    (∑ c, if acc θ (p c) < acc θ (p i) - (E + e) then win p A y (k+1) ((i:ℕ) / 2^(k+1)) c else 0)
      ≤ (∑ c, if acc θ (p c) < acc θ (p i) - E then win p A y k ((i:ℕ) / 2^k) c else 0)
        + ∑ c : Fin n, ∑ b : Fin n, if (c:ℕ) / 2^k = (i:ℕ) / 2^k ∧ (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k)
              ∧ e < acc θ (p c) - acc θ (p b) then q p A y k ((i:ℕ) / 2^(k+1)) b c else 0 := by
  set x := (i:ℕ) / 2^k with hx
  have ej : (i : ℕ) / 2 ^ (k+1) = x / 2 := by rw [hx, pow_succ, Nat.div_div_eq_div_mul]
  set j := x / 2 with hj
  set X := fun c => win p A y k x c with hX
  set Z := fun c => win p A y k (sib x) c with hZ
  have hmassX : ∑ c, X c = 1 := by
    have := mass_eq (r := p) (A := A) (y := y) k x
    unfold mass at this
    rw [hX, this, if_pos]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) i.2
  have hstep : ∀ c, win p A y (k+1) j c
      = X c * ((∑ b, Z b * q p A y k j c b) + (1 - ∑ b, Z b))
        + Z c * (∑ b, X b * q p A y k j c b) := by
    intro c
    rw [win]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : 2 * j = x := by omega
      have h2 : sib x = x + 1 := by unfold sib; rw [if_pos h]
      simp only [hX, hZ, h1, h2]
      have := hmassX
      simp only [hX] at this
      rw [this]; ring
    · have h1 : 2 * j + 1 = x := by omega
      have h2 : 2 * j = sib x := by unfold sib; rw [if_neg (by omega)]; omega
      rw [h1, h2]
      simp only [hX, hZ]
      have := hmassX
      simp only [hX] at this
      rw [this]; ring
  have hX0 : ∀ c, 0 ≤ X c := fun c => win_nonneg hp _ _ _
  have hZ0 : ∀ c, 0 ≤ Z c := fun c => win_nonneg hp _ _ _
  have hX1 : ∀ c, X c ≤ 1 := fun c => by
    rw [← hmassX]; exact single_le_sum (fun c _ => hX0 c) (mem_univ c)
  have hmassZ : ∑ c, Z c ≤ 1 := by
    have := mass_eq (r := p) (A := A) (y := y) k (sib x)
    unfold mass at this
    rw [hZ, this]; split_ifs <;> norm_num
  have hZ1 : ∀ c, Z c ≤ 1 := fun c =>
    le_trans (single_le_sum (fun c _ => hZ0 c) (mem_univ c)) hmassZ
  have hq0 : ∀ a b, 0 ≤ q p A y k j a b := fun a b => (q_mem hp _ _ _ _).1.le
  rw [ej]
  set bad : Fin n → Prop := fun c => acc θ (p c) < acc θ (p i) - (E + e) with hbad
  have lhs : (∑ c, if acc θ (p c) < acc θ (p i) - (E + e) then win p A y (k+1) j c else 0)
      = ∑ c, X c * ((if bad c then (∑ b, Z b * q p A y k j c b) + (1 - ∑ b, Z b) else 0)
          + ∑ b, if bad b then Z b * q p A y k j b c else 0) := by
    have a1 : ∀ c, (if bad c then win p A y (k+1) j c else 0)
        = X c * (if bad c then (∑ b, Z b * q p A y k j c b) + (1 - ∑ b, Z b) else 0)
          + ∑ d, (if bad c then Z c * (X d * q p A y k j c d) else 0) := by
      intro c
      split_ifs with h
      · rw [hstep, ← mul_sum]
      · simp
    change (∑ c, if bad c then win p A y (k+1) j c else 0) = _
    simp only [a1, sum_add_distrib, mul_add]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [lhs]
  have rhs1 : (∑ c, if acc θ (p c) < acc θ (p i) - E then win p A y k x c else 0)
      = ∑ c, if acc θ (p c) < acc θ (p i) - E then X c else 0 := rfl
  rw [rhs1, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have hpair0 : 0 ≤ ∑ b : Fin n, if (c:ℕ) / 2^k = x ∧ (b:ℕ) / 2^k = sib x
      ∧ e < acc θ (p c) - acc θ (p b) then q p A y k j b c else 0 :=
    sum_nonneg fun b _ => by split_ifs; exacts [hq0 _ _, le_rfl]
  have inner_le : (if bad c then (∑ b, Z b * q p A y k j c b) + (1 - ∑ b, Z b) else 0)
          + (∑ b, if bad b then Z b * q p A y k j b c else 0) ≤ 1 := by
    have s2 : (∑ b, if bad b then Z b * q p A y k j b c else 0) ≤ ∑ b, Z b * q p A y k j b c :=
      sum_le_sum fun b _ => by split_ifs; exacts [le_rfl, mul_nonneg (hZ0 _) (hq0 _ _)]
    have s3 : (∑ b, Z b * q p A y k j c b) + (∑ b, Z b * q p A y k j b c) = ∑ b, Z b := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_add, q_add, mul_one]
    have s4 : 0 ≤ ∑ b, Z b * q p A y k j c b := sum_nonneg fun b _ => mul_nonneg (hZ0 _) (hq0 _ _)
    split_ifs with h
    · linarith
    · linarith
  by_cases hc : acc θ (p c) < acc θ (p i) - E
  · rw [if_pos hc]
    have := mul_le_of_le_one_right (hX0 c) inner_le
    linarith
  · rw [if_neg hc, zero_add]
    have hnb : ¬ bad c := by
      intro h; simp only [hbad] at h; exact hc (by linarith)
    rw [if_neg hnb, zero_add]
    by_cases hcx : (c:ℕ) / 2^k = x
    · rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      by_cases hb : bad b
      · rw [if_pos hb]
        by_cases hbx : (b:ℕ) / 2^k = sib x
        · have hgap : e < acc θ (p c) - acc θ (p b) := by
            simp only [hbad] at hb; linarith [not_lt.1 hc]
          rw [if_pos ⟨hcx, hbx, hgap⟩]
          have : X c * (Z b * q p A y k j b c) ≤ 1 * (1 * q p A y k j b c) :=
            mul_le_mul (hX1 c) (mul_le_mul_of_nonneg_right (hZ1 b) (hq0 _ _))
              (mul_nonneg (hZ0 _) (hq0 _ _)) zero_le_one
          linarith
        · have : Z b = 0 := win_support _ _ _ hbx
          rw [this, zero_mul, mul_zero]; split_ifs; exacts [hq0 _ _, le_rfl]
      · rw [if_neg hb, mul_zero]; split_ifs; exacts [hq0 _ _, le_rfl]
    · have : X c = 0 := win_support _ _ _ hcx
      rw [this, zero_mul]; exact hpair0

lemma card_slot (k s : ℕ) : (univ.filter fun c : Fin n => (c:ℕ) / 2^k = s).card ≤ 2^k := by
  have h : (univ.filter fun c : Fin n => (c:ℕ) / 2^k = s).card
      ≤ (Finset.Ico (s * 2^k) (s * 2^k + 2^k)).card := by
    refine card_le_card_of_injOn (fun c => (c:ℕ)) ?_ (Fin.val_injective.injOn)
    intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc
    rw [coe_Ico, Set.mem_Ico, ← hc]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by positivity)⟩
  simpa using h

lemma grow (k : ℕ) : (k:ℝ) + 1 ≤ 4 * (10/9) ^ k := by
  have big : ∀ j, ((8 + j : ℕ) : ℝ) + 1 ≤ 4 * (10/9) ^ (8 + j) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 8 + (j+1) = (8+j) + 1 by ring, pow_succ]
      push_cast at ih ⊢
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> norm_num
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact big j

/-- With enough events the winner is `e`-optimal with probability at least `1 - d`. -/
lemma accurate (hn : 2 ≤ n) (θ : Fin m → ℝ) (p : Fin n → Fin m → ℝ)
    (hθ : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (hp : ∀ j t, 0 ≤ p j t ∧ p j t ≤ 1)
    (e d : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hd : 0 < d) (hd1 : d < 1)
    (hm : 26000 * n * (1 + Real.log (1/d)) / e^2 ≤ m) :
    1 - d ≤ Ex (bw θ) fun y =>
      ∑ c, if ∀ j, acc θ (p j) - e ≤ acc θ (p c) then M p y c else 0 := by
  have hlog : 0 ≤ Real.log (1/d) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]; linarith
  have hmpos : (0:ℝ) < m := by
    refine lt_of_lt_of_le ?_ hm
    have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0:ℝ) < 1 + Real.log (1/d) := by linarith
    positivity
  have hm0 : 0 < m := by exact_mod_cast hmpos
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hbest⟩ := exists_max_image univ (fun c => acc θ (p c)) univ_nonempty
  set L := rounds n with hL
  have hL0 : 0 < L := Nat.clog_pos one_lt_two hn
  have hiL : (i:ℕ) / 2^L = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le i.2 (n_le n))
  set E := fun k => ∑ l ∈ range k, eps e l with hE
  have heps : ∀ k, 0 < eps e k ∧ eps e k ≤ 1 := by
    intro k
    unfold eps
    have h1 : (5/6:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0:ℝ) < (5/6)^k := by positivity
    constructor
    · positivity
    · calc e / 6 * (5/6)^k ≤ 1 * 1 := mul_le_mul (by linarith) h1 h2.le zero_le_one
        _ = 1 := one_mul 1
  have hEL : E L ≤ e := by
    have : E L = e / 6 * ∑ l ∈ range L, (5/6:ℝ)^l := by
      simp only [hE, eps, mul_sum]
    rw [this, geom_sum_eq (by norm_num : (5/6:ℝ) ≠ 1)]
    have : (0:ℝ) ≤ (5/6)^L := by positivity
    have e2 : e / 6 * (((5/6:ℝ)^L - 1) / (5/6 - 1)) = e * (1 - (5/6)^L) := by ring
    rw [e2]
    nlinarith
  -- pairs that can meet in round `k` with a real gap
  set P : ℕ → Fin n → Fin n → Prop := fun k c b => (c:ℕ) / 2^k = (i:ℕ) / 2^k ∧
    (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k) ∧ eps e k < acc θ (p c) - acc θ (p b) with hP
  have hrec : ∀ (A : Fin m → Option (Node L)) (y : Fin m → Bool) (K : ℕ),
      (∑ c, if acc θ (p c) < acc θ (p i) - E K then win p A y K ((i:ℕ) / 2^K) c else 0)
        ≤ ∑ k ∈ range K, ∑ c : Fin n, ∑ b : Fin n, if P k c b then q p A y k ((i:ℕ) / 2^(k+1)) b c else 0 := by
    intro A y K
    induction K with
    | zero =>
      simp only [range_zero, sum_empty, pow_zero, Nat.div_one, hE]
      refine le_of_eq (sum_eq_zero fun c _ => ?_)
      split_ifs with h
      · have : (c:ℕ) ≠ (i:ℕ) := fun hc => by
          rw [Fin.ext hc] at h; simp at h
        simp [win, this]
      · rfl
    | succ K ih =>
      have e1 : E (K+1) = E K + eps e K := sum_range_succ _ _
      rw [sum_range_succ (fun k => ∑ c, ∑ b,
        if P k c b then q p A y k ((i:ℕ) / 2^(k+1)) b c else 0), e1]
      refine le_trans (bad_step (A := A) (y := y) p θ hp i (eps e K) (E K) (heps K).1.le K)
        (add_le_add ih (le_of_eq ?_))
      exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => rfl
  -- the bad mass of the winner
  set badm : (Fin m → Bool) → ℝ := fun y =>
    ∑ c, if acc θ (p c) < acc θ (p i) - e then M p y c else 0 with hbadm
  have hpt : ∀ y, 1 - badm y ≤ ∑ c, if ∀ j, acc θ (p j) - e ≤ acc θ (p c) then M p y c else 0 := by
    intro y
    rw [sub_le_iff_le_add, hbadm, ← M_sum (by omega : 0 < n) p y, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have := M_nonneg (y := y) hp c
    by_cases h : acc θ (p c) < acc θ (p i) - e
    · rw [if_pos h]; split_ifs <;> linarith
    · have : ∀ j, acc θ (p j) - e ≤ acc θ (p c) := fun j => by
        have := hbest j (mem_univ _); linarith [not_lt.1 h]
      rw [if_pos this, if_neg h, add_zero]
  have hbound : Ex (bw θ) badm ≤ d := by
    set F := fun (A : Fin m → Option (Node L)) =>
      Ex (bw θ) fun y => ∑ k ∈ range L, ∑ c, ∑ b,
        if P k c b then q p A y k ((i:ℕ) / 2^(k+1)) b c else 0 with hF
    have s1 : Ex (bw θ) badm ≤ Ex (fun _ : Fin m => rho L) F := by
      have swap : Ex (bw θ) badm = Ex (fun _ : Fin m => rho L) fun A =>
          Ex (bw θ) fun y => ∑ c, if acc θ (p c) < acc θ (p i) - e then win p A y L 0 c else 0 := by
        have e1 : ∀ y, badm y = Ex (fun _ : Fin m => rho L) fun A =>
            ∑ c, if acc θ (p c) < acc θ (p i) - e then win p A y L 0 c else 0 := by
          intro y
          rw [hbadm, Ex_sum]
          refine sum_congr rfl fun c _ => ?_
          split_ifs
          · rfl
          · simp [Ex]
        unfold Ex
        simp only [e1, Ex, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [swap]
      refine Ex_mono (fun _ o => rho_nonneg L o) fun A => ?_
      refine Ex_mono (bw_nonneg hθ) fun y => ?_
      have hr := hrec A y L
      rw [hiL] at hr
      refine le_trans (sum_le_sum fun c _ => ?_) hr
      have h0 : 0 ≤ win p A y L 0 c := win_nonneg hp _ _ _
      by_cases h : acc θ (p c) < acc θ (p i) - e
      · have : acc θ (p c) < acc θ (p i) - E L := by linarith
        rw [if_pos h, if_pos this]
      · rw [if_neg h]; split_ifs; exacts [h0, le_rfl]
    have s2 : Ex (fun _ : Fin m => rho L) F = ∑ k ∈ range L, ∑ c, ∑ b,
        if P k c b then Ex (fun _ : Fin m => rho L)
          (fun A => Ex (bw θ) fun y => q p A y k ((i:ℕ) / 2^(k+1)) b c) else 0 := by
      have pull : ∀ (w : Fin m → Bool → ℝ) (Q : Prop) [Decidable Q] (G : (Fin m → Bool) → ℝ),
          Ex w (fun y => if Q then G y else 0) = if Q then Ex w G else 0 := by
        intro w Q _ G; split_ifs; exacts [rfl, by simp [Ex]]
      have pull' : ∀ (w : Fin m → Option (Node L) → ℝ) (Q : Prop) [Decidable Q]
          (G : (Fin m → Option (Node L)) → ℝ),
          Ex w (fun y => if Q then G y else 0) = if Q then Ex w G else 0 := by
        intro w Q _ G; split_ifs; exacts [rfl, by simp [Ex]]
      simp only [hF, Ex_sum, pull, pull']
    have s3 : ∀ k ∈ range L, (∑ c : Fin n, ∑ b : Fin n, if P k c b then Ex (fun _ : Fin m => rho L)
          (fun A => Ex (bw θ) fun y => q p A y k ((i:ℕ) / 2^(k+1)) b c) else 0)
        ≤ d * (1/2)^(k+1) := by
      intro k hk
      have hkL := mem_range.1 hk
      have hj : (i:ℕ) / 2^(k+1) < 2^(L-1-k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have : L - 1 - k + (k+1) = L := by omega
        rw [this]; exact lt_of_lt_of_le i.2 (n_le n)
      set u := Real.exp (-(m * share L k * (eps e k)^2 / 16)) with hu
      have hu0 : 0 ≤ u := (Real.exp_pos _).le
      set C := univ.filter fun c : Fin n => (c:ℕ) / 2^k = (i:ℕ) / 2^k with hC
      set D := univ.filter fun b : Fin n => (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k) with hD
      have t1 : (∑ c : Fin n, ∑ b : Fin n, if P k c b then Ex (fun _ : Fin m => rho L)
            (fun A => Ex (bw θ) fun y => q p A y k ((i:ℕ) / 2^(k+1)) b c) else 0)
          ≤ ∑ c : Fin n, ∑ b : Fin n, (if (c:ℕ) / 2^k = (i:ℕ) / 2^k then
              (if (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k) then u else 0) else 0) := by
        refine sum_le_sum fun c _ => sum_le_sum fun b _ => ?_
        by_cases h : P k c b
        · rw [if_pos h, if_pos h.1, if_pos h.2.1]
          exact upset θ p hθ hp hm0 k _ c b (eps e k) (heps k).1 (heps k).2 h.2.2 hkL hj
        · rw [if_neg h]; split_ifs <;> first | exact hu0 | exact le_rfl
      have t2 : (∑ c : Fin n, ∑ b : Fin n, (if (c:ℕ) / 2^k = (i:ℕ) / 2^k then
              (if (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k) then u else 0) else 0))
          = (C.card : ℝ) * (D.card * u) := by
        have inner : ∀ c : Fin n, (∑ b : Fin n, (if (c:ℕ) / 2^k = (i:ℕ) / 2^k then
              (if (b:ℕ) / 2^k = sib ((i:ℕ) / 2^k) then u else 0) else 0))
            = if (c:ℕ) / 2^k = (i:ℕ) / 2^k then (D.card : ℝ) * u else 0 := by
          intro c
          split_ifs
          · rw [← sum_filter, sum_const, nsmul_eq_mul]
          · exact sum_const_zero
        simp only [inner]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      have t3 : (C.card : ℝ) * (D.card * u) ≤ 4^k * u := by
        have c1 : (C.card : ℝ) ≤ 2^k := by exact_mod_cast card_slot k _
        have c2 : (D.card : ℝ) ≤ 2^k := by exact_mod_cast card_slot k _
        have : (4:ℝ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
        rw [this, mul_assoc]
        exact mul_le_mul c1 (mul_le_mul_of_nonneg_right c2 hu0)
          (mul_nonneg (Nat.cast_nonneg _) hu0) (by positivity)
      refine le_trans t1 (le_of_eq_of_le t2 (le_trans t3 ?_))
      -- the exponent is large enough
      have hexp : ((3*k+1 : ℕ) : ℝ) * Real.log 2 + Real.log (1/d)
          ≤ m * share L k * (eps e k)^2 / 16 := by
        have e1 : (m:ℝ) * share L k * (eps e k)^2 / 16
            = m * e^2 * (10/9)^k / (2880 * 2^(L-1)) := by
          unfold share eps
          have h2 : (2:ℝ)^(L-1) = 2^(L-1-k) * 2^k := by
            rw [← pow_add]; congr 1; omega
          have h3 : (10/9:ℝ)^k = (4/5)^k * ((5/6)^k)^2 * 2^k := by
            rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, ← mul_pow]; norm_num
          rw [h2, h3]; field_simp; ring
        have hhalf : (2:ℝ)^(L-1) ≤ n := by
          have h := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
          have : 2^(L-1) ≤ n := h.le
          exact_mod_cast this
        have hme : 26000 * n * (1 + Real.log (1/d)) ≤ m * e^2 := by
          rw [div_le_iff₀ (by positivity)] at hm; exact hm
        have e2 : 9 * (10/9:ℝ)^k * (1 + Real.log (1/d)) ≤ m * e^2 * (10/9)^k / (2880 * 2^(L-1)) := by
          rw [le_div_iff₀ (by positivity)]
          have h0 : (0:ℝ) ≤ (10/9)^k := by positivity
          have h1 : 9 * (10/9:ℝ)^k * (1 + Real.log (1/d)) * (2880 * 2^(L-1))
              = (10/9)^k * (25920 * 2^(L-1) * (1 + Real.log (1/d))) := by ring
          have h2 : 25920 * (2:ℝ)^(L-1) * (1 + Real.log (1/d)) ≤ 26000 * n * (1 + Real.log (1/d)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have : (0:ℝ) ≤ 2^(L-1) := by positivity
            linarith
          rw [h1, mul_comm ((m:ℝ) * e^2)]
          exact mul_le_mul_of_nonneg_left (le_trans h2 hme) h0
        have hg := grow k
        have h910 : (1:ℝ) ≤ 9 * (10/9)^k := by
          have : (1:ℝ) ≤ (10/9)^k := one_le_pow₀ (by norm_num)
          linarith
        have hl2 : Real.log 2 ≤ 7/10 := by
          have := Real.log_two_lt_d9; linarith
        have h31 : ((3*k+1 : ℕ) : ℝ) * Real.log 2 ≤ 9 * (10/9)^k := by
          have : ((3*k+1 : ℕ) : ℝ) * Real.log 2 ≤ ((3*k+1 : ℕ) : ℝ) * (7/10) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          push_cast at this ⊢
          have : (0:ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        have h32 : Real.log (1/d) ≤ 9 * (10/9)^k * Real.log (1/d) :=
          le_mul_of_one_le_left hlog h910
        rw [e1]
        refine le_trans ?_ e2
        rw [mul_add, mul_one]
        exact add_le_add h31 h32
      have hu1 : u ≤ d * (1/2)^(3*k+1) := by
        have : Real.exp (-(((3*k+1 : ℕ) : ℝ) * Real.log 2 + Real.log (1/d))) = d * (1/2)^(3*k+1) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
            Real.exp_log two_pos, Real.exp_log (by positivity), one_div, inv_inv, one_div, inv_pow,
            mul_comm]
        rw [← this, hu, Real.exp_le_exp]
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left hu1 (by positivity)) (le_of_eq ?_)
      have : (4:ℝ)^k * (1/2)^(3*k+1) = (1/2)^(k+1) := by
        have h4 : (4:ℝ)^k * (1/2)^(2*k) = 1 := by
          rw [pow_mul, ← mul_pow]; norm_num
        have : 3*k+1 = 2*k + (k+1) := by ring
        rw [this, pow_add, ← mul_assoc, h4, one_mul]
      rw [← this]; ring
    refine le_trans s1 (s2 ▸ le_trans (sum_le_sum s3) ?_)
    have : ∑ k ∈ range L, d * (1/2:ℝ)^(k+1) = d * (1 - (1/2)^L) := by
      have h : ∀ K : ℕ, ∑ k ∈ range K, (1/2:ℝ)^(k+1) = 1 - (1/2)^K := by
        intro K
        induction K with
        | zero => simp
        | succ K ih => rw [sum_range_succ, ih, pow_succ]; ring
      rw [← mul_sum, h]
    rw [this]
    have : (0:ℝ) ≤ (1/2)^L := by positivity
    nlinarith
  have hfin : Ex (bw θ) (fun y => 1 - badm y) = 1 - Ex (bw θ) badm := by
    have : (fun y => 1 - badm y) = fun y => 1 + (-1) * badm y := by funext y; ring
    rw [this, Ex_add, Ex_const_mul, Ex_one _ (bw_sum θ)]; ring
  have := Ex_mono (bw_nonneg hθ) hpt
  rw [hfin] at this
  linarith

/-- **Exactly truthful forecaster selection with linearly many events.** For every number `n ≥ 2` of
forecasters and `m` of events there is a mechanism (the knockout `M`, which does not depend on the
accuracy targets) that selects exactly one forecaster, is strictly truthful, and for all `ε, δ` with
`m ≥ 26000 n (1 + ln(1/δ)) / ε²` picks an `ε`-optimal forecaster with probability at least `1 - δ`
under truthful reports. -/
theorem linear_events (n m : ℕ) (hn : 2 ≤ n) :
    -- a mechanism
    (∀ (r : Fin n → Fin m → ℝ) (y : Fin m → Bool), (∀ i t, 0 ≤ r i t ∧ r i t ≤ 1) →
        (∀ i, 0 ≤ M r y i) ∧ ∑ i, M r y i = 1) ∧
    -- strictly truthful (Definition 2)
    (∀ (r : Fin n → Fin m → ℝ) (i : Fin n) (p s : Fin m → ℝ), (∀ j t, 0 ≤ r j t ∧ r j t ≤ 1) →
        (∀ t, 0 ≤ p t ∧ p t ≤ 1) → (∀ t, 0 ≤ s t ∧ s t ≤ 1) → s ≠ p →
        Ex (bw p) (fun y => M (Function.update r i s) y i)
          < Ex (bw p) (fun y => M (Function.update r i p) y i)) ∧
    -- accurate (Definition 5)
    (∀ (θ : Fin m → ℝ) (p : Fin n → Fin m → ℝ) (ε δ : ℝ), (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
        (∀ j t, 0 ≤ p j t ∧ p j t ≤ 1) → 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        26000 * n * (1 + Real.log (1/δ)) / ε^2 ≤ m →
        1 - δ ≤ Ex (bw θ) fun y =>
          ∑ c, if ∀ j, acc θ (p j) - ε ≤ acc θ (p c) then M p y c else 0) := by
  refine ⟨fun r y hr => ⟨fun i => M_nonneg hr i, M_sum (by omega) r y⟩, ?_, ?_⟩
  · intro r i p s hr hp hs hne
    set P := Function.update (fun _ : Fin n => p) i p with hP
    set R := Function.update r i p with hR
    have hPi : P i = p := by simp [hP]
    have hPmem : ∀ j t, 0 ≤ P j t ∧ P j t ≤ 1 := by
      intro j t; by_cases h : j = i
      · subst h; rw [hPi]; exact hp t
      · simp [hP, h, hp t]
    have hRmem : ∀ j t, 0 ≤ R j t ∧ R j t ≤ 1 := by
      intro j t; by_cases h : j = i
      · subst h; simp [hR, hp t]
      · simp [hR, h, hr j t]
    have := strict_truthful hn P R i hPmem hRmem (by rw [hPi]; simp [hR]) s hs (by rw [hPi]; exact hne)
    rw [hPi] at this
    have e : Function.update R i s = Function.update r i s := by rw [hR, Function.update_idem]
    rw [e] at this
    exact this
  · intro θ p ε δ hθ hp he he1 hd hd1 hm
    exact accurate hn θ p hθ hp ε δ he he1 hd hd1 hm

end

end Knockout

#print axioms Knockout.linear_events
