import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open Finset

set_option linter.unusedSimpArgs false

namespace BuyerDisclosure

/-! One buyer, one good. The buyer sees the value `v t` of the own type `t`, sends a set `M` of
numbers that contains it, and the seller, who sees only `M`, then names a price. -/

variable {T : Type} [Fintype T]

/-- A probability distribution with finite support. -/
def IsDist {X : Type} (w : X →₀ ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ w.sum (fun _ a => a) = 1

/-- Expected revenue of the price `p` when the seller believes `b`; a buyer buys when the price
is not above the value. -/
noncomputable def rev (v b : T → ℝ) (p : ℝ) : ℝ := p * ∑ t, if p ≤ v t then b t else 0

/-- Expected utility of type `t` after the message `M`, when the seller draws the price from `γ M`. -/
noncomputable def U (v : T → ℝ) (γ : Set ℝ → ℝ →₀ ℝ) (t : T) (M : Set ℝ) : ℝ :=
  (γ M).sum fun p w => w * max (v t - p) 0

/-- Ex ante utility of the buyer. -/
noncomputable def exAnte (v μ : T → ℝ) (β : T → Set ℝ →₀ ℝ) (γ : Set ℝ → ℝ →₀ ℝ) : ℝ :=
  ∑ t, μ t * (β t).sum fun M w => w * U v γ t M

/-- Perfect Bayesian equilibrium, mixed strategies allowed: `β t` is the distribution of messages
of type `t`, `b M` the seller's belief and `γ M` the distribution of prices after `M`. -/
structure IsEquilibrium (v μ : T → ℝ) (β : T → Set ℝ →₀ ℝ) (b : Set ℝ → T → ℝ)
    (γ : Set ℝ → ℝ →₀ ℝ) : Prop where
  buyer_dist : ∀ t, IsDist (β t)
  /-- a message must be true: it contains the value -/
  evidence : ∀ t M, β t M ≠ 0 → v t ∈ M
  seller_dist : ∀ M, IsDist (γ M)
  /-- after every message that some type can send, the belief is a distribution on types that can
  send it -/
  belief : ∀ M, (∃ t, v t ∈ M) →
    (∀ t, 0 ≤ b M t) ∧ ∑ t, b M t = 1 ∧ ∀ t, v t ∉ M → b M t = 0
  /-- Bayes' rule on the path -/
  bayes : ∀ M t, b M t * ∑ s, μ s * β s M = μ t * β t M
  seller_best : ∀ M, (∃ t, v t ∈ M) → ∀ p, γ M p ≠ 0 → ∀ p', rev v (b M) p' ≤ rev v (b M) p
  buyer_best : ∀ t M, β t M ≠ 0 → ∀ M', v t ∈ M' → U v γ t M' ≤ U v γ t M

/-- Every type sends one message for sure. -/
def PureBuyer (β : T → Set ℝ →₀ ℝ) : Prop := ∀ t, ∃ M, β t = Finsupp.single M 1

/-- After every message the seller names one price for sure. -/
def PureSeller (γ : Set ℝ → ℝ →₀ ℝ) : Prop := ∀ M, ∃ p, γ M = Finsupp.single p 1

/-! ### The market: values 1, 2, 3 with probabilities 1/3, 1/6, 1/2 -/

noncomputable def v : Fin 3 → ℝ := ![1, 2, 3]
noncomputable def μ : Fin 3 → ℝ := ![1/3, 1/6, 1/2]

/-- The mean of non-negative weights: a bound for every value is a bound for the mean. -/
lemma sum_le_of {X : Type} {w : X →₀ ℝ} (hw : IsDist w) (g : X → ℝ) (B : ℝ)
    (h : ∀ x, w x ≠ 0 → g x ≤ B) : (w.sum fun x a => a * g x) ≤ B := by
  calc (w.sum fun x a => a * g x) ≤ w.sum fun _ a => a * B := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact mul_le_mul_of_nonneg_left (h x (Finsupp.mem_support_iff.1 hx)) (hw.1 x)
    _ = B := by
        have := hw.2
        simp only [Finsupp.sum] at this ⊢
        rw [← Finset.sum_mul, this, one_mul]

/-- **Upper bound.** If the buyer's messages are pure, the ex ante utility is at most 1/6,
however the seller mixes. -/
theorem pure_le {β : Fin 3 → Set ℝ →₀ ℝ} {b : Set ℝ → Fin 3 → ℝ} {γ : Set ℝ → ℝ →₀ ℝ}
    (h : IsEquilibrium v μ β b γ) (hp : PureBuyer β) : exAnte v μ β γ ≤ 1/6 := by
  choose m hm using hp
  have hmem : ∀ t, v t ∈ m t := fun t => h.evidence t (m t) (by simp [hm t])
  have hU : exAnte v μ β γ = ∑ t, μ t * U v γ t (m t) := by
    unfold exAnte
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hm t, Finsupp.sum_single_index (by simp), one_mul]
  -- no price below 1 is ever a best price
  have hlow : ∀ t p, γ (m t) p ≠ 0 → 1 ≤ p := by
    intro t p hne
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1, _⟩ := h.belief (m t) ⟨t, hmem t⟩
    have hb := h.seller_best (m t) ⟨t, hmem t⟩ p hne 1
    simp only [Fin.sum_univ_three] at h1
    have e1 : rev v (b (m t)) 1 = 1 := by
      simp [rev, Fin.sum_univ_three, v]; linarith
    have e2 : rev v (b (m t)) p = p := by
      have a1 : p ≤ 2 := by linarith
      have a2 : p ≤ 3 := by linarith
      simp [rev, Fin.sum_univ_three, v, hlt.le, a1, a2, h1]
    linarith
  have hU0 : U v γ 0 (m 0) ≤ 0 := by
    refine sum_le_of (h.seller_dist _) (fun p => max (v 0 - p) 0) 0 fun p hne => ?_
    have := hlow 0 p hne
    simp [v, this]
  have hU1 : U v γ 1 (m 1) ≤ 1 := by
    refine sum_le_of (h.seller_dist _) (fun p => max (v 1 - p) 0) 1 fun p hne => ?_
    have := hlow 1 p hne
    simp [v]; linarith
  have hU2 : U v γ 2 (m 2) ≤ 0 := by
    refine sum_le_of (h.seller_dist _) (fun p => max (v 2 - p) 0) 0 fun p hne => ?_
    suffices 3 ≤ p by simp [v, this]
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1, _⟩ := h.belief (m 2) ⟨2, hmem 2⟩
    have hb := h.seller_best (m 2) ⟨2, hmem 2⟩ p hne 3
    have hB1 := h.bayes (m 2) 1
    have hB2 := h.bayes (m 2) 2
    have hβ0 : 0 ≤ β 0 (m 2) := (h.buyer_dist 0).1 _
    have hβ1 : 0 ≤ β 1 (m 2) := (h.buyer_dist 1).1 _
    have hβ1' : β 1 (m 2) ≤ 1 := by
      rw [hm 1, Finsupp.single_apply]; split_ifs <;> norm_num
    have hβ2 : β 2 (m 2) = 1 := by rw [hm 2]; simp
    simp only [Fin.sum_univ_three] at h1
    simp [Fin.sum_univ_three, μ, hβ2] at hB1 hB2
    set W := 3⁻¹ * β 0 (m 2) + 6⁻¹ * β 1 (m 2) + 2⁻¹ with hW
    have hWpos : 0 < W := by rw [hW]; positivity
    -- the seller's belief in value 3 is positive and at least three times that in value 2
    have hb2 : 0 < b (m 2) 2 := by
      by_contra hn
      have : b (m 2) 2 * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hWpos.le
      linarith
    have hb12 : 3 * b (m 2) 1 ≤ b (m 2) 2 := by
      have : (3 * b (m 2) 1) * W ≤ b (m 2) 2 * W := by linarith
      exact le_of_mul_le_mul_right this hWpos
    have hbW : b (m 2) 0 ≤ b (m 2) 2 := by
      have hB0 := h.bayes (m 2) 0
      have hβ0' : β 0 (m 2) ≤ 1 := by
        rw [hm 0, Finsupp.single_apply]; split_ifs <;> norm_num
      simp [Fin.sum_univ_three, μ, hβ2] at hB0
      rw [← hW] at hB0
      have : b (m 2) 0 * W ≤ b (m 2) 2 * W := by linarith
      exact le_of_mul_le_mul_right this hWpos
    have e3 : rev v (b (m 2)) 3 = 3 * b (m 2) 2 := by
      norm_num [rev, Fin.sum_univ_three, v]
    rw [e3] at hb
    have hp1 := hlow 2 p hne
    have h00 := h0 0
    have h01 := h0 1
    by_cases c1 : p ≤ 1
    · have : p = 1 := le_antisymm c1 hp1
      subst this
      simp [rev, Fin.sum_univ_three, v] at hb
      linarith
    · by_cases c2 : p ≤ 2
      · have : rev v (b (m 2)) p = p * (b (m 2) 1 + b (m 2) 2) := by
          have a2 : p ≤ 3 := hlt.le
          simp [rev, Fin.sum_univ_three, v, c1, c2, a2]
        rw [this] at hb
        nlinarith
      · have : rev v (b (m 2)) p = p * b (m 2) 2 := by
          simp [rev, Fin.sum_univ_three, v, c1, c2, hlt.le]
        rw [this] at hb
        nlinarith
  rw [hU]
  simp only [Fin.sum_univ_three]
  simp [μ]
  linarith

/-! ### The mixed equilibrium -/

/-- The message "my value is 2 or 3". -/
def MA : Set ℝ := {2, 3}
/-- The message "my value is 1 or 3". -/
def MB : Set ℝ := {1, 3}

lemma two_mem_A : (2:ℝ) ∈ MA := by simp [MA]
lemma three_mem_A : (3:ℝ) ∈ MA := by simp [MA]
lemma one_notMem_A : (1:ℝ) ∉ MA := by norm_num [MA]
lemma one_mem_B : (1:ℝ) ∈ MB := by simp [MB]
lemma three_mem_B : (3:ℝ) ∈ MB := by simp [MB]
lemma two_notMem_B : (2:ℝ) ∉ MB := by norm_num [MB]
lemma A_ne_B : MA ≠ MB := fun h => two_notMem_B (h ▸ two_mem_A)
lemma B_ne_A : MB ≠ MA := A_ne_B.symm

open Classical in
/-- The highest type that can send `M`. -/
noncomputable def top (M : Set ℝ) : Fin 3 := if (3:ℝ) ∈ M then 2 else if (2:ℝ) ∈ M then 1 else 0

/-- Value 1 says "1 or 3", value 2 says "2 or 3", value 3 says "2 or 3" with probability 2/3 and
"1 or 3" with probability 1/3. -/
noncomputable def β' : Fin 3 → Set ℝ →₀ ℝ :=
  ![Finsupp.single MB 1, Finsupp.single MA 1, Finsupp.single MA (2/3) + Finsupp.single MB (1/3)]

open Classical in
/-- Bayes' rule on the path; after any other message, the highest type that can send it. -/
noncomputable def b' (M : Set ℝ) : Fin 3 → ℝ :=
  if M = MA then ![0, 1/3, 2/3] else if M = MB then ![2/3, 0, 1/3] else Pi.single (top M) 1

open Classical in
/-- Price 2 after "2 or 3"; price 1 or 3 with probability 1/2 each after "1 or 3"; after any other
message the highest value that can send it. -/
noncomputable def γ' (M : Set ℝ) : ℝ →₀ ℝ :=
  if M = MA then Finsupp.single 2 1
  else if M = MB then Finsupp.single 1 (1/2) + Finsupp.single 3 (1/2)
  else Finsupp.single (v (top M)) 1

lemma top_mem {M : Set ℝ} (h : ∃ t, v t ∈ M) : v (top M) ∈ M := by
  unfold top
  split_ifs with h3 h2
  · simpa [v] using h3
  · simpa [v] using h2
  · obtain ⟨t, ht⟩ := h
    fin_cases t
    · simpa [v] using ht
    · exact absurd (by simpa [v] using ht) h2
    · exact absurd (by simpa [v] using ht) h3

lemma le_top {M : Set ℝ} {t : Fin 3} (h : v t ∈ M) : v t ≤ v (top M) := by
  unfold top
  split_ifs with h3 h2
  · fin_cases t <;> norm_num [v]
  · fin_cases t
    · norm_num [v]
    · norm_num [v]
    · exact absurd (by simpa [v] using h) h3
  · fin_cases t
    · norm_num [v]
    · exact absurd (by simpa [v] using h) h2
    · exact absurd (by simpa [v] using h) h3

lemma U_A (t : Fin 3) : U v γ' t MA = max (v t - 2) 0 := by
  simp [U, γ', Finsupp.sum_single_index]

lemma U_B (t : Fin 3) : U v γ' t MB = 1/2 * max (v t - 1) 0 + 1/2 * max (v t - 3) 0 := by
  unfold U
  rw [show γ' MB = Finsupp.single 1 (1/2) + Finsupp.single 3 (1/2) by simp [γ', B_ne_A]]
  rw [Finsupp.sum_add_index' (by simp) (by intro p a c; ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

lemma U_other {M : Set ℝ} (hA : M ≠ MA) (hB : M ≠ MB) {t : Fin 3} (h : v t ∈ M) :
    U v γ' t M = 0 := by
  have := le_top h
  simp [U, γ', hA, hB, Finsupp.sum_single_index, this]

lemma dist_single {X : Type} (x : X) : IsDist (Finsupp.single x (1:ℝ)) := by
  classical
  refine ⟨fun y => ?_, by simp [Finsupp.sum_single_index]⟩
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

lemma dist_two {X : Type} (x y : X) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    IsDist (Finsupp.single x a + Finsupp.single y c) := by
  classical
  refine ⟨fun z => ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp [ha, hc, add_nonneg]
  · rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, hac]

theorem mixed_equilibrium : IsEquilibrium v μ β' b' γ' where
  buyer_dist t := by
    fin_cases t
    · exact dist_single _
    · exact dist_single _
    · exact dist_two _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  evidence t M h := by
    classical
    fin_cases t
    · have : M = MB := by
        by_contra hn; apply h; simp [β', Finsupp.single_apply, Ne.symm hn]
      rw [this]; simpa [v] using one_mem_B
    · have : M = MA := by
        by_contra hn; apply h; simp [β', Finsupp.single_apply, Ne.symm hn]
      rw [this]; simpa [v] using two_mem_A
    · by_cases hA : M = MA
      · rw [hA]; simpa [v] using three_mem_A
      · have : M = MB := by
          by_contra hn; apply h; simp [β', Finsupp.single_apply, Ne.symm hn, Ne.symm hA]
        rw [this]; simpa [v] using three_mem_B
  seller_dist M := by
    unfold γ'
    split_ifs
    · exact dist_single _
    · exact dist_two _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    · exact dist_single _
  belief M hM := by
    by_cases hA : M = MA
    · subst hA
      refine ⟨fun t => ?_, ?_, fun t ht => ?_⟩
      · fin_cases t <;> norm_num [b']
      · norm_num [b', Fin.sum_univ_three]
      · fin_cases t
        · simp [b']
        · exact absurd (by simpa [v] using two_mem_A) ht
        · exact absurd (by simpa [v] using three_mem_A) ht
    · by_cases hB : M = MB
      · subst hB
        refine ⟨fun t => ?_, ?_, fun t ht => ?_⟩
        · fin_cases t <;> norm_num [b', B_ne_A]
        · norm_num [b', B_ne_A, Fin.sum_univ_three]
        · fin_cases t
          · exact absurd (by simpa [v] using one_mem_B) ht
          · simp [b', B_ne_A]
          · exact absurd (by simpa [v] using three_mem_B) ht
      · have e : b' M = Pi.single (top M) 1 := by simp [b', hA, hB]
        rw [e]
        refine ⟨fun t => ?_, by simp, fun t ht => ?_⟩
        · rw [Pi.single_apply]; split_ifs <;> norm_num
        · have : t ≠ top M := fun h => ht (h ▸ top_mem hM)
          simp [this]
  bayes M t := by
    classical
    by_cases hA : M = MA
    · subst hA
      fin_cases t <;> norm_num [b', β', μ, Fin.sum_univ_three, Finsupp.single_apply, B_ne_A]
    · by_cases hB : M = MB
      · subst hB
        fin_cases t <;>
          norm_num [b', β', μ, Fin.sum_univ_three, Finsupp.single_apply, B_ne_A, A_ne_B]
      · have hz : ∀ s, β' s M = 0 := by
          intro s
          fin_cases s <;> simp [β', Finsupp.single_apply, Ne.symm hA, Ne.symm hB]
        simp [hz]
  seller_best M hM p hp p' := by
    classical
    by_cases hA : M = MA
    · subst hA
      have : p = 2 := by
        by_contra hn; apply hp; simp [γ', Finsupp.single_apply, Ne.symm hn]
      subst this
      simp only [rev, b', ite_true, Fin.sum_univ_three, v]
      norm_num
      split_ifs <;> linarith
    · by_cases hB : M = MB
      · subst hB
        have : p = 1 ∨ p = 3 := by
          by_contra hn
          push Not at hn
          apply hp; simp [γ', B_ne_A, Finsupp.single_apply, Ne.symm hn.1, Ne.symm hn.2]
        simp only [rev, b', B_ne_A, ite_true, ite_false, Fin.sum_univ_three, v]
        rcases this with rfl | rfl <;> norm_num <;> split_ifs <;> linarith
      · have hpt : p = v (top M) := by
          by_contra hn; apply hp; simp [γ', hA, hB, Finsupp.single_apply, Ne.symm hn]
        have e : ∀ q, rev v (b' M) q = if q ≤ v (top M) then q else 0 := by
          intro q
          have : b' M = Pi.single (top M) 1 := by simp [b', hA, hB]
          rw [rev, this, Finset.sum_eq_single (top M) (by
            intro t _ ht; simp [ht]) (by simp)]
          split_ifs <;> simp
        have hv : 0 ≤ v (top M) := by generalize top M = t; fin_cases t <;> norm_num [v]
        rw [e, e, hpt]
        simp only [le_refl, ite_true]
        split_ifs with h
        · exact h
        · exact hv
  buyer_best t M hM M' hM' := by
    classical
    have hup : U v γ' t M' ≤ max (v t - 2) 0 := by
      by_cases hA : M' = MA
      · rw [hA, U_A]
      · by_cases hB : M' = MB
        · rw [hB, U_B]
          rw [hB] at hM'
          fin_cases t
          · norm_num [v]
          · exact absurd (by simpa [v] using hM') two_notMem_B
          · norm_num [v]
        · rw [U_other hA hB hM']; exact le_max_right _ _
    refine hup.trans ?_
    by_cases hA : M = MA
    · rw [hA, U_A]
    · have hB : M = MB := by
        by_contra hn
        apply hM
        fin_cases t <;> simp [β', Finsupp.single_apply, Ne.symm hA, Ne.symm hn]
      rw [hB, U_B]
      fin_cases t
      · norm_num [v]
      · exact absurd (by simp [β', hB, Finsupp.single_apply, A_ne_B]) hM
      · norm_num [v]

theorem mixed_value : exAnte v μ β' γ' = 1/2 := by
  unfold exAnte
  simp only [Fin.sum_univ_three]
  have e0 : ((β' 0).sum fun M w => w * U v γ' 0 M) = 0 := by
    simp only [β', Matrix.cons_val_zero]
    rw [Finsupp.sum_single_index (by simp), U_B]; norm_num [v]
  have e1 : ((β' 1).sum fun M w => w * U v γ' 1 M) = 0 := by
    simp only [β', Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Finsupp.sum_single_index (by simp), U_A]; norm_num [v]
  have e2 : ((β' 2).sum fun M w => w * U v γ' 2 M) = 1 := by
    simp only [β', Matrix.cons_val]
    rw [Finsupp.sum_add_index' (by simp) (by intro p a c; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), U_A, U_B]
    norm_num [v]
  rw [e0, e1, e2]; norm_num [μ]

/-! ### The best pure equilibrium -/

/-- The message "my value is 1 or 2". -/
def MC : Set ℝ := {1, 2}
/-- The message "my value is 3". -/
def MD : Set ℝ := {3}

lemma one_mem_C : (1:ℝ) ∈ MC := by simp [MC]
lemma two_mem_C : (2:ℝ) ∈ MC := by simp [MC]
lemma three_notMem_C : (3:ℝ) ∉ MC := by norm_num [MC]
lemma three_mem_D : (3:ℝ) ∈ MD := by simp [MD]
lemma D_ne_C : MD ≠ MC := fun h => three_notMem_C (h ▸ three_mem_D)
lemma C_ne_D : MC ≠ MD := D_ne_C.symm

noncomputable def βp : Fin 3 → Set ℝ →₀ ℝ :=
  ![Finsupp.single MC 1, Finsupp.single MC 1, Finsupp.single MD 1]

open Classical in
noncomputable def bp (M : Set ℝ) : Fin 3 → ℝ :=
  if M = MC then ![2/3, 1/3, 0] else Pi.single (top M) 1

open Classical in
noncomputable def γp (M : Set ℝ) : ℝ →₀ ℝ :=
  Finsupp.single (if M = MC then 1 else v (top M)) 1

lemma top_D : top MD = 2 := by simp [top, three_mem_D]

lemma U_p (t : Fin 3) (M : Set ℝ) :
    U v γp t M = max (v t - (open Classical in if M = MC then 1 else v (top M))) 0 := by
  simp [U, γp, Finsupp.sum_single_index]

theorem pure_equilibrium : IsEquilibrium v μ βp bp γp where
  buyer_dist t := by fin_cases t <;> exact dist_single _
  evidence t M h := by
    classical
    fin_cases t
    · have : M = MC := by
        by_contra hn; apply h; simp [βp, Finsupp.single_apply, Ne.symm hn]
      rw [this]; simpa [v] using one_mem_C
    · have : M = MC := by
        by_contra hn; apply h; simp [βp, Finsupp.single_apply, Ne.symm hn]
      rw [this]; simpa [v] using two_mem_C
    · have : M = MD := by
        by_contra hn; apply h; simp [βp, Finsupp.single_apply, Ne.symm hn]
      rw [this]; simpa [v] using three_mem_D
  seller_dist M := dist_single _
  belief M hM := by
    by_cases hC : M = MC
    · subst hC
      refine ⟨fun t => ?_, ?_, fun t ht => ?_⟩
      · fin_cases t <;> norm_num [bp]
      · norm_num [bp, Fin.sum_univ_three]
      · fin_cases t
        · exact absurd (by simpa [v] using one_mem_C) ht
        · exact absurd (by simpa [v] using two_mem_C) ht
        · simp [bp]
    · have e : bp M = Pi.single (top M) 1 := by simp [bp, hC]
      rw [e]
      refine ⟨fun t => ?_, by simp, fun t ht => ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · have : t ≠ top M := fun h => ht (h ▸ top_mem hM)
        simp [this]
  bayes M t := by
    classical
    by_cases hC : M = MC
    · subst hC
      fin_cases t <;> norm_num [bp, βp, μ, Fin.sum_univ_three, Finsupp.single_apply, D_ne_C]
    · by_cases hD : M = MD
      · subst hD
        fin_cases t <;>
          norm_num [bp, βp, μ, Fin.sum_univ_three, Finsupp.single_apply, D_ne_C, C_ne_D, top_D]
      · have hz : ∀ s, βp s M = 0 := by
          intro s
          fin_cases s <;> simp [βp, Finsupp.single_apply, Ne.symm hC, Ne.symm hD]
        simp [hz]
  seller_best M hM p hp p' := by
    classical
    by_cases hC : M = MC
    · subst hC
      have : p = 1 := by
        by_contra hn; apply hp; simp [γp, Finsupp.single_apply, Ne.symm hn]
      subst this
      simp only [rev, bp, ite_true, Fin.sum_univ_three, v]
      norm_num
      split_ifs <;> linarith
    · have hpt : p = v (top M) := by
        by_contra hn; apply hp; simp [γp, hC, Finsupp.single_apply, Ne.symm hn]
      have e : ∀ q, rev v (bp M) q = if q ≤ v (top M) then q else 0 := by
        intro q
        have : bp M = Pi.single (top M) 1 := by simp [bp, hC]
        rw [rev, this, Finset.sum_eq_single (top M) (by
          intro t _ ht; simp [ht]) (by simp)]
        split_ifs <;> simp
      have hv : 0 ≤ v (top M) := by generalize top M = t; fin_cases t <;> norm_num [v]
      rw [e, e, hpt]
      simp only [le_refl, ite_true]
      split_ifs with h
      · exact h
      · exact hv
  buyer_best t M hM M' hM' := by
    classical
    rw [U_p, U_p]
    by_cases hC' : M' = MC
    · rw [hC'] at hM' ⊢
      fin_cases t
      · norm_num [v]
      · have : M = MC := by
          by_contra hn; apply hM; simp [βp, Finsupp.single_apply, Ne.symm hn]
        rw [this]
      · exact absurd (by simpa [v] using hM') three_notMem_C
    · have := le_top hM'
      simp only [hC', ite_false]
      rw [max_eq_right (by linarith)]
      exact le_max_right _ _

theorem pure_value : exAnte v μ βp γp = 1/6 := by
  unfold exAnte
  simp only [Fin.sum_univ_three]
  have e0 : ((βp 0).sum fun M w => w * U v γp 0 M) = 0 := by
    simp only [βp, Matrix.cons_val_zero]
    rw [Finsupp.sum_single_index (by simp), U_p]; norm_num [v]
  have e1 : ((βp 1).sum fun M w => w * U v γp 1 M) = 1 := by
    simp only [βp, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Finsupp.sum_single_index (by simp), U_p]; norm_num [v]
  have e2 : ((βp 2).sum fun M w => w * U v γp 2 M) = 0 := by
    simp only [βp, Matrix.cons_val]
    rw [Finsupp.sum_single_index (by simp), U_p]; norm_num [v, D_ne_C, top_D]
  rw [e0, e1, e2]; norm_num [μ]

/-- **Mixed messages can leave the buyer better off than any pure equilibrium.**
One buyer, one good, values 1, 2, 3 with probabilities 1/3, 1/6, 1/2.
(1) There is a mixed equilibrium with ex ante utility 1/2.
(2) Every equilibrium in which the buyer's messages are pure, and so every equilibrium in pure
strategies, has ex ante utility at most 1/6.
(3) An equilibrium in pure strategies with exactly 1/6 exists. -/
theorem mixed_beats_every_pure :
    (∀ t, 0 < μ t) ∧ ∑ t, μ t = 1 ∧
    (∃ β b γ, IsEquilibrium v μ β b γ ∧ exAnte v μ β γ = 1/2) ∧
    (∀ β b γ, IsEquilibrium v μ β b γ → PureBuyer β → exAnte v μ β γ ≤ 1/6) ∧
    (∃ β b γ, IsEquilibrium v μ β b γ ∧ PureBuyer β ∧ PureSeller γ ∧ exAnte v μ β γ = 1/6) := by
  refine ⟨fun t => ?_, ?_, ⟨β', b', γ', mixed_equilibrium, mixed_value⟩,
    fun β b γ h hp => pure_le h hp,
    ⟨βp, bp, γp, pure_equilibrium, fun t => ?_, fun M => ⟨_, rfl⟩, pure_value⟩⟩
  · fin_cases t <;> norm_num [μ]
  · norm_num [μ, Fin.sum_univ_three]
  · fin_cases t
    · exact ⟨MC, rfl⟩
    · exact ⟨MC, rfl⟩
    · exact ⟨MD, rfl⟩

end BuyerDisclosure

#print axioms BuyerDisclosure.mixed_beats_every_pure
