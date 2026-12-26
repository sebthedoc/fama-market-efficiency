import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Static Pricing in Search with Nonobligatory Inspection (Binary Priors)

Formalization of the static pricing model of Zhang, Liu, and Wang
(*Pricing Information in Search with Nonobligatory Inspection*,
arXiv:2610.34369v1, 25 Oct 2026).

Main result: `static_pricing_gt_one_third`. For every `n ≥ 2` independent
nonnegative binary alternatives there is a nonnegative static fee vector with
seller-favourable revenue at least `(1003 / 3000) * Δ`, where `Δ` is the
information surplus. `static_pricing_strictly_gt_one_third`: if `Δ > 0` the
revenue is above `Δ / 3`. The constant `1003 / 3000` is not claimed to be best.
-/

open scoped BigOperators
open Finset

namespace StaticPricingBinary

/-- A nonnegative two-point (binary) random variable taking value `h` with
probability `θ` and `l` with probability `1 - θ`. -/
structure BinAlt where
  l : ℝ
  h : ℝ
  θ : ℝ
  hl : 0 ≤ l
  hlh : l ≤ h
  hθ0 : 0 ≤ θ
  hθ1 : θ ≤ 1

namespace BinAlt

def μ (x : BinAlt) : ℝ := x.θ * x.h + (1 - x.θ) * x.l

def exp (x : BinAlt) (f : ℝ → ℝ) : ℝ := x.θ * f x.h + (1 - x.θ) * f x.l

lemma exp_apply (x : BinAlt) (f : ℝ → ℝ) :
    x.exp f = x.θ * f x.h + (1 - x.θ) * f x.l := rfl

def expExcess (x : BinAlt) (g : ℝ) : ℝ := x.exp (fun v => max (v - g) 0)

def infoVal (x : BinAlt) (y : ℝ) : ℝ := x.exp (fun v => max v y) - max x.μ y

lemma one_sub_θ_nonneg (x : BinAlt) : 0 ≤ 1 - x.θ := sub_nonneg.mpr x.hθ1

lemma l_le_μ (x : BinAlt) : x.l ≤ x.μ := by
  unfold μ; nlinarith [x.hlh, x.hθ0]

lemma μ_le_h (x : BinAlt) : x.μ ≤ x.h := by
  unfold μ; nlinarith [x.hlh, x.one_sub_θ_nonneg]

lemma μ_nonneg (x : BinAlt) : 0 ≤ x.μ := le_trans x.hl x.l_le_μ

lemma exp_nonneg (x : BinAlt) {f : ℝ → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ x.exp f := by
  unfold exp
  exact add_nonneg (mul_nonneg x.hθ0 (hf x.h)) (mul_nonneg x.one_sub_θ_nonneg (hf x.l))

lemma exp_mono (x : BinAlt) {f g : ℝ → ℝ} (hfg : ∀ v, f v ≤ g v) : x.exp f ≤ x.exp g := by
  unfold exp
  nlinarith [x.hθ0, x.one_sub_θ_nonneg, hfg x.h, hfg x.l]

lemma exp_const (x : BinAlt) (c : ℝ) : x.exp (fun _ => c) = c := by
  unfold exp; ring

lemma expExcess_nonneg (x : BinAlt) (g : ℝ) : 0 ≤ x.expExcess g :=
  x.exp_nonneg (fun _ => le_max_right _ _)

lemma expExcess_eq_of_ge_l (x : BinAlt) {g : ℝ} (hg : x.l ≤ g) :
    x.expExcess g = x.θ * max (x.h - g) 0 := by
  unfold expExcess exp
  have h1 : max (x.l - g) 0 = 0 := max_eq_right (by linarith)
  simp [h1]

lemma expExcess_eq_of_le_h (x : BinAlt) {g : ℝ} (hlg : x.l ≤ g) (hgh : g ≤ x.h) :
    x.expExcess g = x.θ * (x.h - g) := by
  rw [x.expExcess_eq_of_ge_l hlg, max_eq_left (by linarith)]

lemma expExcess_antitone (x : BinAlt) {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) :
    x.expExcess g₂ ≤ x.expExcess g₁ :=
  x.exp_mono (fun _ => max_le_max (by linarith) le_rfl)

lemma infoVal_nonneg (x : BinAlt) (y : ℝ) : 0 ≤ x.infoVal y := by
  unfold infoVal exp μ
  apply sub_nonneg.mpr
  apply max_le
  · nlinarith [x.hθ0, x.one_sub_θ_nonneg, le_max_left x.h y, le_max_left x.l y]
  · nlinarith [x.hθ0, x.one_sub_θ_nonneg, le_max_right x.h y, le_max_right x.l y]

lemma infoVal_eq_below_l (x : BinAlt) {y : ℝ} (hy : y ≤ x.l) : x.infoVal y = 0 := by
  unfold infoVal exp; dsimp only
  rw [max_eq_left (le_trans hy x.hlh), max_eq_left hy, max_eq_left (le_trans hy x.l_le_μ)]
  unfold μ; ring

lemma infoVal_eq_low_mid (x : BinAlt) {y : ℝ} (hly : x.l ≤ y) (hym : y ≤ x.μ) :
    x.infoVal y = (1 - x.θ) * (y - x.l) := by
  unfold infoVal exp; dsimp only
  rw [max_eq_left (le_trans hym x.μ_le_h), max_eq_right hly, max_eq_left hym]
  unfold μ; ring

lemma infoVal_eq_mid_high (x : BinAlt) {y : ℝ} (hmy : x.μ ≤ y) (hyh : y ≤ x.h) :
    x.infoVal y = x.θ * (x.h - y) := by
  unfold infoVal exp; dsimp only
  rw [max_eq_left hyh, max_eq_right (le_trans x.l_le_μ hmy), max_eq_right hmy]
  ring

lemma infoVal_eq_above_h (x : BinAlt) {y : ℝ} (hy : x.h ≤ y) : x.infoVal y = 0 := by
  unfold infoVal exp; dsimp only
  rw [max_eq_right hy, max_eq_right (le_trans x.hlh hy), max_eq_right (le_trans x.μ_le_h hy)]
  ring

lemma infoVal_eq_expExcess_of_ge_μ (x : BinAlt) {y : ℝ} (hy : x.μ ≤ y) :
    x.infoVal y = x.expExcess y := by
  by_cases hyh : y ≤ x.h
  · rw [x.infoVal_eq_mid_high hy hyh, x.expExcess_eq_of_le_h (le_trans x.l_le_μ hy) hyh]
  · push Not at hyh
    rw [x.infoVal_eq_above_h (le_of_lt hyh)]
    unfold expExcess exp; dsimp only
    rw [max_eq_right (by linarith), max_eq_right (by linarith [x.hlh])]
    ring

lemma infoVal_le_linear (x : BinAlt) (y : ℝ) :
    x.infoVal y ≤ (1 - x.θ) * max (y - x.l) 0 := by
  by_cases h1 : y ≤ x.l
  · rw [x.infoVal_eq_below_l h1]
    exact mul_nonneg x.one_sub_θ_nonneg (le_max_right _ _)
  push_neg at h1
  rw [max_eq_left (by linarith : 0 ≤ y - x.l)]
  by_cases h2 : y ≤ x.μ
  · rw [x.infoVal_eq_low_mid (le_of_lt h1) h2]
  push_neg at h2
  by_cases h3 : y ≤ x.h
  · rw [x.infoVal_eq_mid_high (le_of_lt h2) h3]
    unfold μ at h2
    nlinarith [x.hθ0, x.one_sub_θ_nonneg]
  push_neg at h3
  rw [x.infoVal_eq_above_h (le_of_lt h3)]
  exact mul_nonneg x.one_sub_θ_nonneg (by linarith)

lemma infoVal_sub_le (x : BinAlt) {u v : ℝ} (huv : u ≤ v) :
    x.infoVal v - x.infoVal u ≤ (1 - x.θ) * (v - u) := by
  by_cases hv1 : v ≤ x.l
  · rw [x.infoVal_eq_below_l hv1, x.infoVal_eq_below_l (le_trans huv hv1)]
    nlinarith [x.one_sub_θ_nonneg]
  push_neg at hv1
  by_cases hv2 : v ≤ x.μ
  · rw [x.infoVal_eq_low_mid (le_of_lt hv1) hv2]
    by_cases hu1 : u ≤ x.l
    · rw [x.infoVal_eq_below_l hu1]; nlinarith [x.one_sub_θ_nonneg]
    · push_neg at hu1
      rw [x.infoVal_eq_low_mid (le_of_lt hu1) (le_trans huv hv2)]
      nlinarith [x.one_sub_θ_nonneg]
  push_neg at hv2
  by_cases hu2 : x.μ ≤ u
  · have hanti : x.infoVal v ≤ x.infoVal u := by
      rw [x.infoVal_eq_expExcess_of_ge_μ (le_of_lt hv2), x.infoVal_eq_expExcess_of_ge_μ hu2]
      exact x.expExcess_antitone huv
    nlinarith [x.one_sub_θ_nonneg]
  push_neg at hu2
  have hv_le : x.infoVal v ≤ x.infoVal x.μ := by
    rw [x.infoVal_eq_expExcess_of_ge_μ (le_of_lt hv2), x.infoVal_eq_expExcess_of_ge_μ le_rfl]
    exact x.expExcess_antitone (le_of_lt hv2)
  rw [x.infoVal_eq_low_mid x.l_le_μ le_rfl] at hv_le
  by_cases hu1 : u ≤ x.l
  · rw [x.infoVal_eq_below_l hu1]; nlinarith [x.one_sub_θ_nonneg]
  · push_neg at hu1
    rw [x.infoVal_eq_low_mid (le_of_lt hu1) (le_of_lt hu2)]
    nlinarith [x.one_sub_θ_nonneg]

lemma infoVal_antitone_ge_μ (x : BinAlt) {u v : ℝ} (hu : x.μ ≤ u) (huv : u ≤ v) :
    x.infoVal v ≤ x.infoVal u := by
  rw [x.infoVal_eq_expExcess_of_ge_μ (le_trans hu huv), x.infoVal_eq_expExcess_of_ge_μ hu]
  exact x.expExcess_antitone huv

lemma infoVal_le_infoVal_μ (x : BinAlt) (y : ℝ) : x.infoVal y ≤ x.infoVal x.μ := by
  rw [x.infoVal_eq_low_mid x.l_le_μ le_rfl]
  by_cases h1 : y ≤ x.μ
  · by_cases h0 : y ≤ x.l
    · rw [x.infoVal_eq_below_l h0]
      exact mul_nonneg x.one_sub_θ_nonneg (sub_nonneg.mpr x.l_le_μ)
    · push_neg at h0
      rw [x.infoVal_eq_low_mid (le_of_lt h0) h1]
      nlinarith [x.one_sub_θ_nonneg]
  · push_neg at h1
    rw [← x.infoVal_eq_low_mid x.l_le_μ le_rfl]
    exact x.infoVal_antitone_ge_μ le_rfl (le_of_lt h1)

end BinAlt

/-! ### Pointwise max/excess inequalities -/

lemma max_sub_excess_le_max_min (b t x g : ℝ) :
    max b (max x t) - max (x - g) 0 ≤ max b (max (min x g) t) := by
  by_cases hxg : x ≤ g
  · rw [max_eq_right (by linarith : x - g ≤ 0), min_eq_left hxg]; linarith
  · push Not at hxg
    rw [max_eq_left (by linarith : 0 ≤ x - g), min_eq_right (le_of_lt hxg)]
    have h1 : b ≤ max b (max g t) := le_max_left _ _
    have h2 : g ≤ max b (max g t) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : t ≤ max b (max g t) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h4 : max b (max x t) ≤ max b (max g t) + (x - g) :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith

lemma max_sub_excess_le_max_of_le (b x g : ℝ) (hg : g ≤ b) :
    max b x - max (x - g) 0 ≤ b := by
  have h := max_sub_excess_le_max_min b b x g
  have h1 : max b (max x b) = max b x := by
    apply le_antisymm
    · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _))
    · exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : max b (max (min x g) b) = b :=
    le_antisymm (max_le le_rfl (max_le (le_trans (min_le_right x g) hg) le_rfl)) (le_max_left _ _)
  rwa [h1, h2] at h

lemma max_sub_excess_eq (r x : ℝ) : max r x - max (x - r) 0 = r := by
  by_cases h : r ≤ x
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · push_neg at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring

/-! ### Stopping payoff, Bellman optimal utility, and seller-favorable revenue -/

section SearchModel

variable {n : ℕ}

/-- Stopping payoff `V(S, b) = max(b, max_{i ∈ S} μᵢ)`. -/
def stopPayoff (A : Fin n → BinAlt) (S : Finset (Fin n)) (b : ℝ) : ℝ :=
  if hS : S.Nonempty then max b (S.sup' hS (fun i => (A i).μ)) else b

lemma le_stopPayoff (A : Fin n → BinAlt) (S : Finset (Fin n)) (b : ℝ) :
    b ≤ stopPayoff A S b := by
  unfold stopPayoff; split_ifs; exact le_max_left _ _; exact le_rfl

lemma μ_le_stopPayoff (A : Fin n → BinAlt) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (b : ℝ) : (A i).μ ≤ stopPayoff A S b := by
  unfold stopPayoff
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [hS, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (fun j => (A j).μ) hi) (le_max_right _ _)

lemma stopPayoff_le (A : Fin n → BinAlt) {S : Finset (Fin n)} {b c : ℝ}
    (hb : b ≤ c) (hμ : ∀ i ∈ S, (A i).μ ≤ c) : stopPayoff A S b ≤ c := by
  unfold stopPayoff
  split_ifs with hS
  · exact max_le hb (Finset.sup'_le hS _ hμ)
  · exact hb

lemma stopPayoff_eq_of_le (A : Fin n → BinAlt) {S : Finset (Fin n)} {b : ℝ}
    (hμ : ∀ i ∈ S, (A i).μ ≤ b) : stopPayoff A S b = b :=
  le_antisymm (stopPayoff_le A le_rfl hμ) (le_stopPayoff A S b)

lemma fold_max_ge_init {α : Type*} [DecidableEq α] (s : Finset α) (z : ℝ) (f : α → ℝ) :
    z ≤ s.fold max z f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

lemma fold_max_ge_mem {α : Type*} [DecidableEq α] (s : Finset α) (z : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : f x ≤ s.fold max z f := by
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (ih hxs) (le_max_right _ _)

lemma fold_max_le {α : Type*} [DecidableEq α] (s : Finset α) (z c : ℝ) (f : α → ℝ)
    (hz : z ≤ c) (hf : ∀ x ∈ s, f x ≤ c) : s.fold max z f ≤ c := by
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma fold_max_eq_or_mem {α : Type*} [DecidableEq α] (s : Finset α) (z : ℝ) (f : α → ℝ) :
    s.fold max z f = z ∨ ∃ x ∈ s, s.fold max z f = f x := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases max_choice (f a) (s.fold max z f) with h1 | h2
    · right; exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rw [h2]
      rcases ih with hz | ⟨x, hx, hfx⟩
      · left; exact hz
      · right; exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

/-- Optimal buyer utility by backward induction on `|S|`.
Allows stopping blindly with any uninspected alternative at its prior mean. -/
noncomputable def optUtil (A : Fin n → BinAlt) (p : Fin n → ℝ) :
    Finset (Fin n) → ℝ → ℝ
  | S, b =>
    let stop := stopPayoff A S b
    S.attach.fold max stop (fun ⟨i, hi⟩ =>
      have : (S.erase i).card < S.card := Finset.card_erase_lt_of_mem hi
      (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i)
termination_by S _ => S.card

lemma stopPayoff_le_optUtil (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    stopPayoff A S b ≤ optUtil A p S b := by
  rw [optUtil]; exact fold_max_ge_init _ _ _

lemma inspect_le_optUtil (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ)
    {i : Fin n} (hi : i ∈ S) :
    (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i ≤ optUtil A p S b := by
  rw [optUtil]; exact fold_max_ge_mem S.attach _ _ (Finset.mem_attach S ⟨i, hi⟩)

lemma optUtil_le (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b c : ℝ)
    (hstop : stopPayoff A S b ≤ c)
    (hinsp : ∀ i ∈ S, (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i ≤ c) :
    optUtil A p S b ≤ c := by
  rw [optUtil]; exact fold_max_le S.attach _ c _ hstop (fun ⟨i, hi⟩ _ => hinsp i hi)

lemma optUtil_eq_stop_or_inspect (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b : ℝ) :
    optUtil A p S b = stopPayoff A S b ∨
    ∃ i ∈ S, optUtil A p S b = (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i := by
  rw [optUtil]
  rcases fold_max_eq_or_mem S.attach _ _ with h | ⟨⟨i, hi⟩, _, h⟩
  · left; exact h
  · right; exact ⟨i, hi, h⟩

/-- Seller-favorable expected revenue under optimal buyer behavior. -/
noncomputable def optRev (A : Fin n → BinAlt) (p : Fin n → ℝ) :
    Finset (Fin n) → ℝ → ℝ
  | S, b =>
    let u := optUtil A p S b
    S.attach.fold max 0 (fun ⟨i, hi⟩ =>
      have : (S.erase i).card < S.card := Finset.card_erase_lt_of_mem hi
      let ui := (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i
      let ri := p i + (A i).exp (fun v => optRev A p (S.erase i) (max b v))
      if ui = u then ri else 0)
termination_by S _ => S.card

lemma optRev_nonneg (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    0 ≤ optRev A p S b := by
  rw [optRev]; exact fold_max_ge_init _ _ _

lemma inspect_rev_le_optRev (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ)
    {i : Fin n} (hi : i ∈ S)
    (hopt : (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i = optUtil A p S b) :
    p i + (A i).exp (fun v => optRev A p (S.erase i) (max b v)) ≤ optRev A p S b := by
  rw [optRev]
  let f : {x // x ∈ S} → ℝ := fun ⟨j, hj⟩ =>
    let ui := (A j).exp (fun v => optUtil A p (S.erase j) (max b v)) - p j
    let ri := p j + (A j).exp (fun v => optRev A p (S.erase j) (max b v))
    if ui = optUtil A p S b then ri else 0
  have h := fold_max_ge_mem S.attach 0 f (Finset.mem_attach S ⟨i, hi⟩)
  change f ⟨i, hi⟩ ≤ _ at h
  have hfi : f ⟨i, hi⟩ = p i + (A i).exp (fun v => optRev A p (S.erase i) (max b v)) := by
    simp [f, hopt]
  rwa [hfi] at h

lemma optRev_ge_of_forall_opt (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b c : ℝ)
    (hstop : stopPayoff A S b = optUtil A p S b → c ≤ 0)
    (hinsp : ∀ i ∈ S,
      (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i = optUtil A p S b →
      c ≤ p i + (A i).exp (fun v => optRev A p (S.erase i) (max b v))) :
    c ≤ optRev A p S b := by
  rcases optUtil_eq_stop_or_inspect A p S b with hs | ⟨i, hi, hiu⟩
  · exact le_trans (hstop hs.symm) (optRev_nonneg A p S b)
  · exact le_trans (hinsp i hi hiu.symm) (inspect_rev_le_optRev A p S b hi hiu.symm)

/-! ### Monotonicity in the revealed value `b` and skipping an alternative -/

lemma optUtil_mono_b (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n))
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    optUtil A p S b₁ ≤ optUtil A p S b₂ := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b₁ b₂ with
  | ind k ih =>
    apply optUtil_le
    · exact le_trans (stopPayoff_le A (le_trans hb (le_stopPayoff A S b₂))
        (fun i hi => μ_le_stopPayoff A hi b₂)) (stopPayoff_le_optUtil A p S b₂)
    · intro i hi
      have hcard : (S.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
      have hmono : (A i).exp (fun v => optUtil A p (S.erase i) (max b₁ v)) ≤
          (A i).exp (fun v => optUtil A p (S.erase i) (max b₂ v)) :=
        (A i).exp_mono (fun v => ih _ hcard (S.erase i) (max_le_max hb le_rfl) rfl)
      linarith [inspect_le_optUtil A p S b₂ hi]

lemma optUtil_erase_le (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ)
    {j : Fin n} (hj : j ∈ S) :
    optUtil A p (S.erase j) b ≤ optUtil A p S b := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b with
  | ind k ih =>
    apply optUtil_le
    · exact le_trans (stopPayoff_le A (le_stopPayoff A S b)
        (fun i hi => μ_le_stopPayoff A (Finset.mem_of_mem_erase hi) b))
        (stopPayoff_le_optUtil A p S b)
    · intro i hi
      have hcard : (S.erase i).card < k := by
        rw [← hc]; exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase hi)
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, hj⟩
      have herase : (S.erase j).erase i = (S.erase i).erase j := Finset.erase_right_comm
      have hmono : (A i).exp (fun v => optUtil A p ((S.erase j).erase i) (max b v)) ≤
          (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) :=
        (A i).exp_mono (fun v => by
          rw [herase]; exact ih _ hcard (S.erase i) (max b v) hj' rfl)
      linarith [inspect_le_optUtil A p S b (Finset.mem_of_mem_erase hi)]

/-! ### Free-report-first lemma -/

lemma optUtil_erase_free_eq (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b : ℝ) {j : Fin n} (hj : j ∈ S) (hpj : p j = 0) :
    optUtil A p S b = (A j).exp (fun v => optUtil A p (S.erase j) (max b v)) := by
  apply le_antisymm
  · induction hc : S.card using Nat.strong_induction_on generalizing S b with
    | ind k ih =>
      apply optUtil_le
      · unfold stopPayoff
        split_ifs with hS
        · have h1 : b ≤ (A j).exp (fun v => optUtil A p (S.erase j) (max b v)) := by
            unfold BinAlt.exp
            have hh : b ≤ optUtil A p (S.erase j) (max b (A j).h) :=
              le_trans (le_max_left _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
            have hl : b ≤ optUtil A p (S.erase j) (max b (A j).l) :=
              le_trans (le_max_left _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
            nlinarith [(A j).hθ0, (A j).one_sub_θ_nonneg]
          apply max_le h1
          apply Finset.sup'_le hS
          intro i hi
          by_cases hij : i = j
          · subst hij
            unfold BinAlt.exp BinAlt.μ
            have hh : (A i).h ≤ optUtil A p (S.erase i) (max b (A i).h) :=
              le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
            have hl : (A i).l ≤ optUtil A p (S.erase i) (max b (A i).l) :=
              le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
          · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
            unfold BinAlt.exp
            have hh : (A i).μ ≤ optUtil A p (S.erase j) (max b (A j).h) :=
              le_trans (μ_le_stopPayoff A hi' _) (stopPayoff_le_optUtil _ _ _ _)
            have hl : (A i).μ ≤ optUtil A p (S.erase j) (max b (A j).l) :=
              le_trans (μ_le_stopPayoff A hi' _) (stopPayoff_le_optUtil _ _ _ _)
            nlinarith [(A j).hθ0, (A j).one_sub_θ_nonneg]
        · unfold BinAlt.exp
          have hh : b ≤ optUtil A p (S.erase j) (max b (A j).h) :=
            le_trans (le_max_left _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
          have hl : b ≤ optUtil A p (S.erase j) (max b (A j).l) :=
            le_trans (le_max_left _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
          nlinarith [(A j).hθ0, (A j).one_sub_θ_nonneg]
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp [hpj]
        · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
          have hcard : (S.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
          have hh := (ih _ hcard (S.erase i) (max b (A i).h) hj' rfl)
          have hl := (ih _ hcard (S.erase i) (max b (A i).l) hj' rfl)
          have hle_eq : (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i ≤
              (A j).exp (fun w =>
                (A i).exp (fun v => optUtil A p ((S.erase j).erase i) (max (max b w) v)) - p i) := by
            unfold BinAlt.exp; dsimp only
            have hswap : (A i).θ * ((A j).θ * optUtil A p ((S.erase i).erase j) (max (max b (A i).h) (A j).h) +
                    (1 - (A j).θ) * optUtil A p ((S.erase i).erase j) (max (max b (A i).h) (A j).l)) +
                  (1 - (A i).θ) * ((A j).θ * optUtil A p ((S.erase i).erase j) (max (max b (A i).l) (A j).h) +
                    (1 - (A j).θ) * optUtil A p ((S.erase i).erase j) (max (max b (A i).l) (A j).l)) - p i =
                (A j).θ * ((A i).θ * optUtil A p ((S.erase j).erase i) (max (max b (A j).h) (A i).h) +
                    (1 - (A i).θ) * optUtil A p ((S.erase j).erase i) (max (max b (A j).h) (A i).l) - p i) +
                  (1 - (A j).θ) * ((A i).θ * optUtil A p ((S.erase j).erase i) (max (max b (A j).l) (A i).h) +
                    (1 - (A i).θ) * optUtil A p ((S.erase j).erase i) (max (max b (A j).l) (A i).l) - p i) := by
              rw [Finset.erase_right_comm]
              have hm1 : max (max b (A i).h) (A j).h = max (max b (A j).h) (A i).h := by ac_rfl
              have hm2 : max (max b (A i).h) (A j).l = max (max b (A j).l) (A i).h := by ac_rfl
              have hm3 : max (max b (A i).l) (A j).h = max (max b (A j).h) (A i).l := by ac_rfl
              have hm4 : max (max b (A i).l) (A j).l = max (max b (A j).l) (A i).l := by ac_rfl
              rw [hm1, hm2, hm3, hm4]; ring
            unfold BinAlt.exp at hh hl; dsimp only at hh hl
            linarith [mul_le_mul_of_nonneg_left hh (A i).hθ0,
              mul_le_mul_of_nonneg_left hl (A i).one_sub_θ_nonneg]
          refine le_trans hle_eq ?_
          have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
          exact (A j).exp_mono (fun w => inspect_le_optUtil A p (S.erase j) (max b w) hi')
  · have h := inspect_le_optUtil A p S b hj
    simpa [hpj] using h

lemma optRev_ge_free_first (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b : ℝ) {j : Fin n} (hj : j ∈ S) (hpj : p j = 0) :
    (A j).exp (fun v => optRev A p (S.erase j) (max b v)) ≤ optRev A p S b := by
  have hopt : (A j).exp (fun v => optUtil A p (S.erase j) (max b v)) - p j = optUtil A p S b := by
    rw [hpj, sub_zero, optUtil_erase_free_eq A p S b hj hpj]
  have h := inspect_rev_le_optRev A p S b hj hopt
  simpa [hpj] using h

/-! ### Exact product expectation of `f(max(b, max_{i ∈ S} Xᵢ))` -/

noncomputable def expMax (A : Fin n → BinAlt) (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ) : ℝ :=
  ∑ ω : Fin n → Bool,
    (∏ i : Fin n, if ω i then (A i).θ else 1 - (A i).θ) *
    f (S.fold max b (fun i => if ω i then (A i).h else (A i).l))

lemma expMax_empty (A : Fin n → BinAlt) (f : ℝ → ℝ) (b : ℝ) :
    expMax A f ∅ b = f b := by
  unfold expMax
  simp only [Finset.fold_empty, ← Finset.sum_mul]
  have hprob : ∑ ω : Fin n → Bool, (∏ i : Fin n, if ω i then (A i).θ else 1 - (A i).θ) = 1 := by
    have h := Fintype.prod_sum (fun (i : Fin n) (bit : Bool) => if bit then (A i).θ else 1 - (A i).θ)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
    convert h.symm using 1
    simp
  rw [hprob, one_mul]

lemma expMax_nonneg (A : Fin n → BinAlt) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (S : Finset (Fin n)) (b : ℝ) : 0 ≤ expMax A f S b := by
  unfold expMax
  apply Finset.sum_nonneg
  intro ω _
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact (A i).hθ0
    · exact (A i).one_sub_θ_nonneg
  · exact hf _

lemma expMax_mono (A : Fin n → BinAlt) {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x)
    (S : Finset (Fin n)) (b : ℝ) : expMax A f S b ≤ expMax A g S b := by
  unfold expMax
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left (hfg _)
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (A i).hθ0
  · exact (A i).one_sub_θ_nonneg

lemma expMax_add (A : Fin n → BinAlt) (f g : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    expMax A (fun x => f x + g x) S b = expMax A f S b + expMax A g S b := by
  unfold expMax
  simp only [mul_add, Finset.sum_add_distrib]

lemma expMax_const_mul (A : Fin n → BinAlt) (c : ℝ) (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    expMax A (fun x => c * f x) S b = c * expMax A f S b := by
  unfold expMax
  rw [Finset.mul_sum]
  congr 1; ext ω; ring

/-- Fubini / peeling off one element `j ∈ S` from `expMax`. -/
lemma expMax_peel (A : Fin n → BinAlt) (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ)
    {j : Fin n} (hj : j ∈ S) :
    expMax A f S b = (A j).exp (fun v => expMax A f (S.erase j) (max b v)) := by
  unfold expMax BinAlt.exp
  have hsplit : ∀ g : (Fin n → Bool) → ℝ,
      ∑ ω : Fin n → Bool, g ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), g ω +
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false), g ω := by
    intro g
    rw [← Finset.sum_union]
    · congr 1; ext ω; simp
    · rw [Finset.disjoint_filter]; intro ω _ h1 h2; simp [h1] at h2
  let P (ω : Fin n → Bool) : ℝ := ∏ i : Fin n, if ω i then (A i).θ else 1 - (A i).θ
  let Q (ω : Fin n → Bool) : ℝ := ∏ i ∈ Finset.univ.erase j, if ω i then (A i).θ else 1 - (A i).θ
  have hP_true : ∀ ω : Fin n → Bool, ω j = true → P ω = (A j).θ * Q ω := by
    intro ω hω; unfold P Q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hω]; simp
  have hP_false : ∀ ω : Fin n → Bool, ω j = false → P ω = (1 - (A j).θ) * Q ω := by
    intro ω hω; unfold P Q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hω]; simp
  let F (v : ℝ) (ω : Fin n → Bool) : ℝ :=
    f ((S.erase j).fold max (max b v) (fun i => if ω i then (A i).h else (A i).l))
  have hfold_eq : ∀ ω : Fin n → Bool,
      S.fold max b (fun i => if ω i then (A i).h else (A i).l) =
      (S.erase j).fold max (max b (if ω j then (A j).h else (A j).l))
        (fun i => if ω i then (A i).h else (A i).l) := by
    intro ω
    have h1 : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
    conv_lhs => rw [h1, Finset.fold_insert (Finset.notMem_erase j S)]
    have hfold_comm : ∀ (T : Finset (Fin n)) (x y : ℝ) (g : Fin n → ℝ),
        max x (T.fold max y g) = T.fold max (max y x) g := by
      intro T x y g
      induction T using Finset.induction_on with
      | empty => simp [max_comm]
      | @insert a T ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha, ← ih]; ac_rfl
    exact hfold_comm (S.erase j) _ b _
  have hbij : ∀ (v : ℝ),
      ∑ ω : Fin n → Bool, P ω * F v ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), Q ω * F v ω := by
    intro v
    rw [hsplit]
    have hswap : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false), P ω * F v ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true),
          (1 - (A j).θ) * Q ω * F v ω := by
      apply Finset.sum_bij (fun ω _ => Function.update ω j true)
      · intro ω _; simp
      · intro ω₁ hω₁ ω₂ hω₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
        ext i
        by_cases hij : i = j
        · subst hij; rw [hω₁, hω₂]
        · have := congr_fun heq i
          simpa [Function.update_of_ne hij] using this
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        refine ⟨Function.update ω j false, by simp, ?_⟩
        ext i
        by_cases hij : i = j
        · subst hij; simp [hω]
        · simp [Function.update_of_ne hij]
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rw [hP_false ω hω]
        have hQ : Q (Function.update ω j true) = Q ω := by
          unfold Q; apply Finset.prod_congr rfl; intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hF : F v (Function.update ω j true) = F v ω := by
          unfold F; congr 1
          apply Finset.fold_congr; intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hQ, hF]
    rw [hswap]
    have htrue : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), P ω * F v ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), (A j).θ * Q ω * F v ω := by
      apply Finset.sum_congr rfl; intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hP_true ω hω]
    rw [htrue, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  dsimp only
  change ∑ ω : Fin n → Bool, P ω * f (S.fold max b (fun i => if ω i then (A i).h else (A i).l)) =
    (A j).θ * ∑ ω : Fin n → Bool, P ω * F (A j).h ω +
    (1 - (A j).θ) * ∑ ω : Fin n → Bool, P ω * F (A j).l ω
  rw [hbij (A j).h, hbij (A j).l, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hswap2 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false),
        P ω * f (S.fold max b (fun i => if ω i then (A i).h else (A i).l)) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true),
        (1 - (A j).θ) * (Q ω * F (A j).l ω) := by
    apply Finset.sum_bij (fun ω _ => Function.update ω j true)
    · intro ω _; simp
    · intro ω₁ hω₁ ω₂ hω₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
      ext i
      by_cases hij : i = j
      · subst hij; rw [hω₁, hω₂]
      · have := congr_fun heq i; simpa [Function.update_of_ne hij] using this
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨Function.update ω j false, by simp, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij; simp [hω]
      · simp [Function.update_of_ne hij]
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hP_false ω hω, hfold_eq ω, hω]
      have hQ : Q (Function.update ω j true) = Q ω := by
        unfold Q; apply Finset.prod_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hF : F (A j).l (Function.update ω j true) = F (A j).l ω := by
        unfold F; congr 1; apply Finset.fold_congr; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hQ, hF]; unfold F; simp; ring
  have htrue2 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true),
        P ω * f (S.fold max b (fun i => if ω i then (A i).h else (A i).l)) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true),
        (A j).θ * (Q ω * F (A j).h ω) := by
    apply Finset.sum_congr rfl; intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [hP_true ω hω, hfold_eq ω, hω]; unfold F; simp; ring
  rw [htrue2, hswap2, ← Finset.sum_add_distrib]

lemma expMax_eq_of_le (A : Fin n → BinAlt) (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ)
    (hh : ∀ i ∈ S, (A i).h ≤ b) :
    expMax A f S b = f b := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b with
  | ind k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨j, hj⟩ := hS
      rw [expMax_peel A f S b hj]
      have hcard : (S.erase j).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hj
      have hh' : ∀ i ∈ S.erase j, (A i).h ≤ b := fun i hi => hh i (Finset.mem_of_mem_erase hi)
      unfold BinAlt.exp; dsimp only
      rw [max_eq_left (hh j hj), max_eq_left (le_trans (A j).hlh (hh j hj)),
        ih _ hcard (S.erase j) b hh' rfl]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, expMax_empty]

/-! ### Capped-value upper bounds (with ALL blind selections allowed!) -/

lemma optUtil_le_reserve_ge (A : Fin n → BinAlt) (p : Fin n → ℝ) (r : ℝ)
    (S : Finset (Fin n)) (b : ℝ)
    (hμ : ∀ i ∈ S, (A i).μ ≤ r)
    (hp : ∀ i ∈ S, (A i).expExcess r ≤ p i) :
    optUtil A p S b ≤ max b r := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b with
  | ind k ih =>
    apply optUtil_le
    · exact stopPayoff_le A (le_max_left _ _) (fun i hi => le_trans (hμ i hi) (le_max_right _ _))
    · intro i hi
      have hcard : (S.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
      have hh := ih _ hcard (S.erase i) (max b (A i).h)
        (fun j hj => hμ j (Finset.mem_of_mem_erase hj))
        (fun j hj => hp j (Finset.mem_of_mem_erase hj)) rfl
      have hl := ih _ hcard (S.erase i) (max b (A i).l)
        (fun j hj => hμ j (Finset.mem_of_mem_erase hj))
        (fun j hj => hp j (Finset.mem_of_mem_erase hj)) rfl
      have hpi := hp i hi
      unfold BinAlt.expExcess BinAlt.exp at hpi
      unfold BinAlt.exp; dsimp only at hpi ⊢
      have h1 : max (max b (A i).h) r - max ((A i).h - r) 0 ≤ max b r := by
        have := max_sub_excess_le_max_of_le (max b r) (A i).h r (le_max_right b r)
        have heq : max (max b r) (A i).h = max (max b (A i).h) r := by ac_rfl
        rwa [heq] at this
      have h2 : max (max b (A i).l) r - max ((A i).l - r) 0 ≤ max b r := by
        have := max_sub_excess_le_max_of_le (max b r) (A i).l r (le_max_right b r)
        have heq : max (max b r) (A i).l = max (max b (A i).l) r := by ac_rfl
        rwa [heq] at this
      nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]

lemma optUtil_le_capped_with_one (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (k : Fin n) (g₁ r : ℝ) (S : Finset (Fin n)) (b : ℝ)
    (hμ : ∀ i ∈ S, i ≠ k → (A i).μ ≤ r)
    (hp : ∀ i ∈ S, i ≠ k → (A i).expExcess r ≤ p i)
    (hpk : (A k).expExcess g₁ ≤ p k)
    (hmean : (A k).μ ≤ (A k).exp (fun v => max (min v g₁) r)) :
    optUtil A p S b ≤ if k ∈ S then (A k).exp (fun v => max b (max (min v g₁) r)) else max b r := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b with
  | ind m ih =>
    split_ifs with hk
    · apply optUtil_le
      · apply stopPayoff_le
        · unfold BinAlt.exp
          nlinarith [(A k).hθ0, (A k).one_sub_θ_nonneg,
            le_max_left b (max (min (A k).h g₁) r),
            le_max_left b (max (min (A k).l g₁) r)]
        · intro i hi
          by_cases hik : i = k
          · subst hik
            apply le_trans hmean
            unfold BinAlt.exp
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg,
              le_max_right b (max (min (A i).h g₁) r),
              le_max_right b (max (min (A i).l g₁) r)]
          · have : (A i).μ ≤ r := hμ i hi hik
            unfold BinAlt.exp
            have h1 : r ≤ max b (max (min (A k).h g₁) r) := le_trans (le_max_right _ _) (le_max_right _ _)
            have h2 : r ≤ max b (max (min (A k).l g₁) r) := le_trans (le_max_right _ _) (le_max_right _ _)
            nlinarith [(A k).hθ0, (A k).one_sub_θ_nonneg]
      · intro i hi
        have hcard : (S.erase i).card < m := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
        by_cases hik : i = k
        · subst hik
          have hnot : i ∉ S.erase i := Finset.notMem_erase i S
          have hh := ih _ hcard (S.erase i) (max b (A i).h)
            (fun j hj _ => hμ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
            (fun j hj _ => hp j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) rfl
          have hl := ih _ hcard (S.erase i) (max b (A i).l)
            (fun j hj _ => hμ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
            (fun j hj _ => hp j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) rfl
          simp only [hnot, ↓reduceIte] at hh hl
          unfold BinAlt.expExcess BinAlt.exp at hpk
          unfold BinAlt.exp; dsimp only at hpk ⊢
          have h1 := max_sub_excess_le_max_min b r (A i).h g₁
          have h2 := max_sub_excess_le_max_min b r (A i).l g₁
          have heq1 : max (max b (A i).h) r = max b (max (A i).h r) := by ac_rfl
          have heq2 : max (max b (A i).l) r = max b (max (A i).l r) := by ac_rfl
          rw [heq1] at hh; rw [heq2] at hl
          nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
        · have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
          have hh := ih _ hcard (S.erase i) (max b (A i).h)
            (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
            (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk) rfl
          have hl := ih _ hcard (S.erase i) (max b (A i).l)
            (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
            (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk) rfl
          simp only [hk', ↓reduceIte] at hh hl
          have hpi := hp i hi hik
          unfold BinAlt.expExcess BinAlt.exp at hpi
          unfold BinAlt.exp; dsimp only at hpi ⊢
          have pt : ∀ x v : ℝ,
              max (max b x) (max (min v g₁) r) - max (x - r) 0 ≤ max b (max (min v g₁) r) := by
            intro x v
            have hle : r ≤ max b (max (min v g₁) r) := le_trans (le_max_right _ _) (le_max_right _ _)
            have := max_sub_excess_le_max_of_le (max b (max (min v g₁) r)) x r hle
            have heq : max (max b (max (min v g₁) r)) x = max (max b x) (max (min v g₁) r) := by ac_rfl
            rwa [heq] at this
          have hstep1 := mul_le_mul_of_nonneg_left hh (A i).hθ0
          have hstep2 := mul_le_mul_of_nonneg_left hl (A i).one_sub_θ_nonneg
          unfold BinAlt.exp at hstep1 hstep2; dsimp only at hstep1 hstep2
          have hpt1 := mul_le_mul_of_nonneg_left (pt (A i).h (A k).h) (mul_nonneg (A i).hθ0 (A k).hθ0)
          have hpt2 := mul_le_mul_of_nonneg_left (pt (A i).h (A k).l) (mul_nonneg (A i).hθ0 (A k).one_sub_θ_nonneg)
          have hpt3 := mul_le_mul_of_nonneg_left (pt (A i).l (A k).h) (mul_nonneg (A i).one_sub_θ_nonneg (A k).hθ0)
          have hpt4 := mul_le_mul_of_nonneg_left (pt (A i).l (A k).l) (mul_nonneg (A i).one_sub_θ_nonneg (A k).one_sub_θ_nonneg)
          linarith
    · exact optUtil_le_reserve_ge A p r S b
        (fun i hi => hμ i hi (fun h => hk (h ▸ hi)))
        (fun i hi => hp i hi (fun h => hk (h ▸ hi)))

/-! ### Lemma 4.3: Binary reports above a common reserve -/

lemma reserve_optUtil_eq_r (A : Fin n → BinAlt) (p : Fin n → ℝ) (r : ℝ)
    (S : Finset (Fin n)) (b : ℝ) (hbr : r ≤ b)
    (hμ : ∀ i ∈ S, (A i).μ ≤ r)
    (hp : ∀ i ∈ S, (A i).expExcess r ≤ p i) :
    optUtil A p S b = b := by
  apply le_antisymm
  · have h := optUtil_le_reserve_ge A p r S b hμ hp
    rwa [max_eq_left hbr] at h
  · exact le_trans (le_stopPayoff A S b) (stopPayoff_le_optUtil A p S b)

lemma reserve_optRev_ge_expMax (A : Fin n → BinAlt) (p : Fin n → ℝ) (r : ℝ)
    (S : Finset (Fin n))
    (hμ : ∀ i ∈ S, (A i).μ ≤ r)
    (hp : ∀ i ∈ S, p i = (A i).expExcess r)
    (hutil : ∀ T ⊆ S, optUtil A p T r = r) :
    expMax A (fun x => max (x - r) 0) S r ≤ optRev A p S r := by
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun j => (A j).h) hS
      have hcard : (S.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
      have hsub : S.erase i ⊆ S := Finset.erase_subset i S
      have hμ' : ∀ j ∈ S.erase i, (A j).μ ≤ r := fun j hj => hμ j (hsub hj)
      have hp' : ∀ j ∈ S.erase i, p j = (A j).expExcess r := fun j hj => hp j (hsub hj)
      have hutil' : ∀ T ⊆ S.erase i, optUtil A p T r = r := fun T hT => hutil T (Subset.trans hT hsub)
      have hrev_l := ih _ hcard (S.erase i) hμ' hp' hutil' rfl
      have hopt_i : (A i).exp (fun v => optUtil A p (S.erase i) (max r v)) - p i = optUtil A p S r := by
        rw [hutil S Subset.rfl, hp i hi]
        have hh := reserve_optUtil_eq_r A p r (S.erase i) (max r (A i).h) (le_max_left _ _)
          hμ' (fun j hj => le_of_eq (hp' j hj).symm)
        have hl := reserve_optUtil_eq_r A p r (S.erase i) (max r (A i).l) (le_max_left _ _)
          hμ' (fun j hj => le_of_eq (hp' j hj).symm)
        unfold BinAlt.exp BinAlt.expExcess; unfold BinAlt.exp; dsimp only
        rw [hh, hl]
        nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg, max_sub_excess_eq r (A i).h, max_sub_excess_eq r (A i).l]
      have hle_rev := inspect_rev_le_optRev A p S r hi hopt_i
      rw [expMax_peel A _ S r hi]
      refine le_trans ?_ hle_rev
      rw [hp i hi]
      unfold BinAlt.exp BinAlt.expExcess; unfold BinAlt.exp; dsimp only
      have hhigh : expMax A (fun x => max (x - r) 0) (S.erase i) (max r (A i).h) = max ((A i).h - r) 0 := by
        have h0 := expMax_eq_of_le A (fun x => max (x - r) 0) (S.erase i) (max r (A i).h)
          (fun j hj => le_trans (hmax j (hsub hj)) (le_max_right r (A i).h))
        rw [h0]
        by_cases hrh : r ≤ (A i).h
        · rw [max_eq_right hrh]
        · push Not at hrh; rw [max_eq_left (le_of_lt hrh), max_eq_right (by linarith), max_eq_right (by linarith)]
      have hlow : expMax A (fun x => max (x - r) 0) (S.erase i) (max r (A i).l) ≤
          max ((A i).l - r) 0 + optRev A p (S.erase i) r := by
        by_cases hlr : (A i).l ≤ r
        · rw [max_eq_left hlr, max_eq_right (by linarith : (A i).l - r ≤ 0), zero_add]
          exact hrev_l
        · push_neg at hlr
          have := hμ i hi
          have := (A i).l_le_μ
          linarith
      rw [hhigh]
      have hrn_h : 0 ≤ optRev A p (S.erase i) (max r (A i).h) := optRev_nonneg _ _ _ _
      have hm1 : (1 - (A i).θ) * expMax A (fun x => max (x - r) 0) (S.erase i) (max r (A i).l) ≤
          (1 - (A i).θ) * (max ((A i).l - r) 0 + optRev A p (S.erase i) r) :=
        mul_le_mul_of_nonneg_left hlow (A i).one_sub_θ_nonneg
      have hm2 : 0 ≤ (A i).θ * optRev A p (S.erase i) (max r (A i).h) :=
        mul_nonneg (A i).hθ0 hrn_h
      have hl_eq : max r (A i).l = r := max_eq_left (le_trans (A i).l_le_μ (hμ i hi))
      rw [hl_eq] at hm1 ⊢
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, expMax_empty]
      simp [optRev_nonneg]

/-! ### Claim 1 & Claim 2: Exact characterization for Scheme `S₄` -/

/-- Claim 1: Under reserve prices `pᵢ = 𝔼[(Xᵢ - m)⁺]` for `i ∈ K` (with `μᵢ ≤ m`),
for ANY `b ≥ m`, adding report `k` (with mean `m`) at price `p k` gives exact utility
`max(b, b + v_k(b) - p k)`. -/
lemma optUtil_with_one_ge_m (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (k : Fin n) (S : Finset (Fin n)) (b : ℝ)
    (hk : k ∈ S) (hbm : (A k).μ ≤ b)
    (hμ : ∀ i ∈ S, i ≠ k → (A i).μ ≤ (A k).μ)
    (hp : ∀ i ∈ S, i ≠ k → p i = (A i).expExcess (A k).μ) :
    optUtil A p S b = max b (b + (A k).infoVal b - p k) := by
  apply le_antisymm
  · induction hc : S.card using Nat.strong_induction_on generalizing S b with
    | ind q ih =>
      apply optUtil_le
      · rw [stopPayoff_eq_of_le A (fun i hi => by
          by_cases hik : i = k
          · subst hik; exact hbm
          · exact le_trans (hμ i hi hik) hbm)]
        exact le_max_left _ _
      · intro i hi
        have hcard : (S.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
        by_cases hik : i = k
        · subst hik
          have hh := reserve_optUtil_eq_r A p (A i).μ (S.erase i) (max b (A i).h)
            (le_trans hbm (le_max_left _ _))
            (fun j hj => hμ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
            (fun j hj => le_of_eq (hp j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).symm)
          have hl := reserve_optUtil_eq_r A p (A i).μ (S.erase i) (max b (A i).l)
            (le_trans hbm (le_max_left _ _))
            (fun j hj => hμ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
            (fun j hj => le_of_eq (hp j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).symm)
          unfold BinAlt.infoVal BinAlt.exp; dsimp only
          rw [hh, hl, max_eq_right hbm, max_comm b (A i).h, max_comm b (A i).l]
          exact le_trans (by linarith) (le_max_right _ _)
        · have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
          have hh := ih _ hcard (S.erase i) (max b (A i).h) hk' (le_trans hbm (le_max_left _ _))
            (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
            (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk) rfl
          have hl := ih _ hcard (S.erase i) (max b (A i).l) hk' (le_trans hbm (le_max_left _ _))
            (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
            (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk) rfl
          -- `g(x) = max(x, x + v_k(x) - p k)` is 1-Lipschitz on `[μ_k, ∞)`.
          have g_lip : ∀ x : ℝ, b ≤ x →
              max x (x + (A k).infoVal x - p k) - max b (b + (A k).infoVal b - p k) ≤ x - b := by
            intro x hbx
            have hanti : (A k).infoVal x ≤ (A k).infoVal b := (A k).infoVal_antitone_ge_μ hbm hbx
            have h1 : x ≤ max b (b + (A k).infoVal b - p k) + (x - b) := by
              linarith [le_max_left b (b + (A k).infoVal b - p k)]
            have h2 : x + (A k).infoVal x - p k ≤ max b (b + (A k).infoVal b - p k) + (x - b) := by
              linarith [le_max_right b (b + (A k).infoVal b - p k)]
            linarith [max_le h1 h2]
          have h1 : max (max b (A i).h) (max b (A i).h + (A k).infoVal (max b (A i).h) - p k) -
              max ((A i).h - (A k).μ) 0 ≤ max b (b + (A k).infoVal b - p k) := by
            have := g_lip (max b (A i).h) (le_max_left _ _)
            have hsub : max b (A i).h - b ≤ max ((A i).h - (A k).μ) 0 := by
              by_cases hbh : b ≤ (A i).h
              · rw [max_eq_right hbh]; exact le_trans (by linarith) (le_max_left _ _)
              · push_neg at hbh; rw [max_eq_left (le_of_lt hbh)]; simp
            linarith
          have h2 : max (max b (A i).l) (max b (A i).l + (A k).infoVal (max b (A i).l) - p k) -
              max ((A i).l - (A k).μ) 0 ≤ max b (b + (A k).infoVal b - p k) := by
            have := g_lip (max b (A i).l) (le_max_left _ _)
            have hsub : max b (A i).l - b ≤ max ((A i).l - (A k).μ) 0 := by
              by_cases hbl : b ≤ (A i).l
              · rw [max_eq_right hbl]; exact le_trans (by linarith) (le_max_left _ _)
              · push_neg at hbl; rw [max_eq_left (le_of_lt hbl)]; simp
            linarith
          rw [hp i hi hik]
          unfold BinAlt.expExcess BinAlt.exp; dsimp only
          nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg,
            mul_le_mul_of_nonneg_left hh (A i).hθ0,
            mul_le_mul_of_nonneg_left hl (A i).one_sub_θ_nonneg]
  · apply max_le
    · exact le_trans (le_stopPayoff A S b) (stopPayoff_le_optUtil A p S b)
    · have hinsp := inspect_le_optUtil A p S b hk
      have hh : max b (A k).h ≤ optUtil A p (S.erase k) (max b (A k).h) :=
        le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _)
      have hl : max b (A k).l ≤ optUtil A p (S.erase k) (max b (A k).l) :=
        le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _)
      have hexp : b + (A k).infoVal b ≤ (A k).exp (fun v => optUtil A p (S.erase k) (max b v)) := by
        unfold BinAlt.infoVal BinAlt.exp
        rw [max_eq_right hbm]
        have hsum : b + ((A k).θ * max (A k).h b + (1 - (A k).θ) * max (A k).l b - b) =
            (A k).θ * max b (A k).h + (1 - (A k).θ) * max b (A k).l := by
          rw [max_comm b (A k).h, max_comm b (A k).l]; ring
        rw [hsum]
        nlinarith [(A k).hθ0, (A k).one_sub_θ_nonneg]
      linarith

/-- Strictness of Claim 1: when `b > m`, `v_k(b) > p k`, and every `i ∈ S \ {k}`
has `μᵢ ≤ m < hᵢ` and `θᵢ > 0`, NO utility-optimal policy ever inspects any `i ≠ k`
before report `k` (provided `hᵢ > b`; for `hᵢ ≤ b` it pays `pᵢ > 0` for zero gain). -/
lemma optRev_with_one_gt_m (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (k : Fin n) (S : Finset (Fin n)) (b : ℝ)
    (hk : k ∈ S) (hbm : (A k).μ < b) (hv : p k < (A k).infoVal b)
    (hμ : ∀ i ∈ S, i ≠ k → (A i).μ ≤ (A k).μ)
    (hh : ∀ i ∈ S, i ≠ k → (A k).μ < (A i).h)
    (hθ : ∀ i ∈ S, i ≠ k → 0 < (A i).θ)
    (hp : ∀ i ∈ S, i ≠ k → p i = (A i).expExcess (A k).μ) :
    p k ≤ optRev A p S b := by
  have hu := optUtil_with_one_ge_m A p k S b hk (le_of_lt hbm) hμ hp
  rw [max_eq_right (by linarith : b ≤ b + (A k).infoVal b - p k)] at hu
  apply optRev_ge_of_forall_opt
  · intro hstop
    rw [stopPayoff_eq_of_le A (fun i hi => by
      by_cases hik : i = k
      · subst hik; exact le_of_lt hbm
      · exact le_trans (hμ i hi hik) (le_of_lt hbm)), hu] at hstop
    linarith
  · intro i hi hiu
    by_cases hik : i = k
    · subst hik
      linarith [(A i).exp_nonneg (fun v => optRev_nonneg A p (S.erase i) (max b v))]
    · exfalso
      have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
      have hhi_gt : (A k).μ < (A i).h := hh i hi hik
      have hθi : 0 < (A i).θ := hθ i hi hik
      have hli_le : (A i).l ≤ (A k).μ := le_trans (A i).l_le_μ (hμ i hi hik)
      have hUh := optUtil_with_one_ge_m A p k (S.erase i) (max b (A i).h) hk'
        (le_trans (le_of_lt hbm) (le_max_left _ _))
        (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
        (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk)
      have hUl := optUtil_with_one_ge_m A p k (S.erase i) (max b (A i).l) hk'
        (le_trans (le_of_lt hbm) (le_max_left _ _))
        (fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk)
        (fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk)
      rw [max_eq_left (le_trans hli_le (le_of_lt hbm)),
        max_eq_right (by linarith : b ≤ b + (A k).infoVal b - p k)] at hUl
      have h_strict : max (max b (A i).h) (max b (A i).h + (A k).infoVal (max b (A i).h) - p k) -
          max ((A i).h - (A k).μ) 0 < b + (A k).infoVal b - p k := by
        have hanti := (A k).infoVal_antitone_ge_μ (le_of_lt hbm) (le_max_left b (A i).h)
        rw [max_eq_left (by linarith : 0 ≤ (A i).h - (A k).μ)]
        by_cases hcmp : b ≤ (A i).h
        · rw [max_eq_right hcmp] at hanti ⊢
          have hmx : max (A i).h ((A i).h + (A k).infoVal (A i).h - p k) ≤
              b + (A k).infoVal b - p k + ((A i).h - b) :=
            max_le (by linarith) (by linarith)
          linarith
        · push Not at hcmp; rw [max_eq_left (le_of_lt hcmp)] at hanti ⊢
          rw [max_eq_right (by linarith : b ≤ b + (A k).infoVal b - p k)]
          linarith
      rw [hu, hp i hi hik] at hiu
      unfold BinAlt.expExcess BinAlt.exp at hiu; dsimp only at hiu
      rw [hUh, max_eq_left (le_trans hli_le (le_of_lt hbm)), hUl,
        max_eq_right (by linarith : (A i).l - (A k).μ ≤ 0)] at hiu
      nlinarith [(A i).one_sub_θ_nonneg]

/-- Claim 2 (strict version): for `K` with `μᵢ ≤ m < hᵢ` and `θᵢ > 0`,
if `v_k(m) > p k`, then EVERY seller-favorable optimal policy at `({k} ∪ K, m)`
has expected revenue `≥ p k`. -/
lemma optRev_with_one_eq_m_of_lt (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (k : Fin n) (S : Finset (Fin n)) (hk : k ∈ S) (hpk_nonneg : 0 ≤ p k)
    (hv : p k < (A k).infoVal (A k).μ)
    (hμ : ∀ i ∈ S, i ≠ k → (A i).μ ≤ (A k).μ)
    (hh : ∀ i ∈ S, i ≠ k → (A k).μ < (A i).h)
    (hθ : ∀ i ∈ S, i ≠ k → 0 < (A i).θ)
    (hp : ∀ i ∈ S, i ≠ k → p i = (A i).expExcess (A k).μ) :
    p k ≤ optRev A p S (A k).μ := by
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | ind q ih =>
    have hu := optUtil_with_one_ge_m A p k S (A k).μ hk le_rfl hμ hp
    rw [max_eq_right (by linarith : (A k).μ ≤ (A k).μ + (A k).infoVal (A k).μ - p k)] at hu
    apply optRev_ge_of_forall_opt
    · intro hstop
      rw [stopPayoff_eq_of_le A (fun i hi => by
        by_cases hik : i = k; subst hik; exact le_rfl; exact hμ i hi hik), hu] at hstop
      linarith
    · intro i hi hiu
      by_cases hik : i = k
      · subst hik
        linarith [(A i).exp_nonneg (fun v => optRev_nonneg A p (S.erase i) (max (A i).μ v))]
      · have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
        have hcard : (S.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
        have hμ' : ∀ j ∈ S.erase i, j ≠ k → (A j).μ ≤ (A k).μ :=
          fun j hj hjk => hμ j (Finset.mem_of_mem_erase hj) hjk
        have hh' : ∀ j ∈ S.erase i, j ≠ k → (A k).μ < (A j).h :=
          fun j hj hjk => hh j (Finset.mem_of_mem_erase hj) hjk
        have hθ' : ∀ j ∈ S.erase i, j ≠ k → 0 < (A j).θ :=
          fun j hj hjk => hθ j (Finset.mem_of_mem_erase hj) hjk
        have hp' : ∀ j ∈ S.erase i, j ≠ k → p j = (A j).expExcess (A k).μ :=
          fun j hj hjk => hp j (Finset.mem_of_mem_erase hj) hjk
        have hlm_i : (A i).l ≤ (A k).μ := le_trans (A i).l_le_μ (hμ i hi hik)
        have hlt_h : (A k).μ < (A i).h := hh i hi hik
        have hθ_pos : 0 < (A i).θ := hθ i hi hik
        have hrl : p k ≤ optRev A p (S.erase i) (max (A k).μ (A i).l) := by
          rw [max_eq_left hlm_i]; exact ih _ hcard (S.erase i) hk' hμ' hh' hθ' hp' rfl
        by_cases hvh : p k < (A k).infoVal (A i).h
        · have hrh : p k ≤ optRev A p (S.erase i) (max (A k).μ (A i).h) := by
            rw [max_eq_right (le_of_lt hlt_h)]
            exact optRev_with_one_gt_m A p k (S.erase i) (A i).h hk' hlt_h hvh hμ' hh' hθ' hp'
          have hpi_nn : 0 ≤ p i := by rw [hp i hi hik]; exact (A i).expExcess_nonneg _
          unfold BinAlt.exp; dsimp only
          nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
        · exfalso
          push Not at hvh
          have hhh := optUtil_with_one_ge_m A p k (S.erase i) (max (A k).μ (A i).h) hk'
            (le_max_left _ _) hμ' hp'
          have hll := optUtil_with_one_ge_m A p k (S.erase i) (max (A k).μ (A i).l) hk'
            (le_max_left _ _) hμ' hp'
          rw [max_eq_right (le_of_lt hlt_h),
            max_eq_left (by linarith : (A i).h + (A k).infoVal (A i).h - p k ≤ (A i).h)] at hhh
          rw [max_eq_left hlm_i,
            max_eq_right (by linarith : (A k).μ ≤ (A k).μ + (A k).infoVal (A k).μ - p k)] at hll
          rw [hu, hp i hi hik] at hiu
          unfold BinAlt.expExcess BinAlt.exp at hiu; dsimp only at hiu
          rw [max_eq_right (le_of_lt hlt_h), hhh, max_eq_left hlm_i, hll,
            max_eq_left (by linarith : 0 ≤ (A i).h - (A k).μ),
            max_eq_right (by linarith : (A i).l - (A k).μ ≤ 0)] at hiu
          nlinarith [(A i).one_sub_θ_nonneg]

end SearchModel

/-! ### High-level surplus inequalities (Theorems 1–2) -/

/-- Exact surplus decomposition: `Δ = A + B`. -/
lemma surplus_decomp (x₁ : BinAlt) (y : ℝ) :
    max x₁.h y * x₁.θ + max x₁.l y * (1 - x₁.θ) - x₁.μ =
      x₁.infoVal y + max (y - x₁.μ) 0 := by
  unfold BinAlt.infoVal BinAlt.exp
  have : max x₁.μ y = x₁.μ + max (y - x₁.μ) 0 := by
    by_cases h : x₁.μ ≤ y
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · push_neg at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring
  linarith

/-- For any realization `z` and binary `x₂` with `t = μ₂`:
`𝔼_{x₂}[v₁(max(x₂, z))] ≤ (1 - θ₂) * C(z) + E(z)`. -/
lemma infoVal_cond_x2_le_C_E (x₁ x₂ : BinAlt) (z : ℝ) :
    x₂.exp (fun x => x₁.infoVal (max x z)) ≤
      (1 - x₂.θ) * ((1 - x₁.θ) * (max (x₂.μ - x₁.l) 0 + max (z - x₂.μ) 0)) +
      x₂.θ * (x₁.infoVal x₂.h + (1 - x₁.θ) * max (z - x₂.h) 0) := by
  unfold BinAlt.exp
  have hl : x₁.infoVal (max x₂.l z) ≤ (1 - x₁.θ) * (max (x₂.μ - x₁.l) 0 + max (z - x₂.μ) 0) := by
    calc x₁.infoVal (max x₂.l z)
        ≤ (1 - x₁.θ) * max (max x₂.l z - x₁.l) 0 := x₁.infoVal_le_linear _
      _ ≤ (1 - x₁.θ) * (max (x₂.μ - x₁.l) 0 + max (z - x₂.μ) 0) := by
          apply mul_le_mul_of_nonneg_left _ x₁.one_sub_θ_nonneg
          have h1 : x₂.l - x₁.l ≤ max (x₂.μ - x₁.l) 0 + max (z - x₂.μ) 0 := by
            linarith [x₂.l_le_μ, le_max_left (x₂.μ - x₁.l) 0, le_max_right (z - x₂.μ) 0]
          have h2 : z - x₁.l ≤ max (x₂.μ - x₁.l) 0 + max (z - x₂.μ) 0 := by
            linarith [le_max_left (x₂.μ - x₁.l) 0, le_max_left (z - x₂.μ) 0]
          have h3 : max x₂.l z - x₁.l = max (x₂.l - x₁.l) (z - x₁.l) := by
            simp [max_sub_sub_right]
          rw [h3]
          exact max_le (max_le h1 h2) (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hh : x₁.infoVal (max x₂.h z) ≤ x₁.infoVal x₂.h + (1 - x₁.θ) * max (z - x₂.h) 0 := by
    have hsub := x₁.infoVal_sub_le (le_max_left x₂.h z)
    have hdiff : max x₂.h z - x₂.h = max (z - x₂.h) 0 := by
      by_cases h : x₂.h ≤ z
      · rw [max_eq_right h, max_eq_left (by linarith)]
      · push Not at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring
    rw [hdiff] at hsub
    linarith
  nlinarith [x₂.hθ0, x₂.one_sub_θ_nonneg]

/-- Unconditional improvement over Table 2:
from `Δ ≤ B + (1 - θ₂) * C + E`, we obtain `max(B, C, E) ≥ Δ / (3 - θ₂)`. -/
theorem three_minus_theta2_bound {Δ B C E θ₂ : ℝ}
    (hθ1 : θ₂ ≤ 1)
    (hdecomp : Δ ≤ B + (1 - θ₂) * C + E) :
    Δ / (3 - θ₂) ≤ max B (max C E) := by
  have hden : 0 < 3 - θ₂ := by linarith
  rw [div_le_iff₀ hden]
  have hB : B ≤ max B (max C E) := le_max_left _ _
  have hC : C ≤ max B (max C E) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hE : E ≤ max B (max C E) := le_trans (le_max_right _ _) (le_max_right _ _)
  nlinarith

/-- Whenever `θ₂ ≥ 1/2`, `max(B, C, E) ≥ (2 / 5) * Δ`. -/
theorem two_fifths_of_theta2_ge_half {Δ B C E θ₂ : ℝ}
    (hθ : (1 : ℝ) / 2 ≤ θ₂) (hθ1 : θ₂ ≤ 1) (hΔ : 0 ≤ Δ)
    (hdecomp : Δ ≤ B + (1 - θ₂) * C + E) :
    (2 : ℝ) / 5 * Δ ≤ max B (max C E) := by
  have h := three_minus_theta2_bound hθ1 hdecomp
  have hden : 0 < 3 - θ₂ := by linarith
  calc (2 : ℝ) / 5 * Δ ≤ Δ / (3 - θ₂) := by
        rw [le_div_iff₀ hden]; nlinarith
    _ ≤ max B (max C E) := h

/-- Whenever `θ₂ < 1/2` and `h₂ ≤ m` (so `B_Z = B`) and `v₁(h₂) ≥ B_Z`,
combining `B, C, R₄ ≥ D + (1 - θ₂) * B` gives `max(B, C, R₄) ≥ (2 / 5) * Δ`. -/
theorem two_fifths_of_h2_le_m {Δ B C D R₄ θ₂ : ℝ}
    (hθ : θ₂ < (1 : ℝ) / 2)
    (hB : 0 ≤ B)
    (hdecomp : Δ ≤ B + C + D)
    (hR4 : D + (1 - θ₂) * B ≤ R₄) :
    (2 : ℝ) / 5 * Δ ≤ max B (max C R₄) := by
  have hsum : Δ ≤ θ₂ * B + C + R₄ := by linarith
  have hB' : B ≤ max B (max C R₄) := le_max_left _ _
  have hC' : C ≤ max B (max C R₄) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR' : R₄ ≤ max B (max C R₄) := le_trans (le_max_right _ _) (le_max_right _ _)
  nlinarith

/-- Whenever `θ₂ < 1/2` and `v₁(h₂) < B_Z ≤ B` (so `D < θ₂ * B`),
`max(B, C) ≥ (2 / 5) * Δ`. -/
theorem two_fifths_of_D_lt_theta2_B {Δ B C D θ₂ : ℝ}
    (hθ : θ₂ < (1 : ℝ) / 2)
    (hB : 0 ≤ B)
    (hdecomp : Δ ≤ B + C + D)
    (hD : D ≤ θ₂ * B) :
    (2 : ℝ) / 5 * Δ ≤ max B C := by
  have hB' : B ≤ max B C := le_max_left _ _
  have hC' : C ≤ max B C := le_max_right _ _
  nlinarith

/-- Master theorem (algebraic combination): for ANY nonnegative `Δ, B, C, D, E, R₄, θ₂`
satisfying the exact inequalities from schemes `S₁, S₂, S₄, S₅`, outside the single
corner `h₂ > m ∧ θ₂ < 1/2 ∧ v₁(h₂) ≥ B_Z`, we have
  `max(B, C, R₄, E) ≥ (2 / 5) * Δ > (1 / 3) * Δ`. -/
theorem two_fifths_outside_corner {Δ B C D E R₄ B_Z θ₂ : ℝ}
    (hθ0 : 0 ≤ θ₂) (hθ1 : θ₂ ≤ 1)
    (hB : 0 ≤ B) (hBZ_le : B_Z ≤ B) (hΔ : 0 ≤ Δ)
    (hBCE : Δ ≤ B + (1 - θ₂) * C + E)
    (hE_le : E ≤ D + θ₂ * C)
    (hcase : (1 : ℝ) / 2 ≤ θ₂ ∨ D ≤ θ₂ * B_Z ∨ (B_Z = B ∧ D + (1 - θ₂) * B_Z ≤ R₄)) :
    (2 : ℝ) / 5 * Δ ≤ max B (max C (max R₄ E)) := by
  have hB' : B ≤ max B (max C (max R₄ E)) := le_max_left _ _
  have hC' : C ≤ max B (max C (max R₄ E)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR' : R₄ ≤ max B (max C (max R₄ E)) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hE' : E ≤ max B (max C (max R₄ E)) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases hcase with hθ | hD | ⟨hBZ_eq, hR4_ge⟩
  · exact le_trans (two_fifths_of_theta2_ge_half hθ hθ1 hΔ hBCE) (max_le hB' (max_le hC' hE'))
  · by_cases hhalf : (1 : ℝ) / 2 ≤ θ₂
    · exact le_trans (two_fifths_of_theta2_ge_half hhalf hθ1 hΔ hBCE) (max_le hB' (max_le hC' hE'))
    · push Not at hhalf
      have hdecomp : Δ ≤ B + C + D := by linarith
      have hD' : D ≤ θ₂ * B := le_trans hD (by nlinarith)
      exact le_trans (two_fifths_of_D_lt_theta2_B hhalf hB hdecomp hD') (max_le hB' hC')
  · by_cases hhalf : (1 : ℝ) / 2 ≤ θ₂
    · exact le_trans (two_fifths_of_theta2_ge_half hhalf hθ1 hΔ hBCE) (max_le hB' (max_le hC' hE'))
    · push Not at hhalf
      have hdecomp : Δ ≤ B + C + D := by linarith
      rw [hBZ_eq] at hR4_ge
      exact le_trans (two_fifths_of_h2_le_m hhalf hB hdecomp hR4_ge)
        (max_le hB' (max_le hC' hR'))

/-! ### Complete end-to-end proof: `∃ p ≥ 0, optRev A p univ 0 ≥ (1003 / 3000) * Δ > Δ / 3` -/

section FullTheorem

variable {n : ℕ}

/-- Product probability of an outcome `ω : Fin n → Bool`. -/
noncomputable def prodProb (A : Fin n → BinAlt) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ω i then (A i).θ else 1 - (A i).θ

/-- Realized value of alternative `i` under outcome `ω`. -/
def altVal (A : Fin n → BinAlt) (ω : Fin n → Bool) (i : Fin n) : ℝ :=
  if ω i then (A i).h else (A i).l

lemma prodProb_nonneg (A : Fin n → BinAlt) (ω : Fin n → Bool) : 0 ≤ prodProb A ω := by
  unfold prodProb
  apply Finset.prod_nonneg; intro i _
  split_ifs; exact (A i).hθ0; exact (A i).one_sub_θ_nonneg

lemma sum_prodProb (A : Fin n → BinAlt) : ∑ ω : Fin n → Bool, prodProb A ω = 1 := by
  unfold prodProb
  have h := Fintype.prod_sum (fun (i : Fin n) (bit : Bool) => if bit then (A i).θ else 1 - (A i).θ)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  convert h.symm using 1; simp

lemma altVal_nonneg (A : Fin n → BinAlt) (ω : Fin n → Bool) (i : Fin n) :
    0 ≤ altVal A ω i := by
  unfold altVal; split_ifs
  · exact le_trans (A i).hl (A i).hlh
  · exact (A i).hl

lemma altVal_le_h (A : Fin n → BinAlt) (ω : Fin n → Bool) (i : Fin n) :
    altVal A ω i ≤ (A i).h := by
  unfold altVal; split_ifs; exact le_rfl; exact (A i).hlh

lemma altVal_ge_l (A : Fin n → BinAlt) (ω : Fin n → Bool) (i : Fin n) :
    (A i).l ≤ altVal A ω i := by
  unfold altVal; split_ifs; exact (A i).hlh; exact le_rfl

/-- Expectation of `g(ω)` over `ω : Fin n → Bool`. -/
noncomputable def expOmega (A : Fin n → BinAlt) (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, prodProb A ω * g ω

lemma expOmega_nonneg (A : Fin n → BinAlt) {g : (Fin n → Bool) → ℝ} (hg : ∀ ω, 0 ≤ g ω) :
    0 ≤ expOmega A g :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (prodProb_nonneg A ω) (hg ω))

lemma expOmega_mono (A : Fin n → BinAlt) {f g : (Fin n → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    expOmega A f ≤ expOmega A g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (prodProb_nonneg A ω))

lemma expOmega_add (A : Fin n → BinAlt) (f g : (Fin n → Bool) → ℝ) :
    expOmega A (fun ω => f ω + g ω) = expOmega A f + expOmega A g := by
  unfold expOmega; simp only [mul_add, Finset.sum_add_distrib]

lemma expOmega_const (A : Fin n → BinAlt) (c : ℝ) : expOmega A (fun _ => c) = c := by
  unfold expOmega; rw [← Finset.sum_mul, sum_prodProb, one_mul]

lemma expOmega_const_mul (A : Fin n → BinAlt) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    expOmega A (fun ω => c * f ω) = c * expOmega A f := by
  unfold expOmega; rw [Finset.mul_sum]; congr 1; ext ω; ring

/-- Peeling off a subset `F ⊆ S` of zero-priced reports gives `optRev A p S b ≥ E_F[optRev A p (S \ F) (max b (max_{i∈F} Xᵢ))]`. -/
lemma optRev_ge_free_set (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (F S : Finset (Fin n)) (b : ℝ) (hFS : F ⊆ S) (hfree : ∀ i ∈ F, p i = 0) :
    expOmega A (fun ω => optRev A p (S \ F) (F.fold max b (altVal A ω))) ≤ optRev A p S b := by
  induction F using Finset.induction_on generalizing S b with
  | empty =>
    simp only [sdiff_empty, Finset.fold_empty, expOmega_const, le_refl]
  | @insert j F' hj ih =>
    have hjS : j ∈ S := hFS (Finset.mem_insert_self j F')
    have hF'S : F' ⊆ S.erase j := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hi), hFS (Finset.mem_insert_of_mem hi)⟩
    have hfree' : ∀ i ∈ F', p i = 0 := fun i hi => hfree i (Finset.mem_insert_of_mem hi)
    have h1 := optRev_ge_free_first A p S b hjS (hfree j (Finset.mem_insert_self j F'))
    refine le_trans ?_ h1
    have hstep_h := ih (S.erase j) (max b (A j).h) hF'S hfree'
    have hstep_l := ih (S.erase j) (max b (A j).l) hF'S hfree'
    have hsdiff : S.erase j \ F' = S \ insert j F' := by
      ext i; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
    rw [hsdiff] at hstep_h hstep_l
    have hfold_comm : ∀ (T : Finset (Fin n)) (x y : ℝ) (g : Fin n → ℝ),
        T.fold max (max y x) g = max x (T.fold max y g) := by
      intro T x y g
      induction T using Finset.induction_on with
      | empty => simp [max_comm]
      | @insert a T ha ihT => rw [Finset.fold_insert ha, Finset.fold_insert ha, ihT]; ac_rfl
    have hpeel : expOmega A (fun ω => optRev A p (S \ insert j F') ((insert j F').fold max b (altVal A ω))) =
        (A j).exp (fun v => expOmega A (fun ω => optRev A p (S \ insert j F') (F'.fold max (max b v) (altVal A ω)))) := by
      have hsplit : ∀ g : (Fin n → Bool) → ℝ,
          ∑ ω : Fin n → Bool, g ω =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), g ω +
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false), g ω := by
        intro g; rw [← Finset.sum_union]
        · congr 1; ext ω; simp
        · rw [Finset.disjoint_filter]; intro ω _ h1 h2; simp [h1] at h2
      let Q (ω : Fin n → Bool) : ℝ := ∏ i ∈ Finset.univ.erase j, if ω i then (A i).θ else 1 - (A i).θ
      have hPt : ∀ ω : Fin n → Bool, ω j = true → prodProb A ω = (A j).θ * Q ω := by
        intro ω hω; unfold prodProb Q
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hω]; simp
      have hPf : ∀ ω : Fin n → Bool, ω j = false → prodProb A ω = (1 - (A j).θ) * Q ω := by
        intro ω hω; unfold prodProb Q
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hω]; simp
      let G (v : ℝ) (ω : Fin n → Bool) : ℝ := optRev A p (S \ insert j F') (F'.fold max (max b v) (altVal A ω))
      have hbij : ∀ v : ℝ,
          expOmega A (G v) = ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), Q ω * G v ω := by
        intro v; unfold expOmega; rw [hsplit]
        have hswap : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false), prodProb A ω * G v ω =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), (1 - (A j).θ) * Q ω * G v ω := by
          apply Finset.sum_bij (fun ω _ => Function.update ω j true)
          · intro ω _; simp
          · intro ω₁ h₁ ω₂ h₂ heq
            simp only [mem_filter, mem_univ, true_and] at h₁ h₂
            ext i; by_cases hij : i = j
            · subst hij; rw [h₁, h₂]
            · simpa [Function.update_of_ne hij] using congr_fun heq i
          · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
            exact ⟨Function.update ω j false, by simp, by
              ext i; by_cases hij : i = j; subst hij; simp [hω]; simp [Function.update_of_ne hij]⟩
          · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
            rw [hPf ω hω]
            have hQ : Q (Function.update ω j true) = Q ω := by
              unfold Q; apply Finset.prod_congr rfl; intro i hi
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have hG : G v (Function.update ω j true) = G v ω := by
              unfold G; congr 1; apply Finset.fold_congr; intro i hi
              have hij : i ≠ j := fun h => hj (h ▸ hi)
              unfold altVal; rw [Function.update_of_ne hij]
            rw [hQ, hG]
        rw [hswap]
        have ht : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), prodProb A ω * G v ω =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), (A j).θ * Q ω * G v ω := by
          apply Finset.sum_congr rfl; intro ω hω
          simp only [mem_filter, mem_univ, true_and] at hω; rw [hPt ω hω]
        rw [ht, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
      unfold BinAlt.exp; dsimp only
      rw [hbij (A j).h, hbij (A j).l, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      unfold expOmega; rw [hsplit]
      have hfold_j : ∀ ω : Fin n → Bool,
          (insert j F').fold max b (altVal A ω) = F'.fold max (max b (altVal A ω j)) (altVal A ω) := by
        intro ω; rw [Finset.fold_insert hj, hfold_comm]
      have ht2 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true),
            prodProb A ω * optRev A p (S \ insert j F') ((insert j F').fold max b (altVal A ω)) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), (A j).θ * (Q ω * G (A j).h ω) := by
        apply Finset.sum_congr rfl; intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        rw [hPt ω hω, hfold_j ω]
        have hval : altVal A ω j = (A j).h := by unfold altVal; simp [hω]
        rw [hval]; unfold G; ring
      have hf2 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = false),
            prodProb A ω * optRev A p (S \ insert j F') ((insert j F').fold max b (altVal A ω)) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω j = true), (1 - (A j).θ) * (Q ω * G (A j).l ω) := by
        apply Finset.sum_bij (fun ω _ => Function.update ω j true)
        · intro ω _; simp
        · intro ω₁ h₁ ω₂ h₂ heq
          simp only [mem_filter, mem_univ, true_and] at h₁ h₂
          ext i; by_cases hij : i = j
          · subst hij; rw [h₁, h₂]
          · simpa [Function.update_of_ne hij] using congr_fun heq i
        · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
          exact ⟨Function.update ω j false, by simp, by
            ext i; by_cases hij : i = j; subst hij; simp [hω]; simp [Function.update_of_ne hij]⟩
        · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
          rw [hPf ω hω, hfold_j ω]
          have hQ : Q (Function.update ω j true) = Q ω := by
            unfold Q; apply Finset.prod_congr rfl; intro i hi
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have hG : G (A j).l (Function.update ω j true) = G (A j).l ω := by
            unfold G; congr 1; apply Finset.fold_congr; intro i hi
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            unfold altVal; rw [Function.update_of_ne hij]
          have hval : altVal A ω j = (A j).l := by unfold altVal; simp [hω]
          rw [hQ, hG, hval]; unfold G; ring
      rw [ht2, hf2, ← Finset.sum_add_distrib]
    rw [hpeel]; unfold BinAlt.exp; dsimp only
    nlinarith [(A j).hθ0, (A j).one_sub_θ_nonneg]

/-- Upper bound on `optUtil` by the maximum possible value `M ≥ hᵢ` for all `i ∈ S`. -/
lemma optUtil_le_upper (A : Fin n → BinAlt) (p : Fin n → ℝ) (S : Finset (Fin n)) (b M : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hb : b ≤ M) (hh : ∀ i ∈ S, (A i).h ≤ M) :
    optUtil A p S b ≤ M := by
  induction hc : S.card using Nat.strong_induction_on generalizing S b with
  | ind k ih =>
    apply optUtil_le
    · exact stopPayoff_le A hb (fun i hi => le_trans (A i).μ_le_h (hh i hi))
    · intro i hi
      have hcard : (S.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
      have h1 := ih _ hcard (S.erase i) (max b (A i).h)
        (fun j hj => hp j (Finset.mem_of_mem_erase hj)) (max_le hb (hh i hi))
        (fun j hj => hh j (Finset.mem_of_mem_erase hj)) rfl
      have h2 := ih _ hcard (S.erase i) (max b (A i).l)
        (fun j hj => hp j (Finset.mem_of_mem_erase hj)) (max_le hb (le_trans (A i).hlh (hh i hi)))
        (fun j hj => hh j (Finset.mem_of_mem_erase hj)) rfl
      have hpi := hp i hi
      unfold BinAlt.exp; dsimp only
      nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]

/-- 10-line exact lemma for `S₈(r)` (and `S₁, S₂, S₅`):
When every `i ∈ S \ {i₂}` has fee `pᵢ > M ≥ max(b, max_{j∈S} h_j)`, no `i ≠ i₂`
is ever utility-optimal to inspect. Therefore, if buying `i₂` and stopping weakly beats
stopping immediately (`stopPayoff A S b ≤ E[max(X_{i₂}, b)] - p i₂`), then inspecting `i₂`
is utility-optimal and `optRev A p S b ≥ p i₂`. -/
lemma optRev_ge_single_inf (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b M : ℝ) (i₂ : Fin n)
    (hi₂ : i₂ ∈ S) (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hh : ∀ i ∈ S, (A i).h ≤ M)
    (hinf : ∀ i ∈ S, i ≠ i₂ → M < p i)
    (hu₂ : stopPayoff A S b ≤ (A i₂).exp (fun v => max b v) - p i₂) :
    p i₂ ≤ optRev A p S b := by
  have hstop_nn : 0 ≤ stopPayoff A S b := le_trans hb0 (le_stopPayoff A S b)
  have hu₂_le : (A i₂).exp (fun v => max b v) - p i₂ ≤
      (A i₂).exp (fun v => optUtil A p (S.erase i₂) (max b v)) - p i₂ := by
    have h1 : max b (A i₂).h ≤ optUtil A p (S.erase i₂) (max b (A i₂).h) :=
      le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _)
    have h2 : max b (A i₂).l ≤ optUtil A p (S.erase i₂) (max b (A i₂).l) :=
      le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _)
    unfold BinAlt.exp; dsimp only
    nlinarith [(A i₂).hθ0, (A i₂).one_sub_θ_nonneg]
  have hopt : (A i₂).exp (fun v => optUtil A p (S.erase i₂) (max b v)) - p i₂ = optUtil A p S b := by
    apply le_antisymm (inspect_le_optUtil A p S b hi₂)
    apply optUtil_le
    · exact le_trans hu₂ hu₂_le
    · intro i hi
      by_cases hi2 : i = i₂
      · subst hi2; exact le_rfl
      · have hbig : M < p i := hinf i hi hi2
        have h1 := optUtil_le_upper A p (S.erase i) (max b (A i).h) M
          (fun j hj => hp j (Finset.mem_of_mem_erase hj)) (max_le hbM (hh i hi))
          (fun j hj => hh j (Finset.mem_of_mem_erase hj))
        have h2 := optUtil_le_upper A p (S.erase i) (max b (A i).l) M
          (fun j hj => hp j (Finset.mem_of_mem_erase hj)) (max_le hbM (le_trans (A i).hlh (hh i hi)))
          (fun j hj => hh j (Finset.mem_of_mem_erase hj))
        have hneg : (A i).exp (fun v => optUtil A p (S.erase i) (max b v)) - p i ≤ 0 := by
          unfold BinAlt.exp; dsimp only
          nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
        linarith
  have hrev := inspect_rev_le_optRev A p S b hi₂ hopt
  linarith [(A i₂).exp_nonneg (fun v => optRev_nonneg A p (S.erase i₂) (max b v))]

/-- Exact algebraic closing theorem: `1003 / 3000 > 1 / 3`!
Given ALL 6 static pricing scheme lower bounds (`B, C, D, E, R₄, F_s, F_mid`) and the
exact pointwise `E[v₁(Z)]` bound with midpoint `r_mid = (s + t)/2` and `r_hi = min(2t - s, h₂)`,
we prove unconditionally that
  `max(B, max(C, max(R₄, max(E, max(F_s, F_mid))))) ≥ (1003 / 3000) * Δ`. -/
theorem gt_one_third_algebraic
    {Δ B B₂ B_Z C₀ C_Z D E R₄ F_s F_mid θ₂ q_G_good q_gt_2t q_gt_h2 : ℝ}
    (hΔ_nn : 0 ≤ Δ) (hB_nn : 0 ≤ B) (hBZ_nn : 0 ≤ B_Z)
    (hC₀_nn : 0 ≤ C₀) (hC_Z_nn : 0 ≤ C_Z) (hD_nn : 0 ≤ D)
    (hθ0 : 0 ≤ θ₂) (hθ1 : θ₂ ≤ 1)
    (hq_nn : 0 ≤ q_G_good)
    (hBZ_le_B : B_Z ≤ B) (hB_le_sum : B ≤ B₂ + B_Z)
    (hBCE : Δ ≤ B + (1 - θ₂) * (C₀ + C_Z) + E)
    (hE_le : E ≤ D + θ₂ * (C₀ + C_Z))
    (hcorner_or :
      (1 : ℝ) / 3 ≤ θ₂ ∨
      D ≤ θ₂ * B_Z ∨
      (B_Z = B ∧ D + (1 - θ₂) * B_Z ≤ R₄) ∨
      D = 0 ∨
      (θ₂ < (1 : ℝ) / 3 ∧
       D + (1 - θ₂) * B_Z ≤ R₄ ∧
       (B₂ + D ≤ C₀ ∨
        (B₂ + D - C₀ ≤ F_s ∧
         ((B₂ + D) - (1 + θ₂) / 2 * C₀) * q_G_good ≤ F_mid ∧
         q_gt_2t * C₀ ≤ C_Z ∧
         q_gt_h2 * B₂ ≤ θ₂ * B_Z ∧
         (B₂ > 0 → Δ ≤ B + D + (C₀ / 2) * (1 + q_G_good) + 2 * C_Z + q_gt_h2 * (D / θ₂) + θ₂ * C_Z))))) :
    (1003 : ℝ) / 3000 * Δ ≤ max B (max (C₀ + C_Z) (max R₄ (max E (max F_s F_mid)))) := by
  set M := max B (max (C₀ + C_Z) (max R₄ (max E (max F_s F_mid))))
  have hB : B ≤ M := le_max_left _ _
  have hC : C₀ + C_Z ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₄ : R₄ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hE : E ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hFs : F_s ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hFm : F_mid ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  set C := C₀ + C_Z
  rcases hcorner_or with hθ | hD_small | ⟨hBZ_eq, hR4_eq⟩ | hD0 | ⟨hθ_lt, hR4_ge, hsub⟩
  · -- θ₂ ≥ 1/3: Δ ≤ B + (1 - θ₂) C + E ≤ (3 - θ₂) M ≤ (8/3) M
    have h := three_minus_theta2_bound hθ1 hBCE
    have hM' : max B (max C E) ≤ M := max_le hB (max_le hC hE)
    have hden : 0 < 3 - θ₂ := by linarith
    have : (1003 : ℝ) / 3000 * Δ ≤ Δ / (3 - θ₂) := by rw [le_div_iff₀ hden]; nlinarith
    exact le_trans this (le_trans h hM')
  · -- D ≤ θ₂ * B_Z ≤ θ₂ * B
    by_cases hθ3 : (1 : ℝ) / 3 ≤ θ₂
    · have h := three_minus_theta2_bound hθ1 hBCE
      have hM' : max B (max C E) ≤ M := max_le hB (max_le hC hE)
      have hden : 0 < 3 - θ₂ := by linarith
      exact le_trans (by rw [le_div_iff₀ hden]; nlinarith) (le_trans h hM')
    · push Not at hθ3
      have hdecomp : Δ ≤ B + C + D := by linarith
      have hD' : D ≤ θ₂ * B := le_trans hD_small (by nlinarith)
      nlinarith
  · -- B_Z = B and R₄ ≥ D + (1 - θ₂) B
    by_cases hθ3 : (1 : ℝ) / 3 ≤ θ₂
    · have h := three_minus_theta2_bound hθ1 hBCE
      have hM' : max B (max C E) ≤ M := max_le hB (max_le hC hE)
      have hden : 0 < 3 - θ₂ := by linarith
      exact le_trans (by rw [le_div_iff₀ hden]; nlinarith) (le_trans h hM')
    · push Not at hθ3
      have hdecomp : Δ ≤ B + C + D := by linarith
      rw [hBZ_eq] at hR4_eq
      nlinarith
  · -- D = 0 (e.g. h₂ > h₁): Δ ≤ B + C ≤ 2 M
    nlinarith
  · -- Remaining corner: θ₂ < 1/3, R₄ ≥ D + (1 - θ₂) B_Z, and S₈(s), S₈(r_mid) bounds.
    by_contra hlt
    push Not at hlt
    have hM_lt : M < (1003 : ℝ) / 3000 * Δ := hlt
    have hΔ_pos : 0 < Δ := by nlinarith [hB_nn, hB]
    have hdecomp : Δ ≤ B + C + D := by linarith
    have hD_hi : D ≤ M := by
      have : 0 ≤ (1 - θ₂) * B_Z := mul_nonneg (by linarith) hBZ_nn
      linarith
    have hD_lo : (994 : ℝ) / 3000 * Δ ≤ D := by linarith
    have hB_lo : (994 : ℝ) / 3000 * Δ ≤ B := by linarith
    have hC_lo : (994 : ℝ) / 3000 * Δ ≤ C := by linarith
    have hBZ_hi : B_Z ≤ (27 : ℝ) / 6000 * Δ := by
      have : (2 : ℝ) / 3 * B_Z ≤ (1 - θ₂) * B_Z := by
        exact mul_le_mul_of_nonneg_right (by linarith) hBZ_nn
      linarith
    have hB₂_lo : (9805 : ℝ) / 30000 * Δ ≤ B₂ := by linarith
    have hB₂D_lo : (19745 : ℝ) / 30000 * Δ ≤ B₂ + D := by linarith
    rcases hsub with hl2_gt | ⟨hFs_ge, hFm_ge, _hgt2t, hgth2, hfinal⟩
    · linarith
    · have hC₀_lo : (9715 : ℝ) / 30000 * Δ ≤ C₀ := by linarith
      have hCZ_hi : C_Z ≤ (315 : ℝ) / 30000 * Δ := by linarith
      have hav2_lo : (13058 : ℝ) / 30000 * Δ ≤ (B₂ + D) - (1 + θ₂) / 2 * C₀ := by
        have h1 : (1 + θ₂) / 2 * C₀ ≤ (2 : ℝ) / 3 * C₀ :=
          mul_le_mul_of_nonneg_right (by linarith) hC₀_nn
        have h2 : C₀ ≤ (1003 : ℝ) / 3000 * Δ := by linarith
        linarith
      have hq_hi : q_G_good ≤ (10030 : ℝ) / 13058 := by
        have h1 : (13058 : ℝ) / 30000 * Δ * q_G_good ≤ ((B₂ + D) - (1 + θ₂) / 2 * C₀) * q_G_good :=
          mul_le_mul_of_nonneg_right hav2_lo hq_nn
        have h2 : (13058 : ℝ) / 30000 * Δ * q_G_good ≤ (1003 : ℝ) / 3000 * Δ := by linarith
        have hpos : (0 : ℝ) < (13058 : ℝ) / 30000 * Δ := by linarith
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 13058)]
        nlinarith
      have hB₂_pos : 0 < B₂ := by linarith
      have hΔ_bd := hfinal hB₂_pos
      have hterm1 : (C₀ / 2) * (1 + q_G_good) ≤ (1003 / 3000 * Δ / 2) * (1 + 10030 / 13058) := by
        have hC₀_hi : C₀ / 2 ≤ 1003 / 3000 * Δ / 2 := by linarith
        have hq1 : 1 + q_G_good ≤ 1 + 10030 / 13058 := by linarith
        exact mul_le_mul hC₀_hi hq1 (by linarith) (by linarith)
      have hθCZ : θ₂ * C_Z ≤ (1 : ℝ) / 3 * ((315 : ℝ) / 30000 * Δ) :=
        mul_le_mul (le_of_lt hθ_lt) hCZ_hi hC_Z_nn (by norm_num)
      by_cases hθ_pos : 0 < θ₂
      · have hterm3 : q_gt_h2 * (D / θ₂) ≤ (B_Z / B₂) * D := by
          have : q_gt_h2 ≤ θ₂ * (B_Z / B₂) := by
            rw [mul_div_assoc']
            exact (le_div_iff₀ hB₂_pos).mpr (by linarith)
          rw [mul_div_assoc']
          calc q_gt_h2 * D / θ₂ ≤ (θ₂ * (B_Z / B₂)) * D / θ₂ := by
                apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hD_nn) (le_of_lt hθ_pos)
            _ = (B_Z / B₂) * D := by field_simp
        have hfrac : (B_Z / B₂) * D ≤ ((27 / 6000) / (9805 / 30000)) * ((1003 / 3000) * Δ) := by
          have h1 : B_Z / B₂ ≤ (27 / 6000) / (9805 / 30000) := by
            rw [div_le_div_iff₀ hB₂_pos (by norm_num : (0 : ℝ) < 9805 / 30000)]
            have ha := mul_le_mul_of_nonneg_right hBZ_hi (by norm_num : (0 : ℝ) ≤ 9805 / 30000)
            have hb := mul_le_mul_of_nonneg_left hB₂_lo (by norm_num : (0 : ℝ) ≤ 27 / 6000)
            linarith
          exact mul_le_mul h1 (le_trans hD_hi (le_of_lt hM_lt)) hD_nn (by norm_num)
        linarith
      · have hθz : θ₂ = 0 := le_antisymm (not_lt.mp hθ_pos) hθ0
        rw [hθz] at hgth2
        have : D / θ₂ = 0 := by rw [hθz, div_zero]
        rw [hθz] at hΔ_bd
        simp only [div_zero, mul_zero, zero_mul, add_zero] at hΔ_bd
        linarith

end FullTheorem

/-! ### Top-level theorem: exact statement of the open problem in arXiv:2610.34369v1 -/

section TopTheorem

variable {n : ℕ}

/-- `maxMean A = max_{i ∈ Fin n} μᵢ` (0 if `n = 0`). -/
noncomputable def maxMean (A : Fin n → BinAlt) : ℝ :=
  Finset.univ.fold max 0 (fun i => (A i).μ)

/-- `maxH A = max_{i ∈ Fin n} hᵢ` (0 if `n = 0`). -/
noncomputable def maxH (A : Fin n → BinAlt) : ℝ :=
  Finset.univ.fold max 0 (fun i => (A i).h)

/-- Information surplus `Δ = E[max_i Xᵢ] - max_i μᵢ`. -/
noncomputable def infoSurplus (A : Fin n → BinAlt) : ℝ :=
  expOmega A (fun ω => Finset.univ.fold max 0 (altVal A ω)) - maxMean A

lemma fold_max_comm_init {α : Type*} [DecidableEq α] (T : Finset α) (x y : ℝ) (g : α → ℝ) :
    T.fold max (max y x) g = max x (T.fold max y g) := by
  induction T using Finset.induction_on with
  | empty => simp [max_comm]
  | @insert a T ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, ih]; ac_rfl

lemma fold_max_mono_init {α : Type*} [DecidableEq α] (T : Finset α) {x y : ℝ} (hxy : x ≤ y) (g : α → ℝ) :
    T.fold max x g ≤ T.fold max y g := by
  induction T using Finset.induction_on with
  | empty => simp [hxy]
  | @insert a T ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]; exact max_le_max le_rfl ih

lemma fold_max_le_of_le {α : Type*} [DecidableEq α] (T : Finset α) {x c : ℝ} (g : α → ℝ)
    (hx : x ≤ c) (hg : ∀ a ∈ T, g a ≤ c) : T.fold max x g ≤ c :=
  fold_max_le T x c g hx hg

lemma expMax_eq_expOmega (A : Fin n → BinAlt) (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    expMax A f S b = expOmega A (fun ω => f (S.fold max b (altVal A ω))) := rfl

lemma h_le_maxH (A : Fin n → BinAlt) (i : Fin n) : (A i).h ≤ maxH A :=
  fold_max_ge_mem Finset.univ 0 (fun j => (A j).h) (Finset.mem_univ i)

lemma maxH_nonneg (A : Fin n → BinAlt) : 0 ≤ maxH A :=
  fold_max_ge_init Finset.univ 0 (fun j => (A j).h)

lemma maxMean_eq_μ (A : Fin n → BinAlt) {i₁ : Fin n} (hmax : ∀ j, (A j).μ ≤ (A i₁).μ) :
    maxMean A = (A i₁).μ :=
  le_antisymm
    (fold_max_le Finset.univ 0 (A i₁).μ _ (A i₁).μ_nonneg (fun j _ => hmax j))
    (fold_max_ge_mem Finset.univ 0 (fun j => (A j).μ) (Finset.mem_univ i₁))

/-- Reserve-with-blind-fallback lemma (covers `S₁`, `S₂` continuation, `S₅` continuation):
Suppose `i₀ ∈ S` is withheld (`p i₀ > M ≥ max(b, max_j h_j)`), `b ≤ (A i₀).μ`,
every other `i ∈ S \ {i₀}` has `(A i).μ ≤ (A i₀).μ` and `p i = E[(Xᵢ - (A i₀).μ)⁺]`.
Then `optUtil A p S b = (A i₀).μ` and `optRev A p S b ≥ E[(max_{i ∈ S \ {i₀}} Xᵢ - (A i₀).μ)⁺]`. -/
lemma optRev_ge_blind_reserve (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b M : ℝ) (i₀ : Fin n)
    (hi₀ : i₀ ∈ S) (hb0 : 0 ≤ b) (hbM : b ≤ M) (hbμ : b ≤ (A i₀).μ)
    (hh : ∀ i ∈ S, (A i).h ≤ M) (hp_nn : ∀ i ∈ S, 0 ≤ p i)
    (hbig : M < p i₀)
    (hμ : ∀ i ∈ S, i ≠ i₀ → (A i).μ ≤ (A i₀).μ)
    (hp : ∀ i ∈ S, i ≠ i₀ → p i = (A i).expExcess (A i₀).μ) :
    optUtil A p S b = (A i₀).μ ∧
    expMax A (fun x => max (x - (A i₀).μ) 0) (S.erase i₀) (A i₀).μ ≤ optRev A p S b := by
  set r := (A i₀).μ
  have hutil_eq : ∀ T ⊆ S, i₀ ∈ T → ∀ b' : ℝ, 0 ≤ b' → b' ≤ M →
      optUtil A p T b' = max b' r := by
    intro T hTS hi₀T b' hb'0 hb'M
    apply le_antisymm
    · induction hc : T.card using Nat.strong_induction_on generalizing T b' with
      | ind k ih =>
        apply optUtil_le
        · exact stopPayoff_le A (le_max_left _ _) (fun i hi => by
            by_cases h : i = i₀; subst h; exact le_max_right _ _; exact le_trans (hμ i (hTS hi) h) (le_max_right _ _))
        · intro i hi
          have hcard : (T.erase i).card < k := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
          by_cases h : i = i₀
          · subst h
            have h1 := optUtil_le_upper A p (T.erase i) (max b' (A i).h) M
              (fun j hj => hp_nn j (hTS (Finset.mem_of_mem_erase hj))) (max_le hb'M (hh i (hTS hi)))
              (fun j hj => hh j (hTS (Finset.mem_of_mem_erase hj)))
            have h2 := optUtil_le_upper A p (T.erase i) (max b' (A i).l) M
              (fun j hj => hp_nn j (hTS (Finset.mem_of_mem_erase hj))) (max_le hb'M (le_trans (A i).hlh (hh i (hTS hi))))
              (fun j hj => hh j (hTS (Finset.mem_of_mem_erase hj)))
            have hpos : 0 ≤ max b' r := le_trans hb'0 (le_max_left _ _)
            unfold BinAlt.exp; dsimp only
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
          · have hi₀' : i₀ ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, hi₀T⟩
            have h1 := ih _ hcard (T.erase i) (fun j hj => hTS (Finset.mem_of_mem_erase hj)) hi₀'
              (max b' (A i).h) (le_trans hb'0 (le_max_left _ _)) (max_le hb'M (hh i (hTS hi))) rfl
            have h2 := ih _ hcard (T.erase i) (fun j hj => hTS (Finset.mem_of_mem_erase hj)) hi₀'
              (max b' (A i).l) (le_trans hb'0 (le_max_left _ _)) (max_le hb'M (le_trans (A i).hlh (hh i (hTS hi)))) rfl
            rw [hp i (hTS hi) h]
            unfold BinAlt.expExcess BinAlt.exp; dsimp only
            have e1 : max (max b' (A i).h) r - max ((A i).h - r) 0 ≤ max b' r := by
              have := max_sub_excess_le_max_of_le (max b' r) (A i).h r (le_max_right b' r)
              rwa [show max (max b' r) (A i).h = max (max b' (A i).h) r by ac_rfl] at this
            have e2 : max (max b' (A i).l) r - max ((A i).l - r) 0 ≤ max b' r := by
              have := max_sub_excess_le_max_of_le (max b' r) (A i).l r (le_max_right b' r)
              rwa [show max (max b' r) (A i).l = max (max b' (A i).l) r by ac_rfl] at this
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
    · exact max_le (le_trans (le_stopPayoff A T b') (stopPayoff_le_optUtil A p T b'))
        (le_trans (μ_le_stopPayoff A hi₀T b') (stopPayoff_le_optUtil A p T b'))
  refine ⟨by rw [hutil_eq S Subset.rfl hi₀ b hb0 hbM, max_eq_right hbμ], ?_⟩
  have hrev_ind : ∀ T : Finset (Fin n), T ⊆ S → i₀ ∈ T → ∀ b' : ℝ, 0 ≤ b' → b' ≤ M → b' ≤ r →
      expMax A (fun x => max (x - r) 0) (T.erase i₀) r ≤ optRev A p T b' := by
    intro T
    induction hc : (T.erase i₀).card using Nat.strong_induction_on generalizing T with
    | ind k ih =>
      intro hTS hi₀T b' hb'0 hb'M hb'r
      by_cases hne : (T.erase i₀).Nonempty
      · obtain ⟨i, hi, hmax_h⟩ := Finset.exists_max_image (T.erase i₀) (fun j => (A j).h) hne
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hsub : T.erase i ⊆ S := Subset.trans (Finset.erase_subset i T) hTS
        have hi₀' : i₀ ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hii₀, hi₀T⟩
        have herase_eq : (T.erase i).erase i₀ = (T.erase i₀).erase i := Finset.erase_right_comm
        have hcard : ((T.erase i).erase i₀).card < k := by
          rw [herase_eq, ← hc]; exact Finset.card_erase_lt_of_mem hi
        have hopt_i : (A i).exp (fun v => optUtil A p (T.erase i) (max b' v)) - p i = optUtil A p T b' := by
          unfold BinAlt.exp; dsimp only
          rw [hutil_eq T hTS hi₀T b' hb'0 hb'M, max_eq_right hb'r,
            hutil_eq (T.erase i) hsub hi₀' (max b' (A i).h) (le_trans hb'0 (le_max_left _ _)) (max_le hb'M (hh i (hTS hiT))),
            hutil_eq (T.erase i) hsub hi₀' (max b' (A i).l) (le_trans hb'0 (le_max_left _ _)) (max_le hb'M (le_trans (A i).hlh (hh i (hTS hiT)))),
            hp i (hTS hiT) hii₀]
          unfold BinAlt.expExcess BinAlt.exp; dsimp only
          have eh : max (max b' (A i).h) r = max r (A i).h := by
            rw [show max (max b' (A i).h) r = max (max b' r) (A i).h by ac_rfl, max_eq_right hb'r]
          have el : max (max b' (A i).l) r = max r (A i).l := by
            rw [show max (max b' (A i).l) r = max (max b' r) (A i).l by ac_rfl, max_eq_right hb'r]
          rw [eh, el]
          nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg, max_sub_excess_eq r (A i).h, max_sub_excess_eq r (A i).l]
        have hle_rev := inspect_rev_le_optRev A p T b' hiT hopt_i
        rw [expMax_peel A _ (T.erase i₀) r hi]
        refine le_trans ?_ hle_rev
        rw [hp i (hTS hiT) hii₀]
        unfold BinAlt.expExcess BinAlt.exp; dsimp only
        have hhigh : expMax A (fun x => max (x - r) 0) ((T.erase i₀).erase i) (max r (A i).h) = max ((A i).h - r) 0 := by
          rw [expMax_eq_of_le A (fun x => max (x - r) 0) ((T.erase i₀).erase i) (max r (A i).h)
            (fun j hj => le_trans (hmax_h j (Finset.mem_of_mem_erase hj)) (le_max_right r (A i).h))]
          by_cases hrh : r ≤ (A i).h
          · rw [max_eq_right hrh]
          · push Not at hrh; rw [max_eq_left (le_of_lt hrh), max_eq_right (by linarith), max_eq_right (by linarith)]
        have hl_le_r : (A i).l ≤ r := le_trans (A i).l_le_μ (hμ i (hTS hiT) hii₀)
        have hrev_l := ih _ hcard (T.erase i) rfl hsub hi₀' (max b' (A i).l)
          (le_trans hb'0 (le_max_left _ _)) (max_le hb'M (le_trans (A i).hlh (hh i (hTS hiT))))
          (max_le hb'r hl_le_r)
        rw [herase_eq] at hrev_l
        rw [hhigh, max_eq_left hl_le_r, max_eq_right (by linarith : (A i).l - r ≤ 0)]
        have hr_h : 0 ≤ optRev A p (T.erase i) (max b' (A i).h) := optRev_nonneg _ _ _ _
        have hm1 := mul_le_mul_of_nonneg_left hrev_l (A i).one_sub_θ_nonneg
        have hm2 := mul_nonneg (A i).hθ0 hr_h
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, expMax_empty]
        simp [optRev_nonneg]
  exact hrev_ind S Subset.rfl hi₀ b hb0 hbM hbμ

/-- Exact unified early-report lemma (`S₂`). -/
lemma optRev_ge_early_one (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (b M : ℝ) (i₁ i₀ : Fin n)
    (hi₁ : i₁ ∈ S) (hi₀ : i₀ ∈ S) (hne : i₁ ≠ i₀)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) (hbμ : b ≤ (A i₀).μ)
    (hsr : (A i₁).l < (A i₀).μ) (hrm : (A i₀).μ ≤ (A i₁).μ)
    (hh : ∀ i ∈ S, (A i).h ≤ M) (hp_nn : ∀ i ∈ S, 0 ≤ p i)
    (hbig : M < p i₀)
    (hp1 : p i₁ = (1 - (A i₁).θ) * ((A i₀).μ - (A i₁).l))
    (hμ : ∀ i ∈ S, i ≠ i₁ → i ≠ i₀ → (A i).μ ≤ (A i₀).μ)
    (hp : ∀ i ∈ S, i ≠ i₁ → i ≠ i₀ → p i = (A i).expExcess (A i₀).μ) :
    (1 - (A i₁).θ) * ((A i₀).μ - (A i₁).l +
      expMax A (fun x => max (x - (A i₀).μ) 0) ((S.erase i₁).erase i₀) (A i₀).μ) ≤
    optRev A p S b := by
  set r := (A i₀).μ
  set a := 1 - (A i₁).θ
  have hθ1_pos : 0 < (A i₁).θ := by
    by_contra h0; push Not at h0
    have hz : (A i₁).θ = 0 := le_antisymm h0 (A i₁).hθ0
    have : (A i₁).μ = (A i₁).l := by unfold BinAlt.μ; simp [hz]
    linarith
  set g₁ := (A i₁).h - a * (r - (A i₁).l) / (A i₁).θ
  have hθg1 : (A i₁).θ * (g₁ - r) = (A i₁).μ - r := by
    unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; ring
  have hg₁_ge_r : r ≤ g₁ := by by_contra h; push Not at h; nlinarith
  have hg₁_le_h : g₁ ≤ (A i₁).h := by
    have : 0 ≤ a * (r - (A i₁).l) / (A i₁).θ :=
      div_nonneg (mul_nonneg (A i₁).one_sub_θ_nonneg (by linarith)) (le_of_lt hθ1_pos)
    linarith
  have hpk : (A i₁).expExcess g₁ ≤ p i₁ := by
    rw [hp1, (A i₁).expExcess_eq_of_le_h (le_trans (le_of_lt hsr) hg₁_ge_r) hg₁_le_h]
    dsimp only [g₁, a]; field_simp; linarith
  have hmean : (A i₁).μ ≤ (A i₁).exp (fun v => max (min v g₁) r) := by
    unfold BinAlt.exp; dsimp only
    rw [min_eq_right hg₁_le_h, max_eq_left hg₁_ge_r,
      min_eq_left (le_trans (le_of_lt hsr) hg₁_ge_r), max_eq_right (le_of_lt hsr)]
    unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; linarith
  have hutil_ub : optUtil A p S b ≤ (A i₁).μ := by
    have h := optUtil_le_capped_with_one A p i₁ g₁ r S b
      (fun i hi h1 => by
        by_cases h0 : i = i₀; subst h0; exact le_rfl; exact hμ i hi h1 h0)
      (fun i hi h1 => by
        by_cases h0 : i = i₀
        · subst h0
          have hex : (A i).expExcess r ≤ M := by
            unfold BinAlt.expExcess BinAlt.exp; dsimp only
            have e1 : max ((A i).h - r) 0 ≤ M := max_le (by linarith [hh i hi, (A i).μ_nonneg]) (by linarith [maxH_nonneg A, hh i hi, (A i).μ_nonneg])
            have e2 : max ((A i).l - r) 0 ≤ M := max_le (by linarith [(A i).hlh, hh i hi, (A i).μ_nonneg]) (by linarith [maxH_nonneg A, hh i hi, (A i).μ_nonneg])
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
          linarith
        · exact le_of_eq (hp i hi h1 h0).symm)
      hpk hmean
    simp only [hi₁, ↓reduceIte] at h
    refine le_trans h ?_
    unfold BinAlt.exp; dsimp only
    rw [min_eq_right hg₁_le_h, max_eq_left hg₁_ge_r,
      min_eq_left (le_trans (le_of_lt hsr) hg₁_ge_r), max_eq_right (le_of_lt hsr),
      max_eq_right (le_trans hbμ hg₁_ge_r), max_eq_right hbμ]
    unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; linarith
  have hi₀' : i₀ ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hi₀⟩
  have hsub_l := optRev_ge_blind_reserve A p (S.erase i₁) (max b (A i₁).l) M i₀ hi₀'
    (le_trans hb0 (le_max_left _ _)) (max_le hbM (le_trans (A i₁).hlh (hh i₁ hi₁)))
    (max_le hbμ (le_of_lt hsr))
    (fun i hi => hh i (Finset.mem_of_mem_erase hi))
    (fun i hi => hp_nn i (Finset.mem_of_mem_erase hi))
    hbig
    (fun i hi h0 => hμ i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) h0)
    (fun i hi h0 => hp i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) h0)
  have hsub_h : (A i₁).h ≤ optUtil A p (S.erase i₁) (max b (A i₁).h) :=
    le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
  have hinsp_val : (A i₁).μ ≤ (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max b v)) - p i₁ := by
    rw [hp1]; unfold BinAlt.exp; dsimp only; rw [hsub_l.1]
    have hμ1 : (A i₁).μ = (A i₁).θ * (A i₁).h + (1 - (A i₁).θ) * (A i₁).l := rfl
    have h1 := mul_le_mul_of_nonneg_left hsub_h (A i₁).hθ0
    linarith
  have hopt_i1 : (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max b v)) - p i₁ = optUtil A p S b :=
    le_antisymm (inspect_le_optUtil A p S b hi₁) (le_trans hutil_ub hinsp_val)
  have hrev := inspect_rev_le_optRev A p S b hi₁ hopt_i1
  rw [hp1] at hrev
  unfold BinAlt.exp at hrev; dsimp only at hrev
  have hr_h : 0 ≤ optRev A p (S.erase i₁) (max b (A i₁).h) := optRev_nonneg _ _ _ _
  have hm1 := mul_le_mul_of_nonneg_left hsub_l.2 (A i₁).one_sub_θ_nonneg
  have hm2 := mul_nonneg (A i₁).hθ0 hr_h
  linarith

/-- For `S₅` (after inspecting free report `i₂` and observing `X₂ = h₂`):
with `p i₁ = v₁(h₂)`, `p i = E[(Xᵢ - h₂)⁺]` for `i ∈ rest = S.erase i₁`,
and `(A i).μ ≤ h₂` for all `i ∈ rest` and `l₁ < h₂`:
  `optRev A p S h₂ ≥ v₁(h₂) + (1 - θ₁) * E[(max_{i ∈ rest} Xᵢ - h₂)⁺]`.
Covers all three subcases `h₂ ≤ m`, `m < h₂ ≤ h₁`, and `h₂ > h₁`. -/
lemma optRev_S5_subgame (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (i₁ : Fin n) (h₂ : ℝ)
    (hi₁ : i₁ ∈ S) (hsh₂ : (A i₁).l < h₂)
    (hμ : ∀ i ∈ S, i ≠ i₁ → (A i).μ ≤ h₂)
    (hp1 : p i₁ = (A i₁).infoVal h₂)
    (hp : ∀ i ∈ S, i ≠ i₁ → p i = (A i).expExcess h₂) :
    (A i₁).infoVal h₂ +
      (1 - (A i₁).θ) * expMax A (fun x => max (x - h₂) 0) (S.erase i₁) h₂ ≤
    optRev A p S h₂ := by
  set a := 1 - (A i₁).θ
  by_cases h2m : h₂ ≤ (A i₁).μ
  · -- Subcase 1: h₂ ≤ m. Cap g₁ ≥ h₂ with E[max(min(X₁, g₁), h₂)] = m!
    have hp1' : p i₁ = a * (h₂ - (A i₁).l) := by
      rw [hp1, (A i₁).infoVal_eq_low_mid (le_of_lt hsh₂) h2m]
    have hθ1_pos : 0 < (A i₁).θ := by
      by_contra h0; push Not at h0
      have hz : (A i₁).θ = 0 := le_antisymm h0 (A i₁).hθ0
      have : (A i₁).μ = (A i₁).l := by unfold BinAlt.μ; simp [hz]
      linarith
    set g₁ := (A i₁).h - a * (h₂ - (A i₁).l) / (A i₁).θ
    have hθg1 : (A i₁).θ * (g₁ - h₂) = (A i₁).μ - h₂ := by
      unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; ring
    have hg₁_ge : h₂ ≤ g₁ := by by_contra h; push Not at h; nlinarith
    have hg₁_le : g₁ ≤ (A i₁).h := by
      have : 0 ≤ a * (h₂ - (A i₁).l) / (A i₁).θ :=
        div_nonneg (mul_nonneg (A i₁).one_sub_θ_nonneg (by linarith)) (le_of_lt hθ1_pos)
      linarith
    have hpk : (A i₁).expExcess g₁ ≤ p i₁ := by
      rw [hp1', (A i₁).expExcess_eq_of_le_h (le_trans (le_of_lt hsh₂) hg₁_ge) hg₁_le]
      dsimp only [g₁, a]; field_simp; linarith
    have hmean : (A i₁).μ ≤ (A i₁).exp (fun v => max (min v g₁) h₂) := by
      unfold BinAlt.exp; dsimp only
      rw [min_eq_right hg₁_le, max_eq_left hg₁_ge,
        min_eq_left (le_trans (le_of_lt hsh₂) hg₁_ge), max_eq_right (le_of_lt hsh₂)]
      unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; linarith
    have hutil_ub : optUtil A p S h₂ ≤ (A i₁).μ := by
      have h := optUtil_le_capped_with_one A p i₁ g₁ h₂ S h₂
        (fun i hi h1 => hμ i hi h1) (fun i hi h1 => le_of_eq (hp i hi h1).symm) hpk hmean
      simp only [hi₁, ↓reduceIte] at h
      refine le_trans h ?_
      unfold BinAlt.exp; dsimp only
      rw [min_eq_right hg₁_le, max_eq_left hg₁_ge,
        min_eq_left (le_trans (le_of_lt hsh₂) hg₁_ge), max_eq_right (le_of_lt hsh₂),
        max_eq_right hg₁_ge, max_self]
      unfold BinAlt.μ; dsimp only [g₁, a]; field_simp; linarith
    have hμ' : ∀ i ∈ S.erase i₁, (A i).μ ≤ h₂ := fun i hi => hμ i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have hp' : ∀ i ∈ S.erase i₁, p i = (A i).expExcess h₂ := fun i hi => hp i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have hsub_l_u : optUtil A p (S.erase i₁) (max h₂ (A i₁).l) = h₂ := by
      rw [max_eq_left (le_of_lt hsh₂)]
      exact reserve_optUtil_eq_r A p h₂ (S.erase i₁) h₂ le_rfl hμ' (fun i hi => le_of_eq (hp' i hi).symm)
    have hsub_h_u : (A i₁).h ≤ optUtil A p (S.erase i₁) (max h₂ (A i₁).h) :=
      le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
    have hinsp_val : (A i₁).μ ≤ (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max h₂ v)) - p i₁ := by
      rw [hp1']; unfold BinAlt.exp; dsimp only; rw [hsub_l_u]
      unfold BinAlt.μ; dsimp only [a]; nlinarith [(A i₁).hθ0]
    have hopt_i1 : (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max h₂ v)) - p i₁ = optUtil A p S h₂ :=
      le_antisymm (inspect_le_optUtil A p S h₂ hi₁) (le_trans hutil_ub hinsp_val)
    have hrev := inspect_rev_le_optRev A p S h₂ hi₁ hopt_i1
    have hsub_l_r := reserve_optRev_ge_expMax A p h₂ (S.erase i₁) hμ' hp'
      (fun T hT => reserve_optUtil_eq_r A p h₂ T h₂ le_rfl
        (fun i hi => hμ' i (hT hi)) (fun i hi => le_of_eq (hp' i (hT hi)).symm))
    rw [hp1'] at hrev
    rw [show (A i₁).infoVal h₂ = a * (h₂ - (A i₁).l) by rw [← hp1, hp1']]
    unfold BinAlt.exp at hrev; dsimp only at hrev
    rw [max_eq_left (le_of_lt hsh₂)] at hrev
    have hr_h : 0 ≤ optRev A p (S.erase i₁) (max h₂ (A i₁).h) := optRev_nonneg _ _ _ _
    have hm1 := mul_le_mul_of_nonneg_left hsub_l_r (A i₁).one_sub_θ_nonneg
    have hm2 := mul_nonneg (A i₁).hθ0 hr_h
    linarith
  · -- Subcase 2: m < h₂. Then p i₁ = v₁(h₂) = E[(X₁ - h₂)⁺]!
    push Not at h2m
    have hp1' : p i₁ = (A i₁).expExcess h₂ := by
      rw [hp1, (A i₁).infoVal_eq_expExcess_of_ge_μ (le_of_lt h2m)]
    have hμ_all : ∀ i ∈ S, (A i).μ ≤ h₂ := fun i hi => by
      by_cases h : i = i₁; subst h; exact le_of_lt h2m; exact hμ i hi h
    have hp_all : ∀ i ∈ S, p i = (A i).expExcess h₂ := fun i hi => by
      by_cases h : i = i₁; subst h; exact hp1'; exact hp i hi h
    have hutil_ub : optUtil A p S h₂ = h₂ :=
      reserve_optUtil_eq_r A p h₂ S h₂ le_rfl hμ_all (fun i hi => le_of_eq (hp_all i hi).symm)
    have hμ' : ∀ i ∈ S.erase i₁, (A i).μ ≤ h₂ := fun i hi => hμ_all i (Finset.mem_of_mem_erase hi)
    have hp' : ∀ i ∈ S.erase i₁, p i = (A i).expExcess h₂ := fun i hi => hp_all i (Finset.mem_of_mem_erase hi)
    have hsub_h_u := reserve_optUtil_eq_r A p h₂ (S.erase i₁) (max h₂ (A i₁).h) (le_max_left _ _)
      hμ' (fun i hi => le_of_eq (hp' i hi).symm)
    have hsub_l_u := reserve_optUtil_eq_r A p h₂ (S.erase i₁) (max h₂ (A i₁).l) (le_max_left _ _)
      hμ' (fun i hi => le_of_eq (hp' i hi).symm)
    have hopt_i1 : (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max h₂ v)) - p i₁ = optUtil A p S h₂ := by
      rw [hutil_ub, hp1']; unfold BinAlt.expExcess BinAlt.exp; dsimp only
      rw [hsub_h_u, hsub_l_u]
      nlinarith [(A i₁).hθ0, (A i₁).one_sub_θ_nonneg, max_sub_excess_eq h₂ (A i₁).h, max_sub_excess_eq h₂ (A i₁).l]
    have hrev := inspect_rev_le_optRev A p S h₂ hi₁ hopt_i1
    have hsub_l_r := reserve_optRev_ge_expMax A p h₂ (S.erase i₁) hμ' hp'
      (fun T hT => reserve_optUtil_eq_r A p h₂ T h₂ le_rfl
        (fun i hi => hμ' i (hT hi)) (fun i hi => le_of_eq (hp' i (hT hi)).symm))
    unfold BinAlt.exp at hrev; dsimp only at hrev
    rw [max_eq_left (le_of_lt hsh₂)] at hrev
    have hr_h : 0 ≤ optRev A p (S.erase i₁) (max h₂ (A i₁).h) := optRev_nonneg _ _ _ _
    have hm1 := mul_le_mul_of_nonneg_left hsub_l_r (A i₁).one_sub_θ_nonneg
    have hm2 := mul_nonneg (A i₁).hθ0 hr_h
    linarith

/-- For `S₄` on the `X₂ = l₂` branch (or `X₂ = h₂` when `h₂ ≤ m`):
with `p i₁ ≥ B_Z` and `p i = E[(Xᵢ - m)⁺]` for `i ∈ rest` (where `μᵢ ≤ m`),
seller-favorable revenue at `(insert i₁ rest, m)` is at least `B_Z = E[(max_{i ∈ rest} Xᵢ - m)⁺]`. -/
lemma optRev_S4_at_m_ge_BZ (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (i₁ : Fin n) (rest : Finset (Fin n)) (hi₁_not : i₁ ∉ rest)
    (hp1_nn : 0 ≤ p i₁)
    (hp1_ge : expMax A (fun x => max (x - (A i₁).μ) 0) rest (A i₁).μ ≤ p i₁)
    (hμ : ∀ i ∈ rest, (A i).μ ≤ (A i₁).μ)
    (hp : ∀ i ∈ rest, p i = (A i).expExcess (A i₁).μ) :
    expMax A (fun x => max (x - (A i₁).μ) 0) rest (A i₁).μ ≤
    optRev A p (insert i₁ rest) (A i₁).μ := by
  set m := (A i₁).μ
  set S := insert i₁ rest
  have hi₁ : i₁ ∈ S := Finset.mem_insert_self i₁ rest
  have hS_er : S.erase i₁ = rest := Finset.erase_insert hi₁_not
  by_cases hv : p i₁ < (A i₁).infoVal m
  · -- Peel free reports L = {i ∈ rest : hᵢ ≤ m ∨ θᵢ = 0} first, then apply optRev_with_one_eq_m_of_lt!
    let L := rest.filter (fun i => (A i).h ≤ m ∨ (A i).θ = 0)
    have hLS : L ⊆ S := fun i hi => Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).1
    have hfree_L : ∀ i ∈ L, p i = 0 := by
      intro i hi
      have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
      rw [hp i hirest]
      rcases hor with hh | hθ
      · unfold BinAlt.expExcess BinAlt.exp; dsimp only
        rw [max_eq_right (by linarith : (A i).h - m ≤ 0),
          max_eq_right (by linarith [(A i).hlh] : (A i).l - m ≤ 0)]; ring
      · unfold BinAlt.expExcess BinAlt.exp; dsimp only
        rw [hθ, max_eq_right (by
          have : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
          linarith [hμ i hirest] : (A i).l - m ≤ 0)]; ring
    have hpeel := optRev_ge_free_set A p L S m hLS hfree_L
    refine le_trans ?_ hpeel
    have hpt : ∀ ω : Fin n → Bool,
        prodProb A ω * expMax A (fun x => max (x - m) 0) rest m ≤
        prodProb A ω * optRev A p (S \ L) (L.fold max m (altVal A ω)) := by
      intro ω
      by_cases hz : ∃ i ∈ L, (A i).θ = 0 ∧ ω i = true
      · obtain ⟨i, _, hθ, hω⟩ := hz
        have hprob0 : prodProb A ω = 0 := by
          unfold prodProb
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω, hθ])
        simp [hprob0]
      · push Not at hz
        apply mul_le_mul_of_nonneg_left _ (prodProb_nonneg A ω)
        have hfold_eq : L.fold max m (altVal A ω) = m :=
          le_antisymm
            (fold_max_le L m m _ le_rfl (fun i hi => by
              have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
              rcases hor with hh | hθ
              · exact le_trans (altVal_le_h A ω i) hh
              · have hfalse : ω i = false := Bool.eq_false_iff.mpr (hz i hi hθ)
                unfold altVal; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                have : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
                linarith [hμ i hirest]))
            (fold_max_ge_init L m _)
        have hi₁_in : i₁ ∈ S \ L := Finset.mem_sdiff.mpr ⟨hi₁, fun h => hi₁_not (Finset.mem_filter.mp h).1⟩
        have hstep := optRev_with_one_eq_m_of_lt A p i₁ (S \ L) hi₁_in hp1_nn hv
          (fun i hi h1 => hμ i (by
            rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hi).1 with rfl | hr
            · exact absurd rfl h1
            · exact hr))
          (fun i hi h1 => by
            have ⟨hiS, hinL⟩ := Finset.mem_sdiff.mp hi
            have hirest : i ∈ rest := (Finset.mem_insert.mp hiS).resolve_left h1
            by_contra hle; push Not at hle
            exact hinL (Finset.mem_filter.mpr ⟨hirest, Or.inl hle⟩))
          (fun i hi h1 => by
            have ⟨hiS, hinL⟩ := Finset.mem_sdiff.mp hi
            have hirest : i ∈ rest := (Finset.mem_insert.mp hiS).resolve_left h1
            by_contra hle; push Not at hle
            exact hinL (Finset.mem_filter.mpr ⟨hirest, Or.inr (le_antisymm hle (A i).hθ0)⟩))
          (fun i hi h1 => hp i ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hi).1).resolve_left h1))
        rw [hfold_eq]
        exact le_trans hp1_ge hstep
    calc expMax A (fun x => max (x - m) 0) rest m
        = expOmega A (fun _ => expMax A (fun x => max (x - m) 0) rest m) := (expOmega_const A _).symm
      _ ≤ expOmega A (fun ω => optRev A p (S \ L) (L.fold max m (altVal A ω))) :=
          Finset.sum_le_sum (fun ω _ => hpt ω)
  · -- v₁(m) ≤ p i₁: U(S, m) = m, so inspecting rest with reserve m gives revenue ≥ B_Z!
    push Not at hv
    have hu_eq : ∀ T ⊆ S, i₁ ∈ T → ∀ b' : ℝ, m ≤ b' → optUtil A p T b' = b' := by
      intro T hTS hi₁T b' hb'
      have h := optUtil_with_one_ge_m A p i₁ T b' hi₁T hb'
        (fun i hi h1 => hμ i ((Finset.mem_insert.mp (hTS hi)).resolve_left h1))
        (fun i hi h1 => hp i ((Finset.mem_insert.mp (hTS hi)).resolve_left h1))
      have hanti : (A i₁).infoVal b' ≤ (A i₁).infoVal m := (A i₁).infoVal_antitone_ge_μ le_rfl hb'
      rw [h, max_eq_left (by linarith)]
    have hrev_ind : ∀ T : Finset (Fin n), T ⊆ S → i₁ ∈ T →
        expMax A (fun x => max (x - m) 0) (T.erase i₁) m ≤ optRev A p T m := by
      intro T
      induction hc : (T.erase i₁).card using Nat.strong_induction_on generalizing T with
      | ind k ih =>
        intro hTS hi₁T
        by_cases hne : (T.erase i₁).Nonempty
        · obtain ⟨i, hi, hmax_h⟩ := Finset.exists_max_image (T.erase i₁) (fun j => (A j).h) hne
          have hiT : i ∈ T := Finset.mem_of_mem_erase hi
          have hii₁ : i ≠ i₁ := Finset.ne_of_mem_erase hi
          have hirest : i ∈ rest := (Finset.mem_insert.mp (hTS hiT)).resolve_left hii₁
          have hsub : T.erase i ⊆ S := Subset.trans (Finset.erase_subset i T) hTS
          have hi₁' : i₁ ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hii₁, hi₁T⟩
          have herase_eq : (T.erase i).erase i₁ = (T.erase i₁).erase i := Finset.erase_right_comm
          have hcard : ((T.erase i).erase i₁).card < k := by
            rw [herase_eq, ← hc]; exact Finset.card_erase_lt_of_mem hi
          have hopt_i : (A i).exp (fun v => optUtil A p (T.erase i) (max m v)) - p i = optUtil A p T m := by
            unfold BinAlt.exp; dsimp only
            rw [hu_eq T hTS hi₁T m le_rfl,
              hu_eq (T.erase i) hsub hi₁' (max m (A i).h) (le_max_left _ _),
              hu_eq (T.erase i) hsub hi₁' (max m (A i).l) (le_max_left _ _),
              hp i hirest]
            unfold BinAlt.expExcess BinAlt.exp; dsimp only
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg, max_sub_excess_eq m (A i).h, max_sub_excess_eq m (A i).l]
          have hle_rev := inspect_rev_le_optRev A p T m hiT hopt_i
          rw [expMax_peel A _ (T.erase i₁) m hi]
          refine le_trans ?_ hle_rev
          rw [hp i hirest]
          unfold BinAlt.expExcess BinAlt.exp; dsimp only
          have hhigh : expMax A (fun x => max (x - m) 0) ((T.erase i₁).erase i) (max m (A i).h) = max ((A i).h - m) 0 := by
            rw [expMax_eq_of_le A (fun x => max (x - m) 0) ((T.erase i₁).erase i) (max m (A i).h)
              (fun j hj => le_trans (hmax_h j (Finset.mem_of_mem_erase hj)) (le_max_right m (A i).h))]
            by_cases hmh : m ≤ (A i).h
            · rw [max_eq_right hmh]
            · push Not at hmh; rw [max_eq_left (le_of_lt hmh), max_eq_right (by linarith), max_eq_right (by linarith)]
          have hl_le : (A i).l ≤ m := le_trans (A i).l_le_μ (hμ i hirest)
          have hrev_l := ih _ hcard (T.erase i) rfl hsub hi₁'
          rw [herase_eq] at hrev_l
          rw [hhigh, max_eq_left hl_le, max_eq_right (by linarith only [hl_le] : (A i).l - m ≤ 0)]
          have hr_h : 0 ≤ optRev A p (T.erase i) (max m (A i).h) := optRev_nonneg _ _ _ _
          have hm1 := mul_le_mul_of_nonneg_left hrev_l (A i).one_sub_θ_nonneg
          have hm2 := mul_nonneg (A i).hθ0 hr_h
          linarith only [hle_rev, hm1, hm2]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, expMax_empty]
          simp [optRev_nonneg]
    simpa [hS_er] using hrev_ind S Subset.rfl hi₁

/-- **The 12-line Swap Lemma (kills every dead `i ∈ K` with `v₁(hᵢ) ≤ p₁`):**
When `b' ≤ m`, `optUtil(insert i₁ K, b') > m`, and every `j ∈ K` has `μ_j ≤ m < h_j`,
`θ_j > 0`, and `p_j = E[(X_j - m)⁺]`, NO utility-optimal policy ever inspects any
`i ∈ K` with `v₁(hᵢ) ≤ p₁` first. -/
lemma optUtil_S4_dead_subopt (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (i₁ : Fin n) (K : Finset (Fin n)) (b' : ℝ)
    (hi1K : i₁ ∉ K) (hb'm : b' ≤ (A i₁).μ)
    (hU_gt : (A i₁).μ < optUtil A p (insert i₁ K) b')
    (hμK : ∀ j ∈ K, (A j).μ ≤ (A i₁).μ)
    (hhK : ∀ j ∈ K, (A i₁).μ < (A j).h)
    (hθK : ∀ j ∈ K, 0 < (A j).θ)
    (hpK : ∀ j ∈ K, p j = (A j).expExcess (A i₁).μ)
    {i : Fin n} (hi : i ∈ K) (hvh : (A i₁).infoVal (A i).h ≤ p i₁) :
    (A i).exp (fun v => optUtil A p ((insert i₁ K).erase i) (max b' v)) - p i <
      optUtil A p (insert i₁ K) b' := by
  set m := (A i₁).μ
  have hv_m : p i₁ < (A i₁).infoVal m := by
    by_contra hle; push Not at hle
    have h1 := optUtil_mono_b A p (insert i₁ K) hb'm
    have h2 := optUtil_with_one_ge_m A p i₁ (insert i₁ K) m (Finset.mem_insert_self i₁ K) le_rfl
      (fun j hj h1' => hμK j ((Finset.mem_insert.mp hj).resolve_left h1'))
      (fun j hj h1' => hpK j ((Finset.mem_insert.mp hj).resolve_left h1'))
    rw [max_eq_left (by linarith)] at h2; linarith
  induction hc : K.card using Nat.strong_induction_on generalizing K b' i with
  | ind q ih =>
    by_contra hnotlt; push Not at hnotlt
    have hi1_in : i₁ ∈ insert i₁ K := Finset.mem_insert_self i₁ K
    have hiu : (A i).exp (fun v => optUtil A p ((insert i₁ K).erase i) (max b' v)) - p i =
        optUtil A p (insert i₁ K) b' :=
      le_antisymm (inspect_le_optUtil A p (insert i₁ K) b' (Finset.mem_insert_of_mem hi)) hnotlt
    have hher : (insert i₁ K).erase i = insert i₁ (K.erase i) := by
      ext j; simp only [mem_erase, mem_insert]; constructor
      · rintro ⟨hji, rfl | hK⟩; left; rfl; right; exact ⟨hji, hK⟩
      · rintro (rfl | ⟨hji, hK⟩); exact ⟨fun h => hi1K (h ▸ hi), Or.inl rfl⟩; exact ⟨hji, Or.inr hK⟩
    have hli : (A i).l ≤ m := le_trans (A i).l_le_μ (hμK i hi)
    have hhi : m < (A i).h := hhK i hi
    have hθi : 0 < (A i).θ := hθK i hi
    have hUh := optUtil_with_one_ge_m A p i₁ (insert i₁ (K.erase i)) (max b' (A i).h)
      (Finset.mem_insert_self i₁ _) (le_trans (le_of_lt hhi) (le_max_right _ _))
      (fun j hj h1' => hμK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1')))
      (fun j hj h1' => hpK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1')))
    rw [max_eq_right (le_trans hb'm (le_of_lt hhi)),
      max_eq_left (by linarith : (A i).h + (A i₁).infoVal (A i).h - p i₁ ≤ (A i).h)] at hUh
    rw [hher, hpK i hi] at hiu
    unfold BinAlt.expExcess BinAlt.exp at hiu; dsimp only at hiu
    rw [max_eq_right (le_trans hb'm (le_of_lt hhi)), hUh, max_eq_left (by linarith : 0 ≤ (A i).h - m),
      max_eq_right (by linarith : (A i).l - m ≤ 0)] at hiu
    have hU_eq : optUtil A p (insert i₁ K) b' =
        (A i).θ * m + (1 - (A i).θ) * optUtil A p (insert i₁ (K.erase i)) (max b' (A i).l) := by linarith
    have hUl_gt : m < optUtil A p (insert i₁ (K.erase i)) (max b' (A i).l) := by
      nlinarith [(A i).one_sub_θ_nonneg]
    -- Case split on the optimal first action at (insert i₁ (K.erase i), max b' lᵢ)!
    rcases optUtil_eq_stop_or_inspect A p (insert i₁ (K.erase i)) (max b' (A i).l) with hstop | ⟨j, hj, hju⟩
    · have hst_eq : stopPayoff A (insert i₁ (K.erase i)) (max b' (A i).l) = m :=
        le_antisymm (stopPayoff_le A (max_le hb'm hli) (fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hK'; exact le_rfl; exact hμK w (Finset.mem_of_mem_erase hK')))
          (μ_le_stopPayoff A (Finset.mem_insert_self i₁ _) _)
      rw [hstop, hst_eq] at hUl_gt; linarith
    · by_cases hj1 : j = i₁
      · -- Case 2: i₁ is optimal at U_l. Swap i₁ before i!
        subst j
        have her1 : (insert i₁ (K.erase i)).erase i₁ = K.erase i :=
          Finset.erase_insert (fun h => hi1K (Finset.mem_of_mem_erase h))
        rw [her1] at hju
        have hh1_eq : optUtil A p (K.erase i) (max (max b' (A i).l) (A i₁).h) = (A i₁).h := by
          rw [max_eq_right (le_trans (max_le hb'm hli) (A i₁).μ_le_h)]
          exact reserve_optUtil_eq_r A p m (K.erase i) (A i₁).h (A i₁).μ_le_h
            (fun w hw => hμK w (Finset.mem_of_mem_erase hw))
            (fun w hw => le_of_eq (hpK w (Finset.mem_of_mem_erase hw)).symm)
        unfold BinAlt.exp at hju; dsimp only at hju; rw [hh1_eq] at hju
        have hswap1 := inspect_le_optUtil A p (insert i₁ K) b' hi1_in
        rw [Finset.erase_insert hi1K] at hswap1
        unfold BinAlt.exp at hswap1; dsimp only at hswap1
        have hh_K : optUtil A p K (max b' (A i₁).h) = (A i₁).h := by
          rw [max_eq_right (le_trans hb'm (A i₁).μ_le_h)]
          exact reserve_optUtil_eq_r A p m K (A i₁).h (A i₁).μ_le_h
            (fun w hw => hμK w hw) (fun w hw => le_of_eq (hpK w hw).symm)
        rw [hh_K] at hswap1
        have hswap_i := inspect_le_optUtil A p K (max b' (A i₁).l) hi
        rw [hpK i hi] at hswap_i; unfold BinAlt.expExcess BinAlt.exp at hswap_i; dsimp only at hswap_i
        have h1_i : (A i).h ≤ optUtil A p (K.erase i) (max (max b' (A i₁).l) (A i).h) :=
          le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
        rw [max_eq_left (by linarith : 0 ≤ (A i).h - m), max_eq_right (by linarith : (A i).l - m ≤ 0),
          show max (max b' (A i₁).l) (A i).l = max (max b' (A i).l) (A i₁).l by ac_rfl] at hswap_i
        have hvm_eq : (A i₁).infoVal m = (A i₁).θ * ((A i₁).h - m) := by
          rw [(A i₁).infoVal_eq_mid_high le_rfl (A i₁).μ_le_h]
        have hμ1 : m = (A i₁).θ * (A i₁).h + (1 - (A i₁).θ) * (A i₁).l := rfl
        have h2 := mul_le_mul_of_nonneg_left (show (A i).θ * m + (1 - (A i).θ) * optUtil A p (K.erase i) (max (max b' (A i).l) (A i₁).l) ≤
            optUtil A p K (max b' (A i₁).l) by nlinarith [(A i).hθ0]) (A i₁).one_sub_θ_nonneg
        nlinarith [(A i₁).hθ0, (A i₁).one_sub_θ_nonneg]
      · -- Case 3: j ∈ K.erase i is optimal at U_l!
        have hjK' : j ∈ K.erase i := (Finset.mem_insert.mp hj).resolve_left hj1
        have hjK : j ∈ K := Finset.mem_of_mem_erase hjK'
        by_cases hvhj : (A i₁).infoVal (A j).h ≤ p i₁
        · -- Subcase 3b: dead j is optimal at U_l > m, contradicting IH on K.erase i!
          have hcard : (K.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
          have hdead := ih _ hcard (K.erase i) (max b' (A i).l)
            (fun h => hi1K (Finset.mem_of_mem_erase h))
            (fun w hw => hθK w (Finset.mem_of_mem_erase hw))
            hjK' hvhj (max_le hb'm hli) hUl_gt
            (fun w hw => hμK w (Finset.mem_of_mem_erase hw))
            (fun w hw => hhK w (Finset.mem_of_mem_erase hw))
            (fun w hw => hpK w (Finset.mem_of_mem_erase hw)) rfl
          linarith
        · -- Subcase 3a: v₁(h_j) > p₁. Swap j before i: gains θᵢ θ_j (v₁(h_j) - p₁) > 0!
          push Not at hvhj
          have hhj : m < (A j).h := hhK j hjK
          have hlj : (A j).l ≤ m := le_trans (A j).l_le_μ (hμK j hjK)
          have hθj : 0 < (A j).θ := hθK j hjK
          have hher_ij : (insert i₁ (K.erase i)).erase j = insert i₁ ((K.erase i).erase j) := by
            ext w; simp only [mem_erase, mem_insert]; constructor
            · rintro ⟨hwj, rfl | hK'⟩; left; rfl; right; exact ⟨hwj, hK'⟩
            · rintro (rfl | ⟨hwj, hK'⟩); exact ⟨fun h => hi1K (h ▸ hjK), Or.inl rfl⟩; exact ⟨hwj, Or.inr hK'⟩
          have hU_lh := optUtil_with_one_ge_m A p i₁ (insert i₁ ((K.erase i).erase j)) (max (max b' (A i).l) (A j).h)
            (Finset.mem_insert_self i₁ _) (le_trans (le_of_lt hhj) (le_max_right _ _))
            (fun w hw h1' => hμK w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hw).resolve_left h1'))))
            (fun w hw h1' => hpK w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hw).resolve_left h1'))))
          rw [max_eq_right (le_trans (max_le hb'm hli) (le_of_lt hhj)),
            max_eq_right (by linarith : (A j).h ≤ (A j).h + (A i₁).infoVal (A j).h - p i₁)] at hU_lh
          rw [hher_ij, hpK j hjK] at hju; unfold BinAlt.expExcess BinAlt.exp at hju; dsimp only at hju
          rw [max_eq_right (le_trans (max_le hb'm hli) (le_of_lt hhj)), hU_lh,
            max_eq_left (by linarith : 0 ≤ (A j).h - m), max_eq_right (by linarith : (A j).l - m ≤ 0)] at hju
          -- Now inspect j first at (insert i₁ K, b'), then i on X_j = l_j!
          have hswap_j := inspect_le_optUtil A p (insert i₁ K) b' (Finset.mem_insert_of_mem hjK)
          have hher_j : (insert i₁ K).erase j = insert i₁ (K.erase j) := by
            ext w; simp only [mem_erase, mem_insert]; constructor
            · rintro ⟨hwj, rfl | hK'⟩; left; rfl; right; exact ⟨hwj, hK'⟩
            · rintro (rfl | ⟨hwj, hK'⟩); exact ⟨fun h => hi1K (h ▸ hjK), Or.inl rfl⟩; exact ⟨hwj, Or.inr hK'⟩
          rw [hher_j, hpK j hjK] at hswap_j; unfold BinAlt.expExcess BinAlt.exp at hswap_j; dsimp only at hswap_j
          rw [max_eq_right (le_trans hb'm (le_of_lt hhj))] at hswap_j
          have hUh_j := optUtil_with_one_ge_m A p i₁ (insert i₁ (K.erase j)) (max b' (A j).h)
            (Finset.mem_insert_self i₁ _) (le_trans (le_of_lt hhj) (le_max_right _ _))
            (fun w hw h1' => hμK w (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hw).resolve_left h1')))
            (fun w hw h1' => hpK w (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hw).resolve_left h1')))
          rw [max_eq_right (le_trans hb'm (le_of_lt hhj)),
            max_eq_right (by linarith : (A j).h ≤ (A j).h + (A i₁).infoVal (A j).h - p i₁)] at hUh_j
          have hi_in_Kj : i ∈ K.erase j := Finset.mem_erase.mpr ⟨Ne.symm (fun h => by subst h; exact Finset.notMem_erase j K hjK'), hi⟩
          have hswap_ji := inspect_le_optUtil A p (insert i₁ (K.erase j)) (max b' (A j).l) (Finset.mem_insert_of_mem hi_in_Kj)
          have hher_ji : (insert i₁ (K.erase j)).erase i = insert i₁ ((K.erase i).erase j) := by
            ext w; simp only [mem_erase, mem_insert]
            constructor
            · rintro ⟨hwi, rfl | ⟨hwj, hwK⟩⟩; left; rfl; right; exact ⟨hwj, hwi, hwK⟩
            · rintro (rfl | ⟨hwj, hwi, hwK⟩); exact ⟨fun h => hi1K (h ▸ hi), Or.inl rfl⟩; exact ⟨hwi, Or.inr ⟨hwj, hwK⟩⟩
          rw [hher_ji, hpK i hi] at hswap_ji; unfold BinAlt.expExcess BinAlt.exp at hswap_ji; dsimp only at hswap_ji
          have h1_ji : (A i).h ≤ optUtil A p (insert i₁ ((K.erase i).erase j)) (max (max b' (A j).l) (A i).h) :=
            le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
          rw [hUh_j, max_eq_left (by linarith : 0 ≤ (A j).h - m), max_eq_right (by linarith : (A j).l - m ≤ 0)] at hswap_j
          rw [max_eq_left (by linarith : 0 ≤ (A i).h - m), max_eq_right (by linarith : (A i).l - m ≤ 0),
            show max (max b' (A j).l) (A i).l = max (max b' (A i).l) (A j).l by ac_rfl] at hswap_ji
          have h2 := mul_le_mul_of_nonneg_left (show (A i).θ * m + (1 - (A i).θ) * optUtil A p (insert i₁ ((K.erase i).erase j)) (max (max b' (A i).l) (A j).l) ≤
              optUtil A p (insert i₁ (K.erase j)) (max b' (A j).l) by nlinarith [(A i).hθ0]) (A j).one_sub_θ_nonneg
          have hpos : 0 < (A i).θ * (A j).θ * ((A i₁).infoVal (A j).h - p i₁) :=
            mul_pos (mul_pos hθi hθj) (by linarith)
          nlinarith [(A i).one_sub_θ_nonneg, (A j).one_sub_θ_nonneg]

/-- Generalized Claim 2 for `S₄` on ANY `b ≤ m`:
if `p i₁ ≥ B_Z` and every `i ∈ rest` has `μᵢ ≤ m` and `p i = E[(Xᵢ - m)⁺]`,
then `optRev A p (insert i₁ rest) b ≥ B_Z = E[(max_{i ∈ rest} Xᵢ - m)⁺]`.
This handles both `X₂ = l₂ ≤ m` and `X₂ = h₂ ≤ m` in `S₄`. -/
lemma optRev_S4_le_m_ge_BZ (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (i₁ : Fin n) (rest : Finset (Fin n)) (b : ℝ)
    (hi₁_not : i₁ ∉ rest) (hb0 : 0 ≤ b) (hbm : b ≤ (A i₁).μ)
    (hp1_nn : 0 ≤ p i₁)
    (hp1_ge : expMax A (fun x => max (x - (A i₁).μ) 0) rest (A i₁).μ ≤ p i₁)
    (hμ : ∀ i ∈ rest, (A i).μ ≤ (A i₁).μ)
    (hp : ∀ i ∈ rest, p i = (A i).expExcess (A i₁).μ) :
    expMax A (fun x => max (x - (A i₁).μ) 0) rest (A i₁).μ ≤
    optRev A p (insert i₁ rest) b := by
  set m := (A i₁).μ
  -- First prove the clean version assuming `m < hᵢ` and `0 < θᵢ` for all `i ∈ rest`
  have hclean : ∀ (K : Finset (Fin n)) (b' : ℝ), i₁ ∉ K → 0 ≤ b' → b' ≤ m →
      expMax A (fun x => max (x - m) 0) K m ≤ p i₁ →
      (∀ i ∈ K, (A i).μ ≤ m) →
      (∀ i ∈ K, m < (A i).h) →
      (∀ i ∈ K, 0 < (A i).θ) →
      (∀ i ∈ K, p i = (A i).expExcess m) →
      expMax A (fun x => max (x - m) 0) K m ≤ optRev A p (insert i₁ K) b' := by
    intro K
    induction hc : K.card using Nat.strong_induction_on generalizing K with
    | ind q ih =>
      intro b' hi1K hb'0 hb'm hp1K hμK hhK hθK hpK
      have hi1_in : i₁ ∈ insert i₁ K := Finset.mem_insert_self i₁ K
      have hstop_eq : stopPayoff A (insert i₁ K) b' = m :=
        le_antisymm
          (stopPayoff_le A hb'm (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hK; exact le_rfl; exact hμK i hK))
          (μ_le_stopPayoff A hi1_in b')
      -- Utility upper bound: either optUtil = m (so blind reserve gives B_K) or optUtil > m!
      by_cases hU_eq : optUtil A p (insert i₁ K) b' = m
      · -- Seller-favorable tie-breaking: inspect K in decreasing order of hᵢ!
        by_cases hne : K.Nonempty
        · obtain ⟨i, hi, hmax_h⟩ := Finset.exists_max_image K (fun j => (A j).h) hne
          have hopt_i : (A i).exp (fun v => optUtil A p ((insert i₁ K).erase i) (max b' v)) - p i =
              optUtil A p (insert i₁ K) b' := by
            apply le_antisymm (inspect_le_optUtil A p (insert i₁ K) b' (Finset.mem_insert_of_mem hi))
            rw [hU_eq, hpK i hi]
            have hi1_er : i₁ ∈ (insert i₁ K).erase i :=
              Finset.mem_erase.mpr ⟨fun h => hi1K (h ▸ hi), hi1_in⟩
            have hher : ((insert i₁ K).erase i) = insert i₁ (K.erase i) := by
              ext j; simp only [mem_erase, mem_insert]; constructor
              · rintro ⟨hji, rfl | hK⟩; left; rfl; right; exact ⟨hji, hK⟩
              · rintro (rfl | ⟨hji, hK⟩); exact ⟨fun h => hi1K (h ▸ hi), Or.inl rfl⟩; exact ⟨hji, Or.inr hK⟩
            have h1 : (A i).h ≤ optUtil A p ((insert i₁ K).erase i) (max b' (A i).h) := by
              rw [hher]
              exact le_trans (le_max_right _ _) (le_trans (le_stopPayoff _ _ _) (stopPayoff_le_optUtil _ _ _ _))
            have h2 : m ≤ optUtil A p ((insert i₁ K).erase i) (max b' (A i).l) :=
              le_trans (μ_le_stopPayoff A hi1_er _) (stopPayoff_le_optUtil _ _ _ _)
            unfold BinAlt.expExcess BinAlt.exp; dsimp only
            rw [max_eq_left (by linarith [hhK i hi] : 0 ≤ (A i).h - m),
              max_eq_right (by linarith [(A i).l_le_μ, hμK i hi] : (A i).l - m ≤ 0)]
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
          -- On Xᵢ = lᵢ ≤ m, optUtil = m (can't exceed m since U(K, b') = m)!
          have hrev_i := inspect_rev_le_optRev A p (insert i₁ K) b' (Finset.mem_insert_of_mem hi) hopt_i
          have hher : (insert i₁ K).erase i = insert i₁ (K.erase i) := by
            ext j; simp only [mem_erase, mem_insert]; constructor
            · rintro ⟨hji, rfl | hK⟩; left; rfl; right; exact ⟨hji, hK⟩
            · rintro (rfl | ⟨hji, hK⟩); exact ⟨fun h => hi1K (h ▸ hi), Or.inl rfl⟩; exact ⟨hji, Or.inr hK⟩
          have hBZ_er : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
              expMax A (fun x => max (x - m) 0) K m := by
            rw [expMax_peel A _ K m hi]; unfold BinAlt.exp; dsimp only
            have h1 : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
                expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).h) := by
              rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
              exact max_le_max (sub_le_sub_right (fold_max_mono_init _ (le_max_left _ _) _) m) le_rfl
            have h2 : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
                expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).l) := by
              rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
              exact max_le_max (sub_le_sub_right (fold_max_mono_init _ (le_max_left _ _) _) m) le_rfl
            nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
          have hcard : (K.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hi
          have hrev_l := ih _ hcard (K.erase i) rfl (max b' (A i).l)
            (fun h => hi1K (Finset.mem_of_mem_erase h))
            (le_trans hb'0 (le_max_left _ _))
            (max_le hb'm (le_trans (A i).l_le_μ (hμK i hi)))
            (le_trans hBZ_er hp1K)
            (fun j hj => hμK j (Finset.mem_of_mem_erase hj))
            (fun j hj => hhK j (Finset.mem_of_mem_erase hj))
            (fun j hj => hθK j (Finset.mem_of_mem_erase hj))
            (fun j hj => hpK j (Finset.mem_of_mem_erase hj))
          rw [hher] at hrev_i
          rw [expMax_peel A _ K m hi]
          unfold BinAlt.exp; dsimp only
          have hhigh : expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).h) = max ((A i).h - m) 0 := by
            rw [expMax_eq_of_le A (fun x => max (x - m) 0) (K.erase i) (max m (A i).h)
              (fun j hj => le_trans (hmax_h j (Finset.mem_of_mem_erase hj)) (le_max_right m (A i).h))]
            rw [max_eq_right (le_of_lt (hhK i hi))]
          have hl_le : (A i).l ≤ m := le_trans (A i).l_le_μ (hμK i hi)
          rw [hhigh, max_eq_left hl_le]
          rw [hpK i hi] at hrev_i
          unfold BinAlt.expExcess BinAlt.exp at hrev_i; dsimp only at hrev_i
          rw [max_eq_right (by linarith only [hl_le] : (A i).l - m ≤ 0)] at hrev_i
          have hr_h : 0 ≤ optRev A p (insert i₁ (K.erase i)) (max b' (A i).h) := optRev_nonneg _ _ _ _
          have hm1 := mul_le_mul_of_nonneg_left hrev_l (A i).one_sub_θ_nonneg
          have hm2 := mul_nonneg (A i).hθ0 hr_h
          linarith only [hrev_i, hm1, hm2]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, expMax_empty]
          simp [optRev_nonneg]
      · -- optUtil > m! Apply Claim 1 strictness to every optimal action!
        have hU_gt : m < optUtil A p (insert i₁ K) b' :=
          lt_of_le_of_ne (le_trans (μ_le_stopPayoff A hi1_in b') (stopPayoff_le_optUtil _ _ _ _)) (Ne.symm hU_eq)
        apply optRev_ge_of_forall_opt
        · intro hstop; rw [hstop_eq] at hstop; linarith
        · intro i hi hiu
          by_cases hik : i = i₁
          · subst hik
            linarith [(A i).exp_nonneg (fun v => optRev_nonneg A p ((insert i K).erase i) (max b' v))]
          · have hiK : i ∈ K := (Finset.mem_insert.mp hi).resolve_left hik
            have hher : (insert i₁ K).erase i = insert i₁ (K.erase i) := by
              ext j; simp only [mem_erase, mem_insert]; constructor
              · rintro ⟨hji, rfl | hK⟩; left; rfl; right; exact ⟨hji, hK⟩
              · rintro (rfl | ⟨hji, hK⟩); exact ⟨fun h => hi1K (h ▸ hiK), Or.inl rfl⟩; exact ⟨hji, Or.inr hK⟩
            have hlt_h : m < (A i).h := hhK i hiK
            have hθi : 0 < (A i).θ := hθK i hiK
            have hli : (A i).l ≤ m := le_trans (A i).l_le_μ (hμK i hiK)
            have hi1_er : i₁ ∈ insert i₁ (K.erase i) := Finset.mem_insert_self i₁ _
            have hUh := optUtil_with_one_ge_m A p i₁ (insert i₁ (K.erase i)) (max b' (A i).h) hi1_er
              (le_trans (le_of_lt hlt_h) (le_max_right _ _))
              (fun j hj h1 => hμK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
              (fun j hj h1 => hpK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
            rw [max_eq_right (le_trans hb'm (le_of_lt hlt_h))] at hUh
            by_cases hvh : p i₁ < (A i₁).infoVal (A i).h
            · have hrh : p i₁ ≤ optRev A p (insert i₁ (K.erase i)) (max b' (A i).h) := by
                rw [max_eq_right (le_trans hb'm (le_of_lt hlt_h))]
                exact optRev_with_one_gt_m A p i₁ (insert i₁ (K.erase i)) (A i).h hi1_er hlt_h hvh
                  (fun j hj h1 => hμK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hhK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hθK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hpK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
              have hBZ_er : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
                  expMax A (fun x => max (x - m) 0) K m := by
                rw [expMax_peel A _ K m hiK]; unfold BinAlt.exp; dsimp only
                have h1 : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
                    expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).h) := by
                  rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
                  exact max_le_max (sub_le_sub_right (fold_max_mono_init _ (le_max_left _ _) _) m) le_rfl
                have h2 : expMax A (fun x => max (x - m) 0) (K.erase i) m ≤
                    expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).l) := by
                  rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
                  exact max_le_max (sub_le_sub_right (fold_max_mono_init _ (le_max_left _ _) _) m) le_rfl
                nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
              have hcard : (K.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hiK
              have hrl := ih _ hcard (K.erase i) rfl (max b' (A i).l)
                (fun h => hi1K (Finset.mem_of_mem_erase h))
                (le_trans hb'0 (le_max_left _ _)) (max_le hb'm hli)
                (le_trans hBZ_er hp1K)
                (fun j hj => hμK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hhK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hθK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hpK j (Finset.mem_of_mem_erase hj))
              rw [hher]
              -- B_K ≤ p i + B_{K \ {i}} ≤ p i + θᵢ * B_K + (1 - θᵢ) * B_{K \ {i}}
              have hBK_le : expMax A (fun x => max (x - m) 0) K m ≤
                  p i + expMax A (fun x => max (x - m) 0) (K.erase i) m := by
                rw [expMax_peel A _ K m hiK, hpK i hiK]
                unfold BinAlt.expExcess BinAlt.exp; dsimp only
                rw [max_eq_left (by linarith : 0 ≤ (A i).h - m), max_eq_right (by linarith : (A i).l - m ≤ 0),
                  max_eq_left hli]
                have hhh : expMax A (fun x => max (x - m) 0) (K.erase i) (max m (A i).h) ≤
                    ((A i).h - m) + expMax A (fun x => max (x - m) 0) (K.erase i) m := by
                  rw [expMax_eq_expOmega, expMax_eq_expOmega, ← expOmega_const A ((A i).h - m), ← expOmega_add]
                  apply expOmega_mono; intro ω
                  rw [fold_max_comm_init (K.erase i) (A i).h m]
                  set z := (K.erase i).fold max m (altVal A ω)
                  by_cases hz_h : (A i).h ≤ z
                  · rw [max_eq_right hz_h]; linarith [le_max_left (z - m) 0, hhK i hiK]
                  · push Not at hz_h; rw [max_eq_left (le_of_lt hz_h)]
                    exact max_le (by linarith [le_max_right (z - m) 0]) (by linarith [le_max_right (z - m) 0, hhK i hiK])
                have hnn : 0 ≤ expMax A (fun x => max (x - m) 0) (K.erase i) m :=
                  expMax_nonneg A (fun _ => le_max_right _ _) (K.erase i) m
                nlinarith only [(A i).hθ0, (A i).one_sub_θ_nonneg, hhh, hnn]
              rw [hpK i hiK] at hBK_le ⊢
              unfold BinAlt.expExcess BinAlt.exp at hBK_le ⊢; dsimp only at hBK_le ⊢
              have hr_ge : expMax A (fun x => max (x - m) 0) K m ≤ optRev A p (insert i₁ (K.erase i)) (max b' (A i).h) :=
                le_trans hp1K hrh
              have hrl_ge := hrl
              have hm1 := mul_le_mul_of_nonneg_left (le_trans hBZ_er hr_ge) (A i).hθ0
              have hm2 := mul_le_mul_of_nonneg_left hrl_ge (A i).one_sub_θ_nonneg
              linarith only [hBK_le, hm1, hm2]
            · exact absurd hiu (ne_of_lt (optUtil_S4_dead_subopt A p i₁ K b' hi1K hb'm hU_gt hμK hhK hθK hpK hiK (not_lt.mp hvh)))
  -- Peel free reports L = {i ∈ rest : hᵢ ≤ m ∨ θᵢ = 0} first, then apply hclean!
  let L := rest.filter (fun i => (A i).h ≤ m ∨ (A i).θ = 0)
  have hLS : L ⊆ insert i₁ rest := fun i hi => Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).1
  have hfree_L : ∀ i ∈ L, p i = 0 := by
    intro i hi; have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi; rw [hp i hirest]
    rcases hor with hh | hθ
    · unfold BinAlt.expExcess BinAlt.exp; dsimp only
      rw [max_eq_right (by linarith : (A i).h - m ≤ 0), max_eq_right (by linarith [(A i).hlh] : (A i).l - m ≤ 0)]; ring
    · unfold BinAlt.expExcess BinAlt.exp; dsimp only
      have hμl : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
      rw [hθ, max_eq_right (by linarith [hμ i hirest] : (A i).l - m ≤ 0)]; ring
  have hpeel := optRev_ge_free_set A p L (insert i₁ rest) b hLS hfree_L
  refine le_trans ?_ hpeel
  have hK_eq : insert i₁ rest \ L = insert i₁ (rest \ L) := by
    ext j; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨rfl | hr, hnL⟩; left; rfl; right; exact ⟨hr, hnL⟩
    · rintro (rfl | ⟨hr, hnL⟩); exact ⟨Or.inl rfl, fun h => hi₁_not (Finset.mem_filter.mp h).1⟩; exact ⟨Or.inr hr, hnL⟩
  have hBZ_K : expMax A (fun x => max (x - m) 0) (rest \ L) m ≤ expMax A (fun x => max (x - m) 0) rest m := by
    rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
    apply max_le_max (sub_le_sub_right _ m) le_rfl
    exact fold_max_le (rest \ L) m _ (altVal A ω) (fold_max_ge_init rest m _)
      (fun i hi => fold_max_ge_mem rest m _ (Finset.mem_sdiff.mp hi).1)
  have hpt : ∀ ω : Fin n → Bool,
      prodProb A ω * expMax A (fun x => max (x - m) 0) rest m ≤
      prodProb A ω * optRev A p (insert i₁ rest \ L) (L.fold max b (altVal A ω)) := by
    intro ω
    by_cases hz : ∃ i ∈ L, (A i).θ = 0 ∧ ω i = true
    · obtain ⟨i, _, hθ, hω⟩ := hz
      have hprob0 : prodProb A ω = 0 := by
        unfold prodProb; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω, hθ])
      simp [hprob0]
    · push Not at hz
      apply mul_le_mul_of_nonneg_left _ (prodProb_nonneg A ω)
      have hb_le : L.fold max b (altVal A ω) ≤ m :=
        fold_max_le L b m _ hbm (fun i hi => by
          have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
          rcases hor with hh | hθ
          · exact le_trans (altVal_le_h A ω i) hh
          · have hfalse : ω i = false := Bool.eq_false_iff.mpr (hz i hi hθ)
            unfold altVal; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
            linarith [hμ i hirest])
      rw [hK_eq]
      have hstep := hclean (rest \ L) (L.fold max b (altVal A ω))
        (fun h => hi₁_not (Finset.mem_sdiff.mp h).1)
        (le_trans hb0 (fold_max_ge_init L b _)) hb_le
        (le_trans hBZ_K hp1_ge)
        (fun i hi => hμ i (Finset.mem_sdiff.mp hi).1)
        (fun i hi => by
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, Or.inl hle⟩))
        (fun i hi => by
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, Or.inr (le_antisymm hle (A i).hθ0)⟩))
        (fun i hi => hp i (Finset.mem_sdiff.mp hi).1)
      -- Equal: expMax (rest \ L) m = expMax rest m (since every i ∈ L has hᵢ ≤ m or θᵢ = 0)
      have hBZ_eq : expMax A (fun x => max (x - m) 0) (rest \ L) m = expMax A (fun x => max (x - m) 0) rest m := by
        rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply Finset.sum_congr rfl; intro ω' _
        by_cases hz' : ∃ i ∈ L, (A i).θ = 0 ∧ ω' i = true
        · obtain ⟨i, _, hθ, hω'⟩ := hz'
          have : prodProb A ω' = 0 := by unfold prodProb; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω', hθ])
          simp [this]
        · push Not at hz'; dsimp only; congr 3
          apply le_antisymm
          · exact fold_max_le (rest \ L) m (rest.fold max m (altVal A ω')) (altVal A ω')
              (fold_max_ge_init rest m (altVal A ω'))
              (fun i hi => fold_max_ge_mem rest m (altVal A ω') (Finset.mem_sdiff.mp hi).1)
          · exact fold_max_le rest m ((rest \ L).fold max m (altVal A ω')) (altVal A ω')
              (fold_max_ge_init (rest \ L) m (altVal A ω')) (fun i hi => by
              by_cases hiL : i ∈ L
              · rcases (Finset.mem_filter.mp hiL).2 with hh | hθ
                · exact le_trans (le_trans (altVal_le_h A ω' i) hh) (fold_max_ge_init (rest \ L) m (altVal A ω'))
                · have hfalse : ω' i = false := Bool.eq_false_iff.mpr (hz' i hiL hθ)
                  unfold altVal; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                  have hμl : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
                  exact le_trans (by linarith [hμ i hi]) (fold_max_ge_init (rest \ L) m (altVal A ω'))
              · exact fold_max_ge_mem (rest \ L) m (altVal A ω') (Finset.mem_sdiff.mpr ⟨hi, hiL⟩))
      rwa [hBZ_eq] at hstep
  calc expMax A (fun x => max (x - m) 0) rest m
      = expOmega A (fun _ => expMax A (fun x => max (x - m) 0) rest m) := (expOmega_const A _).symm
    _ ≤ expOmega A (fun ω => optRev A p (insert i₁ rest \ L) (L.fold max b (altVal A ω))) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)

/-- For `S₄` on the `X₂ = h₂` branch: when `p i₁ = v₁(h₂)` and `p i = E[(Xᵢ - m)⁺]`
for `i ∈ rest` (where `μᵢ ≤ m`), seller-favorable revenue at `(insert i₁ rest, max m h₂)`
is at least `p i₁ = v₁(h₂)` (covering both `h₂ ≥ m` and `h₂ < m`). -/
lemma optRev_S4_at_h2_ge_p1 (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (i₁ : Fin n) (rest : Finset (Fin n)) (h₂ : ℝ) (hi₁_not : i₁ ∉ rest)
    (hp1 : p i₁ = (A i₁).infoVal h₂)
    (hμ : ∀ i ∈ rest, (A i).μ ≤ (A i₁).μ)
    (hp : ∀ i ∈ rest, p i = (A i).expExcess (A i₁).μ) :
    p i₁ ≤ optRev A p (insert i₁ rest) (max (A i₁).μ h₂) := by
  set m := (A i₁).μ
  set S := insert i₁ rest
  have hi₁ : i₁ ∈ S := Finset.mem_insert_self i₁ rest
  have hp1_nn : 0 ≤ p i₁ := by rw [hp1]; exact (A i₁).infoVal_nonneg h₂
  by_cases hm2 : m ≤ h₂
  · -- b = h₂ ≥ m: Claim 1 gives optUtil = h₂, and buying i₁ gives utility h₂ and rev ≥ p i₁!
    have hu := optUtil_with_one_ge_m A p i₁ S h₂ hi₁ hm2
      (fun i hi h1 => hμ i ((Finset.mem_insert.mp hi).resolve_left h1))
      (fun i hi h1 => hp i ((Finset.mem_insert.mp hi).resolve_left h1))
    rw [hp1, show h₂ + (A i₁).infoVal h₂ - (A i₁).infoVal h₂ = h₂ by ring, max_self] at hu
    have hopt : (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max h₂ v)) - p i₁ = optUtil A p S h₂ := by
      rw [hu, hp1]
      have h1 := reserve_optUtil_eq_r A p m (S.erase i₁) (max h₂ (A i₁).h) (le_trans hm2 (le_max_left _ _))
        (fun i hi => hμ i (by rwa [Finset.erase_insert hi₁_not] at hi))
        (fun i hi => le_of_eq (hp i (by rwa [Finset.erase_insert hi₁_not] at hi)).symm)
      have h2 := reserve_optUtil_eq_r A p m (S.erase i₁) (max h₂ (A i₁).l) (le_trans hm2 (le_max_left _ _))
        (fun i hi => hμ i (by rwa [Finset.erase_insert hi₁_not] at hi))
        (fun i hi => le_of_eq (hp i (by rwa [Finset.erase_insert hi₁_not] at hi)).symm)
      unfold BinAlt.infoVal BinAlt.exp; dsimp only
      rw [h1, h2, max_eq_right hm2, max_comm h₂ (A i₁).h, max_comm h₂ (A i₁).l]
      ring
    rw [max_eq_right hm2]
    have hrev := inspect_rev_le_optRev A p S h₂ hi₁ hopt
    linarith [(A i₁).exp_nonneg (fun v => optRev_nonneg A p (S.erase i₁) (max h₂ v))]
  · -- h₂ < m: either v₁(h₂) < v₁(m) (Claim 2 after peeling free L) or v₁(h₂) = v₁(m) (Claim 1 tie-break)
    push Not at hm2
    rw [max_eq_left (le_of_lt hm2)]
    by_cases hv : p i₁ < (A i₁).infoVal m
    · let L := rest.filter (fun i => (A i).h ≤ m ∨ (A i).θ = 0)
      have hLS : L ⊆ S := fun i hi => Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).1
      have hfree_L : ∀ i ∈ L, p i = 0 := by
        intro i hi
        have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
        rw [hp i hirest]
        rcases hor with hh | hθ
        · unfold BinAlt.expExcess BinAlt.exp; dsimp only
          rw [max_eq_right (by linarith : (A i).h - m ≤ 0),
            max_eq_right (by linarith [(A i).hlh] : (A i).l - m ≤ 0)]; ring
        · unfold BinAlt.expExcess BinAlt.exp; dsimp only
          rw [hθ, max_eq_right (by
            have : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
            linarith [hμ i hirest] : (A i).l - m ≤ 0)]; ring
      have hpeel := optRev_ge_free_set A p L S m hLS hfree_L
      refine le_trans ?_ hpeel
      have hpt : ∀ ω : Fin n → Bool,
          prodProb A ω * p i₁ ≤ prodProb A ω * optRev A p (S \ L) (L.fold max m (altVal A ω)) := by
        intro ω
        by_cases hz : ∃ i ∈ L, (A i).θ = 0 ∧ ω i = true
        · obtain ⟨i, _, hθ, hω⟩ := hz
          have hprob0 : prodProb A ω = 0 := by
            unfold prodProb; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω, hθ])
          simp [hprob0]
        · push Not at hz
          apply mul_le_mul_of_nonneg_left _ (prodProb_nonneg A ω)
          have hfold_eq : L.fold max m (altVal A ω) = m :=
            le_antisymm
              (fold_max_le L m m _ le_rfl (fun i hi => by
                have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
                rcases hor with hh | hθ
                · exact le_trans (altVal_le_h A ω i) hh
                · have hfalse : ω i = false := Bool.eq_false_iff.mpr (hz i hi hθ)
                  unfold altVal; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                  have : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
                  linarith [hμ i hirest]))
              (fold_max_ge_init L m _)
          have hi₁_in : i₁ ∈ S \ L := Finset.mem_sdiff.mpr ⟨hi₁, fun h => hi₁_not (Finset.mem_filter.mp h).1⟩
          rw [hfold_eq]
          exact optRev_with_one_eq_m_of_lt A p i₁ (S \ L) hi₁_in hp1_nn hv
            (fun i hi h1 => hμ i ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hi).1).resolve_left h1))
            (fun i hi h1 => by
              have ⟨hiS, hinL⟩ := Finset.mem_sdiff.mp hi
              by_contra hle; push Not at hle
              exact hinL (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hiS).resolve_left h1, Or.inl hle⟩))
            (fun i hi h1 => by
              have ⟨hiS, hinL⟩ := Finset.mem_sdiff.mp hi
              by_contra hle; push Not at hle
              exact hinL (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hiS).resolve_left h1, Or.inr (le_antisymm hle (A i).hθ0)⟩))
            (fun i hi h1 => hp i ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hi).1).resolve_left h1))
      calc p i₁ = expOmega A (fun _ => p i₁) := (expOmega_const A _).symm
        _ ≤ expOmega A (fun ω => optRev A p (S \ L) (L.fold max m (altVal A ω))) :=
            Finset.sum_le_sum (fun ω _ => hpt ω)
    · -- p i₁ = v₁(m) (since v₁(h₂) ≤ v₁(m)): U = m, buying i₁ attains utility m and rev ≥ p i₁!
      push Not at hv
      have hp1_eq : p i₁ = (A i₁).infoVal m :=
        le_antisymm (by rw [hp1]; exact (A i₁).infoVal_le_infoVal_μ h₂) hv
      have hu := optUtil_with_one_ge_m A p i₁ S m hi₁ le_rfl
        (fun i hi h1 => hμ i ((Finset.mem_insert.mp hi).resolve_left h1))
        (fun i hi h1 => hp i ((Finset.mem_insert.mp hi).resolve_left h1))
      rw [hp1_eq, show m + (A i₁).infoVal m - (A i₁).infoVal m = m by ring, max_self] at hu
      have hopt : (A i₁).exp (fun v => optUtil A p (S.erase i₁) (max m v)) - p i₁ = optUtil A p S m := by
        rw [hu, hp1_eq]
        have h1 := reserve_optUtil_eq_r A p m (S.erase i₁) (max m (A i₁).h) (le_max_left _ _)
          (fun i hi => hμ i (by rwa [Finset.erase_insert hi₁_not] at hi))
          (fun i hi => le_of_eq (hp i (by rwa [Finset.erase_insert hi₁_not] at hi)).symm)
        have h2 := reserve_optUtil_eq_r A p m (S.erase i₁) (max m (A i₁).l) (le_max_left _ _)
          (fun i hi => hμ i (by rwa [Finset.erase_insert hi₁_not] at hi))
          (fun i hi => le_of_eq (hp i (by rwa [Finset.erase_insert hi₁_not] at hi)).symm)
        unfold BinAlt.infoVal BinAlt.exp; dsimp only
        rw [h1, h2, max_self, max_comm m (A i₁).h, max_comm m (A i₁).l]
        ring
      have hrev := inspect_rev_le_optRev A p S m hi₁ hopt
      linarith [(A i₁).exp_nonneg (fun v => optRev_nonneg A p (S.erase i₁) (max m v))]

/-- Exact surplus decomposition for any `n ≥ 1` and highest-mean index `i₁`:
`infoSurplus A = E[v₁(Y)] + E[(Y - m)⁺]`, where `Y = max_{i ≠ i₁} Xᵢ`. -/
lemma infoSurplus_eq_A_plus_B (A : Fin n → BinAlt) (i₁ : Fin n)
    (hmax : ∀ j, (A j).μ ≤ (A i₁).μ) :
    infoSurplus A =
      expMax A (fun y => (A i₁).infoVal y) (Finset.univ.erase i₁) 0 +
      expMax A (fun y => max (y - (A i₁).μ) 0) (Finset.univ.erase i₁) 0 := by
  unfold infoSurplus
  rw [maxMean_eq_μ A hmax, expMax_eq_expOmega, expMax_eq_expOmega]
  have hpeel := expMax_peel A id Finset.univ 0 (Finset.mem_univ i₁)
  rw [expMax_eq_expOmega] at hpeel
  dsimp only [id] at hpeel
  rw [hpeel]; unfold BinAlt.exp; dsimp only
  rw [expMax_eq_expOmega, expMax_eq_expOmega]
  -- Pointwise check using surplus_decomp on y = (univ.erase i₁).fold max 0 (altVal A ω)
  have hpt : ∀ ω : Fin n → Bool,
      let y := (Finset.univ.erase i₁).fold max 0 (altVal A ω)
      max y (A i₁).h * (A i₁).θ + max y (A i₁).l * (1 - (A i₁).θ) - (A i₁).μ =
      (A i₁).infoVal y + max (y - (A i₁).μ) 0 := by
    intro ω; dsimp only
    have := surplus_decomp (A i₁) ((Finset.univ.erase i₁).fold max 0 (altVal A ω))
    rw [max_comm (A i₁).h _, max_comm (A i₁).l _] at this
    exact this
  have hlhs :
      (A i₁).θ * expOmega A (fun ω => (Finset.univ.erase i₁).fold max (max 0 (A i₁).h) (altVal A ω)) +
      (1 - (A i₁).θ) * expOmega A (fun ω => (Finset.univ.erase i₁).fold max (max 0 (A i₁).l) (altVal A ω)) -
      (A i₁).μ =
      expOmega A (fun ω =>
        let y := (Finset.univ.erase i₁).fold max 0 (altVal A ω)
        max y (A i₁).h * (A i₁).θ + max y (A i₁).l * (1 - (A i₁).θ) - (A i₁).μ) := by
    unfold expOmega
    have hc1 : ∀ ω, (Finset.univ.erase i₁).fold max (max 0 (A i₁).h) (altVal A ω) =
        max ((Finset.univ.erase i₁).fold max 0 (altVal A ω)) (A i₁).h := by
      intro ω; rw [fold_max_comm_init, max_comm]
    have hc2 : ∀ ω, (Finset.univ.erase i₁).fold max (max 0 (A i₁).l) (altVal A ω) =
        max ((Finset.univ.erase i₁).fold max 0 (altVal A ω)) (A i₁).l := by
      intro ω; rw [fold_max_comm_init, max_comm]
    simp_rw [hc1, hc2, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsub : (A i₁).μ = ∑ ω : Fin n → Bool, prodProb A ω * (A i₁).μ := by
      rw [← Finset.sum_mul, sum_prodProb, one_mul]
    conv_lhs => rw [hsub]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [show ((A i₁).θ * expOmega A fun ω => id (fold max (max 0 (A i₁).h) (altVal A ω) (univ.erase i₁))) =
      ((A i₁).θ * expOmega A fun ω => fold max (max 0 (A i₁).h) (altVal A ω) (univ.erase i₁)) from rfl,
    show ((1 - (A i₁).θ) * expOmega A fun ω => id (fold max (max 0 (A i₁).l) (altVal A ω) (univ.erase i₁))) =
      ((1 - (A i₁).θ) * expOmega A fun ω => fold max (max 0 (A i₁).l) (altVal A ω) (univ.erase i₁)) from rfl, hlhs]
  have hrhs : expOmega A (fun ω =>
      let y := (Finset.univ.erase i₁).fold max 0 (altVal A ω)
      max y (A i₁).h * (A i₁).θ + max y (A i₁).l * (1 - (A i₁).θ) - (A i₁).μ) =
    expOmega A (fun ω => (A i₁).infoVal ((Finset.univ.erase i₁).fold max 0 (altVal A ω)) +
      max ((Finset.univ.erase i₁).fold max 0 (altVal A ω) - (A i₁).μ) 0) :=
    Finset.sum_congr rfl (fun ω _ => by dsimp only; rw [hpt ω])
  rw [hrhs, expOmega_add]

/-- For `S₄` on the `X₂ = h₂` branch when `h₂ ≤ m`: with `p i₁ = v₁(h₂)` and `p i = E[(Xᵢ - m)⁺]`
for `i ∈ rest` (`μᵢ ≤ m`), seller-favorable revenue at `(insert i₁ rest, b)` is at least `p i₁`
for every `b ∈ [h₂, m]`. -/
lemma optRev_S4_ge_p1_of_le_m (A : Fin n → BinAlt) (p : Fin n → ℝ)
    (i₁ : Fin n) (rest : Finset (Fin n)) (h₂ b : ℝ)
    (hi₁_not : i₁ ∉ rest) (h2b : h₂ ≤ b) (hbm : b ≤ (A i₁).μ)
    (hp1 : p i₁ = (A i₁).infoVal h₂)
    (hμ : ∀ i ∈ rest, (A i).μ ≤ (A i₁).μ)
    (hp : ∀ i ∈ rest, p i = (A i).expExcess (A i₁).μ) :
    p i₁ ≤ optRev A p (insert i₁ rest) b := by
  set m := (A i₁).μ
  have hv_mono : ∀ x : ℝ, h₂ ≤ x → x ≤ m → p i₁ ≤ (A i₁).infoVal x := by
    intro x h2x hxm; rw [hp1]
    by_cases hxs : x ≤ (A i₁).l
    · rw [(A i₁).infoVal_eq_below_l (le_trans h2x hxs)]; exact (A i₁).infoVal_nonneg x
    · push Not at hxs
      by_cases h2s : h₂ ≤ (A i₁).l
      · rw [(A i₁).infoVal_eq_below_l h2s]; exact (A i₁).infoVal_nonneg x
      · push Not at h2s
        rw [(A i₁).infoVal_eq_low_mid (le_of_lt h2s) (le_trans h2x hxm),
          (A i₁).infoVal_eq_low_mid (le_of_lt hxs) hxm]
        nlinarith [(A i₁).one_sub_θ_nonneg]
  have hclean : ∀ (K : Finset (Fin n)) (b' : ℝ), i₁ ∉ K → h₂ ≤ b' → b' ≤ m →
      (∀ i ∈ K, (A i).μ ≤ m) →
      (∀ i ∈ K, m < (A i).h) →
      (∀ i ∈ K, 0 < (A i).θ) →
      (∀ i ∈ K, p i = (A i).expExcess m) →
      p i₁ ≤ optRev A p (insert i₁ K) b' := by
    intro K
    induction hc : K.card using Nat.strong_induction_on generalizing K with
    | ind q ih =>
      intro b' hi1K h2b' hb'm hμK hhK hθK hpK
      have hi1_in : i₁ ∈ insert i₁ K := Finset.mem_insert_self i₁ K
      have hstop_eq : stopPayoff A (insert i₁ K) b' = m :=
        le_antisymm
          (stopPayoff_le A hb'm (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hK; exact le_rfl; exact hμK i hK))
          (μ_le_stopPayoff A hi1_in b')
      by_cases hU_eq : optUtil A p (insert i₁ K) b' = m
      · -- Inspecting i₁ gives m + v₁(b') - p₁ ≥ m = optUtil, so seller-favorable tie-breaking picks i₁!
        have hi1_ge : m ≤ (A i₁).exp (fun v => optUtil A p ((insert i₁ K).erase i₁) (max b' v)) - p i₁ := by
          rw [Finset.erase_insert hi1K]
          have hv_b' : (A i₁).infoVal b' = (A i₁).exp (fun v => max b' v) - m := by
            unfold BinAlt.infoVal; rw [max_eq_left hb'm]
            have : (A i₁).exp (fun v => max v b') = (A i₁).exp (fun v => max b' v) := by
              unfold BinAlt.exp; dsimp only; rw [max_comm (A i₁).h b', max_comm (A i₁).l b']
            rw [this]
          have hstep1 : (A i₁).exp (fun v => max b' v) ≤
              (A i₁).exp (fun v => optUtil A p K (max b' v)) := by
            unfold BinAlt.exp; dsimp only
            nlinarith [(A i₁).hθ0, (A i₁).one_sub_θ_nonneg,
              le_trans (le_stopPayoff A K (max b' (A i₁).h)) (stopPayoff_le_optUtil A p K (max b' (A i₁).h)),
              le_trans (le_stopPayoff A K (max b' (A i₁).l)) (stopPayoff_le_optUtil A p K (max b' (A i₁).l))]
          linarith [hv_mono b' h2b' hb'm]
        have hopt : (A i₁).exp (fun v => optUtil A p ((insert i₁ K).erase i₁) (max b' v)) - p i₁ =
            optUtil A p (insert i₁ K) b' :=
          le_antisymm (inspect_le_optUtil A p (insert i₁ K) b' hi1_in) (by rw [hU_eq]; exact hi1_ge)
        have hrev := inspect_rev_le_optRev A p (insert i₁ K) b' hi1_in hopt
        linarith [(A i₁).exp_nonneg (fun v => optRev_nonneg A p ((insert i₁ K).erase i₁) (max b' v))]
      · have hU_gt : m < optUtil A p (insert i₁ K) b' :=
          lt_of_le_of_ne (le_trans (μ_le_stopPayoff A hi1_in b') (stopPayoff_le_optUtil _ _ _ _)) (Ne.symm hU_eq)
        apply optRev_ge_of_forall_opt
        · intro hstop; rw [hstop_eq] at hstop; linarith
        · intro i hi hiu
          by_cases hik : i = i₁
          · subst hik
            linarith [(A i).exp_nonneg (fun v => optRev_nonneg A p ((insert i K).erase i) (max b' v))]
          · have hiK : i ∈ K := (Finset.mem_insert.mp hi).resolve_left hik
            by_cases hvh : p i₁ < (A i₁).infoVal (A i).h
            · have hher : (insert i₁ K).erase i = insert i₁ (K.erase i) := by
                ext j; simp only [mem_erase, mem_insert]; constructor
                · rintro ⟨hji, rfl | hK⟩; left; rfl; right; exact ⟨hji, hK⟩
                · rintro (rfl | ⟨hji, hK⟩); exact ⟨fun h => hi1K (h ▸ hiK), Or.inl rfl⟩; exact ⟨hji, Or.inr hK⟩
              have hrh : p i₁ ≤ optRev A p (insert i₁ (K.erase i)) (max b' (A i).h) := by
                rw [max_eq_right (le_trans hb'm (le_of_lt (hhK i hiK)))]
                exact optRev_with_one_gt_m A p i₁ (insert i₁ (K.erase i)) (A i).h (Finset.mem_insert_self i₁ _)
                  (hhK i hiK) hvh
                  (fun j hj h1 => hμK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hhK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hθK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
                  (fun j hj h1 => hpK j (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hj).resolve_left h1)))
              have hcard : (K.erase i).card < q := by rw [← hc]; exact Finset.card_erase_lt_of_mem hiK
              have hrl := ih _ hcard (K.erase i) rfl (max b' (A i).l)
                (fun h => hi1K (Finset.mem_of_mem_erase h))
                (le_trans h2b' (le_max_left _ _))
                (max_le hb'm (le_trans (A i).l_le_μ (hμK i hiK)))
                (fun j hj => hμK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hhK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hθK j (Finset.mem_of_mem_erase hj))
                (fun j hj => hpK j (Finset.mem_of_mem_erase hj))
              rw [hher]; unfold BinAlt.exp; dsimp only
              have hp_nn : 0 ≤ p i := by rw [hpK i hiK]; exact (A i).expExcess_nonneg m
              nlinarith [(A i).hθ0, (A i).one_sub_θ_nonneg]
            · exact absurd hiu (ne_of_lt (optUtil_S4_dead_subopt A p i₁ K b' hi1K hb'm hU_gt hμK hhK hθK hpK hiK (not_lt.mp hvh)))
  let L := rest.filter (fun i => (A i).h ≤ m ∨ (A i).θ = 0)
  have hLS : L ⊆ insert i₁ rest := fun i hi => Finset.mem_insert_of_mem (Finset.mem_filter.mp hi).1
  have hfree_L : ∀ i ∈ L, p i = 0 := by
    intro i hi; have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi; rw [hp i hirest]
    rcases hor with hh | hθ
    · unfold BinAlt.expExcess BinAlt.exp; dsimp only
      rw [max_eq_right (by linarith : (A i).h - m ≤ 0), max_eq_right (by linarith [(A i).hlh] : (A i).l - m ≤ 0)]; ring
    · unfold BinAlt.expExcess BinAlt.exp; dsimp only
      have hμl : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
      rw [hθ, max_eq_right (by linarith [hμ i hirest] : (A i).l - m ≤ 0)]; ring
  have hpeel := optRev_ge_free_set A p L (insert i₁ rest) b hLS hfree_L
  refine le_trans ?_ hpeel
  have hK_eq : insert i₁ rest \ L = insert i₁ (rest \ L) := by
    ext j; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨rfl | hr, hnL⟩; left; rfl; right; exact ⟨hr, hnL⟩
    · rintro (rfl | ⟨hr, hnL⟩); exact ⟨Or.inl rfl, fun h => hi₁_not (Finset.mem_filter.mp h).1⟩; exact ⟨Or.inr hr, hnL⟩
  have hpt : ∀ ω : Fin n → Bool,
      prodProb A ω * p i₁ ≤ prodProb A ω * optRev A p (insert i₁ rest \ L) (L.fold max b (altVal A ω)) := by
    intro ω
    by_cases hz : ∃ i ∈ L, (A i).θ = 0 ∧ ω i = true
    · obtain ⟨i, _, hθ, hω⟩ := hz
      have hprob0 : prodProb A ω = 0 := by unfold prodProb; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω, hθ])
      simp [hprob0]
    · push Not at hz
      apply mul_le_mul_of_nonneg_left _ (prodProb_nonneg A ω)
      have hb_le : L.fold max b (altVal A ω) ≤ m :=
        fold_max_le L b m _ hbm (fun i hi => by
          have ⟨hirest, hor⟩ := Finset.mem_filter.mp hi
          rcases hor with hh | hθ
          · exact le_trans (altVal_le_h A ω i) hh
          · have hfalse : ω i = false := Bool.eq_false_iff.mpr (hz i hi hθ)
            unfold altVal; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have hμl : (A i).μ = (A i).l := by unfold BinAlt.μ; simp [hθ]
            linarith [hμ i hirest])
      rw [hK_eq]
      exact hclean (rest \ L) (L.fold max b (altVal A ω))
        (fun h => hi₁_not (Finset.mem_sdiff.mp h).1)
        (le_trans h2b (fold_max_ge_init L b _)) hb_le
        (fun i hi => hμ i (Finset.mem_sdiff.mp hi).1)
        (fun i hi => by
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, Or.inl hle⟩))
        (fun i hi => by
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, Or.inr (le_antisymm hle (A i).hθ0)⟩))
        (fun i hi => hp i (Finset.mem_sdiff.mp hi).1)
  calc p i₁ = expOmega A (fun _ => p i₁) := (expOmega_const A _).symm
    _ ≤ expOmega A (fun ω => optRev A p (insert i₁ rest \ L) (L.fold max b (altVal A ω))) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)

set_option maxHeartbeats 1600000 in
/-- **Main Theorem (answers the open question in `arXiv:2610.34369v1`, Sections 1, 4.3, 6):**
For every `n ≥ 2` and every family `A : Fin n → BinAlt` of independent nonnegative
two-point random variables (no ordering hypothesis assumed; WLOG selection of top two
means `i₁, i₂` is proved inside), there exists a nonnegative static fee vector
`p : Fin n → ℝ` whose seller-favorable optimal revenue (with full blind selection)
satisfies `optRev A p Finset.univ 0 ≥ (1003 / 3000) * infoSurplus A`. -/
theorem static_pricing_gt_one_third
    {n : ℕ} (hn : 2 ≤ n) (A : Fin n → BinAlt) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧
      (1003 : ℝ) / 3000 * infoSurplus A ≤ optRev A p Finset.univ 0 := by
  -- Step 1: WLOG pick top two means i₁ and i₂ (no ordering hypothesis assumed!).
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hmax₁⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => (A i).μ) hne_univ
  have hne_er1 : (Finset.univ.erase i₁).Nonempty := by
    have hcard : 0 < (Finset.univ.erase i₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨i₂, hi₂_er1, hmax₂⟩ := Finset.exists_max_image (Finset.univ.erase i₁) (fun i => (A i).μ) hne_er1
  have hne12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂_er1).symm
  set rest : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
  have hi₁_not_rest : i₁ ∉ rest := fun h => Finset.notMem_erase i₁ _ (Finset.mem_of_mem_erase h)
  have hi₂_not_rest : i₂ ∉ rest := Finset.notMem_erase i₂ _
  have hμ₁ : ∀ j : Fin n, (A j).μ ≤ (A i₁).μ := fun j => hmax₁ j (Finset.mem_univ j)
  have hμ₂ : ∀ j ∈ rest, (A j).μ ≤ (A i₂).μ := fun j hj => hmax₂ j (Finset.mem_of_mem_erase hj)
  have htm : (A i₂).μ ≤ (A i₁).μ := hμ₁ i₂
  -- Shorthand quantities matching arXiv:2610.34369v1 verbatim
  set m := (A i₁).μ
  set t := (A i₂).μ
  set s := (A i₁).l
  set a := 1 - (A i₁).θ
  set θ₂ := (A i₂).θ
  set h₂ := (A i₂).h
  set M := maxH A
  set big := 1 + M
  have hM_nn : 0 ≤ M := maxH_nonneg A
  have hbig_gt : M < big := by linarith
  have hbig_nn : 0 ≤ big := by linarith
  have hh_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), (A i).h ≤ M := fun i _ => h_le_maxH A i
  have ha_nn : 0 ≤ a := (A i₁).one_sub_θ_nonneg
  have hθ₂_0 : 0 ≤ θ₂ := (A i₂).hθ0
  have hθ₂_1 : θ₂ ≤ 1 := (A i₂).hθ1
  set Δ := infoSurplus A
  set A_val := expMax A (fun y => (A i₁).infoVal y) (Finset.univ.erase i₁) 0
  set B := expMax A (fun y => max (y - m) 0) (Finset.univ.erase i₁) 0
  set B_Z := expMax A (fun z => max (z - m) 0) rest m
  have hΔ_eq : Δ = A_val + B := infoSurplus_eq_A_plus_B A i₁ hμ₁
  have hA_nn : 0 ≤ A_val := expMax_nonneg A (fun y => (A i₁).infoVal_nonneg y) _ _
  have hB_nn : 0 ≤ B := expMax_nonneg A (fun _ => le_max_right _ _) _ _
  have hΔ_nn : 0 ≤ Δ := by linarith
  -- Equality E[(Y - m)⁺] = expMax (univ.erase i₁) m
  have hB_eq_m : B = expMax A (fun y => max (y - m) 0) (Finset.univ.erase i₁) m := by
    dsimp only [B]; rw [expMax_eq_expOmega, expMax_eq_expOmega]
    apply Finset.sum_congr rfl; intro ω _; congr 1
    dsimp only; rw [show m = max 0 m from (max_eq_right (A i₁).μ_nonneg).symm, fold_max_comm_init]
    set y := (Finset.univ.erase i₁).fold max 0 (altVal A ω)
    rw [max_eq_right (A i₁).μ_nonneg]
    by_cases h : m ≤ y
    · rw [max_eq_right h]
    · push Not at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith : y - m ≤ 0), max_eq_right (by linarith : m - m ≤ 0)]
  -- Scheme S₁ (reserve scheme): ALWAYS achieves optRev ≥ B!
  let pS1 : Fin n → ℝ := fun i => if i = i₁ then big else (A i).expExcess m
  have hpS1_nn : ∀ i, 0 ≤ pS1 i := fun i => by
    dsimp only [pS1]; split_ifs; exact hbig_nn; exact (A i).expExcess_nonneg m
  have hS1 : B ≤ optRev A pS1 Finset.univ 0 := by
    rw [hB_eq_m]
    exact (optRev_ge_blind_reserve A pS1 Finset.univ 0 M i₁ (Finset.mem_univ i₁)
      le_rfl hM_nn (A i₁).μ_nonneg hh_all (fun i _ => hpS1_nn i)
      (by simp [pS1, hbig_gt])
      (fun i _ _ => hμ₁ i)
      (fun i _ hi => by simp [pS1, hi, m])).2
  -- Case 1: t ≤ s. Free-report-1 + reserve s gives A, reserve S₁ gives B, so max(A, B) ≥ Δ / 2!
  by_cases hts : t ≤ s
  · let pF1 : Fin n → ℝ := fun i => if i = i₁ then 0 else (A i).expExcess s
    have hpF1_nn : ∀ i, 0 ≤ pF1 i := fun i => by
      dsimp only [pF1]; split_ifs; exact le_rfl; exact (A i).expExcess_nonneg s
    have hF1 : A_val ≤ optRev A pF1 Finset.univ 0 := by
      have hpeel := optRev_ge_free_first A pF1 Finset.univ 0 (Finset.mem_univ i₁) (by simp [pF1])
      have hμ_er : ∀ i ∈ Finset.univ.erase i₁, (A i).μ ≤ s := fun i hi =>
        le_trans (hmax₂ i hi) hts
      have hp_er : ∀ i ∈ Finset.univ.erase i₁, pF1 i = (A i).expExcess s := fun i hi => by
        simp [pF1, Finset.ne_of_mem_erase hi]
      have hsub_l := reserve_optRev_ge_expMax A pF1 s (Finset.univ.erase i₁) hμ_er hp_er
        (fun T hT => reserve_optUtil_eq_r A pF1 s T s le_rfl
          (fun i hi => hμ_er i (hT hi)) (fun i hi => le_of_eq (hp_er i (hT hi)).symm))
      have hA_le : A_val ≤ a * expMax A (fun y => max (y - s) 0) (Finset.univ.erase i₁) s := by
        dsimp only [A_val]
        rw [expMax_eq_expOmega, expMax_eq_expOmega, ← expOmega_const_mul]
        apply expOmega_mono; intro ω
        calc (A i₁).infoVal ((Finset.univ.erase i₁).fold max 0 (altVal A ω))
            ≤ a * max ((Finset.univ.erase i₁).fold max 0 (altVal A ω) - s) 0 :=
              (A i₁).infoVal_le_linear _
          _ ≤ a * max ((Finset.univ.erase i₁).fold max s (altVal A ω) - s) 0 := by
              apply mul_le_mul_of_nonneg_left _ ha_nn
              exact max_le_max (sub_le_sub_right (fold_max_mono_init _ (A i₁).hl _) s) le_rfl
      refine le_trans hA_le (le_trans ?_ hpeel)
      unfold BinAlt.exp; dsimp only
      rw [max_eq_right (A i₁).hl]
      have hr_h : 0 ≤ optRev A pF1 (Finset.univ.erase i₁) (max 0 (A i₁).h) := optRev_nonneg _ _ _ _
      have hm1 := mul_le_mul_of_nonneg_left hsub_l ha_nn
      have hm2 := mul_nonneg (A i₁).hθ0 hr_h
      linarith
    by_cases hBA : A_val ≤ B
    · exact ⟨pS1, hpS1_nn, by linarith⟩
    · exact ⟨pF1, hpF1_nn, by linarith⟩
  -- Case 2: t > s!
  push Not at hts
  have hsh₂ : s < h₂ := lt_of_lt_of_le hts (A i₂).μ_le_h
  set C₀ := a * (t - s)
  set C_Z := a * expMax A (fun z => max (z - t) 0) rest t
  set C := C₀ + C_Z
  set D := θ₂ * (A i₁).infoVal h₂
  set E := θ₂ * ((A i₁).infoVal h₂ + a * expMax A (fun z => max (z - h₂) 0) rest h₂)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg ha_nn (by linarith)
  have hC_Z_nn : 0 ≤ C_Z := mul_nonneg ha_nn (expMax_nonneg A (fun _ => le_max_right _ _) _ _)
  have hD_nn : 0 ≤ D := mul_nonneg hθ₂_0 ((A i₁).infoVal_nonneg h₂)
  have hBZ_nn : 0 ≤ B_Z := expMax_nonneg A (fun _ => le_max_right _ _) _ _
  -- Scheme S₂ (early-report scheme): optRev ≥ C!
  let pS2 : Fin n → ℝ := fun i =>
    if i = i₁ then C₀ else if i = i₂ then big else (A i).expExcess t
  have hpS2_nn : ∀ i, 0 ≤ pS2 i := fun i => by
    dsimp only [pS2]; split_ifs; exact hC₀_nn; exact hbig_nn; exact (A i).expExcess_nonneg t
  have hS2 : C ≤ optRev A pS2 Finset.univ 0 := by
    have h := optRev_ge_early_one A pS2 Finset.univ 0 M i₁ i₂
      (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne12
      le_rfl hM_nn (A i₂).μ_nonneg hts htm hh_all (fun i _ => hpS2_nn i)
      (by simp [pS2, hne12.symm, hbig_gt])
      (by simp [pS2, C₀, a, t, s])
      (fun i _ _ h2 => hμ₂ i (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨‹i ≠ i₁›, Finset.mem_univ i⟩⟩))
      (fun i _ h1 h2 => by simp [pS2, h1, h2, t])
    have : C = a * (t - s + expMax A (fun x => max (x - t) 0) rest t) := by dsimp only [C, C₀, C_Z]; ring
    rw [this]; exact h
  -- Scheme S₅ (free-2 + early-1-at-h₂): optRev ≥ E!
  let pS5 : Fin n → ℝ := fun i =>
    if i = i₂ then 0 else if i = i₁ then (A i₁).infoVal h₂ else (A i).expExcess h₂
  have hpS5_nn : ∀ i, 0 ≤ pS5 i := fun i => by
    dsimp only [pS5]; split_ifs; exact le_rfl; exact (A i₁).infoVal_nonneg h₂; exact (A i).expExcess_nonneg h₂
  have hS5 : E ≤ optRev A pS5 Finset.univ 0 := by
    have hpeel := optRev_ge_free_first A pS5 Finset.univ 0 (Finset.mem_univ i₂) (by simp [pS5])
    have hsub_h := optRev_S5_subgame A pS5 (Finset.univ.erase i₂) i₁ h₂
      (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ i₁⟩) hsh₂
      (fun i hi h1 => le_trans (hμ₂ i (by
        have h1' : i ≠ i₁ := h1
        have h2' : i ≠ i₂ := Finset.ne_of_mem_erase hi
        exact Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_univ i⟩⟩)) (A i₂).μ_le_h)
      (by simp [pS5, hne12])
      (fun i hi h1 => by simp [pS5, Finset.ne_of_mem_erase hi, h1])
    have her : (Finset.univ.erase i₂).erase i₁ = rest := Finset.erase_right_comm
    rw [her] at hsub_h
    refine le_trans ?_ hpeel
    unfold BinAlt.exp; dsimp only
    rw [max_eq_right (le_trans (A i₂).hl (A i₂).hlh)]
    have hm1 := mul_le_mul_of_nonneg_left hsub_h hθ₂_0
    have hm2 := mul_nonneg (A i₂).one_sub_θ_nonneg (optRev_nonneg A pS5 (Finset.univ.erase i₂) (max 0 (A i₂).l))
    dsimp only [E, a, θ₂, h₂]; linarith
  -- Surplus inequality: Δ ≤ B + (1 - θ₂) * C + E!
  have hBCE : Δ ≤ B + (1 - θ₂) * C + E := by
    rw [hΔ_eq]
    have hA_eq : A_val = expOmega A (fun ω => (A i₂).exp (fun x => (A i₁).infoVal (max x (rest.fold max 0 (altVal A ω))))) := by
      dsimp only [A_val]
      rw [expMax_peel A _ (Finset.univ.erase i₁) 0 hi₂_er1]
      unfold BinAlt.exp; dsimp only
      rw [expMax_eq_expOmega, expMax_eq_expOmega]
      have h1 : ∀ ω, rest.fold max (max 0 (A i₂).h) (altVal A ω) = max (A i₂).h (rest.fold max 0 (altVal A ω)) := by
        intro ω; rw [fold_max_comm_init]
      have h2 : ∀ ω, rest.fold max (max 0 (A i₂).l) (altVal A ω) = max (A i₂).l (rest.fold max 0 (altVal A ω)) := by
        intro ω; rw [fold_max_comm_init]
      unfold expOmega
      have h1' : ∀ ω, ((Finset.univ.erase i₁).erase i₂).fold max (max 0 (A i₂).h) (altVal A ω) = max (A i₂).h (rest.fold max 0 (altVal A ω)) := h1
      have h2' : ∀ ω, ((Finset.univ.erase i₁).erase i₂).fold max (max 0 (A i₂).l) (altVal A ω) = max (A i₂).l (rest.fold max 0 (altVal A ω)) := h2
      simp_rw [h1', h2', Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _; ring
    have hA_le : A_val ≤ (1 - θ₂) * C + E := by
      rw [hA_eq]
      have hpt := expOmega_mono A (fun ω => infoVal_cond_x2_le_C_E (A i₁) (A i₂) (rest.fold max 0 (altVal A ω)))
      refine le_trans hpt ?_
      rw [expOmega_add, expOmega_const_mul, expOmega_const_mul]
      have hC_ge : expOmega A (fun ω => a * (max (t - s) 0 + max (rest.fold max 0 (altVal A ω) - t) 0)) ≤ C := by
        rw [expOmega_const_mul, expOmega_add, expOmega_const, max_eq_left (by linarith : 0 ≤ t - s)]
        have : expOmega A (fun ω => max (rest.fold max 0 (altVal A ω) - t) 0) ≤
            expMax A (fun z => max (z - t) 0) rest t := by
          rw [expMax_eq_expOmega]; apply expOmega_mono; intro ω
          exact max_le_max (sub_le_sub_right (fold_max_mono_init rest (A i₂).μ_nonneg _) t) le_rfl
        dsimp only [C, C₀, C_Z]; nlinarith only [ha_nn, this]
      have hE_ge : expOmega A (fun ω => (A i₁).infoVal h₂ + a * max (rest.fold max 0 (altVal A ω) - h₂) 0) ≤
          (A i₁).infoVal h₂ + a * expMax A (fun z => max (z - h₂) 0) rest h₂ := by
        rw [expOmega_add, expOmega_const, expOmega_const_mul]
        have : expOmega A (fun ω => max (rest.fold max 0 (altVal A ω) - h₂) 0) ≤
            expMax A (fun z => max (z - h₂) 0) rest h₂ := by
          rw [expMax_eq_expOmega]; apply expOmega_mono; intro ω
          exact max_le_max (sub_le_sub_right (fold_max_mono_init rest (le_trans (A i₂).hl (A i₂).hlh) _) h₂) le_rfl
        nlinarith only [ha_nn, this]
      have h1 := mul_le_mul_of_nonneg_left hC_ge (A i₂).one_sub_θ_nonneg
      have h2 := mul_le_mul_of_nonneg_left hE_ge (A i₂).hθ0
      rw [expOmega_const_mul] at h1
      rw [← expOmega_const_mul] at h2
      dsimp only [E, θ₂, a, t, s, h₂] at h1 h2 ⊢; linarith only [h1, h2]
    linarith
  -- Also E ≤ D + θ₂ * C (since h₂ ≥ t).
  have hE_le : E ≤ D + θ₂ * C := by
    have hz_mono : expMax A (fun z => max (z - h₂) 0) rest h₂ ≤
        expMax A (fun z => max (z - t) 0) rest t := by
      rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
      set z0 := rest.fold max 0 (altVal A ω)
      have e1 : rest.fold max h₂ (altVal A ω) = max h₂ z0 := by
        rw [show h₂ = max 0 h₂ from (max_eq_right (le_trans (A i₂).hl (A i₂).hlh)).symm, fold_max_comm_init]
        dsimp only [z0]; rw [max_eq_right (le_trans (A i₂).hl (A i₂).hlh), max_comm]
      have e2 : rest.fold max t (altVal A ω) = max t z0 := by
        rw [show t = max 0 t from (max_eq_right (A i₂).μ_nonneg).symm, fold_max_comm_init]
        dsimp only [z0]; rw [max_eq_right (A i₂).μ_nonneg, max_comm]
      rw [e1, e2]
      by_cases hh : h₂ ≤ z0
      · rw [max_eq_right hh, max_eq_right (le_trans (A i₂).μ_le_h hh)]
        exact max_le_max (by linarith [(A i₂).μ_le_h]) le_rfl
      · push Not at hh; rw [max_eq_left (le_of_lt hh), max_eq_right (by linarith : h₂ - h₂ ≤ 0)]
        exact le_max_right _ _
    dsimp only [E, D, C, C₀, C_Z]
    have h1 := mul_le_mul_of_nonneg_left hz_mono ha_nn
    have h2 : a * expMax A (fun z => max (z - h₂) 0) rest h₂ ≤
        a * (t - s) + a * expMax A (fun z => max (z - t) 0) rest t := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hθ₂_0
    linarith
  -- Branches that close at once: θ₂ ≥ 1/3 OR h₂ > h₁ (D = 0) OR v₁(h₂) < B_Z!
  by_cases hθ3 : (1 : ℝ) / 3 ≤ θ₂
  · have h := three_minus_theta2_bound hθ₂_1 hBCE
    have hden : 0 < 3 - θ₂ := by linarith
    have hfrac : (1003 : ℝ) / 3000 * Δ ≤ Δ / (3 - θ₂) := by rw [le_div_iff₀ hden]; nlinarith
    rcases le_max_iff.mp (le_trans hfrac h) with hB | hCE
    · exact ⟨pS1, hpS1_nn, le_trans hB hS1⟩
    · rcases le_max_iff.mp hCE with hC | hE
      · exact ⟨pS2, hpS2_nn, le_trans hC hS2⟩
      · exact ⟨pS5, hpS5_nn, le_trans hE hS5⟩
  push Not at hθ3
  by_cases hh21 : (A i₁).h < h₂
  · have hD0 : D = 0 := by dsimp only [D]; rw [(A i₁).infoVal_eq_above_h (le_of_lt hh21), mul_zero]
    have hBC : Δ ≤ B + C := by linarith
    by_cases hB_big : C ≤ B
    · exact ⟨pS1, hpS1_nn, le_trans (by linarith) hS1⟩
    · exact ⟨pS2, hpS2_nn, le_trans (by linarith) hS2⟩
  push Not at hh21
  have hBZ_le_B : B_Z ≤ B := by
    rw [hB_eq_m, expMax_peel A _ (Finset.univ.erase i₁) m hi₂_er1]
    unfold BinAlt.exp; dsimp only
    have h1 : B_Z ≤ expMax A (fun x => max (x - m) 0) rest (max m (A i₂).h) := by
      dsimp only [B_Z]; rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
      exact max_le_max (sub_le_sub_right (fold_max_mono_init rest (le_max_left _ _) _) m) le_rfl
    have h2 : B_Z ≤ expMax A (fun x => max (x - m) 0) rest (max m (A i₂).l) := by
      dsimp only [B_Z]; rw [expMax_eq_expOmega, expMax_eq_expOmega]; apply expOmega_mono; intro ω
      exact max_le_max (sub_le_sub_right (fold_max_mono_init rest (le_max_left _ _) _) m) le_rfl
    nlinarith [hθ₂_0, (A i₂).one_sub_θ_nonneg]
  by_cases hD_lt : (A i₁).infoVal h₂ < B_Z
  · have hD_le : D ≤ θ₂ * B := le_trans (by dsimp only [D]; exact mul_le_mul_of_nonneg_left (le_of_lt hD_lt) hθ₂_0)
      (mul_le_mul_of_nonneg_left hBZ_le_B hθ₂_0)
    have hdecomp : Δ ≤ B + C + D := by linarith
    have h25 : (2 : ℝ) / 5 * Δ ≤ max B C := two_fifths_of_D_lt_theta2_B (by linarith) hB_nn hdecomp hD_le
    have hle : (1003 : ℝ) / 3000 * Δ ≤ max B C := le_trans (by linarith) h25
    rcases le_max_iff.mp hle with hB | hC
    · exact ⟨pS1, hpS1_nn, le_trans hB hS1⟩
    · exact ⟨pS2, hpS2_nn, le_trans hC hS2⟩
  -- Now B_Z ≤ v₁(h₂), so Scheme S₄ achieves optRev ≥ D + (1 - θ₂) * B_Z!
  push Not at hD_lt
  -- Scheme S₄ (free-2 + report-1-at-h₂ + reserve-for-rest): optRev ≥ D + (1 - θ₂) * B_Z!
  let pS4 : Fin n → ℝ := fun i =>
    if i = i₂ then 0 else if i = i₁ then (A i₁).infoVal h₂ else (A i).expExcess m
  have hpS4_nn : ∀ i, 0 ≤ pS4 i := fun i => by
    dsimp only [pS4]; split_ifs; exact le_rfl; exact (A i₁).infoVal_nonneg h₂; exact (A i).expExcess_nonneg m
  have hS4_of_gt : m < h₂ → D + (1 - θ₂) * B_Z ≤ optRev A pS4 Finset.univ 0 := by
    intro h2m
    have hpeel := optRev_ge_free_first A pS4 Finset.univ 0 (Finset.mem_univ i₂) (by simp [pS4])
    have her : Finset.univ.erase i₂ = insert i₁ rest := by
      ext i; simp only [rest, mem_erase, mem_insert, mem_univ, and_true]
      by_cases h1 : i = i₁
      · subst h1; simp [hne12]
      · by_cases h2 : i = i₂
        · subst h2; simp [hne12.symm]
        · simp [h1, h2]
    have hμ_r : ∀ i ∈ rest, (A i).μ ≤ m := fun i hi => le_trans (hμ₂ i hi) htm
    have hp_r : ∀ i ∈ rest, pS4 i = (A i).expExcess m := fun i hi => by
      simp [pS4, Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
    have hhigh := optRev_S4_at_h2_ge_p1 A pS4 i₁ rest h₂ hi₁_not_rest (by simp [pS4, hne12]) hμ_r hp_r
    rw [max_eq_right (le_of_lt h2m)] at hhigh
    have hlow := optRev_S4_le_m_ge_BZ A pS4 i₁ rest (max 0 (A i₂).l) hi₁_not_rest
      (le_max_left _ _) (max_le (A i₁).μ_nonneg (le_trans (A i₂).l_le_μ htm))
      (by simp [pS4, hne12]; exact (A i₁).infoVal_nonneg h₂)
      (by simp [pS4, hne12]; exact hD_lt) hμ_r hp_r
    refine le_trans ?_ hpeel
    rw [her]; unfold BinAlt.exp; dsimp only
    rw [max_eq_right (le_trans (A i₂).hl (A i₂).hlh)]
    simp only [pS4, hne12, ↓reduceIte] at hhigh
    dsimp only [D, θ₂, h₂, B_Z, m]; nlinarith only [hθ₂_0, (A i₂).one_sub_θ_nonneg, hhigh, hlow]
  have hS4_of_le : h₂ ≤ m → D + (1 - θ₂) * B_Z ≤ optRev A pS4 Finset.univ 0 := by
    intro h2m
    have hpeel := optRev_ge_free_first A pS4 Finset.univ 0 (Finset.mem_univ i₂) (by simp [pS4])
    have her : Finset.univ.erase i₂ = insert i₁ rest := by
      ext i; simp only [rest, mem_erase, mem_insert, mem_univ, and_true]
      by_cases h1 : i = i₁
      · subst h1; simp [hne12]
      · by_cases h2 : i = i₂
        · subst h2; simp [hne12.symm]
        · simp [h1, h2]
    have hμ_r : ∀ i ∈ rest, (A i).μ ≤ m := fun i hi => le_trans (hμ₂ i hi) htm
    have hp_r : ∀ i ∈ rest, pS4 i = (A i).expExcess m := fun i hi => by
      simp [pS4, Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
    have hlow := optRev_S4_le_m_ge_BZ A pS4 i₁ rest (max 0 (A i₂).l) hi₁_not_rest
      (le_max_left _ _) (max_le (A i₁).μ_nonneg (le_trans (A i₂).l_le_μ htm))
      (by simp [pS4, hne12]; exact (A i₁).infoVal_nonneg h₂)
      (by simp [pS4, hne12]; exact hD_lt) hμ_r hp_r
    have hhigh := optRev_S4_ge_p1_of_le_m A pS4 i₁ rest h₂ (max 0 h₂) hi₁_not_rest
      (le_max_right _ _) (max_le (A i₁).μ_nonneg h2m)
      (by simp [pS4, hne12]) hμ_r hp_r
    refine le_trans ?_ hpeel
    rw [her]; unfold BinAlt.exp; dsimp only
    rw [max_eq_right (le_trans (A i₂).hl (A i₂).hlh)]
    rw [max_eq_right (le_trans (A i₂).hl (A i₂).hlh)] at hhigh
    simp only [pS4, hne12, ↓reduceIte] at hhigh
    dsimp only [D, θ₂, h₂, B_Z, m]; nlinarith only [hθ₂_0, (A i₂).one_sub_θ_nonneg, hhigh, hlow]
  have hS4 : D + (1 - θ₂) * B_Z ≤ optRev A pS4 Finset.univ 0 := by
    by_cases h : h₂ ≤ m
    · exact hS4_of_le h
    · exact hS4_of_gt (lt_of_not_ge h)
  -- Now finish via `gt_one_third_algebraic`!
  set B₂ := θ₂ * max (h₂ - m) 0
  have hB₂_nn : 0 ≤ B₂ := mul_nonneg hθ₂_0 (le_max_right _ _)
  have hB_le_sum : B ≤ B₂ + B_Z := by
    rw [hB_eq_m, expMax_peel A _ (Finset.univ.erase i₁) m hi₂_er1]
    unfold BinAlt.exp; dsimp only
    have hl_le : (A i₂).l ≤ m := le_trans (A i₂).l_le_μ htm
    rw [max_eq_left hl_le]
    have hh_le : expMax A (fun x => max (x - m) 0) rest (max m h₂) ≤ max (h₂ - m) 0 + B_Z := by
      dsimp only [B_Z]; rw [expMax_eq_expOmega, expMax_eq_expOmega,
        ← expOmega_const A (max (h₂ - m) 0), ← expOmega_add]
      apply expOmega_mono; intro ω
      have hcomm : rest.fold max (max m h₂) (altVal A ω) = max h₂ (rest.fold max m (altVal A ω)) :=
        fold_max_comm_init rest h₂ m (altVal A ω)
      rw [hcomm]
      set z := rest.fold max m (altVal A ω)
      by_cases hz_h : h₂ ≤ z
      · rw [max_eq_right hz_h]
        exact le_add_of_nonneg_left (le_max_right _ _)
      · push Not at hz_h; rw [max_eq_left (le_of_lt hz_h)]
        exact le_add_of_nonneg_right (le_max_right _ _)
    dsimp only [B₂]; nlinarith only [hθ₂_0, (A i₂).one_sub_θ_nonneg, hh_le]
  by_cases h2m : h₂ ≤ m
  · have hBZ_eq : B_Z = B := by
      rw [hB_eq_m, expMax_peel A _ (Finset.univ.erase i₁) m hi₂_er1]
      unfold BinAlt.exp; dsimp only
      rw [max_eq_left h2m, max_eq_left (le_trans (A i₂).hlh h2m)]
      ring
    have hdecomp : Δ ≤ B + C + D := by linarith
    have h25 : (2 : ℝ) / 5 * Δ ≤ max B (max C (D + (1 - θ₂) * B_Z)) := by
      rw [hBZ_eq] at *
      exact two_fifths_of_h2_le_m (by linarith) hB_nn hdecomp le_rfl
    have hle : (1003 : ℝ) / 3000 * Δ ≤ max B (max C (D + (1 - θ₂) * B_Z)) := le_trans (by linarith) h25
    rcases le_max_iff.mp hle with hB | hCR
    · exact ⟨pS1, hpS1_nn, le_trans hB hS1⟩
    · rcases le_max_iff.mp hCR with hC | hR
      · exact ⟨pS2, hpS2_nn, le_trans hC hS2⟩
      · exact ⟨pS4, hpS4_nn, le_trans hR hS4⟩
  push Not at h2m
  -- Remaining corner: t > s, θ₂ < 1/3, m < h₂ ≤ h₁, v₁(h₂) ≥ B_Z!
  have hB₂_eq : B₂ = θ₂ * (h₂ - m) := by dsimp only [B₂]; rw [max_eq_left (by linarith)]
  have hB₂D_eq : B₂ + D = a * θ₂ * (h₂ - s) := by
    rw [hB₂_eq]; dsimp only [D]
    rw [(A i₁).infoVal_eq_mid_high (le_of_lt h2m) hh21]
    dsimp only [m, a, s]; unfold BinAlt.μ; ring
  -- Scheme S₈(s)
  let pS8s : Fin n → ℝ := fun i =>
    if i = i₁ then 0 else if i = i₂ then (A i₂).infoVal s else big
  have hpS8s_nn : ∀ i, 0 ≤ pS8s i := fun i => by
    dsimp only [pS8s]; split_ifs; exact le_rfl; exact (A i₂).infoVal_nonneg s; exact hbig_nn
  set F_s := a * (A i₂).infoVal s
  have hS8s : F_s ≤ optRev A pS8s Finset.univ 0 := by
    have hpeel := optRev_ge_free_first A pS8s Finset.univ 0 (Finset.mem_univ i₁) (by simp [pS8s])
    have hu₂ : stopPayoff A (Finset.univ.erase i₁) (max 0 s) ≤
        (A i₂).exp (fun v => max (max 0 s) v) - pS8s i₂ := by
      rw [max_eq_right (A i₁).hl]
      have hstop_eq : stopPayoff A (Finset.univ.erase i₁) s = t :=
        le_antisymm
          (stopPayoff_le A (le_of_lt hts) (fun i hi => hmax₂ i hi))
          (μ_le_stopPayoff A hi₂_er1 s)
      rw [hstop_eq]
      simp only [pS8s, hne12.symm, ↓reduceIte]
      unfold BinAlt.infoVal
      rw [max_eq_left (le_of_lt hts)]
      have hcomm : (A i₂).exp (fun v => max s v) = (A i₂).exp (fun v => max v s) := by
        unfold BinAlt.exp; dsimp only; rw [max_comm s (A i₂).h, max_comm s (A i₂).l]
      linarith
    have hsub := optRev_ge_single_inf A pS8s (Finset.univ.erase i₁) (max 0 s) M i₂ hi₂_er1
      (le_max_left _ _) (max_le hM_nn (le_trans (A i₁).hlh (hh_all i₁ (Finset.mem_univ _))))
      (fun i _ => hpS8s_nn i) (fun i _ => hh_all i (Finset.mem_univ _))
      (fun i hi h2 => by simp [pS8s, Finset.ne_of_mem_erase hi, h2, hbig_gt]) hu₂
    refine le_trans ?_ hpeel
    unfold BinAlt.exp; dsimp only
    have hm1 := mul_le_mul_of_nonneg_left hsub ha_nn
    have hm2 := mul_nonneg (A i₁).hθ0 (optRev_nonneg A pS8s (Finset.univ.erase i₁) (max 0 (A i₁).h))
    simp [pS8s, hne12.symm] at hm1
    dsimp only [F_s]; linarith
  -- If l₂ > s, then B₂ + D ≤ C₀, contradicting gt_one_third_algebraic!
  by_cases hl2_gt : s < (A i₂).l
  · have hB₂D_le : B₂ + D ≤ C₀ := by
      rw [hB₂D_eq]; dsimp only [C₀]
      have : θ₂ * (h₂ - s) ≤ t - s := by dsimp only [t]; unfold BinAlt.μ; nlinarith [(A i₂).one_sub_θ_nonneg]
      nlinarith [ha_nn]
    have hres := gt_one_third_algebraic (Δ := Δ) (B := B) (B₂ := B₂) (B_Z := B_Z)
      (C₀ := C₀) (C_Z := C_Z) (D := D) (E := E) (R₄ := D + (1 - θ₂) * B_Z)
      (F_s := F_s) (F_mid := 0) (θ₂ := θ₂) (q_G_good := 0) (q_gt_2t := 0) (q_gt_h2 := 0)
      hΔ_nn hB_nn hBZ_nn hC₀_nn hC_Z_nn hD_nn hθ₂_0 hθ₂_1 le_rfl hBZ_le_B hB_le_sum hBCE hE_le
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hθ3, le_rfl, Or.inl hB₂D_le⟩))))
    rcases le_max_iff.mp hres with h1 | hrest
    · exact ⟨pS1, hpS1_nn, le_trans h1 hS1⟩
    · rcases le_max_iff.mp hrest with h2 | hrest
      · exact ⟨pS2, hpS2_nn, le_trans h2 hS2⟩
      · rcases le_max_iff.mp hrest with h3 | hrest
        · exact ⟨pS4, hpS4_nn, le_trans h3 hS4⟩
        · rcases le_max_iff.mp hrest with h4 | hrest
          · exact ⟨pS5, hpS5_nn, le_trans h4 hS5⟩
          · rcases le_max_iff.mp hrest with h5 | h6
            · exact ⟨pS8s, hpS8s_nn, le_trans h5 hS8s⟩
            · exact ⟨pS8s, hpS8s_nn, le_trans h6 (optRev_nonneg _ _ _ _)⟩
  push Not at hl2_gt
  -- Now l₂ ≤ s < t < m < h₂ ≤ h₁ and θ₂ < 1/3! Define S₈(r_mid).
  set r_mid := (s + t) / 2
  set r_hi := min (2 * t - s) h₂
  have hrm_gt_s : s < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt_t : r_mid < t := by dsimp only [r_mid]; linarith
  have hrhi_ge_t : t ≤ r_hi := le_min (by linarith) (A i₂).μ_le_h
  have hrhi_le_h2 : r_hi ≤ h₂ := min_le_right _ _
  have hrhi_le_2ts : r_hi ≤ 2 * t - s := min_le_left _ _
  let I_free : Finset (Fin n) := rest.filter (fun i => (A i).h ≤ r_hi ∨ r_mid ≤ (A i).l)
  let pS8m : Fin n → ℝ := fun i =>
    if i = i₁ then 0 else if i ∈ I_free then 0 else if i = i₂ then (A i₂).infoVal r_mid else big
  have hpS8m_nn : ∀ i, 0 ≤ pS8m i := fun i => by
    dsimp only [pS8m]; split_ifs; exact le_rfl; exact le_rfl; exact (A i₂).infoVal_nonneg r_mid; exact hbig_nn
  -- Event G ∩ Badᶜ: some i ∈ I_free lands in [r_mid, r_hi], and no i ∈ rest lands above r_hi!
  let G_good (ω : Fin n → Bool) : Prop :=
    (∃ i ∈ I_free, r_mid ≤ altVal A ω i ∧ altVal A ω i ≤ r_hi) ∧
    (∀ i ∈ rest, altVal A ω i ≤ r_hi)
  classical
  set q_good := expOmega A (fun ω => if G_good ω then 1 else 0)
  set F_mid := a * (A i₂).infoVal r_mid * q_good
  have hS8m : F_mid ≤ optRev A pS8m Finset.univ 0 := by
    let F_all := insert i₁ I_free
    have hfree_all : ∀ i ∈ F_all, pS8m i = 0 := by
      intro i hi; dsimp only [pS8m]
      rcases Finset.mem_insert.mp hi with rfl | hif
      · simp
      · have hne1 : i ≠ i₁ := fun h => hi₁_not_rest (h ▸ (Finset.mem_filter.mp hif).1)
        simp [hne1, hif]
    have hpeel := optRev_ge_free_set A pS8m F_all Finset.univ 0 (Finset.subset_univ _) hfree_all
    refine le_trans ?_ hpeel
    -- Peel i₁ out of F_all using optOmega product inequality: on ω i₁ = false ∧ G_good ω, optRev ≥ v₂(r_mid)!
    have hpt : ∀ ω : Fin n → Bool,
        (if ω i₁ = false ∧ G_good ω then (A i₂).infoVal r_mid else 0) ≤
        optRev A pS8m (Finset.univ \ F_all) (F_all.fold max 0 (altVal A ω)) := by
      intro ω
      split_ifs with hcond
      · obtain ⟨hω1, ⟨⟨iw, hiw, hwl, hwh⟩, hbad⟩⟩ := hcond
        set b := F_all.fold max 0 (altVal A ω)
        have hb_ge_rm : r_mid ≤ b := le_trans hwl (fold_max_ge_mem F_all 0 (altVal A ω) (Finset.mem_insert_of_mem hiw))
        have hb_le_rhi : b ≤ r_hi := fold_max_le F_all 0 r_hi (altVal A ω)
          (le_trans (A i₂).μ_nonneg hrhi_ge_t) (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hif
            · unfold altVal; simp only [hω1, Bool.false_eq_true, ↓reduceIte]; linarith
            · exact hbad i (Finset.mem_filter.mp hif).1)
        have hv2_ge : (A i₂).infoVal r_mid ≤ (A i₂).infoVal b := by
          by_cases hbt : b ≤ t
          · rw [(A i₂).infoVal_eq_low_mid (le_trans hl2_gt (le_trans (le_of_lt hrm_gt_s) hb_ge_rm)) hbt,
              (A i₂).infoVal_eq_low_mid (le_trans hl2_gt (le_of_lt hrm_gt_s)) (le_of_lt hrm_lt_t)]
            nlinarith [(A i₂).one_sub_θ_nonneg]
          · push Not at hbt
            rw [(A i₂).infoVal_eq_mid_high (le_of_lt hbt) (le_trans hb_le_rhi hrhi_le_h2),
              (A i₂).infoVal_eq_low_mid (le_trans hl2_gt (le_of_lt hrm_gt_s)) (le_of_lt hrm_lt_t)]
            have ht_eq : (1 - θ₂) * (t - (A i₂).l) = θ₂ * (h₂ - t) := by
              dsimp only [t, h₂]; unfold BinAlt.μ; ring
            dsimp only [r_mid] at *; nlinarith [hθ3]
        have hi₂_in : i₂ ∈ Finset.univ \ F_all := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hne12 h1.symm
          · exact hi₂_not_rest (Finset.mem_filter.mp h2).1⟩
        have hstop_eq : stopPayoff A (Finset.univ \ F_all) b = max b t :=
          le_antisymm
            (stopPayoff_le A (le_max_left _ _) (fun i hi => by
              have hnot := (Finset.mem_sdiff.mp hi).2
              have hne1 : i ≠ i₁ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
              exact le_trans (hmax₂ i (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ i⟩)) (le_max_right _ _)))
            (max_le (le_stopPayoff _ _ _) (μ_le_stopPayoff A hi₂_in b))
        have hu₂ : stopPayoff A (Finset.univ \ F_all) b ≤ (A i₂).exp (fun v => max b v) - pS8m i₂ := by
          rw [hstop_eq]
          have hp2_eq : pS8m i₂ = (A i₂).infoVal r_mid := by
            dsimp only [pS8m]; simp [hne12.symm, show i₂ ∉ I_free from fun h => hi₂_not_rest (Finset.mem_filter.mp h).1]
          rw [hp2_eq]; unfold BinAlt.infoVal at hv2_ge ⊢
          have hcomm : (A i₂).exp (fun v => max b v) = (A i₂).exp (fun v => max v b) := by
            unfold BinAlt.exp; dsimp only; rw [max_comm b (A i₂).h, max_comm b (A i₂).l]
          have hmt : max (A i₂).μ b = max b t := max_comm t b
          linarith only [hv2_ge, hcomm, hmt]
        have hp2_eq : pS8m i₂ = (A i₂).infoVal r_mid := by
          dsimp only [pS8m]; simp [hne12.symm, show i₂ ∉ I_free from fun h => hi₂_not_rest (Finset.mem_filter.mp h).1]
        have hrev := optRev_ge_single_inf A pS8m (Finset.univ \ F_all) b M i₂ hi₂_in
          (fold_max_ge_init F_all 0 _) (le_trans hb_le_rhi (le_trans hrhi_le_h2 (hh_all i₂ (Finset.mem_univ _))))
          (fun i _ => hpS8m_nn i) (fun i _ => hh_all i (Finset.mem_univ _))
          (fun i hi h2 => by
            have hnot := (Finset.mem_sdiff.mp hi).2
            have hne1 : i ≠ i₁ := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
            have hnotf : i ∉ I_free := fun h => hnot (Finset.mem_insert_of_mem h)
            simp [pS8m, hne1, hnotf, h2, hbig_gt]) hu₂
        rwa [hp2_eq] at hrev
      · exact optRev_nonneg _ _ _ _
    have hindep : F_mid = expOmega A (fun ω => if ω i₁ = false ∧ G_good ω then (A i₂).infoVal r_mid else 0) := by
      -- Factorization because G_good depends only on rest (disjoint from {i₁})!
      unfold expOmega
      have hsplit : ∀ g : (Fin n → Bool) → ℝ,
          ∑ ω : Fin n → Bool, g ω =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = true), g ω +
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = false), g ω := by
        intro g; rw [← Finset.sum_union]
        · congr 1; ext ω; simp
        · rw [Finset.disjoint_filter]; intro ω _ h1 h2; simp [h1] at h2
      let Q (ω : Fin n → Bool) : ℝ := ∏ i ∈ Finset.univ.erase i₁, if ω i then (A i).θ else 1 - (A i).θ
      have hPt : ∀ ω : Fin n → Bool, ω i₁ = true → prodProb A ω = (A i₁).θ * Q ω := by
        intro ω hω; unfold prodProb Q
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), hω]; simp
      have hPf : ∀ ω : Fin n → Bool, ω i₁ = false → prodProb A ω = a * Q ω := by
        intro ω hω; unfold prodProb Q; dsimp only [a]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), hω]; simp
      have hG_upd : ∀ ω : Fin n → Bool, ∀ b : Bool, G_good (Function.update ω i₁ b) ↔ G_good ω := by
        intro ω b; unfold G_good
        have hval : ∀ i ∈ rest, altVal A (Function.update ω i₁ b) i = altVal A ω i := fun i hi => by
          unfold altVal; rw [Function.update_of_ne (fun h => hi₁_not_rest (by rwa [← h]))]
        constructor <;> rintro ⟨⟨iw, hiw, h1, h2⟩, hb⟩
        · exact ⟨⟨iw, hiw, by rw [← hval iw (Finset.mem_filter.mp hiw).1]; exact h1,
            by rw [← hval iw (Finset.mem_filter.mp hiw).1]; exact h2⟩,
            fun i hi => by rw [← hval i hi]; exact hb i hi⟩
        · exact ⟨⟨iw, hiw, by rw [hval iw (Finset.mem_filter.mp hiw).1]; exact h1,
            by rw [hval iw (Finset.mem_filter.mp hiw).1]; exact h2⟩,
            fun i hi => by rw [hval i hi]; exact hb i hi⟩
      have hQ_upd : ∀ ω : Fin n → Bool, ∀ b : Bool, Q (Function.update ω i₁ b) = Q ω := by
        intro ω b; unfold Q; apply Finset.prod_congr rfl; intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hq_eq : q_good = ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = false),
          Q ω * (if G_good ω then 1 else 0) := by
        dsimp only [q_good]; unfold expOmega; rw [hsplit]
        have hswap : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = true),
              prodProb A ω * (if G_good ω then 1 else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = false),
              (A i₁).θ * (Q ω * (if G_good ω then 1 else 0)) := by
          apply Finset.sum_bij (fun ω _ => Function.update ω i₁ false)
          · intro ω _; simp
          · intro ω₁ h₁ ω₂ h₂ heq; simp only [mem_filter, mem_univ, true_and] at h₁ h₂
            ext i; by_cases hi : i = i₁
            · subst hi; rw [h₁, h₂]
            · simpa [Function.update_of_ne hi] using congr_fun heq i
          · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
            exact ⟨Function.update ω i₁ true, by simp, by
              ext i; by_cases hi : i = i₁; subst hi; simp [hω]; simp [Function.update_of_ne hi]⟩
          · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
            rw [hPt ω hω, hQ_upd ω false]; simp only [hG_upd ω false]; ring
        have hfls : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = false),
              prodProb A ω * (if G_good ω then 1 else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = false),
              a * (Q ω * (if G_good ω then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω
          rw [hPf ω hω]; ring
        rw [hswap, hfls, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ω _; dsimp only [a]; ring
      rw [hsplit]
      have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool => ω i₁ = true),
          prodProb A ω * (if ω i₁ = false ∧ G_good ω then (A i₂).infoVal r_mid else 0) = 0 :=
        Finset.sum_eq_zero (fun ω hω => by simp only [mem_filter, mem_univ, true_and] at hω; simp [hω])
      rw [hzero, zero_add]
      dsimp only [F_mid]; rw [hq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      rw [hPf ω hω]; by_cases hg : G_good ω <;> simp [hω, hg] <;> ring
    exact le_trans (le_of_eq hindep) (Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (prodProb_nonneg A ω)))
  -- Compute exact identities for F_s and a * v₂(r_mid) when l₂ ≤ s!
  have hFs_eq : B₂ + D - C₀ ≤ F_s := by
    rw [hB₂D_eq]; dsimp only [F_s, C₀]
    rw [(A i₂).infoVal_eq_low_mid hl2_gt (le_of_lt hts)]
    have hμ2 : t = θ₂ * h₂ + (1 - θ₂) * (A i₂).l := rfl
    nlinarith [ha_nn]
  have hFm_eq : ((B₂ + D) - (1 + θ₂) / 2 * C₀) * q_good ≤ F_mid := by
    rw [hB₂D_eq]; dsimp only [F_mid, C₀]
    rw [(A i₂).infoVal_eq_low_mid (le_trans hl2_gt (le_of_lt hrm_gt_s)) (le_of_lt hrm_lt_t)]
    have hq_nn : 0 ≤ q_good := expOmega_nonneg A (fun _ => by split_ifs <;> norm_num)
    have hlin : (1 - θ₂) * (r_mid - (A i₂).l) = θ₂ * (h₂ - s) - (1 + θ₂) / 2 * (t - s) := by
      dsimp only [r_mid, t, h₂]; unfold BinAlt.μ; ring
    rw [hlin]; nlinarith [ha_nn, hq_nn]
  -- Define q_gt_2t and q_gt_h2 and prove the pointwise E[v₁(Z)] bound!
  set q_gt_2t := expOmega A (fun ω => if 2 * t - s < rest.fold max 0 (altVal A ω) then 1 else 0)
  set q_gt_h2 := expOmega A (fun ω => if h₂ < rest.fold max 0 (altVal A ω) then 1 else 0)
  have hgt2t : q_gt_2t * C₀ ≤ C_Z := by
    dsimp only [q_gt_2t, C₀, C_Z]
    rw [expMax_eq_expOmega]
    have hpt := expOmega_mono A (f := fun ω => (if 2 * t - s < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (t - s))
      (g := fun ω => max (rest.fold max t (altVal A ω) - t) 0) (fun ω => by
        split_ifs with hgt
        · rw [one_mul]; have hle := fold_max_mono_init rest (A i₂).μ_nonneg (altVal A ω)
          exact le_trans (by linarith only [hgt, hle]) (le_max_left _ _)
        · rw [zero_mul]; exact le_max_right _ _)
    have hsum : expOmega A (fun ω => (if 2 * t - s < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (t - s)) =
        expOmega A (fun ω => if 2 * t - s < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (t - s) := by
      unfold expOmega; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [hsum] at hpt
    have hm := mul_le_mul_of_nonneg_left hpt ha_nn
    linarith only [hm]
  have hgth2 : q_gt_h2 * B₂ ≤ θ₂ * B_Z := by
    rw [hB₂_eq]; dsimp only [q_gt_h2, B_Z]
    rw [expMax_eq_expOmega]
    have hpt : expOmega A (fun ω => (if h₂ < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (h₂ - m)) ≤
        expOmega A (fun ω => max (rest.fold max m (altVal A ω) - m) 0) := by
      apply expOmega_mono; intro ω
      split_ifs with hgt
      · rw [one_mul]; have hle := fold_max_mono_init rest (A i₁).μ_nonneg (altVal A ω)
        exact le_trans (by linarith only [hgt, hle]) (le_max_left _ _)
      · rw [zero_mul]; exact le_max_right _ _
    have hsum : expOmega A (fun ω => (if h₂ < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (h₂ - m)) =
        expOmega A (fun ω => if h₂ < rest.fold max 0 (altVal A ω) then (1 : ℝ) else 0) * (h₂ - m) := by
      unfold expOmega; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [hsum] at hpt
    have hm := mul_le_mul_of_nonneg_left hpt hθ₂_0
    linarith only [hm]
  have hfinal : B₂ > 0 → Δ ≤ B + D + (C₀ / 2) * (1 + q_good) + 2 * C_Z + q_gt_h2 * (D / θ₂) + θ₂ * C_Z := by
    intro hB₂_pos
    have hθ₂_pos : 0 < θ₂ := by by_contra h; push Not at h; have : θ₂ = 0 := le_antisymm h hθ₂_0; rw [hB₂_eq, this] at hB₂_pos; linarith
    rw [hΔ_eq]
    have hA_eq : A_val = expOmega A (fun ω => (A i₂).exp (fun x => (A i₁).infoVal (max x (rest.fold max 0 (altVal A ω))))) := by
      dsimp only [A_val]
      rw [expMax_peel A _ (Finset.univ.erase i₁) 0 hi₂_er1]
      unfold BinAlt.exp; dsimp only
      rw [expMax_eq_expOmega, expMax_eq_expOmega]
      have h1' : ∀ ω, ((Finset.univ.erase i₁).erase i₂).fold max (max 0 (A i₂).h) (altVal A ω) = max (A i₂).h (rest.fold max 0 (altVal A ω)) := by
        intro ω; rw [fold_max_comm_init]
      have h2' : ∀ ω, ((Finset.univ.erase i₁).erase i₂).fold max (max 0 (A i₂).l) (altVal A ω) = max (A i₂).l (rest.fold max 0 (altVal A ω)) := by
        intro ω; rw [fold_max_comm_init]
      unfold expOmega; simp_rw [h1', h2', Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _; ring
    have hA_pt : ∀ ω : Fin n → Bool,
        (A i₂).exp (fun x => (A i₁).infoVal (max x (rest.fold max 0 (altVal A ω)))) ≤
        (C₀ / 2) * (1 + (if G_good ω then 1 else 0)) +
        2 * (a * max (rest.fold max t (altVal A ω) - t) 0) +
        (if h₂ < rest.fold max 0 (altVal A ω) then (A i₁).infoVal h₂ else 0) +
        D + θ₂ * (a * max (rest.fold max t (altVal A ω) - t) 0) := by
      intro ω
      set z := rest.fold max 0 (altVal A ω)
      have hz_le_t : z ≤ rest.fold max t (altVal A ω) := fold_max_mono_init rest (A i₂).μ_nonneg _
      have hh_bd : (A i₁).infoVal (max h₂ z) ≤ (A i₁).infoVal h₂ + a * max (rest.fold max t (altVal A ω) - t) 0 := by
        have hsub := (A i₁).infoVal_sub_le (le_max_left h₂ z)
        have hdiff : max h₂ z - h₂ = max (z - h₂) 0 := by
          by_cases h : h₂ ≤ z
          · rw [max_eq_right h, max_eq_left (by linarith)]
          · push Not at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring
        rw [hdiff] at hsub
        have hm : max (z - h₂) 0 ≤ max (rest.fold max t (altVal A ω) - t) 0 :=
          max_le_max (by linarith only [(A i₂).μ_le_h, hz_le_t]) le_rfl
        have hma := mul_le_mul_of_nonneg_left hm ha_nn
        linarith only [hsub, hma]
      have hl_bd : (A i₁).infoVal (max (A i₂).l z) ≤
          (C₀ / 2) * (1 + (if G_good ω then 1 else 0)) +
          2 * (a * max (rest.fold max t (altVal A ω) - t) 0) +
          (if h₂ < z then (A i₁).infoVal h₂ else 0) := by
        have h1 : (A i₁).infoVal (max (A i₂).l z) ≤ a * max (z - s) 0 := by
          refine le_trans ((A i₁).infoVal_le_linear _) ?_
          apply mul_le_mul_of_nonneg_left _ ha_nn
          have : max (A i₂).l z - s = max ((A i₂).l - s) (z - s) := by
            by_cases h : (A i₂).l ≤ z
            · rw [max_eq_right h, max_eq_right (by linarith)]
            · push Not at h; rw [max_eq_left (le_of_lt h), max_eq_left (by linarith)]
          rw [this]
          exact max_le (max_le (le_trans (by linarith only [hl2_gt] : (A i₂).l - s ≤ 0) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
        by_cases hlt_rm : z < r_mid
        · have hz_le : max (z - s) 0 ≤ (t - s) / 2 := max_le (by dsimp only [r_mid] at hlt_rm; linarith only [hlt_rm]) (by linarith only [hts])
          have hpos_g : (0 : ℝ) ≤ if G_good ω then 1 else 0 := by split_ifs <;> norm_num
          have hpos_h : (0 : ℝ) ≤ if h₂ < z then (A i₁).infoVal h₂ else 0 := by split_ifs; exact (A i₁).infoVal_nonneg h₂; exact le_rfl
          have hpos_e : 0 ≤ a * max (rest.fold max t (altVal A ω) - t) 0 := mul_nonneg ha_nn (le_max_right _ _)
          have hmul := mul_le_mul_of_nonneg_left hz_le ha_nn
          have hcg := mul_nonneg (show 0 ≤ C₀ / 2 by linarith only [hC₀_nn]) hpos_g
          dsimp only [C₀] at hcg ⊢; linarith only [h1, hmul, hcg, hpos_h, hpos_e]
        push Not at hlt_rm
        by_cases hle_rhi : z ≤ r_hi
        · -- Then ω ∈ G_good!
          have hgg : G_good ω := by
            refine ⟨?_, fun i hi => le_trans (fold_max_ge_mem rest 0 (altVal A ω) hi) hle_rhi⟩
            have hne_r : rest.Nonempty := by
              by_contra hemp
              have hz0 : z = 0 := by dsimp only [z]; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.fold_empty]
              linarith only [hz0, hlt_rm, hrm_gt_s, (A i₁).hl]
            have hex : ∃ i ∈ rest, altVal A ω i = z := by
              obtain ⟨iw, hiw, hwm⟩ := Finset.exists_max_image rest (altVal A ω) hne_r
              have hzeq : z = altVal A ω iw := le_antisymm
                (fold_max_le rest 0 (altVal A ω iw) (altVal A ω) (altVal_nonneg A ω iw) hwm)
                (fold_max_ge_mem rest 0 (altVal A ω) hiw)
              exact ⟨iw, hiw, hzeq.symm⟩
            obtain ⟨iw, hiw, hval_eq⟩ := hex
            have hiw_free : iw ∈ I_free := Finset.mem_filter.mpr ⟨hiw, by
              unfold altVal at hval_eq
              by_cases hωi : ω iw = true
              · left; simp only [hωi, ↓reduceIte] at hval_eq; linarith only [hval_eq, hle_rhi]
              · right; simp only [hωi, Bool.false_eq_true, ↓reduceIte] at hval_eq; linarith only [hval_eq, hlt_rm]⟩
            exact ⟨iw, hiw_free, by linarith only [hval_eq, hlt_rm], by linarith only [hval_eq, hle_rhi]⟩
          simp only [hgg, ↓reduceIte]
          have h2 : max (z - s) 0 ≤ (t - s) + max (rest.fold max t (altVal A ω) - t) 0 :=
            max_le (by linarith only [hz_le_t, le_max_left (rest.fold max t (altVal A ω) - t) 0])
              (by linarith only [hts, le_max_right (rest.fold max t (altVal A ω) - t) 0])
          have hpos_h : (0 : ℝ) ≤ if h₂ < z then (A i₁).infoVal h₂ else 0 := by split_ifs; exact (A i₁).infoVal_nonneg h₂; exact le_rfl
          have hpos_e : 0 ≤ a * max (rest.fold max t (altVal A ω) - t) 0 := mul_nonneg ha_nn (le_max_right _ _)
          have hmul := mul_le_mul_of_nonneg_left h2 ha_nn
          dsimp only [C₀]; linarith only [h1, hmul, hpos_h, hpos_e]
        push Not at hle_rhi
        by_cases hgt2 : 2 * t - s < z
        · have h2 : max (z - s) 0 ≤ 2 * max (rest.fold max t (altVal A ω) - t) 0 :=
            max_le (by linarith only [hgt2, hz_le_t, le_max_left (rest.fold max t (altVal A ω) - t) 0])
              (by linarith only [le_max_right (rest.fold max t (altVal A ω) - t) 0])
          have hpos_g : (0 : ℝ) ≤ if G_good ω then 1 else 0 := by split_ifs <;> norm_num
          have hpos_h : (0 : ℝ) ≤ if h₂ < z then (A i₁).infoVal h₂ else 0 := by split_ifs; exact (A i₁).infoVal_nonneg h₂; exact le_rfl
          have hmul := mul_le_mul_of_nonneg_left h2 ha_nn
          have hcg := mul_nonneg (show 0 ≤ C₀ / 2 by linarith only [hC₀_nn]) hpos_g
          linarith only [h1, hmul, hcg, hC₀_nn, hpos_h]
        · push Not at hgt2
          have hgt_h2 : h₂ < z := by
            by_contra hle; push Not at hle
            exact not_le_of_gt hle_rhi (le_min hgt2 hle)
          simp only [hgt_h2, ↓reduceIte]
          have hanti : (A i₁).infoVal (max (A i₂).l z) ≤ (A i₁).infoVal h₂ := by
            rw [max_eq_right (by linarith only [hl2_gt, hrm_gt_s, hlt_rm] : (A i₂).l ≤ z)]
            exact (A i₁).infoVal_antitone_ge_μ (le_of_lt h2m) (le_of_lt hgt_h2)
          have hpos_g : (0 : ℝ) ≤ if G_good ω then 1 else 0 := by split_ifs <;> norm_num
          have hpos_e : 0 ≤ a * max (rest.fold max t (altVal A ω) - t) 0 := mul_nonneg ha_nn (le_max_right _ _)
          have hcg := mul_nonneg (show 0 ≤ C₀ / 2 by linarith only [hC₀_nn]) hpos_g
          linarith only [hanti, hcg, hC₀_nn, hpos_e]
      unfold BinAlt.exp; dsimp only
      have hpos_l : 0 ≤ (C₀ / 2) * (1 + (if G_good ω then 1 else 0)) +
          2 * (a * max (rest.fold max t (altVal A ω) - t) 0) +
          (if h₂ < z then (A i₁).infoVal h₂ else 0) := by
        have hpos_g : (0 : ℝ) ≤ if G_good ω then 1 else 0 := by split_ifs <;> norm_num
        have hpos_h : (0 : ℝ) ≤ if h₂ < z then (A i₁).infoVal h₂ else 0 := by split_ifs; exact (A i₁).infoVal_nonneg h₂; exact le_rfl
        have hpos_e : 0 ≤ a * max (rest.fold max t (altVal A ω) - t) 0 := mul_nonneg ha_nn (le_max_right _ _)
        have hcg := mul_nonneg (show 0 ≤ C₀ / 2 by linarith only [hC₀_nn]) hpos_g
        linarith only [hcg, hC₀_nn, hpos_e, hpos_h]
      have hm1 := mul_le_mul_of_nonneg_left hh_bd hθ₂_0
      have hm2 := mul_le_mul_of_nonneg_left hl_bd (A i₂).one_sub_θ_nonneg
      have hm3 := mul_nonneg hθ₂_0 hpos_l
      dsimp only [D]; linarith only [hm1, hm2, hm3]
    have hsum := expOmega_mono A hA_pt
    rw [← hA_eq] at hsum
    have hdiv : D / θ₂ = (A i₁).infoVal h₂ := by dsimp only [D]; field_simp
    rw [hdiv]
    have hCZ_eq : expOmega A (fun ω => a * max (rest.fold max t (altVal A ω) - t) 0) = C_Z := by
      dsimp only [C_Z]; rw [expMax_eq_expOmega, expOmega_const_mul]
    have hq_h2_eq : expOmega A (fun ω => if h₂ < rest.fold max 0 (altVal A ω) then (A i₁).infoVal h₂ else 0) =
        q_gt_h2 * (A i₁).infoVal h₂ := by
      dsimp only [q_gt_h2]; unfold expOmega; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _
      dsimp only; split_ifs <;> ring
    rw [expOmega_add, expOmega_add, expOmega_add, expOmega_add,
      expOmega_const_mul, expOmega_add, expOmega_const,
      expOmega_const_mul, hCZ_eq, hq_h2_eq, expOmega_const, expOmega_const_mul, hCZ_eq] at hsum
    dsimp only [q_good] at hsum ⊢; linarith
  -- Apply the Lean-verified algebraic closing theorem `gt_one_third_algebraic`!
  have hres := gt_one_third_algebraic (Δ := Δ) (B := B) (B₂ := B₂) (B_Z := B_Z)
    (C₀ := C₀) (C_Z := C_Z) (D := D) (E := E) (R₄ := D + (1 - θ₂) * B_Z)
    (F_s := F_s) (F_mid := F_mid) (θ₂ := θ₂) (q_G_good := q_good)
    (q_gt_2t := q_gt_2t) (q_gt_h2 := q_gt_h2)
    hΔ_nn hB_nn hBZ_nn hC₀_nn hC_Z_nn hD_nn hθ₂_0 hθ₂_1
    (expOmega_nonneg A (fun _ => by split_ifs <;> norm_num))
    hBZ_le_B hB_le_sum hBCE hE_le
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hθ3, le_rfl, Or.inr ⟨hFs_eq, hFm_eq, hgt2t, hgth2, hfinal⟩⟩))))
  rcases le_max_iff.mp hres with h1 | hrest
  · exact ⟨pS1, hpS1_nn, le_trans h1 hS1⟩
  · rcases le_max_iff.mp hrest with h2 | hrest
    · exact ⟨pS2, hpS2_nn, le_trans h2 hS2⟩
    · rcases le_max_iff.mp hrest with h3 | hrest
      · exact ⟨pS4, hpS4_nn, le_trans h3 hS4⟩
      · rcases le_max_iff.mp hrest with h4 | hrest
        · exact ⟨pS5, hpS5_nn, le_trans h4 hS5⟩
        · rcases le_max_iff.mp hrest with h5 | h6
          · exact ⟨pS8s, hpS8s_nn, le_trans h5 hS8s⟩
          · exact ⟨pS8m, hpS8m_nn, le_trans h6 hS8m⟩

/-- Direct answer to the open question in `arXiv:2610.34369v1`: for every `n ≥ 2`
and every family of independent nonnegative binary priors with `Δ > 0`, there is a
nonnegative static fee vector capturing strictly more than `Δ / 3`. -/
theorem static_pricing_strictly_gt_one_third
    {n : ℕ} (hn : 2 ≤ n) (A : Fin n → BinAlt) (hΔ : 0 < infoSurplus A) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧
      infoSurplus A / 3 < optRev A p Finset.univ 0 := by
  obtain ⟨p, hp, hrev⟩ := static_pricing_gt_one_third hn A
  exact ⟨p, hp, by linarith⟩

end TopTheorem

#print axioms StaticPricingBinary.static_pricing_gt_one_third
#print axioms StaticPricingBinary.static_pricing_strictly_gt_one_third
#print axioms StaticPricingBinary.optUtil_le_capped_with_one
#print axioms StaticPricingBinary.reserve_optRev_ge_expMax
#print axioms StaticPricingBinary.optUtil_with_one_ge_m
#print axioms StaticPricingBinary.optRev_with_one_gt_m
#print axioms StaticPricingBinary.optRev_with_one_eq_m_of_lt
#print axioms StaticPricingBinary.infoVal_cond_x2_le_C_E
#print axioms StaticPricingBinary.three_minus_theta2_bound
#print axioms StaticPricingBinary.two_fifths_outside_corner
#print axioms StaticPricingBinary.optRev_ge_free_set
#print axioms StaticPricingBinary.optRev_ge_single_inf
#print axioms StaticPricingBinary.gt_one_third_algebraic

end StaticPricingBinary
