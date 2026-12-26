/-
Ray Chaudhury, Garg, Sharma, and Song (2026), "Equilibrium Pricing in Oligopolistic Data Markets",
arXiv:2608.14018v1, Section 5.1, p. 13: "If B_j is small for all j, then each seller's pricing
strategy is sparse, i.e., involving only a few shards. We leave proving an upper bound on |B_j| as
an interesting open problem."

Definitions word for word those of Main.lean (c8bea80a).

1. `card_le_buyers` (upper bound): if no price of seller j exceeds the money left of any buyer who
   still has money when reaching it, and seller j can earn something, then |B_j| <= n, the number
   of buyers. `buyers_bound_sharp`: n is reached, at a Lemma 2 equilibrium, for every n >= 1.
2. `card_le_one_of_affordable`: if every buyer can pay every price of seller j in full, |B_j| <= 1.
3. `every_equilibrium_full`: for every K >= 2 there is a market with TWO buyers and TWO sellers,
   K prices each, positive values, every price strictly below every buyer's budget, no ties, such
   that Lemma 2 equilibria exist and in EVERY one of them BOTH sellers use ALL K prices, so
   |B_1| = |B_2| = K. No stretch is flat: what the second buyer would pay falls strictly from
   each price to the next higher one (the other seller undercuts), what the first buyer pays rises.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators
open Classical

noncomputable section

namespace OligopolisticEvery

/-- Discretized PLC data market (Section 5, pp. 9-12). -/
structure Market (n m : ℕ) (menuSize : Fin m → ℕ) where
  budget : Fin n → ℝ
  tau : Fin n → Fin m → ℝ
  price : (j : Fin m) → Fin (menuSize j) → ℝ

/-- Validity conditions: nonnegative budgets and values, positive strictly increasing prices,
    and nonempty menus. -/
def ValidMarket {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize) : Prop :=
  (∀ i, 0 ≤ M.budget i) ∧
  (∀ i j, 0 ≤ M.tau i j) ∧
  (∀ j, 0 < menuSize j) ∧
  (∀ j k, 0 < M.price j k) ∧
  (∀ j, StrictMono (M.price j))

/-- Strategy profile `ℓ_j ∈ Δ_{m_j}` (shard lengths summing to 1). -/
def StrategyProfile {n m : ℕ} {menuSize : Fin m → ℕ} (_M : Market n m menuSize) :=
  (j : Fin m) → Fin (menuSize j) → ℝ

def ValidProfile {n m : ℕ} {menuSize : Fin m → ℕ} {M : Market n m menuSize}
    (ℓ : StrategyProfile M) : Prop :=
  (∀ j k, 0 ≤ ℓ j k) ∧ (∀ j, ∑ k : Fin (menuSize j), ℓ j k = 1)

/-- Strict bang-per-buck precedence of shard `(j', k')` before shard `(j, k)` for buyer `i`.
    When there are no ties between distinct sellers, this uniquely defines `L_{i,j,k}`. -/
def precedes {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (i : Fin n) (j' : Fin m) (k' : Fin (menuSize j')) (j : Fin m) (k : Fin (menuSize j)) : Prop :=
  j' ≠ j ∧ M.tau i j' / M.price j' k' > M.tau i j / M.price j k

/-- No bang-per-buck ties between any two shards of distinct sellers. -/
def NoTies {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize) : Prop :=
  ∀ (i : Fin n) (j j' : Fin m) (k : Fin (menuSize j)) (k' : Fin (menuSize j')),
    j ≠ j' → M.tau i j / M.price j k ≠ M.tau i j' / M.price j' k'

/-- Residual budget `γ_{i,j,k}(ℓ_{-j})` (Lemma 3, p. 12). -/
def residualBudget {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) (i : Fin n) (j : Fin m) (k : Fin (menuSize j)) : ℝ :=
  max 0 (M.budget i -
    ∑ j' : Fin m, ∑ k' : Fin (menuSize j'),
      if precedes M i j' k' j k then M.price j' k' * ℓ j' k' else 0)

/-- Linear deviation revenue `r_j(e^{(k)}, ℓ_{-j})` (Lemma 3, p. 12). -/
def linearRev {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) (j : Fin m) (k : Fin (menuSize j)) : ℝ :=
  ∑ i : Fin n, min (M.price j k) (residualBudget M ℓ i j k)

/-- Randomized revenue `r̂_j(ℓ)` (p. 11). -/
def randRev {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) (j : Fin m) : ℝ :=
  ∑ k : Fin (menuSize j), ℓ j k * linearRev M ℓ j k

/-- Support `supp(ℓ_j) = {k | ℓ_{j,k} ≠ 0}`. -/
def suppSet {n m : ℕ} {menuSize : Fin m → ℕ} {M : Market n m menuSize}
    (ℓ : StrategyProfile M) (j : Fin m) : Finset (Fin (menuSize j)) :=
  Finset.univ.filter (fun k => ℓ j k ≠ 0)

/-- Best-response price set `B_j := argmax_k r_j(e^{(k)}, ℓ_{-j})` (Section 5.1, p. 13). -/
def bestRespSet {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) (j : Fin m) : Finset (Fin (menuSize j)) :=
  Finset.univ.filter (fun k => ∀ k' : Fin (menuSize j), linearRev M ℓ j k' ≤ linearRev M ℓ j k)

/-- Lemma 2 randomized Nash equilibrium: `r̂_j(ℓ) = max_k r_j(e^{(k)}, ℓ_{-j})`. -/
def IsLemma2Eq {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) : Prop :=
  ValidProfile ℓ ∧
  (∀ j k, linearRev M ℓ j k ≤ randRev M ℓ j) ∧
  (∀ j, ∃ k, randRev M ℓ j = linearRev M ℓ j k)


/-- What buyer `i` pays seller `j` for a whole dataset at the `k`-th price. -/
def buyerPays {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (ℓ : StrategyProfile M) (i : Fin n) (j : Fin m) (k : Fin (menuSize j)) : ℝ :=
  min (M.price j k) (residualBudget M ℓ i j k)

/-- If every buyer can still afford every price of seller `j`, then `|B_j| ≤ 1`. -/
theorem card_le_one_of_affordable {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (hn : 0 < n) (hM : ValidMarket M) (ℓ : StrategyProfile M) (j : Fin m)
    (h : ∀ i k, M.price j k ≤ residualBudget M ℓ i j k) : (bestRespSet M ℓ j).card ≤ 1 := by
  have hr : ∀ k, linearRev M ℓ j k = n * M.price j k := by
    intro k
    simp only [linearRev, min_eq_left (h _ k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [bestRespSet, Finset.mem_filter, Finset.mem_univ, true_and, hr] at ha hb
  exact (hM.2.2.2.2 j).injective
    (le_antisymm (le_of_mul_le_mul_left (hb a) hn') (le_of_mul_le_mul_left (ha b) hn'))

/-- **Upper bound.** If no price of seller `j` exceeds the money left of any buyer who still has
    money when reaching it, and seller `j` can earn something, then `|B_j| ≤ n`. -/
theorem card_le_buyers {n m : ℕ} {menuSize : Fin m → ℕ} (M : Market n m menuSize)
    (hM : ValidMarket M) (ℓ : StrategyProfile M) (j : Fin m)
    (h : ∀ i k, 0 < residualBudget M ℓ i j k → M.price j k ≤ residualBudget M ℓ i j k)
    (hpos : ∃ k, 0 < linearRev M ℓ j k) : (bestRespSet M ℓ j).card ≤ n := by
  -- number of buyers who still have money at price k
  let N : Fin (menuSize j) → ℕ := fun k =>
    (Finset.univ.filter (fun i : Fin n => 0 < residualBudget M ℓ i j k)).card
  have hr : ∀ k, linearRev M ℓ j k = N k * M.price j k := by
    intro k
    have : ∀ i, min (M.price j k) (residualBudget M ℓ i j k) =
        if 0 < residualBudget M ℓ i j k then M.price j k else 0 := by
      intro i
      split_ifs with hi
      · exact min_eq_left (h i k hi)
      · have h0 : residualBudget M ℓ i j k = 0 :=
          le_antisymm (not_lt.mp hi) (le_max_left _ _)
        rw [h0]; exact min_eq_right (hM.2.2.2.1 j k).le
    simp only [linearRev, this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, N]
  obtain ⟨k0, hk0⟩ := hpos
  have hmem : ∀ k ∈ bestRespSet M ℓ j, N k ∈ Finset.Icc 1 n := by
    intro k hk
    simp only [bestRespSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h1 := lt_of_lt_of_le hk0 (hk k0)
    rw [hr] at h1
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, ?_⟩
    · rw [h0] at h1; simp at h1
    · exact (Finset.card_filter_le _ _).trans (Finset.card_fin n).le
  have hinj : Set.InjOn N (bestRespSet M ℓ j) := by
    intro a ha b hb hab
    have hN : (0 : ℝ) < N a := by exact_mod_cast (Finset.mem_Icc.mp (hmem a ha)).1
    simp only [bestRespSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    have he := le_antisymm (hb a) (ha b)
    rw [hr, hr, ← hab] at he
    exact (hM.2.2.2.2 j).injective (mul_left_cancel₀ hN.ne' he)
  calc (bestRespSet M ℓ j).card ≤ (Finset.Icc 1 n).card := Finset.card_le_card_of_injOn N hmem hinj
    _ = n := by simp

/-! ### Partial sums -/

def S {K : ℕ} (f : Fin K → ℝ) (r : ℕ) : ℝ := ∑ k : Fin K, if k.val < r then f k else 0

lemma S_zero {K : ℕ} (f : Fin K → ℝ) : S f 0 = 0 := by simp [S]

lemma S_succ {K : ℕ} (f : Fin K → ℝ) (k : Fin K) : S f (k.val + 1) = S f k.val + f k := by
  have h : ∀ q : Fin K, (if q.val < k.val + 1 then f q else 0) =
      (if q.val < k.val then f q else 0) + (if q = k then f q else 0) := by
    intro q
    rcases lt_trichotomy q.val k.val with h | h | h
    · have : q ≠ k := fun e => by subst e; exact lt_irrefl _ h
      simp [h, this, Nat.lt_succ_of_lt h]
    · have : q = k := Fin.ext h
      subst this; simp
    · have h1 : q ≠ k := fun e => by subst e; exact lt_irrefl _ h
      have h2 : ¬ q.val < k.val + 1 := by omega
      have h3 : ¬ q.val < k.val := by omega
      simp [h1, h2, h3]
  unfold S
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma S_full {K : ℕ} (f : Fin K → ℝ) : S f K = ∑ k, f k := by simp [S]

lemma S_le {K : ℕ} (f : Fin K → ℝ) (hf : ∀ k, 0 ≤ f k) (r : ℕ) : S f r ≤ ∑ k, f k := by
  unfold S; refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> simp [hf k]

/-! ### The market -/

/-- The `k`-th price `1 + k/(2K)`, `k = 0, ..., K-1`; all lie in `[1, 3/2)`. -/
def pr (K : ℕ) (k : ℕ) : ℝ := 1 + (k : ℝ) / (2 * K)

/-- Two buyers with budgets 5 and 3/2; both value seller 1 at `1 + 1/(4K)` and seller 2 at 1. -/
def mk (K : ℕ) : Market 2 2 (fun _ => K) where
  budget := ![5, 3 / 2]
  tau := fun _ => ![1 + 1 / (4 * K), 1]
  price := fun _ k => pr K k.val

lemma pr_ge (K k : ℕ) : 1 ≤ pr K k := by unfold pr; have : (0:ℝ) ≤ (k:ℝ) / (2 * K) := by positivity
                                         linarith

lemma pr_lt {K : ℕ} (k : Fin K) : pr K k.val < 3 / 2 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have hk : (k.val : ℝ) < K := by exact_mod_cast k.isLt
  have : (k.val : ℝ) / (2 * K) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold pr; linarith

lemma pr_mono {K : ℕ} (hK : 0 < K) {a b : ℕ} (h : a < b) : pr K a < pr K b := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have : (a : ℝ) < b := by exact_mod_cast h
  have := div_lt_div_of_pos_right this (show (0 : ℝ) < 2 * K by positivity)
  unfold pr; linarith

lemma pr_mono_le {K : ℕ} (hK : 0 < K) {a b : ℕ} (h : a ≤ b) : pr K a ≤ pr K b := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (pr_mono hK h).le

/-- At equal prices seller 1 comes first. -/
lemma seller1_first {K : ℕ} (a b : Fin K) (h : a ≤ b) :
    (1 : ℝ) / pr K b.val < (1 + 1 / (4 * K)) / pr K a.val := by
  have hK : (0 : ℝ) < K := by exact_mod_cast a.pos
  have h1 := pr_mono_le a.pos (show a.val ≤ b.val from h)
  have ha := pr_ge K a.val
  have hb := pr_ge K b.val
  have : (0 : ℝ) < 1 / (4 * K) := by positivity
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- A lower price of seller 2 comes before a higher price of seller 1. -/
lemma seller2_undercuts {K : ℕ} (a b : Fin K) (h : a < b) :
    (1 + 1 / (4 * K)) / pr K b.val < (1 : ℝ) / pr K a.val := by
  have hK : (0 : ℝ) < K := by exact_mod_cast a.pos
  have h1 : pr K a.val + 1 / (2 * K) ≤ pr K b.val := by
    have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 * K by positivity)
    rw [add_div] at this
    unfold pr; linarith
  have ha := pr_ge K a.val
  have ha2 := pr_lt a
  have hb := pr_ge K b.val
  have h2 : (1 : ℝ) / (2 * K) = 2 * (1 / (4 * K)) := by field_simp; norm_num
  have h3 : (0 : ℝ) < 1 / (4 * K) := by positivity
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma mk_valid {K : ℕ} (hK : 0 < K) : ValidMarket (mk K) := by
  refine ⟨?_, ?_, fun _ => hK, fun j k => ?_, fun j a b h => pr_mono hK h⟩
  · intro i; fin_cases i <;> norm_num [mk]
  · intro i j; fin_cases j
    · show (0 : ℝ) ≤ 1 + 1 / (4 * K); positivity
    · show (0 : ℝ) ≤ 1; norm_num
  · show 0 < pr K k.val; linarith [pr_ge K k.val]

lemma prec1 {K : ℕ} (i : Fin 2) (a b : Fin K) : precedes (mk K) i 1 a 0 b ↔ a.val < b.val := by
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    have := seller1_first b a (not_lt.mp hc)
    exact lt_asymm h this
  · intro h; exact ⟨by decide, seller2_undercuts a b h⟩

lemma prec2 {K : ℕ} (i : Fin 2) (a b : Fin K) :
    precedes (mk K) i 0 a 1 b ↔ a.val < b.val + 1 := by
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    have hba : b < a := by show b.val < a.val; omega
    exact lt_asymm h (seller2_undercuts b a hba)
  · intro h; exact ⟨by decide, seller1_first a b (by show a.val ≤ b.val; omega)⟩

lemma prec_self {K : ℕ} (i j : Fin 2) (a b : Fin K) : ¬ precedes (mk K) i j a j b :=
  fun h => h.1 rfl

/-- Money spent at the `k`-th price by a buyer who pays it in full. -/
def cost {K : ℕ} (x : Fin K → ℝ) (k : Fin K) : ℝ := pr K k.val * x k

lemma res1 {K : ℕ} (ℓ : StrategyProfile (mk K)) (i : Fin 2) (k : Fin K) :
    residualBudget (mk K) ℓ i 0 k = max 0 ((mk K).budget i - S (cost (ℓ 1)) k.val) := by
  unfold residualBudget
  rw [Fin.sum_univ_two]
  simp only [prec_self, prec1, ite_false, Finset.sum_const_zero, zero_add]
  rfl

lemma res2 {K : ℕ} (ℓ : StrategyProfile (mk K)) (i : Fin 2) (k : Fin K) :
    residualBudget (mk K) ℓ i 1 k = max 0 ((mk K).budget i - S (cost (ℓ 0)) (k.val + 1)) := by
  unfold residualBudget
  rw [Fin.sum_univ_two]
  simp only [prec_self, prec2, ite_false, Finset.sum_const_zero, add_zero]
  rfl

/-- What the second buyer pays at price `p` after spending `s` on cheaper offers. -/
def pay (p s : ℝ) : ℝ := min p (max 0 (3 / 2 - s))

lemma cost_nonneg {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) (k : Fin K) : 0 ≤ cost x k :=
  mul_nonneg (by linarith [pr_ge K k.val]) (hx k)

lemma cost_sum_ge {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) (h1 : ∑ k, x k = 1) :
    1 ≤ ∑ k, cost x k := by
  rw [← h1]; refine Finset.sum_le_sum fun k _ => ?_
  unfold cost; nlinarith [pr_ge K k.val, hx k]

lemma cost_sum_le {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) (h1 : ∑ k, x k = 1) :
    ∑ k, cost x k ≤ 3 / 2 := by
  calc ∑ k, cost x k ≤ ∑ k, 3 / 2 * x k := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold cost; nlinarith [pr_lt k, hx k]
    _ = 3 / 2 := by rw [← Finset.mul_sum, h1]; norm_num

lemma pays_rich1 {K : ℕ} {ℓ : StrategyProfile (mk K)} (hv : ValidProfile ℓ) (k : Fin K) :
    buyerPays (mk K) ℓ 0 0 k = pr K k.val := by
  have h := S_le _ (cost_nonneg (hv.1 1)) k.val
  have h' := cost_sum_le (hv.1 1) (hv.2 1)
  unfold buyerPays; rw [res1]
  exact min_eq_left (le_trans (by
    show pr K k.val ≤ 5 - S (cost (ℓ 1)) k.val
    linarith [pr_lt k]) (le_max_right _ _))

lemma pays_rich2 {K : ℕ} {ℓ : StrategyProfile (mk K)} (hv : ValidProfile ℓ) (k : Fin K) :
    buyerPays (mk K) ℓ 0 1 k = pr K k.val := by
  have h := S_le _ (cost_nonneg (hv.1 0)) (k.val + 1)
  have h' := cost_sum_le (hv.1 0) (hv.2 0)
  unfold buyerPays; rw [res2]
  exact min_eq_left (le_trans (by
    show pr K k.val ≤ 5 - S (cost (ℓ 0)) (k.val + 1)
    linarith [pr_lt k]) (le_max_right _ _))

lemma pays_poor1 {K : ℕ} (ℓ : StrategyProfile (mk K)) (k : Fin K) :
    buyerPays (mk K) ℓ 1 0 k = pay (pr K k.val) (S (cost (ℓ 1)) k.val) := by
  unfold buyerPays; rw [res1]; rfl

lemma pays_poor2 {K : ℕ} (ℓ : StrategyProfile (mk K)) (k : Fin K) :
    buyerPays (mk K) ℓ 1 1 k = pay (pr K k.val) (S (cost (ℓ 0)) (k.val + 1)) := by
  unfold buyerPays; rw [res2]; rfl

lemma rev_split {K : ℕ} (ℓ : StrategyProfile (mk K)) (j : Fin 2) (k : Fin K) :
    linearRev (mk K) ℓ j k = buyerPays (mk K) ℓ 0 j k + buyerPays (mk K) ℓ 1 j k := by
  unfold linearRev; rw [Fin.sum_univ_two]; rfl

lemma rev1 {K : ℕ} {ℓ : StrategyProfile (mk K)} (hv : ValidProfile ℓ) (k : Fin K) :
    linearRev (mk K) ℓ 0 k = pr K k.val + pay (pr K k.val) (S (cost (ℓ 1)) k.val) := by
  rw [rev_split, pays_rich1 hv, pays_poor1]

lemma rev2 {K : ℕ} {ℓ : StrategyProfile (mk K)} (hv : ValidProfile ℓ) (k : Fin K) :
    linearRev (mk K) ℓ 1 k = pr K k.val + pay (pr K k.val) (S (cost (ℓ 0)) (k.val + 1)) := by
  rw [rev_split, pays_rich2 hv, pays_poor2]

lemma pay_mono {p q s : ℝ} (h : p ≤ q) : pay p s ≤ pay q s := min_le_min_right _ h

/-- A price in the support is a best response. -/
lemma supp_best {n m : ℕ} {menuSize : Fin m → ℕ} {M : Market n m menuSize}
    {ℓ : StrategyProfile M} (h : IsLemma2Eq M ℓ) {j : Fin m} {k : Fin (menuSize j)}
    (hk : ℓ j k ≠ 0) (k' : Fin (menuSize j)) : linearRev M ℓ j k' ≤ linearRev M ℓ j k := by
  obtain ⟨hv, hle, _⟩ := h
  have hsum : ∑ q, ℓ j q * (randRev M ℓ j - linearRev M ℓ j q) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv.2 j, one_mul]
    simp [randRev]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ =>
    mul_nonneg (hv.1 j q) (sub_nonneg.mpr (hle j q)))).mp hsum k (Finset.mem_univ k)
  have h1 : randRev M ℓ j - linearRev M ℓ j k = 0 := (mul_eq_zero.mp h0).resolve_left hk
  linarith [hle j k']

/-- In every Lemma 2 equilibrium of the market both sellers use every price. -/
lemma full_support {K : ℕ} {ℓ : StrategyProfile (mk K)} (h : IsLemma2Eq (mk K) ℓ)
    (j : Fin 2) (k : Fin K) : ℓ j k ≠ 0 := by
  have hv := h.1
  have hK : 0 < K := k.pos
  -- a price unused by seller 1 makes the next lower price bad for seller 2
  have a : ∀ q r : Fin K, r.val = q.val + 1 → ℓ 0 r = 0 → ℓ 1 q = 0 := by
    intro q r hr h0
    by_contra hne
    have hb := supp_best h hne r
    have hS : S (cost (ℓ 0)) (r.val + 1) = S (cost (ℓ 0)) (q.val + 1) := by
      rw [S_succ, hr]; simp [cost, h0]
    rw [rev2 hv, rev2 hv, hS] at hb
    have hp := pr_mono hK (show q.val < r.val by omega)
    linarith [pay_mono (s := S (cost (ℓ 0)) (q.val + 1)) hp.le]
  -- a price unused by seller 2 (not the highest) is bad for seller 1
  have b : ∀ q r : Fin K, r.val = q.val + 1 → ℓ 1 q = 0 → ℓ 0 q = 0 := by
    intro q r hr h0
    by_contra hne
    have hb := supp_best h hne r
    have hS : S (cost (ℓ 1)) r.val = S (cost (ℓ 1)) q.val := by
      rw [hr, S_succ]; simp [cost, h0]
    rw [rev1 hv, rev1 hv, hS] at hb
    have hp := pr_mono hK (show q.val < r.val by omega)
    linarith [pay_mono (s := S (cost (ℓ 1)) q.val) hp.le]
  -- hence unused prices of seller 1 spread downwards
  have down : ∀ (d : ℕ) (r q : Fin K), r.val = q.val + d → ℓ 0 r = 0 → ℓ 0 q = 0 := by
    intro d
    induction d with
    | zero => intro r q hr h0; rwa [← (Fin.ext hr : r = q)]
    | succ d ih =>
      intro r q hr h0
      have hlt : q.val + d < K := by have := r.isLt; omega
      let t : Fin K := ⟨q.val + d, hlt⟩
      exact ih t q rfl (b t r (by show r.val = q.val + d + 1; omega)
        (a t r (by show r.val = q.val + d + 1; omega) h0))
  let z : Fin K := ⟨0, hK⟩
  let t : Fin K := ⟨K - 1, by omega⟩
  have htK : t.val + 1 = K := by show K - 1 + 1 = K; omega
  have hz : pr K z.val = 1 := by show pr K 0 = 1; simp [pr]
  -- seller 1 uses the highest price
  have hxt : ℓ 0 t ≠ 0 := by
    intro h0
    have hall : ∀ q : Fin K, ℓ 0 q = 0 := fun q =>
      down (K - 1 - q.val) t q (by show K - 1 = q.val + (K - 1 - q.val); have : q.val < K := q.isLt; omega) h0
    have h1 : ∑ q : Fin K, ℓ 0 q = 1 := hv.2 0
    simp [hall] at h1
  -- so seller 2 uses it too
  have hyt : ℓ 1 t ≠ 0 := by
    intro h0
    have hb := supp_best h hxt z
    have hS : S (cost (ℓ 1)) t.val = ∑ q, cost (ℓ 1) q := by
      have e1 := S_succ (cost (ℓ 1)) t
      have e2 : S (cost (ℓ 1)) (t.val + 1) = ∑ q, cost (ℓ 1) q := by rw [htK]; exact S_full _
      have e3 : cost (ℓ 1) t = 0 := by simp [cost, h0]
      linarith
    have hge := cost_sum_ge (hv.1 1) (hv.2 1)
    rw [rev1 hv, rev1 hv, hz, show S (cost (ℓ 1)) z.val = 0 from S_zero _, hS] at hb
    have h1 : pay 1 0 = 1 := by norm_num [pay]
    have h2 : pay (pr K t.val) (∑ q, cost (ℓ 1) q) ≤ 1 / 2 :=
      (min_le_right _ _).trans (max_le (by norm_num) (by linarith))
    linarith [pr_lt t]
  -- so seller 1 uses the lowest price
  have hxz : ℓ 0 z ≠ 0 := by
    intro h0
    have hb := supp_best h hyt z
    have hge := cost_sum_ge (hv.1 0) (hv.2 0)
    have hS0 : S (cost (ℓ 0)) (z.val + 1) = 0 := by
      rw [S_succ, show S (cost (ℓ 0)) z.val = 0 from S_zero _]; simp [cost, h0]
    have hS1 : S (cost (ℓ 0)) (t.val + 1) = ∑ q, cost (ℓ 0) q := by rw [htK]; exact S_full _
    rw [rev2 hv, rev2 hv, hz, hS0, hS1] at hb
    have h1 : pay 1 0 = 1 := by norm_num [pay]
    have h2 : pay (pr K t.val) (∑ q, cost (ℓ 0) q) ≤ 1 / 2 :=
      (min_le_right _ _).trans (max_le (by norm_num) (by linarith))
    linarith [pr_lt t]
  have hx : ∀ q : Fin K, ℓ 0 q ≠ 0 := fun q h0 => hxz (down q.val q z (by show q.val = 0 + q.val; omega) h0)
  have hy : ∀ q : Fin K, ℓ 1 q ≠ 0 := by
    intro q h0
    by_cases hq : q.val + 1 < K
    · exact hx q (b q ⟨q.val + 1, hq⟩ rfl h0)
    · exact hyt (by rwa [show t = q from Fin.ext (by show K - 1 = q.val; have : q.val < K := q.isLt; omega)])
  fin_cases j
  · exact hx k
  · exact hy k

/-! ### An equilibrium, written out (so that the statement about every equilibrium is not empty) -/

/-- Weight `1/(2K+k)`: at price `1 + k/(2K)` it costs exactly `1/(2K)`. -/
def w (K : ℕ) (k : ℕ) : ℝ := 1 / (2 * K + k)

/-- Put `w` on all prices but `e`, and the remaining mass on `e`, with `c` added on the lowest. -/
def fill {K : ℕ} (f : Fin K → ℝ) (e : Fin K) : Fin K → ℝ :=
  fun k => if k = e then 1 - ∑ q ∈ Finset.univ.erase e, f q else f k

lemma fill_sum {K : ℕ} (f : Fin K → ℝ) (e : Fin K) : ∑ k, fill f e k = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have : ∑ k ∈ Finset.univ.erase e, fill f e k = ∑ k ∈ Finset.univ.erase e, f k :=
    Finset.sum_congr rfl fun k hk => by simp [fill, Finset.ne_of_mem_erase hk]
  rw [this]; simp [fill]

lemma cost_w {K : ℕ} (hK : 0 < K) (k : ℕ) : pr K k * w K k = 1 / (2 * K) := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold pr w; field_simp

lemma w_pos {K : ℕ} (hK : 0 < K) (k : ℕ) : 0 < w K k := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold w; positivity

/-- If each of the first `r+1` prices from the second on costs `1/(2K)`, the sums are linear. -/
lemma S_linear {K : ℕ} (f : Fin K → ℝ) (hK : 0 < K) (N : ℕ) (hN : N ≤ K)
    (hf : ∀ k : Fin K, k.val ≠ 0 → k.val < N → f k = 1 / (2 * K)) :
    ∀ r, r + 1 ≤ N → S f (r + 1) = f ⟨0, hK⟩ + r / (2 * K) := by
  intro r
  induction r with
  | zero => intro _; have := S_succ f ⟨0, hK⟩; simp only [S_zero] at this; simpa using this
  | succ r ih =>
    intro hr
    have h1 := S_succ f ⟨r + 1, by omega⟩
    simp only at h1
    rw [h1, ih (by omega), hf ⟨r + 1, by omega⟩ (by simp) (by show r + 1 < N; omega)]
    push_cast; ring

lemma pay_eq {p s : ℝ} (h0 : 0 ≤ 3 / 2 - s) (h1 : 3 / 2 - s ≤ p) : pay p s = 3 / 2 - s := by
  unfold pay; rw [max_eq_right h0, min_eq_right h1]

/-- Equal revenue at every price makes any valid profile a Lemma 2 equilibrium. -/
lemma eq_of_const {n m : ℕ} {menuSize : Fin m → ℕ} {M : Market n m menuSize}
    {ℓ : StrategyProfile M} (hm : ∀ j, 0 < menuSize j) (hv : ValidProfile ℓ) (c : Fin m → ℝ)
    (h : ∀ j k, linearRev M ℓ j k = c j) : IsLemma2Eq M ℓ := by
  have hr : ∀ j, randRev M ℓ j = c j := by
    intro j; unfold randRev; simp only [h, ← Finset.sum_mul, hv.2 j, one_mul]
  exact ⟨hv, fun j k => by rw [h, hr], fun j => ⟨⟨0, hm j⟩, by rw [h, hr]⟩⟩

lemma exists_eq {K : ℕ} (hK2 : 2 ≤ K) : ∃ ℓ : StrategyProfile (mk K), IsLemma2Eq (mk K) ℓ := by
  have hK : 0 < K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  let z : Fin K := ⟨0, hK⟩
  let t : Fin K := ⟨K - 1, by omega⟩
  have hzt : z ≠ t := by intro h; have := congrArg Fin.val h; simp [z, t] at this; omega
  -- seller 1: weight w on every price but the lowest, the rest on the lowest
  let x : Fin K → ℝ := fill (fun k => w K k.val) z
  -- seller 2: 1/2 + 1/(2K) on the lowest, w in between, the rest on the highest
  let g : Fin K → ℝ := fun k => if k = z then 1 / 2 + 1 / (2 * K) else w K k.val
  let y : Fin K → ℝ := fill g t
  have hwle : ∀ k : ℕ, w K k ≤ 1 / (2 * K) := by
    intro k; unfold w
    apply one_div_le_one_div_of_le (by linarith)
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hsumz : ∑ q ∈ Finset.univ.erase z, w K q.val ≤ 1 / 2 := by
    calc _ ≤ ∑ q ∈ Finset.univ.erase z, (1 : ℝ) / (2 * K) := Finset.sum_le_sum fun q _ => hwle _
      _ = ((K - 1 : ℕ) : ℝ) * (1 / (2 * K)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          nsmul_eq_mul]
      _ ≤ K * (1 / (2 * K)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le K 1
      _ = 1 / 2 := by field_simp
  have hsumz0 : 0 ≤ ∑ q ∈ Finset.univ.erase z, w K q.val :=
    Finset.sum_nonneg fun q _ => (w_pos hK _).le
  have hsumt : ∑ q ∈ Finset.univ.erase t, g q ≤ 1 := by
    have hz' : z ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hzt, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hz']
    have hc : ∑ q ∈ (Finset.univ.erase t).erase z, g q ≤ ((K - 2 : ℕ) : ℝ) * (1 / (2 * K)) := by
      calc _ ≤ ∑ q ∈ (Finset.univ.erase t).erase z, (1 : ℝ) / (2 * K) :=
            Finset.sum_le_sum fun q hq => by
              simp only [g, Finset.ne_of_mem_erase hq, ite_false]; exact hwle _
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hz',
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
          rfl
    have hgz : g z = 1 / 2 + 1 / (2 * K) := by simp [g]
    rw [hgz]
    have e : ((K - 2 : ℕ) : ℝ) * (1 / (2 * K)) = 1 / 2 - 2 * (1 / (2 * K)) := by
      rw [Nat.cast_sub hK2]; push_cast; field_simp
    have : (0 : ℝ) < 1 / (2 * K) := by positivity
    linarith
  have hx0 : x z = 1 - ∑ q ∈ Finset.univ.erase z, w K q.val := by simp [x, fill]
  have hxk : ∀ k : Fin K, k.val ≠ 0 → x k = w K k.val := by
    intro k hk
    have : k ≠ z := fun e => hk (by rw [e])
    simp [x, fill, this]
  have hy0 : y z = 1 / 2 + 1 / (2 * K) := by simp [y, fill, hzt, g]
  have hyk : ∀ k : Fin K, k.val ≠ 0 → k.val < K - 1 → y k = w K k.val := by
    intro k hk hk'
    have h1 : k ≠ z := fun e => hk (by rw [e])
    have h2 : k ≠ t := fun e => by rw [e] at hk'; exact lt_irrefl _ hk'
    simp [y, fill, h1, h2, g]
  have hxnn : ∀ k, 0 ≤ x k := by
    intro k
    by_cases hk : k = z
    · rw [hk, hx0]; linarith
    · rw [hxk k (fun e => hk (Fin.ext e))]; exact (w_pos hK _).le
  have hynn : ∀ k, 0 ≤ y k := by
    intro k
    by_cases hk : k = t
    · rw [hk]; show 0 ≤ fill g t t; simp only [fill, ite_true]; linarith
    · have : y k = g k := by simp [y, fill, hk]
      rw [this]; simp only [g]; split_ifs
      · positivity
      · exact (w_pos hK _).le
  let ℓ : StrategyProfile (mk K) := fun j => if j = 0 then x else y
  have h0 : ℓ 0 = x := rfl
  have h1 : ℓ 1 = y := rfl
  have hv : ValidProfile ℓ := by
    constructor
    · intro j k; fin_cases j
      · exact hxnn k
      · exact hynn k
    · intro j; fin_cases j
      · exact fill_sum _ _
      · exact fill_sum _ _
  have hprz : pr K z.val = 1 := by show pr K 0 = 1; simp [pr]
  refine ⟨ℓ, eq_of_const (fun _ => hK) hv ![2, 5 / 2 - x z] ?_⟩
  intro j k
  have hkr : (k.val : ℝ) / (2 * K) < 1 / 2 := by have := pr_lt k; unfold pr at this; linarith
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) / (2 * K) := by positivity
  fin_cases j
  · show linearRev (mk K) ℓ 0 k = 2
    rw [rev1 hv, h1]
    by_cases hk : k.val = 0
    · rw [hk, S_zero]; norm_num [pay, pr]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hS := S_linear (cost y) hK (K - 1) (by omega)
        (fun q hq hq' => by unfold cost; rw [hyk q hq hq', cost_w hK]) r
        (by have := k.isLt; omega)
      have hc : cost y ⟨0, hK⟩ = 1 / 2 + 1 / (2 * K) := by
        show pr K z.val * y z = _; rw [hprz, hy0, one_mul]
      have hSk : S (cost y) k.val = 1 / 2 + (k.val : ℝ) / (2 * K) := by
        rw [hr, Nat.succ_eq_add_one, hS, hc]; push_cast; ring
      rw [hSk, pay_eq (by linarith) (by unfold pr; linarith)]
      unfold pr; ring
  · show linearRev (mk K) ℓ 1 k = 5 / 2 - x z
    rw [rev2 hv, h0]
    have hS := S_linear (cost x) hK K le_rfl
      (fun q hq _ => by unfold cost; rw [hxk q hq, cost_w hK]) k.val k.isLt
    have hc : cost x ⟨0, hK⟩ = x z := by
      show pr K z.val * x z = _; rw [hprz, one_mul]
    have hxz1 : x z ≤ 1 := by rw [hx0]; linarith
    have hxz2 : 1 / 2 ≤ x z := by rw [hx0]; linarith
    rw [hS, hc]
    rw [pay_eq (by linarith) (by unfold pr; linarith)]
    unfold pr; ring

/-- **Main theorem.** For every `K ≥ 2` there is a market with two buyers, two sellers and `K`
    prices each (positive values, every price strictly below every budget, no ties) that has a
    Lemma 2 equilibrium, and in EVERY Lemma 2 equilibrium, for BOTH sellers:
    `B_j` and the support are the whole menu (`K` prices), and no buyer's payment is constant on
    any stretch of prices: the first buyer's rises strictly, the second buyer's falls strictly. -/
theorem every_equilibrium_full (K : ℕ) (hK : 2 ≤ K) :
    ∃ M : Market 2 2 (fun _ => K),
      ValidMarket M ∧
      (∀ i j, 0 < M.tau i j) ∧
      (∀ i j k, M.price j k < M.budget i) ∧
      NoTies M ∧
      (∃ ℓ : StrategyProfile M, IsLemma2Eq M ℓ) ∧
      ∀ ℓ : StrategyProfile M, IsLemma2Eq M ℓ → ∀ j : Fin 2,
        (bestRespSet M ℓ j).card = K ∧
        (suppSet ℓ j).card = K ∧
        (∀ k k' : Fin K, k < k' → buyerPays M ℓ 0 j k < buyerPays M ℓ 0 j k') ∧
        (∀ k k' : Fin K, k < k' → buyerPays M ℓ 1 j k' < buyerPays M ℓ 1 j k) := by
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  refine ⟨mk K, mk_valid hK0, ?_, ?_, ?_, exists_eq hK, ?_⟩
  · intro i j; fin_cases j
    · show (0 : ℝ) < 1 + 1 / (4 * K); positivity
    · show (0 : ℝ) < 1; norm_num
  · intro i j k
    have h := pr_lt k
    fin_cases i
    · show pr K k.val < 5; linarith
    · show pr K k.val < 3 / 2; exact h
  · have key : ∀ a b : Fin K,
        (1 + 1 / (4 * (K : ℝ))) / pr K a.val ≠ (1 : ℝ) / pr K b.val := by
      intro a b
      rcases lt_or_ge b a with h | h
      · exact (seller2_undercuts b a h).ne
      · exact (seller1_first a b h).ne'
    intro i j j' k k' hne
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hne
    · exact key k k'
    · exact (key k' k).symm
    · exact absurd rfl hne
  · intro ℓ h j
    have hs := full_support h j
    have hrich : ∀ k, buyerPays (mk K) ℓ 0 j k = pr K k.val := by
      intro k; fin_cases j
      · exact pays_rich1 h.1 k
      · exact pays_rich2 h.1 k
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : bestRespSet (mk K) ℓ j = Finset.univ := by
        ext k; simp only [bestRespSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact supp_best h (hs k)
      rw [this]; exact Finset.card_fin K
    · have : suppSet ℓ j = Finset.univ := by
        ext k; simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hs k
      rw [this]; exact Finset.card_fin K
    · intro k k' hk; rw [hrich, hrich]; exact pr_mono hK0 hk
    · intro k k' hk
      have h1 := supp_best h (hs k) k'
      have h2 := supp_best h (hs k') k
      rw [rev_split, rev_split, hrich, hrich] at h1 h2
      have := pr_mono hK0 (show k.val < k'.val from hk)
      linarith

/-! ### The bound `n` is reached -/

/-- Seller 1 has `n` prices, seller 2 has one. -/
def ms (n : ℕ) : Fin 2 → ℕ
  | 0 => n
  | 1 => 1

/-- Seller 1 asks `1/(n-k)`, seller 2 asks 2; each of the `n` buyers has budget 2. Buyer `i` turns
    to seller 1 first exactly at the prices `k ≤ i`, and otherwise spends everything at seller 2. -/
def dropMarket (n : ℕ) : Market n 2 (ms n) where
  budget := fun _ => 2
  tau := fun i => ![1 / ((n : ℝ) - i.val - 1 / 2), 2]
  price := fun j => match j with
    | 0 => fun k => 1 / ((n : ℝ) - (show Fin n from k).val)
    | 1 => fun _ => 2

def dropProfile (n : ℕ) : StrategyProfile (dropMarket n) := fun j => match j with
    | 0 => fun _ => 1 / (n : ℝ)
    | 1 => fun _ => 1

lemma gap_pos {n : ℕ} (k : Fin n) : (1 : ℝ) ≤ (n : ℝ) - k.val := by
  have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  linarith

lemma drop_order {n : ℕ} (i k : Fin n) :
    (k.val ≤ i.val → (2 : ℝ) / 2 <
      1 / ((n : ℝ) - i.val - 1 / 2) / (1 / ((n : ℝ) - k.val))) ∧
    (i.val < k.val → 1 / ((n : ℝ) - i.val - 1 / 2) / (1 / ((n : ℝ) - k.val)) < (2 : ℝ) / 2) := by
  have hi := gap_pos i
  have hk := gap_pos k
  have e : 1 / ((n : ℝ) - i.val - 1 / 2) / (1 / ((n : ℝ) - k.val)) =
      ((n : ℝ) - k.val) / ((n : ℝ) - i.val - 1 / 2) := by
    rw [div_div_div_eq, one_mul, mul_one]
  rw [e]
  constructor
  · intro h
    have : (k.val : ℝ) ≤ i.val := by exact_mod_cast h
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · intro h
    have : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma drop_res {n : ℕ} (i k : Fin n) :
    residualBudget (dropMarket n) (dropProfile n) i 0 k = if i.val < k.val then 0 else 2 := by
  have h1 : ∀ q : Fin 1, precedes (dropMarket n) i 1 q 0 k ↔ i.val < k.val := by
    intro q
    constructor
    · rintro ⟨_, h⟩
      by_contra hc
      exact lt_asymm h ((drop_order i k).1 (not_lt.mp hc))
    · intro h; exact ⟨by decide, (drop_order i k).2 h⟩
  have h0 : ∀ q : Fin n, ¬ precedes (dropMarket n) i 0 q 0 k := fun q h => h.1 rfl
  have hs : (∑ j' : Fin 2, ∑ k' : Fin (ms n j'), if precedes (dropMarket n) i j' k' 0 k
      then (dropMarket n).price j' k' * dropProfile n j' k' else 0) =
      if i.val < k.val then 2 else 0 := by
    rw [Fin.sum_univ_two]
    have e0 : (∑ k' : Fin (ms n 0), if precedes (dropMarket n) i 0 k' 0 k
        then (dropMarket n).price 0 k' * dropProfile n 0 k' else 0) = 0 :=
      Finset.sum_eq_zero fun q _ => if_neg (h0 q)
    have e1 : (∑ k' : Fin (ms n 1), if precedes (dropMarket n) i 1 k' 0 k
        then (dropMarket n).price 1 k' * dropProfile n 1 k' else 0) =
        if i.val < k.val then 2 else 0 := by
      show (∑ k' : Fin 1, if precedes (dropMarket n) i 1 k' 0 k then (2 : ℝ) * 1 else 0) = _
      simp only [h1, mul_one, Finset.sum_const, Finset.card_fin, one_smul]
    rw [e0, e1, zero_add]
  unfold residualBudget
  rw [hs]
  show max 0 ((2 : ℝ) - _) = _
  split_ifs <;> norm_num

lemma drop_rev {n : ℕ} (k : Fin n) :
    linearRev (dropMarket n) (dropProfile n) 0 k = 1 := by
  have hk := gap_pos k
  have hp : (dropMarket n).price 0 k = 1 / ((n : ℝ) - k.val) := rfl
  have hp1 : 1 / ((n : ℝ) - k.val) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk
  have hp0 : 0 < 1 / ((n : ℝ) - k.val) := by apply div_pos <;> linarith
  have ht : ∀ i : Fin n, min ((dropMarket n).price 0 k)
      (residualBudget (dropMarket n) (dropProfile n) i 0 k) =
      if k ≤ i then 1 / ((n : ℝ) - k.val) else 0 := by
    intro i
    rw [drop_res, hp]
    by_cases h : i.val < k.val
    · rw [if_pos h, if_neg (show ¬ k ≤ i from not_le.mpr h)]; exact min_eq_right hp0.le
    · rw [if_neg h, if_pos (show k ≤ i from not_lt.mp h)]; exact min_eq_left (by linarith)
  unfold linearRev
  simp only [ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun i : Fin n => k ≤ i)).card = n - k.val := by
    rw [show Finset.univ.filter (fun i : Fin n => k ≤ i) = Finset.Ici k by ext; simp, Fin.card_Ici]
  rw [hc, Nat.cast_sub k.isLt.le]
  field_simp

/-- **The bound is sharp.** For every `n ≥ 1` there is a market with `n` buyers and two sellers
    (positive values, no price above any budget, no ties) and a Lemma 2 equilibrium in which no
    price of seller 1 exceeds the money left of a buyer who still has money, and `|B_1| = n`,
    with all `n` prices in use. -/
theorem buyers_bound_sharp (n : ℕ) (hn : 0 < n) :
    ∃ (M : Market n 2 (ms n)) (ℓ : StrategyProfile M),
      ValidMarket M ∧ (∀ i j, 0 < M.tau i j) ∧ (∀ i j k, M.price j k ≤ M.budget i) ∧ NoTies M ∧
      IsLemma2Eq M ℓ ∧
      (∀ i k, 0 < residualBudget M ℓ i 0 k → M.price 0 k ≤ residualBudget M ℓ i 0 k) ∧
      (∃ k, 0 < linearRev M ℓ 0 k) ∧
      (bestRespSet M ℓ 0).card = n ∧ (suppSet ℓ 0).card = n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : ∀ k : Fin n, 1 / ((n : ℝ) - k.val) ≤ 1 := fun k => by
    rw [div_le_one (by linarith [gap_pos k])]; exact gap_pos k
  have hp0 : ∀ k : Fin n, 0 < 1 / ((n : ℝ) - k.val) := fun k => by
    apply div_pos <;> linarith [gap_pos k]
  have htau : ∀ i j, 0 < (dropMarket n).tau i j := by
    intro i j; fin_cases j
    · show 0 < 1 / ((n : ℝ) - i.val - 1 / 2); apply div_pos <;> linarith [gap_pos i]
    · show (0 : ℝ) < 2; norm_num
  have hms : ∀ j, 0 < ms n j := by
    intro j; fin_cases j
    · exact hn
    · exact Nat.one_pos
  have hvp : ValidProfile (dropProfile n) := by
    constructor
    · intro j k; fin_cases j
      · show (0 : ℝ) ≤ 1 / n; positivity
      · show (0 : ℝ) ≤ 1; norm_num
    · intro j; fin_cases j
      · show ∑ _ : Fin n, (1 : ℝ) / n = 1
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
      · show ∑ _ : Fin 1, (1 : ℝ) = 1
        simp
  refine ⟨dropMarket n, dropProfile n, ⟨?_, fun i j => (htau i j).le, hms, ?_, ?_⟩, htau, ?_, ?_,
    ?_, ?_, ⟨(⟨0, hn⟩ : Fin n), ?_⟩, ?_, ?_⟩
  · intro i; show (0 : ℝ) ≤ 2; norm_num
  · intro j k; fin_cases j
    · exact hp0 k
    · show (0 : ℝ) < 2; norm_num
  · intro j; fin_cases j
    · intro a b hab
      have h1 : ((show Fin n from a).val : ℝ) < (show Fin n from b).val := by exact_mod_cast hab
      have h2 := gap_pos (show Fin n from b)
      show 1 / ((n : ℝ) - (show Fin n from a).val) < 1 / ((n : ℝ) - (show Fin n from b).val)
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    · intro a b hab
      exact absurd hab (by have := Subsingleton.elim (α := Fin 1) a b; rw [this]; exact lt_irrefl _)
  · intro i j k; fin_cases j
    · show 1 / ((n : ℝ) - (show Fin n from k).val) ≤ 2; linarith [hp1 k]
    · show (2 : ℝ) ≤ 2; norm_num
  · have key : ∀ i k : Fin n,
        1 / ((n : ℝ) - i.val - 1 / 2) / (1 / ((n : ℝ) - k.val)) ≠ (2 : ℝ) / 2 := by
      intro i k
      rcases lt_or_ge i.val k.val with h | h
      · exact ((drop_order i k).2 h).ne
      · exact ((drop_order i k).1 h).ne'
    intro i j j' k k' hne
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hne
    · exact key i k
    · exact (key i k').symm
    · exact absurd rfl hne
  · refine eq_of_const hms hvp
      (fun j => linearRev (dropMarket n) (dropProfile n) j ⟨0, hms j⟩) ?_
    intro j k; fin_cases j
    · exact (drop_rev k).trans (drop_rev ⟨0, hn⟩).symm
    · exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  · intro i k h
    have e := drop_res i k
    rw [e] at h ⊢
    split_ifs at h ⊢ with hc
    · exact absurd h (lt_irrefl _)
    · show 1 / ((n : ℝ) - (show Fin n from k).val) ≤ 2; linarith [hp1 k]
  · rw [drop_rev]; norm_num
  · have : bestRespSet (dropMarket n) (dropProfile n) 0 = Finset.univ := by
      ext k; simp only [bestRespSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro k'; exact ((drop_rev k').trans (drop_rev k).symm).le
    rw [this]; exact Finset.card_fin n
  · have : suppSet (dropProfile n) 0 = Finset.univ := by
      ext k; simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      show (1 : ℝ) / n ≠ 0; positivity
    rw [this]; exact Finset.card_fin n

end OligopolisticEvery

#print axioms OligopolisticEvery.card_le_one_of_affordable
#print axioms OligopolisticEvery.every_equilibrium_full
#print axioms OligopolisticEvery.card_le_buyers
#print axioms OligopolisticEvery.buyers_bound_sharp
