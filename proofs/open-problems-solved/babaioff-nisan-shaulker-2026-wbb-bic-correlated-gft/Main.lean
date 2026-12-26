/-
Babaioff, Nisan, and Shaulker (2026), "The Power and Limits of Money Burning in Bilateral Trade",
arXiv:2611.05505v1, Table 2 ("Can the first-best be approximated to within a constant factor?"),
p. 7; the entry WBB BIC / gains-from-trade / correlated values is "?":

  "For BIC mechanisms, SBB mechanisms already guarantee a constant fraction of the first-best in all
   entries except for the gains-from-trade with correlated values. Whether money burning can help to
   approximate the first-best in this case is an interesting open question."

Answer: no. `no_constant_approximation`: for every ε > 0 there is a finite joint distribution of
nonnegative values such that EVERY Bayesian incentive-compatible, interim individually rational,
(pointwise) weakly budget-balanced mechanism gets at most ε times the first-best gains from trade.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace MoneyBurning

/-! ## The model -/

/-- A direct mechanism on finitely many types. Seller type `i` has value `s i`, buyer type `j` has
    value `b j`; `w i j` is the probability of the pair. `x` is the probability of trade, `pB` the
    buyer's expected payment, `pS` the seller's expected receipt (expectations over the mechanism's
    own randomness only). Interim conditions are multiplied by the probability of the own type. -/
structure IsMechanism {n m : ℕ} (s : Fin n → ℝ) (b : Fin m → ℝ) (w x pB pS : Fin n → Fin m → ℝ) :
    Prop where
  x_nonneg : ∀ i j, 0 ≤ x i j
  x_le_one : ∀ i j, x i j ≤ 1
  /-- weak budget balance at every pair of values -/
  wbb : ∀ i j, pS i j ≤ pB i j
  buyer_IR : ∀ j, 0 ≤ ∑ i, w i j * (b j * x i j - pB i j)
  seller_IR : ∀ i, 0 ≤ ∑ j, w i j * (pS i j - s i * x i j)
  buyer_IC : ∀ j j', ∑ i, w i j * (b j * x i j' - pB i j') ≤ ∑ i, w i j * (b j * x i j - pB i j)
  seller_IC : ∀ i i', ∑ j, w i j * (pS i' j - s i * x i' j) ≤ ∑ j, w i j * (pS i j - s i * x i j)

/-- Expected gains from trade of an allocation. -/
def GFT {n m : ℕ} (s : Fin n → ℝ) (b : Fin m → ℝ) (w x : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * ((b j - s i) * x i j)

/-- First-best gains from trade: trade exactly when the buyer's value is higher. -/
def firstBest {n m : ℕ} (s : Fin n → ℝ) (b : Fin m → ℝ) (w : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * max 0 (b j - s i)

lemma IsMechanism.scale {n m : ℕ} {s : Fin n → ℝ} {b : Fin m → ℝ} {w x pB pS : Fin n → Fin m → ℝ}
    {c : ℝ} (hc : 0 < c) (h : IsMechanism s b (fun i j => c * w i j) x pB pS) :
    IsMechanism s b w x pB pS := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [mul_assoc, ← Finset.mul_sum] at h4 h5 h6 h7
  exact ⟨h1, h2, h3, fun j => (mul_nonneg_iff_of_pos_left hc).mp (h4 j),
    fun i => (mul_nonneg_iff_of_pos_left hc).mp (h5 i),
    fun j j' => le_of_mul_le_mul_left (h6 j j') hc, fun i i' => le_of_mul_le_mul_left (h7 i i') hc⟩

/-! ## The distribution: the weight depends only on the gap `b - s` -/

/-- Harmonic numbers `H n = 1 + 1/2 + ... + 1/n`. -/
def H (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := Finset.sum_range_succ _ _
lemma H_one : H 1 = 1 := by simp [H]
lemma H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity
lemma H_ge_one {n : ℕ} (h : 1 ≤ n) : 1 ≤ H n := H_one ▸ H_mono h

/-- Weight of gap `z`: `H z / (z (z+1))` for `1 ≤ z ≤ k`, constant `1/2` for `z ≤ 0`, 0 above `k`. -/
def f (k : ℕ) (z : ℤ) : ℝ :=
  if (k : ℤ) < z then 0 else if 1 ≤ z then H z.toNat / ((z : ℝ) * (z + 1)) else 1 / 2

lemma f_high {k : ℕ} {z : ℤ} (h : (k : ℤ) < z) : f k z = 0 := by simp [f, h]
lemma f_nat {k n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ k) : f k (n : ℤ) = H n / ((n : ℝ) * (n + 1)) := by
  have a : ¬ (k : ℤ) < n := by omega
  have b : (1 : ℤ) ≤ n := by omega
  simp [f, a, b]
lemma f_low {k : ℕ} {z : ℤ} (h : z ≤ 0) : f k z = 1 / 2 := by
  have a : ¬ (k : ℤ) < z := by omega
  have b : ¬ (1 : ℤ) ≤ z := by omega
  simp [f, a, b]

lemma f_nonneg (k : ℕ) (z : ℤ) : 0 ≤ f k z := by
  rcases lt_or_ge (k : ℤ) z with h | h
  · rw [f_high h]
  rcases le_or_gt z 0 with h0 | h0
  · rw [f_low h0]; norm_num
  · lift z to ℕ using h0.le
    have h1 : 1 ≤ z := by omega
    rw [f_nat h1 (by omega)]
    have := H_ge_one h1
    positivity

/-- The weight does not increase with the gap: this is what makes burning money useless. -/
lemma f_step {k : ℕ} (hk : 1 ≤ k) (z : ℤ) : f k (z + 1) ≤ f k z := by
  rcases lt_or_ge (k : ℤ) (z + 1) with h | h
  · rw [f_high h]; exact f_nonneg k z
  rcases lt_trichotomy z 0 with h0 | h0 | h0
  · rw [f_low (by omega), f_low (by omega)]
  · subst h0
    rw [f_low le_rfl, show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, f_nat le_rfl hk, H_one]
    norm_num
  · lift z to ℕ using h0.le
    have h1 : 1 ≤ z := by omega
    have hz : (1 : ℝ) ≤ z := by exact_mod_cast h1
    have hH := H_ge_one h1
    rw [show (z : ℤ) + 1 = ((z + 1 : ℕ) : ℤ) by push_cast; ring, f_nat (by omega) (by omega),
      f_nat h1 (by omega), H_succ]
    push_cast
    have e : (H z + 1 / ((z : ℝ) + 1)) / (((z : ℝ) + 1) * (z + 1 + 1)) =
        (H z * (z + 1) + 1) / ((z + 1) ^ 2 * (z + 2)) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z + 1))
      (by nlinarith : (0 : ℝ) ≤ 2 * H z * (z + 1) - z)]

/-- Gap between buyer `j` (value `j + k`) and seller `i` (value `i`). -/
def gap (k i j : ℕ) : ℤ := (j : ℤ) + k - i

/-! ## Summing the shading constraints -/

/-- Buyer `j + 1` may report `j`, seller `i` may report `i + 1`: both raise the reported pair by the
    same step of the gap, and in the sum all payments but the burned money cancel. -/
lemma core {k N : ℕ} (hk : 1 ≤ k) {x pB pS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (h : IsMechanism (fun i => (i.val : ℝ)) (fun j => (j.val : ℝ) + k)
      (fun i j => f k (gap k i j)) x pB pS) :
    ∑ i, ∑ j, x i j * (f k (gap k i.val j.val + 1) * ((gap k i.val j.val : ℝ) + 2) -
      f k (gap k i.val j.val) * (gap k i.val j.val : ℝ)) ≤ 0 := by
  -- buyers
  let UB : Fin (N + 1) → ℝ := fun j =>
    ∑ i : Fin (N + 1), f k (gap k i j) * (((j.val : ℝ) + k) * x i j - pB i j)
  let gB : Fin (N + 1) → ℝ := fun j =>
    ∑ i : Fin (N + 1), f k (gap k i j + 1) * (((j.val : ℝ) + k + 1) * x i j - pB i j)
  have hB : ∑ j, gB j ≤ ∑ j, UB j := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := UB)]
    have h0 : gB (Fin.last N) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [f_high (by have := i.isLt; simp only [gap, Fin.val_last]; omega), zero_mul]
    have h1 : 0 ≤ UB 0 := h.buyer_IR 0
    have h2 : ∑ j : Fin N, gB j.castSucc ≤ ∑ j : Fin N, UB j.succ := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans (le_of_eq ?_) (h.buyer_IC j.succ j.castSucc)
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : gap k i.val j.castSucc.val + 1 = gap k i.val j.succ.val := by
        simp only [gap, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      rw [e]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
    linarith
  -- sellers
  let US : Fin (N + 1) → ℝ := fun i =>
    ∑ j : Fin (N + 1), f k (gap k i j) * (pS i j - (i.val : ℝ) * x i j)
  let gS : Fin (N + 1) → ℝ := fun i =>
    ∑ j : Fin (N + 1), f k (gap k i j + 1) * (pS i j - ((i.val : ℝ) - 1) * x i j)
  have hS : ∑ i, gS i ≤ ∑ i, US i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := US)]
    have h0 : gS 0 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [f_high (by simp only [gap, Fin.val_zero]; omega), zero_mul]
    have h1 : 0 ≤ US (Fin.last N) := h.seller_IR (Fin.last N)
    have h2 : ∑ i : Fin N, gS i.succ ≤ ∑ i : Fin N, US i.castSucc := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (le_of_eq ?_) (h.seller_IC i.castSucc i.succ)
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : gap k i.succ.val j.val + 1 = gap k i.castSucc.val j.val := by
        simp only [gap, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      rw [e]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
    linarith
  have hB' : ∑ i, ∑ j, f k (gap k i.val j.val + 1) * (((j.val : ℝ) + k + 1) * x i j - pB i j) ≤
      ∑ i, ∑ j, f k (gap k i.val j.val) * (((j.val : ℝ) + k) * x i j - pB i j) := by
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (N + 1)) (f := fun i j : Fin (N + 1) =>
      f k (gap k i.val j.val) * (((j.val : ℝ) + k) * x i j - pB i j))]
    exact hB
  have hburn : 0 ≤ ∑ i, ∑ j, (f k (gap k i.val j.val) - f k (gap k i.val j.val + 1)) *
      (pB i j - pS i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (f_step hk _)) (sub_nonneg.mpr (h.wbb i j))
  have hall : ∑ i, ∑ j, x i j * (f k (gap k i.val j.val + 1) * ((gap k i.val j.val : ℝ) + 2) -
        f k (gap k i.val j.val) * (gap k i.val j.val : ℝ)) =
      (∑ i, ∑ j, f k (gap k i.val j.val + 1) * (((j.val : ℝ) + k + 1) * x i j - pB i j)) -
        (∑ i, ∑ j, f k (gap k i.val j.val) * (((j.val : ℝ) + k) * x i j - pB i j)) +
      ((∑ i, gS i) - ∑ i, US i) -
      ∑ i, ∑ j, (f k (gap k i.val j.val) - f k (gap k i.val j.val + 1)) * (pB i j - pS i j) := by
    simp only [gS, US, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : ((gap k i.val j.val : ℤ) : ℝ) = (j.val : ℝ) + k - i.val := by
      simp only [gap]; push_cast; ring
    rw [e]; ring
  rw [hall]; linarith

/-! ## From the summed constraint to a bound on the gains from trade -/

/-- What is left at gap `z` after the summed constraint has been used `H k * m` times. -/
def r (k m : ℕ) (z : ℤ) : ℝ :=
  (if z = k then (H k * m + 1) * H k / (k + 1) else 0) +
    (if (m : ℤ) ≤ z ∧ z < k then H k / m else 0)

lemma r_nonneg {k m : ℕ} (hk : 1 ≤ k) (z : ℤ) : 0 ≤ r k m z := by
  have := H_ge_one hk
  unfold r; split_ifs <;> positivity

lemma pointwise {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (z : ℤ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    f k z * ((z : ℝ) * x) ≤
      H k * m * (x * (f k (z + 1) * ((z : ℝ) + 2) - f k z * z)) + r k m z := by
  have hH := H_ge_one hk
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr := r_nonneg (m := m) hk z
  have hA : 0 ≤ H k * m := by positivity
  rcases lt_or_ge (k : ℤ) z with h | h
  · rw [f_high h, f_high (by omega : (k : ℤ) < z + 1)]; simpa using hr
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [f_low hz.le, f_low (by omega : z + 1 ≤ 0)]
    have : (z : ℝ) < 0 := by exact_mod_cast hz
    have a : (z : ℝ) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this.le h0
    have b : 0 ≤ H k * m * x := by positivity
    nlinarith
  · subst hz
    have : 0 ≤ f k (0 + 1) := f_nonneg _ _
    have : 0 ≤ H k * m * (x * (f k (0 + 1) * 2)) := by positivity
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_add, sub_zero] at *
    linarith
  lift z to ℕ using hz.le
  have hz1 : 1 ≤ z := by omega
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hHz := H_ge_one hz1
  have hHzk : H z ≤ H k := H_mono (by omega)
  have ef : f k (z : ℤ) * ((z : ℤ) : ℝ) = H z / (z + 1) := by
    rw [f_nat hz1 (by omega)]; push_cast; field_simp
  rcases h.lt_or_eq with hlt | heq
  · have ef' : f k ((z : ℤ) + 1) * (((z : ℤ) : ℝ) + 2) = H z / (z + 1) + 1 / (z + 1) ^ 2 := by
      rw [show (z : ℤ) + 1 = ((z + 1 : ℕ) : ℤ) by push_cast; ring, f_nat (by omega) (by omega),
        H_succ]
      push_cast; field_simp; ring
    rw [← mul_assoc, ef, ef', add_sub_cancel_left]
    by_cases hzm : z + 1 ≤ m
    · have hzm' : (z : ℝ) + 1 ≤ m := by exact_mod_cast hzm
      have key : H z / (z + 1) ≤ H k * m * (1 / ((z : ℝ) + 1) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : H z * (z + 1) ≤ H k * m := mul_le_mul hHzk hzm' (by positivity) (by positivity)
        nlinarith
      have := mul_le_mul_of_nonneg_right key h0
      linarith
    · have hrz : r k m z = H k / m := by
        have a : ¬ ((z : ℤ) = k) := by omega
        have b : (m : ℤ) ≤ z ∧ (z : ℤ) < k := by omega
        simp [r, a, b]
      have hzm' : (m : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast (not_le.mp hzm).le
      have key : H z / (z + 1) ≤ H k / m := div_le_div₀ (by positivity) hHzk (by positivity) hzm'
      have a : H z / (z + 1) * x ≤ H z / (z + 1) := mul_le_of_le_one_right (by positivity) h1
      have b : 0 ≤ H k * m * (x * (1 / ((z : ℝ) + 1) ^ 2)) := by positivity
      rw [hrz]; linarith
  · have hzk : z = k := by omega
    subst hzk
    have hrz : r z m z = (H z * m + 1) * H z / (z + 1) := by simp [r]
    rw [← mul_assoc, ef, f_high (by omega : (z : ℤ) < z + 1), hrz, zero_mul, zero_sub]
    have a : H z / (z + 1) * x ≤ H z / (z + 1) := mul_le_of_le_one_right (by positivity) h1
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ H z * m + 1)
    have e1 : (H z * m + 1) * H z / (z + 1) = (H z * m + 1) * (H z / (z + 1)) := by ring
    rw [e1]; nlinarith

lemma inj_sum_le {α β : Type*} [Fintype α] [Fintype β] {φ : α → β} (hφ : Function.Injective φ)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) : ∑ a, g (φ a) ≤ ∑ b, g b := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := φ) (f := g) (fun a _ b _ h => hφ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg b

/-- In one row every gap occurs at most once. -/
lemma row_r {k m N : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ∑ j : Fin (N + 1), r k m (gap k i j.val) ≤ (H k * m + 1) * H k / (k + 1) + k * (H k / m) := by
  classical
  have hH := H_ge_one hk
  have hinj : Function.Injective fun j : Fin (N + 1) => gap k i j.val := by
    intro a b hab; apply Fin.ext; simp only [gap] at hab; omega
  have h1 : ∑ j : Fin (N + 1), r k m (gap k i j.val) ≤ ∑ z ∈ Finset.Icc (0 : ℤ) k, r k m z := by
    rw [← Finset.sum_image (s := Finset.univ) (g := fun j : Fin (N + 1) => gap k i j.val)
      (f := r k m) (fun a _ b _ h => hinj h)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left (s₂ := Finset.Icc (0 : ℤ) k)) fun z _ _ => r_nonneg hk z).trans
      (le_of_eq (Finset.sum_subset Finset.subset_union_right fun z _ hz => ?_).symm)
    have hz' : ¬ (0 ≤ z ∧ z ≤ k) := fun hh => hz (Finset.mem_Icc.mpr hh)
    have a : ¬ z = k := by omega
    have b : ¬ ((m : ℤ) ≤ z ∧ z < k) := by omega
    simp [r, a, b]
  refine h1.trans ?_
  unfold r
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite_eq']; split_ifs
    · exact le_rfl
    · positivity
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (Finset.filter (fun z : ℤ => (m : ℤ) ≤ z ∧ z < k) (Finset.Icc 0 k)) ⊆
        Finset.Ico (0 : ℤ) k := by
      intro z hz; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hz ⊢; omega
    have := Finset.card_le_card this
    rw [Int.card_Ico] at this
    have h3 : (Finset.filter (fun z : ℤ => (m : ℤ) ≤ z ∧ z < k) (Finset.Icc 0 k)).card ≤ k := by
      simpa using this
    exact_mod_cast h3

/-- Upper bound for every mechanism. -/
lemma gft_le {k m N : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {x pB pS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (h : IsMechanism (fun i => (i.val : ℝ)) (fun j => (j.val : ℝ) + k)
      (fun i j => f k (gap k i j)) x pB pS) :
    GFT (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
      (fun i j => f k (gap k i j)) x ≤
      ((N + 1 : ℕ) : ℝ) * ((H k * m + 1) * H k / (k + 1) + k * (H k / m)) := by
  have hA : 0 ≤ H k * m := by have := H_ge_one hk; positivity
  have h1 : GFT (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
      (fun i j => f k (gap k i j)) x ≤
      H k * m * (∑ i, ∑ j, x i j * (f k (gap k i.val j.val + 1) * ((gap k i.val j.val : ℝ) + 2) -
        f k (gap k i.val j.val) * (gap k i.val j.val : ℝ))) +
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), r k m (gap k i.val j.val) := by
    unfold GFT
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have e : (j.val : ℝ) + k - i.val = ((gap k i.val j.val : ℤ) : ℝ) := by
      simp only [gap]; push_cast; ring
    rw [e]
    exact pointwise hk hm _ (h.x_nonneg i j) (h.x_le_one i j)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hA (core hk h)
  have h3 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), r k m (gap k i.val j.val) ≤
      ∑ _i : Fin (N + 1), ((H k * m + 1) * H k / (k + 1) + k * (H k / m)) :=
    Finset.sum_le_sum fun i _ => row_r hk i.val
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h3
  linarith

/-- `H 1/2 + H 2/3 + ... + H n/(n+1)` grows like the square of `H n`. -/
lemma harmonic_sum (n : ℕ) :
    (H (n + 1) ^ 2 - 1) / 3 ≤ ∑ d ∈ Finset.range n, H (d + 1) / ((d : ℝ) + 2) := by
  induction n with
  | zero => simp [H_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, H_succ (n + 1)]
    have h1 := H_ge_one (show 1 ≤ n + 1 by omega)
    push_cast
    have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [e]
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hp1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := by positivity
      linarith
    have e2 : H (n + 1) / ((n : ℝ) + 2) = H (n + 1) * (1 / ((n : ℝ) + 2)) := by ring
    rw [e2]
    nlinarith [mul_nonneg hp.le (by linarith : 0 ≤ H (n + 1) - 1 / ((n : ℝ) + 2))]

/-- Lower bound for the first best. -/
lemma fb_ge {k N : ℕ} (hN : N + 1 = 2 * k) :
    (k : ℝ) * ((H (k + 1) ^ 2 - 1) / 3) ≤
      firstBest (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
        (fun i j => f k (gap k i j)) := by
  have hnn : ∀ i j : Fin (N + 1),
      0 ≤ f k (gap k i.val j.val) * max 0 ((j.val : ℝ) + k - (i.val : ℝ)) :=
    fun i j => mul_nonneg (f_nonneg _ _) (le_max_left _ _)
  let ρ : Fin k → Fin (N + 1) := fun t => ⟨k + t.val, by have := t.isLt; omega⟩
  have hρ : Function.Injective ρ := by
    intro a b hab; apply Fin.ext; have := congrArg Fin.val hab; simp only [ρ] at this; omega
  have hrow : ∀ t : Fin k, (H (k + 1) ^ 2 - 1) / 3 ≤
      ∑ j : Fin (N + 1), f k (gap k (ρ t).val j.val) * max 0 ((j.val : ℝ) + k - ((ρ t).val : ℝ)) := by
    intro t
    let ψ : Fin k → Fin (N + 1) := fun d => ⟨t.val + d.val + 1, by
      have := t.isLt; have := d.isLt; omega⟩
    have hψ : Function.Injective ψ := by
      intro a b hab; apply Fin.ext; have := congrArg Fin.val hab; simp only [ψ] at this; omega
    refine le_trans ?_ (inj_sum_le hψ (hnn (ρ t)))
    refine (harmonic_sum k).trans (le_of_eq ?_)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := d.isLt
    have e1 : gap k (ρ t).val (ψ d).val = ((d.val + 1 : ℕ) : ℤ) := by
      simp only [gap, ρ, ψ]; push_cast; ring
    have e2 : ((ψ d).val : ℝ) + k - ((ρ t).val : ℝ) = (d.val : ℝ) + 1 := by
      simp only [ρ, ψ]; push_cast; ring
    rw [e1, e2, f_nat (by omega) (by omega), max_eq_right (by positivity)]
    push_cast; field_simp; ring
  unfold firstBest
  refine le_trans ?_ (inj_sum_le hρ fun i => Finset.sum_nonneg fun j _ => hnn i j)
  calc (k : ℝ) * ((H (k + 1) ^ 2 - 1) / 3) = ∑ _t : Fin k, (H (k + 1) ^ 2 - 1) / 3 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun t _ => hrow t

lemma H_unbounded (C : ℝ) : ∃ n, C ≤ H n :=
  (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop C).exists

/-- The first best is at least `1/ε` times what any mechanism gets (weights not yet normalised). -/
lemma ratio {ε : ℝ} (hε : 0 < ε) : ∃ k N : ℕ, 1 ≤ k ∧ N + 1 = 2 * k ∧
    0 < firstBest (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
        (fun i j => f k (gap k i j)) ∧
    ∀ x pB pS : Fin (N + 1) → Fin (N + 1) → ℝ,
      IsMechanism (fun i => (i.val : ℝ)) (fun j => (j.val : ℝ) + k)
        (fun i j => f k (gap k i j)) x pB pS →
      GFT (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
        (fun i j => f k (gap k i j)) x ≤
      ε * firstBest (fun i : Fin (N + 1) => (i.val : ℝ)) (fun j : Fin (N + 1) => (j.val : ℝ) + k)
        (fun i j => f k (gap k i j)) := by
  obtain ⟨T, hT⟩ := exists_nat_ge (48 / ε + 2)
  have hTr : (2 : ℝ) ≤ T := by have : 0 < 48 / ε := by positivity
                               linarith
  have hT2 : 2 ≤ T := by exact_mod_cast hTr
  obtain ⟨m, hm⟩ := H_unbounded (24 * T / ε + 2)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm
      have : (0 : ℝ) < 24 * T / ε := by positivity
      simp [H] at hm; linarith
    · exact h
  -- k + 1 = T * m
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = T * m := ⟨T * m - 1, by have : 1 ≤ T * m := Nat.mul_pos (by omega) hm1
                                                        omega⟩
  have hmk : m ≤ k := by nlinarith
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hH : 24 * T / ε + 2 ≤ H k := hm.trans (H_mono hmk)
  have hH2 : 2 ≤ H k := by have : (0 : ℝ) < 24 * T / ε := by positivity
                           linarith
  have hkr : (k : ℝ) + 1 = T * m := by exact_mod_cast hk
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  refine ⟨k, 2 * k - 1, hk1, by omega, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (fb_ge (by omega))
    have : H k ≤ H (k + 1) := H_mono (by omega)
    have : 0 < (H (k + 1) ^ 2 - 1) / 3 := by nlinarith
    positivity
  · intro x pB pS h
    refine (gft_le hk1 hm1 h).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fb_ge (by omega)) hε.le)
    have hc : ((2 * k - 1 + 1 : ℕ) : ℝ) = 2 * k := by
      rw [show 2 * k - 1 + 1 = 2 * k by omega]; push_cast; ring
    rw [hc]
    -- the two parts of the bound
    have p1 : (H k * m + 1) * H k / (k + 1) ≤ 2 * H k ^ 2 / T := by
      rw [hkr, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ H k * m := by nlinarith
      have : (H k * m + 1) * H k ≤ 2 * (H k * m) * H k := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ T)]
    have p2 : k * (H k / m) ≤ T * H k := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have : (k : ℝ) ≤ T * m := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ H k)]
    have p3 : H k ^ 2 / 6 ≤ (H (k + 1) ^ 2 - 1) / 3 := by
      have : H k ≤ H (k + 1) := H_mono (by omega)
      nlinarith
    have p4 : 2 * H k ^ 2 / T ≤ ε * H k ^ 2 / 24 := by
      have : 48 / ε ≤ T := by linarith
      rw [div_le_iff₀ hε] at this
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (H k))]
    have p5 : T * H k ≤ ε * H k ^ 2 / 24 := by
      have : 24 * T / ε ≤ H k := by linarith
      rw [div_le_iff₀ hε] at this
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ H k)]
    have p6 : (H k * m + 1) * H k / (k + 1) + k * (H k / m) ≤ ε * H k ^ 2 / 12 := by linarith
    calc 2 * (k : ℝ) * ((H k * m + 1) * H k / (k + 1) + k * (H k / m))
        ≤ 2 * k * (ε * H k ^ 2 / 12) := mul_le_mul_of_nonneg_left p6 (by positivity)
      _ = ε * (k * (H k ^ 2 / 6)) := by ring
      _ ≤ ε * (k * ((H (k + 1) ^ 2 - 1) / 3)) := by gcongr

/-- **Main theorem.** No constant fraction of the first-best gains from trade can be guaranteed by
    BIC, interim IR, weakly budget-balanced mechanisms when values are correlated: for every
    `ε > 0` there are finitely many nonnegative, pairwise different values for each side and a joint
    probability distribution `w` with positive first best, for which every such mechanism gets at
    most `ε` times the first best. -/
theorem no_constant_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s b : Fin n → ℝ) (w : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ b j) ∧ StrictMono s ∧ StrictMono b ∧
      (∀ i j, 0 ≤ w i j) ∧ ∑ i, ∑ j, w i j = 1 ∧
      0 < firstBest s b w ∧
      ∀ x pB pS : Fin n → Fin n → ℝ, IsMechanism s b w x pB pS →
        GFT s b w x ≤ ε * firstBest s b w := by
  obtain ⟨k, N, hk, hN, hfb, hall⟩ := ratio hε
  set s : Fin (N + 1) → ℝ := fun i => (i.val : ℝ)
  set b : Fin (N + 1) → ℝ := fun j => (j.val : ℝ) + k
  set u : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j => f k (gap k i j)
  have hu : ∀ i j, 0 ≤ u i j := fun i j => f_nonneg _ _
  have hW0 : 0 ≤ ∑ i, ∑ j, u i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hu i j
  have hW : 0 < ∑ i, ∑ j, u i j := by
    refine lt_of_le_of_ne hW0 fun h0 => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hu i j).mp h0.symm
    have h2 : ∀ i j, u i j = 0 := fun i j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu i j).mp (h1 i (Finset.mem_univ i)) j
        (Finset.mem_univ j)
    have : firstBest s b u = 0 := by simp [firstBest, h2]
    exact hfb.ne' this
  set c := (∑ i, ∑ j, u i j)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hW
  have hF : firstBest s b (fun i j => c * u i j) = c * firstBest s b u := by
    simp only [firstBest, Finset.mul_sum, mul_assoc]
  refine ⟨N + 1, s, b, fun i j => c * u i j, fun i => by positivity, fun j => by positivity,
    ?_, ?_, fun i j => mul_nonneg hc0.le (hu i j), ?_, ?_, ?_⟩
  · intro a a' h; show (a.val : ℝ) < a'.val; exact_mod_cast h
  · intro a a' h; show (a.val : ℝ) + k < a'.val + k
    have : (a.val : ℝ) < a'.val := by exact_mod_cast h
    linarith
  · simp only [← Finset.mul_sum]; exact inv_mul_cancel₀ hW.ne'
  · rw [hF]; exact mul_pos hc0 hfb
  · intro x pB pS h
    have h1 := hall x pB pS (h.scale hc0)
    have hG : GFT s b (fun i j => c * u i j) x = c * GFT s b u x := by
      simp only [GFT, Finset.mul_sum, mul_assoc]
    rw [hF, hG]
    calc c * GFT s b u x ≤ c * (ε * firstBest s b u) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = ε * (c * firstBest s b u) := by ring

end MoneyBurning

#print axioms MoneyBurning.no_constant_approximation
