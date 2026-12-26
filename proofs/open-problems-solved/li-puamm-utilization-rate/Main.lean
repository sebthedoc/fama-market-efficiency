import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
Li, Chaliasos, Xu, arXiv:2611.41626v1, Section 5.2, page 9: "Whether U* grows faster than sqrt(n)
remains open". Setting: X_1, ..., X_n i.i.d. Bernoulli(p); CVaR_σ(Y) = min_η η + E(Y - η)^+ / σ;
f(u) = CVaR_σ1(u·X) - CVaR_σ2(u·X); U* = 1 / min of f over the simplex; σ1 < σ2, p < σ2.
Below: U* ≤ C sqrt(n) with C depending on p, σ1, σ2 only.
-/

open Finset

namespace PuAMM

variable {n : ℕ}

/-- weight of one outcome -/
def c (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- probability of the outcome vector `x` under i.i.d. Bernoulli(p) -/
def w (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, c p (x i)

/-- expectation -/
def E (p : ℝ) (F : (Fin n → Bool) → ℝ) : ℝ := ∑ x, w p x * F x

/-- the payout `X_i ∈ {0,1}` -/
def X (x : Fin n → Bool) (i : Fin n) : ℝ := if x i then 1 else 0

/-- the pooled liability `u · X` -/
def dot (u : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, u i * X x i

/-- `CVaR_σ(Y) = min_η η + E(Y-η)^+ / σ` (written as an infimum) -/
noncomputable def CVaR (p σ : ℝ) (Y : (Fin n → Bool) → ℝ) : ℝ :=
  ⨅ η : ℝ, (η + E p (fun x => max (Y x - η) 0) / σ)

/-- `f(u) = CVaR_σ1(u·X) - CVaR_σ2(u·X)`, their eq. (3) -/
noncomputable def f (p σ1 σ2 : ℝ) (u : Fin n → ℝ) : ℝ := CVaR p σ1 (dot u) - CVaR p σ2 (dot u)

/-- `U* = 1 / m`, `m = min_{u ∈ simplex} f(u)`, their eq. (6) and Theorem 2 -/
noncomputable def Ustar (p σ1 σ2 : ℝ) (n : ℕ) : ℝ :=
  1 / sInf {y | ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ y = f p σ1 σ2 u}

/-! ### Expectation -/

lemma w_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Fin n → Bool) : 0 ≤ w p x :=
  prod_nonneg fun i _ => by unfold c; split_ifs <;> linarith

lemma w_sum (p : ℝ) : ∑ x : Fin n → Bool, w p x = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun _ b => c p b)
  rw [Fintype.piFinset_univ] at h
  unfold w
  rw [← h]
  simp [c]

lemma E_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {F G : (Fin n → Bool) → ℝ} (h : ∀ x, F x ≤ G x) :
    E p F ≤ E p G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (w_nonneg h0 h1 x)

lemma E_add (p : ℝ) (F G : (Fin n → Bool) → ℝ) : E p (fun x => F x + G x) = E p F + E p G := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_smul (p a : ℝ) (F : (Fin n → Bool) → ℝ) : E p (fun x => a * F x) = a * E p F := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma E_const (p a : ℝ) : E p (fun _ : Fin n → Bool => a) = a := by
  simp only [E, ← sum_mul, w_sum, one_mul]

lemma E_sum {ι : Type*} (p : ℝ) (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ) :
    E p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, E p (F i) := by
  simp only [E, mul_sum]; exact sum_comm

lemma E_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {F : (Fin n → Bool) → ℝ} (h : ∀ x, 0 ≤ F x) :
    0 ≤ E p F := sum_nonneg fun x _ => mul_nonneg (w_nonneg h0 h1 x) (h x)

/-- average over the coordinate `j` first -/
lemma E_split (p : ℝ) (j : Fin n) (F : (Fin n → Bool) → ℝ) :
    E p F = E p (fun x => p * F (Function.update x j true) + (1 - p) * F (Function.update x j false)) := by
  classical
  let fl : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x j (!x j)
  have hfl : Function.Involutive fl := fun x => by
    funext i; by_cases h : i = j
    · subst h; simp [fl]
    · simp [fl, h]
  let R : (Fin n → Bool) → ℝ := fun x => ∏ i ∈ univ.erase j, c p (x i)
  have hw : ∀ x, w p x = c p (x j) * R x := fun x => (mul_prod_erase univ _ (mem_univ j)).symm
  have hR : ∀ x b, R (Function.update x j b) = R x := fun x b =>
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have key : ∀ G : (Fin n → Bool) → ℝ, 2 * E p G
      = ∑ x, R x * (p * G (Function.update x j true) + (1 - p) * G (Function.update x j false)) := by
    intro G
    have h1 : E p G = ∑ x, w p (fl x) * G (fl x) :=
      (Equiv.sum_comp (hfl.toPerm) (fun x => w p x * G x)).symm
    rw [two_mul]
    nth_rewrite 2 [h1]
    unfold E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hself : ∀ b, x j = b → Function.update x j b = x := fun b hb => by rw [← hb]; simp
    rw [hw, hw]
    simp only [fl, hR, Function.update_self]
    cases hx : x j
    · rw [hself false hx]; simp [c]; ring
    · rw [hself true hx]; simp [c]; ring
  have h1 := key F
  have h2 := key (fun x => p * F (Function.update x j true) + (1 - p) * F (Function.update x j false))
  simp only [Function.update_idem] at h2
  have : 2 * E p F = 2 * E p (fun x => p * F (Function.update x j true)
      + (1 - p) * F (Function.update x j false)) := by
    rw [h1, h2]; exact sum_congr rfl fun x _ => by ring
  linarith

/-! ### Moments of the centred sum -/

/-- `∑_{i ∈ s} u_i (X_i - p)` -/
def cs (p : ℝ) (u : Fin n → ℝ) (s : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ s, u i * (X x i - p)

lemma cs_update {p : ℝ} {u : Fin n → ℝ} {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) (x) (b : Bool) :
    cs p u s (Function.update x j b) = cs p u s x :=
  sum_congr rfl fun i hi => by
    have : i ≠ j := fun e => hj (e ▸ hi)
    simp [X, this]

lemma cs_insert_update {p : ℝ} {u : Fin n → ℝ} {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) (x)
    (b : Bool) : cs p u (insert j s) (Function.update x j b)
      = u j * ((if b then 1 else 0) - p) + cs p u s x := by
  have h : cs p u (insert j s) (Function.update x j b)
      = u j * (X (Function.update x j b) j - p) + cs p u s (Function.update x j b) := sum_insert hj
  rw [h, cs_update hj]; simp [X]

lemma moments {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : Fin n → ℝ) (s : Finset (Fin n)) :
    E p (cs p u s) = 0 ∧ E p (fun x => cs p u s x ^ 2) = p * (1 - p) * ∑ i ∈ s, u i ^ 2 ∧
    E p (fun x => cs p u s x ^ 4) ≤ 3 * (∑ i ∈ s, u i ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cs, E]
  | insert j s hj ih =>
    obtain ⟨i1, i2, i4⟩ := ih
    have i1' : E p (fun x => cs p u s x) = 0 := i1
    set S := ∑ i ∈ s, u i ^ 2
    have hS : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
    rw [sum_insert hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [E_split p j]
      have e : (fun x => p * cs p u (insert j s) (Function.update x j true)
          + (1 - p) * cs p u (insert j s) (Function.update x j false)) = cs p u s := by
        funext x; rw [cs_insert_update hj, cs_insert_update hj]; simp; ring
      rw [e, i1]
    · rw [E_split p j]
      have e : (fun x => p * cs p u (insert j s) (Function.update x j true) ^ 2
          + (1 - p) * cs p u (insert j s) (Function.update x j false) ^ 2)
          = fun x => cs p u s x ^ 2 + p * (1 - p) * u j ^ 2 := by
        funext x; rw [cs_insert_update hj, cs_insert_update hj]; simp; ring
      rw [e, E_add, E_const, i2]; ring
    · rw [E_split p j]
      have e : (fun x => p * cs p u (insert j s) (Function.update x j true) ^ 4
          + (1 - p) * cs p u (insert j s) (Function.update x j false) ^ 4)
          = fun x => cs p u s x ^ 4 + (6 * (p * (1 - p)) * u j ^ 2 * cs p u s x ^ 2
            + (4 * (p * (1 - p) * (1 - 2 * p)) * u j ^ 3 * cs p u s x
            + p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) * u j ^ 4)) := by
        funext x; rw [cs_insert_update hj, cs_insert_update hj]; simp; ring
      rw [e, E_add, E_add, E_add, E_smul, E_smul, E_const, i1', i2]
      have hv : p * (1 - p) ≤ 1 := by nlinarith
      have hv0 : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
      have hm : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith
      have hm0 : 0 ≤ (1 - p) ^ 3 + p ^ 3 := by have : 0 ≤ 1 - p := by linarith
                                               positivity
      have a1 : p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) ≤ 1 := mul_le_one₀ hv hm0 hm
      have a2 : (p * (1 - p)) * (p * (1 - p)) ≤ 1 := mul_le_one₀ hv hv0 hv
      have hu : 0 ≤ u j ^ 2 := sq_nonneg _
      have b1 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ u j ^ 4)
      have b2 := mul_le_mul_of_nonneg_right a2 (mul_nonneg hu hS)
      nlinarith [sq_nonneg (u j ^ 2)]

/-! ### Quantile and CVaR -/

/-- indicator -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind, h]

lemma quantile {p τ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht0 : 0 ≤ τ) (ht : τ ≤ 1) (Y : (Fin n → Bool) → ℝ) :
    ∃ q, τ ≤ E p (fun x => ind (q ≤ Y x)) ∧ E p (fun x => ind (q < Y x)) ≤ τ := by
  classical
  let S := univ.filter fun x => τ ≤ E p (fun z => ind (Y x ≤ Y z))
  have hS : S.Nonempty := by
    obtain ⟨x, -, hx⟩ := exists_min_image univ Y univ_nonempty
    refine ⟨x, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : (fun z => ind (Y x ≤ Y z)) = fun _ => (1:ℝ) := funext fun z => ind_pos (hx z (mem_univ _))
    rw [this, E_const]; exact ht
  obtain ⟨x, hxS, hx⟩ := exists_max_image S Y hS
  refine ⟨Y x, (mem_filter.1 hxS).2, ?_⟩
  by_cases hT : (univ.filter fun z => Y x < Y z).Nonempty
  · obtain ⟨y, hyT, hy⟩ := exists_min_image _ Y hT
    have hxy : Y x < Y y := (mem_filter.1 hyT).2
    have hyS : y ∉ S := fun h => absurd (hx y h) (not_le.2 hxy)
    have h2 : E p (fun z => ind (Y y ≤ Y z)) < τ := by
      by_contra h; exact hyS (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
    refine le_trans (E_mono h0 h1 fun z => ?_) h2.le
    by_cases hz : Y x < Y z
    · rw [ind_pos hz, ind_pos (hy z (mem_filter.2 ⟨mem_univ _, hz⟩))]
    · rw [ind_neg hz]; exact ind_nonneg _
  · have : (fun z => ind (Y x < Y z)) = fun _ => (0:ℝ) := funext fun z => ind_neg fun hz =>
      hT ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
    rw [this, E_const]; exact ht0

lemma cvar_le {p σ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (Y : (Fin n → Bool) → ℝ) (q : ℝ) :
    CVaR p σ Y ≤ q + E p (fun x => max (Y x - q) 0) / σ := by
  refine ciInf_le (f := fun η : ℝ => η + E p (fun x => max (Y x - η) 0) / σ) ⟨E p Y, ?_⟩ q
  rintro _ ⟨η, rfl⟩
  have a : E p Y - η ≤ E p (fun x => max (Y x - η) 0) := by
    have : E p Y - η = E p (fun x => Y x + -η) := by rw [E_add, E_const]; ring
    rw [this]; exact E_mono h0 h1 fun x => by rw [← sub_eq_add_neg]; exact le_max_left _ _
  have b : 0 ≤ E p (fun x => max (Y x - η) 0) := by
    exact E_nonneg h0 h1 fun x => le_max_right _ _
  have := le_div_self b hs hs1
  simp only; linarith

lemma le_cvar {p σ τ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hs : 0 < σ) (hst : σ ≤ τ)
    (Y : (Fin n → Bool) → ℝ) {q : ℝ} (hq1 : τ ≤ E p (fun x => ind (q ≤ Y x)))
    (hq2 : E p (fun x => ind (q < Y x)) ≤ τ) :
    q + E p (fun x => max (Y x - q) 0) / τ ≤ CVaR p σ Y := by
  have ht : 0 < τ := hs.trans_le hst
  refine le_ciInf fun η => ?_
  have b : 0 ≤ E p (fun x => max (Y x - η) 0) := by
    exact E_nonneg h0 h1 fun x => le_max_right _ _
  have c1 : E p (fun x => max (Y x - η) 0) / τ ≤ E p (fun x => max (Y x - η) 0) / σ :=
    div_le_div_of_nonneg_left b hs hst
  have main : E p (fun x => max (Y x - q) 0) + (q - η) * τ ≤ E p (fun x => max (Y x - η) 0) := by
    rcases le_total q η with h | h
    · have : E p (fun x => max (Y x - q) 0 + (q - η) * ind (q < Y x))
          ≤ E p (fun x => max (Y x - η) 0) := E_mono h0 h1 fun x => by
        by_cases hx : q < Y x
        · rw [ind_pos hx, max_eq_left (by linarith)]
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [ind_neg hx, max_eq_right (by linarith)]; simp
      rw [E_add, E_smul] at this
      nlinarith
    · have : E p (fun x => max (Y x - q) 0 + (q - η) * ind (q ≤ Y x))
          ≤ E p (fun x => max (Y x - η) 0) := E_mono h0 h1 fun x => by
        by_cases hx : q ≤ Y x
        · rw [ind_pos hx, max_eq_left (by linarith)]
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [ind_neg hx, max_eq_right (by linarith)]; simp
      rw [E_add, E_smul] at this
      nlinarith
  have d := div_le_div_of_nonneg_right main ht.le
  rw [add_div, mul_div_assoc, div_self ht.ne'] at d
  linarith

/-! ### The main estimate -/

lemma dot_update (u : Fin n → ℝ) (x : Fin n → Bool) (j : Fin n) :
    dot u (Function.update x j true) = dot u (Function.update x j false) + u j := by
  classical
  unfold dot
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i => u i * X (Function.update x j false) i) (mem_univ j)]
  have : ∀ b, ∑ i ∈ univ.erase j, u i * X (Function.update x j b) i = ∑ i ∈ univ.erase j, u i * X x i :=
    fun b => sum_congr rfl fun i hi => by simp [X, ne_of_mem_erase hi]
  rw [this, this]; simp [X]; ring

lemma dot_eq (p : ℝ) (u : Fin n → ℝ) (x : Fin n → Bool) : dot u x = cs p u univ x + p * ∑ i, u i := by
  unfold dot cs
  rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

/-- the correlation of the excess over the quantile with the centred sum -/
lemma corr {p τ q : ℝ} (h0 : 0 < p) (h1 : p < 1) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hq1 : τ ≤ E p (fun x => ind (q ≤ dot u x))) :
    p * (τ - p) * ∑ i, u i ^ 2 ≤ E p (fun x => max (dot u x - q) 0 * cs p u univ x) := by
  have hj : ∀ j, p * (τ - p) * u j ^ 2 ≤ E p (fun x => u j * ((X x j - p) * max (dot u x - q) 0)) := by
    intro j
    set A0 := E p (fun x => ind (q ≤ dot u (Function.update x j false)))
    have hA : τ - p ≤ (1 - p) * A0 := by
      rw [E_split p j] at hq1
      have : E p (fun x => p * ind (q ≤ dot u (Function.update x j true))
          + (1 - p) * ind (q ≤ dot u (Function.update x j false)))
          ≤ p + (1 - p) * A0 := by
        rw [E_add, E_smul, E_smul]
        have := E_mono (n := n) h0.le h1.le (F := fun x => ind (q ≤ dot u (Function.update x j true)))
          (G := fun _ => 1) fun x => ind_le_one _
        rw [E_const] at this
        nlinarith
      linarith
    have hB : u j * A0 ≤ E p (fun x => max (dot u (Function.update x j true) - q) 0
        - max (dot u (Function.update x j false) - q) 0) := by
      rw [← E_smul]
      refine E_mono h0.le h1.le fun x => ?_
      rw [dot_update]
      have := hu j
      by_cases hx : q ≤ dot u (Function.update x j false)
      · rw [ind_pos hx, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [ind_neg hx, mul_zero, sub_nonneg]
        exact max_le_max (by linarith) le_rfl
    rw [E_smul, E_split p j]
    have e : (fun x => p * ((X (Function.update x j true) j - p) * max (dot u (Function.update x j true) - q) 0)
        + (1 - p) * ((X (Function.update x j false) j - p) * max (dot u (Function.update x j false) - q) 0))
        = fun x => p * (1 - p) * (max (dot u (Function.update x j true) - q) 0
        - max (dot u (Function.update x j false) - q) 0) := by
      funext x; simp [X]; ring
    rw [e, E_smul]
    have s1 : p * (1 - p) * (u j * A0) ≤ _ :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg h0.le (by linarith))
    have s2 := mul_le_mul_of_nonneg_left s1 (hu j)
    have s3 := mul_le_mul_of_nonneg_left hA (mul_nonneg h0.le (sq_nonneg (u j)))
    linarith
  calc p * (τ - p) * ∑ i, u i ^ 2 = ∑ i, p * (τ - p) * u i ^ 2 := by rw [mul_sum]
    _ ≤ ∑ j, E p (fun x => u j * ((X x j - p) * max (dot u x - q) 0)) := sum_le_sum fun j _ => hj j
    _ = E p (fun x => max (dot u x - q) 0 * cs p u univ x) := by
      rw [← E_sum]; congr 1; funext x
      unfold cs; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- Chebyshev: the quantile is not far below the mean -/
lemma quantile_ge {p τ q : ℝ} (h0 : 0 < p) (h1 : p < 1) (u : Fin n → ℝ)
    (hq2 : E p (fun x => ind (q < dot u x)) ≤ τ) :
    (1 - τ) * (max (p * ∑ i, u i - q) 0) ^ 2 ≤ ∑ i, u i ^ 2 := by
  set d := max (p * ∑ i, u i - q) 0
  have hd : 0 ≤ d := le_max_right _ _
  have hS : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h : E p (fun x => d ^ 2 + -(d ^ 2) * ind (q < dot u x)) ≤ E p (fun x => cs p u univ x ^ 2) := by
    refine E_mono h0.le h1.le fun x => ?_
    by_cases hx : q < dot u x
    · rw [ind_pos hx]; nlinarith [sq_nonneg (cs p u univ x)]
    · rw [ind_neg hx, mul_zero, add_zero]
      rcases le_total (p * ∑ i, u i - q) 0 with hh | hh
      · have : d = 0 := max_eq_right hh
        rw [this]; nlinarith [sq_nonneg (cs p u univ x)]
      · have hd' : d = p * ∑ i, u i - q := max_eq_left hh
        have := dot_eq p u x
        have hc : cs p u univ x ≤ -d := by rw [hd']; linarith
        nlinarith
  rw [E_add, E_const, E_smul, (moments h0.le h1.le u univ).2.1] at h
  have hv : p * (1 - p) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hv hS, mul_le_mul_of_nonneg_left hq2 (sq_nonneg d)]

/-- pointwise truncation -/
lemma trunc {g F D K s : ℝ} (hK : 0 < K) (hs : 0 < s) (hF : 0 ≤ F) (hD : 0 ≤ D) (hFg : F ≤ |g| + D * s) :
    F * g ≤ K * s * F + (1 + D / K) / (K ^ 2 * s ^ 2) * g ^ 4 := by
  have hKs : 0 < K * s := mul_pos hK hs
  have hc : 0 ≤ (1 + D / K) / (K ^ 2 * s ^ 2) := by positivity
  have hg : F * g ≤ F * |g| := mul_le_mul_of_nonneg_left (le_abs_self g) hF
  rcases le_total |g| (K * s) with h | h
  · have : F * |g| ≤ F * (K * s) := mul_le_mul_of_nonneg_left h hF
    nlinarith [mul_nonneg hc (by positivity : 0 ≤ g ^ 4)]
  · have h2 : D * s ≤ D / K * |g| := by
      calc D * s = D / K * (K * s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have h3 : F * |g| ≤ (1 + D / K) * |g| ^ 2 := by nlinarith [abs_nonneg g]
    have h4 : |g| ^ 2 ≤ g ^ 4 / (K ^ 2 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : (K * s) ^ 2 ≤ |g| ^ 2 := pow_le_pow_left₀ hKs.le h 2
      have h6 : g ^ 4 = |g| ^ 2 * |g| ^ 2 := by rw [sq_abs]; ring
      rw [h6]
      calc |g| ^ 2 * (K ^ 2 * s ^ 2) = |g| ^ 2 * (K * s) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    have h7 : (1 + D / K) * |g| ^ 2 ≤ (1 + D / K) * (g ^ 4 / (K ^ 2 * s ^ 2)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : (1 + D / K) * (g ^ 4 / (K ^ 2 * s ^ 2)) = (1 + D / K) / (K ^ 2 * s ^ 2) * g ^ 4 := by ring
    nlinarith [mul_nonneg hKs.le hF]

/-- For every direction, `f(u) ≥ c ‖u‖₂` with `c > 0` depending on `p, σ1, σ2` only. -/
theorem f_ge_norm {p σ1 σ2 : ℝ} (h0 : 0 < p) (h1 : p < 1) (hs1 : 0 < σ1) (hs12 : σ1 < σ2) (hs2 : σ2 < 1)
    (hp : p < σ2) : ∃ C > 0, ∀ (n : ℕ) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) →
      C * √(∑ i, u i ^ 2) ≤ f p σ1 σ2 u := by
  obtain ⟨τ, hτ1, hτ2⟩ := exists_between (max_lt hs12 hp)
  have ht1 : σ1 < τ := (le_max_left _ _).trans_lt hτ1
  have htp : p < τ := (le_max_right _ _).trans_lt hτ1
  have ht0 : 0 < τ := hs1.trans ht1
  have ht : τ < 1 := hτ2.trans hs2
  have h1t : 0 < 1 - τ := by linarith
  let D := 1 / (1 - τ)
  have hD : 1 ≤ D := by simp only [D]; rw [le_div_iff₀ h1t]; linarith
  have ha : 0 < p * (τ - p) := mul_pos h0 (by linarith)
  -- a cut-off K with 3 (1 + D/K) / K² ≤ p(τ-p)/2
  let K := 1 + 6 * (1 + D) / (p * (τ - p))
  have hK1 : 1 ≤ K := by have : 0 ≤ 6 * (1 + D) / (p * (τ - p)) := by positivity
                         simp only [K]; linarith
  have hK : 0 < K := by linarith
  have hKa : 6 * (1 + D) ≤ p * (τ - p) * K := by
    simp only [K]; rw [mul_add (p * (τ - p)) 1, mul_div_cancel₀ _ ha.ne']; linarith
  have hcut : 3 * ((1 + D / K) / K ^ 2) ≤ p * (τ - p) / 2 := by
    have e1 : (1 + D / K) / K ^ 2 ≤ (1 + D) / K := by
      rw [div_le_div_iff₀ (by positivity) hK]
      have : D / K ≤ D := div_le_self (by linarith) hK1
      have h2 : K ≤ K ^ 2 := by nlinarith
      exact mul_le_mul (by linarith) h2 hK.le (by linarith)
    have e2 : (1 + D) / K ≤ p * (τ - p) / 6 := by rw [div_le_iff₀ hK]; linarith
    linarith
  have hgap : 0 < 1 / τ - 1 / σ2 := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt ht0 hτ2
  refine ⟨(1 / τ - 1 / σ2) * (p * (τ - p) / (2 * K)), by positivity, fun n u hu => ?_⟩
  set S := ∑ i, u i ^ 2 with hSdef
  have hS : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨q, hq1, hq2⟩ := quantile h0.le h1.le ht0.le ht.le (dot u)
  set F : (Fin n → Bool) → ℝ := fun x => max (dot u x - q) 0 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => le_max_right _ _
  have hEF : 0 ≤ E p F := by
    exact E_nonneg h0.le h1.le hF0
  have hlow : (1 / τ - 1 / σ2) * E p F ≤ f p σ1 σ2 u := by
    have a := le_cvar h0.le h1.le hs1 ht1.le (dot u) hq1 hq2
    have b := cvar_le h0.le h1.le (hs1.trans hs12) hs2.le (dot u) q
    unfold f
    have e : (1 / τ - 1 / σ2) * E p F = E p F / τ - E p F / σ2 := by ring
    rw [e]; linarith
  have hmain : p * (τ - p) / (2 * K) * √S ≤ E p F := by
    rcases hS.eq_or_lt with h | hSpos
    · rw [← h, Real.sqrt_zero, mul_zero]; exact hEF
    have hs : 0 < √S := Real.sqrt_pos.2 hSpos
    have hss : √S ^ 2 = S := Real.sq_sqrt hS
    have hd : max (p * ∑ i, u i - q) 0 ≤ D * √S := by
      have hc := quantile_ge h0 h1 u hq2
      refine le_of_sq_le_sq ?_ (by positivity)
      have : (D * √S) ^ 2 = D ^ 2 * S := by rw [mul_pow, hss]
      rw [this]
      have hD1 : D * (1 - τ) = 1 := by simp only [D]; field_simp
      have h3 := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ D)
      rw [← mul_assoc, hD1, one_mul] at h3
      nlinarith
    have hFg : ∀ x, F x ≤ |cs p u univ x| + D * √S := fun x => by
      have e := dot_eq p u x
      refine max_le ?_ (by positivity)
      have := le_abs_self (cs p u univ x)
      have := le_max_left (p * ∑ i, u i - q) 0
      linarith
    have hc := corr h0 h1 u hu hq1
    have ht' := E_mono h0.le h1.le fun x => trunc hK hs (hF0 x) (by linarith : (0:ℝ) ≤ D) (hFg x)
    rw [E_add, E_smul, E_smul] at ht'
    have h4 := (moments h0.le h1.le u univ).2.2
    have h5 : (1 + D / K) / (K ^ 2 * √S ^ 2) * E p (fun x => cs p u univ x ^ 4) ≤ p * (τ - p) / 2 * S := by
      calc _ ≤ (1 + D / K) / (K ^ 2 * √S ^ 2) * (3 * S ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 3 * ((1 + D / K) / K ^ 2) * S := by rw [hss]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcut hS
    have h6 : p * (τ - p) / 2 * S ≤ K * √S * E p F := by
      have : p * (τ - p) * S ≤ K * √S * E p F + p * (τ - p) / 2 * S := by
        refine hc.trans (ht'.trans ?_)
        exact add_le_add le_rfl h5
      linarith
    have h7 : p * (τ - p) / 2 * √S ≤ K * E p F := by
      refine le_of_mul_le_mul_right ?_ hs
      calc p * (τ - p) / 2 * √S * √S = p * (τ - p) / 2 * √S ^ 2 := by ring
        _ = p * (τ - p) / 2 * S := by rw [hss]
        _ ≤ _ := h6
        _ = K * E p F * √S := by ring
    calc p * (τ - p) / (2 * K) * √S = p * (τ - p) / 2 * √S / K := by field_simp
      _ ≤ E p F := by rw [div_le_iff₀ hK]; linarith
  calc _ = (1 / τ - 1 / σ2) * (p * (τ - p) / (2 * K) * √S) := by ring
    _ ≤ (1 / τ - 1 / σ2) * E p F := mul_le_mul_of_nonneg_left hmain hgap.le
    _ ≤ _ := hlow

/-- The answer: `U* ≤ C √n` for every `n ≥ 1`; `U*` does not grow faster than `√n`. -/
theorem Ustar_le_sqrt {p σ1 σ2 : ℝ} (h0 : 0 < p) (h1 : p < 1) (hs1 : 0 < σ1) (hs12 : σ1 < σ2)
    (hs2 : σ2 < 1) (hp : p < σ2) : ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      0 < Ustar p σ1 σ2 n ∧ Ustar p σ1 σ2 n ≤ C * √n := by
  obtain ⟨c, hc, hf⟩ := f_ge_norm h0 h1 hs1 hs12 hs2 hp
  refine ⟨1 / c, by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have hm : c / √n ≤ sInf {y | ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ y = f p σ1 σ2 u} := by
    refine le_csInf ⟨_, fun _ => 1 / (n:ℝ), fun _ => by positivity, by simp [hn0.ne'], rfl⟩ ?_
    rintro _ ⟨u, hu, hu1, rfl⟩
    refine le_trans ?_ (hf n u hu)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := u)
    rw [hu1, card_univ, Fintype.card_fin] at h
    rw [inv_le_iff_one_le_mul₀ hn0]; linarith
  have hpos : 0 < c / √n := by positivity
  have hm0 := hpos.trans_le hm
  refine ⟨one_div_pos.2 hm0, ?_⟩
  unfold Ustar
  calc _ ≤ 1 / (c / √n) := one_div_le_one_div_of_le hpos hm
    _ = _ := by field_simp

end PuAMM

#print axioms PuAMM.Ustar_le_sqrt
