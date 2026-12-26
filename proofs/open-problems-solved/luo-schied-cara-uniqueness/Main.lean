import Mathlib
/-! Uniqueness of the Nash equilibrium for CARA utility among adapted strategies in the market
impact game of Luo and Schied (arXiv 1807.03813v2, Remark 2.5), for risk aversion `γ > 0`.
Main result: `LS.luo_schied_unique`. Written for Lean 4.36.0 and Mathlib v4.36.0. -/

section
/-! Luo–Schied market impact game, part 1: definitions and algebra. -/
open Finset
noncomputable section
namespace LS

/-- `x ↦ G |x|` is strictly positive definite in the sense of Bochner. -/
def StrictPD (G : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (s : Fin m → ℝ), Function.Injective s → ∀ c : Fin m → ℝ, c ≠ 0 →
    0 < ∑ i, ∑ j, c i * c j * G |s i - s j|

/-- Data of the game with `n` agents. Trading times `t 0 < ... < t N`
(values of `t` beyond `N` are not used). -/
structure Data (n : ℕ) where
  N : ℕ
  t : ℕ → ℝ
  G : ℝ → ℝ
  θ : ℝ
  γ : ℝ
  σ : ℝ
  s0 : ℝ
  X : Fin n → ℝ
  t0 : 0 ≤ t 0
  tmono : StrictMono t
  hG : StrictPD G
  hθ : 0 ≤ θ
  hγ : 0 < γ
  hσ : 0 < σ

variable {n : ℕ} (D : Data n)

namespace Data

/-- Price at time `t k`, eq. (2): `b k` is the unaffected price, `z i m` the shares sold by `i` at `t m`. -/
def price (z : Fin n → ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  b k - ∑ m ∈ range k, D.G (D.t k - D.t m) * ∑ i, z i m

/-- Execution costs, eq. (4). -/
def cost (i : Fin n) (z : Fin n → ℕ → ℝ) (b : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (D.N + 1), (D.G 0 / 2 * z i k ^ 2 - D.price z b k * z i k
    + D.G 0 / 2 * ∑ j ∈ univ.erase i, z i k * z j k + D.θ * z i k ^ 2)

/-- The matrix `Γ̃`, eq. (7). -/
def Gt (m l : ℕ) : ℝ := if m < l then 0 else if m = l then D.G 0 / 2 else D.G (D.t m - D.t l)

def bil (x y : ℕ → ℝ) : ℝ := ∑ m ∈ range (D.N+1), ∑ l ∈ range (D.N+1), x m * D.Gt m l * y l
def dot (x y : ℕ → ℝ) : ℝ := ∑ m ∈ range (D.N+1), x m * y m
/-- what is left to sell after time `j` -/
def rem (x : ℕ → ℝ) (j : ℕ) : ℝ := ∑ l ∈ Ico (j+1) (D.N+1), x l
def risk (k : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ico k D.N, (D.t (j+1) - D.t j) * (D.rem x j * D.rem y j)

lemma bil_add_left (x y w) : D.bil (x + y) w = D.bil x w + D.bil y w := by
  simp only [bil, Pi.add_apply, ← sum_add_distrib]; congr! 2; ring
lemma bil_add_right (x y w) : D.bil w (x + y) = D.bil w x + D.bil w y := by
  simp only [bil, Pi.add_apply, ← sum_add_distrib]; congr! 2; ring
lemma bil_smul_left (c : ℝ) (x w) : D.bil (c • x) w = c * D.bil x w := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, mul_sum]; congr! 2; ring
lemma bil_smul_right (c : ℝ) (x w) : D.bil w (c • x) = c * D.bil w x := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, mul_sum]; congr! 2; ring
lemma dot_add_left (x y w) : D.dot (x + y) w = D.dot x w + D.dot y w := by
  simp only [dot, Pi.add_apply, ← sum_add_distrib]; congr! 1; ring
lemma dot_add_right (x y w) : D.dot w (x + y) = D.dot w x + D.dot w y := by
  simp only [dot, Pi.add_apply, ← sum_add_distrib]; congr! 1; ring
lemma dot_smul_left (c : ℝ) (x w) : D.dot (c • x) w = c * D.dot x w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]; congr! 1; ring
lemma dot_smul_right (c : ℝ) (x w) : D.dot w (c • x) = c * D.dot w x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]; congr! 1; ring
lemma rem_add (x y j) : D.rem (x + y) j = D.rem x j + D.rem y j := by
  simp only [rem, Pi.add_apply, sum_add_distrib]
lemma rem_smul (c : ℝ) (x j) : D.rem (c • x) j = c * D.rem x j := by
  simp only [rem, Pi.smul_apply, smul_eq_mul, mul_sum]
lemma risk_add_left (k x y w) : D.risk k (x + y) w = D.risk k x w + D.risk k y w := by
  simp only [risk, rem_add, ← sum_add_distrib]; congr! 1; ring
lemma risk_add_right (k x y w) : D.risk k w (x + y) = D.risk k w x + D.risk k w y := by
  simp only [risk, rem_add, ← sum_add_distrib]; congr! 1; ring
lemma risk_smul_left (k) (c : ℝ) (x w) : D.risk k (c • x) w = c * D.risk k x w := by
  simp only [risk, rem_smul, mul_sum]; congr! 1; ring
lemma risk_smul_right (k) (c : ℝ) (x w) : D.risk k w (c • x) = c * D.risk k w x := by
  simp only [risk, rem_smul, mul_sum]; congr! 1; ring
lemma risk_comm (k x y) : D.risk k x y = D.risk k y x := by
  simp only [risk]; congr! 1; ring
lemma dot_comm (x y) : D.dot x y = D.dot y x := by simp only [dot]; congr! 1; ring
lemma dot_self_nonneg (x) : 0 ≤ D.dot x x := sum_nonneg fun _ _ => mul_self_nonneg _
lemma risk_self_nonneg (k x) : 0 ≤ D.risk k x x :=
  sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (D.tmono.monotone (Nat.le_succ j))) (mul_self_nonneg _)

lemma bil_congr {x x' y y' : ℕ → ℝ} (h : ∀ l ≤ D.N, x l = x' l) (h' : ∀ l ≤ D.N, y l = y' l) :
    D.bil x y = D.bil x' y' :=
  sum_congr rfl fun m hm => sum_congr rfl fun l hl => by
    rw [h m (by simpa [Nat.lt_succ_iff] using hm), h' l (by simpa [Nat.lt_succ_iff] using hl)]
lemma dot_congr {x x' y y' : ℕ → ℝ} (h : ∀ l ≤ D.N, x l = x' l) (h' : ∀ l ≤ D.N, y l = y' l) :
    D.dot x y = D.dot x' y' :=
  sum_congr rfl fun m hm => by
    have := Nat.lt_succ_iff.1 (mem_range.1 hm); rw [h m this, h' m this]
lemma rem_congr {x x' : ℕ → ℝ} (h : ∀ l ≤ D.N, x l = x' l) (j) : D.rem x j = D.rem x' j :=
  sum_congr rfl fun m hm => h m (Nat.lt_succ_iff.1 (mem_Ico.1 hm).2)
lemma risk_congr {x x' y y' : ℕ → ℝ} (k) (h : ∀ l ≤ D.N, x l = x' l) (h' : ∀ l ≤ D.N, y l = y' l) :
    D.risk k x y = D.risk k x' y' := by
  simp only [risk, D.rem_congr h, D.rem_congr h']

/-- Costs in matrix form. -/
lemma cost_eq (i : Fin n) (z b) :
    D.cost i z b = D.bil (z i) (∑ j, z j) + D.θ * D.dot (z i) (z i) - D.dot b (z i) := by
  simp only [cost, bil, dot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have h1 : ∑ l ∈ range (D.N+1), z i k * D.Gt k l * (∑ j, z j) l
      = z i k * (D.G 0 / 2 * ∑ j, z j k + ∑ m ∈ range k, D.G (D.t k - D.t m) * ∑ j, z j m) := by
    simp only [mul_assoc, ← mul_sum]
    congr 1
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk'), sum_range_succ]
    have e0 : ∑ l ∈ Ico (k+1) (D.N+1), D.Gt k l * (∑ j, z j) l = 0 :=
      sum_eq_zero fun l hl => by
        have : k < l := (mem_Ico.1 hl).1
        simp [Gt, this]
    have e1 : ∑ l ∈ range k, D.Gt k l * (∑ j, z j) l
        = ∑ m ∈ range k, D.G (D.t k - D.t m) * ∑ j, z j m :=
      sum_congr rfl fun l hl => by
        have : l < k := mem_range.1 hl
        simp [Gt, this.not_gt, this.ne', Finset.sum_apply]
    rw [show k.succ = k + 1 from rfl, e0, e1]
    simp [Gt, Finset.sum_apply]; ring
  rw [h1, ← add_sum_erase univ (fun j => z j k) (mem_univ i), price, ← mul_sum]
  simp only [mul_sum]
  have e3 : ∀ s : Finset (Fin n), ∑ j ∈ s, D.G 0 / 2 * (z i k * z j k) = z i k * ∑ j ∈ s, D.G 0 / 2 * z j k :=
    fun s => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [mul_add, e3]
  simp only [← mul_sum]
  ring

/-- `Γ̃` has half the quadratic form of `Γ`. -/
lemma bil_self (x) : 2 * D.bil x x
    = ∑ m ∈ range (D.N+1), ∑ l ∈ range (D.N+1), x m * x l * D.G |D.t m - D.t l| := by
  have h : D.bil x x = ∑ m ∈ range (D.N+1), ∑ l ∈ range (D.N+1), x l * D.Gt l m * x m := by
    rw [bil, sum_comm]
  rw [two_mul]; nth_rewrite 2 [h]
  simp only [bil, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy m l with h | h | h
  · have := D.tmono h
    simp only [Gt, h, h.not_gt, h.ne', ite_true, ite_false]
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 this)]; ring
  · subst h; simp [Gt]; ring
  · have := D.tmono h
    simp only [Gt, h, h.not_gt, h.ne', ite_true, ite_false]
    rw [abs_of_pos (sub_pos.2 this)]; ring

lemma bil_self_eq (x) : 2 * D.bil x x
    = ∑ m : Fin (D.N+1), ∑ l : Fin (D.N+1), x m * x l * D.G |D.t m - D.t l| := by
  rw [bil_self, ← Fin.sum_univ_eq_sum_range (fun m => ∑ l ∈ range (D.N+1), x m * x l * D.G |D.t m - D.t l|)]
  exact sum_congr rfl fun m _ =>
    (Fin.sum_univ_eq_sum_range (fun l => x m * x l * D.G |D.t m - D.t l|) _).symm

lemma bil_self_pos {x : ℕ → ℝ} (h : ∃ l ≤ D.N, x l ≠ 0) : 0 < D.bil x x := by
  obtain ⟨l, hl, hx⟩ := h
  have := D.hG (D.N+1) (fun m => D.t m) (fun a b h => Fin.ext (D.tmono.injective h))
    (fun m => x m) (fun h => hx (congrFun h ⟨l, Nat.lt_succ_of_le hl⟩))
  have h2 := D.bil_self_eq x
  linarith

lemma bil_self_nonneg (x) : 0 ≤ D.bil x x := by
  by_cases h : ∃ l ≤ D.N, x l ≠ 0
  · exact (D.bil_self_pos h).le
  · push Not at h
    have := D.bil_congr (x := x) (x' := 0) (y := x) (y' := 0) (by simpa using h) (by simpa using h)
    rw [this]; simp [bil]

/-- Certainty equivalent of the costs when all trades are known at time `t k`. -/
def M (k : ℕ) (i : Fin n) (z : Fin n → ℕ → ℝ) (β : ℕ → ℝ) : ℝ :=
  D.bil (z i) (∑ j, z j) + D.θ * D.dot (z i) (z i) - D.dot β (z i)
    + D.γ * D.σ^2 / 2 * D.risk k (z i) (z i)
/-- Its derivative in direction `u`, without the term in `β`. -/
def gr (k : ℕ) (i : Fin n) (z : Fin n → ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  D.bil u (∑ j, z j) + D.bil (z i) u + 2 * D.θ * D.dot (z i) u + D.γ * D.σ^2 * D.risk k (z i) u
def cur (k : ℕ) (u : ℕ → ℝ) : ℝ := D.bil u u + D.θ * D.dot u u + D.γ * D.σ^2 / 2 * D.risk k u u

lemma cur_nonneg (k u) : 0 ≤ D.cur k u := by
  have := D.bil_self_nonneg u
  have := D.dot_self_nonneg u
  have := D.risk_self_nonneg k u
  have := D.hθ; have := D.hγ
  unfold cur; positivity

lemma M_line (k i z β) (s : ℝ) (u : ℕ → ℝ) :
    D.M k i (Function.update z i (z i + s • u)) β
      = D.M k i z β + s * (D.gr k i z u - D.dot β u) + s^2 * D.cur k u := by
  have hs : ∑ j, Function.update z i (z i + s • u) j = ∑ j, z j + s • u := by
    rw [sum_update_of_mem (mem_univ i), ← add_sum_erase univ z (mem_univ i), sdiff_singleton_eq_erase]
    abel
  simp only [M, gr, cur, hs, Function.update_self, bil_add_left, bil_add_right, bil_smul_left,
    bil_smul_right, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, risk_add_left,
    risk_add_right, risk_smul_left, risk_smul_right]
  rw [D.risk_comm k u (z i), D.dot_comm u (z i)]; ring

/-- sell one share at `t m` instead of `t N` -/
def e (m : ℕ) : ℕ → ℝ := fun l => (if l = m then 1 else 0) - (if l = D.N then 1 else 0)

lemma dot_e (β : ℕ → ℝ) {m} (hm : m ≤ D.N) : D.dot β (D.e m) = β m - β D.N := by
  simp [dot, e, mul_sub, sum_sub_distrib, hm]

lemma gr_add_right (k i z u u') : D.gr k i z (u + u') = D.gr k i z u + D.gr k i z u' := by
  simp only [gr, bil_add_left, bil_add_right, dot_add_right, risk_add_right]; ring
lemma gr_smul_right (k i z) (c : ℝ) (u) : D.gr k i z (c • u) = c * D.gr k i z u := by
  simp only [gr, bil_smul_left, bil_smul_right, dot_smul_right, risk_smul_right]; ring
lemma gr_congr {z z' : Fin n → ℕ → ℝ} {u u' : ℕ → ℝ} (k i) (h : ∀ j, ∀ l ≤ D.N, z j l = z' j l)
    (h' : ∀ l ≤ D.N, u l = u' l) : D.gr k i z u = D.gr k i z' u' := by
  have hs : ∀ l ≤ D.N, (∑ j, z j) l = (∑ j, z' j) l := fun l hl => by
    simp only [Finset.sum_apply]; exact sum_congr rfl fun j _ => h j l hl
  simp only [gr, D.bil_congr h' hs, D.bil_congr (h i) h', D.dot_congr (h i) h',
    D.risk_congr k (h i) h']
lemma gr_add_left (k i z z' u) : D.gr k i (z + z') u = D.gr k i z u + D.gr k i z' u := by
  simp only [gr, Pi.add_apply, sum_add_distrib, bil_add_left, bil_add_right, dot_add_left,
    risk_add_left]; ring
lemma gr_smul_left (k i) (c : ℝ) (z u) : D.gr k i (c • z) u = c * D.gr k i z u := by
  simp only [gr, Pi.smul_apply, ← smul_sum, bil_smul_left, bil_smul_right, dot_smul_left,
    risk_smul_left]; ring

/-- The first-order system from time `k` on has only the zero solution. -/
lemma unique0 (k : ℕ) (δ : Fin n → ℕ → ℝ) (h0 : ∀ i, ∀ l < k, l ≤ D.N → δ i l = 0)
    (hs : ∀ i, ∑ l ∈ range (D.N+1), δ i l = 0)
    (hg : ∀ i, ∀ m, k ≤ m → m ≤ D.N → D.gr k i δ (D.e m) = 0) :
    ∀ i, ∀ l ≤ D.N, δ i l = 0 := by
  have h1 : ∀ i, D.gr k i δ (δ i) = 0 := fun i => by
    have e1 : ∀ l ≤ D.N, δ i l = (∑ m ∈ range (D.N+1), δ i m • D.e m) l := fun l hl => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_sub, sum_sub_distrib,
        ← sum_mul, hs i]
      simp [hl]
    rw [D.gr_congr k i (fun _ _ _ => rfl) e1]
    have : ∀ s : Finset ℕ, D.gr k i δ (∑ m ∈ s, δ i m • D.e m)
        = ∑ m ∈ s, δ i m * D.gr k i δ (D.e m) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using D.gr_smul_right k i δ 0 0
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, gr_add_right, gr_smul_right, ih]
    rw [this]
    refine sum_eq_zero fun m hm => ?_
    have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
    by_cases hk : m < k
    · rw [h0 i m hk hm', zero_mul]
    · rw [hg i m (not_lt.1 hk) hm', mul_zero]
  have h2 : D.bil (∑ j, δ j) (∑ j, δ j) + ∑ i, (D.bil (δ i) (δ i) + 2 * D.θ * D.dot (δ i) (δ i)
      + D.γ * D.σ^2 * D.risk k (δ i) (δ i)) = 0 := by
    have h3 : ∀ (s : Finset (Fin n)) w, D.bil (∑ j ∈ s, δ j) w = ∑ j ∈ s, D.bil (δ j) w := fun s w => by
      induction s using Finset.induction_on with
      | empty => simp [bil]
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, bil_add_left, ih]
    rw [h3, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by have := h1 i; unfold gr at this; linarith
  have hp : ∀ i, 0 ≤ 2 * D.θ * D.dot (δ i) (δ i) + D.γ * D.σ^2 * D.risk k (δ i) (δ i) := fun i => by
    have := D.dot_self_nonneg (δ i)
    have := D.risk_self_nonneg k (δ i)
    have := D.hθ; have := D.hγ
    positivity
  intro i l hl
  by_contra hne
  have h4 := D.bil_self_pos ⟨l, hl, hne⟩
  have h5 := D.bil_self_nonneg (∑ j, δ j)
  have h6 : D.bil (δ i) (δ i) ≤ ∑ i, (D.bil (δ i) (δ i) + 2 * D.θ * D.dot (δ i) (δ i)
      + D.γ * D.σ^2 * D.risk k (δ i) (δ i)) := by
    refine le_trans ?_ (single_le_sum (f := fun i => D.bil (δ i) (δ i) + 2 * D.θ * D.dot (δ i) (δ i)
      + D.γ * D.σ^2 * D.risk k (δ i) (δ i)) (fun j _ => ?_) (mem_univ i))
    · have := hp i; linarith
    · have := hp j; have := D.bil_self_nonneg (δ j); linarith
  linarith

/-- extension by zero -/
def ext (z : Fin n → Fin (D.N+1) → ℝ) : Fin n → ℕ → ℝ :=
  fun i l => if h : l < D.N+1 then z i ⟨l, h⟩ else 0

/-- From time `k` on the trades are a fixed linear function of the past ones and the positions. -/
lemma solve (k : ℕ) : ∃ L : ((Fin n → Fin (D.N+1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → Fin (D.N+1) → ℝ),
    ∀ z : Fin n → ℕ → ℝ, (∀ i, ∀ m, k ≤ m → m ≤ D.N → D.gr k i z (D.e m) = 0) →
      ∀ i (l : Fin (D.N+1)), z i l
        = L (fun i m => if (m : ℕ) < k then z i m else 0, fun i => ∑ l ∈ range (D.N+1), z i l) i l := by
  let T : (Fin n → Fin (D.N+1) → ℝ) →ₗ[ℝ] ((Fin n → Fin (D.N+1) → ℝ) × (Fin n → ℝ)) :=
    { toFun z := (fun i m => if (m : ℕ) < k then z i m else D.gr k i (D.ext z) (D.e m),
        fun i => ∑ l, z i l)
      map_add' z z' := by
        have : D.ext (z + z') = D.ext z + D.ext z' := by
          funext i l; by_cases h : l < D.N + 1 <;> simp [ext, h]
        ext i m
        · simp only [this, gr_add_left, Pi.add_apply, Prod.fst_add]; split_ifs <;> rfl
        · simp [sum_add_distrib]
      map_smul' c z := by
        have : D.ext (c • z) = c • D.ext z := by
          funext i l; by_cases h : l < D.N + 1 <;> simp [ext, h]
        ext i m
        · simp only [this, gr_smul_left, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> rfl
        · simp [mul_sum] }
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : ∀ i (m : Fin (D.N+1)), (if (m : ℕ) < k then z i m else D.gr k i (D.ext z) (D.e m)) = 0 :=
      fun i m => congrFun (congrFun (congrArg Prod.fst hz) i) m
    have h2 : ∀ i, ∑ l, z i l = 0 := fun i => congrFun (congrArg Prod.snd hz) i
    have := D.unique0 k (D.ext z) (fun i l hl hN => ?_) (fun i => ?_) (fun i m hk hN => ?_)
    · ext i l
      have h := this i l (Nat.lt_succ_iff.1 l.2)
      have hl : (l : ℕ) < D.N + 1 := l.2
      simp only [ext, hl, dite_true] at h
      simpa using h
    · have := h1 i ⟨l, Nat.lt_succ_of_le hN⟩
      simpa [ext, hl, Nat.lt_succ_iff, hN] using this
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Eq.trans (sum_congr rfl fun l _ => ?_) (h2 i)
      have hl : (l : ℕ) < D.N + 1 := l.2
      simp only [ext, hl, dite_true]
    · have := h1 i ⟨m, Nat.lt_succ_of_le hN⟩
      simpa [hk.not_gt] using this
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨L, fun z hz i l => ?_⟩
  have h := LinearMap.congr_fun hL (fun i l => z i l)
  have hT' : T (fun i l => z i l) = ((fun i (m : Fin (D.N+1)) => if (m : ℕ) < k then z i m else 0),
      fun i => ∑ l ∈ range (D.N+1), z i l) := by
    ext i m
    · change (if (m : ℕ) < k then z i m else D.gr k i (D.ext fun i l => z i l) (D.e m)) = _
      change _ = (if (m : ℕ) < k then z i m else 0)
      split_ifs with hm
      · rfl
      · rw [D.gr_congr k i (z' := z) (u' := D.e m) (fun j l hl => by simp [ext, Nat.lt_succ_iff, hl])
          (fun _ _ => rfl)]
        exact hz i m (not_lt.1 hm) (Nat.lt_succ_iff.1 m.2)
    · exact Fin.sum_univ_eq_sum_range (fun l => z i l) _
  rw [← hT']
  exact (congrFun (congrFun h i) l).symm
end Data
end LS
end
end

section
/-! Part 2: Gaussian increments that are independent of the past. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace LS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `B` is a Brownian motion for the filtration `F` (only what is needed: start at 0, adapted,
increments Gaussian with variance `t - s` and independent of the past). -/
structure IsBM (B : ℝ → Ω → ℝ) (F : Filtration ℝ mΩ) (μ : Measure Ω) : Prop where
  zero : ∀ᵐ ω ∂μ, B 0 ω = 0
  adapted : ∀ t, 0 ≤ t → Measurable[F t] (B t)
  law : ∀ s t, 0 ≤ s → s ≤ t →
    μ.map (fun ω => B t ω - B s ω) = gaussianReal 0 (Real.toNNReal (t - s))
  indep : ∀ s t, 0 ≤ s → s ≤ t →
    Indep (F s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) μ

lemma lintegral_exp_gauss (b : ℝ) (τ : NNReal) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b * x)) ∂(gaussianReal 0 τ)
      = ENNReal.ofReal (Real.exp (τ * b ^ 2 / 2)) := by
  have h := mgf_gaussianReal (p := gaussianReal 0 τ) (X := id) (μ := 0) (v := τ) (by simp) b
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal b)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp only [mgf, id] at h
  rw [h]; simp

section
/-- freezing: a coefficient known in the past times an independent Gaussian increment -/
lemma freeze {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {q b δ : Ω → ℝ} (hq : Measurable[m] q)
    (hb : Measurable[m] b) (hδ : Measurable δ) {τ : NNReal} (hl : μ.map δ = gaussianReal 0 τ)
    (hi : Indep m (MeasurableSpace.comap δ inferInstance) μ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + b ω * δ ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + τ * b ω ^ 2 / 2)) ∂μ := by
  have hW : Measurable[m] fun ω => (q ω, b ω) := hq.prodMk hb
  have hW' : Measurable fun ω => (q ω, b ω) := hW.mono hm le_rfl
  have ind : IndepFun (fun ω => (q ω, b ω)) δ μ :=
    indep_of_indep_of_le_left hi (measurable_iff_comap_le.1 hW)
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hW'.aemeasurable hδ.aemeasurable).1 ind
  have mf : Measurable fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (Real.exp (p.1.1 + p.1.2 * p.2)) := by
    fun_prop
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + b ω * δ ω)) ∂μ
      = ∫⁻ p, ENNReal.ofReal (Real.exp (p.1.1 + p.1.2 * p.2))
          ∂(μ.map fun ω => ((q ω, b ω), δ ω)) := by
        rw [lintegral_map mf (hW'.prodMk hδ)]
    _ = ∫⁻ w, ∫⁻ x, ENNReal.ofReal (Real.exp (w.1 + w.2 * x)) ∂(gaussianReal 0 τ)
          ∂(μ.map fun ω => (q ω, b ω)) := by
        rw [hp, hl, lintegral_prod _ mf.aemeasurable]
    _ = ∫⁻ w, ENNReal.ofReal (Real.exp (w.1 + τ * w.2 ^ 2 / 2)) ∂(μ.map fun ω => (q ω, b ω)) := by
        refine lintegral_congr fun w => ?_
        simp only [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_gauss]
    _ = _ := by rw [lintegral_map (by fun_prop) hW']

end
lemma integrable_exp_abs {B : ℝ → Ω → ℝ} {F : Filtration ℝ mΩ} (hB : IsBM B F μ) {t : ℝ}
    (ht : 0 ≤ t) (K : ℝ) (hK : 0 ≤ K) : Integrable (fun ω => Real.exp (K * |B t ω|)) μ := by
  have hm : Measurable (B t) := (hB.adapted t ht).mono (F.le t) le_rfl
  have h0 : Measurable (B 0) := (hB.adapted 0 le_rfl).mono (F.le 0) le_rfl
  have hl : μ.map (B t) = gaussianReal 0 (Real.toNNReal (t - 0)) := by
    rw [← hB.law 0 t le_rfl ht]
    refine Measure.map_congr ?_
    filter_upwards [hB.zero] with ω h; simp [h]
  have h1 : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * B t ω)) μ := fun c => by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (t - 0)) c
    rw [← hl] at this
    exact this.comp_measurable hm
  refine Integrable.mono' ((h1 K).add (h1 (-K))) (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  simp only [Pi.add_apply]
  rcases abs_cases (B t ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-K * B t ω)]
  · have : K * -B t ω = -K * B t ω := by ring
    rw [this]; linarith [Real.exp_pos (K * B t ω)]

lemma integrable_exp_sum {B : ℝ → Ω → ℝ} {F : Filtration ℝ mΩ} (hB : IsBM B F μ) {t : ℕ → ℝ}
    (ht : ∀ l, 0 ≤ t l) (N : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    Integrable (fun ω => Real.exp (K * ∑ l ∈ Finset.range (N+1), |B (t l) ω|)) μ := by
  have hm : ∀ l, Measurable (B (t l)) := fun l => (hB.adapted _ (ht l)).mono (F.le _) le_rfl
  refine Integrable.mono' (integrable_finsetSum (Finset.range (N+1)) fun l _ =>
    integrable_exp_abs hB (ht l) (K * (N+1)) (by positivity)) (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  obtain ⟨m, hm1, hm2⟩ := Finset.exists_max_image (Finset.range (N+1)) (fun l => |B (t l) ω|) ⟨0, by simp⟩
  have h1 : ∑ l ∈ Finset.range (N+1), |B (t l) ω| ≤ (N+1) * |B (t m) ω| := by
    have := Finset.sum_le_card_nsmul _ _ _ hm2
    simpa using this
  refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum
    (f := fun l => Real.exp (K * (N+1) * |B (t l) ω|)) (fun l _ => (Real.exp_pos _).le) hm1)
  calc K * ∑ l ∈ Finset.range (N+1), |B (t l) ω| ≤ K * ((N+1) * |B (t m) ω|) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ = _ := by ring
end LS
end

section
/-! Part 3: the game of Luo and Schied (Definitions 2.1 and 2.2(b)) and uniqueness of its
Nash equilibrium for CARA utility among adapted strategies. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace LS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- the unaffected price at the trading times, Bachelier model (1) -/
def Data.S0 (D : Data n) (B : ℝ → Ω → ℝ) (ω : Ω) (k : ℕ) : ℝ := D.s0 + D.σ * B (D.t k) ω

/-- the class `𝒳(x, 𝕋)`: adapted, bounded, total `x` -/
structure Adm (D : Data n) (F : Filtration ℝ mΩ) (x : ℝ) (ξ : ℕ → Ω → ℝ) : Prop where
  meas : ∀ l ≤ D.N, Measurable[F (D.t l)] (ξ l)
  bdd : ∀ l ≤ D.N, ∃ C, ∀ ω, |ξ l ω| ≤ C
  total : ∀ ω, ∑ l ∈ range (D.N+1), ξ l ω = x

/-- costs of agent `i` when the agents use `Ξ` -/
def Cost (D : Data n) (B : ℝ → Ω → ℝ) (i : Fin n) (Ξ : Fin n → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  D.cost i (fun j l => Ξ j l ω) (D.S0 B ω)

/-- CARA utility function -/
def u (γ x : ℝ) : ℝ := 1 / γ * (1 - Real.exp (-γ * x))

/-- expected utility of the revenues -/
def Util (D : Data n) (B : ℝ → Ω → ℝ) (μ : Measure Ω) (i : Fin n) (Ξ : Fin n → ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, u D.γ (- Cost D B i Ξ ω) ∂μ

/-- Nash equilibrium for CARA utility maximization, Definition 2.2(b) -/
def Nash (D : Data n) (B : ℝ → Ω → ℝ) (F : Filtration ℝ mΩ) (μ : Measure Ω)
    (Ξ : Fin n → ℕ → Ω → ℝ) : Prop :=
  ∀ i, Adm D F (D.X i) (Ξ i) ∧ ∀ η, Adm D F (D.X i) η →
    Util D B μ i (Function.update Ξ i η) ≤ Util D B μ i Ξ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Data n} {B : ℝ → Ω → ℝ} {F : Filtration ℝ mΩ}

lemma tpos (D : Data n) (l : ℕ) : 0 ≤ D.t l := D.t0.trans (D.tmono.monotone (Nat.zero_le l))
lemma Bmeas (hB : IsBM B F μ) {l k : ℕ} (h : l ≤ k) : Measurable[F (D.t k)] (B (D.t l)) :=
  (hB.adapted _ (tpos D l)).mono (F.mono (D.tmono.monotone h)) le_rfl

/-- risk term of coefficients `a` -/
def R2 (D : Data n) (r : ℕ) (a : ℕ → ℝ) : ℝ := D.risk r a a

lemma meas_risk {k : ℕ} {a : ℕ → Ω → ℝ} (ha : ∀ l ≤ D.N, Measurable[F (D.t k)] (a l)) (r : ℕ) :
    Measurable[F (D.t k)] fun ω => D.risk r (fun l => a l ω) (fun l => a l ω) := by
  have h : ∀ j, Measurable[F (D.t k)] fun ω => D.rem (fun l => a l ω) j := fun j =>
    Finset.measurable_fun_sum _ fun l hl => ha l (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2)
  exact Finset.measurable_fun_sum _ fun j _ => ((h j).mul (h j)).const_mul _

/-- The mean of the exponential when all coefficients are known at time `t k`. -/
lemma level (hB : IsBM B F μ) {k : ℕ} (hk : k ≤ D.N) {q : Ω → ℝ} (hq : Measurable[F (D.t k)] q)
    {a : ℕ → Ω → ℝ} (ha : ∀ l ≤ D.N, Measurable[F (D.t k)] (a l)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + ∑ l ∈ range (D.N+1), a l ω * B (D.t l) ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l k)) ω
          + D.risk k (fun l => a l ω) (fun l => a l ω) / 2)) ∂μ := by
  have step : ∀ d, k + d ≤ D.N →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l (k+d))) ω
          + D.risk (k+d) (fun l => a l ω) (fun l => a l ω) / 2)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω + ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l k)) ω
          + D.risk k (fun l => a l ω) (fun l => a l ω) / 2)) ∂μ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← ih (by omega)]
      set r := k + d with hr
      have hrk : F (D.t k) ≤ F (D.t r) := F.mono (D.tmono.monotone (by omega))
      have hts : D.t r ≤ D.t (r+1) := D.tmono.monotone (Nat.le_succ r)
      have hb : Measurable[F (D.t r)] fun ω => D.rem (fun l => a l ω) r :=
        Finset.measurable_fun_sum _ fun l hl =>
          (ha l (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2)).mono hrk le_rfl
      have hQ : Measurable[F (D.t r)] fun ω => q ω
          + ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l r)) ω
          + D.risk (r+1) (fun l => a l ω) (fun l => a l ω) / 2 := by
        refine Measurable.add (Measurable.add (hq.mono hrk le_rfl) ?_)
          (((meas_risk ha (r+1)).mono hrk le_rfl).div_const 2)
        exact Finset.measurable_fun_sum _ fun l hl =>
          ((ha l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).mono hrk le_rfl).mul
            (Bmeas hB (min_le_right l r))
      have hδ : Measurable fun ω => B (D.t (r+1)) ω - B (D.t r) ω :=
        ((Bmeas hB le_rfl).mono (F.le _) le_rfl).sub ((Bmeas hB le_rfl).mono (F.le _) le_rfl)
      have key := freeze (F.le (D.t r)) hQ hb hδ (hB.law _ _ (tpos D r) hts) (hB.indep _ _ (tpos D r) hts)
      convert key using 5 with ω ω
      · have : ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l (r+1))) ω
            = ∑ l ∈ range (D.N+1), a l ω * B (D.t (min l r)) ω
              + D.rem (fun l => a l ω) r * (B (D.t (r+1)) ω - B (D.t r) ω) := by
          have hle : r + 1 ≤ D.N + 1 := by omega
          have p1 : ∑ l ∈ range (r+1), a l ω * B (D.t (min l (r+1))) ω
              = ∑ l ∈ range (r+1), a l ω * B (D.t (min l r)) ω := sum_congr rfl fun l hl => by
            have : l < r + 1 := Finset.mem_range.1 hl
            rw [min_eq_left (by omega), min_eq_left (by omega)]
          have p2 : ∑ l ∈ Ico (r+1) (D.N+1), a l ω * B (D.t (min l (r+1))) ω
              = ∑ l ∈ Ico (r+1) (D.N+1), a l ω * B (D.t (min l r)) ω
                + D.rem (fun l => a l ω) r * (B (D.t (r+1)) ω - B (D.t r) ω) := by
            rw [Data.rem, sum_mul, ← sum_add_distrib]
            refine sum_congr rfl fun l hl => ?_
            have : r + 1 ≤ l := (Finset.mem_Ico.1 hl).1
            rw [min_eq_right this, min_eq_right (by omega)]; ring
          rw [← sum_range_add_sum_Ico _ hle, p1, p2, ← add_assoc, sum_range_add_sum_Ico _ hle]
        rw [show k + (d+1) = r + 1 by omega, this]; ring
      · have h1 : D.risk r (fun l => a l ω) (fun l => a l ω)
            = (D.t (r+1) - D.t r) * (D.rem (fun l => a l ω) r * D.rem (fun l => a l ω) r)
              + D.risk (r+1) (fun l => a l ω) (fun l => a l ω) := by
          rw [Data.risk, sum_eq_sum_Ico_succ_bot (by omega)]; rfl
        rw [h1, Real.coe_toNNReal _ (sub_nonneg.2 hts)]; ring
  have h := step (D.N - k) (by omega)
  rw [show k + (D.N - k) = D.N by omega] at h
  rw [← h]
  refine lintegral_congr fun ω => ?_
  congr 2
  have h1 : D.risk D.N (fun l => a l ω) (fun l => a l ω) = 0 := by simp [Data.risk]
  rw [h1, zero_div, add_zero]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [min_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]

lemma meas_bil {m : MeasurableSpace Ω} {x y : ℕ → Ω → ℝ} (hx : ∀ l ≤ D.N, Measurable[m] (x l))
    (hy : ∀ l ≤ D.N, Measurable[m] (y l)) :
    Measurable[m] fun ω => D.bil (fun l => x l ω) (fun l => y l ω) :=
  Finset.measurable_fun_sum _ fun a ha => Finset.measurable_fun_sum _ fun b hb =>
    ((hx a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).mul_const _).mul
      (hy b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)))
lemma meas_dot {m : MeasurableSpace Ω} {x y : ℕ → Ω → ℝ} (hx : ∀ l ≤ D.N, Measurable[m] (x l))
    (hy : ∀ l ≤ D.N, Measurable[m] (y l)) :
    Measurable[m] fun ω => D.dot (fun l => x l ω) (fun l => y l ω) :=
  Finset.measurable_fun_sum _ fun a ha =>
    (hx a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).mul (hy a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))

/-- unaffected price stopped at time `t k` -/
def Data.βk (D : Data n) (B : ℝ → Ω → ℝ) (k : ℕ) (ω : Ω) (l : ℕ) : ℝ := D.S0 B ω (min l k)

lemma sum_fun {Z : Fin n → ℕ → Ω → ℝ} (ω : Ω) :
    (∑ j, fun l => Z j l ω) = fun l => ∑ j, Z j l ω := by ext l; simp

/-- Certainty equivalent. -/
lemma ce (hB : IsBM B F μ) {k : ℕ} (hk : k ≤ D.N) {Z : Fin n → ℕ → Ω → ℝ}
    (hZ : ∀ j, ∀ l ≤ D.N, Measurable[F (D.t k)] (Z j l)) (i : Fin n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Z ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M k i (fun j l => Z j l ω) (D.βk B k ω))) ∂μ := by
  let q : Ω → ℝ := fun ω => D.γ * (D.bil (fun l => Z i l ω) (fun l => ∑ j, Z j l ω)
      + D.θ * D.dot (fun l => Z i l ω) (fun l => Z i l ω)
      - D.s0 * ∑ l ∈ range (D.N+1), Z i l ω)
  have hq : Measurable[F (D.t k)] q := by
    refine Measurable.const_mul (Measurable.sub (Measurable.add ?_ ?_) ?_) _
    · exact meas_bil (hZ i) fun l hl => Finset.measurable_fun_sum _ fun j _ => hZ j l hl
    · exact (meas_dot (hZ i) (hZ i)).const_mul _
    · exact (Finset.measurable_fun_sum _ fun l hl =>
        hZ i l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).const_mul _
  have h := level hB hk hq (a := fun l ω => -(D.γ * D.σ) * Z i l ω) fun l hl => (hZ i l hl).const_mul _
  convert h using 5 with ω ω
  · rw [Cost, D.cost_eq, sum_fun]
    simp only [q, Data.dot, Data.S0, add_mul, sum_add_distrib, mul_sum, ← sum_sub_distrib]
    simp only [← mul_sum, mul_assoc, neg_mul, sum_neg_distrib]
    have : ∑ x ∈ range (D.N+1), B (D.t x) ω * Z i x ω
        = ∑ x ∈ range (D.N+1), Z i x ω * B (D.t x) ω := sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  · have e1 : (fun l => -(D.γ * D.σ) * Z i l ω) = (-(D.γ * D.σ)) • fun l => Z i l ω := rfl
    rw [e1, D.risk_smul_left, D.risk_smul_right, Data.M, sum_fun]
    simp only [q, Data.dot, Data.βk, Data.S0, add_mul, sum_add_distrib]
    simp only [mul_assoc, neg_mul, sum_neg_distrib, ← mul_sum]
    have : ∑ x ∈ range (D.N+1), B (D.t (min x k)) ω * Z i x ω
        = ∑ x ∈ range (D.N+1), Z i x ω * B (D.t (min x k)) ω := sum_congr rfl fun _ _ => by ring
    rw [this]; ring
end LS
end
end

section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace LS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Data n} {B : ℝ → Ω → ℝ} {F : Filtration ℝ mΩ}

lemma le_of_mem {N l : ℕ} (h : l ∈ range (N+1)) : l ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 h)

lemma cost_congr (i : Fin n) {z z' : Fin n → ℕ → ℝ} (b) (h : ∀ j, ∀ l ≤ D.N, z j l = z' j l) :
    D.cost i z b = D.cost i z' b := by
  have hs : ∀ l ≤ D.N, (∑ j, z j) l = (∑ j, z' j) l := fun l hl => by
    simp only [Finset.sum_apply]; exact sum_congr rfl fun j _ => h j l hl
  rw [D.cost_eq, D.cost_eq, D.bil_congr (h i) hs, D.dot_congr (h i) (h i),
    D.dot_congr (fun _ _ => rfl) (h i)]

lemma common_bound {Ξ : Fin n → ℕ → Ω → ℝ} (h : ∀ j, ∀ l ≤ D.N, ∃ C, ∀ ω, |Ξ j l ω| ≤ C) :
    ∃ R, 0 ≤ R ∧ ∀ j, ∀ l ≤ D.N, ∀ ω, |Ξ j l ω| ≤ R := by
  have h' : ∀ j l, ∃ C, 0 ≤ C ∧ (l ≤ D.N → ∀ ω, |Ξ j l ω| ≤ C) := fun j l => by
    by_cases hl : l ≤ D.N
    · obtain ⟨C, hC⟩ := h j l hl
      exact ⟨|C|, abs_nonneg _, fun _ ω => (hC ω).trans (le_abs_self _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hl⟩
  choose C h0 hC using h'
  refine ⟨∑ j, ∑ l ∈ range (D.N+1), C j l, sum_nonneg fun j _ => sum_nonneg fun l _ => h0 j l,
    fun j l hl ω => (hC j l hl ω).trans ?_⟩
  refine (single_le_sum (f := fun l => C j l) (fun l _ => h0 j l)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans ?_
  exact single_le_sum (f := fun j => ∑ l ∈ range (D.N+1), C j l)
    (fun j _ => sum_nonneg fun l _ => h0 j l) (mem_univ j)

lemma meas_cost (hB : IsBM B F μ) {Ξ : Fin n → ℕ → Ω → ℝ} (hm : ∀ j, ∀ l ≤ D.N, Measurable (Ξ j l))
    (i : Fin n) : Measurable (Cost D B i Ξ) := by
  have e : Cost D B i Ξ = fun ω => D.bil (fun l => Ξ i l ω) (fun l => ∑ j, Ξ j l ω)
      + D.θ * D.dot (fun l => Ξ i l ω) (fun l => Ξ i l ω)
      - D.dot (fun l => D.S0 B ω l) (fun l => Ξ i l ω) := by
    ext ω; rw [Cost, D.cost_eq, sum_fun]
  rw [e]
  refine ((meas_bil (hm i) fun l hl => Finset.measurable_fun_sum _ fun j _ => hm j l hl).add
    ((meas_dot (hm i) (hm i)).const_mul _)).sub (meas_dot (fun l _ => ?_) (hm i))
  exact (((Bmeas hB le_rfl).mono (F.le _) le_rfl).const_mul _).const_add _

lemma exp_int (hB : IsBM B F μ) {Ξ : Fin n → ℕ → Ω → ℝ} (hm : ∀ j, ∀ l ≤ D.N, Measurable (Ξ j l))
    (hb : ∀ j, ∀ l ≤ D.N, ∃ C, ∀ ω, |Ξ j l ω| ≤ C) (i : Fin n) :
    Integrable (fun ω => Real.exp (D.γ * Cost D B i Ξ ω)) μ := by
  obtain ⟨R, hR, hΞ⟩ := common_bound hb
  have hγ := D.hγ; have hσ := D.hσ; have hθ := D.hθ
  let K : ℝ := ∑ m ∈ range (D.N+1), ∑ l ∈ range (D.N+1), R * |D.Gt m l| * (n * R)
    + D.θ * (∑ m ∈ range (D.N+1), R * R) + ∑ m ∈ range (D.N+1), |D.s0| * R
  have hint := (integrable_exp_sum hB (tpos D) D.N (D.γ * D.σ * R) (by positivity)).const_mul
    (Real.exp (D.γ * K))
  refine Integrable.mono' hint
    (((meas_cost hB hm i).const_mul _).exp).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hc : Cost D B i Ξ ω ≤ K + D.σ * R * ∑ l ∈ range (D.N+1), |B (D.t l) ω| := by
    rw [Cost, D.cost_eq, sum_fun]
    have h1 : D.bil (fun l => Ξ i l ω) (fun l => ∑ j, Ξ j l ω)
        ≤ ∑ m ∈ range (D.N+1), ∑ l ∈ range (D.N+1), R * |D.Gt m l| * (n * R) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have h2 : |∑ j, Ξ j b ω| ≤ n * R := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have := Finset.sum_le_card_nsmul univ (fun j => |Ξ j b ω|) R fun j _ => hΞ j b (le_of_mem hb) ω
        simpa using this
      have := hΞ i a (le_of_mem ha) ω
      gcongr
    have h2 : D.dot (fun l => Ξ i l ω) (fun l => Ξ i l ω) ≤ ∑ m ∈ range (D.N+1), R * R := by
      refine sum_le_sum fun a ha => ?_
      have := hΞ i a (le_of_mem ha) ω
      rw [← abs_mul_abs_self]; gcongr
    have h3 : - D.dot (D.S0 B ω) (fun l => Ξ i l ω) ≤ ∑ m ∈ range (D.N+1), |D.s0| * R
        + D.σ * R * ∑ l ∈ range (D.N+1), |B (D.t l) ω| := by
      rw [Data.dot, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a ha => (le_abs_self _).trans ?_
      have h4 := hΞ i a (le_of_mem ha) ω
      have h5 : |D.S0 B ω a| ≤ |D.s0| + D.σ * |B (D.t a) ω| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hσ]
      rw [abs_neg, abs_mul]
      calc |D.S0 B ω a| * |Ξ i a ω| ≤ (|D.s0| + D.σ * |B (D.t a) ω|) * R := by gcongr
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_left h2 hθ
    simp only [K]; linarith
  calc D.γ * Cost D B i Ξ ω ≤ D.γ * (K + D.σ * R * ∑ l ∈ range (D.N+1), |B (D.t l) ω|) :=
        mul_le_mul_of_nonneg_left hc hγ.le
    _ = _ := by ring

lemma adm_meas {x : ℝ} {ξ : ℕ → Ω → ℝ} (h : Adm D F x ξ) : ∀ l ≤ D.N, Measurable (ξ l) :=
  fun l hl => (h.meas l hl).mono (F.le _) le_rfl

/-- more utility means a smaller mean of the exponential of the costs -/
lemma util_iff (hB : IsBM B F μ) {Ξ Ξ' : Fin n → ℕ → Ω → ℝ} (h : ∀ j, ∃ x, Adm D F x (Ξ j))
    (h' : ∀ j, ∃ x, Adm D F x (Ξ' j)) (i : Fin n) (hU : Util D B μ i Ξ' ≤ Util D B μ i Ξ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ' ω)) ∂μ := by
  have int : ∀ {Ξ : Fin n → ℕ → Ω → ℝ}, (∀ j, ∃ x, Adm D F x (Ξ j)) →
      Integrable (fun ω => Real.exp (D.γ * Cost D B i Ξ ω)) μ := fun h =>
    exp_int hB (fun j => adm_meas (h j).choose_spec) (fun j => (h j).choose_spec.bdd) i
  have e : ∀ {Ξ : Fin n → ℕ → Ω → ℝ}, (∀ j, ∃ x, Adm D F x (Ξ j)) →
      Util D B μ i Ξ = 1 / D.γ * (1 - ∫ ω, Real.exp (D.γ * Cost D B i Ξ ω) ∂μ) := fun {Ξ} h => by
    simp only [Util, u, neg_mul_neg]
    rw [integral_const_mul, integral_sub (integrable_const _) (int h)]; simp
  rw [e h, e h'] at hU
  have := le_of_mul_le_mul_left hU (by have := D.hγ; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal (int h) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (int h') (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma meas_gr {m : MeasurableSpace Ω} {Z : Fin n → ℕ → Ω → ℝ}
    (hZ : ∀ j, ∀ l ≤ D.N, Measurable[m] (Z j l)) (k i) (w : ℕ → ℝ) :
    Measurable[m] fun ω => D.gr k i (fun j l => Z j l ω) w := by
  have h1 : Measurable[m] fun ω => D.bil w (fun l => ∑ j, Z j l ω) :=
    meas_bil (x := fun l _ => w l) (fun _ _ => measurable_const)
      fun l hl => Finset.measurable_fun_sum _ fun j _ => hZ j l hl
  have h2 : Measurable[m] fun ω => D.bil (fun l => Z i l ω) w :=
    meas_bil (y := fun l _ => w l) (hZ i) (fun _ _ => measurable_const)
  have h3 : Measurable[m] fun ω => 2 * D.θ * D.dot (fun l => Z i l ω) w :=
    (meas_dot (y := fun l _ => w l) (hZ i) (fun _ _ => measurable_const)).const_mul _
  have h4 : Measurable[m] fun ω => D.γ * D.σ^2 * D.risk k (fun l => Z i l ω) w := by
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun j _ => ?_) _
    exact ((Finset.measurable_fun_sum _ fun l hl =>
      hZ i l (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2)).mul_const _).const_mul _
  simp only [Data.gr, sum_fun]
  exact ((h1.add h2).add h3).add h4

lemma pi2 {Ω' : Type*} [MeasurableSpace Ω'] {p : ℕ} {f : Ω' → Fin n → Fin p → ℝ}
    (h : ∀ i m, Measurable fun ω => f ω i m) : Measurable f :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun m => h i m

lemma sum_e {m : ℕ} (hm : m ≤ D.N) : ∑ l ∈ range (D.N+1), D.e m l = 0 := by
  have := D.dot_e (fun _ => 1) hm
  simpa [Data.dot] using this

/-- If all trades are known at time `t k`, the first-order system holds from `k` on. -/
lemma gr_zero (hB : IsBM B F μ) {Ξ : Fin n → ℕ → Ω → ℝ} (hN : Nash D B F μ Ξ) {k : ℕ} (hk : k ≤ D.N)
    {Z : Fin n → ℕ → Ω → ℝ} (hZ : ∀ j, ∀ l ≤ D.N, Measurable[F (D.t k)] (Z j l))
    (hae : ∀ j, ∀ l ≤ D.N, Ξ j l =ᵐ[μ] Z j l) (i : Fin n) {m : ℕ} (hkm : k ≤ m) (hm : m ≤ D.N) :
    ∀ᵐ ω ∂μ, D.gr k i (fun j l => Z j l ω) (D.e m) = 0 := by
  let g : Ω → ℝ := fun ω => D.gr k i (fun j l => Z j l ω) (D.e m)
  have hg : Measurable[F (D.t k)] g := meas_gr hZ k i _
  let r := D.cur k (D.e m)
  have hr : 0 ≤ r := D.cur_nonneg k _
  let c : ℝ := 1 / (2 * (r + 1))
  have hc : 0 < c := by positivity
  have hcr : c * r ≤ 1 / 2 := by
    simp only [c]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let s : Ω → ℝ := fun ω => -c * (g ω / (1 + |g ω|))
  have hs : Measurable[F (D.t k)] s :=
    (by fun_prop : Measurable fun x : ℝ => -c * (x / (1 + |x|))).comp hg
  have hs1 : ∀ ω, |s ω| ≤ c := fun ω => by
    have h1 : 0 < 1 + |g ω| := by positivity
    simp only [s]
    rw [abs_mul, abs_neg, abs_of_pos hc, abs_div, abs_of_pos h1]
    exact mul_le_of_le_one_right hc.le ((div_le_one h1).2 (by linarith))
  let η : ℕ → Ω → ℝ := fun l ω => Ξ i l ω + s ω * D.e m l
  have hη : Adm D F (D.X i) η :=
    { meas := fun l hl => by
        by_cases hlk : k ≤ l
        · exact ((hN i).1.meas l hl).add
            ((hs.mono (F.mono (D.tmono.monotone hlk)) le_rfl).mul_const _)
        · have : D.e m l = 0 := by
            have h1 : l ≠ m := by omega
            have h2 : l ≠ D.N := by omega
            simp [Data.e, h1, h2]
          simp only [η, this, mul_zero, add_zero]; exact (hN i).1.meas l hl
      bdd := fun l hl => by
        obtain ⟨C, hC⟩ := (hN i).1.bdd l hl
        refine ⟨C + c * |D.e m l|, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) ?_)⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hs1 ω) (abs_nonneg _)
      total := fun ω => by
        simp only [η, sum_add_distrib, ← mul_sum, sum_e hm, mul_zero, add_zero]
        exact (hN i).1.total ω }
  let Z' : Fin n → ℕ → Ω → ℝ := Function.update Z i fun l ω => Z i l ω + s ω * D.e m l
  have hZ' : ∀ j, ∀ l ≤ D.N, Measurable[F (D.t k)] (Z' j l) := fun j l hl => by
    by_cases h : j = i
    · subst h; simp only [Z', Function.update_self]; exact (hZ j l hl).add (hs.mul_const _)
    · simp only [Z', Function.update_of_ne h]; exact hZ j l hl
  have hall : ∀ᵐ ω ∂μ, ∀ j, ∀ l ≤ D.N, Ξ j l ω = Z j l ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => by
      by_cases h : l ≤ D.N
      · filter_upwards [hae j l h] with ω hω _ using hω
      · exact ae_of_all _ fun ω h' => absurd h' h
  have c1 : Cost D B i Ξ =ᵐ[μ] Cost D B i Z := by
    filter_upwards [hall] with ω hω using cost_congr i _ hω
  have c2 : Cost D B i (Function.update Ξ i η) =ᵐ[μ] Cost D B i Z' := by
    filter_upwards [hall] with ω hω
    refine cost_congr i _ fun j l hl => ?_
    by_cases h : j = i
    · subst h; simp only [Z', η, Function.update_self, hω j l hl]
    · simp only [Z', Function.update_of_ne h, hω j l hl]
  have hadm : ∀ j, ∃ x, Adm D F x (Ξ j) := fun j => ⟨_, (hN j).1⟩
  have hadm' : ∀ j, ∃ x, Adm D F x (Function.update Ξ i η j) := fun j => by
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact ⟨_, hη⟩
    · rw [Function.update_of_ne h]; exact hadm j
  have hle := util_iff hB hadm hadm' i ((hN i).2 η hη)
  have l1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M k i (fun j l => Z j l ω) (D.βk B k ω))) ∂μ := by
    rw [← ce hB hk hZ i]; exact lintegral_congr_ae (by filter_upwards [c1] with ω h; rw [h])
  have l2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i (Function.update Ξ i η) ω)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M k i (fun j l => Z' j l ω) (D.βk B k ω))) ∂μ := by
    rw [← ce hB hk hZ' i]; exact lintegral_congr_ae (by filter_upwards [c2] with ω h; rw [h])
  have hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ ω)) ∂μ ≠ ∞ := by
    have := exp_int hB (fun j => adm_meas (hN j).1) (fun j => (hN j).1.bdd) i
    rw [← ofReal_integral_eq_lintegral_ofReal this (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hM : ∀ ω, D.M k i (fun j l => Z' j l ω) (D.βk B k ω)
      = D.M k i (fun j l => Z j l ω) (D.βk B k ω) + s ω * g ω + s ω ^ 2 * r := fun ω => by
    have e1 : (fun j l => Z' j l ω) = Function.update (fun j l => Z j l ω) i
        ((fun l => Z i l ω) + s ω • D.e m) := by
      funext j l
      by_cases h : j = i
      · subst h; simp [Z']
      · simp [Z', Function.update_of_ne h]
    have e2 : D.dot (D.βk B k ω) (D.e m) = 0 := by
      rw [D.dot_e _ hm, Data.βk, Data.βk, min_eq_right hkm, min_eq_right hk, sub_self]
    have := D.M_line k i (fun j l => Z j l ω) (D.βk B k ω) (s ω) (D.e m)
    rw [e1, this, e2, sub_zero]
  have hdec : ∀ ω, s ω * g ω + s ω ^ 2 * r ≤ -(c / 2 * (g ω ^ 2 / (1 + |g ω|))) := fun ω => by
    have h1 : 0 < 1 + |g ω| := by positivity
    have h2 : s ω * g ω = - (c * (g ω ^ 2 / (1 + |g ω|))) := by simp only [s]; ring
    have h3 : s ω ^ 2 * r = c * (c * r) * (g ω ^ 2 / (1 + |g ω|)) * (1 / (1 + |g ω|)) := by
      simp only [s]; field_simp
    have h4 : 1 / (1 + |g ω|) ≤ 1 := (div_le_one h1).2 (by linarith [abs_nonneg (g ω)])
    have h5 : 0 ≤ g ω ^ 2 / (1 + |g ω|) := by positivity
    have h6 : 0 ≤ c * (c * r) * (g ω ^ 2 / (1 + |g ω|)) := by positivity
    have h7 : c * (c * r) * (g ω ^ 2 / (1 + |g ω|)) ≤ c * (1/2) * (g ω ^ 2 / (1 + |g ω|)) := by gcongr
    have h8 := mul_le_of_le_one_right h6 h4
    rw [h2, h3]; linarith
  have hγ := D.hγ
  have hmono : (fun ω => ENNReal.ofReal (Real.exp (D.γ * D.M k i (fun j l => Z' j l ω) (D.βk B k ω))))
      ≤ᵐ[μ] fun ω => ENNReal.ofReal (Real.exp (D.γ * D.M k i (fun j l => Z j l ω) (D.βk B k ω))) :=
    ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by
        rw [hM ω]; have := hdec ω
        have : 0 ≤ c / 2 * (g ω ^ 2 / (1 + |g ω|)) := by positivity
        linarith) hγ.le))
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal
      (Real.exp (D.γ * D.M k i (fun j l => Z j l ω) (D.βk B k ω)))) μ := by
    refine Measurable.aemeasurable ?_
    have hZm : ∀ j, ∀ l ≤ D.N, Measurable (Z j l) := fun j l hl => (hZ j l hl).mono (F.le _) le_rfl
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
    simp only [Data.M, sum_fun]
    refine ((meas_bil (hZm i) fun l hl => Finset.measurable_fun_sum _ fun j _ => hZm j l hl).add
      ((meas_dot (hZm i) (hZm i)).const_mul _)).sub (meas_dot (fun l _ => ?_) (hZm i)) |>.add
      (((meas_risk (hZ i) k).mono (F.le _) le_rfl).const_mul _)
    exact (((Bmeas hB le_rfl).mono (F.le _) le_rfl).const_mul _).const_add _
  have heq := ae_eq_of_ae_le_of_lintegral_le hmono (ne_top_of_le_ne_top (l1 ▸ hfin)
    (lintegral_mono_ae hmono)) hmeas (by rw [← l1, ← l2]; exact hle)
  filter_upwards [heq] with ω hω
  have h1 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hω
  have h2 := mul_left_cancel₀ hγ.ne' (Real.exp_injective h1)
  rw [hM ω] at h2
  have h3 := hdec ω
  have h4 : 0 < 1 + |g ω| := by positivity
  have h5 : g ω ^ 2 / (1 + |g ω|) ≤ 0 := by
    have : c / 2 * (g ω ^ 2 / (1 + |g ω|)) ≤ c / 2 * 0 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : g ω ^ 2 ≤ 0 := by
    have := (div_le_iff₀ h4).1 h5; linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))

/-- Backward induction: every trade is known at time `t k`, for every `k`. -/
lemma versions (hB : IsBM B F μ) {Ξ : Fin n → ℕ → Ω → ℝ} (hN : Nash D B F μ Ξ) :
    ∀ d k, k + d = D.N → ∃ Z : Fin n → ℕ → Ω → ℝ,
      (∀ j, ∀ l ≤ D.N, Measurable[F (D.t k)] (Z j l)) ∧ ∀ j, ∀ l ≤ D.N, Ξ j l =ᵐ[μ] Z j l := by
  intro d
  induction d with
  | zero =>
    intro k hk
    refine ⟨Ξ, fun j l hl => ((hN j).1.meas l hl).mono (F.mono (D.tmono.monotone (by omega))) le_rfl,
      fun j l _ => ae_eq_refl _⟩
  | succ d ih =>
    intro k hk
    obtain ⟨Z, hZ, hae⟩ := ih (k+1) (by omega)
    obtain ⟨L, hL⟩ := D.solve (k+1)
    let p : Ω → (Fin n → Fin (D.N+1) → ℝ) × (Fin n → ℝ) := fun ω =>
      (fun i m => if (m : ℕ) < k+1 then Ξ i m ω else 0, D.X)
    have hp : Measurable[F (D.t k)] p := by
      refine Measurable.prodMk (@pi2 n Ω (F (D.t k)) _ _ fun i m => ?_)
        measurable_const
      by_cases h : (m : ℕ) < k+1
      · simp only [h, ite_true]
        exact ((hN i).1.meas m (Nat.lt_succ_iff.1 m.2)).mono (F.mono (D.tmono.monotone (by omega))) le_rfl
      · simp only [h, ite_false]; exact measurable_const
    have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
    refine ⟨fun i l ω => if h : l < D.N+1 then L (p ω) i ⟨l, h⟩ else 0, fun i l hl => ?_, fun i l hl => ?_⟩
    · have h : l < D.N+1 := by omega
      simp only [h, dite_true]
      exact ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp hLm)).comp hp
    · have h : l < D.N+1 := by omega
      have hg : ∀ᵐ ω ∂μ, ∀ i, ∀ m, k+1 ≤ m → m ≤ D.N → D.gr (k+1) i (fun j l => Z j l ω) (D.e m) = 0 :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun m => by
          by_cases h : k+1 ≤ m ∧ m ≤ D.N
          · filter_upwards [gr_zero hB hN (by omega) hZ hae i h.1 h.2] with ω hω _ _ using hω
          · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ h
      have hall : ∀ᵐ ω ∂μ, ∀ j, ∀ l ≤ D.N, Ξ j l ω = Z j l ω :=
        ae_all_iff.2 fun j => ae_all_iff.2 fun l => by
          by_cases h : l ≤ D.N
          · filter_upwards [hae j l h] with ω hω _ using hω
          · exact ae_of_all _ fun ω h' => absurd h' h
      filter_upwards [hg, hall] with ω h1 h2
      have h3 := hL (fun j l => Z j l ω) h1 i ⟨l, h⟩
      have h4 : p ω = (fun i (m : Fin (D.N+1)) => if (m : ℕ) < k+1 then Z i m ω else 0,
          fun i => ∑ l ∈ range (D.N+1), Z i l ω) := by
        refine Prod.ext ?_ ?_
        · funext i m
          change (if (m : ℕ) < k+1 then Ξ i m ω else 0) = (if (m : ℕ) < k+1 then Z i m ω else 0)
          rw [h2 i m (Nat.lt_succ_iff.1 m.2)]
        · funext i
          change D.X i = ∑ l ∈ range (D.N+1), Z i l ω
          rw [← (hN i).1.total ω]; exact sum_congr rfl fun l hl => h2 i l (le_of_mem hl)
      simp only [h, dite_true]
      rw [h4, ← h3]; exact h2 i l hl

/-- **Uniqueness.** Any two Nash equilibria for CARA utility maximization among adapted
strategies agree almost surely, and they are deterministic: there is one vector of numbers,
depending only on the data, that every equilibrium equals. -/
theorem nash_unique (D : Data n) : ∃ x : Fin n → ℕ → ℝ,
    (∀ z : Fin n → ℕ → ℝ, (∀ i, ∀ m ≤ D.N, D.gr 0 i z (D.e m) = 0) →
      (∀ i, ∑ l ∈ range (D.N+1), z i l = D.X i) → ∀ i, ∀ l ≤ D.N, z i l = x i l) ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ mΩ) (B : ℝ → Ω → ℝ), IsBM B F μ → ∀ Ξ, Nash D B F μ Ξ →
      ∀ i, ∀ l ≤ D.N, ∀ᵐ ω ∂μ, Ξ i l ω = x i l := by
  obtain ⟨L, hL⟩ := D.solve 0
  let x : Fin n → ℕ → ℝ := fun i l => if h : l < D.N+1 then L (0, D.X) i ⟨l, h⟩ else 0
  have hx : ∀ z : Fin n → ℕ → ℝ, (∀ i, ∀ m ≤ D.N, D.gr 0 i z (D.e m) = 0) →
      (∀ i, ∑ l ∈ range (D.N+1), z i l = D.X i) → ∀ i, ∀ l ≤ D.N, z i l = x i l := by
    intro z h1 h2 i l hl
    have h : l < D.N+1 := by omega
    have h3 := hL z (fun i m _ hm => h1 i m hm) i ⟨l, h⟩
    simp only [x, h, dite_true]
    refine h3.trans ?_
    have h4 : ((fun i (m : Fin (D.N+1)) => if (m : ℕ) < 0 then z i m else 0,
        fun i => ∑ l ∈ range (D.N+1), z i l) : (Fin n → Fin (D.N+1) → ℝ) × (Fin n → ℝ)) = (0, D.X) :=
      Prod.ext (by funext i m; simp) (funext h2)
    rw [h4]
  refine ⟨x, hx, ?_⟩
  intro Ω mΩ μ _ F B hB Ξ hN i l hl
  obtain ⟨Z, hZ, hae⟩ := versions hB hN D.N 0 (by omega)
  have hg : ∀ᵐ ω ∂μ, ∀ i, ∀ m ≤ D.N, D.gr 0 i (fun j l => Z j l ω) (D.e m) = 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun m => by
      by_cases h : m ≤ D.N
      · filter_upwards [gr_zero hB hN (by omega) hZ hae i (Nat.zero_le m) h] with ω hω _ using hω
      · exact ae_of_all _ fun ω h1 => absurd h1 h
  have hall : ∀ᵐ ω ∂μ, ∀ j, ∀ l ≤ D.N, Ξ j l ω = Z j l ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => by
      by_cases h : l ≤ D.N
      · filter_upwards [hae j l h] with ω hω _ using hω
      · exact ae_of_all _ fun ω h' => absurd h' h
  filter_upwards [hg, hall] with ω h1 h2
  rw [h2 i l hl]
  refine hx (fun j l => Z j l ω) h1 (fun i => ?_) i l hl
  rw [← (hN i).1.total ω]; exact sum_congr rfl fun l hl => (h2 i l (le_of_mem hl)).symm
end LS
end
end

section
/-! Part 4: the equilibrium (10) of Luo and Schied is a Nash equilibrium for CARA utility
among adapted strategies, so by part 3 it is the only one. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace LS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

lemma abel_sum (x b : ℕ → ℝ) (N : ℕ) : ∑ l ∈ range (N+1), x l * b l
    = b 0 * ∑ l ∈ range (N+1), x l
      + ∑ j ∈ range N, (b (j+1) - b j) * ∑ l ∈ Ico (j+1) (N+1), x l := by
  induction N with
  | zero => simp [mul_comm]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun l => x l) (N+1),
      sum_range_succ (fun j => (b (j+1) - b j) * ∑ l ∈ Ico (j+1) (N+1+1), x l) N]
    have h1 : ∑ j ∈ range N, (b (j+1) - b j) * ∑ l ∈ Ico (j+1) (N+1+1), x l
        = ∑ j ∈ range N, (b (j+1) - b j) * ∑ l ∈ Ico (j+1) (N+1), x l
          + (b N - b 0) * x (N+1) := by
      rw [← sum_range_sub b N, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [sum_Ico_succ_top (by omega)]; ring
    rw [h1]; simp; ring

variable (D : Data n)

/-- a direction with total zero is a combination of the elementary exchanges -/
lemma gr_sum0 (k i) (z : Fin n → ℕ → ℝ) {w : ℕ → ℝ} (hs : ∑ l ∈ range (D.N+1), w l = 0) :
    D.gr k i z w = ∑ m ∈ range (D.N+1), w m * D.gr k i z (D.e m) := by
  have e1 : ∀ l ≤ D.N, w l = (∑ m ∈ range (D.N+1), w m • D.e m) l := fun l hl => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Data.e, mul_sub, sum_sub_distrib,
      ← sum_mul, hs]
    simp [hl]
  rw [D.gr_congr k i (fun _ _ _ => rfl) e1]
  have : ∀ s : Finset ℕ, D.gr k i z (∑ m ∈ s, w m • D.e m) = ∑ m ∈ s, w m * D.gr k i z (D.e m) :=
    fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using D.gr_smul_right k i z 0 0
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, D.gr_add_right, D.gr_smul_right, ih]
  exact this _

variable {D} {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {F : Filtration ℝ mΩ}

/-- exponential martingale -/
lemma expmart (hB : IsBM B F μ) {b : ℕ → Ω → ℝ} {M : ℕ}
    (hb : ∀ j < M, Measurable[F (D.t j)] (b j)) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B (D.t 0) ω + ∑ j ∈ range M,
        (b j ω * (B (D.t (j+1)) ω - B (D.t j) ω) - (D.t (j+1) - D.t j) * b j ω ^ 2 / 2))) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B (D.t 0) ω)) ∂μ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← ih fun j hj => hb j (by omega)]
    have hts : D.t M ≤ D.t (M+1) := D.tmono.monotone (Nat.le_succ M)
    have hQ : Measurable[F (D.t M)] fun ω => c * B (D.t 0) ω + ∑ j ∈ range M,
        (b j ω * (B (D.t (j+1)) ω - B (D.t j) ω) - (D.t (j+1) - D.t j) * b j ω ^ 2 / 2)
        - (D.t (M+1) - D.t M) * b M ω ^ 2 / 2 := by
      have hS : Measurable[F (D.t M)] fun ω => ∑ j ∈ range M,
          (b j ω * (B (D.t (j+1)) ω - B (D.t j) ω) - (D.t (j+1) - D.t j) * b j ω ^ 2 / 2) := by
        refine Finset.measurable_fun_sum _ fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        have hbj := (hb j (by omega)).mono (F.mono (D.tmono.monotone hj'.le)) le_rfl
        exact (hbj.mul ((Bmeas hB (by omega)).sub (Bmeas hB (by omega)))).sub
          (((hbj.pow_const 2).const_mul _).div_const _)
      exact (((Bmeas hB (Nat.zero_le M)).const_mul _).add hS).sub
        ((((hb M (by omega)).pow_const 2).const_mul _).div_const _)
    have hδ : Measurable fun ω => B (D.t (M+1)) ω - B (D.t M) ω :=
      ((Bmeas hB le_rfl).mono (F.le _) le_rfl).sub ((Bmeas hB le_rfl).mono (F.le _) le_rfl)
    have key := freeze (F.le (D.t M)) hQ (hb M (by omega)) hδ (hB.law _ _ (tpos D M) hts)
      (hB.indep _ _ (tpos D M) hts)
    convert key using 5 with ω ω
    · rw [sum_range_succ]; ring
    · rw [Real.coe_toNNReal _ (sub_nonneg.2 hts)]; ring

/-- Costs of an adapted strategy: certainty equivalent plus the exponent of a martingale. -/
lemma cost_split (i : Fin n) (z : Fin n → ℕ → ℝ) (b : ℕ → ℝ) :
    D.γ * D.cost i z (fun k => D.s0 + D.σ * b k)
      = D.γ * D.M 0 i z (fun _ => D.s0) + (-(D.γ * D.σ) * ∑ l ∈ range (D.N+1), z i l) * b 0
        + ∑ j ∈ range D.N, ((-(D.γ * D.σ) * D.rem (z i) j) * (b (j+1) - b j)
            - (D.t (j+1) - D.t j) * (-(D.γ * D.σ) * D.rem (z i) j) ^ 2 / 2) := by
  rw [D.cost_eq, Data.M]
  have h1 : D.dot (fun k => D.s0 + D.σ * b k) (z i) = D.dot (fun _ => D.s0) (z i)
      + D.σ * (b 0 * ∑ l ∈ range (D.N+1), z i l
        + ∑ j ∈ range D.N, (b (j+1) - b j) * D.rem (z i) j) := by
    have := abel_sum (z i) b D.N
    simp only [Data.rem]
    rw [← this, Data.dot, Data.dot, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : ∑ j ∈ range D.N, ((-(D.γ * D.σ) * D.rem (z i) j) * (b (j+1) - b j)
            - (D.t (j+1) - D.t j) * (-(D.γ * D.σ) * D.rem (z i) j) ^ 2 / 2)
      = -(D.γ * D.σ) * ∑ j ∈ range D.N, (b (j+1) - b j) * D.rem (z i) j
        - (D.γ * D.σ)^2 / 2 * D.risk 0 (z i) (z i) := by
    rw [Data.risk, Nat.Ico_zero_eq_range, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1, h2]; ring

/-- **Existence.** Numbers that solve the first-order system form a Nash equilibrium among
all adapted strategies. -/
theorem nash_of_system (hB : IsBM B F μ) {z : Fin n → ℕ → ℝ}
    (hg : ∀ i, ∀ m ≤ D.N, D.gr 0 i z (D.e m) = 0)
    (hs : ∀ i, ∑ l ∈ range (D.N+1), z i l = D.X i) :
    Nash D B F μ (fun i l _ => z i l) := by
  have ha : ∀ i, Adm D F (D.X i) (fun l (_ : Ω) => z i l) := fun i =>
    ⟨fun l _ => measurable_const, fun l _ => ⟨|z i l|, fun _ => le_rfl⟩, fun _ => hs i⟩
  intro i
  refine ⟨ha i, fun η hη => ?_⟩
  have hγ := D.hγ
  let Ξ : Fin n → ℕ → Ω → ℝ := fun i l _ => z i l
  let Ξ' := Function.update Ξ i η
  have hadm' : ∀ j, Adm D F (D.X j) (Ξ' j) := fun j => by
    by_cases h : j = i
    · subst h; simp only [Ξ', Function.update_self]; exact hη
    · simp only [Ξ', Function.update_of_ne h]; exact ha j
  -- mean of the exponential for any adapted strategy with the given certainty equivalent bound
  have mean : ∀ {Θ : Fin n → ℕ → Ω → ℝ}, (∀ j, Adm D F (D.X j) (Θ j)) → ∀ ω,
      D.γ * Cost D B i Θ ω = D.γ * D.M 0 i (fun j l => Θ j l ω) (fun _ => D.s0)
        + ((-(D.γ * D.σ) * D.X i) * B (D.t 0) ω + ∑ j ∈ range D.N,
          ((-(D.γ * D.σ) * D.rem (fun l => Θ i l ω) j) * (B (D.t (j+1)) ω - B (D.t j) ω)
            - (D.t (j+1) - D.t j) * (-(D.γ * D.σ) * D.rem (fun l => Θ i l ω) j) ^ 2 / 2)) :=
    fun {Θ} h ω => by
      have := cost_split (D := D) i (fun j l => Θ j l ω) (fun k => B (D.t k) ω)
      rw [(h i).total ω] at this
      rw [Cost]; exact this.trans (add_assoc _ _ _)
  have hrem : ∀ {Θ : Fin n → ℕ → Ω → ℝ}, (∀ j, Adm D F (D.X j) (Θ j)) → ∀ j < D.N,
      Measurable[F (D.t j)] fun ω => -(D.γ * D.σ) * D.rem (fun l => Θ i l ω) j := fun {Θ} h j hj => by
    have e : (fun ω => D.rem (fun l => Θ i l ω) j)
        = fun ω => D.X i - ∑ l ∈ range (j+1), Θ i l ω := by
      ext ω
      rw [← (h i).total ω, ← sum_range_add_sum_Ico (fun l => Θ i l ω) (show j+1 ≤ D.N+1 by omega)]
      simp [Data.rem]
    refine Measurable.const_mul ?_ _
    rw [e]
    refine Measurable.const_sub (Finset.measurable_fun_sum _ fun l hl => ?_) _
    have hl' := Finset.mem_range.1 hl
    exact ((h i).meas l (by omega)).mono (F.mono (D.tmono.monotone (by omega))) le_rfl
  have hMle : ∀ ω, D.M 0 i z (fun _ => D.s0) ≤ D.M 0 i (fun j l => Ξ' j l ω) (fun _ => D.s0) := fun ω => by
    let w : ℕ → ℝ := (fun l => η l ω) - z i
    have hw : ∑ l ∈ range (D.N+1), w l = 0 := by
      simp only [w, Pi.sub_apply, sum_sub_distrib, hη.total ω, hs i, sub_self]
    have e1 : (fun j l => Ξ' j l ω) = Function.update z i (z i + (1:ℝ) • w) := by
      funext j l
      by_cases h : j = i
      · subst h; simp [Ξ', w]
      · simp [Ξ', Ξ, Function.update_of_ne h]
    have e2 : D.gr 0 i z w = 0 := by
      rw [gr_sum0 D 0 i z hw]
      exact sum_eq_zero fun m hm => by rw [hg i m (le_of_mem hm), mul_zero]
    have e3 : D.dot (fun _ => D.s0) w = 0 := by rw [Data.dot, ← mul_sum, hw, mul_zero]
    have := D.cur_nonneg 0 w
    rw [e1, D.M_line, e2, e3]; linarith
  have int : ∀ {Θ : Fin n → ℕ → Ω → ℝ}, (∀ j, Adm D F (D.X j) (Θ j)) →
      Integrable (fun ω => Real.exp (D.γ * Cost D B i Θ ω)) μ := fun h =>
    exp_int hB (fun j => adm_meas (h j)) (fun j => (h j).bdd) i
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Ξ' ω)) ∂μ := by
    let Eo : (Fin n → ℕ → Ω → ℝ) → Ω → ℝ := fun Θ ω => (-(D.γ * D.σ) * D.X i) * B (D.t 0) ω
      + ∑ j ∈ range D.N,
          ((-(D.γ * D.σ) * D.rem (fun l => Θ i l ω) j) * (B (D.t (j+1)) ω - B (D.t j) ω)
            - (D.t (j+1) - D.t j) * (-(D.γ * D.σ) * D.rem (fun l => Θ i l ω) j) ^ 2 / 2)
    have split : ∀ Θ : Fin n → ℕ → Ω → ℝ, (∀ j, Adm D F (D.X j) (Θ j)) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * Cost D B i Θ ω)) ∂μ
          = ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M 0 i (fun j l => Θ j l ω) (fun _ => D.s0)))
              * ENNReal.ofReal (Real.exp (Eo Θ ω)) ∂μ := fun Θ h =>
      lintegral_congr fun ω => by
        rw [mean (Θ := Θ) h ω, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have tot : ∀ Θ : Fin n → ℕ → Ω → ℝ, (∀ j, Adm D F (D.X j) (Θ j)) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (Eo Θ ω)) ∂μ
          = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(D.γ * D.σ) * D.X i * B (D.t 0) ω)) ∂μ := fun Θ h =>
      expmart (D := D) hB (hrem (Θ := Θ) h) (-(D.γ * D.σ) * D.X i)
    have k : ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M 0 i z (fun _ => D.s0)))
          * ENNReal.ofReal (Real.exp (Eo Ξ ω)) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (D.γ * D.M 0 i z (fun _ => D.s0)))
          * ENNReal.ofReal (Real.exp (Eo Ξ' ω)) ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        tot Ξ ha, tot Ξ' hadm']
    rw [split Ξ ha, split Ξ' hadm']
    refine k.le.trans (lintegral_mono fun ω => ?_)
    gcongr
    exact hMle ω
  rw [← ofReal_integral_eq_lintegral_ofReal (int ha) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (int hadm') (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hl
  have hl' := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)).1 hl
  have e : ∀ {Θ : Fin n → ℕ → Ω → ℝ}, (∀ j, Adm D F (D.X j) (Θ j)) →
      Util D B μ i Θ = 1 / D.γ * (1 - ∫ ω, Real.exp (D.γ * Cost D B i Θ ω) ∂μ) := fun {Θ} h => by
    simp only [Util, u, neg_mul_neg]
    rw [integral_const_mul, integral_sub (integrable_const _) (int h)]; simp
  change Util D B μ i Ξ' ≤ Util D B μ i Ξ
  rw [e hadm', e ha]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### formula (10) -/
open Matrix
variable (D)
/-- `Γ^{γ,θ}`, eq. (6), with `φ(s) = Var S⁰_s = σ² s` -/
def Γm : Matrix (Fin (D.N+1)) (Fin (D.N+1)) ℝ := fun i j =>
  D.G |D.t i - D.t j| + D.γ * (D.σ^2 * min (D.t i) (D.t j)) + if i = j then 2 * D.θ else 0
/-- `Γ̃`, eq. (7) -/
def Gm : Matrix (Fin (D.N+1)) (Fin (D.N+1)) ℝ := fun i j => D.Gt i j
/-- the vector `(1ᵀ A⁻¹ 1)⁻¹ A⁻¹ 1` -/
def normed (A : Matrix (Fin (D.N+1)) (Fin (D.N+1)) ℝ) : Fin (D.N+1) → ℝ :=
  ((1 : Fin (D.N+1) → ℝ) ⬝ᵥ (A⁻¹ *ᵥ 1))⁻¹ • (A⁻¹ *ᵥ 1)
/-- eq. (8) -/
def vv : Fin (D.N+1) → ℝ := normed D (Γm D + ((n:ℝ) - 1) • Gm D)
/-- eq. (9) -/
def ww : Fin (D.N+1) → ℝ := normed D (Γm D - Gm D)
/-- mean of the initial positions -/
def Xbar : ℝ := 1 / n * ∑ j, D.X j
/-- the equilibrium (10) -/
def star (i : Fin n) (l : Fin (D.N+1)) : ℝ := Xbar D * vv D l + (D.X i - Xbar D) * ww D l

def ex (x : Fin (D.N+1) → ℝ) : ℕ → ℝ := fun l => if h : l < D.N+1 then x ⟨l, h⟩ else 0
lemma ex_fin (x : Fin (D.N+1) → ℝ) (l : Fin (D.N+1)) : ex D x l = x l := dite_eq_left l.2

lemma Gm_quad (x : Fin (D.N+1) → ℝ) : x ⬝ᵥ (Gm D *ᵥ x) = D.bil (ex D x) (ex D x) := by
  rw [Data.bil, ← Fin.sum_univ_eq_sum_range (fun m => ∑ l ∈ range (D.N+1), ex D x m * D.Gt m l * ex D x l)]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => ex D x m * D.Gt m l * ex D x l)]
  exact sum_congr rfl fun l _ => by rw [ex_fin, ex_fin, Gm]; ring

/-- the covariance part -/
lemma cov_vec (x : ℕ → ℝ) {m : ℕ} (hm : m ≤ D.N) :
    ∑ l ∈ range (D.N+1), min (D.t m) (D.t l) * x l
      = D.t 0 * ∑ l ∈ range (D.N+1), x l + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem x j := by
  have h := abel_sum x (fun l => min (D.t m) (D.t l)) D.N
  have h0 : min (D.t m) (D.t 0) = D.t 0 := min_eq_right (D.tmono.monotone (Nat.zero_le m))
  rw [show ∑ l ∈ range (D.N+1), min (D.t m) (D.t l) * x l
      = ∑ l ∈ range (D.N+1), x l * min (D.t m) (D.t l) from sum_congr rfl fun _ _ => mul_comm _ _, h, h0,
    ← sum_range_add_sum_Ico _ hm]
  have a1 : ∑ j ∈ Ico m D.N, (min (D.t m) (D.t (j+1)) - min (D.t m) (D.t j)) * ∑ l ∈ Ico (j+1) (D.N+1), x l = 0 :=
    sum_eq_zero fun j hj => by
      have := (Finset.mem_Ico.1 hj).1
      rw [min_eq_left (D.tmono.monotone this), min_eq_left (D.tmono.monotone (by omega)), sub_self, zero_mul]
  have a2 : ∑ j ∈ range m, (min (D.t m) (D.t (j+1)) - min (D.t m) (D.t j)) * ∑ l ∈ Ico (j+1) (D.N+1), x l
      = ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem x j := sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [min_eq_right (D.tmono.monotone (by omega)), min_eq_right (D.tmono.monotone (by omega))]; rfl
  rw [a1, a2, add_zero]

lemma Γm_vec (x : Fin (D.N+1) → ℝ) (m : Fin (D.N+1)) : (Γm D *ᵥ x) m
    = ∑ l ∈ range (D.N+1), D.Gt m l * ex D x l + ∑ l ∈ range (D.N+1), D.Gt l m * ex D x l
      + D.γ * D.σ^2 * (D.t 0 * ∑ l ∈ range (D.N+1), ex D x l
          + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem (ex D x) j) + 2 * D.θ * x m := by
  rw [← cov_vec D (ex D x) (Nat.lt_succ_iff.1 m.2),
    ← Fin.sum_univ_eq_sum_range (fun l => D.Gt m l * ex D x l),
    ← Fin.sum_univ_eq_sum_range (fun l => D.Gt l m * ex D x l),
    ← Fin.sum_univ_eq_sum_range (fun l => min (D.t m) (D.t l) * ex D x l)]
  simp only [ex_fin, mulVec, dotProduct, Γm, add_mul, sum_add_distrib, mul_sum]
  have h1 : ∑ l : Fin (D.N+1), D.G |D.t m - D.t l| * x l
      = ∑ l : Fin (D.N+1), D.Gt m l * x l + ∑ l : Fin (D.N+1), D.Gt l m * x l := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy (m:ℕ) l with h | h | h
    · have := D.tmono h
      simp only [Data.Gt, h, h.not_gt, h.ne', ite_true, ite_false]
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 this)]; ring
    · rw [h]; simp [Data.Gt]; ring
    · have := D.tmono h
      simp only [Data.Gt, h, h.not_gt, h.ne', ite_true, ite_false]
      rw [abs_of_pos (sub_pos.2 this)]; ring
  rw [h1]
  have h2 : ∑ l : Fin (D.N+1), (if m = l then 2 * D.θ else 0) * x l = 2 * D.θ * x m := by simp
  rw [h2]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

/-- the derivative of the certainty equivalent in matrix form -/
lemma gr_e (z : Fin n → Fin (D.N+1) → ℝ) (i : Fin n) (m : Fin (D.N+1)) :
    D.gr 0 i (fun j => ex D (z j)) (D.e m)
      = (Γm D *ᵥ z i + Gm D *ᵥ (∑ j, z j - z i)) m
        - (Γm D *ᵥ z i + Gm D *ᵥ (∑ j, z j - z i)) (Fin.last D.N) := by
  have hmN : (m:ℕ) ≤ D.N := Nat.lt_succ_iff.1 m.2
  let H : ℕ → ℝ := fun a => ∑ l ∈ range (D.N+1), D.Gt a l * (∑ j, ex D (z j)) l
    + ∑ l ∈ range (D.N+1), D.Gt l a * ex D (z i) l + 2 * D.θ * ex D (z i) a
    + D.γ * D.σ^2 * ∑ j ∈ range a, (D.t (j+1) - D.t j) * D.rem (ex D (z i)) j
  have h1 : D.gr 0 i (fun j => ex D (z j)) (D.e m) = H m - H D.N := by
    have b1 : ∀ y, D.bil (D.e m) y = ∑ l ∈ range (D.N+1), D.Gt m l * y l
        - ∑ l ∈ range (D.N+1), D.Gt D.N l * y l := fun y => by
      have := D.dot_e (fun a => ∑ l ∈ range (D.N+1), D.Gt a l * y l) hmN
      rw [← this, Data.dot, Data.bil]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    have b2 : ∀ y, D.bil y (D.e m) = ∑ l ∈ range (D.N+1), D.Gt l m * y l
        - ∑ l ∈ range (D.N+1), D.Gt l D.N * y l := fun y => by
      have := D.dot_e (fun a => ∑ l ∈ range (D.N+1), D.Gt l a * y l) hmN
      rw [← this, Data.dot, Data.bil, sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    have b3 : ∀ y, D.risk 0 y (D.e m) = ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem y j
        - ∑ j ∈ range D.N, (D.t (j+1) - D.t j) * D.rem y j := fun y => by
      have hr : ∀ j < D.N, D.rem (D.e m) j = (if j < (m:ℕ) then 1 else 0) - 1 := fun j hj => by
        have c1 : (∑ l ∈ Ico (j+1) (D.N+1), if l = (m:ℕ) then (1:ℝ) else 0) = if j < (m:ℕ) then 1 else 0 := by
          rw [sum_ite_eq']; congr 1; simp [Finset.mem_Ico]; omega
        have c2 : (∑ l ∈ Ico (j+1) (D.N+1), if l = D.N then (1:ℝ) else 0) = 1 := by
          rw [sum_ite_eq']; simp [Finset.mem_Ico]; omega
        simp only [Data.rem, Data.e, sum_sub_distrib, c1, c2]
      have d1 : ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem y j
          = ∑ j ∈ range D.N, (D.t (j+1) - D.t j) * D.rem y j * (if j < (m:ℕ) then 1 else 0) := by
        rw [← sum_range_add_sum_Ico _ hmN]
        have : ∑ j ∈ Ico (m:ℕ) D.N, (D.t (j+1) - D.t j) * D.rem y j * (if j < (m:ℕ) then (1:ℝ) else 0) = 0 :=
          sum_eq_zero fun j hj => by simp [(Finset.mem_Ico.1 hj).1]
        rw [this, add_zero]
        exact sum_congr rfl fun j hj => by simp [Finset.mem_range.1 hj]
      rw [d1, Data.risk, Nat.Ico_zero_eq_range, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hr j (Finset.mem_range.1 hj)]; ring
    rw [Data.gr, b1, b2, b3, D.dot_e _ hmN]; simp only [H]; ring
  have h2 : ∀ a : Fin (D.N+1), H a = (Γm D *ᵥ z i + Gm D *ᵥ (∑ j, z j - z i)) a
      - D.γ * D.σ^2 * (D.t 0 * ∑ l ∈ range (D.N+1), ex D (z i) l) := fun a => by
    rw [Pi.add_apply, Γm_vec]
    have c1 : (Gm D *ᵥ (∑ j, z j - z i)) a = ∑ l ∈ range (D.N+1), D.Gt a l * (∑ j, ex D (z j)) l
        - ∑ l ∈ range (D.N+1), D.Gt a l * ex D (z i) l := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => D.Gt a l * (∑ j, ex D (z j)) l),
        ← Fin.sum_univ_eq_sum_range (fun l => D.Gt a l * ex D (z i) l), ← sum_sub_distrib]
      simp only [mulVec, dotProduct, Gm, Pi.sub_apply, Finset.sum_apply, ex_fin]
      exact sum_congr rfl fun _ _ => by ring
    rw [c1]; simp only [H, ex_fin]; ring
  have h3 := h2 (Fin.last D.N)
  rw [Fin.val_last] at h3
  rw [h1, h2 m, h3]; ring

lemma normed_spec {A : Matrix (Fin (D.N+1)) (Fin (D.N+1)) ℝ}
    (hA : ∀ x : Fin (D.N+1) → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    (∃ c : ℝ, A *ᵥ normed D A = fun _ => c) ∧ ∑ l, normed D A l = 1 := by
  have hu : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hA x hx
    rw [hx0, dotProduct_zero] at this
    exact lt_irrefl _ this
  set y := A⁻¹ *ᵥ (1 : Fin (D.N+1) → ℝ) with hy
  have hAy : A *ᵥ y = 1 := by rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have hy0 : y ≠ 0 := fun h => by
    rw [h, mulVec_zero] at hAy
    exact zero_ne_one (congrFun hAy 0)
  have hpos : 0 < (1 : Fin (D.N+1) → ℝ) ⬝ᵥ y := by
    have := hA y hy0; rwa [hAy, dotProduct_comm] at this
  constructor
  · refine ⟨((1 : Fin (D.N+1) → ℝ) ⬝ᵥ y)⁻¹, ?_⟩
    rw [normed, ← hy, mulVec_smul, hAy]; ext; simp
  · have : ∑ l, normed D A l = ((1 : Fin (D.N+1) → ℝ) ⬝ᵥ y)⁻¹ * ((1 : Fin (D.N+1) → ℝ) ⬝ᵥ y) := by
      simp [normed, ← hy, dotProduct, mul_sum]
    rw [this, inv_mul_cancel₀ hpos.ne']

lemma Γm_quad (x : Fin (D.N+1) → ℝ) : 2 * D.bil (ex D x) (ex D x) ≤ x ⬝ᵥ (Γm D *ᵥ x) := by
  have hγ := D.hγ; have hθ := D.hθ
  have e : x ⬝ᵥ (Γm D *ᵥ x) = 2 * D.bil (ex D x) (ex D x)
      + D.γ * D.σ^2 * (D.t 0 * (∑ l ∈ range (D.N+1), ex D x l)^2 + D.risk 0 (ex D x) (ex D x))
      + 2 * D.θ * ∑ m, x m ^ 2 := by
    have q1 : ∑ m : Fin (D.N+1), x m * ∑ l ∈ range (D.N+1), D.Gt m l * ex D x l
        = D.bil (ex D x) (ex D x) := by
      rw [← Gm_quad]; simp only [dotProduct, mulVec, Gm]
      refine sum_congr rfl fun m _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun l => D.Gt m l * ex D x l)]; simp only [ex_fin]
    have q2 : ∑ m : Fin (D.N+1), x m * ∑ l ∈ range (D.N+1), D.Gt l m * ex D x l
        = D.bil (ex D x) (ex D x) := by
      rw [← q1]
      have : ∀ m : Fin (D.N+1), ∑ l ∈ range (D.N+1), D.Gt l m * ex D x l = ∑ l : Fin (D.N+1), D.Gt l m * x l :=
        fun m => by rw [← Fin.sum_univ_eq_sum_range (fun l => D.Gt l m * ex D x l)]; simp only [ex_fin]
      have t : ∀ m : Fin (D.N+1), ∑ l ∈ range (D.N+1), D.Gt m l * ex D x l = ∑ l : Fin (D.N+1), D.Gt m l * x l :=
        fun m => by rw [← Fin.sum_univ_eq_sum_range (fun l => D.Gt m l * ex D x l)]; simp only [ex_fin]
      simp only [this, t, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have q3 : ∑ m : Fin (D.N+1), x m * (D.t 0 * ∑ l ∈ range (D.N+1), ex D x l
        + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem (ex D x) j)
        = D.t 0 * (∑ l ∈ range (D.N+1), ex D x l)^2 + D.risk 0 (ex D x) (ex D x) := by
      have := abel_sum (ex D x) (fun m => D.t 0 * ∑ l ∈ range (D.N+1), ex D x l
        + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem (ex D x) j) D.N
      rw [← Fin.sum_univ_eq_sum_range (fun m => ex D x m * (D.t 0 * ∑ l ∈ range (D.N+1), ex D x l
        + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem (ex D x) j))] at this
      simp only [ex_fin] at this
      rw [this, Data.risk, Nat.Ico_zero_eq_range]
      simp only [range_zero, sum_empty, add_zero]
      congr 1
      · ring
      · refine sum_congr rfl fun j _ => ?_
        rw [sum_range_succ (fun j => (D.t (j+1) - D.t j) * D.rem (ex D x) j) j]
        simp only [Data.rem]; ring
    have q4 : x ⬝ᵥ (Γm D *ᵥ x)
        = ∑ m : Fin (D.N+1), x m * ∑ l ∈ range (D.N+1), D.Gt m l * ex D x l
          + ∑ m : Fin (D.N+1), x m * ∑ l ∈ range (D.N+1), D.Gt l m * ex D x l
          + D.γ * D.σ^2 * ∑ m : Fin (D.N+1), x m * (D.t 0 * ∑ l ∈ range (D.N+1), ex D x l
              + ∑ j ∈ range m, (D.t (j+1) - D.t j) * D.rem (ex D x) j)
          + 2 * D.θ * ∑ m, x m ^ 2 := by
      rw [mul_sum univ _ (D.γ * D.σ^2), mul_sum univ _ (2 * D.θ), ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib, dotProduct]
      exact sum_congr rfl fun m _ => by rw [Γm_vec]; ring
    rw [q4, q1, q2, q3]; ring
  have h1 := D.risk_self_nonneg 0 (ex D x)
  have h2 := D.t0
  have h3 : 0 ≤ ∑ m, x m ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ D.γ * D.σ^2 * (D.t 0 * (∑ l ∈ range (D.N+1), ex D x l)^2 + D.risk 0 (ex D x) (ex D x))
      + 2 * D.θ * ∑ m, x m ^ 2 := by positivity
  rw [e]; linarith

lemma bil_ex_pos {x : Fin (D.N+1) → ℝ} (hx : x ≠ 0) : 0 < D.bil (ex D x) (ex D x) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
  exact D.bil_self_pos ⟨l, Nat.lt_succ_iff.1 l.2, by rw [ex_fin]; exact hl⟩

/-- The strategies (10) solve the first-order system. -/
lemma star_system : (∀ i, ∀ m ≤ D.N, D.gr 0 i (fun j => ex D (star D j)) (D.e m) = 0) ∧
    ∀ i, ∑ l ∈ range (D.N+1), ex D (star D i) l = D.X i := by
  have key : ∀ _ : Fin n, (∃ c : ℝ, (Γm D + ((n:ℝ) - 1) • Gm D) *ᵥ vv D = fun _ => c) ∧ ∑ l, vv D l = 1 :=
    fun i => normed_spec D fun x hx => by
      have h1 := Γm_quad D x
      have h2 := bil_ex_pos D hx
      have hn : (1:ℝ) ≤ n := by exact_mod_cast Fin.pos i
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Gm_quad, smul_eq_mul]
      have := mul_nonneg (sub_nonneg.2 hn) h2.le
      linarith
  have hw : (∃ c : ℝ, (Γm D - Gm D) *ᵥ ww D = fun _ => c) ∧ ∑ l, ww D l = 1 :=
    normed_spec D fun x hx => by
      have h1 := Γm_quad D x
      have h2 := bil_ex_pos D hx
      rw [sub_mulVec, dotProduct_sub, Gm_quad]; linarith
  constructor
  · intro i m hm
    obtain ⟨⟨c, hc⟩, -⟩ := key i
    obtain ⟨⟨d, hd⟩, -⟩ := hw
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    have h0 : star D i = Xbar D • vv D + (D.X i - Xbar D) • ww D := by ext l; simp [star]
    have hsum : ∑ j, star D j = ((n:ℝ) * Xbar D) • vv D := by
      ext l
      simp only [Finset.sum_apply, star, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
      have : (n:ℝ) * Xbar D = ∑ j, D.X j := by rw [Xbar]; field_simp
      rw [this]; ring
    have hconst : Γm D *ᵥ star D i + Gm D *ᵥ (∑ j, star D j - star D i)
        = fun _ => Xbar D * c + (D.X i - Xbar D) * d := by
      have e1 : Γm D *ᵥ star D i + Gm D *ᵥ (∑ j, star D j - star D i)
          = Xbar D • ((Γm D + ((n:ℝ) - 1) • Gm D) *ᵥ vv D)
            + (D.X i - Xbar D) • ((Γm D - Gm D) *ᵥ ww D) := by
        rw [hsum, h0]
        simp only [mulVec_add, mulVec_sub, mulVec_smul, add_mulVec, sub_mulVec, smul_mulVec]
        module
      rw [e1, hc, hd]; ext; simp
    have := gr_e D (star D) i ⟨m, Nat.lt_succ_of_le hm⟩
    rw [hconst] at this
    simpa using this
  · intro i
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [ex_fin, star, sum_add_distrib, ← mul_sum, (key i).2, hw.2]; ring

/-- **The question of Remark 2.5 of Luo and Schied, answered for `γ > 0`.** In the Bachelier model the
strategies (10) are a Nash equilibrium for CARA utility maximization among adapted strategies,
and every such equilibrium equals them almost surely. -/
theorem luo_schied_unique (D : Data n) {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ mΩ) (B : ℝ → Ω → ℝ) (hB : IsBM B F μ) :
    (∃ Ξ, Nash D B F μ Ξ ∧ ∀ i (l : Fin (D.N+1)) ω, Ξ i l ω = star D i l) ∧
    ∀ Ξ, Nash D B F μ Ξ → ∀ i (l : Fin (D.N+1)), ∀ᵐ ω ∂μ, Ξ i l ω = star D i l := by
  obtain ⟨hg, hs⟩ := star_system D
  refine ⟨⟨fun i l _ => ex D (star D i) l, nash_of_system hB hg hs, fun i l _ => ex_fin D _ l⟩, ?_⟩
  intro Ξ hN i l
  obtain ⟨x, hx, hu⟩ := nash_unique D
  have hl := Nat.lt_succ_iff.1 l.2
  filter_upwards [hu μ F B hB Ξ hN i l hl] with ω hω
  rw [hω, ← hx _ hg hs i l hl, ex_fin]
end LS
end
end

section
/-! Part 5: the hypothesis `IsBM` is met by every measurable process that is (pre-)Brownian in
the sense of Mathlib, with the filtration it generates. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LS
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- the filtration generated by `X`, indexed by real times -/
def genFil (X : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (X t)) : Filtration ℝ mΩ where
  seq t := ⨆ s : Set.Iic t.toNNReal, MeasurableSpace.comap (X s) inferInstance
  mono' := fun _ _ hst => iSup_le fun r =>
    le_iSup (fun s : Set.Iic _ => MeasurableSpace.comap (X s) inferInstance)
      ⟨r.1, le_trans r.2 (Real.toNNReal_le_toNNReal hst)⟩
  le' := fun _ => iSup_le fun r => (hm r).comap_le

theorem isBM_of_isPreBrownianReal {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hX : IsPreBrownianReal X μ) : IsBM (fun t => X t.toNNReal) (genFil X hm) μ where
  zero := by simpa using hX.eval_zero_ae_eq_zero
  adapted t _ := by
    refine measurable_iff_comap_le.2 ?_
    exact le_iSup (fun s : Set.Iic t.toNNReal => MeasurableSpace.comap (X s) inferInstance)
      ⟨t.toNNReal, Set.mem_Iic.2 le_rfl⟩
  law s t hs hst := by
    have h := (hX.hasLaw_sub t.toNNReal s.toNNReal).map_eq
    have e : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = Real.toNNReal (t - s) := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst),
        Real.coe_toNNReal _ (sub_nonneg.2 hst), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    rw [← e]; exact h
  indep s t hs hst := by
    have h := (hX.indepFun_shift s.toNNReal).symm
    have h' : Indep (MeasurableSpace.comap (fun ω (r : Set.Iic s.toNNReal) => X r ω) inferInstance)
        (MeasurableSpace.comap (fun ω r => X (s.toNNReal + r) ω - X s.toNNReal ω) inferInstance) μ := h
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h' ?_) ?_
    · have e : (fun ω => X t.toNNReal ω - X s.toNNReal ω)
          = (fun f : ℝ≥0 → ℝ => f (t.toNNReal - s.toNNReal)) ∘
            fun ω r => X (s.toNNReal + r) ω - X s.toNNReal ω := by
        ext ω; simp [add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal hst)]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · refine iSup_le fun r => ?_
      have e : X r = (fun f : Set.Iic s.toNNReal → ℝ => f r) ∘
          fun ω (r : Set.Iic s.toNNReal) => X r ω := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
end LS
end

#print axioms LS.luo_schied_unique
#print axioms LS.isBM_of_isPreBrownianReal
