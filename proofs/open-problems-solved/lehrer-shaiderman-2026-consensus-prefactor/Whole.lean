import Mathlib

/-!
# The critical logarithmic prefactor for consensus under expanding epochs

Ehud Lehrer and Dimitry Shaiderman, "The Logarithmic Threshold for Consensus Under Expanding
Communication Epochs", arXiv:2612.23907v1 (15 Dec 2026), Assumption 1 and Section 6, Open Problem 1.

`critical_prefactor`: for every `n ≥ 3` and `η ∈ (0, 1/2]` the critical prefactor is
`c* = 1 / (⌊(n-1)/2⌋ log (1/η))`: consensus for every `c < c*` (`Δ_k ≤ c log k + β`), and for every
`ρ > c*` a network under Assumption 1 with `ρ log k ≤ Δ_k ≤ ρ log k + β` and without consensus.
`consensus_at_critical_odd`: for odd `n`, consensus also at `c = c*`.
Opinions are real numbers; for opinions in `ℝ^d` apply the first part to each coordinate, and use the
second in one coordinate.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace LehrerShaiderman

/-! ## Model (Assumption 1 of arXiv:2612.23907v1) -/

def RowStochastic {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j : Fin n, M i j = 1)

def matMul {n : ℕ} (A B : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => ∑ k : Fin n, A i k * B k j

def matId (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 1 else 0

def matVec {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, M i j * x j

/-- Transition matrix `P(s, s + d) = W(s + d - 1) ⋯ W(s)`. -/
def epochProdLen {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (s : ℕ) : ℕ → Fin n → Fin n → ℝ
  | 0 => matId n
  | d + 1 => matMul (W (s + d)) (epochProdLen W s d)

def epochProd {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (s e : ℕ) : Fin n → Fin n → ℝ :=
  epochProdLen W s (e - s)

/-- `ActiveEdge W a b j i` means `(j, i)` is active in `[a, b)`, i.e., `i` places positive
weight on `j` at some step `t ∈ [a, b)`. -/
def ActiveEdge {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (a b : ℕ) (j i : Fin n) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ 0 < W t i j

def StrongEpochConn {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (a b : ℕ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (ActiveEdge W a b) j i

/-- Assumption 1 of arXiv:2612.23907v1 (epochs indexed by `k = 0, 1, ...`, so `I_{k+1} = [τ k, τ (k+1))`). -/
def Assumption1 {n : ℕ} (η : ℝ) (τ : ℕ → ℕ) (W : ℕ → Fin n → Fin n → ℝ) : Prop :=
  0 < η ∧ η ≤ 1 / 2 ∧
  (∀ t, RowStochastic (W t)) ∧
  (∀ t i, η ≤ W t i i) ∧
  (∀ t i j, 0 < W t i j → η ≤ W t i j) ∧
  τ 0 = 0 ∧ StrictMono τ ∧
  (∀ k, StrongEpochConn W (τ k) (τ (k + 1)))

def evolve {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (t0 : ℕ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => matVec (W (t0 + k)) (evolve W t0 x0 k)

def AchievesConsensus {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) : Prop :=
  ∀ (t0 : ℕ) (x0 : Fin n → ℝ),
    ∃ xStar : ℝ, ∀ i : Fin n, Tendsto (fun k => evolve W t0 x0 k i) atTop (nhds xStar)

/-- Consensus fails: from some initial profile `x(0)` at time 0 there is no common limit. -/
def FailsConsensus {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) : Prop :=
  ∃ x0 : Fin n → ℝ, ¬ ∃ xStar : ℝ, ∀ i : Fin n,
    Tendsto (fun k => evolve W 0 x0 k i) atTop (nhds xStar)

lemma FailsConsensus.not_achieves {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ} (h : FailsConsensus W) :
    ¬ AchievesConsensus W := fun hc => h.elim fun x0 hx => hx (hc 0 x0)

/-! ## Basic matrix and evolution lemmas -/

lemma rowStochastic_matId (n : ℕ) : RowStochastic (matId n) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j <;> simp [matId, h]
  · simp [matId]

lemma rowStochastic_matMul {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (hA : RowStochastic A) (hB : RowStochastic B) : RowStochastic (matMul A B) := by
  refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j), fun i => ?_⟩
  calc ∑ j, ∑ k, A i k * B k j
      = ∑ k, ∑ j, A i k * B k j := Finset.sum_comm
    _ = ∑ k, A i k * ∑ j, B k j := by congr 1; ext k; rw [Finset.mul_sum]
    _ = ∑ k, A i k * 1 := by simp [hB.2]
    _ = 1 := by simp [hA.2]

lemma rowStochastic_epochProdLen {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ}
    (hW : ∀ t, RowStochastic (W t)) (s d : ℕ) : RowStochastic (epochProdLen W s d) := by
  induction d with
  | zero => exact rowStochastic_matId n
  | succ d ih => exact rowStochastic_matMul (hW (s + d)) ih

lemma rowStochastic_epochProd {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ}
    (hW : ∀ t, RowStochastic (W t)) (s e : ℕ) : RowStochastic (epochProd W s e) :=
  rowStochastic_epochProdLen hW s (e - s)

lemma matVec_matMul {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  ext i
  simp only [matVec, matMul]
  calc ∑ j, (∑ k, A i k * B k j) * x j
      = ∑ j, ∑ k, A i k * (B k j * x j) := by
          congr 1; ext j; rw [Finset.sum_mul]
          congr 1; ext k; ring
    _ = ∑ k, ∑ j, A i k * (B k j * x j) := Finset.sum_comm
    _ = ∑ k, A i k * ∑ j, B k j * x j := by congr 1; ext k; rw [Finset.mul_sum]

lemma evolve_eq_epochProdLen {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (t0 : ℕ) (x0 : Fin n → ℝ) (d : ℕ) :
    evolve W t0 x0 d = matVec (epochProdLen W t0 d) x0 := by
  induction d with
  | zero =>
    ext i; simp [evolve, epochProdLen, matVec, matId]
  | succ d ih =>
    simp only [evolve, epochProdLen, ih, matVec_matMul]

lemma evolve_add {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (t0 : ℕ) (x0 : Fin n → ℝ) (d1 d2 : ℕ) :
    evolve W t0 x0 (d1 + d2) = evolve W (t0 + d1) (evolve W t0 x0 d1) d2 := by
  induction d2 with
  | zero => rfl
  | succ d2 ih =>
    have hidx : t0 + (d1 + d2) = t0 + d1 + d2 := by omega
    rw [← Nat.add_assoc]
    simp only [evolve, ih, hidx]

lemma evolve_eq_epochProd {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (t0 : ℕ) (x0 : Fin n → ℝ)
    {s e : ℕ} (h0 : t0 ≤ s) (hse : s ≤ e) :
    evolve W t0 x0 (e - t0) = matVec (epochProd W s e) (evolve W t0 x0 (s - t0)) := by
  have h1 : e - t0 = (s - t0) + (e - s) := by omega
  have h2 : t0 + (s - t0) = s := by omega
  rw [h1, evolve_add, h2, evolve_eq_epochProdLen, epochProd]

lemma epochProdLen_add {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) (s d1 d2 : ℕ) :
    epochProdLen W s (d1 + d2) = matMul (epochProdLen W (s + d1) d2) (epochProdLen W s d1) := by
  induction d2 with
  | zero =>
    ext i j; simp [epochProdLen, matMul, matId]
  | succ d2 ih =>
    have hidx : s + (d1 + d2) = s + d1 + d2 := by omega
    calc epochProdLen W s (d1 + (d2 + 1))
        = matMul (W (s + (d1 + d2))) (epochProdLen W s (d1 + d2)) := by
            rw [← Nat.add_assoc]; rfl
      _ = matMul (W (s + d1 + d2)) (matMul (epochProdLen W (s + d1) d2) (epochProdLen W s d1)) := by
            rw [hidx, ih]
      _ = matMul (matMul (W (s + d1 + d2)) (epochProdLen W (s + d1) d2)) (epochProdLen W s d1) := by
            ext i j
            simp only [matMul]
            calc ∑ k, W (s + d1 + d2) i k * ∑ l, epochProdLen W (s + d1) d2 k l * epochProdLen W s d1 l j
                = ∑ k, ∑ l, W (s + d1 + d2) i k * (epochProdLen W (s + d1) d2 k l * epochProdLen W s d1 l j) := by
                    congr 1; ext k; rw [Finset.mul_sum]
              _ = ∑ l, ∑ k, W (s + d1 + d2) i k * (epochProdLen W (s + d1) d2 k l * epochProdLen W s d1 l j) :=
                    Finset.sum_comm
              _ = ∑ l, (∑ k, W (s + d1 + d2) i k * epochProdLen W (s + d1) d2 k l) * epochProdLen W s d1 l j := by
                    congr 1; ext l; rw [Finset.sum_mul]
                    congr 1; ext k; ring
      _ = matMul (epochProdLen W (s + d1) (d2 + 1)) (epochProdLen W s d1) := rfl

lemma epochProd_comp {n : ℕ} (W : ℕ → Fin n → Fin n → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    epochProd W a c = matMul (epochProd W b c) (epochProd W a b) := by
  simp only [epochProd]
  have h1 : c - a = (b - a) + (c - b) := by omega
  have h2 : a + (b - a) = b := by omega
  rw [h1, epochProdLen_add, h2]

lemma epochProd_nonneg {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ}
    (hW : ∀ t, RowStochastic (W t)) (a b : ℕ) (i j : Fin n) :
    0 ≤ epochProd W a b i j :=
  (rowStochastic_epochProd hW a b).1 i j

lemma matMul_single_ge {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i k j : Fin n) :
    A i k * B k j ≤ matMul A B i j :=
  Finset.single_le_sum (fun l _ => mul_nonneg (hA i l) (hB l j)) (Finset.mem_univ k)

lemma epochProd_diag_ge {n : ℕ} {η : ℝ} {W : ℕ → Fin n → Fin n → ℝ}
    (hη : 0 ≤ η) (hW : ∀ t, RowStochastic (W t)) (hdiag : ∀ t i, η ≤ W t i i)
    (a b : ℕ) (i : Fin n) :
    η ^ (b - a) ≤ epochProd W a b i i := by
  unfold epochProd
  induction (b - a) with
  | zero => simp [epochProdLen, matId]
  | succ d ih =>
    simp only [epochProdLen]
    calc η ^ (d + 1) = η * η ^ d := by ring
      _ ≤ W (a + d) i i * epochProdLen W a d i i :=
          mul_le_mul (hdiag (a + d) i) ih (pow_nonneg hη d) ((hW (a + d)).1 i i)
      _ ≤ matMul (W (a + d)) (epochProdLen W a d) i i :=
          matMul_single_ge (hW (a + d)).1 (rowStochastic_epochProdLen hW a d).1 i i i

lemma epochProd_single_step {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ} (t : ℕ) :
    epochProd W t (t + 1) = W t := by
  ext i j
  simp [epochProd, epochProdLen, matMul, matId]

lemma epochProd_edge_ge {n : ℕ} {η : ℝ} {W : ℕ → Fin n → Fin n → ℝ}
    (hη : 0 ≤ η) (hW : ∀ t, RowStochastic (W t)) (hdiag : ∀ t i, η ≤ W t i i)
    {a b t : ℕ} (hat : a ≤ t) (htb : t < b) {u v : Fin n} (hedge : η ≤ W t u v) :
    η ^ (b - a) ≤ epochProd W a b u v := by
  have hcomp1 : epochProd W a b = matMul (epochProd W (t + 1) b) (epochProd W a (t + 1)) :=
    epochProd_comp W (by omega) (by omega)
  have hcomp2 : epochProd W a (t + 1) = matMul (epochProd W t (t + 1)) (epochProd W a t) :=
    epochProd_comp W hat (by omega)
  have h1 : epochProd W (t + 1) b u u * epochProd W a (t + 1) u v ≤ epochProd W a b u v := by
    rw [hcomp1]
    exact matMul_single_ge (epochProd_nonneg hW _ _) (epochProd_nonneg hW _ _) u u v
  have h2 : W t u v * epochProd W a t v v ≤ epochProd W a (t + 1) u v := by
    rw [hcomp2, epochProd_single_step]
    exact matMul_single_ge (hW t).1 (epochProd_nonneg hW _ _) u v v
  have hd1 := epochProd_diag_ge hη hW hdiag (t + 1) b u
  have hd2 := epochProd_diag_ge hη hW hdiag a t v
  have hexp : b - a = (b - (t + 1)) + 1 + (t - a) := by omega
  calc η ^ (b - a)
      = η ^ (b - (t + 1)) * (η * η ^ (t - a)) := by rw [hexp]; ring
    _ ≤ epochProd W (t + 1) b u u * (W t u v * epochProd W a t v v) :=
        mul_le_mul hd1 (mul_le_mul hedge hd2 (pow_nonneg hη _) ((hW t).1 u v))
          (mul_nonneg hη (pow_nonneg hη _)) (epochProd_nonneg hW _ _ u u)
    _ ≤ epochProd W (t + 1) b u u * epochProd W a (t + 1) u v :=
        mul_le_mul_of_nonneg_left h2 (epochProd_nonneg hW _ _ u u)
    _ ≤ epochProd W a b u v := h1

lemma exists_crossing_edge {n : ℕ} {W : ℕ → Fin n → Fin n → ℝ} {a b : ℕ}
    (hSC : StrongEpochConn W a b) {S : Finset (Fin n)} (hS_ne : S.Nonempty) (hS_lt : S.card < n) :
    ∃ t u v, a ≤ t ∧ t < b ∧ u ∈ S ∧ v ∉ S ∧ 0 < W t u v := by
  have hcompl_ne : ∃ v0 : Fin n, v0 ∉ S := by
    by_contra hall
    push Not at hall
    have hEq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hEq, Finset.card_fin] at hS_lt
    exact Nat.lt_irrefl n hS_lt
  obtain ⟨u0, hu0⟩ := hS_ne
  obtain ⟨v0, hv0⟩ := hcompl_ne
  have hpath : Relation.ReflTransGen (ActiveEdge W a b) v0 u0 := hSC u0 v0
  have hstep : ∀ x y, Relation.ReflTransGen (ActiveEdge W a b) x y →
      x ∉ S → y ∈ S → ∃ u v, u ∈ S ∧ v ∉ S ∧ ActiveEdge W a b v u := by
    intro x y hxy hx hy
    induction hxy with
    | refl => exact absurd hy hx
    | @tail b c hxb hbc ih =>
      by_cases hb : b ∈ S
      · exact ih hb
      · exact ⟨c, b, hy, hb, hbc⟩
  obtain ⟨u, v, hu, hv, t, hat, htb, hpos⟩ := hstep v0 u0 hpath hv0 hu0
  exact ⟨t, u, v, hat, htb, hu, hv, hpos⟩

/-! ## Theorem 1 (Lower bound): consensus for `c ≤ 1 / (h λ)`, `h = ⌊n / 2⌋` -/

def reachSet {n : ℕ} (η : ℝ) (W : ℕ → Fin n → Fin n → ℝ) (e t : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => η ^ (e - t) ≤ epochProd W t e i j)

lemma reachSet_self {n : ℕ} {η : ℝ} {W : ℕ → Fin n → Fin n → ℝ}
    (hη : 0 ≤ η) (hW : ∀ t, RowStochastic (W t)) (hdiag : ∀ t i, η ≤ W t i i)
    (e t : ℕ) (i : Fin n) :
    i ∈ reachSet η W e t i := by
  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact epochProd_diag_ge hη hW hdiag t e i

lemma reachSet_mono {n : ℕ} {η : ℝ} {W : ℕ → Fin n → Fin n → ℝ}
    (hη : 0 ≤ η) (hW : ∀ t, RowStochastic (W t)) (hdiag : ∀ t i, η ≤ W t i i)
    {a b e : ℕ} (hab : a ≤ b) (hbe : b ≤ e) (i : Fin n) :
    reachSet η W e b i ⊆ reachSet η W e a i := by
  intro j hj
  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have hcomp : epochProd W a e = matMul (epochProd W b e) (epochProd W a b) :=
    epochProd_comp W hab hbe
  have hexp : e - a = (e - b) + (b - a) := by omega
  calc η ^ (e - a)
      = η ^ (e - b) * η ^ (b - a) := by rw [hexp, pow_add]
    _ ≤ epochProd W b e i j * epochProd W a b j j :=
        mul_le_mul hj (epochProd_diag_ge hη hW hdiag a b j)
          (pow_nonneg hη _) (epochProd_nonneg hW _ _ i j)
    _ ≤ epochProd W a e i j := by
        rw [hcomp]
        exact matMul_single_ge (epochProd_nonneg hW _ _) (epochProd_nonneg hW _ _) i j j

lemma reachSet_grow {n : ℕ} {η : ℝ} {W : ℕ → Fin n → Fin n → ℝ}
    (hη : 0 ≤ η) (hW : ∀ t, RowStochastic (W t)) (hdiag : ∀ t i, η ≤ W t i i)
    (hmin : ∀ t i j, 0 < W t i j → η ≤ W t i j)
    {a b e : ℕ} (hab : a ≤ b) (hbe : b ≤ e) (hSC : StrongEpochConn W a b)
    (i : Fin n) :
    min n ((reachSet η W e b i).card + 1) ≤ (reachSet η W e a i).card := by
  have hsub := reachSet_mono hη hW hdiag hab hbe i
  by_cases hfull : (reachSet η W e b i).card < n
  · have hne : (reachSet η W e b i).Nonempty := ⟨i, reachSet_self hη hW hdiag e b i⟩
    obtain ⟨t, u, v, hat, htb, hu, hv, hpos⟩ := exists_crossing_edge hSC hne hfull
    have hv_in : v ∈ reachSet η W e a i := by
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hcomp : epochProd W a e = matMul (epochProd W b e) (epochProd W a b) :=
        epochProd_comp W hab hbe
      have huv : η ^ (b - a) ≤ epochProd W a b u v :=
        epochProd_edge_ge hη hW hdiag hat htb (hmin t u v hpos)
      have hexp : e - a = (e - b) + (b - a) := by omega
      calc η ^ (e - a)
          = η ^ (e - b) * η ^ (b - a) := by rw [hexp, pow_add]
        _ ≤ epochProd W b e i u * epochProd W a b u v :=
            mul_le_mul hu huv (pow_nonneg hη _) (epochProd_nonneg hW _ _ i u)
        _ ≤ epochProd W a e i v := by
            rw [hcomp]
            exact matMul_single_ge (epochProd_nonneg hW _ _) (epochProd_nonneg hW _ _) i u v
    have hcard_lt : (reachSet η W e b i).card < (reachSet η W e a i).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => hv (hEq ▸ hv_in)⟩)
    omega
  · have hcard_eq : (reachSet η W e b i).card = n := by
      have hle : (reachSet η W e b i).card ≤ n := by
        simpa using Finset.card_le_univ (reachSet η W e b i)
      omega
    have hcard_a := Finset.card_le_card hsub
    omega

lemma reachSet_after_k_epochs {n : ℕ} {η : ℝ} {τ : ℕ → ℕ} {W : ℕ → Fin n → Fin n → ℝ}
    (hA : Assumption1 η τ W) (r : ℕ) (i : Fin n) :
    ∀ k : ℕ, min n (k + 1) ≤ (reachSet η W (τ (r + k)) (τ r) i).card := by
  intro k
  induction k generalizing r with
  | zero =>
    have hself := reachSet_self (le_of_lt hA.1) hA.2.2.1 hA.2.2.2.1 (τ r) (τ r) i
    have hpos : 1 ≤ (reachSet η W (τ r) (τ r) i).card := Finset.card_pos.mpr ⟨i, hself⟩
    exact le_trans (min_le_right _ _) hpos
  | succ k ih =>
    have hstep := reachSet_grow (le_of_lt hA.1) hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
      (le_of_lt (hA.2.2.2.2.2.2.1 (show r < r + 1 by omega)))
      (hA.2.2.2.2.2.2.1.monotone (by omega : r + 1 ≤ r + (k + 1)))
      (hA.2.2.2.2.2.2.2 r) i
    have hih := ih (r + 1)
    have heq : r + 1 + k = r + (k + 1) := by omega
    rw [heq] at hih
    omega

lemma common_ancestor_block {n : ℕ} {η : ℝ} {τ : ℕ → ℕ} {W : ℕ → Fin n → Fin n → ℝ}
    (hA : Assumption1 η τ W) (s : ℕ) (i i' : Fin n) :
    ∃ j : Fin n,
      η ^ (τ (s + n / 2) - τ s) ≤ epochProd W (τ s) (τ (s + n / 2)) i j ∧
      η ^ (τ (s + n / 2) - τ s) ≤ epochProd W (τ s) (τ (s + n / 2)) i' j := by
  let S1 := reachSet η W (τ (s + n / 2)) (τ s) i
  let S2 := reachSet η W (τ (s + n / 2)) (τ s) i'
  have h1 : min n (n / 2 + 1) ≤ S1.card := reachSet_after_k_epochs hA s i (n / 2)
  have h2 : min n (n / 2 + 1) ≤ S2.card := reachSet_after_k_epochs hA s i' (n / 2)
  have hnonempty : (S1 ∩ S2).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hcard_union : S1.card + S2.card ≤ n := by
      have hu : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint hdisj
      have hle : (S1 ∪ S2).card ≤ n := by simpa using Finset.card_le_univ (S1 ∪ S2)
      omega
    have hpos := i.pos
    rcases Nat.lt_or_ge n 2 with h | h
    · have e1 : min n (n / 2 + 1) = 1 := by omega
      have hii : i = i' := Fin.ext (by omega)
      rw [e1] at h1
      have : S1 = S2 := by simp only [S1, S2, hii]
      rw [this, disjoint_self, Finset.bot_eq_empty] at hdisj
      rw [this, hdisj] at h1; simp at h1
    · have e1 : min n (n / 2 + 1) = n / 2 + 1 := by omega
      rw [e1] at h1 h2; omega
  obtain ⟨j, hj⟩ := hnonempty
  simp only [Finset.mem_inter, S1, S2, reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj.1, hj.2⟩

/-! ## Profile min, max, and diameter contraction -/

def profMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x

def profMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x

def profDiam {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  profMax hn x - profMin hn x

lemma profMin_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) : profMin hn x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

lemma le_profMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) : x i ≤ profMax hn x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma profDiam_nonneg {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : 0 ≤ profDiam hn x :=
  sub_nonneg.mpr (le_trans (profMin_le hn x ⟨0, hn⟩) (le_profMax hn x ⟨0, hn⟩))

lemma matVec_ge_profMin {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) (i : Fin n) :
    profMin hn x ≤ matVec M x i := by
  calc profMin hn x = (∑ j, M i j) * profMin hn x := by rw [hM.2, one_mul]
    _ = ∑ j, M i j * profMin hn x := Finset.sum_mul ..
    _ ≤ ∑ j, M i j * x j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (profMin_le hn x j) (hM.1 i j)

lemma matVec_le_profMax {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) (i : Fin n) :
    matVec M x i ≤ profMax hn x := by
  calc ∑ j, M i j * x j
      ≤ ∑ j, M i j * profMax hn x :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_profMax hn x j) (hM.1 i j)
    _ = (∑ j, M i j) * profMax hn x := (Finset.sum_mul ..).symm
    _ = profMax hn x := by rw [hM.2, one_mul]

lemma profMin_matVec_ge {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) : profMin hn x ≤ profMin hn (matVec M x) :=
  Finset.le_inf' _ _ fun i _ => matVec_ge_profMin hn hM x i

lemma profMax_matVec_le {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) : profMax hn (matVec M x) ≤ profMax hn x :=
  Finset.sup'_le _ _ fun i _ => matVec_le_profMax hn hM x i

lemma profDiam_matVec_le {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) : profDiam hn (matVec M x) ≤ profDiam hn x :=
  sub_le_sub (profMax_matVec_le hn hM x) (profMin_matVec_ge hn hM x)

lemma common_ancestor_diff {n : ℕ} (hn : 0 < n) {M : Fin n → Fin n → ℝ} (hM : RowStochastic M)
    (x : Fin n → ℝ) {α : ℝ} {i i' j : Fin n} (hi : α ≤ M i j) (hi' : α ≤ M i' j) :
    matVec M x i - matVec M x i' ≤ (1 - α) * profDiam hn x := by
  let q : Fin n → ℝ := fun k => M i k - if k = j then α else 0
  let q' : Fin n → ℝ := fun k => M i' k - if k = j then α else 0
  have hq_nn : ∀ k, 0 ≤ q k := fun k => by
    dsimp [q]; by_cases h : k = j
    · simp [h, hi]
    · simp [h, hM.1 i k]
  have hq'_nn : ∀ k, 0 ≤ q' k := fun k => by
    dsimp [q']; by_cases h : k = j
    · simp [h, hi']
    · simp [h, hM.1 i' k]
  have hq_sum : ∑ k, q k = 1 - α := by
    simp only [q, Finset.sum_sub_distrib, hM.2 i, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hq'_sum : ∑ k, q' k = 1 - α := by
    simp only [q', Finset.sum_sub_distrib, hM.2 i', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdiff : matVec M x i - matVec M x i' = ∑ k, q k * x k - ∑ k, q' k * x k := by
    simp only [matVec, q, q', sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have h1 : ∑ k, q k * x k ≤ (1 - α) * profMax hn x := by
    calc ∑ k, q k * x k
        ≤ ∑ k, q k * profMax hn x :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_profMax hn x k) (hq_nn k)
      _ = (∑ k, q k) * profMax hn x := (Finset.sum_mul ..).symm
      _ = (1 - α) * profMax hn x := by rw [hq_sum]
  have h2 : (1 - α) * profMin hn x ≤ ∑ k, q' k * x k := by
    calc (1 - α) * profMin hn x = (∑ k, q' k) * profMin hn x := by rw [hq'_sum]
      _ = ∑ k, q' k * profMin hn x := Finset.sum_mul ..
      _ ≤ ∑ k, q' k * x k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (profMin_le hn x k) (hq'_nn k)
  have h3 : (1 - α) * profDiam hn x = (1 - α) * profMax hn x - (1 - α) * profMin hn x := by
    unfold profDiam; ring
  linarith

lemma block_diam_contraction {n : ℕ} (hn : 0 < n) {η : ℝ} {τ : ℕ → ℕ}
    {W : ℕ → Fin n → Fin n → ℝ} (hA : Assumption1 η τ W) (s : ℕ) (x : Fin n → ℝ) :
    profDiam hn (matVec (epochProd W (τ s) (τ (s + n / 2))) x) ≤
      Real.exp (-(η ^ (τ (s + n / 2) - τ s))) * profDiam hn x := by
  let M := epochProd W (τ s) (τ (s + n / 2))
  let α := η ^ (τ (s + n / 2) - τ s)
  have hM : RowStochastic M := rowStochastic_epochProd hA.2.2.1 _ _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' hne (matVec M x)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne (matVec M x)
  obtain ⟨j, hj1, hj2⟩ := common_ancestor_block hA s iMax iMin
  have hdiff := common_ancestor_diff hn hM x hj1 hj2
  have hdiam_le : profDiam hn (matVec M x) ≤ (1 - α) * profDiam hn x := by
    simpa [profDiam, profMax, profMin, hiMax, hiMin] using hdiff
  have hexp : 1 - α ≤ Real.exp (-α) := by
    linarith [Real.add_one_le_exp (-α)]
  exact le_trans hdiam_le (mul_le_mul_of_nonneg_right hexp (profDiam_nonneg hn x))

lemma epoch_sum_le {τ : ℕ → ℕ} {h : ℕ} {c β : ℝ} (hc : 0 ≤ c)
    (hΔ : ∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ c * Real.log k + β) (r : ℕ) :
    (τ (h * r + h) - τ (h * r) : ℝ) ≤ h * (c * Real.log (h * (r + 1)) + β) := by
  have hmono : ∀ u : ℕ, u < h →
      (τ (h * r + u + 1) - τ (h * r + u) : ℝ) ≤ c * Real.log (h * (r + 1)) + β := by
    intro u hu
    have hstep := hΔ (h * r + u + 1) (by omega)
    have hlog : Real.log ((h * r + u + 1 : ℕ) : ℝ) ≤ Real.log (h * (r + 1) : ℝ) := by
      apply Real.log_le_log (by positivity)
      have : h * r + u + 1 ≤ h * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hlog hc
    rw [show h * r + u + 1 - 1 = h * r + u by omega] at hstep
    linarith
  have htele : ∀ m : ℕ, m ≤ h →
      (τ (h * r + m) - τ (h * r) : ℝ) ≤ m * (c * Real.log (h * (r + 1)) + β) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hmono m (by omega)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  exact htele h le_rfl

lemma tendsto_sum_harmonic_tail (r0 : ℕ) :
    Tendsto (fun R : ℕ => ∑ k ∈ Finset.range R, (1 : ℝ) / (k + r0 + 1 : ℝ)) atTop atTop := by
  have hnn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / (k + r0 + 1 : ℝ) := fun k => by positivity
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp fun hsum => ?_
  have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + (r0 + 1) : ℕ) : ℝ)) := by
    convert hsum using 2 with k
    push_cast; ring
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (r0 + 1)).mp h1)

/-- Consensus from a sequence of blocks: if over block `b` the range shrinks by the factor
`exp (-C / (b + b0 + 1))`, all opinions have a common limit. -/
lemma consensus_of_blocks {n : ℕ} (hn : 0 < n) {W : ℕ → Fin n → Fin n → ℝ}
    (hW : ∀ t, RowStochastic (W t)) (t0 : ℕ) (x0 : Fin n → ℝ) (s : ℕ → ℕ) (b0 : ℕ) {C : ℝ}
    (hC : 0 < C)
    (hcontr : ∀ b, profDiam hn (evolve W t0 x0 (s (b + 1))) ≤
      Real.exp (-(C * (1 / (b + b0 + 1 : ℝ)))) * profDiam hn (evolve W t0 x0 (s b))) :
    ∃ xStar : ℝ, ∀ i : Fin n, Tendsto (fun k => evolve W t0 x0 k i) atTop (nhds xStar) := by
  let x : ℕ → Fin n → ℝ := evolve W t0 x0
  have hblocks : ∀ R : ℕ, profDiam hn (x (s R)) ≤
      Real.exp (-C * ∑ k ∈ Finset.range R, (1 : ℝ) / (k + b0 + 1 : ℝ)) * profDiam hn (x (s 0)) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      refine (hcontr R).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]; congr 2; ring
  have hmin_mono : Monotone (fun k => profMin hn (x k)) :=
    monotone_nat_of_le_succ fun k => profMin_matVec_ge hn (hW (t0 + k)) (x k)
  have hmax_anti : Antitone (fun k => profMax hn (x k)) :=
    antitone_nat_of_succ_le fun k => profMax_matVec_le hn (hW (t0 + k)) (x k)
  have hdiam_anti : Antitone (fun k => profDiam hn (x k)) :=
    antitone_nat_of_succ_le fun k => profDiam_matVec_le hn (hW (t0 + k)) (x k)
  have htend_blocks : Tendsto (fun R : ℕ => profDiam hn (x (s R))) atTop (nhds 0) := by
    have hneg_bot : Tendsto (fun R : ℕ => -C * ∑ k ∈ Finset.range R, (1 : ℝ) / (k + b0 + 1 : ℝ))
        atTop atBot := (tendsto_sum_harmonic_tail b0).const_mul_atTop_of_neg (by linarith)
    have hrhs := (Real.tendsto_exp_atBot.comp hneg_bot).mul_const (profDiam hn (x (s 0)))
    rw [zero_mul] at hrhs
    exact squeeze_zero (fun R => profDiam_nonneg hn _) hblocks hrhs
  have htend_diam : Tendsto (fun k : ℕ => profDiam hn (x k)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at htend_blocks ⊢
    intro ε hε
    obtain ⟨R, hR⟩ := htend_blocks ε hε
    refine ⟨s R, fun k hk => ?_⟩
    have h2 := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (profDiam_nonneg hn _)] at h2 ⊢
    exact lt_of_le_of_lt (hdiam_anti hk) h2
  have hmin_bdd : BddAbove (Set.range (fun k => profMin hn (x k))) := by
    refine ⟨profMax hn (x 0), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_trans (profMin_le hn (x k) ⟨0, hn⟩)
      (le_trans (le_profMax hn (x k) ⟨0, hn⟩) (hmax_anti (Nat.zero_le k)))
  have htend_min : Tendsto (fun k => profMin hn (x k)) atTop
      (nhds (⨆ k, profMin hn (x k))) := tendsto_atTop_ciSup hmin_mono hmin_bdd
  have htend_max : Tendsto (fun k => profMax hn (x k)) atTop (nhds (⨆ k, profMin hn (x k))) := by
    have h1 := htend_diam.add htend_min
    rw [zero_add] at h1
    exact h1.congr fun k => by simp [profDiam]
  exact ⟨_, fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le htend_min htend_max
      (fun k => profMin_le hn (x k) i) (fun k => le_profMax hn (x k) i)⟩

lemma pow_ge_harmonic {η : ℝ} (hη : 0 < η) {T : ℕ} {a B y : ℝ} (ha : a ≤ 1) (hy : 1 ≤ y)
    (hT : (T : ℝ) * (-Real.log η) ≤ a * Real.log y + B) : Real.exp (-B) * (1 / y) ≤ η ^ T := by
  have h1 : η ^ T = Real.exp (-((T : ℝ) * (-Real.log η))) := by
    rw [show -((T : ℝ) * (-Real.log η)) = (T : ℝ) * Real.log η by ring, Real.exp_nat_mul,
      Real.exp_log hη]
  have hy0 : 0 < y := by linarith
  have h2 : Real.exp (-B) * (1 / y) = Real.exp (-B - Real.log y) := by
    rw [Real.exp_sub, Real.exp_log hy0]; ring
  rw [h1, h2]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right ha (Real.log_nonneg hy)
  linarith

/-- Consensus for `c ≤ 1/(hλ)`, `h = ⌊n/2⌋`, equality included. For odd `n` this is `c ≤ c*`. -/
theorem consensus_half {n : ℕ} (hn : 2 ≤ n) {η : ℝ} {τ : ℕ → ℕ}
    {W : ℕ → Fin n → Fin n → ℝ} (hA : Assumption1 η τ W)
    {c β : ℝ} (hc0 : 0 ≤ c) (hc : ((n / 2 : ℕ) : ℝ) * c * (-Real.log η) ≤ 1)
    (hΔ : ∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ c * Real.log k + β) :
    AchievesConsensus W := by
  have hn_pos : 0 < n := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = n / 2 := ⟨_, rfl⟩
  have hh_pos : 1 ≤ h := by omega
  rw [← hh] at hc
  have hmon := hA.2.2.2.2.2.2.1
  intro t0 x0
  have ht0_le : ∀ b, t0 ≤ τ (h * (b + t0)) := fun b =>
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hh_pos)) (hmon.le_apply)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh_pos
  refine consensus_of_blocks hn_pos hA.2.2.1 t0 x0 (fun b => τ (h * (b + t0)) - t0) t0
    (C := Real.exp (-(h * β * (-Real.log η))) * (1 / h)) (by positivity) fun b => ?_
  have hidx : h * (b + 1 + t0) = h * (b + t0) + h := by ring
  simp only [hidx]
  rw [evolve_eq_epochProd W t0 x0 (ht0_le b) (hmon.monotone (Nat.le_add_right _ h))]
  have hcontr := block_diam_contraction hn_pos hA (h * (b + t0))
    (evolve W t0 x0 (τ (h * (b + t0)) - t0))
  rw [← hh] at hcontr
  refine hcontr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (profDiam_nonneg hn_pos _))
  have hsum := epoch_sum_le (h := h) hc0 hΔ (b + t0)
  have hlam : 0 ≤ -Real.log η := by
    have := Real.log_nonpos hA.1.le (by linarith [hA.2.1]); linarith
  have hcast : ((τ (h * (b + t0) + h) - τ (h * (b + t0)) : ℕ) : ℝ) =
      (τ (h * (b + t0) + h) : ℝ) - τ (h * (b + t0)) :=
    Nat.cast_sub (hmon.monotone (Nat.le_add_right _ h))
  have hy : (1 : ℝ) ≤ h * (((b + t0 : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) ≤ ((b + t0 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have := pow_ge_harmonic hA.1 (T := τ (h * (b + t0) + h) - τ (h * (b + t0)))
    (a := h * c * (-Real.log η)) (B := h * β * (-Real.log η)) hc hy (by
      rw [hcast]
      have := mul_le_mul_of_nonneg_right hsum hlam
      linarith)
  refine le_trans (le_of_eq ?_) this
  push_cast
  field_simp



/-! ## The window lemma for even `n = 2m + 2` -/

/-- Agents whose gap `p t k` is within `μ η^{-(e-t)}`. -/
noncomputable def near {n : ℕ} (η μ : ℝ) (p : ℕ → Fin n → ℝ) (t e : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => η ^ (e - t) * p t k ≤ μ)

/-- What is used of one side: nonnegative gaps, one step back costs at most a factor `η`, and
every proper set of agents is entered in every epoch. -/
structure GapSide {n : ℕ} (η μ : ℝ) (Ed : ℕ → Fin n → Fin n → Prop) (τ : ℕ → ℕ) (N : ℕ)
    (p : ℕ → Fin n → ℝ) : Prop where
  nonneg : ∀ t k, 0 ≤ p t k
  self : ∀ s i, η * p s i ≤ p (s + 1) i
  edge : ∀ s i k, Ed s i k → η * p s k ≤ p (s + 1) i
  top : ∀ t, t ≤ τ N → ∃ i, p t i ≤ μ

section side
variable {n : ℕ} {η μ : ℝ} {Ed : ℕ → Fin n → Fin n → Prop} {τ : ℕ → ℕ} {N : ℕ}
  {p : ℕ → Fin n → ℝ}

lemma mem_near {t e : ℕ} {k : Fin n} : k ∈ near η μ p t e ↔ η ^ (e - t) * p t k ≤ μ := by
  simp [near]

lemma near_mono_e (hη0 : 0 < η) (hη1 : η ≤ 1) (h : GapSide η μ Ed τ N p) {t e e' : ℕ}
    (he : e ≤ e') : near η μ p t e ⊆ near η μ p t e' := by
  intro k hk
  rw [mem_near] at hk ⊢
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.nonneg t k)) hk
  exact pow_le_pow_of_le_one hη0.le hη1 (by omega)

lemma near_step (hη0 : 0 < η) {s e : ℕ} (hse : s + 1 ≤ e) {i k : Fin n}
    (hi : i ∈ near η μ p (s + 1) e) (hk : η * p s k ≤ p (s + 1) i) : k ∈ near η μ p s e := by
  rw [mem_near] at hi ⊢
  have : e - s = (e - (s + 1)) + 1 := by omega
  rw [this, pow_succ, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hk (pow_nonneg hη0.le _)) hi

lemma near_back (hη0 : 0 < η) (h : GapSide η μ Ed τ N p) {t1 t2 e : ℕ} (h12 : t1 ≤ t2)
    (h2 : t2 ≤ e) : near η μ p t2 e ⊆ near η μ p t1 e := by
  induction t2, h12 using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ s hs ih =>
    exact fun k hk => ih (by omega) (near_step hη0 h2 hk (h.self s k))

/-- Every nonempty proper set is entered in every epoch. -/
def Entered {n : ℕ} (Ed : ℕ → Fin n → Fin n → Prop) (τ : ℕ → ℕ) : Prop :=
  ∀ K, ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
    ∃ s i k, τ K ≤ s ∧ s < τ (K + 1) ∧ i ∈ S ∧ k ∉ S ∧ Ed s i k

lemma near_enter (hη0 : 0 < η) (h : GapSide η μ Ed τ N p) {s t e : ℕ} (hst : s + 1 ≤ t)
    (hte : t ≤ e) {i k : Fin n} (hi : i ∈ near η μ p t e) (hE : Ed s i k) :
    k ∈ near η μ p s e :=
  near_step hη0 (by omega) (near_back hη0 h hst hte hi) (h.edge s i k hE)

lemma near_nonempty (h : GapSide η μ Ed τ N p) (hη0 : 0 < η) (hη1 : η ≤ 1) {t e : ℕ}
    (ht : t ≤ τ N) : (near η μ p t e).Nonempty := by
  obtain ⟨i, hi⟩ := h.top t ht
  refine ⟨i, mem_near.mpr (le_trans ?_ hi)⟩
  exact mul_le_of_le_one_left (h.nonneg t i) (pow_le_one₀ hη0.le hη1)

lemma near_grow (hη0 : 0 < η) (hη1 : η ≤ 1) (h : GapSide η μ Ed τ N p) (hτ : StrictMono τ)
    (hE : Entered Ed τ) {K e : ℕ} (hK : K + 1 ≤ N) (he : τ (K + 1) ≤ e)
    (hc : (near η μ p (τ (K + 1)) e).card < n) :
    (near η μ p (τ (K + 1)) e).card + 1 ≤ (near η μ p (τ K) e).card := by
  obtain ⟨s, i, k, hs1, hs2, hi, hk, hed⟩ :=
    hE K _ (near_nonempty h hη0 hη1 (hτ.monotone hK)) hc
  have hk' : k ∈ near η μ p (τ K) e :=
    near_back hη0 h hs1 (by omega) (near_enter hη0 h (by omega) he hi hed)
  have hsub : insert k (near η μ p (τ (K + 1)) e) ⊆ near η μ p (τ K) e :=
    Finset.insert_subset hk' (near_back hη0 h (hτ.monotone (by omega)) he)
  simpa [Finset.card_insert_of_notMem hk] using Finset.card_le_card hsub

lemma near_ge (hη0 : 0 < η) (hη1 : η ≤ 1) (h : GapSide η μ Ed τ N p) (hτ : StrictMono τ)
    (hE : Entered Ed τ) (i : ℕ) : ∀ K, K + i ≤ N → i + 1 ≤ n →
    i + 1 ≤ (near η μ p (τ K) (τ (K + i))).card := by
  induction i with
  | zero =>
    intro K hK _
    exact Finset.card_pos.mpr (near_nonempty h hη0 hη1 (hτ.monotone (by omega)))
  | succ i ih =>
    intro K hK hn
    have h1 := ih (K + 1) (by omega) (by omega)
    have he : K + 1 + i = K + (i + 1) := by omega
    rw [he] at h1
    have hle : τ (K + 1) ≤ τ (K + (i + 1)) := hτ.monotone (by omega)
    by_cases hc : (near η μ p (τ (K + 1)) (τ (K + (i + 1)))).card < n
    · have := near_grow hη0 hη1 h hτ hE (by omega) hle hc
      omega
    · have := Finset.card_le_card (near_back (μ := μ) hη0 h (hτ.monotone (show K ≤ K + 1 by omega)) hle)
      omega

/-- Going forward `i` epochs loses at least `i` agents. -/
lemma near_desc (hη0 : 0 < η) (hη1 : η ≤ 1) (h : GapSide η μ Ed τ N p) (hτ : StrictMono τ)
    (hE : Entered Ed τ) {K e c : ℕ} (hcn : c < n)
    (hc : (near η μ p (τ K) e).card ≤ c) (i : ℕ) : K + i ≤ N → τ (K + i) ≤ e →
    (near η μ p (τ (K + i)) e).card + i ≤ c := by
  induction i with
  | zero => intro _ _; simpa using hc
  | succ i ih =>
    intro hN he
    have hle : τ (K + i) ≤ τ (K + (i + 1)) := hτ.monotone (by omega)
    have h1 := ih (by omega) (by omega)
    have h2 := Finset.card_le_card (near_back (μ := μ) hη0 h hle he)
    have := near_grow hη0 hη1 h hτ hE (K := K + i) hN he (by
      have e1 : K + i + 1 = K + (i + 1) := rfl
      rw [e1]; omega)
    have e1 : K + i + 1 = K + (i + 1) := rfl
    rw [e1] at this
    omega

end side

section two
variable {n m Δ r N : ℕ} {η μ : ℝ} {Ed : ℕ → Fin n → Fin n → Prop} {τ : ℕ → ℕ}
  {p q : ℕ → Fin n → ℝ}

lemma tau_add (hlen : ∀ K, K < N → τ (K + 1) ≤ τ K + Δ) (K : ℕ) :
    ∀ i, K + i ≤ N → τ (K + i) ≤ τ K + i * Δ := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hlen (K + i) (by omega)
    have : (i + 1) * Δ = i * Δ + Δ := by ring
    have e1 : K + (i + 1) = K + i + 1 := rfl
    rw [e1]; omega

lemma near_disj (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : GapSide η μ Ed τ N p)
    (hq : GapSide η μ Ed τ N q) (hpq : ∀ t k, p t k + q t k = 1) {T : ℕ} (hμ : 2 * μ < η ^ T)
    {t e e' : ℕ} (he : e ≤ t + T) (he' : e' ≤ t + T) :
    Disjoint (near η μ p t e) (near η μ q t e') := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  have h1' := mem_near.mp (near_mono_e hη0 hη1 hp he h1)
  have h2' := mem_near.mp (near_mono_e hη0 hη1 hq he' h2)
  have : t + T - t = T := by omega
  rw [this] at h1' h2'
  have : η ^ T * (p t k + q t k) ≤ 2 * μ := by linarith
  rw [hpq, mul_one] at this
  linarith

lemma card_add_le {A B : Finset (Fin n)} (h : Disjoint A B) : A.card + B.card ≤ n := by
  rw [← Finset.card_union_of_disjoint h]
  simpa using Finset.card_le_univ (A ∪ B)

/-- Step 1. -/
lemma step_one (hn : n = 2 * m + 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : GapSide η μ Ed τ N p)
    (hq : GapSide η μ Ed τ N q) (hpq : ∀ t k, p t k + q t k = 1)
    (hμ : 2 * μ < η ^ (m * Δ + r)) (hτ : StrictMono τ) (hE : Entered Ed τ)
    (hlen : ∀ K, K < N → τ (K + 1) ≤ τ K + Δ) {K t : ℕ} (hKN : K + m + 1 ≤ N)
    (ht1 : τ K ≤ t) (ht2 : t ≤ τ (K + 1)) (htm : t ≤ τ (K + m))
    (hQp : m + 1 ≤ (near η μ p t (τ (K + m))).card)
    (hQq : m + 1 ≤ (near η μ q t (τ (K + m))).card) (hle : τ (K + 1) ≤ t + (m * Δ + r)) :
    (near η μ p (τ (K + 1)) (t + (m * Δ + r))).card ≤ m := by
  have hKm : τ (K + m) ≤ τ K + m * Δ := tau_add hlen K m (by omega)
  have hsub1 : near η μ p t (τ (K + m)) ⊆ near η μ p t (t + (m * Δ + r)) :=
    near_mono_e hη0 hη1 hp (by omega)
  have hd := card_add_le (near_disj hη0 hη1 hp hq hpq hμ (t := t) (e := t + (m * Δ + r))
    (e' := τ (K + m)) le_rfl (by omega))
  have hCeq : near η μ p t (τ (K + m)) = near η μ p t (t + (m * Δ + r)) :=
    Finset.eq_of_subset_of_card_le hsub1 (by omega)
  by_contra hcon
  push Not at hcon
  have hsub2 : near η μ p (τ (K + 1)) (t + (m * Δ + r)) ⊆ near η μ p t (t + (m * Δ + r)) :=
    near_back hη0 hp ht2 hle
  have hDeq := Finset.eq_of_subset_of_card_le hsub2 (by omega)
  have hCc := congrArg Finset.card hCeq
  have hCpos : 0 < (near η μ p t (t + (m * Δ + r))).card := by omega
  obtain ⟨s, i, v, hs1, hs2, hi, hv, hed⟩ := hE K (near η μ p t (t + (m * Δ + r)))
    (Finset.card_pos.mp hCpos) (by omega)
  by_cases hst : t ≤ s
  · rw [← hDeq] at hi
    exact hv (near_back hη0 hp hst (by omega) (near_enter hη0 hp (by omega) hle hi hed))
  · push Not at hst
    rw [← hCeq] at hi hv
    have hv' : v ∈ near η μ p s (τ (K + m)) := near_enter hη0 hp (by omega) htm hi hed
    have h1 := Finset.card_le_card (Finset.insert_subset hv' (near_back hη0 hp hst.le htm))
    rw [Finset.card_insert_of_notMem hv] at h1
    have h2 := Finset.card_le_card (near_back (μ := μ) hη0 hq hst.le htm)
    have h3 := card_add_le (near_disj hη0 hη1 hp hq hpq hμ (t := s) (e := τ (K + m))
      (e' := τ (K + m)) (by omega) (by omega))
    omega

/-- Step 2, one side. `H0`: Step 1 at `t`; `H1`: Step 1 at the starts of the epochs. -/
lemma step_two (hm : 1 ≤ m) (hn : n = 2 * m + 2) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hp : GapSide η μ Ed τ N p) (hτ : StrictMono τ) (hE : Entered Ed τ)
    (hlen : ∀ K, K < N → τ (K + 1) ≤ τ K + Δ) {K e0 : ℕ} (hKN : K + 2 * m ≤ N)
    (h0a : τ (K + m) ≤ e0) (h0b : e0 ≤ τ (K + m + 1))
    (H0 : (near η μ p (τ (K + 1)) e0).card ≤ m)
    (H1 : ∀ i, i < m → (near η μ p (τ (K + i + 1)) (τ (K + i) + (m * Δ + r))).card ≤ m) :
    m + 1 ≤ (near η μ p e0 (τ (K + m + m))).card := by
  let e : ℕ → ℕ := fun i => if i = 0 then e0 else τ (K + m + i)
  have he_le : ∀ i, 1 ≤ i → e i = τ (K + m + i) := fun i hi => by simp [e]; omega
  have he_ge : ∀ i, e0 ≤ e i := fun i => by
    by_cases h : i = 0
    · simp [e, h]
    · rw [he_le i (by omega)]; exact h0b.trans (hτ.monotone (by omega))
  have he_mono : ∀ i, e i ≤ e (i + 1) := fun i => by
    by_cases h : i = 0
    · subst h; rw [he_le 1 le_rfl]; simpa [e] using h0b
    · rw [he_le i (by omega), he_le (i + 1) (by omega)]; exact hτ.monotone (by omega)
  -- upper bounds at the start of epoch `K + m`
  have hup : ∀ i, i < m → (near η μ p (τ (K + m)) (e i)).card ≤ i + 1 := by
    intro i hi
    by_cases h : i = 0
    · subst h
      have := near_desc hη0 hη1 hp hτ hE (c := m) (by omega) H0 (m - 1) (by omega)
        (by rw [show K + 1 + (m - 1) = K + m by omega]; exact h0a)
      rw [show K + 1 + (m - 1) = K + m by omega] at this
      simp only [e, ite_true]; omega
    · have hT : τ (K + m + i) ≤ τ (K + i) + (m * Δ + r) := by
        have := tau_add hlen (K + i) m (by omega)
        rw [show K + i + m = K + m + i by omega] at this; omega
      have h2 := near_desc hη0 hη1 hp hτ hE (c := m) (by omega) (H1 i hi) (m - 1 - i) (by omega)
        (by rw [show K + i + 1 + (m - 1 - i) = K + m by omega]
            exact (hτ.monotone (by omega)).trans hT)
      rw [show K + i + 1 + (m - 1 - i) = K + m by omega] at h2
      have h3 := Finset.card_le_card (near_mono_e (t := τ (K + m)) hη0 hη1 hp hT)
      rw [he_le i (by omega)]; omega
  have hmain : ∀ i, i ≤ m → i + 1 ≤ (near η μ p e0 (e i)).card := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Finset.card_pos.mpr (near_nonempty hp hη0 hη1 (h0b.trans (hτ.monotone (by omega))))
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      by_contra hcon
      push Not at hcon
      have hHeq := Finset.eq_of_subset_of_card_le
        (near_mono_e (t := e0) hη0 hη1 hp (he_mono i)) (by omega)
      have hle1 : τ (K + m + 1) ≤ e (i + 1) := by
        rw [he_le _ (by omega)]; exact hτ.monotone (by omega)
      have hsub := near_back (μ := μ) hη0 hp h0b hle1
      have hge := near_ge hη0 hη1 hp hτ hE i (K + m + 1) (by omega) (by omega)
      rw [show K + m + 1 + i = K + m + (i + 1) by omega, ← he_le (i + 1) (by omega)] at hge
      have hGeq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hHc := congrArg Finset.card hHeq
      have hHpos : 0 < (near η μ p e0 (e (i + 1))).card := by omega
      obtain ⟨s, a, v, hs1, hs2, ha, hv, hed⟩ := hE (K + m) (near η μ p e0 (e (i + 1)))
        (Finset.card_pos.mp hHpos) (by omega)
      by_cases hst : e0 ≤ s
      · rw [← hGeq] at ha
        exact hv (near_back hη0 hp hst (by omega) (near_enter hη0 hp (by omega) hle1 ha hed))
      · push Not at hst
        rw [← hHeq] at ha hv
        have hv' : v ∈ near η μ p (τ (K + m)) (e i) :=
          near_back hη0 hp hs1 (hst.le.trans (he_ge i))
            (near_enter hη0 hp (by omega) (he_ge i) ha hed)
        have h4 := Finset.card_le_card (Finset.insert_subset hv'
          (near_back hη0 hp h0a (he_ge i)))
        rw [Finset.card_insert_of_notMem hv] at h4
        have := hup i (by omega)
        omega
  have := hmain m le_rfl
  rwa [he_le m hm] at this

/-- The window lemma: both extremes cannot stay within `μ` of where they were. -/
theorem window_false (hm : 1 ≤ m) (hn : n = 2 * m + 2) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hp : GapSide η μ Ed τ N p) (hq : GapSide η μ Ed τ N q) (hpq : ∀ t k, p t k + q t k = 1)
    (hμ : 2 * μ < η ^ (m * Δ + r)) (hr : 1 ≤ r) (hτ : StrictMono τ) (hE : Entered Ed τ)
    (hlen : ∀ K, K < N → τ (K + 1) ≤ τ K + Δ) {J : ℕ} (hJ : Δ ≤ J * r)
    (hN : m * (J + 2) + 1 ≤ N) : False := by
  have hqp : ∀ t k, q t k + p t k = 1 := fun t k => by rw [add_comm]; exact hpq t k
  have hstart : ∀ K, K + m + 1 ≤ N →
      (near η μ p (τ (K + 1)) (τ K + (m * Δ + r))).card ≤ m ∧
      (near η μ q (τ (K + 1)) (τ K + (m * Δ + r))).card ≤ m := by
    intro K hK
    have hl := hlen K (by omega)
    have hmΔ : Δ ≤ m * Δ := Nat.le_mul_of_pos_left Δ hm
    have a := near_ge hη0 hη1 hp hτ hE m K (by omega) (by omega)
    have b := near_ge hη0 hη1 hq hτ hE m K (by omega) (by omega)
    have h1 : τ K ≤ τ (K + 1) := hτ.monotone (by omega)
    have h2 : τ K ≤ τ (K + m) := hτ.monotone (by omega)
    exact ⟨step_one hn hη0 hη1 hp hq hpq hμ hτ hE hlen hK le_rfl h1 h2 a b (by omega),
      step_one hn hη0 hη1 hq hp hqp hμ hτ hE hlen hK le_rfl h1 h2 b a (by omega)⟩
  have key : ∀ j, j ≤ J → ∃ t, τ (m * j) + j * r ≤ t ∧ t ≤ τ (m * j + 1) ∧ t ≤ τ (m * j + m) ∧
      m + 1 ≤ (near η μ p t (τ (m * j + m))).card ∧
      m + 1 ≤ (near η μ q t (τ (m * j + m))).card ∧ (1 ≤ j → t < τ (m * j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨τ 0, by simp, hτ.monotone (by omega), hτ.monotone (by omega),
        by simpa using near_ge hη0 hη1 hp hτ hE m 0 (by nlinarith) (by omega),
        by simpa using near_ge hη0 hη1 hq hτ hE m 0 (by nlinarith) (by omega), by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, h1, h2, h2m, h3, h4, -⟩ := ih (by omega)
      have hmj : m * (j + 1) + 2 * m ≤ N := by nlinarith
      have hmj1 : m * (j + 1) = m * j + m := by ring
      have hlt : τ (m * j) ≤ t := le_trans (Nat.le_add_right _ _) h1
      have hl := hlen (m * j) (by omega)
      have hmΔ : Δ ≤ m * Δ := Nat.le_mul_of_pos_left Δ hm
      have H0 := step_one hn hη0 hη1 hp hq hpq hμ hτ hE hlen (by omega) hlt h2 h2m h3 h4 (by omega)
      have H0' := step_one hn hη0 hη1 hq hp hqp hμ hτ hE hlen (by omega) hlt h2 h2m h4 h3 (by omega)
      have hend : t + (m * Δ + r) < τ (m * j + m + 1) := by
        by_contra hcon
        push Not at hcon
        have a := near_ge hη0 hη1 hp hτ hE m (m * j + 1) (by omega) (by omega)
        rw [show m * j + 1 + m = m * j + m + 1 by omega] at a
        have := Finset.card_le_card (near_mono_e (t := τ (m * j + 1)) hη0 hη1 hp hcon)
        omega
      have hta := tau_add hlen (m * j) m (by omega)
      have hrr : (j + 1) * r = j * r + r := by ring
      refine ⟨t + (m * Δ + r), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmj1]; omega
      · rw [hmj1]; exact hend.le
      · rw [hmj1]; exact hend.le.trans (hτ.monotone (by omega))
      · rw [hmj1]
        exact step_two hm hn hη0 hη1 hp hτ hE hlen (by omega) (by omega) hend.le H0
          (fun i hi => (hstart (m * j + i) (by omega)).1)
      · rw [hmj1]
        exact step_two hm hn hη0 hη1 hq hτ hE hlen (by omega) (by omega) hend.le H0'
          (fun i hi => (hstart (m * j + i) (by omega)).2)
      · intro _; rw [hmj1]; exact hend
  obtain ⟨t, h1, h2, -, -, -, h3⟩ := key J le_rfl
  have hl := hlen (m * J) (by nlinarith)
  by_cases hJ0 : 1 ≤ J
  · have := h3 hJ0; omega
  · have hJ0' : J = 0 := by omega
    subst hJ0'
    have h5 : τ (m * 0) < τ (m * 0 + 1) := hτ (by omega)
    omega

end two

/-! ## Consensus for even `n = 2m + 2` below `1/(mλ)` -/

lemma gap_step {n : ℕ} {M : Fin n → Fin n → ℝ} (hM : RowStochastic M) {z : Fin n → ℝ}
    {η U : ℝ} (hU : ∀ j, z j ≤ U) {i k : Fin n} (hk : η ≤ M i k) :
    η * (U - z k) ≤ U - matVec M z i := by
  have h1 : U - matVec M z i = ∑ j, M i j * (U - z j) := by
    simp only [matVec, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 i, one_mul]
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hU k))) ?_
  exact Finset.single_le_sum (f := fun j => M i j * (U - z j))
    (fun j _ => mul_nonneg (hM.1 i j) (sub_nonneg.mpr (hU j))) (Finset.mem_univ k)

lemma gap_step' {n : ℕ} {M : Fin n → Fin n → ℝ} (hM : RowStochastic M) {z : Fin n → ℝ}
    {η V : ℝ} (hV : ∀ j, V ≤ z j) {i k : Fin n} (hk : η ≤ M i k) :
    η * (z k - V) ≤ matVec M z i - V := by
  have h1 : matVec M z i - V = ∑ j, M i j * (z j - V) := by
    simp only [matVec, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 i, one_mul]
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hV k))) ?_
  exact Finset.single_le_sum (f := fun j => M i j * (z j - V))
    (fun j _ => mul_nonneg (hM.1 i j) (sub_nonneg.mpr (hV j))) (Finset.mem_univ k)

/-- Proposition: over `N ≥ m(J+2)+1` epochs of length at most `Δ` the range shrinks. -/
theorem window_contraction {n m Δ r J N : ℕ} (hn0 : 0 < n) (hm : 1 ≤ m) (hn : n = 2 * m + 2)
    {η : ℝ} {τ : ℕ → ℕ} {W : ℕ → Fin n → Fin n → ℝ} (hA : Assumption1 η τ W) (hr : 1 ≤ r)
    (hJ : Δ ≤ J * r) (hN : m * (J + 2) + 1 ≤ N) (K0 : ℕ)
    (hlen : ∀ K, K < N → τ (K0 + K + 1) ≤ τ (K0 + K) + Δ) (y : Fin n → ℝ) :
    profDiam hn0 (evolve W (τ K0) y (τ (K0 + N) - τ K0)) ≤
      Real.exp (-(η ^ (m * Δ + r) / 4)) * profDiam hn0 y := by
  obtain ⟨hη0, hη2, hW, hdiag, hmin, -, hτ, hSC⟩ := hA
  let z : ℕ → Fin n → ℝ := evolve W (τ K0) y
  have hz : ∀ t, z (t + 1) = matVec (W (τ K0 + t)) (z t) := fun t => rfl
  have hmin_mono : Monotone (fun k => profMin hn0 (z k)) :=
    monotone_nat_of_le_succ fun k => profMin_matVec_ge hn0 (hW (τ K0 + k)) (z k)
  have hmax_anti : Antitone (fun k => profMax hn0 (z k)) :=
    antitone_nat_of_succ_le fun k => profMax_matVec_le hn0 (hW (τ K0 + k)) (z k)
  have hU : ∀ t j, z t j ≤ profMax hn0 y := fun t j =>
    (le_profMax hn0 (z t) j).trans (hmax_anti (Nat.zero_le t))
  have hV : ∀ t j, profMin hn0 y ≤ z t j := fun t j =>
    le_trans (hmin_mono (Nat.zero_le t)) (profMin_le hn0 (z t) j)
  set e := τ (K0 + N) - τ K0 with he
  by_contra hcon
  push Not at hcon
  have hD0 := profDiam_nonneg hn0 y
  have hDle : profDiam hn0 (z e) ≤ profDiam hn0 y :=
    sub_le_sub (hmax_anti (Nat.zero_le e)) (hmin_mono (Nat.zero_le e))
  have hDpos : 0 < profDiam hn0 y := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hcon
      rw [← h] at hDle
      exact absurd hcon (not_lt.mpr hDle)
  set μ := η ^ (m * Δ + r) / 4 with hμ
  have hTpos : 0 < η ^ (m * Δ + r) := pow_pos hη0 _
  have hend : (1 - μ) * profDiam hn0 y < profDiam hn0 (z e) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hD0) hcon
    linarith [Real.add_one_le_exp (-μ)]
  have hDdef : profDiam hn0 y = profMax hn0 y - profMin hn0 y := rfl
  have hDe : profDiam hn0 (z e) = profMax hn0 (z e) - profMin hn0 (z e) := rfl
  have hmaxe : profMax hn0 (z e) ≤ profMax hn0 y := hmax_anti (Nat.zero_le e)
  have hmine : profMin hn0 y ≤ profMin hn0 (z e) := hmin_mono (Nat.zero_le e)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  let τ' : ℕ → ℕ := fun K => τ (K0 + K) - τ K0
  let Ed : ℕ → Fin n → Fin n → Prop := fun s i k => 0 < W (τ K0 + s) i k
  have hge : ∀ K, τ K0 ≤ τ (K0 + K) := fun K => hτ.monotone (by omega)
  have hp : GapSide η μ Ed τ' N (fun t k => (profMax hn0 y - z t k) / profDiam hn0 y) := by
    refine ⟨fun t k => div_nonneg (sub_nonneg.mpr (hU t k)) hD0, fun s i => ?_, fun s i k h => ?_,
      fun t ht => ?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (gap_step (hW _) (hU s) (hdiag _ i)) hD0
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (gap_step (hW _) (hU s) (hmin _ i k h)) hD0
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (z t)
      have hi' : profMax hn0 (z t) = z t i := hi
      have h1 : profMax hn0 (z e) ≤ profMax hn0 (z t) := hmax_anti ht
      refine ⟨i, (div_le_iff₀ hDpos).mpr ?_⟩
      rw [← hi']; nlinarith
  have hq : GapSide η μ Ed τ' N (fun t k => (z t k - profMin hn0 y) / profDiam hn0 y) := by
    refine ⟨fun t k => div_nonneg (sub_nonneg.mpr (hV t k)) hD0, fun s i => ?_, fun s i k h => ?_,
      fun t ht => ?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (gap_step' (hW _) (hV s) (hdiag _ i)) hD0
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (gap_step' (hW _) (hV s) (hmin _ i k h)) hD0
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (z t)
      have hi' : profMin hn0 (z t) = z t i := hi
      have h1 : profMin hn0 (z t) ≤ profMin hn0 (z e) := hmin_mono ht
      refine ⟨i, (div_le_iff₀ hDpos).mpr ?_⟩
      rw [← hi']; nlinarith
  refine window_false (m := m) (Δ := Δ) (r := r) (J := J) hm hn hη0 (by linarith) hp hq
    (fun t k => ?_) (by rw [hμ]; linarith) hr ?_ ?_ ?_ hJ hN
  · rw [← add_div, div_eq_one_iff_eq hDpos.ne']; rw [hDdef]; ring
  · intro a b hab
    have := hτ (show K0 + a < K0 + b by omega)
    have := hge a
    simp only [τ']; omega
  · intro K S hS hSn
    obtain ⟨t, u, v, h1, h2, hu, hv, hpos⟩ := exists_crossing_edge (hSC (K0 + K)) hS hSn
    have := hge K
    refine ⟨t - τ K0, u, v, by simp only [τ']; omega, ?_, hu, hv, ?_⟩
    · have : τ (K0 + K + 1) = τ (K0 + (K + 1)) := rfl
      simp only [τ']; omega
    · simp only [Ed]; rwa [show τ K0 + (t - τ K0) = t by omega]
  · intro K hK
    have h1 := hlen K hK
    have h2 := hge K
    have : τ (K0 + K + 1) = τ (K0 + (K + 1)) := rfl
    simp only [τ']; omega

/-- Consensus for even `n = 2m + 2` and every `c < 1/(mλ)`. -/
theorem consensus_even {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m + 2) {η : ℝ} {τ : ℕ → ℕ}
    {W : ℕ → Fin n → Fin n → ℝ} (hA : Assumption1 η τ W)
    {c β : ℝ} (hc0 : 0 ≤ c) (hc : (m : ℝ) * c * (-Real.log η) < 1)
    (hΔ : ∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ c * Real.log k + β) :
    AchievesConsensus W := by
  have hn0 : 0 < n := by omega
  have hmon := hA.2.2.2.2.2.2.1
  set lam := -Real.log η with hlamdef
  have hlam : 0 ≤ lam := by
    have := Real.log_nonpos hA.1.le (by linarith [hA.2.1]); linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (c * lam / (1 - m * c * lam))
  have hgap : 0 < 1 - m * c * lam := by linarith
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (div_nonneg (mul_nonneg hc0 hlam) hgap.le) hJ
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ0
  have ha : (m + 1 / (J : ℝ)) * c * lam ≤ 1 := by
    have h1 := (div_lt_iff₀ hgap).mp hJ
    have h2 : (m + 1 / (J : ℝ)) * c * lam = m * c * lam + c * lam / J := by ring
    have h3 : c * lam / J ≤ 1 - m * c * lam := by
      rw [div_le_iff₀ hJ0]; linarith
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = m * (J + 2) + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  intro t0 x0
  have ht0_le : ∀ b, t0 ≤ τ (N * (b + t0)) := fun b =>
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hN1)) (hmon.le_apply)
  set B := ((m + 1 / (J : ℝ)) * (|β| + 1) + 1) * lam with hB
  refine consensus_of_blocks hn0 hA.2.2.1 t0 x0 (fun b => τ (N * (b + t0)) - t0) t0
    (C := Real.exp (-B) * (1 / N) / 4) (by positivity) fun b => ?_
  have hidx : N * (b + 1 + t0) = N * (b + t0) + N := by ring
  simp only [hidx]
  have hsplit : τ (N * (b + t0) + N) - t0 =
      (τ (N * (b + t0)) - t0) + (τ (N * (b + t0) + N) - τ (N * (b + t0))) := by
    have h1 := ht0_le b
    have h2 := hmon.monotone (Nat.le_add_right (N * (b + t0)) N)
    omega
  rw [hsplit, evolve_add, show t0 + (τ (N * (b + t0)) - t0) = τ (N * (b + t0)) by
    have := ht0_le b; omega]
  set yy : ℝ := N * (((b + t0 : ℕ) : ℝ) + 1) with hyy
  have hy : (1 : ℝ) ≤ yy := by
    have : (0 : ℝ) ≤ ((b + t0 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hXnn : 0 ≤ c * Real.log yy + |β| :=
    add_nonneg (mul_nonneg hc0 (Real.log_nonneg hy)) (abs_nonneg _)
  set Δ := ⌈c * Real.log yy + |β|⌉₊ with hΔdef
  have hΔle : (Δ : ℝ) ≤ c * Real.log yy + |β| + 1 := (Nat.ceil_lt_add_one hXnn).le
  have hlen : ∀ K, K < N → τ (N * (b + t0) + K + 1) ≤ τ (N * (b + t0) + K) + Δ := by
    intro K hK
    have h1 := hΔ (N * (b + t0) + K + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 : Real.log ((N * (b + t0) + K + 1 : ℕ) : ℝ) ≤ Real.log yy := by
      apply Real.log_le_log (by positivity)
      have : N * (b + t0) + K + 1 ≤ N * (b + t0 + 1) := by
        rw [Nat.mul_succ]; omega
      have h3 : ((N * (b + t0) + K + 1 : ℕ) : ℝ) ≤ ((N * (b + t0 + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      refine h3.trans (le_of_eq ?_)
      rw [hyy]; push_cast; ring
    have h4 := mul_le_mul_of_nonneg_left h2 hc0
    have h5 : (τ (N * (b + t0) + K + 1) : ℝ) ≤ τ (N * (b + t0) + K) + Δ := by
      have := Nat.le_ceil (c * Real.log yy + |β|)
      have := le_abs_self β
      linarith
    exact_mod_cast h5
  have hJr : Δ ≤ J * (Δ / J + 1) := by
    have := Nat.lt_mul_div_succ Δ (show 0 < J by omega)
    exact this.le
  have hcontr := window_contraction hn0 hm hn hA (r := Δ / J + 1) (Nat.le_add_left _ _) hJr hN.ge
    (N * (b + t0)) hlen (evolve W t0 x0 (τ (N * (b + t0)) - t0))
  refine hcontr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (profDiam_nonneg hn0 _))
  have hT : ((m * Δ + (Δ / J + 1) : ℕ) : ℝ) * lam ≤
      ((m + 1 / (J : ℝ)) * c * lam) * Real.log yy + B := by
    have h1 : ((Δ / J : ℕ) : ℝ) ≤ Δ / J := Nat.cast_div_le
    have h2 : ((m * Δ + (Δ / J + 1) : ℕ) : ℝ) ≤ (m + 1 / (J : ℝ)) * Δ + 1 := by
      push_cast
      have : (m + 1 / (J : ℝ)) * Δ = m * Δ + Δ / J := by ring
      linarith
    have h3 : (0 : ℝ) ≤ m + 1 / (J : ℝ) := by positivity
    have h4 := mul_le_mul_of_nonneg_left hΔle h3
    have h5 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add_left h4 1)) hlam
    refine h5.trans (le_of_eq ?_)
    rw [hB]; ring
  have := pow_ge_harmonic hA.1 (B := B) ha hy hT
  have e1 : Real.exp (-B) * (1 / N) / 4 * (1 / (b + t0 + 1 : ℝ)) = Real.exp (-B) * (1 / yy) / 4 := by
    rw [hyy]; push_cast; field_simp
  rw [e1]
  exact div_le_div_of_nonneg_right this (by norm_num)

/-! one side of the failure network: `y 0` is the relay, `y D` the anchor -/

lemma mix_ge {c a b w u v : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hu : c - a ≤ u) (hv : c - b ≤ v) :
    c - ((1 - w) * a + w * b) ≤ (1 - w) * u + w * v := by
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hv h0]

lemma mix_ge' {c a w u v : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hu : c - a ≤ u) (hv : c - a ≤ v) :
    c - a ≤ (1 - w) * u + w * v := by
  have := mix_ge h0 h1 hu hv; linarith

/-- State of one side at the start of an epoch. -/
def SideOK (η : ℝ) (D l : ℕ) (nr : Prop) (c : ℝ) (y : ℕ → ℝ) : Prop :=
  c ≤ y D ∧ (∀ d, 1 ≤ d → d < D → c - η ^ (d * l) ≤ y d) ∧ (nr → c - η ^ l ≤ y 0)

/-- One epoch on one side: first step, `L` healing steps, last step. -/
lemma side_epoch {η : ℝ} (h0 : 0 < η) (h2 : η ≤ 1 / 2) {D l l' L : ℕ} (hD : 1 ≤ D)
    (hl' : l' ≤ l + 1) (hL : l + D ≤ L) {nr : Prop} {c : ℝ} (hc : c ≤ 1) {y : ℕ → ℕ → ℝ}
    (hst : SideOK η D l nr c (y 0)) (hnn : 0 ≤ y 1 0)
    (A1 : ∀ d, 1 ≤ d → d ≤ D → ¬ (nr ∧ d = 1) → y 1 d = (1 - η) * y 0 d + η * y 0 D)
    (A2 : nr → y 1 1 = (1 - η) * y 0 1 + η * y 0 0)
    (B1 : ∀ u, 1 ≤ u → u ≤ L → ∀ d, 1 ≤ d → d < D → y (u + 1) d = η * y u d + (1 - η) * y u D)
    (B2 : ∀ u, 1 ≤ u → u ≤ L → y (u + 1) D = y u D)
    (B3 : ¬ nr → ∀ u, 1 ≤ u → u ≤ L → y (u + 1) 0 = η * y u 0 + (1 - η) * y u D)
    (C1 : ∀ d, 1 ≤ d → d ≤ D → ¬ (nr ∧ d = 1) →
      y (L + 2) d = (1 - η) * y (L + 1) d + η * y (L + 1) (d - 1))
    (C2 : nr → y (L + 2) 1 = y (L + 1) 1)
    (C3 : y (L + 2) 0 = y (L + 1) 0) :
    SideOK η D l' (¬ nr) (c - η ^ (D * l)) (y (L + 2)) := by
  obtain ⟨hyD, hyd, hy0⟩ := hst
  have h1 : η ≤ 1 := by linarith
  have hη0 := h0.le
  have hpow : ∀ {a b : ℕ}, a ≤ b → η ^ b ≤ η ^ a := fun h => pow_le_pow_of_le_one hη0 h1 h
  have hpos : ∀ a : ℕ, 0 < η ^ a := fun a => pow_pos h0 a
  set c1 := c - η * η ^ (D * l) with hc1
  have hlp : 0 < η * η ^ (D * l) := mul_pos h0 (hpos _)
  -- after the first step
  have a1 : c1 ≤ y 1 D := by
    by_cases h : nr ∧ D = 1
    · obtain ⟨hn, hD1⟩ := h
      subst hD1
      rw [A2 hn]
      have := mix_ge (a := 0) hη0 h1 (by simpa using hyD) (hy0 hn)
      simp only [one_mul] at hc1 ⊢
      linarith
    · rw [A1 D hD le_rfl h]; nlinarith
  have a2 : ∀ d, 1 ≤ d → d < D → c1 - η ^ (d * l) ≤ y 1 d := by
    intro d hd1 hd2
    have key : c - η ^ (d * l) ≤ y 1 d := by
      by_cases h : nr ∧ d = 1
      · obtain ⟨hn, hd⟩ := h
        subst hd
        rw [A2 hn]
        exact mix_ge' hη0 h1 (hyd 1 le_rfl hd2) (by simpa using hy0 hn)
      · rw [A1 d hd1 hd2.le h]
        exact mix_ge' hη0 h1 (hyd d hd1 hd2) (by linarith [hpos (d * l)])
    linarith
  -- healing
  have b : ∀ u, u ≤ L → c1 ≤ y (u + 1) D ∧
      (∀ d, 1 ≤ d → d < D → c1 - η ^ (u + d * l) ≤ y (u + 1) d) ∧
      (¬ nr → c1 - η ^ u ≤ y (u + 1) 0) := by
    intro u
    induction u with
    | zero =>
      intro _
      exact ⟨a1, by simpa using a2, fun _ => by simp only [pow_zero, zero_add]; linarith⟩
    | succ u ih =>
      intro hu
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      refine ⟨by rw [B2 (u + 1) (by omega) hu]; exact i1, fun d hd1 hd2 => ?_, fun hn => ?_⟩
      · rw [B1 (u + 1) (by omega) hu d hd1 hd2]
        have : η ^ (u + 1 + d * l) = η * η ^ (u + d * l) := by
          rw [show u + 1 + d * l = (u + d * l) + 1 by ring, pow_succ]; ring
        rw [this]; nlinarith [i2 d hd1 hd2]
      · rw [B3 hn (u + 1) (by omega) hu]
        have : η ^ (u + 1) = η * η ^ u := by rw [pow_succ]; ring
        rw [this]; nlinarith [i3 hn]
  obtain ⟨b1, b2, b3⟩ := b L le_rfl
  have hLl : ∀ d, 1 ≤ d → d ≤ D → d * l' ≤ L + (d - 1) * l := by
    intro d hd1 hd2
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have : (e + 1) * l' ≤ (e + 1) * (l + 1) := Nat.mul_le_mul_left _ hl'
    have e2 : (e + 1) * (l + 1) = e * l + l + e + 1 := by ring
    simp only [Nat.add_sub_cancel]; omega
  -- gap of the one that is heard in the last step
  have hh : ∀ d, 1 ≤ d → d ≤ D → ¬ (nr ∧ d = 1) →
      c1 - η ^ (L + (d - 1) * l) ≤ y (L + 1) (d - 1) := by
    intro d hd1 hd2 hn
    by_cases h : d = 1
    · subst h; simpa using b3 (fun h => hn ⟨h, rfl⟩)
    · exact b2 (d - 1) (by omega) (by omega)
  have hle : c - η ^ (D * l) ≤ c1 := by nlinarith [hpos (D * l)]
  refine ⟨?_, fun d hd1 hd2 => ?_, fun hn => ?_⟩
  · by_cases h : nr ∧ D = 1
    · obtain ⟨hn, hD1⟩ := h
      subst hD1; rw [C2 hn]; linarith
    · rw [C1 D hD le_rfl h]
      have m1 := mix_ge (a := 0) hη0 h1 (by simpa using b1) (hh D hD le_rfl h)
      have m2 : η ^ (L + (D - 1) * l) ≤ η ^ (D * l) := by
        apply hpow
        obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
        have : (e + 1) * l = e * l + l := by ring
        simp only [Nat.add_sub_cancel]; omega
      have m3 := mul_le_mul_of_nonneg_left m2 hη0
      have m4 : 2 * (η * η ^ (D * l)) ≤ η ^ (D * l) := by nlinarith [hpos (D * l)]
      linarith
  · have hbase : c1 - η ^ (d * l') ≤ y (L + 2) d := by
      by_cases h : nr ∧ d = 1
      · obtain ⟨hn, hd⟩ := h
        subst hd; rw [C2 hn]
        have := hpow (show 1 * l' ≤ L + 1 * l by omega)
        linarith [b2 1 le_rfl hd2]
      · rw [C1 d hd1 hd2.le h]
        have g1 := hpow (hLl d hd1 hd2.le)
        have g2 := hpow (show d * l' ≤ L + d * l from (hLl d hd1 hd2.le).trans (by
          have : (d - 1) * l ≤ d * l := Nat.mul_le_mul_right _ (by omega)
          omega))
        exact mix_ge' hη0 h1 (by linarith [b2 d hd1 hd2]) (by linarith [hh d hd1 hd2.le h])
    linarith
  · rw [C3]
    have := hpow (show l' ≤ L by omega)
    linarith [b3 hn]

/-! ## The failure network

Agents `0, ..., p-1` start near 1 (anchor `0`), agent `p` is the relay, agents `p+1, ..., n-1` start
near 0 (anchor `n-1`). In epoch `k` the relay goes from the side of `0` to the side of `n-1` if `k` is
even and back if `k` is odd. An epoch has a first step, `L` healing steps and a last step. -/

section network
open Classical

/-- Whom agent `i` hears in step `u` of an epoch; `e`: the relay starts on the side of `0`. -/
def hears (n p : ℕ) (e : Prop) (L u i : ℕ) : ℕ :=
  if u = 0 then
    if i = p then (if e then 0 else n - 1)
    else if (e ∧ i + 1 = p) ∨ (¬ e ∧ i = p + 1) then p
    else if i < p then 0 else n - 1
  else if u ≤ L then
    if i = p then (if e then n - 1 else 0) else if i < p then 0 else n - 1
  else
    if i = p then p
    else if (e ∧ i + 1 = p) ∨ (¬ e ∧ i = p + 1) then i
    else if i < p then i + 1 else i - 1

/-- The weight on the agent heard: `η` in the first and last step, `1 - η` in between. -/
def wt (η : ℝ) (L u : ℕ) : ℝ := if u = 0 then η else if u ≤ L then 1 - η else η

/-- Agent `i` puts weight `w` on agent `f i` and the rest on itself. -/
def hearMat (n : ℕ) (f : ℕ → ℕ) (w : ℝ) (i j : Fin n) : ℝ :=
  (if j = i then 1 - w else 0) + (if j.val = f i.val then w else 0)

lemma hears_lt {n p : ℕ} (hp : p + 2 ≤ n) (e : Prop) (L u i : ℕ) (hi : i < n) :
    hears n p e L u i < n := by
  unfold hears; split_ifs <;> omega


section
variable {n p : ℕ} {e : Prop} {L d u i : ℕ}

local macro "hh" : tactic => `(tactic|
  (rcases Classical.propComplete e with he | he <;> subst he <;>
    simp only [hears, true_and, false_and, not_true_eq_false, not_false_eq_true, or_false, false_or,
      IsEmpty.forall_iff, forall_const] at * <;>
    (try split_ifs) <;> (first | omega | tauto)))

lemma hearsE1a (hi : i < p) (hc : e ∧ i + 1 = p) : hears n p e L 0 i = i + 1 := by hh
lemma hearsE1b (hi : i < p) (hc : ¬ (e ∧ i + 1 = p)) : hears n p e L (L + 1) i = i + 1 := by hh
lemma hearsE2a (hi : p ≤ i) (hc : ¬ e ∧ i + 1 = p + 1) : hears n p e L 0 (i + 1) = i := by hh
lemma hearsE2b (hi : p ≤ i) (hc : ¬ (¬ e ∧ i + 1 = p + 1)) :
    hears n p e L (L + 1) (i + 1) = i := by hh
lemma hearsAL (h1 : 1 ≤ d) (h2 : d ≤ p) (hc : ¬ (e ∧ d = 1)) :
    hears n p e L 0 (p - d) = p - p := by hh
lemma hearsAL' (h1 : 1 ≤ p) (hc : e) : hears n p e L 0 (p - 1) = p - 0 := by hh
lemma hearsBL (hu : 1 ≤ u) (hL : u ≤ L) (h1 : 1 ≤ d) (h2 : d ≤ p) :
    hears n p e L u (p - d) = p - p := by hh
lemma hearsBL' (hu : 1 ≤ u) (hL : u ≤ L) (hc : ¬ e) : hears n p e L u (p - 0) = p - p := by hh
lemma hearsCL (h1 : 1 ≤ d) (h2 : d ≤ p) (hc : ¬ (e ∧ d = 1)) :
    hears n p e L (L + 1) (p - d) = p - (d - 1) := by hh
lemma hearsCL' (h1 : 1 ≤ p) (hc : e) : hears n p e L (L + 1) (p - 1) = p - 1 := by hh
lemma hearsCr : hears n p e L (L + 1) p = p := by hh
lemma hearsAR (h1 : 1 ≤ d) (h2 : d ≤ n - 1 - p) (hc : ¬ (¬ e ∧ d = 1)) :
    hears n p e L 0 (p + d) = p + (n - 1 - p) := by hh
lemma hearsAR' (hc : ¬ e) : hears n p e L 0 (p + 1) = p + 0 := by hh
lemma hearsBR (hu : 1 ≤ u) (hL : u ≤ L) (h1 : 1 ≤ d) (h2 : d ≤ n - 1 - p) :
    hears n p e L u (p + d) = p + (n - 1 - p) := by hh
lemma hearsBR' (hu : 1 ≤ u) (hL : u ≤ L) (hp : p + 2 ≤ n) (hc : e) :
    hears n p e L u (p + 0) = p + (n - 1 - p) := by hh
lemma hearsCR (h1 : 1 ≤ d) (h2 : d ≤ n - 1 - p) (hc : ¬ (¬ e ∧ d = 1)) :
    hears n p e L (L + 1) (p + d) = p + (d - 1) := by hh
lemma hearsCR' (hc : ¬ e) : hears n p e L (L + 1) (p + 1) = p + 1 := by hh
end

lemma wt_bounds {η : ℝ} (h2 : η ≤ 1 / 2) (L u : ℕ) : η ≤ wt η L u ∧ wt η L u ≤ 1 - η := by
  unfold wt; split_ifs <;> constructor <;> linarith

lemma hearMat_vec {n : ℕ} {f : ℕ → ℕ} (w : ℝ) (x : Fin n → ℝ) (i : Fin n) (hf : f i.val < n) :
    matVec (hearMat n f w) x i = (1 - w) * x i + w * x ⟨f i.val, hf⟩ := by
  simp only [matVec, hearMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · simp
  · rw [Finset.sum_eq_single (⟨f i.val, hf⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right]; exact fun h => hj (Fin.ext h)
    · simp

lemma hearMat_row {n : ℕ} {f : ℕ → ℕ} {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hf : ∀ i, i < n → f i < n) : RowStochastic (hearMat n f w) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold hearMat; split_ifs <;> linarith
  · have := hearMat_vec w (fun _ => (1 : ℝ)) i (hf i i.isLt)
    simp only [matVec, mul_one] at this
    rw [this]; ring

lemma hearMat_diag {n : ℕ} {f : ℕ → ℕ} {η w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 - η) (i : Fin n) :
    η ≤ hearMat n f w i i := by
  unfold hearMat; rw [ite_eq_left (rfl : i = i)]; split_ifs <;> linarith

lemma hearMat_min {n : ℕ} {f : ℕ → ℕ} {η w : ℝ} (hw : η ≤ w) (h1 : w ≤ 1 - η) (h0 : 0 < η)
    (i j : Fin n) (h : 0 < hearMat n f w i j) : η ≤ hearMat n f w i j := by
  unfold hearMat at h ⊢; split_ifs at h ⊢ <;> linarith

variable (n p : ℕ) (η : ℝ) (l : ℕ → ℕ)

/-- Epoch boundaries: epoch `k` has `l k + n + 2` steps. -/
def tauN : ℕ → ℕ
  | 0 => 0
  | k + 1 => tauN k + (l k + n + 2)

lemma tauN_strict : StrictMono (tauN n l) := strictMono_nat_of_lt_succ fun k => by
  simp only [tauN]; omega

lemma tauN_ex (t : ℕ) : ∃ k, t < tauN n l (k + 1) :=
  ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ((tauN_strict n l).le_apply)⟩

/-- The epoch of step `t`. -/
def ep (t : ℕ) : ℕ := Nat.find (tauN_ex n l t)

lemma ep_eq {k u : ℕ} (hu : u < l k + n + 2) : ep n l (tauN n l k + u) = k := by
  rw [ep, Nat.find_eq_iff]
  refine ⟨by simp only [tauN]; omega, fun j hj => ?_⟩
  have := (tauN_strict n l).monotone (show j + 1 ≤ k by omega)
  omega

/-- The failure network. -/
def netW (t : ℕ) : Fin n → Fin n → ℝ :=
  let k := ep n l t
  hearMat n (hears n p (Even k) (l k + n) (t - tauN n l k)) (wt η (l k + n) (t - tauN n l k))

lemma netW_eq {k u : ℕ} (hu : u < l k + n + 2) :
    netW n p η l (tauN n l k + u) =
      hearMat n (hears n p (Even k) (l k + n) u) (wt η (l k + n) u) := by
  simp only [netW, ep_eq n l hu, Nat.add_sub_cancel_left]

variable {n p η l}

lemma net_edge (h0 : 0 < η) (h2 : η ≤ 1 / 2) {k u : ℕ} (hu : u < l k + n + 2) {i j : Fin n}
    (h : hears n p (Even k) (l k + n) u i.val = j.val) :
    ActiveEdge (netW n p η l) (tauN n l k) (tauN n l (k + 1)) j i := by
  refine ⟨tauN n l k + u, by omega, by simp only [tauN]; omega, ?_⟩
  rw [netW_eq n p η l hu]
  have := wt_bounds h2 (l k + n) u
  unfold hearMat
  rw [ite_eq_left h.symm]
  split_ifs <;> linarith

lemma net_conn (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n) (k : ℕ) :
    StrongEpochConn (netW n p η l) (tauN n l k) (tauN n l (k + 1)) := by
  let R := ActiveEdge (netW n p η l) (tauN n l k) (tauN n l (k + 1))
  have E1 : ∀ i j : Fin n, i.val < p → j.val = i.val + 1 → R j i := by
    intro i j hi hj
    by_cases hc : Even k ∧ i.val + 1 = p
    · exact net_edge h0 h2 (u := 0) (by omega) ((hearsE1a hi hc).trans hj.symm)
    · exact net_edge h0 h2 (u := l k + n + 1) (by omega) ((hearsE1b hi hc).trans hj.symm)
  have E2 : ∀ i j : Fin n, p ≤ j.val → i.val = j.val + 1 → R j i := by
    intro i j hj hi
    by_cases hc : ¬ Even k ∧ j.val + 1 = p + 1
    · exact net_edge h0 h2 (u := 0) (by omega) (by rw [hi]; exact hearsE2a hj hc)
    · exact net_edge h0 h2 (u := l k + n + 1) (by omega) (by rw [hi]; exact hearsE2b hj hc)
  have E3 : ∀ i j : Fin n, i.val = p → j.val = 0 → R j i := by
    intro i j hi hj
    by_cases hc : Even k
    · refine net_edge h0 h2 (u := 0) (by omega) ?_
      simp [hears, hi, hj, hc]
    · refine net_edge h0 h2 (u := 1) (by omega) ?_
      have : 1 ≤ l k + n := by omega
      simp [hears, hi, hj, hc, this]
  have E4 : ∀ i j : Fin n, i.val = p → j.val = n - 1 → R j i := by
    intro i j hi hj
    by_cases hc : Even k
    · refine net_edge h0 h2 (u := 1) (by omega) ?_
      have : 1 ≤ l k + n := by omega
      simp [hears, hi, hj, hc, this]
    · refine net_edge h0 h2 (u := 0) (by omega) ?_
      simp [hears, hi, hj, hc]
  have down : ∀ d : ℕ, ∀ a b : Fin n, a.val = b.val + d → a.val ≤ p → Relation.ReflTransGen R a b := by
    intro d
    induction d with
    | zero => intro a b h _; rw [Fin.ext (show a.val = b.val by omega)]
    | succ d ih =>
      intro a b h ha
      exact Relation.ReflTransGen.head (E1 ⟨a.val - 1, by omega⟩ a (by simp only; omega) (by simp only; omega))
        (ih _ b (by simp only; omega) (by simp only; omega))
  have up : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d → p ≤ a.val → Relation.ReflTransGen R a b := by
    intro d
    induction d with
    | zero => intro a b h _; rw [Fin.ext (show a.val = b.val by omega)]
    | succ d ih =>
      intro a b h ha
      have hb := b.isLt
      exact Relation.ReflTransGen.head (E2 ⟨a.val + 1, by omega⟩ a ha rfl)
        (ih _ b (by simp only; omega) (by simp only; omega))
  intro i j
  let r : Fin n := ⟨p, by omega⟩
  have hi := i.isLt
  have hj := j.isLt
  have hto : Relation.ReflTransGen R j r := by
    rcases Nat.lt_or_ge j.val p with h | h
    · exact (down j.val j ⟨0, by omega⟩ (by simp) h.le).tail (E3 r _ rfl rfl)
    · exact (up (n - 1 - j.val) j ⟨n - 1, by omega⟩ (by simp only; omega) h).tail (E4 r _ rfl rfl)
  have hfrom : Relation.ReflTransGen R r i := by
    rcases Nat.lt_or_ge i.val p with h | h
    · exact down (p - i.val) r i (by simp only [r]; omega) le_rfl
    · exact up (i.val - p) r i (by simp only [r]; omega) le_rfl
  exact hto.trans hfrom

lemma net_assumption (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n) :
    Assumption1 η (tauN n l) (netW n p η l) := by
  refine ⟨h0, h2, fun t => ?_, fun t i => ?_, fun t i j h => ?_, rfl, tauN_strict n l,
    net_conn h0 h2 hp1 hp⟩
  · have := wt_bounds h2 (l (ep n l t) + n) (t - tauN n l (ep n l t))
    exact hearMat_row (by linarith) (by linarith) fun i hi => hears_lt hp _ _ _ i hi
  · have := wt_bounds h2 (l (ep n l t) + n) (t - tauN n l (ep n l t))
    exact hearMat_diag (by linarith) this.2 i
  · have := wt_bounds h2 (l (ep n l t) + n) (t - tauN n l (ep n l t))
    exact hearMat_min this.1 this.2 h0 i j h

variable (n p η l)

/-- Opinions on the network from 1 for agents up to `p` and 0 for the others. -/
def X (t i : ℕ) : ℝ :=
  if h : i < n then evolve (netW n p η l) 0 (fun j => if j.val ≤ p then 1 else 0) t ⟨i, h⟩ else 0

variable {n p η l}

lemma X_step (hp : p + 2 ≤ n) {k u : ℕ} (hu : u < l k + n + 2) {i : ℕ} (hi : i < n) :
    X n p η l (tauN n l k + (u + 1)) i =
      (1 - wt η (l k + n) u) * X n p η l (tauN n l k + u) i +
        wt η (l k + n) u * X n p η l (tauN n l k + u) (hears n p (Even k) (l k + n) u i) := by
  have hh := hears_lt hp (Even k) (l k + n) u i hi
  simp only [X, hi, hh, dite_eq_left]
  rw [← Nat.add_assoc]
  simp only [evolve, Nat.zero_add]
  rw [netW_eq n p η l hu]
  exact hearMat_vec _ _ ⟨i, hi⟩ hh

lemma X_mem (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n) (t i : ℕ) :
    0 ≤ X n p η l t i ∧ X n p η l t i ≤ 1 := by
  have hW := (net_assumption (l := l) h0 h2 hp1 hp).2.2.1
  have hn : 0 < n := by omega
  have key : ∀ t, ∀ i : Fin n, 0 ≤ evolve (netW n p η l) 0 (fun j => if j.val ≤ p then 1 else 0) t i ∧
      evolve (netW n p η l) 0 (fun j => if j.val ≤ p then 1 else 0) t i ≤ 1 := by
    intro t
    induction t with
    | zero => intro i; simp only [evolve]; split_ifs <;> norm_num
    | succ t ih =>
      intro i
      exact ⟨le_trans (Finset.le_inf' _ _ fun j _ => (ih j).1) (matVec_ge_profMin hn (hW _) _ i),
        (matVec_le_profMax hn (hW _) _ i).trans (Finset.sup'_le _ _ fun j _ => (ih j).2)⟩
  unfold X
  split_ifs with h
  · exact key t ⟨i, h⟩
  · norm_num

lemma sum_loss_le (h0 : 0 < η) (D k : ℕ) : 1 - ∑ i ∈ Finset.range k, η ^ (D * l i) ≤ 1 := by
  have : 0 ≤ ∑ i ∈ Finset.range k, η ^ (D * l i) :=
    Finset.sum_nonneg fun i _ => (pow_pos h0 _).le
  linarith

lemma sum_loss_succ (D k : ℕ) : 1 - ∑ i ∈ Finset.range (k + 1), η ^ (D * l i) =
    1 - ∑ i ∈ Finset.range k, η ^ (D * l i) - η ^ (D * l k) := by
  rw [Finset.sum_range_succ]; ring

lemma wtB {L u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ L) : wt η L u = 1 - η := by
  unfold wt; rw [ite_eq_right (by omega), ite_eq_left h2]

lemma wtC {L : ℕ} : wt η L (L + 1) = η := by
  unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma wtA {L : ℕ} : wt η L 0 = η := by simp [wt]

lemma X_zero {i : ℕ} (hi : i < n) : X n p η l 0 i = if i ≤ p then 1 else 0 := by
  simp [X, hi, evolve]

/-- The side of anchor `0` stays within the sum of its losses. -/
lemma net_left (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n)
    (hl : ∀ k, l (k + 1) ≤ l k + 1) (k : ℕ) :
    SideOK η p (l k) (Even k) (1 - ∑ i ∈ Finset.range k, η ^ (p * l i))
      (fun d => X n p η l (tauN n l k) (p - d)) := by
  induction k with
  | zero =>
    have hL : ∀ d, X n p η l (tauN n l 0) (p - d) = 1 := fun d => by
      rw [tauN, X_zero (by omega), ite_eq_left (by omega)]
    refine ⟨?_, fun d _ _ => ?_, fun _ => ?_⟩ <;> beta_reduce <;> rw [hL] <;>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, le_refl, sub_le_self_iff] <;>
      exact (pow_pos h0 _).le
  | succ k ih =>
    have hs : ∀ u, u < l k + n + 2 → ∀ i, i < n → _ := fun u hu i hi =>
      X_step (η := η) hp (l := l) (k := k) (u := u) hu (i := i) hi
    have key := side_epoch h0 h2 (D := p) (l := l k) (l' := l (k + 1)) (L := l k + n) hp1 (hl k)
      (by omega) (nr := Even k) (sum_loss_le h0 p k)
      (y := fun u d => X n p η l (tauN n l k + u) (p - d)) ih (X_mem h0 h2 hp1 hp _ _).1
      (by
        intro d hd1 hd2 hn
        have := hs 0 (by omega) (p - d) (by omega)
        rw [hearsAL hd1 hd2 hn, wtA] at this; linear_combination this)
      (by
        intro hn
        have := hs 0 (by omega) (p - 1) (by omega)
        rw [hearsAL' hp1 hn, wtA] at this; linear_combination this)
      (by
        intro u hu1 hu2 d hd1 hd2
        have := hs u (by omega) (p - d) (by omega)
        rw [hearsBL hu1 hu2 hd1 hd2.le, wtB hu1 hu2] at this; linear_combination this)
      (by
        intro u hu1 hu2
        have := hs u (by omega) (p - p) (by omega)
        rw [hearsBL hu1 hu2 hp1 le_rfl, wtB hu1 hu2] at this; linear_combination this)
      (by
        intro hn u hu1 hu2
        have := hs u (by omega) (p - 0) (by omega)
        rw [hearsBL' hu1 hu2 hn, wtB hu1 hu2] at this; linear_combination this)
      (by
        intro d hd1 hd2 hn
        have := hs (l k + n + 1) (by omega) (p - d) (by omega)
        rw [hearsCL hd1 hd2 hn, wtC] at this; linear_combination this)
      (by
        intro hn
        have := hs (l k + n + 1) (by omega) (p - 1) (by omega)
        rw [hearsCL' hp1 hn, wtC] at this; linear_combination this)
      (by
        have := hs (l k + n + 1) (by omega) p (by omega)
        rw [hearsCr, wtC] at this; simp only [Nat.sub_zero]; linear_combination this)
    rw [sum_loss_succ]
    exact ⟨key.1, key.2.1, fun h => key.2.2 (by simpa [Nat.even_add_one] using h)⟩

/-- The side of anchor `n-1` stays within the sum of its losses. -/
lemma net_right (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n)
    (hl : ∀ k, l (k + 1) ≤ l k + 1) (k : ℕ) :
    SideOK η (n - 1 - p) (l k) (¬ Even k) (1 - ∑ i ∈ Finset.range k, η ^ ((n - 1 - p) * l i))
      (fun d => 1 - X n p η l (tauN n l k) (p + d)) := by
  have hD : 1 ≤ n - 1 - p := by omega
  induction k with
  | zero =>
    have hR : ∀ d, 1 ≤ d → d ≤ n - 1 - p → X n p η l (tauN n l 0) (p + d) = 0 := fun d h1 h3 => by
      rw [tauN, X_zero (by omega), ite_eq_right (by omega)]
    refine ⟨?_, fun d h1 h3 => ?_, fun h => absurd (by simp : Even 0) h⟩
    · beta_reduce; rw [hR _ hD le_rfl]; simp
    · beta_reduce; rw [hR _ h1 h3.le]
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, sub_le_self_iff]
      exact (pow_pos h0 _).le
  | succ k ih =>
    have hs : ∀ u, u < l k + n + 2 → ∀ i, i < n → _ := fun u hu i hi =>
      X_step (η := η) hp (l := l) (k := k) (u := u) hu (i := i) hi
    have key := side_epoch h0 h2 (D := n - 1 - p) (l := l k) (l' := l (k + 1)) (L := l k + n) hD
      (hl k) (by omega) (nr := ¬ Even k) (sum_loss_le h0 (n - 1 - p) k)
      (y := fun u d => 1 - X n p η l (tauN n l k + u) (p + d)) ih
      (sub_nonneg.mpr (X_mem h0 h2 hp1 hp _ _).2)
      (by
        intro d hd1 hd2 hn
        have := hs 0 (by omega) (p + d) (by omega)
        rw [hearsAR hd1 hd2 hn, wtA] at this; linear_combination (-1 : ℝ) * this)
      (by
        intro hn
        have := hs 0 (by omega) (p + 1) (by omega)
        rw [hearsAR' hn, wtA] at this; linear_combination (-1 : ℝ) * this)
      (by
        intro u hu1 hu2 d hd1 hd2
        have := hs u (by omega) (p + d) (by omega)
        rw [hearsBR hu1 hu2 hd1 hd2.le, wtB hu1 hu2] at this; linear_combination (-1 : ℝ) * this)
      (by
        intro u hu1 hu2
        have := hs u (by omega) (p + (n - 1 - p)) (by omega)
        rw [hearsBR hu1 hu2 hD le_rfl, wtB hu1 hu2] at this; linear_combination (-1 : ℝ) * this)
      (by
        intro hn u hu1 hu2
        have := hs u (by omega) (p + 0) (by omega)
        rw [hearsBR' hu1 hu2 hp (not_not.mp hn), wtB hu1 hu2] at this
        linear_combination (-1 : ℝ) * this)
      (by
        intro d hd1 hd2 hn
        have := hs (l k + n + 1) (by omega) (p + d) (by omega)
        rw [hearsCR hd1 hd2 hn, wtC] at this; linear_combination (-1 : ℝ) * this)
      (by
        intro hn
        have := hs (l k + n + 1) (by omega) (p + 1) (by omega)
        rw [hearsCR' hn, wtC] at this; linear_combination (-1 : ℝ) * this)
      (by
        have := hs (l k + n + 1) (by omega) p (by omega)
        rw [hearsCr, wtC] at this; simp only [Nat.add_zero]; linear_combination (-1 : ℝ) * this)
    rw [sum_loss_succ]
    exact ⟨key.1, key.2.1, fun h => key.2.2 (by simpa [Nat.even_add_one] using h)⟩

/-- No consensus if the losses add up to at most 1/4 on both sides. -/
lemma net_fails (h0 : 0 < η) (h2 : η ≤ 1 / 2) (hp1 : 1 ≤ p) (hp : p + 2 ≤ n)
    (hl : ∀ k, l (k + 1) ≤ l k + 1) {m : ℕ} (hm1 : m ≤ p) (hm2 : m ≤ n - 1 - p)
    (hsum : ∀ k, ∑ i ∈ Finset.range k, η ^ (m * l i) ≤ 1 / 4) :
    FailsConsensus (netW n p η l) := by
  refine ⟨fun j => if j.val ≤ p then 1 else 0, ?_⟩
  rintro ⟨xs, hxs⟩
  have hle : ∀ D k, m ≤ D → ∑ i ∈ Finset.range k, η ^ (D * l i) ≤ 1 / 4 := fun D k hD =>
    (Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one h0.le (by linarith)
      (Nat.mul_le_mul_right _ hD)).trans (hsum k)
  have hτ := (tauN_strict n l).tendsto_atTop
  have t1 := (hxs ⟨0, by omega⟩).comp hτ
  have t2 := (hxs ⟨n - 1, by omega⟩).comp hτ
  have b1 : 3 / 4 ≤ xs := ge_of_tendsto' t1 fun k => by
    have h := (net_left (l := l) h0 h2 hp1 hp hl k).1
    have h3 := hle p k hm1
    simp only [Nat.sub_self, X, show 0 < n by omega, dite_eq_left] at h
    simp only [Function.comp]; linarith
  have b2 : xs ≤ 1 / 4 := le_of_tendsto' t2 fun k => by
    have h := (net_right (l := l) h0 h2 hp1 hp hl k).1
    have h3 := hle (n - 1 - p) k hm2
    simp only [show p + (n - 1 - p) = n - 1 by omega, X, show n - 1 < n by omega, dite_eq_left] at h
    simp only [Function.comp]; linarith
  linarith

end network

/-! ## The whole answer -/

/-- Epoch lengths `⌈ρ log (k + K)⌉` with small total loss. -/
lemma exists_lengths {η ρ : ℝ} (h0 : 0 < η) (h1 : η < 1) (hρ : 0 < ρ) {m : ℕ}
    (hm : 1 < (m : ℝ) * ρ * (-Real.log η)) :
    ∃ K : ℕ, 1 ≤ K ∧ (∀ k : ℕ, ⌈ρ * Real.log ((k + 1 : ℕ) + K : ℝ)⌉₊ ≤ ⌈ρ * Real.log (k + K : ℝ)⌉₊ + 1) ∧
      ∀ R, ∑ k ∈ Finset.range R, η ^ (m * ⌈ρ * Real.log (k + K : ℝ)⌉₊) ≤ 1 / 4 := by
  set a := (m : ℝ) * ρ * (-Real.log η) with ha
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-a)) := Real.summable_nat_rpow.mpr (by linarith)
  have htail := tendsto_sum_nat_add (fun k : ℕ => (k : ℝ) ^ (-a))
  obtain ⟨K, hK1, hK2, hK3⟩ := ((htail.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop ⌈ρ⌉₊))).exists
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK2
  have hKρ : ρ ≤ K := (Nat.le_ceil ρ).trans (by exact_mod_cast hK3)
  refine ⟨K, hK2, fun k => ?_, fun R => ?_⟩
  · have hx : (1 : ℝ) ≤ k + K := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hx0 : (0 : ℝ) < k + K := by linarith
    have hle : Real.log ((k + 1 : ℕ) + K : ℝ) ≤ Real.log (k + K : ℝ) + 1 / (k + K) := by
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) + K : ℝ) / (k + K) by positivity)
      rw [Real.log_div (by positivity) hx0.ne'] at h3
      have h4 : ((k + 1 : ℕ) + K : ℝ) / (k + K) - 1 = 1 / (k + K) := by push_cast; field_simp; ring
      linarith
    have h5 : ρ * (1 / (k + K : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hx0]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h6 := mul_le_mul_of_nonneg_left hle hρ.le
    rw [← Nat.ceil_add_one (mul_nonneg hρ.le (Real.log_nonneg hx))]
    exact Nat.ceil_mono (by linarith)
  · have hterm : ∀ k : ℕ, η ^ (m * ⌈ρ * Real.log (k + K : ℝ)⌉₊) ≤ ((k + K : ℕ) : ℝ) ^ (-a) := by
      intro k
      have hx0 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by
        have : 0 < k + K := by omega
        exact_mod_cast this
      rw [Real.rpow_def_of_pos hx0]
      conv_lhs => rw [← Real.exp_log h0, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hc := Nat.le_ceil (ρ * Real.log (k + K : ℝ))
      have hlam : 0 ≤ (m : ℝ) * (-Real.log η) :=
        mul_nonneg (Nat.cast_nonneg m) (by linarith [Real.log_neg h0 h1])
      have := mul_le_mul_of_nonneg_left hc hlam
      push_cast
      rw [ha]; linarith
    have hs' : Summable (fun k : ℕ => ((k + K : ℕ) : ℝ) ^ (-a)) := (summable_nat_add_iff K).mpr hsum
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ((hs'.sum_le_tsum _ fun k _ => ?_).trans hK1)
    positivity

/-- Failure for every `ρ > 1/(mλ)`, `m = ⌊(n-1)/2⌋`. -/
theorem failure {n : ℕ} (hn : 3 ≤ n) {η : ℝ} (h0 : 0 < η) (h2 : η ≤ 1 / 2) {ρ : ℝ}
    (hρ : 1 / ((((n - 1) / 2 : ℕ) : ℝ) * (-Real.log η)) < ρ) :
    ∃ (β : ℝ) (τ : ℕ → ℕ) (W : ℕ → Fin n → Fin n → ℝ), Assumption1 η τ W ∧
      (∀ k : ℕ, 1 ≤ k → ρ * Real.log k ≤ (τ k - τ (k - 1) : ℝ) ∧
        (τ k - τ (k - 1) : ℝ) ≤ ρ * Real.log k + β) ∧ FailsConsensus W := by
  obtain ⟨m, hm⟩ : ∃ m, m = (n - 1) / 2 := ⟨_, rfl⟩
  rw [← hm] at hρ
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlam : 0 < -Real.log η := by linarith [Real.log_neg h0 (by linarith)]
  have hml : 0 < (m : ℝ) * (-Real.log η) := by positivity
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hcrit : 1 < (m : ℝ) * ρ * (-Real.log η) := by
    have := (div_lt_iff₀ hml).mp hρ; linarith
  obtain ⟨K, hK, hstep, hsum⟩ := exists_lengths h0 (by linarith) hρ0 hcrit
  let l : ℕ → ℕ := fun k => ⌈ρ * Real.log (k + K : ℝ)⌉₊
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨ρ * Real.log K + n + 3, tauN n l, netW n m η l,
    net_assumption h0 h2 hm1 (by omega), fun k hk => ?_,
    net_fails h0 h2 hm1 (by omega) hstep le_rfl (by omega) hsum⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd : (tauN n l (j + 1) - tauN n l (j + 1 - 1) : ℝ) = l j + n + 2 := by
    rw [Nat.add_sub_cancel]; simp only [tauN]; push_cast; ring
  have hx1 : (1 : ℝ) ≤ j + K := by linarith
  have hnn : 0 ≤ ρ * Real.log (j + K : ℝ) := mul_nonneg hρ0.le (Real.log_nonneg hx1)
  have c1 : ρ * Real.log (j + K : ℝ) ≤ l j := Nat.le_ceil _
  have c2 : (l j : ℝ) < ρ * Real.log (j + K : ℝ) + 1 := Nat.ceil_lt_add_one hnn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hd]; push_cast
  constructor
  · have := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (show (j + 1 : ℝ) ≤ j + K by linarith)) hρ0.le
    linarith
  · have h3 : Real.log (j + K : ℝ) ≤ Real.log (j + 1 : ℝ) + Real.log K := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left h3 hρ0.le
    linarith

/-- **Whole answer.** For every `n ≥ 3` and `η ∈ (0, 1/2]` the critical prefactor is
`c* = 1 / (⌊(n-1)/2⌋ λ)`, `λ = log (1/η)`: consensus holds for all networks under Assumption 1 with
`Δ_k ≤ c log k + β`, `c < c*`, and for every `ρ > c*` some network under Assumption 1 with
`ρ log k ≤ Δ_k ≤ ρ log k + β` has no consensus. -/
theorem critical_prefactor {n : ℕ} (hn : 3 ≤ n) {η : ℝ} (h0 : 0 < η) (h2 : η ≤ 1 / 2) :
    (∀ (c β : ℝ) (τ : ℕ → ℕ) (W : ℕ → Fin n → Fin n → ℝ),
      c < 1 / ((((n - 1) / 2 : ℕ) : ℝ) * Real.log (1 / η)) → Assumption1 η τ W →
      (∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ c * Real.log k + β) → AchievesConsensus W) ∧
    (∀ ρ : ℝ, 1 / ((((n - 1) / 2 : ℕ) : ℝ) * Real.log (1 / η)) < ρ →
      ∃ (β : ℝ) (τ : ℕ → ℕ) (W : ℕ → Fin n → Fin n → ℝ), Assumption1 η τ W ∧
        (∀ k : ℕ, 1 ≤ k → ρ * Real.log k ≤ (τ k - τ (k - 1) : ℝ) ∧
          (τ k - τ (k - 1) : ℝ) ≤ ρ * Real.log k + β) ∧ FailsConsensus W) := by
  have hlog : Real.log (1 / η) = -Real.log η := by rw [one_div, Real.log_inv]
  rw [hlog]
  refine ⟨fun c β τ W hc hA hΔ => ?_, fun ρ hρ => failure hn h0 h2 hρ⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n - 1) / 2 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlam : 0 < -Real.log η := by linarith [Real.log_neg h0 (by linarith)]
  have hml : 0 < (m : ℝ) * (-Real.log η) := by positivity
  -- a negative prefactor is replaced by 0
  have hc' : (m : ℝ) * max c 0 * (-Real.log η) < 1 := by
    have h3 : max c 0 < 1 / ((m : ℝ) * (-Real.log η)) := max_lt hc (by positivity)
    have := (lt_div_iff₀ hml).mp h3; linarith
  have hΔ' : ∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ max c 0 * Real.log k + β := fun k hk =>
    (hΔ k hk).trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast hk))) β)
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨q, hq⟩ := he
    exact consensus_even hm1 (by omega) hA (le_max_right _ _) hc' hΔ'
  · obtain ⟨q, hq⟩ := ho
    refine consensus_half (by omega) hA (le_max_right _ _) ?_ hΔ'
    rw [show n / 2 = m by omega]; exact hc'.le

/-- For odd `n` consensus holds at `c = c*` too. (For even `n` that case is not settled here.) -/
theorem consensus_at_critical_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) {η c β : ℝ} {τ : ℕ → ℕ}
    {W : ℕ → Fin n → Fin n → ℝ} (hA : Assumption1 η τ W)
    (hc : c = 1 / ((((n - 1) / 2 : ℕ) : ℝ) * Real.log (1 / η)))
    (hΔ : ∀ k : ℕ, 1 ≤ k → (τ k - τ (k - 1) : ℝ) ≤ c * Real.log k + β) : AchievesConsensus W := by
  obtain ⟨q, hq⟩ := ho
  have hlog : Real.log (1 / η) = -Real.log η := by rw [one_div, Real.log_inv]
  have hlam : 0 < -Real.log η := by linarith [Real.log_neg hA.1 (by linarith [hA.2.1])]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  rw [show (n - 1) / 2 = q by omega, hlog] at hc
  refine consensus_half (by omega) hA (by rw [hc]; positivity) ?_ hΔ
  rw [show n / 2 = q by omega, hc]
  have hq0 : (0 : ℝ) < q := by linarith
  exact le_of_eq (by
    rw [mul_one_div, div_mul_eq_mul_div, div_self (mul_pos hq0 hlam).ne'])

end LehrerShaiderman

#print axioms LehrerShaiderman.critical_prefactor
#print axioms LehrerShaiderman.consensus_at_critical_odd
