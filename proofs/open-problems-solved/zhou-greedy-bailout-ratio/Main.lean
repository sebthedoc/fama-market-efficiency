import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Finset Matrix

namespace Bailout

/-- Debts between banks: `l i j` is what `i` owes to `j`. -/
structure Network (ι : Type) where
  l : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ l i j
  no_self : ∀ i, l i i = 0

variable {ι : Type} [Fintype ι]

namespace Network
variable (N : Network ι)

/-- Total debt of bank `i`. -/
def L (i : ι) : ℝ := ∑ j, N.l i j
/-- Share of the debt of `i` that is owed to `j`. -/
noncomputable def π (i j : ι) : ℝ := N.l i j / N.L i
/-- Assets of `i`: external assets `e i` and what the others pay. -/
noncomputable def assets (e p : ι → ℝ) (i : ι) : ℝ := e i + ∑ k, p k * N.π k i
/-- Clearing payments without default costs: everybody pays the debt or all assets. -/
def IsClearing (e p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i = min (N.L i) (N.assets e p i)
/-- Payment vectors within the debts and the assets. -/
def Feas (e p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ min (N.L i) (N.assets e p i)
/-- The greatest clearing payments (see `clear_isGreatest`). -/
noncomputable def clear (e : ι → ℝ) (i : ι) : ℝ := sSup {a | ∃ p, N.Feas e p ∧ a = p i}
/-- Bank `i` is in default: its assets do not cover its debt. -/
def Def (e : ι → ℝ) (i : ι) : Prop := N.assets e (N.clear e) i < N.L i
/-- Total liquidity: the sum of all payments. -/
noncomputable def liq (e : ι → ℝ) : ℝ := ∑ i, N.clear e i
/-- Demange's threat index: `μ i = 1 + ∑ π i j μ j` over defaulting `j` if `i` defaults, else `0`. -/
def IsThreat (e μ : ι → ℝ) : Prop :=
  ∀ i, (N.Def e i → μ i = 1 + ∑ j, N.π i j * μ j) ∧ (¬ N.Def e i → μ i = 0)

end Network

open Classical in
/-- External assets after the amount `t` is given to bank `i`. -/
noncomputable def give (e : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ := fun j => e j + if j = i then t else 0

/-- The greedy cash injection policy. `Greedy N rank e M e'`: from external assets `e` and
budget `M` it ends with external assets `e'`. In a round the defaulting bank with the highest
threat index (ties: smallest number `rank`) gets `min M t`, where `t` is the least amount to
this bank that makes some defaulting bank solvent. -/
inductive Greedy (N : Network ι) (rank : ι → ℕ) : (ι → ℝ) → ℝ → (ι → ℝ) → Prop
  | spent (e) : Greedy N rank e 0 e
  | allSolvent (e M) : 0 ≤ M → (∀ i, ¬ N.Def e i) → Greedy N rank e M e
  | round (e M i μ t e') : 0 < M → N.IsThreat e μ → N.Def e i →
      (∀ j, N.Def e j → μ j < μ i ∨ (μ j = μ i ∧ rank i ≤ rank j)) →
      IsLeast {s : ℝ | 0 ≤ s ∧ ∃ j, N.Def e j ∧ ¬ N.Def (give e i s) j} t →
      Greedy N rank (give e i (min M t)) (M - min M t) e' → Greedy N rank e M e'

namespace Network
variable (N : Network ι)

lemma L_nonneg (i : ι) : 0 ≤ N.L i := sum_nonneg fun j _ => N.nonneg i j
lemma π_nonneg (i j : ι) : 0 ≤ N.π i j := div_nonneg (N.nonneg i j) (N.L_nonneg i)

lemma inflow_mono {p q : ι → ℝ} (h : ∀ i, p i ≤ q i) (i : ι) :
    ∑ k, p k * N.π k i ≤ ∑ k, q k * N.π k i :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (N.π_nonneg k i)

lemma inflow_nonneg {p : ι → ℝ} (h : ∀ i, 0 ≤ p i) (i : ι) : 0 ≤ ∑ k, p k * N.π k i :=
  sum_nonneg fun k _ => mul_nonneg (h k) (N.π_nonneg k i)

lemma feas_le_clear {e p : ι → ℝ} (h : N.Feas e p) (i : ι) : p i ≤ N.clear e i := by
  refine le_csSup ⟨N.L i, ?_⟩ ⟨p, h, rfl⟩
  rintro a ⟨q, hq, rfl⟩
  exact (hq i).2.trans (min_le_left _ _)

lemma zero_feas {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : N.Feas e (fun _ => 0) := fun i =>
  ⟨le_rfl, le_min (N.L_nonneg i) (by simpa [assets] using he i)⟩

lemma clear_feas {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : N.Feas e (N.clear e) := by
  intro i
  refine ⟨N.feas_le_clear (N.zero_feas he) i, ?_⟩
  refine csSup_le ⟨0, _, N.zero_feas he, rfl⟩ ?_
  rintro a ⟨q, hq, rfl⟩
  refine (hq i).2.trans (min_le_min le_rfl ?_)
  have := N.inflow_mono (N.feas_le_clear hq) i
  unfold assets; linarith

lemma clear_isClearing {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : N.IsClearing e (N.clear e) := by
  have hf := N.clear_feas he
  intro i
  refine ⟨(hf i).1, le_antisymm (hf i).2 ?_⟩
  refine N.feas_le_clear (p := fun i => min (N.L i) (N.assets e (N.clear e) i)) (fun j => ?_) i
  refine ⟨(hf j).1.trans (hf j).2, min_le_min le_rfl ?_⟩
  have := N.inflow_mono (fun i => (hf i).2) j
  unfold assets at *; linarith

/-- `clear e` is the greatest clearing vector. -/
theorem clear_isGreatest {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) :
    IsGreatest {p | N.IsClearing e p} (N.clear e) :=
  ⟨N.clear_isClearing he, fun _ hp i => N.feas_le_clear (fun j => ⟨(hp j).1, (hp j).2.le⟩) i⟩

lemma clear_of_def {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) {i : ι} (h : N.Def e i) :
    N.clear e i = N.assets e (N.clear e) i := by
  have := (N.clear_isClearing he i).2; rwa [min_eq_right h.le] at this

lemma clear_of_not_def {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) {i : ι} (h : ¬ N.Def e i) :
    N.clear e i = N.L i := by
  have := (N.clear_isClearing he i).2; rwa [min_eq_left (not_lt.1 h)] at this

/-- Weak duality: the index bounds the rise of payments that any injection can bring. -/
lemma duality {e p q x μ : ι → ℝ} {D : ι → Prop}
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∀ i, D i → μ i = 1 + ∑ j, N.π i j * μ j) (h0 : ∀ i, ¬ D i → μ i = 0)
    (hp1 : ∀ i, D i → p i = N.assets e p i) (hp0 : ∀ i, ¬ D i → p i = N.L i)
    (hq : ∀ i, q i ≤ N.L i) (hq' : ∀ i, q i ≤ e i + x i + ∑ k, q k * N.π k i) :
    ∑ i, q i - ∑ i, p i ≤ ∑ i, μ i * x i := by
  have a1 : ∀ i, μ i * (q i - p i) ≤ μ i * x i + ∑ k, (q k - p k) * (N.π k i * μ i) := by
    intro i
    by_cases h : D i
    · have h2 : q i - p i ≤ x i + ∑ k, (q k - p k) * N.π k i := by
        have := hq' i; have h3 := hp1 i h; unfold assets at h3
        simp only [sub_mul, sum_sub_distrib]; linarith
      have := mul_le_mul_of_nonneg_left h2 (hμ i)
      rw [mul_add, mul_sum] at this
      refine this.trans (le_of_eq ?_)
      congr 1; exact sum_congr rfl fun k _ => by ring
    · simp [h0 i h]
  have a2 := sum_le_sum fun i (_ : i ∈ univ) => a1 i
  rw [sum_add_distrib, sum_comm] at a2
  have a3 : ∀ k, (q k - p k) + ∑ i, (q k - p k) * (N.π k i * μ i) ≤ μ k * (q k - p k) := by
    intro k
    rw [← mul_sum]
    by_cases h : D k
    · rw [h1 k h]; apply le_of_eq; ring
    · have s : 0 ≤ ∑ i, N.π k i * μ i := sum_nonneg fun i _ => mul_nonneg (N.π_nonneg k i) (hμ i)
      have := hq k; rw [← hp0 k h] at this
      rw [h0 k h]; nlinarith
  have a4 := sum_le_sum fun i (_ : i ∈ univ) => a3 i
  rw [sum_add_distrib, sum_sub_distrib] at a4
  linarith

/-- A clearing vector with an index of its own is the greatest one. -/
lemma clear_eq {e p μ : ι → ℝ} {D : ι → Prop} (he : ∀ i, 0 ≤ e i)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∀ i, D i → μ i = 1 + ∑ j, N.π i j * μ j) (h0 : ∀ i, ¬ D i → μ i = 0)
    (hc : N.IsClearing e p) (hp1 : ∀ i, D i → p i = N.assets e p i)
    (hp0 : ∀ i, ¬ D i → p i = N.L i) : N.clear e = p := by
  have hf := N.clear_feas he
  have a := N.duality (q := N.clear e) (x := fun _ => 0) hμ h1 h0 hp1 hp0
    (fun i => (hf i).2.trans (min_le_left _ _))
    (fun i => by simpa [assets] using (hf i).2.trans (min_le_right _ _))
  have b : ∀ i, p i ≤ N.clear e i := (N.clear_isGreatest he).2 hc
  simp only [mul_zero, sum_const_zero] at a
  have c : ∑ i, (N.clear e i - p i) = 0 :=
    le_antisymm (by rw [sum_sub_distrib]; exact a) (sum_nonneg fun i _ => sub_nonneg.2 (b i))
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (b i)).1 c i (mem_univ i)
  linarith

/-- No money can circle for free among the defaulting banks. -/
lemma no_circle {e z : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hz : ∀ i, 0 ≤ z i)
    (h0 : ∀ i, ¬ N.Def e i → z i = 0) (h1 : ∀ i, N.Def e i → z i ≤ ∑ k, z k * N.π k i) (i : ι) :
    z i = 0 := by
  classical
  have hc := N.clear_feas he
  let c : ι → ℝ := fun i => N.L i - N.clear e i
  let S : ℝ := ∑ j, if 0 < c j then z j / c j else 0
  have hterm : ∀ j, 0 ≤ if 0 < c j then z j / c j else 0 := by
    intro j; split_ifs with h
    · exact div_nonneg (hz j) h.le
    · exact le_rfl
  have hS : 0 ≤ S := sum_nonneg fun j _ => hterm j
  have hε : 0 < (1 + S)⁻¹ := by positivity
  have hb : ∀ j, N.Def e j → (1 + S)⁻¹ * z j ≤ c j := by
    intro j hj
    have cj : 0 < c j := by
      have := N.clear_of_def he hj; have h := hj; unfold Def at h
      simp only [c]; linarith
    have h := single_le_sum (fun j _ => hterm j) (mem_univ j)
    simp only [cj, ite_true] at h
    rw [div_le_iff₀ cj] at h
    rw [inv_mul_le_iff₀ (by positivity)]
    have : S * c j = (∑ j, if 0 < c j then z j / c j else 0) * c j := rfl
    nlinarith
  have hq : N.Feas e (fun i => N.clear e i + (1 + S)⁻¹ * z i) := by
    intro j
    refine ⟨add_nonneg (hc j).1 (mul_nonneg hε.le (hz j)), ?_⟩
    have s : ∑ k, (N.clear e k + (1 + S)⁻¹ * z k) * N.π k j
        = ∑ k, N.clear e k * N.π k j + (1 + S)⁻¹ * ∑ k, z k * N.π k j := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    have s0 := mul_nonneg hε.le (N.inflow_nonneg hz j)
    by_cases h : N.Def e j
    · refine le_min ?_ ?_
      · have := hb j h; simp only [c] at this; linarith
      · have := N.clear_of_def he h; unfold assets at *
        have := mul_le_mul_of_nonneg_left (h1 j h) hε.le
        rw [s]; linarith
    · simp only [h0 j h, mul_zero, add_zero]
      refine (hc j).2.trans (min_le_min le_rfl ?_)
      unfold assets; rw [s]; linarith
  have := N.feas_le_clear hq i
  have h2 : (1 + S)⁻¹ * z i ≤ 0 := by linarith
  have := hz i
  by_contra h
  have : 0 < z i := lt_of_le_of_ne this (Ne.symm h)
  have := mul_pos hε this
  linarith

open Classical in
/-- Shares among the defaulting banks. -/
noncomputable def A (e : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if N.Def e i ∧ N.Def e j then N.π i j else 0

lemma A_le (e : ι → ℝ) (i j : ι) : 0 ≤ N.A e i j ∧ N.A e i j ≤ N.π i j := by
  unfold A; split_ifs
  · exact ⟨N.π_nonneg i j, le_rfl⟩
  · exact ⟨le_rfl, N.π_nonneg i j⟩

/-- `no_circle` for the matrix `A`. -/
lemma no_circle' {e z : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, z i ≤ ∑ k, z k * N.A e k i) (i : ι) : z i = 0 := by
  refine N.no_circle he hz (fun j hj => ?_) (fun j _ => (h j).trans ?_) i
  · have := h j
    have s : ∑ k, z k * N.A e k j = 0 := sum_eq_zero fun k _ => by simp [A, hj]
    exact le_antisymm (s ▸ this) (hz j)
  · exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (N.A_le e k j).2 (hz k)

lemma det_ne [DecidableEq ι] {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : (1 - N.A e).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hv
  have e1 : ∀ i, v i = ∑ k, v k * N.A e k i := by
    intro i
    have := congrFun hv0 i
    rw [Matrix.vecMul_sub, Matrix.vecMul_one] at this
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    linarith
  funext i
  have := N.no_circle' (z := fun i => |v i|) he (fun i => abs_nonneg _) (fun i => by
    calc |v i| = |∑ k, v k * N.A e k i| := by rw [← e1 i]
      _ ≤ ∑ k, |v k * N.A e k i| := abs_sum_le_sum_abs _ _
      _ = ∑ k, |v k| * N.A e k i := sum_congr rfl fun k _ => by
          rw [abs_mul, abs_of_nonneg (N.A_le e k i).1]) i
  simpa using this

lemma threat_sum {e μ : ι → ℝ} (h0 : ∀ i, ¬ N.Def e i → μ i = 0) {i : ι} (hi : N.Def e i) :
    ∑ j, N.A e i j * μ j = ∑ j, N.π i j * μ j :=
  sum_congr rfl fun j _ => by
    by_cases hj : N.Def e j
    · simp [A, hi, hj]
    · simp [h0 j hj]

open Classical in
lemma threat_iff {e μ : ι → ℝ} :
    N.IsThreat e μ ↔ (1 - N.A e) *ᵥ μ = fun i => if N.Def e i then 1 else 0 := by
  have ex : ∀ i, ((1 - N.A e) *ᵥ μ) i = μ i - ∑ j, N.A e i j * μ j := by
    intro i; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  constructor
  · intro h; funext i; rw [ex]
    by_cases hi : N.Def e i
    · rw [N.threat_sum (fun j => (h j).2) hi, (h i).1 hi]; simp [hi]
    · rw [(h i).2 hi]; simp [hi, A]
  · intro h
    have h' : ∀ i, μ i - ∑ j, N.A e i j * μ j = if N.Def e i then 1 else 0 := fun i => by
      rw [← ex, h]
    have z : ∀ i, ¬ N.Def e i → μ i = 0 := fun i hi => by
      have := h' i; simpa [hi, A] using this
    refine fun i => ⟨fun hi => ?_, z i⟩
    have := h' i; rw [N.threat_sum z hi, ite_eq_left hi] at this; linarith

/-- The threat index exists and is unique. -/
theorem threat_existsUnique {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : ∃! μ, N.IsThreat e μ := by
  classical
  have hu : IsUnit (1 - N.A e).det := isUnit_iff_ne_zero.2 (N.det_ne he)
  refine ⟨(1 - N.A e)⁻¹ *ᵥ (fun i => if N.Def e i then 1 else 0), ?_, ?_⟩
  · refine N.threat_iff.2 ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · intro μ hμ
    rw [← N.threat_iff.1 hμ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- How one unit given to the defaulting bank `i` spreads. -/
lemma spread {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) {i : ι} (hi : N.Def e i) :
    ∃ y : ι → ℝ, (∀ k, 0 ≤ y k) ∧ (∀ k, ¬ N.Def e k → y k = 0) ∧ 0 < y i ∧
      (∀ k, N.Def e k → y k = (open Classical in if k = i then (1 : ℝ) else 0) + ∑ j, y j * N.π j k) ∧
      ∀ μ, N.IsThreat e μ → ∑ k, y k = μ i := by
  classical
  have hu : IsUnit (1 - N.A e).det := isUnit_iff_ne_zero.2 (N.det_ne he)
  let d : ι → ℝ := fun k => if k = i then 1 else 0
  let y := d ᵥ* (1 - N.A e)⁻¹
  have hy : y ᵥ* (1 - N.A e) = d := by
    simp only [y]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have e1 : ∀ k, y k = d k + ∑ j, y j * N.A e j k := by
    intro k
    have := congrFun hy k
    rw [Matrix.vecMul_sub, Matrix.vecMul_one] at this
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct] at this ⊢
    linarith
  have d0 : ∀ k, 0 ≤ d k := fun k => by simp only [d]; split_ifs <;> norm_num
  have y0 : ∀ k, 0 ≤ y k := by
    intro k
    have := N.no_circle' (z := fun k => |y k| - y k) he (fun k => sub_nonneg.2 (le_abs_self _))
      (fun k => by
        have a : |y k| ≤ d k + ∑ j, |y j| * N.A e j k := by
          calc |y k| = |d k + ∑ j, y j * N.A e j k| := by rw [← e1 k]
            _ ≤ |d k| + |∑ j, y j * N.A e j k| := abs_add_le _ _
            _ ≤ d k + ∑ j, |y j * N.A e j k| := by
                rw [abs_of_nonneg (d0 k)]; gcongr; exact abs_sum_le_sum_abs _ _
            _ = d k + ∑ j, |y j| * N.A e j k := by
                congr 1; exact sum_congr rfl fun j _ => by
                  rw [abs_mul, abs_of_nonneg (N.A_le e j k).1]
        have b := e1 k
        simp only [sub_mul, sum_sub_distrib]; linarith) k
    have h2 : |y k| = y k := by linarith
    rw [← h2]; exact abs_nonneg _
  have yn : ∀ k, ¬ N.Def e k → y k = 0 := by
    intro k hk
    have hne : k ≠ i := fun h => hk (h ▸ hi)
    rw [e1 k]; simp [d, hne, A, hk]
  refine ⟨y, y0, yn, ?_, ?_, ?_⟩
  · rw [e1 i]
    have : 0 ≤ ∑ j, y j * N.A e j i := sum_nonneg fun j _ => mul_nonneg (y0 j) (N.A_le e j i).1
    simp only [d, ite_true]; linarith
  · intro k hk
    rw [e1 k]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : N.Def e j
    · simp [A, hj, hk]
    · simp [yn j hj]
  · intro μ hμ
    have a := Matrix.dotProduct_mulVec y (1 - N.A e) μ
    rw [hy, N.threat_iff.1 hμ] at a
    have b : (y ⬝ᵥ fun i => if N.Def e i then (1 : ℝ) else 0) = ∑ k, y k := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : N.Def e k
      · simp [hk]
      · simp [hk, yn k hk]
    have c : d ⬝ᵥ μ = μ i := by simp [d, dotProduct]
    rw [← b, ← c, ← a]

lemma threat_nonneg {e μ : ι → ℝ} (he : ∀ i, 0 ≤ e i) (h : N.IsThreat e μ) (i : ι) : 0 ≤ μ i := by
  by_cases hi : N.Def e i
  · obtain ⟨y, y0, -, -, -, hy⟩ := N.spread he hi
    rw [← hy μ h]; exact sum_nonneg fun k _ => y0 k
  · exact ((h i).2 hi).ge

end Network

omit [Fintype ι] in
lemma give_nonneg {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) (i : ι) {t : ℝ} (ht : 0 ≤ t) (j : ι) :
    0 ≤ give e i t j := by
  unfold give; split_ifs
  · exact add_nonneg (he j) ht
  · simpa using he j

namespace Network
variable (N : Network ι)

/-- One round of greedy: the least amount exists, is positive, payments rise by `μ i` for each
unit up to it, and solvent banks stay solvent. -/
lemma round {e μ : ι → ℝ} (he : ∀ i, 0 ≤ e i) (hμ : N.IsThreat e μ) {i : ι} (hi : N.Def e i) :
    ∃ t, 0 < t ∧ IsLeast {s : ℝ | 0 ≤ s ∧ ∃ j, N.Def e j ∧ ¬ N.Def (give e i s) j} t ∧
      ∀ s, 0 ≤ s → s ≤ t → N.liq (give e i s) = N.liq e + μ i * s ∧
        ∀ j, ¬ N.Def e j → ¬ N.Def (give e i s) j := by
  classical
  obtain ⟨y, y0, yn, yi, y1, ysum⟩ := N.spread he hi
  have hc := N.clear_isClearing he
  have gap : ∀ j, N.Def e j → 0 < N.L j - N.clear e j := fun j hj => by
    have h := hj; unfold Def at h; rw [N.clear_of_def he hj]; linarith
  obtain ⟨m, hm, hmin⟩ := (univ.filter fun j => 0 < y j).exists_min_image
    (fun j => (N.L j - N.clear e j) / y j) ⟨i, by simp [yi]⟩
  have ym : 0 < y m := by simpa using hm
  have dm : N.Def e m := by by_contra h; exact ym.ne' (yn m h)
  let t := (N.L m - N.clear e m) / y m
  have tpos : 0 < t := div_pos (gap m dm) ym
  have cap : ∀ s, s ≤ t → ∀ j, N.Def e j → N.clear e j + s * y j ≤ N.L j := by
    intro s hs j hj
    rcases (y0 j).eq_or_lt with h | h
    · rw [← h]; have := gap j hj; linarith
    · have := hs.trans (hmin j (by simp [h])); rw [le_div_iff₀ h] at this; linarith
  have key : ∀ s, 0 ≤ s → s ≤ t → N.clear (give e i s) = fun j => N.clear e j + s * y j := by
    intro s hs hst
    have sm : ∀ j, N.assets (give e i s) (fun j => N.clear e j + s * y j) j
        = N.assets e (N.clear e) j + s * ((if j = i then 1 else 0) + ∑ k, y k * N.π k j) := by
      intro j; unfold assets give
      have : ∑ k, (N.clear e k + s * y k) * N.π k j
          = ∑ k, N.clear e k * N.π k j + s * ∑ k, y k * N.π k j := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [this]; split_ifs <;> ring
    have p1 : ∀ j, N.Def e j → N.clear e j + s * y j
        = N.assets (give e i s) (fun j => N.clear e j + s * y j) j := by
      intro j hj
      have h := y1 j hj
      rw [sm, ← N.clear_of_def he hj]
      congr 2
    refine N.clear_eq (D := N.Def e) (give_nonneg he i hs) (N.threat_nonneg he hμ)
      (fun j => (hμ j).1) (fun j => (hμ j).2) (fun j => ⟨?_, ?_⟩) p1 (fun j hj => ?_)
    · exact add_nonneg (hc j).1 (mul_nonneg hs (y0 j))
    · by_cases hj : N.Def e j
      · have := cap s hst j hj
        rw [min_eq_right (by rw [← p1 j hj]; exact this)]; exact p1 j hj
      · have a : N.L j ≤ N.assets e (N.clear e) j := not_lt.1 hj
        have b : 0 ≤ s * ((if j = i then (1 : ℝ) else 0) + ∑ k, y k * N.π k j) := by
          refine mul_nonneg hs (add_nonneg ?_ (N.inflow_nonneg y0 j))
          split_ifs <;> norm_num
        rw [min_eq_left (by rw [sm]; linarith)]
        simp [yn j hj, N.clear_of_not_def he hj]
    · simp [yn j hj, N.clear_of_not_def he hj]
  refine ⟨t, tpos, ⟨⟨tpos.le, m, dm, ?_⟩, ?_⟩, ?_⟩
  · have a := N.clear_isClearing (give_nonneg he i tpos.le) m
    have b : N.clear (give e i t) m = N.L m := by
      rw [key t tpos.le le_rfl]; simp only [t]; field_simp; ring
    intro h; unfold Def at h
    have := a.2; rw [b, min_eq_right h.le] at this; linarith
  · rintro s ⟨hs, j, hj, hn⟩
    by_contra hlt
    have hlt := not_le.1 hlt
    have b := N.clear_of_not_def (give_nonneg he i hs) hn
    rw [key s hs hlt.le] at b
    simp only at b
    rcases (y0 j).eq_or_lt with h | h
    · rw [← h] at b; have := gap j hj; linarith
    · have := hlt.trans_le (hmin j (by simp [h])); rw [lt_div_iff₀ h] at this; linarith
  · intro s hs hst
    refine ⟨?_, fun j hj => ?_⟩
    · unfold liq; rw [key s hs hst, sum_add_distrib, ← mul_sum, ysum μ hμ]; ring
    · have a := N.clear_isClearing (give_nonneg he i hs) j
      have b : N.clear (give e i s) j = N.L j := by
        rw [key s hs hst]; simp [yn j hj, N.clear_of_not_def he hj]
      intro h; unfold Def at h
      have := a.2; rw [b, min_eq_right h.le] at this; linarith

/-- No injection of at most `M` brings more than `M` times the highest index. -/
lemma gap_le {e μ q x : ι → ℝ} {M : ℝ} {i : ι} (he : ∀ i, 0 ≤ e i) (hμ : N.IsThreat e μ)
    (hmax : ∀ j, N.Def e j → μ j ≤ μ i) (hx : ∀ i, 0 ≤ x i) (hM : ∑ i, x i ≤ M)
    (hq : ∀ i, q i ≤ N.L i) (hq' : ∀ i, q i ≤ e i + x i + ∑ k, q k * N.π k i) :
    ∑ i, q i - N.liq e ≤ μ i * M := by
  have n := N.threat_nonneg he hμ
  have a := N.duality (D := N.Def e) n (fun j => (hμ j).1) (fun j => (hμ j).2)
    (fun j hj => N.clear_of_def he hj) (fun j hj => N.clear_of_not_def he hj) hq hq'
  refine a.trans ?_
  calc ∑ j, μ j * x j ≤ ∑ j, μ i * x j := sum_le_sum fun j _ => by
        refine mul_le_mul_of_nonneg_right ?_ (hx j)
        by_cases hj : N.Def e j
        · exact hmax j hj
        · rw [(hμ j).2 hj]; exact n i
    _ = μ i * ∑ j, x j := by rw [mul_sum]
    _ ≤ μ i * M := mul_le_mul_of_nonneg_left hM (n i)

end Network

/-- What is still missing to `q` shrinks by the factor `exp (-m / M)` while greedy spends `m`. -/
lemma greedy_gap {N : Network ι} {rank : ι → ℕ} {e e' : ι → ℝ} {m : ℝ} (h : Greedy N rank e m e') :
    ∀ {M : ℝ}, m ≤ M → 0 < M → (∀ i, 0 ≤ e i) → ∀ {q x : ι → ℝ}, (∀ i, 0 ≤ x i) → ∑ i, x i ≤ M →
      (∀ i, q i ≤ N.L i) → (∀ i, q i ≤ e i + x i + ∑ k, q k * N.π k i) →
      ∀ {G : ℝ}, 0 ≤ G → ∑ i, q i - N.liq e ≤ G →
        ∑ i, q i - N.liq e' ≤ G * Real.exp (-m / M) := by
  induction h with
  | spent e => intro M _ _ _ q x _ _ _ _ G _ h; simpa using h
  | allSolvent e m _ hs =>
    intro M _ _ he q x _ _ hq _ G hG _
    have : ∑ i, q i ≤ N.liq e :=
      sum_le_sum fun i _ => by rw [N.clear_of_not_def he (hs i)]; exact hq i
    have := mul_nonneg hG (Real.exp_pos (-m / M)).le
    linarith
  | round e m i μ t e' hm hμ hi hmax ht _ ih =>
    intro M hmM hM he q x hx hxM hq hq' G hG hgap
    obtain ⟨t', t0, ht', hr⟩ := N.round he hμ hi
    obtain rfl := ht.unique ht'
    set s := min m t with hs
    have s0 : 0 < s := lt_min hm t0
    have a := N.gap_le he hμ (fun j hj => (hmax j hj).elim le_of_lt fun h => h.1.le) hx hxM hq hq'
    have b := (hr s s0.le (min_le_right _ _)).1
    have sM : s / M ≤ 1 := (div_le_one hM).2 ((min_le_left _ _).trans hmM)
    have c : ∑ i, q i - N.liq (give e i s) ≤ G * (1 - s / M) := by
      have h1 : (∑ i, q i - N.liq e) * (s / M) ≤ μ i * s := by
        calc _ ≤ μ i * M * (s / M) := mul_le_mul_of_nonneg_right a (by positivity)
          _ = μ i * s := by field_simp
      have h2 : (∑ i, q i - N.liq e) * (1 - s / M) ≤ G * (1 - s / M) :=
        mul_le_mul_of_nonneg_right hgap (by linarith)
      rw [b]; linarith
    have d := ih (M := M) (by linarith) hM (give_nonneg he i s0.le) hx hxM hq (fun j => by
        refine (hq' j).trans ?_
        have : e j ≤ give e i s j := by unfold give; split_ifs <;> linarith
        linarith) (G := G * (1 - s / M)) (mul_nonneg hG (by linarith)) c
    refine d.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hG
    calc (1 - s / M) * Real.exp (-(m - s) / M)
        ≤ Real.exp (-(s / M)) * Real.exp (-(m - s) / M) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have := Real.add_one_le_exp (-(s / M)); linarith
      _ = Real.exp (-m / M) := by rw [← Real.exp_add]; congr 1; field_simp; ring

/-- For every network, every budget and every injection within the budget, greedy reaches at
least the share `1 - 1/e` of the rise of payments. -/
theorem greedy_ge (N : Network ι) (rank : ι → ℕ) {e e' x : ι → ℝ} {M : ℝ} (he : ∀ i, 0 ≤ e i)
    (hg : Greedy N rank e M e') (hx : ∀ i, 0 ≤ x i) (hM : ∑ i, x i ≤ M) :
    (1 - Real.exp (-1)) * (N.liq (e + x) - N.liq e) ≤ N.liq e' - N.liq e := by
  have hex : ∀ i, 0 ≤ (e + x) i := fun i => add_nonneg (he i) (hx i)
  have hf := N.clear_feas hex
  have mono : N.liq e ≤ N.liq (e + x) := by
    refine sum_le_sum fun i _ => N.feas_le_clear (fun j => ⟨(N.clear_feas he j).1, ?_⟩) i
    refine (N.clear_feas he j).2.trans (min_le_min le_rfl ?_)
    unfold Network.assets; have := hx j; simp only [Pi.add_apply]; linarith
  have hM0 : 0 ≤ M := (sum_nonneg fun i _ => hx i).trans hM
  rcases hM0.eq_or_lt with h | h
  · have x0 : x = 0 := by
      funext i
      exact (sum_eq_zero_iff_of_nonneg fun i _ => hx i).1
        (le_antisymm (hM.trans h.ge) (sum_nonneg fun i _ => hx i)) i (mem_univ i)
    subst x0
    have g := greedy_gap hg (M := 1) (by linarith) one_pos he (q := N.clear e) (x := 0)
      (fun _ => le_rfl) (by simp) (fun i => (N.clear_feas he i).2.trans (min_le_left _ _))
      (fun i => by simpa [Network.assets] using (N.clear_feas he i).2.trans (min_le_right _ _))
      (G := 0) le_rfl (by simp [Network.liq])
    have : N.liq e = ∑ i, N.clear e i := rfl
    simp only [add_zero, sub_self, mul_zero]; linarith
  · have g := greedy_gap hg le_rfl h he (q := N.clear (e + x)) (x := x) hx hM
      (fun i => (hf i).2.trans (min_le_left _ _)) (fun i => (hf i).2.trans (min_le_right _ _))
      (G := N.liq (e + x) - N.liq e) (by linarith) le_rfl
    have h1 : -M / M = -1 := by field_simp
    rw [h1] at g
    have : N.liq (e + x) = ∑ i, N.clear (e + x) i := rfl
    linarith

/-- A greedy run exists from every start and for every budget. -/
theorem greedy_exists (N : Network ι) (rank : ι → ℕ) {e : ι → ℝ} {M : ℝ} (he : ∀ i, 0 ≤ e i)
    (hM : 0 ≤ M) : ∃ e', Greedy N rank e M e' := by
  classical
  induction hn : (univ.filter fun i => N.Def e i).card using Nat.strong_induction_on
    generalizing e M with
  | _ n ih =>
    subst hn
    rcases hM.eq_or_lt with rfl | hM'
    · exact ⟨e, .spent e⟩
    by_cases hd : ∀ i, ¬ N.Def e i
    · exact ⟨e, .allSolvent e M hM hd⟩
    push Not at hd
    obtain ⟨i0, hi0⟩ := hd
    obtain ⟨μ, hμ, -⟩ := N.threat_existsUnique he
    obtain ⟨a, ha, hamax⟩ := (univ.filter fun i => N.Def e i).exists_max_image μ ⟨i0, by simp [hi0]⟩
    obtain ⟨i, hi, himin⟩ := (univ.filter fun i => N.Def e i ∧ μ i = μ a).exists_min_image rank
      ⟨a, by simpa using ha⟩
    simp only [mem_filter, mem_univ, true_and] at ha hamax hi himin
    obtain ⟨t, t0, ht, hr⟩ := N.round he hμ hi.1
    have hmax : ∀ j, N.Def e j → μ j < μ i ∨ (μ j = μ i ∧ rank i ≤ rank j) := by
      intro j hj
      rcases (hamax j hj).lt_or_eq with h | h
      · left; rw [hi.2]; exact h
      · right; exact ⟨h.trans hi.2.symm, himin j ⟨hj, h⟩⟩
    rcases le_total M t with h | h
    · refine ⟨give e i M, .round e M i μ t _ hM' hμ hi.1 hmax ht ?_⟩
      rw [min_eq_left h, sub_self]; exact .spent _
    · have hlt : (univ.filter fun j => N.Def (give e i t) j).card
          < (univ.filter fun j => N.Def e j).card := by
        refine card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hj ⊢
          by_contra hn; exact (hr t t0.le le_rfl).2 j hn hj
        · obtain ⟨-, j, hj, hn⟩ := ht.1
          have := hs (mem_filter.2 ⟨mem_univ j, hj⟩)
          simp only [mem_filter, mem_univ, true_and] at this
          exact hn this
      obtain ⟨e', h'⟩ := ih _ hlt (give_nonneg he i t0.le) (M := M - t) (by linarith) rfl
      refine ⟨e', .round e M i μ t _ hM' hμ hi.1 hmax ht ?_⟩
      rw [min_eq_right h]; exact h'

/-- With distinct numbers the greedy run is unique (for nonnegative external assets). -/
theorem greedy_unique (N : Network ι) {rank : ι → ℕ} (hr : Function.Injective rank)
    {e e₁ : ι → ℝ} {M : ℝ} (h : Greedy N rank e M e₁) :
    ∀ {e₂ : ι → ℝ}, (∀ i, 0 ≤ e i) → Greedy N rank e M e₂ → e₁ = e₂ := by
  induction h with
  | spent e =>
    intro e₂ _ h2
    cases h2 with
    | spent => rfl
    | allSolvent => rfl
    | round _ _ i μ t _ hm => exact absurd hm (lt_irrefl _)
  | allSolvent e M h0 hs =>
    intro e₂ _ h2
    cases h2 with
    | spent => rfl
    | allSolvent => rfl
    | round _ _ i μ t _ hm hμ hi => exact absurd hi (hs i)
  | round e M i μ t e₁ hm hμ hi hmax ht _ ih =>
    intro e₂ he h2
    cases h2 with
    | spent => exact absurd hm (lt_irrefl _)
    | allSolvent _ _ _ hs => exact absurd hi (hs i)
    | round _ _ i' μ' t' _ hm' hμ' hi' hmax' ht' h' =>
      obtain rfl := (N.threat_existsUnique he).unique hμ hμ'
      have : i = i' := by
        apply hr
        rcases hmax i' hi' with a | a <;> rcases hmax' i hi with b | b
        · exact absurd a (lt_asymm b)
        · exact absurd a (by rw [b.1]; exact lt_irrefl _)
        · exact absurd b (by rw [a.1]; exact lt_irrefl _)
        · exact le_antisymm a.2 b.2
      subst this
      obtain rfl := ht.unique ht'
      exact ih (give_nonneg he i (le_min hm.le ht.1.1)) h'

/-! ### The family that shows that `1 - 1/e` is the best constant -/

/-- Banks of the family: `v j`, `u j` for `j < k`, a bank `w` (`false`) and a sink `z` (`true`). -/
abbrev B (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Bool

section Family
variable (k : ℕ)

/-- `r j = (1 - 1/k)^(k-j)`; the index of `v j` is `1 / r j`. -/
noncomputable def r (j : Fin k) : ℝ := (1 - 1 / (k : ℝ)) ^ (k - (j : ℕ))
/-- Total debt of `v j` and of `u j`. -/
noncomputable def T (j : Fin k) : ℝ := 1 / (1 - (1 - r k j) ^ 2)

/-- Debts: `v j` and `u j` owe each other the share `1 - r j` of `T j` and the rest to the sink;
`w` owes 2 to every `v j`. -/
noncomputable def fl : B k → B k → ℝ
  | .inl (.inl i), .inl (.inr j) => if i = j then (1 - r k i) * T k i else 0
  | .inl (.inr i), .inl (.inl j) => if i = j then (1 - r k i) * T k i else 0
  | .inl (.inl i), .inr true => r k i * T k i
  | .inl (.inr i), .inr true => r k i * T k i
  | .inr false, .inl (.inl _) => 2
  | _, _ => 0

/-- The numbering used for ties: first the `v j`, then the `u j`, then `w` and `z`. -/
def num : B k → ℕ
  | .inl (.inl i) => i
  | .inl (.inr i) => k + i
  | .inr false => 2 * k
  | .inr true => 2 * k + 1

lemma num_injective : Function.Injective (num k) := by
  rintro ((a | a) | (_ | _)) ((b | b) | (_ | _)) h <;> simp only [num] at h <;>
    first
      | rfl
      | (exfalso; omega)
      | (have : a = b := Fin.ext (by omega); rw [this])

variable {k} (hk : 2 ≤ k)
include hk

lemma q_pos : 0 < 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) < 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < 1 / (k : ℝ) := by positivity
  have h2 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h
  constructor <;> linarith

lemma r_pos (j : Fin k) : 0 < r k j ∧ r k j < 1 := by
  obtain ⟨h1, h2⟩ := q_pos hk
  exact ⟨pow_pos h1 _, pow_lt_one₀ h1.le h2 (by omega)⟩

lemma T_den (j : Fin k) : 0 < 1 - (1 - r k j) ^ 2 := by
  obtain ⟨h1, h2⟩ := r_pos hk j; nlinarith

lemma T_pos (j : Fin k) : 0 < T k j := one_div_pos.2 (T_den hk j)

lemma T_eq (j : Fin k) : T k j = 1 + (1 - r k j) * ((1 - r k j) * T k j) := by
  have := T_den hk j; unfold T; field_simp; ring

/-- The family of networks. -/
noncomputable def fam : Network (B k) where
  l := fl k
  nonneg := by
    rintro ((a | a) | (_ | _)) ((b | b) | (_ | _)) <;> simp only [fl] <;> try split_ifs
    all_goals first
      | exact le_rfl
      | exact zero_le_two
      | exact mul_nonneg (by linarith [(r_pos hk a).2]) (T_pos hk a).le
      | exact mul_nonneg (r_pos hk a).1.le (T_pos hk a).le
  no_self := by rintro ((a | a) | (_ | _)) <;> simp [fl]

lemma L_v (j : Fin k) : (fam hk).L (.inl (.inl j)) = T k j := by
  simp [Network.L, fam, Fintype.sum_sum_type, fl]; ring
lemma L_u (j : Fin k) : (fam hk).L (.inl (.inr j)) = T k j := by
  simp [Network.L, fam, Fintype.sum_sum_type, fl]; ring
lemma L_w : (fam hk).L (.inr false) = 2 * k := by
  simp [Network.L, fam, Fintype.sum_sum_type, fl]; ring
lemma L_z : (fam hk).L (.inr true) = 0 := by
  simp [Network.L, fam, Fintype.sum_sum_type, fl]

/-- Payments when `v j` holds `y j` and `w` holds `s`, as long as nothing overflows. -/
noncomputable def pay (y : Fin k → ℝ) (s : ℝ) : B k → ℝ
  | .inl (.inl j) => T k j * y j
  | .inl (.inr j) => (1 - r k j) * (T k j * y j)
  | .inr false => s
  | .inr true => 0

/-- External assets: `y j` at `v j`, `s` at `w`. -/
def ext (y : Fin k → ℝ) (s : ℝ) : B k → ℝ
  | .inl (.inl j) => y j
  | .inl (.inr _) => 0
  | .inr false => s
  | .inr true => 0

omit hk in
lemma ext_nonneg {y : Fin k → ℝ} {s : ℝ} (hy : ∀ j, 0 ≤ y j) (hs : 0 ≤ s) (i : B k) :
    0 ≤ ext y s i := by
  rcases i with (j | j) | (_ | _) <;> simp [ext, hy, hs]

lemma as_v (e p : B k → ℝ) (j : Fin k) : (fam hk).assets e p (.inl (.inl j))
    = e (.inl (.inl j)) + (1 - r k j) * p (.inl (.inr j)) + p (.inr false) / k := by
  have hT := (T_pos hk j).ne'
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have e1 : ∀ i, (fam hk).π i (.inl (.inl j)) = fl k i (.inl (.inl j)) / (fam hk).L i := fun _ => rfl
  simp only [Network.assets, Fintype.sum_sum_type, Fintype.sum_bool, e1, L_v, L_u, L_w, L_z, fl]
  have : ∑ x, p (.inl (.inr x)) * ((if x = j then (1 - r k x) * T k x else 0) / T k x)
      = (1 - r k j) * p (.inl (.inr j)) := by
    rw [sum_eq_single j]
    · simp only [ite_true]; field_simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; simp only [zero_div, mul_zero, sum_const_zero]; field_simp; ring

lemma as_u (e p : B k → ℝ) (j : Fin k) : (fam hk).assets e p (.inl (.inr j))
    = e (.inl (.inr j)) + (1 - r k j) * p (.inl (.inl j)) := by
  have hT := (T_pos hk j).ne'
  have e1 : ∀ i, (fam hk).π i (.inl (.inr j)) = fl k i (.inl (.inr j)) / (fam hk).L i := fun _ => rfl
  simp only [Network.assets, Fintype.sum_sum_type, Fintype.sum_bool, e1, L_v, L_u, L_w, L_z, fl]
  have : ∑ x, p (.inl (.inl x)) * ((if x = j then (1 - r k x) * T k x else 0) / T k x)
      = (1 - r k j) * p (.inl (.inl j)) := by
    rw [sum_eq_single j]
    · simp only [ite_true]; field_simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; simp

lemma as_w (e p : B k → ℝ) : (fam hk).assets e p (.inr false) = e (.inr false) := by
  have e1 : ∀ i, (fam hk).π i (.inr false) = fl k i (.inr false) / (fam hk).L i := fun _ => rfl
  simp [Network.assets, Fintype.sum_sum_type, e1, fl]

lemma pay_clearing {y : Fin k → ℝ} {s : ℝ} (hy : ∀ j, 0 ≤ y j) (hs : 0 ≤ s) (hs' : s ≤ 2 * k)
    (h1 : ∀ j, y j + s / k ≤ 1) :
    (fam hk).IsClearing (ext y s) (pay (fun j => y j + s / k) s) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hs0 : 0 ≤ s / k := by positivity
  rintro ((j | j) | (_ | _))
  · have hT := T_pos hk j
    have h := h1 j; have h0 := hy j
    have : (fam hk).assets (ext y s) (pay (fun j => y j + s / k) s) (.inl (.inl j))
        = T k j * (y j + s / k) := by
      rw [as_v]; simp only [ext, pay]
      nth_rw 2 [T_eq hk j]; ring
    rw [this, L_v]; simp only [pay]
    exact ⟨by positivity, by rw [min_eq_right]; nlinarith⟩
  · have hT := T_pos hk j
    obtain ⟨r0, r1⟩ := r_pos hk j
    have h := h1 j; have h0 := hy j
    have h2 : 0 ≤ T k j * (y j + s / k) := by positivity
    rw [as_u, L_u]; simp only [pay, ext, zero_add]
    exact ⟨mul_nonneg (by linarith) h2, by rw [min_eq_right]; nlinarith⟩
  · rw [as_w, L_w]; simp only [pay, ext]; exact ⟨hs, by rw [min_eq_right hs']⟩
  · rw [L_z]; simp only [pay]
    refine ⟨le_rfl, (min_eq_left ?_).symm⟩
    unfold Network.assets
    refine add_nonneg (by simp [ext]) ((fam hk).inflow_nonneg ?_ _)
    rintro ((i | i) | (_ | _)) <;> simp only [pay]
    · have := hy i; have := T_pos hk i; positivity
    · have := hy i; have := T_pos hk i
      exact mul_nonneg (by linarith [(r_pos hk i).2]) (by positivity)
    · exact hs
    · exact le_rfl

/-- Index in the states met by greedy. -/
noncomputable def idx (y : Fin k → ℝ) : B k → ℝ
  | .inl (.inl j) => if y j < 1 then 1 / r k j else 0
  | .inl (.inr j) => if y j < 1 then 1 / r k j else 1
  | .inr false => 1 + (1 / k) * ∑ j, if y j < 1 then 1 / r k j else 0
  | .inr true => 0

/-- Who is in default there. -/
def dft (y : Fin k → ℝ) : B k → Prop
  | .inl (.inl j) => y j < 1
  | .inl (.inr _) => True
  | .inr false => True
  | .inr true => False

lemma pi_sum (i : B k) (f : B k → ℝ) : ∑ j, (fam hk).π i j * f j = match i with
    | .inl (.inl j) => (1 - r k j) * f (.inl (.inr j)) + r k j * f (.inr true)
    | .inl (.inr j) => (1 - r k j) * f (.inl (.inl j)) + r k j * f (.inr true)
    | .inr false => (1 / k) * ∑ j, f (.inl (.inl j))
    | .inr true => 0 := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have e1 : ∀ i j, (fam hk).π i j = fl k i j / (fam hk).L i := fun _ _ => rfl
  rcases i with (j | j) | (_ | _)
  · have hT := (T_pos hk j).ne'
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, e1, L_v, fl]
    rw [sum_eq_single (f := fun x => (if j = x then (1 - r k j) * T k j else 0) / T k j *
      f (.inl (.inr x))) j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, zero_div, zero_mul, sum_const_zero]; field_simp; ring
  · have hT := (T_pos hk j).ne'
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, e1, L_u, fl]
    rw [sum_eq_single (f := fun x => (if j = x then (1 - r k j) * T k j else 0) / T k j *
      f (.inl (.inl x))) j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, zero_div, zero_mul, sum_const_zero]; field_simp; ring
  · simp only [Fintype.sum_sum_type, Fintype.sum_bool, e1, L_w, fl, zero_div, zero_mul,
      sum_const_zero, add_zero, mul_sum]
    exact sum_congr rfl fun x _ => by field_simp
  · simp [Fintype.sum_sum_type, e1, fl]

lemma state {y : Fin k → ℝ} (hy : ∀ j, 0 ≤ y j) (h1 : ∀ j, y j ≤ 1) :
    (fam hk).clear (ext y 0) = pay y 0 ∧ (∀ i, (fam hk).Def (ext y 0) i ↔ dft y i) ∧
      (fam hk).IsThreat (ext y 0) (idx y) := by
  have hc := pay_clearing hk (s := 0) hy le_rfl (by positivity) (by simpa using h1)
  simp only [zero_div, add_zero] at hc
  have idx0 : ∀ i, 0 ≤ idx y i := by
    have h : ∀ j, 0 ≤ if y j < 1 then 1 / r k j else 0 := fun j => by
      have := (r_pos hk j).1; split_ifs <;> positivity
    rintro ((j | j) | (_ | _)) <;> simp only [idx]
    · exact h j
    · have := (r_pos hk j).1; split_ifs <;> positivity
    · have := sum_nonneg fun j (_ : j ∈ univ) => h j; positivity
    · exact le_rfl
  have i1 : ∀ i, dft y i → idx y i = 1 + ∑ j, (fam hk).π i j * idx y j := by
    rintro ((j | j) | (_ | _)) h <;> rw [pi_sum hk] <;> simp only [idx, dft] at *
    · have := (r_pos hk j).1; simp only [h, ite_true]; field_simp; ring
    · have := (r_pos hk j).1; split_ifs
      · field_simp; ring
      · ring
  have i0 : ∀ i, ¬ dft y i → idx y i = 0 := by
    rintro ((j | j) | (_ | _)) h <;> simp only [idx, dft, not_true, not_lt] at *
    simp [not_lt.2 h]
  have as : ∀ i, dft y i → (fam hk).assets (ext y 0) (pay y 0) i < (fam hk).L i := by
    rintro ((j | j) | (_ | _)) h <;> simp only [dft] at h
    · have hT := T_pos hk j
      have e : (fam hk).assets (ext y 0) (pay y 0) (.inl (.inl j)) = T k j * y j := by
        rw [as_v]; simp only [ext, pay]; nth_rw 2 [T_eq hk j]; ring
      rw [e, L_v]; nlinarith
    · have hT := T_pos hk j
      obtain ⟨r0, r1⟩ := r_pos hk j
      have a := h1 j; have b := hy j
      rw [as_u, L_u]; simp only [ext, pay]
      have : T k j * y j ≤ T k j := by nlinarith
      nlinarith
    · rw [as_w, L_w]; simp only [ext]; positivity
  have p1 : ∀ i, dft y i → pay y 0 i = (fam hk).assets (ext y 0) (pay y 0) i := fun i h => by
    have := (hc i).2; rwa [min_eq_right (as i h).le] at this
  have p0 : ∀ i, ¬ dft y i → pay y 0 i = (fam hk).L i := by
    rintro ((j | j) | (_ | _)) h <;> simp only [dft, not_true, not_lt] at h
    · rw [L_v]; simp only [pay]; rw [le_antisymm (h1 j) h, mul_one]
    · rw [L_z]; rfl
  have cl := (fam hk).clear_eq (D := dft y) (ext_nonneg hy le_rfl) idx0 i1 i0 hc p1 p0
  have df : ∀ i, (fam hk).Def (ext y 0) i ↔ dft y i := fun i => by
    unfold Network.Def; rw [cl]
    refine ⟨fun h => ?_, as i⟩
    by_contra hn
    have := (hc i).2; rw [p0 i hn, min_eq_right h.le] at this; linarith
  exact ⟨cl, df, fun i => ⟨fun h => i1 i ((df i).1 h), fun h => i0 i (fun g => h ((df i).2 g))⟩⟩

lemma liq_pay (y : Fin k → ℝ) (s : ℝ) : ∑ i, pay y s i = ∑ j, y j / r k j + s := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, pay, ← sum_add_distrib, zero_add]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h1 := T_den hk j; have h2 := (r_pos hk j).1
  have h3 : 1 - (1 - r k j) ^ 2 = r k j * (2 - r k j) := by ring
  have h4 : 0 < 2 - r k j := by linarith [(r_pos hk j).2]
  unfold T; rw [h3]; field_simp; ring

/-- After `n` rounds the banks `v 0, …, v (n-1)` hold one unit each. -/
def st (n : ℕ) (j : Fin k) : ℝ := if (j : ℕ) < n then 1 else 0

lemma sum_tail (n : ℕ) (hn : n ≤ k) :
    1 + (1 / (k : ℝ)) * ∑ j : Fin k, (if st n j < 1 then 1 / r k j else 0)
      = 1 / (1 - 1 / (k : ℝ)) ^ (k - n) := by
  obtain ⟨q0, -⟩ := q_pos hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : ∀ j : Fin k, (if st n j < 1 then 1 / r k j else 0)
      = (fun j : ℕ => if j < n then 0 else 1 / (1 - 1 / (k : ℝ)) ^ (k - j)) j := by
    intro j; unfold st r; by_cases h : (j : ℕ) < n <;> simp [h]
  rw [sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if j < n then 0 else 1 / (1 - 1 / (k : ℝ)) ^ (k - j)) k]
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [sum_eq_zero fun j hj => by simp [mem_range.1 hj]]; simp
  | of_succ m hm ih =>
    have split : ∑ j ∈ range k, (if j < m then 0 else 1 / (1 - 1 / (k : ℝ)) ^ (k - j))
        = ∑ j ∈ range k, (if j < m + 1 then 0 else 1 / (1 - 1 / (k : ℝ)) ^ (k - j))
          + 1 / (1 - 1 / (k : ℝ)) ^ (k - m) := by
      have : 1 / (1 - 1 / (k : ℝ)) ^ (k - m)
          = ∑ j ∈ range k, if j = m then 1 / (1 - 1 / (k : ℝ)) ^ (k - m) else 0 := by
        rw [sum_ite_eq' (range k) m]; simp [hm]
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j m with h | h | h
      · simp [h, h.ne, Nat.lt_succ_of_lt h]
      · subst h; simp
      · simp [h.ne', not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]
    rw [split, mul_add, ← add_assoc, ih (fun j => by unfold st r; by_cases h : (j : ℕ) < m + 1 <;> simp [h])]
    have e : k - m = (k - (m + 1)) + 1 := by omega
    rw [e, pow_succ]
    have := pow_pos q0 (k - (m + 1))
    set Q := (1 - 1 / (k : ℝ)) ^ (k - (m + 1))
    have hq : 1 - 1 / (k : ℝ) ≠ 0 := q0.ne'
    have : 1 / (Q * (1 - 1 / (k : ℝ))) * (1 - 1 / (k : ℝ)) = 1 / Q := by
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one, one_div]
    linarith

set_option maxHeartbeats 1000000 in
lemma greedy_run (n : ℕ) (hn : n ≤ k) :
    Greedy (fam hk) (num k) (ext (st n) 0) ((k : ℝ) - n) (ext (st k) 0) := by
  induction hn using Nat.decreasingInduction with
  | self => rw [sub_self]; exact .spent _
  | of_succ m hm ih =>
    obtain ⟨q0, q1⟩ := q_pos hk
    have s0 : ∀ j : Fin k, 0 ≤ st m j := fun j => by unfold st; split_ifs <;> norm_num
    have s1 : ∀ j : Fin k, st m j ≤ 1 := fun j => by unfold st; split_ifs <;> norm_num
    obtain ⟨-, df, th⟩ := state hk s0 s1
    let i : Fin k := ⟨m, hm⟩
    have hgive : ∀ s, give (ext (st m) 0) (.inl (.inl i)) s
        = ext (fun j => st m j + if j = i then s else 0) 0 := by
      intro s; funext a
      rcases a with (j | j) | (_ | _) <;> simp [give, ext]
    have ri : r k i = (1 - 1 / (k : ℝ)) ^ (k - m) := rfl
    have hi : st m i < 1 := by simp [st, i]
    have rle : ∀ j : Fin k, st m j < 1 → 1 / r k j ≤ 1 / r k i := by
      intro j hj
      have : (i : ℕ) ≤ j := by by_contra h; simp [st, i, not_le.1 h] at hj
      exact one_div_le_one_div_of_le (r_pos hk i).1 (pow_le_pow_of_le_one q0.le q1.le (by omega))
    have dn : ∀ s, 0 ≤ s → s ≤ 1 → ∀ a, (fam hk).Def (give (ext (st m) 0) (.inl (.inl i)) s) a ↔
        dft (fun j => st m j + if j = i then s else 0) a := by
      intro s hs hs' a
      rw [hgive]
      refine (state hk (fun j => ?_) (fun j => ?_)).2.1 a
      · have := s0 j; split_ifs <;> linarith
      · split_ifs with h
        · subst h; simp [st, i, hs']
        · simpa using s1 j
    have hmk : (1 : ℝ) ≤ (k : ℝ) - m := by
      have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hm
      push_cast at this; linarith
    have hd : (fam hk).Def (ext (st m) 0) (.inl (.inl i)) := by
      rw [df]; simp only [dft]; exact hi
    have pos : (0 : ℝ) < (k : ℝ) - m := by linarith
    refine Greedy.round (ext (st m) 0) ((k : ℝ) - m) (.inl (.inl i)) (idx (st m)) 1
      (ext (st k) 0) pos th hd ?_ ?_ ?_
    · have im : idx (st m) (.inl (.inl i)) = 1 / r k i := by simp only [idx, hi, ite_true]
      rintro ((j | j) | (_ | _)) hj <;> rw [df] at hj <;> rw [im]
      · simp only [dft] at hj
        have hr := rle j hj
        have : m ≤ j := by by_contra h; simp [st, not_le.1 h] at hj
        simp only [idx, hj, ite_true]
        rcases hr.lt_or_eq with h | h
        · exact .inl h
        · exact .inr ⟨h, by simp only [num, i]; exact this⟩
      · have : 1 < 1 / r k i := (one_lt_div (r_pos hk i).1).2 (r_pos hk i).2
        simp only [idx]
        split_ifs with h
        · rcases (rle j h).lt_or_eq with h | h
          · exact .inl h
          · exact .inr ⟨h, by simp only [num, i]; omega⟩
        · exact .inl this
      · right
        simp only [idx]
        exact ⟨by rw [sum_tail hk m hm.le, ri], by simp only [num, i]; omega⟩
      · exact hj.elim
    · refine ⟨⟨zero_le_one, .inl (.inl i), hd, ?_⟩, ?_⟩
      · rw [dn 1 zero_le_one le_rfl]; simp [dft, st, i]
      · rintro s ⟨hs, a, ha, hn⟩
        by_contra hlt
        have hlt := not_le.1 hlt
        rw [dn s hs hlt.le] at hn
        rw [df] at ha
        apply hn
        rcases a with (j | j) | (_ | _) <;> simp only [dft] at *
        split_ifs with h
        · subst h; simpa [st, i] using hlt
        · simpa using ha
    · rw [min_eq_right hmk, hgive]
      have e1 : (fun j => st m j + if j = i then (1 : ℝ) else 0) = st (m + 1) := by
        funext j; unfold st
        by_cases h : j = i
        · subst h; simp [i]
        · have : (j : ℕ) ≠ m := fun g => h (Fin.ext g)
          by_cases g : (j : ℕ) < m
          · simp [h, g, Nat.lt_succ_of_lt g]
          · have : ¬ (j : ℕ) < m + 1 := by omega
            simp [h, g, this]
      have e2 : (k : ℝ) - m - 1 = (k : ℝ) - (m + 1 : ℕ) := by push_cast; ring
      rw [e1, e2]; exact ih

/-- The family: from empty banks with budget `k`, too small to make all banks solvent, greedy
raises payments by exactly `1 - (1 - 1/k)^k` of what the same budget brings at the bank `w`. -/
theorem family_ratio :
    (∀ x : B k → ℝ, (∀ i, 0 ≤ x i) → (∀ i, ¬ (fam hk).Def x i) → (k : ℝ) < ∑ i, x i) ∧
    ∃ e' x : B k → ℝ, Greedy (fam hk) (num k) (fun _ => 0) k e' ∧ (∀ i, 0 ≤ x i) ∧
      ∑ i, x i = k ∧ 0 < (fam hk).liq x - (fam hk).liq (fun _ => 0) ∧
      (fam hk).liq e' - (fam hk).liq (fun _ => 0)
        ≤ (1 - (1 - 1 / (k : ℝ)) ^ k) * ((fam hk).liq x - (fam hk).liq (fun _ => 0)) := by
  have hk0 : (0 : ℝ) < k := by positivity
  obtain ⟨q0, q1⟩ := q_pos hk
  constructor
  · intro x hx hs
    have := not_lt.1 (hs (.inr false))
    rw [as_w, L_w] at this
    have h2 := single_le_sum (f := x) (fun i _ => hx i) (mem_univ (.inr false))
    linarith
  have z0 : ext (st (k := k) 0) 0 = fun _ => 0 := by
    funext a; rcases a with (j | j) | (_ | _) <;> simp [ext, st]
  have run := greedy_run hk 0 (Nat.zero_le k)
  rw [z0, Nat.cast_zero, sub_zero] at run
  have l0 : (fam hk).liq (fun _ => 0) = 0 := by
    rw [← z0]; unfold Network.liq
    rw [(state hk (y := st 0) (by simp [st]) (by simp [st])).1, liq_pay hk]; simp [st]
  have S := sum_tail hk 0 (Nat.zero_le k)
  simp only [st, Nat.not_lt_zero, ite_false, zero_lt_one, ite_true, Nat.sub_zero] at S
  have l1 : (fam hk).liq (ext (st k) 0) = ∑ j : Fin k, 1 / r k j := by
    unfold Network.liq
    rw [(state hk (y := st k) (by simp [st]) (by simp [st])).1, liq_pay hk]; simp [st]
  have l2 : ∑ j : Fin k, 1 / r k j + k ≤ (fam hk).liq (ext (fun _ => 0) k) := by
    have c := pay_clearing hk (y := fun _ => 0) (s := k) (fun _ => le_rfl) hk0.le (by linarith)
      (fun _ => by rw [div_self hk0.ne']; norm_num)
    have := sum_le_sum fun i (_ : i ∈ univ) =>
      ((fam hk).clear_isGreatest (ext_nonneg (y := fun _ => 0) (fun _ => le_rfl) hk0.le)).2 c i
    rw [liq_pay hk] at this
    refine le_trans (le_of_eq ?_) this
    simp [div_self hk0.ne']
  have Sp : 0 ≤ ∑ j : Fin k, 1 / r k j :=
    sum_nonneg fun j _ => (one_div_pos.2 (r_pos hk j).1).le
  refine ⟨_, ext (fun _ => 0) k, run, ext_nonneg (fun _ => le_rfl) hk0.le, ?_, ?_, ?_⟩
  · simp [Fintype.sum_sum_type, ext]
  · rw [l0]; linarith
  · rw [l0, l1, sub_zero, sub_zero]
    have hQ := pow_pos q0 k
    have hQ1 : (1 - 1 / (k : ℝ)) ^ k ≤ 1 := pow_le_one₀ q0.le q1.le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l2 (by linarith))
    set W := ∑ j : Fin k, 1 / r k j
    set Q := (1 - 1 / (k : ℝ)) ^ k
    have : W + k = k * (1 / Q) := by rw [← S]; field_simp; ring
    have h3 : W = k * (1 / Q) - k := by linarith
    rw [this, h3]; field_simp

end Family

/-- `c` is a guarantee for greedy if it holds for every network, every numbering of the banks,
all external assets and every budget below each amount that makes all banks solvent. -/
def Guarantee (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : Network ι) (rank : ι → ℕ) (e e' x : ι → ℝ) (M : ℝ),
    Function.Injective rank → (∀ i, 0 ≤ e i) → 0 < M →
    (∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, ¬ N.Def (e + y) i) → M < ∑ i, y i) →
    Greedy N rank e M e' → (∀ i, 0 ≤ x i) → ∑ i, x i ≤ M →
    c * (N.liq (e + x) - N.liq e) ≤ N.liq e' - N.liq e

/-- The greatest guarantee for all budgets below systemic solvency is `1 - 1/e`. -/
theorem best_guarantee : IsGreatest {c | Guarantee c} (1 - Real.exp (-1)) := by
  refine ⟨fun ι _ N rank e e' x M _ he _ _ hg hx hM => greedy_ge N rank he hg hx hM, ?_⟩
  intro c hc
  have lim : Filter.Tendsto (fun k : ℕ => 1 - (1 - 1 / (k : ℝ)) ^ k) Filter.atTop
      (nhds (1 - Real.exp (-1))) := by
    refine tendsto_const_nhds.sub ?_
    refine (Real.tendsto_one_add_div_pow_exp (-1)).congr fun k => ?_
    congr 1; ring
  refine ge_of_tendsto lim (Filter.eventually_atTop.2 ⟨2, fun k hk => ?_⟩)
  obtain ⟨hs, e', x, hg, hx, hM, hpos, hle⟩ := family_ratio hk
  have h := hc (B k) (fam hk) (num k) (fun _ => 0) e' x k (num_injective k) (fun _ => le_rfl)
    (by positivity) (fun y hy hd => hs y hy (by
      have : ((fun _ => 0) + y : B k → ℝ) = y := by funext i; simp
      rwa [this] at hd)) hg hx hM.le
  have : ((fun _ => 0) + x : B k → ℝ) = x := by funext i; simp
  rw [this] at h
  exact le_of_mul_le_mul_right (h.trans hle) hpos

/-- The bound `3/4` does not carry over to all budgets below systemic solvency. -/
theorem three_quarters_fails : ¬ Guarantee (3 / 4) := by
  intro h
  have a := best_guarantee.2 h
  have b : (1 : ℝ) / 4 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  linarith

end Bailout

#print axioms Bailout.best_guarantee
#print axioms Bailout.three_quarters_fails
#print axioms Bailout.greedy_exists
#print axioms Bailout.Network.threat_existsUnique
#print axioms Bailout.greedy_unique
#print axioms Bailout.family_ratio
