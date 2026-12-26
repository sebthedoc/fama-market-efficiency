import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Probability and supermartingale lemmas for Dindo–Massari (2020) Theorem 2 (`γ = 1/100`)

Self-contained finite-tree optional stopping, Hoeffding's lemma, Azuma–Hoeffding, and reverse
Fatou lemma for `NoAlmostSureWOCRN` (zero `sorry`, zero new axioms).
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-- All binary histories of exact length `T`. -/
def historiesOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | T + 1 =>
    (historiesOfLen T).flatMap (fun h => [h ++ [true], h ++ [false]])

/-- Expected value of `f : List Bool → ℝ` over the fair coin tree at horizon `T`. -/
noncomputable def fairExpect : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | T + 1, f =>
    fairExpect T (fun h => (1 / 2 : ℝ) * f (h ++ [true]) + (1 / 2 : ℝ) * f (h ++ [false]))

/-! ### 1. Reverse Fatou lemma for `NoAlmostSureWOCRN` -/

/-- If `E : ℕ → Set Ω` is a sequence of measurable sets with `(μ (E n)).toReal → 1` under a
probability measure `μ`, then `μ {ω | ∃ᶠ n, ω ∈ E n} = 1`. -/
theorem reverse_fatou_limsup_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    (hlim : Filter.Tendsto (fun n => (μ (E n)).toReal) Filter.atTop (nhds 1)) :
    μ {ω : Ω | ∃ᶠ n in Filter.atTop, ω ∈ E n} = 1 := by
  have hmem : {ω : Ω | ∃ᶠ n in Filter.atTop, ω ∈ E n} = ⋂ N : ℕ, ⋃ n ≥ N, E n := by
    ext ω
    simp [Filter.frequently_atTop]
  rw [hmem]
  have h_le : μ (⋂ N : ℕ, ⋃ n ≥ N, E n) ≤ 1 := by
    calc μ (⋂ N : ℕ, ⋃ n ≥ N, E n) ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  have h_ge : (1 : ENNReal) ≤ μ (⋂ N : ℕ, ⋃ n ≥ N, E n) := by
    have h_each : ∀ N : ℕ, μ (⋃ n ≥ N, E n) = 1 := by
      intro N
      have h1 : μ (⋃ n ≥ N, E n) ≤ 1 :=
        (MeasureTheory.measure_mono (Set.subset_univ _)).trans MeasureTheory.measure_univ.le
      have h2 : (1 : ENNReal) ≤ μ (⋃ n ≥ N, E n) := by
        have h_enn : Filter.Tendsto (fun n => μ (E n)) Filter.atTop (nhds 1) := by
          have hfin : ∀ n, μ (E n) ≠ ⊤ := fun n =>
            (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _))
              (by simp : μ Set.univ < ⊤)).ne
          have ht := ENNReal.tendsto_ofReal hlim
          rw [ENNReal.ofReal_one] at ht
          exact ht.congr (fun n => ENNReal.ofReal_toReal (hfin n))
        exact le_of_tendsto h_enn (Filter.eventually_atTop.mpr ⟨N, fun n hn =>
          MeasureTheory.measure_mono (fun ω hω => Set.mem_iUnion₂.mpr ⟨n, hn, hω⟩)⟩)
      exact le_antisymm h1 h2
    have hcompl_zero : μ (⋂ N : ℕ, ⋃ n ≥ N, E n)ᶜ = 0 := by
      rw [Set.compl_iInter]
      refine MeasureTheory.measure_iUnion_null (fun N => ?_)
      have hmU : MeasurableSet (⋃ n ≥ N, E n) :=
        MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => hE n))
      rw [MeasureTheory.measure_compl hmU (MeasureTheory.measure_ne_top μ _),
          MeasureTheory.measure_univ, h_each N, tsub_self]
    have hcov : (⋂ N : ℕ, ⋃ n ≥ N, E n) ∪ (⋂ N : ℕ, ⋃ n ≥ N, E n)ᶜ = Set.univ :=
      Set.union_compl_self _
    have hm := MeasureTheory.measure_union_le (μ := μ)
      (⋂ N : ℕ, ⋃ n ≥ N, E n) (⋂ N : ℕ, ⋃ n ≥ N, E n)ᶜ
    rw [hcov, MeasureTheory.measure_univ, hcompl_zero, add_zero] at hm
    exact hm
  exact le_antisymm h_le h_ge

/-! ### 2. Finite-horizon optional stopping on the fair binary tree -/

/-- Monotonicity of `fairExpect`. -/
theorem fairExpect_mono : ∀ (T : ℕ) {f g : List Bool → ℝ},
    (∀ h, h.length = T → f h ≤ g h) → fairExpect T f ≤ fairExpect T g
  | 0, f, g, hfg => hfg [] rfl
  | T + 1, f, g, hfg => by
    apply fairExpect_mono T
    intro h hh
    have h1 := hfg (h ++ [true]) (by simp [hh])
    have h2 := hfg (h ++ [false]) (by simp [hh])
    linarith

/-- Linearity: `fairExpect T (fun h => c * f h) = c * fairExpect T f`. -/
theorem fairExpect_const_mul : ∀ (T : ℕ) (c : ℝ) (f : List Bool → ℝ),
    fairExpect T (fun h => c * f h) = c * fairExpect T f
  | 0, _, _ => rfl
  | T + 1, c, f => by
    simp only [fairExpect]
    have heq : (fun h => (1 / 2 : ℝ) * (c * f (h ++ [true])) + (1 / 2 : ℝ) * (c * f (h ++ [false]))) =
        (fun h => c * ((1 / 2 : ℝ) * f (h ++ [true]) + (1 / 2 : ℝ) * f (h ++ [false]))) := by
      funext h; ring
    rw [heq, fairExpect_const_mul T c]

/-- Supermartingale property for `fairExpect`: if `M` satisfies the one-step supermartingale
inequality at every node, then `fairExpect T M ≤ M []` for all `T : ℕ`. -/
theorem fairExpect_supermartingale (M : List Bool → ℝ)
    (hsub : ∀ h, (1 / 2 : ℝ) * M (h ++ [true]) + (1 / 2 : ℝ) * M (h ++ [false]) ≤ M h) :
    ∀ T : ℕ, fairExpect T M ≤ M []
  | 0 => le_rfl
  | T + 1 => by
    have hmono : fairExpect T (fun h => (1 / 2 : ℝ) * M (h ++ [true]) + (1 / 2 : ℝ) * M (h ++ [false])) ≤
        fairExpect T M :=
      fairExpect_mono T (fun h _ => hsub h)
    exact hmono.trans (fairExpect_supermartingale M hsub T)

/-- Exit-probability bound from a nonnegative supermartingale `M`: if `M ≥ 0` everywhere and
`M h ≥ B > 0` on the exit event `bad h`, then `fairExpect T (1_{bad}) ≤ M [] / B`. -/
theorem fairExpect_exit_bound (M : List Bool → ℝ) (bad : List Bool → Prop) [DecidablePred bad]
    {B : ℝ} (hB : 0 < B)
    (hM_nn : ∀ h, 0 ≤ M h)
    (hM_bad : ∀ h, bad h → B ≤ M h)
    (hsub : ∀ h, (1 / 2 : ℝ) * M (h ++ [true]) + (1 / 2 : ℝ) * M (h ++ [false]) ≤ M h)
    (T : ℕ) :
    fairExpect T (fun h => if bad h then (1 : ℝ) else 0) ≤ M [] / B := by
  have h1 : fairExpect T (fun h => B * (if bad h then (1 : ℝ) else 0)) ≤ fairExpect T M := by
    apply fairExpect_mono T
    intro h _
    by_cases hb : bad h
    · simpa [hb] using hM_bad h hb
    · simpa [hb] using hM_nn h
  rw [fairExpect_const_mul T B] at h1
  have h2 : B * fairExpect T (fun h => if bad h then (1 : ℝ) else 0) ≤ M [] :=
    h1.trans (fairExpect_supermartingale M hsub T)
  exact (le_div_iff₀' hB).mpr h2

/-! ### 3. Hoeffding's lemma (`cosh x ≤ exp(x²/2)`) and Azuma–Hoeffding -/

/-- For all `x : ℝ`, `(1/2) * (exp x + exp (-x)) ≤ exp (x^2 / 2)`. -/
theorem cosh_le_exp_half_sq (x : ℝ) :
    (1 / 2 : ℝ) * Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) ≤ Real.exp (x ^ 2 / 2) := by
  -- Use symmetry: WLOG x ≥ 0. Differentiate f(x) = exp(x^2/2) - (exp x + exp(-x))/2:
  -- actually compare power series term by term: x^(2k)/(2k)! ≤ (x^2/2)^k / k!
  -- since (2k)! ≥ 2^k * k!.
  have hsym : ∀ y : ℝ, 0 ≤ y →
      (1 / 2 : ℝ) * Real.exp y + (1 / 2 : ℝ) * Real.exp (-y) ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    have hfac : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (2 * k).factorial := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          change (2 * k + 2).factorial = _
          rw [Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hstep]
        have : 2 ^ (k + 1) * (k + 1).factorial = (2 * k + 2) * (2 ^ k * k.factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
        rw [this]
        have h1 : 2 * k + 2 ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
        nlinarith
    have hsum1 : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    have hsum2 : HasSum (fun n : ℕ => (-y) ^ n / (n.factorial : ℝ)) (Real.exp (-y)) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    have hsum_avg : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (y ^ n + (-y) ^ n) / (n.factorial : ℝ))
        ((1 / 2 : ℝ) * Real.exp y + (1 / 2 : ℝ) * Real.exp (-y)) := by
      have := (hsum1.mul_left (1 / 2 : ℝ)).add (hsum2.mul_left (1 / 2 : ℝ))
      convert this using 1
      ext n; ring
    have hsum_even : HasSum (fun k : ℕ => y ^ (2 * k) / ((2 * k).factorial : ℝ))
        ((1 / 2 : ℝ) * Real.exp y + (1 / 2 : ℝ) * Real.exp (-y)) := by
      have hterm : ∀ n : ℕ, (if Even n then y ^ n / (n.factorial : ℝ) else 0) =
          (1 / 2 : ℝ) * (y ^ n + (-y) ^ n) / (n.factorial : ℝ) := by
        intro n
        by_cases he : Even n
        · simp [he, Even.neg_pow he]; ring
        · have ho : Odd n := Nat.not_even_iff_odd.mp he
          simp [he, Odd.neg_pow ho]
      have hsum_if : HasSum (fun n : ℕ => if Even n then y ^ n / (n.factorial : ℝ) else 0)
          ((1 / 2 : ℝ) * Real.exp y + (1 / 2 : ℝ) * Real.exp (-y)) :=
        hsum_avg.congr_fun hterm
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
        intro a b h; dsimp at h; omega
      have hzero : ∀ n ∉ Set.range (fun k : ℕ => 2 * k),
          (if Even n then y ^ n / (n.factorial : ℝ) else 0) = 0 := by
        intro n hn
        have hnot : ¬ Even n := by
          intro ⟨k, hk⟩
          exact hn ⟨k, by dsimp; omega⟩
        simp [hnot]
      have hcomp := (hinj.hasSum_iff (f := fun n : ℕ => if Even n then y ^ n / (n.factorial : ℝ) else 0) hzero).mpr hsum_if
      exact hcomp.congr_fun (fun k => by simp [Function.comp])
    have hsum_rhs : HasSum (fun k : ℕ => (y ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (y ^ 2 / 2)) := by
      simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
    exact hasSum_le (fun k => by
      have hnum : (y ^ 2 / 2) ^ k = y ^ (2 * k) / (2 : ℝ) ^ k := by
        rw [div_pow, ← pow_mul]
      rw [hnum, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hf := hfac k
      have hfR : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
        exact_mod_cast hf
      exact hfR) hsum_even hsum_rhs
  by_cases hx : 0 ≤ x
  · exact hsym x hx
  · push Not at hx
    have := hsym (-x) (by linarith)
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    rw [neg_neg, hsq] at this
    linarith

/-- Symmetric two-point Hoeffding bound: if `|a| ≤ B`, then
`(1/2) * exp(λ a) + (1/2) * exp(-λ a) ≤ exp(λ² B² / 2)`. -/
theorem two_point_mgf_bound {lam a B : ℝ} (ha : |a| ≤ B) :
    (1 / 2 : ℝ) * Real.exp (lam * a) + (1 / 2 : ℝ) * Real.exp (lam * (-a)) ≤
    Real.exp (lam ^ 2 * B ^ 2 / 2) := by
  have h1 := cosh_le_exp_half_sq (lam * a)
  have hsq : (lam * a) ^ 2 ≤ lam ^ 2 * B ^ 2 := by
    rw [mul_pow, ← sq_abs a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)
  have h2 : Real.exp ((lam * a) ^ 2 / 2) ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  simpa [mul_neg] using h1.trans h2

/-- Finite-horizon Azuma–Hoeffding MGF bound on the fair binary tree: for any adapted increment
`d : List Bool → ℝ` with zero conditional mean `d (h ++ [true]) + d (h ++ [false]) = 0` and
`|d (h ++ [true])| ≤ B`, writing `sumInc T h` for the cumulative sum of `d`, we have
`fairExpect T (fun h => exp (lam * sumInc h)) ≤ exp (T * lam^2 * B^2 / 2)`. -/
theorem fairExpect_azuma_mgf (d : List Bool → ℝ) (B lam : ℝ)
    (hmean : ∀ h, d (h ++ [true]) + d (h ++ [false]) = 0)
    (hbound : ∀ h, |d (h ++ [true])| ≤ B) :
    let sumInc : List Bool → ℝ := fun h =>
      (List.range h.length).foldl (fun acc t => acc + d (h.take (t + 1))) 0
    ∀ T : ℕ, fairExpect T (fun h => Real.exp (lam * sumInc h)) ≤
      Real.exp ((T : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := by
  intro sumInc T
  have hstep : ∀ (h : List Bool) (s : Bool), sumInc (h ++ [s]) = sumInc h + d (h ++ [s]) := by
    intro h s
    dsimp [sumInc]
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have htake_last : (h ++ [s]).take (h.length + 1) = h ++ [s] := by
      rw [List.take_of_length_le (by simp)]
    have htake_prev : ∀ t ∈ List.range h.length, (h ++ [s]).take (t + 1) = h.take (t + 1) := by
      intro t ht
      have ht' : t + 1 ≤ h.length := by
        rw [List.mem_range] at ht; omega
      exact List.take_append_of_le_length ht'
    have hfold_eq :
        (List.range h.length).foldl (fun acc t => acc + d ((h ++ [s]).take (t + 1))) 0 =
        (List.range h.length).foldl (fun acc t => acc + d (h.take (t + 1))) 0 := by
      apply List.foldl_ext
      intro acc t ht
      rw [htake_prev t ht]
    rw [hfold_eq, htake_last]
  induction T with
  | zero => simp [fairExpect, sumInc]
  | succ T ih =>
    simp only [fairExpect]
    have hle : fairExpect T (fun h =>
        (1 / 2 : ℝ) * Real.exp (lam * sumInc (h ++ [true])) +
        (1 / 2 : ℝ) * Real.exp (lam * sumInc (h ++ [false]))) ≤
      fairExpect T (fun h =>
        Real.exp (lam ^ 2 * B ^ 2 / 2) * Real.exp (lam * sumInc h)) := by
      apply fairExpect_mono T
      intro h _
      rw [hstep h true, hstep h false]
      have hd_neg : d (h ++ [false]) = -d (h ++ [true]) := by linarith [hmean h]
      rw [hd_neg, mul_add, mul_add, Real.exp_add, Real.exp_add]
      have hmgf := two_point_mgf_bound (lam := lam) (a := d (h ++ [true])) (B := B) (hbound h)
      have hpos : 0 < Real.exp (lam * sumInc h) := Real.exp_pos _
      calc (1 / 2 : ℝ) * (Real.exp (lam * sumInc h) * Real.exp (lam * d (h ++ [true]))) +
           (1 / 2 : ℝ) * (Real.exp (lam * sumInc h) * Real.exp (lam * -d (h ++ [true])))
          = ((1 / 2 : ℝ) * Real.exp (lam * d (h ++ [true])) +
             (1 / 2 : ℝ) * Real.exp (lam * -d (h ++ [true]))) * Real.exp (lam * sumInc h) := by ring
        _ ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) * Real.exp (lam * sumInc h) :=
            mul_le_mul_of_nonneg_right hmgf hpos.le
    rw [fairExpect_const_mul T (Real.exp (lam ^ 2 * B ^ 2 / 2))] at hle
    calc fairExpect T (fun h =>
          (1 / 2 : ℝ) * Real.exp (lam * sumInc (h ++ [true])) +
          (1 / 2 : ℝ) * Real.exp (lam * sumInc (h ++ [false])))
        ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) * fairExpect T (fun h => Real.exp (lam * sumInc h)) := hle
      _ ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) * Real.exp ((T : ℝ) * (lam ^ 2 * B ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((T + 1 : ℕ) : ℝ) * (lam ^ 2 * B ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

end DindoMassariLowRRA
