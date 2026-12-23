import Mathlib
import Fama.ThmJ.BackOptimality

/-!
# N-step Kyle equilibrium: filter step, backward chain, existence, limit objects
(FIDELITY section [AH])  -- see FIDELITY.md for the exact scope.
-/

open MeasureTheory ProbabilityTheory
open Fama.ThmJ.BackOptimality

namespace Fama.ThmJ.KyleEquilibrium

/-! ## Part B: the algebraic equilibrium system -/

/-- Equilibrium data for the `N`-step Kyle model.  `sig i` is the prior (pre-trade) variance
`Σ_i` of the market maker at step `i`, `s i = σ_u² dt_i` the noise variance, `lam` the price-impact
coefficients, `α, δ` the insider's backward value coefficients (`Coeff`: the insider's `β_i =
bet lam α i` is the best response to `lam`), and the Kalman/Bayes relations `filt`, `var`:
`λ_i (β_i² Σ_i + s_i) = β_i Σ_i`, `Σ_{i+1} = Σ_i − λ_i β_i Σ_i`. -/
structure Equil (lam sig α δ s : ℕ → ℝ) (N : ℕ) : Prop where
  coeff : Coeff lam α δ s N
  hs : ∀ i < N, 0 < s i
  hsig : ∀ i ≤ N, 0 < sig i
  filt : ∀ i < N, lam i * (bet lam α i ^ 2 * sig i + s i) = bet lam α i * sig i
  var : ∀ i < N, sig (i+1) = sig i - lam i * bet lam α i * sig i

lemma alpha_nonneg {lam α δ s : ℕ → ℝ} {N : ℕ} (h : Coeff lam α δ s N) :
    ∀ d i, i + d = N → 0 ≤ α i := by
  intro d
  induction d with
  | zero => intro i hi; simp at hi; subst hi; rw [h.hN]
  | succ d ih =>
    intro i hi
    have h1 := ih (i+1) (by omega)
    have h2 := alpha_eq h (i := i) (by omega)
    have h3 := cc_pos h (i := i) (by omega)
    have : 0 ≤ cc lam α i * bet lam α i ^ 2 := by positivity
    linarith

lemma step_exists (k a : ℝ) (hk : 0 < k) (ha : 0 ≤ a) :
    ∃ w : ℝ, 0 < w ∧ a * w < 1 ∧ 2 * w ^ 2 * (1 - a * w) + k * (2 * a * w - 1) = 0 := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨Real.sqrt (k/2), Real.sqrt_pos.2 (by positivity), by simp, ?_⟩
    have := Real.sq_sqrt (show 0 ≤ k/2 by positivity)
    nlinarith
  · set f : ℝ → ℝ := fun w => 2 * w ^ 2 * (1 - a * w) + k * (2 * a * w - 1) with hf
    have hcont : ContinuousOn f (Set.Icc 0 (1/a)) := by
      apply Continuous.continuousOn; rw [hf]; fun_prop
    have hle : (0:ℝ) ≤ 1/a := by positivity
    have f0 : f 0 = -k := by simp [hf]
    have f1 : f (1/a) = k := by
      simp only [hf]; field_simp; ring
    have := intermediate_value_Icc hle hcont (show (0:ℝ) ∈ Set.Icc (f 0) (f (1/a)) from
      ⟨by rw [f0]; linarith, by rw [f1]; linarith⟩)
    obtain ⟨w, ⟨hw0, hw1⟩, hfw⟩ := this
    have hw0' : w ≠ 0 := by rintro rfl; rw [f0] at hfw; linarith
    have hw1' : w ≠ 1/a := by rintro rfl; rw [f1] at hfw; linarith
    have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw0')
    have hwlt : w < 1/a := lt_of_le_of_ne hw1 hw1'
    refine ⟨w, hwpos, ?_, hfw⟩
    rw [lt_div_iff₀ hpos] at hwlt; linarith

lemma step_props {k a w : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hw : 0 < w) (haw : a * w < 1)
    (h : 2 * w ^ 2 * (1 - a * w) + k * (2 * a * w - 1) = 0) :
    0 < 1 - 2 * a * w ∧ 2 * w ^ 2 ≤ k := by
  have hp : 0 < 2 * w ^ 2 * (1 - a * w) := by
    have : 0 < 1 - a * w := by linarith
    positivity
  have h1 : 0 < 1 - 2 * a * w := by
    by_contra hc
    have hc := not_lt.1 hc
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : (k - 2 * w ^ 2) * (1 - 2 * a * w) = 2 * w ^ 2 * (a * w) := by nlinarith
  have h3 : 0 ≤ (k - 2 * w ^ 2) * (1 - 2 * a * w) := by
    rw [h2]; have := mul_nonneg ha hw.le; positivity
  have := nonneg_of_mul_nonneg_left h3 h1
  linarith

/-- prepend a value to a sequence -/
def cons (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun i => Nat.casesOn i x f
@[simp] lemma cons_zero (x : ℝ) (f : ℕ → ℝ) : cons x f 0 = x := rfl
@[simp] lemma cons_succ (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : cons x f (n+1) = f n := rfl
lemma cons_one (x : ℝ) (f : ℕ → ℝ) : cons x f 1 = f 0 := rfl


/-- one new first step in front of an equilibrium chain -/
lemma equil_cons {lam1 sig1 α1 δ1 s : ℕ → ℝ} {N : ℕ}
    (h : Equil lam1 sig1 α1 δ1 (fun i => s (i+1)) N) (hs0 : 0 < s 0) :
    ∃ lam sig α δ : ℕ → ℝ, (∀ i, sig (i+1) = sig1 i) ∧ Equil lam sig α δ s (N+1) := by
  have hk : 0 < sig1 0 / s 0 := div_pos (h.hsig 0 (Nat.zero_le _)) hs0
  set k := sig1 0 / s 0 with hkdef
  set a := α1 0 with hadef
  have ha : 0 ≤ a := alpha_nonneg h.coeff N 0 (by omega)
  obtain ⟨w, hw, haw, hh⟩ := step_exists k a hk ha
  obtain ⟨h1, h2⟩ := step_props hk ha hw haw hh
  have hwk : w ^ 2 < k := by nlinarith
  have hc : 0 < w * (1 - a * w) := mul_pos hw (by linarith)
  set α0 := a + (1 - 2 * a * w) ^ 2 / (4 * (w * (1 - a * w))) with hα0
  set δ0 := δ1 0 + a * w ^ 2 * s 0 with hδ0
  set σ0 := sig1 0 / (1 - w ^ 2 / k) with hσ0
  have hq : 0 < 1 - w ^ 2 / k := by
    have : w ^ 2 / k < 1 := (div_lt_one hk).2 hwk
    linarith
  have hσ0p : 0 < σ0 := div_pos (h.hsig 0 (Nat.zero_le _)) hq
  refine ⟨cons w lam1, cons σ0 sig1, cons α0 α1, cons δ0 δ1, fun i => rfl, ?_⟩
  -- the best response at the new first step
  have hbet0 : bet (cons w lam1) (cons α0 α1) 0 = w / k := by
    have : bet (cons w lam1) (cons α0 α1) 0 = (1 - 2 * a * w) / (2 * (w * (1 - a * w))) := by
      simp [bet, cc, cons_one, hadef]
    rw [this]
    field_simp
    linarith
  have hcoeff : Coeff (cons w lam1) (cons α0 α1) (cons δ0 δ1) s (N+1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h.coeff.hN
    · exact h.coeff.hδN
    · intro i hi
      cases i with
      | zero => simpa using hw
      | succ j => simpa using h.coeff.hlam j (by omega)
    · intro i hi
      cases i with
      | zero => simpa [cons_one, hadef] using haw
      | succ j => simpa using h.coeff.hsoc j (by omega)
    · intro i hi
      cases i with
      | zero => simp [cons_one, hα0, hadef]
      | succ j => simpa using h.coeff.hα j (by omega)
    · intro i hi
      cases i with
      | zero => simp [cons_one, hδ0, hadef]
      | succ j => simpa using h.coeff.hδ j (by omega)
  have hbetS : ∀ j, bet (cons w lam1) (cons α0 α1) (j+1) = bet lam1 α1 j := by
    intro j; simp [bet, cc]
  refine ⟨hcoeff, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact hs0
    | succ j => exact h.hs j (by omega)
  · intro i hi
    cases i with
    | zero => simpa using hσ0p
    | succ j => simpa using h.hsig j (by omega)
  · intro i hi
    cases i with
    | zero =>
      rw [hbet0]
      have hksk : sig1 0 = k * s 0 := by rw [hkdef]; field_simp
      simp only [cons_zero]
      rw [hσ0, hksk]
      have hk0 := hk.ne'
      have hs00 := hs0.ne'
      have hq0 : k - w ^ 2 ≠ 0 := by linarith
      field_simp
      ring
    | succ j =>
      rw [hbetS j]; simpa using h.filt j (by omega)
  · intro i hi
    cases i with
    | zero =>
      rw [hbet0]
      have e1 : cons σ0 sig1 (0+1) = sig1 0 := rfl
      rw [e1]
      simp only [cons_zero, hσ0]
      have hk0 := hk.ne'
      have hq0 : k - w ^ 2 ≠ 0 := by linarith
      have hq1 : 1 - w ^ 2 / k ≠ 0 := hq.ne'
      field_simp
    | succ j =>
      rw [hbetS j]; simpa using h.var j (by omega)

/-- the normalised chain (`Σ_N = 1`) exists for every positive step sequence -/
theorem exists_norm (N : ℕ) : ∀ s : ℕ → ℝ, (∀ i < N, 0 < s i) →
    ∃ lam sig α δ : ℕ → ℝ, sig N = 1 ∧ Equil lam sig α δ s N := by
  induction N with
  | zero =>
    intro s _
    refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, rfl, ?_⟩
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> intro i hi <;> first | omega | simp
  | succ N ih =>
    intro s hs
    obtain ⟨l, g, a, d, hg, he⟩ := ih (fun i => s (i+1)) (fun i hi => hs (i+1) (by omega))
    obtain ⟨l', g', a', d', hg', he'⟩ := equil_cons he (hs 0 (by omega))
    exact ⟨l', g', a', d', by rw [hg', hg], he'⟩


/-! ### scaling: `(λ, Σ, α, δ) ↦ (rλ, r²Σ, α/r, rδ)` -/

lemma bet_scale {lam α δ s : ℕ → ℝ} {N : ℕ} (h : Coeff lam α δ s N) {r : ℝ} (hr : 0 < r)
    {i : ℕ} (hi : i < N) :
    bet (fun j => r * lam j) (fun j => α j / r) i = bet lam α i / r := by
  have hc := cc_pos h hi
  have hc' : lam i * (1 - α (i+1) * lam i) ≠ 0 := hc.ne'
  have h1 : (lam i) ≠ 0 := (h.hlam i hi).ne'
  have h2 : (1 - α (i+1) * lam i) ≠ 0 := by
    have := h.hsoc i hi; linarith
  have hr0 := hr.ne'
  simp only [bet, cc]
  field_simp

lemma equil_scale {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s N) {r : ℝ} (hr : 0 < r) :
    Equil (fun i => r * lam i) (fun i => r ^ 2 * sig i) (fun i => α i / r) (fun i => r * δ i) s N := by
  have hr0 := hr.ne'
  have key : ∀ i < N, 0 < lam i ∧ 0 < 1 - α (i+1) * lam i := fun i hi =>
    ⟨h.coeff.hlam i hi, by have := h.coeff.hsoc i hi; linarith⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.hs, ?_, ?_, ?_⟩
  · simp [h.coeff.hN]
  · simp [h.coeff.hδN]
  · intro i hi; exact mul_pos hr (h.coeff.hlam i hi)
  · intro i hi
    have := h.coeff.hsoc i hi
    calc α (i+1) / r * (r * lam i) = α (i+1) * lam i := by field_simp
      _ < 1 := this
  · intro i hi
    obtain ⟨k1, k2⟩ := key i hi
    have e := h.coeff.hα i hi
    have k2' : (1 - α (i+1) * lam i) ≠ 0 := k2.ne'
    have k1' := k1.ne'
    show α i / r = α (i+1) / r + (1 - 2 * (α (i+1) / r) * (r * lam i)) ^ 2 /
      (4 * (r * lam i * (1 - α (i+1) / r * (r * lam i))))
    rw [e]
    field_simp
  · intro i hi
    have e := h.coeff.hδ i hi
    show r * δ i = r * δ (i+1) + α (i+1) / r * (r * lam i) ^ 2 * s i
    rw [e]; field_simp
  · intro i hi; exact mul_pos (pow_pos hr 2) (h.hsig i hi)
  · intro i hi
    have hb := bet_scale h.coeff hr hi
    have e := h.filt i hi
    show r * lam i * (bet (fun j => r * lam j) (fun j => α j / r) i ^ 2 * (r ^ 2 * sig i) + s i)
      = bet (fun j => r * lam j) (fun j => α j / r) i * (r ^ 2 * sig i)
    rw [hb]
    field_simp
    linear_combination e
  · intro i hi
    have hb := bet_scale h.coeff hr hi
    have e := h.var i hi
    show r ^ 2 * sig (i+1) = r ^ 2 * sig i - r * lam i *
      bet (fun j => r * lam j) (fun j => α j / r) i * (r ^ 2 * sig i)
    rw [hb, e]
    field_simp

/-- **Existence of the `N`-step Kyle equilibrium system** for ANY positive step variances
`s_i = σ_u² dt_i` and ANY prescribed initial variance `Σ₀ > 0` (no symmetry needed). -/
theorem exists_equil (N : ℕ) (s : ℕ → ℝ) (hs : ∀ i < N, 0 < s i) (S0 : ℝ) (hS0 : 0 < S0) :
    ∃ lam sig α δ : ℕ → ℝ, sig 0 = S0 ∧ Equil lam sig α δ s N := by
  obtain ⟨lam, sig, α, δ, hN, h⟩ := exists_norm N s hs
  have hq : 0 < sig 0 := h.hsig 0 (Nat.zero_le _)
  set r := Real.sqrt (S0 / sig 0) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 (div_pos hS0 hq)
  have hr2 : r ^ 2 = S0 / sig 0 := Real.sq_sqrt (div_pos hS0 hq).le
  refine ⟨_, _, _, _, ?_, equil_scale h hrp⟩
  show r ^ 2 * sig 0 = S0
  rw [hr2]; field_simp


/-! ## Structure of the equilibrium: monotonicity, boundedness, the quadratic-variation identity -/

section Props
variable {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s N)
include h

lemma bet_pos {i : ℕ} (hi : i < N) : 0 < bet lam α i := by
  have e := h.filt i hi
  have h1 := h.coeff.hlam i hi
  have h2 := h.hsig i hi.le
  have h3 := h.hs i hi
  by_contra hc
  have hc := not_lt.1 hc
  have : lam i * (bet lam α i ^ 2 * sig i + s i) > 0 := by positivity
  nlinarith

/-- `λ_i s_i = β_i Σ_{i+1}` (the posterior-variance form of the Kyle gain). -/
lemma lam_s {i : ℕ} (hi : i < N) : lam i * s i = bet lam α i * sig (i+1) := by
  rw [h.var i hi]; linear_combination h.filt i hi

lemma alpha_succ_le {i : ℕ} (hi : i < N) : α (i+1) ≤ α i := by
  have := alpha_eq h.coeff hi
  have := cc_pos h.coeff hi
  have : 0 ≤ cc lam α i * bet lam α i ^ 2 := by positivity
  linarith

lemma alpha_nn {i : ℕ} (hi : i ≤ N) : 0 ≤ α i := alpha_nonneg h.coeff (N - i) i (by omega)

lemma two_lam_bet_le {i : ℕ} (hi : i < N) : 2 * lam i * bet lam α i ≤ 1 := by
  have hl := h.coeff.hlam i hi
  have ha := alpha_nn h (i := i+1) hi
  have hs1 := h.coeff.hsoc i hi
  have hpos : 0 < 1 - α (i+1) * lam i := by linarith
  have e : 2 * lam i * bet lam α i * (1 - α (i+1) * lam i) = 1 - 2 * α (i+1) * lam i := by
    have hp' := hpos.ne'
    have hl' := hl.ne'
    have hp2 : 1 - lam i * α (i+1) ≠ 0 := by rw [mul_comm]; exact hp'
    unfold bet cc
    field_simp
  have : 2 * lam i * bet lam α i * (1 - α (i+1) * lam i) ≤ 1 * (1 - α (i+1) * lam i) := by
    rw [e]; nlinarith [mul_nonneg ha hl.le]
  exact le_of_mul_le_mul_right this hpos

lemma sig_succ_lt {i : ℕ} (hi : i < N) : sig (i+1) < sig i := by
  have := h.var i hi
  have := h.hsig i hi.le
  have := h.coeff.hlam i hi
  have := bet_pos h hi
  have : 0 < lam i * bet lam α i * sig i := by positivity
  linarith

lemma sig_half {i : ℕ} (hi : i < N) : sig i ≤ 2 * sig (i+1) := by
  have := h.var i hi
  have := h.hsig i hi.le
  have h2 := two_lam_bet_le h hi
  nlinarith

lemma dsig {i : ℕ} (hi : i < N) :
    (sig i - sig (i+1)) * sig (i+1) = lam i ^ 2 * s i * sig i := by
  have hd : sig i - sig (i+1) = lam i * bet lam α i * sig i := by rw [h.var i hi]; ring
  have e := lam_s h hi
  rw [hd]; linear_combination (-(lam i * sig i)) * e

/-- per-step quadratic-variation sandwich `λ_i² s_i ≤ Σ_i − Σ_{i+1} ≤ 2 λ_i² s_i`. -/
lemma step_qv {i : ℕ} (hi : i < N) :
    lam i ^ 2 * s i ≤ sig i - sig (i+1) ∧ sig i - sig (i+1) ≤ 2 * (lam i ^ 2 * s i) := by
  have hd := dsig h hi
  have p1 := h.hsig i hi.le
  have p2 := h.hsig (i+1) hi
  have lt := sig_succ_lt h hi
  have hh := sig_half h hi
  have hx : 0 ≤ lam i ^ 2 * s i := by have := h.hs i hi; positivity
  constructor
  · have : lam i ^ 2 * s i * sig (i+1) ≤ (sig i - sig (i+1)) * sig (i+1) := by
      rw [hd]; nlinarith
    exact le_of_mul_le_mul_right this p2
  · have : (sig i - sig (i+1)) * sig (i+1) ≤ 2 * (lam i ^ 2 * s i) * sig (i+1) := by
      rw [hd]; nlinarith
    exact le_of_mul_le_mul_right this p2

omit h in
lemma sum_sig_diff (sig : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (sig i - sig (i+1)) = sig 0 - sig n := by
  rw [Finset.sum_range_sub' sig n]

/-- **Discrete Back clock identity (two-sided):** the realised quadratic variation of the price,
`QV = Σ_i λ_i² s_i`, satisfies `(Σ₀−Σ_N)/2 ≤ QV ≤ Σ₀−Σ_N`, with the exact per-step relation
`Σ_i − Σ_{i+1} = λ_i² s_i · Σ_i/Σ_{i+1}`, `1 < Σ_i/Σ_{i+1} ≤ 2`. -/
theorem qv_bounds :
    ∑ i ∈ Finset.range N, lam i ^ 2 * s i ≤ sig 0 - sig N ∧
      sig 0 - sig N ≤ 2 * ∑ i ∈ Finset.range N, lam i ^ 2 * s i := by
  have e := sum_sig_diff sig N
  constructor
  · rw [← e]
    exact Finset.sum_le_sum fun i hi => (step_qv h (Finset.mem_range.1 hi)).1
  · rw [← e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (step_qv h (Finset.mem_range.1 hi)).2

/-- boundedness of the price-impact coefficients: `λ_i² s_i < Σ₀`. -/
lemma lam_sq_lt {i : ℕ} (hi : i < N) : lam i ^ 2 * s i < sig 0 := by
  have h1 := (qv_bounds h).1
  have h2 : lam i ^ 2 * s i ≤ ∑ j ∈ Finset.range N, lam j ^ 2 * s j :=
    Finset.single_le_sum (f := fun j => lam j ^ 2 * s j)
      (fun j hj => by have := h.hs j (Finset.mem_range.1 hj); positivity) (Finset.mem_range.2 hi)
  have := h.hsig N le_rfl
  linarith

/-- Σ is strictly decreasing and the residual variance at the end is positive and `≥ Σ₀/2^N`. -/
lemma sig_lower (n : ℕ) (hn : n ≤ N) : sig 0 / 2 ^ n ≤ sig n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := sig_half h (i := n) (by omega)
    rw [pow_succ, ← div_div]
    have : sig 0 / 2 ^ n / 2 ≤ sig n / 2 := by linarith
    linarith

lemma sig_antitone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : sig j ≤ sig i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact le_trans (sig_succ_lt h (by omega)).le (ih (by omega))

/-- the last step (`α_N = 0`): `Σ_{N-1} = 2 Σ_N`. -/
lemma last_step {n : ℕ} (hN : N = n + 1) : sig n = 2 * sig (n+1) := by
  subst hN
  have hi : n < n + 1 := Nat.lt_succ_self n
  have hl := h.coeff.hlam n hi
  have ha : α (n+1) = 0 := h.coeff.hN
  have e : 2 * lam n * bet lam α n = 1 := by
    unfold bet cc; rw [ha]; field_simp; ring
  have := h.var n hi
  linear_combination (-2) * this + (sig n) * e

/-- the insider's value: `δ₀ = Σ α_{i+1} λ_i² s_i ≥ 0`. -/
lemma delta_sum (n : ℕ) (hn : n ≤ N) :
    δ 0 = δ n + ∑ i ∈ Finset.range n, α (i+1) * lam i ^ 2 * s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h.coeff.hδ n (by omega)
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    linarith

lemma value_nonneg : 0 ≤ δ 0 := by
  rw [delta_sum h N le_rfl, h.coeff.hδN, zero_add]
  exact Finset.sum_nonneg fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have := alpha_nn h (i := i+1) (by omega)
    exact mul_nonneg (mul_nonneg this (sq_nonneg _)) (h.hs i (by omega)).le

end Props

/-- Squeeze for the `N → ∞` clock identity: IF the terminal variances tend to `0` and the step
ratios `Σ_i/Σ_{i+1}` are bounded by `ρ_N → 1`, then `QV_N → Σ₀`.  (Both premises are NOT proved
here; see FIDELITY [AH].) -/
theorem qv_tendsto (S0 : ℝ) (Q ρ S : ℕ → ℝ) (hρ : Filter.Tendsto ρ Filter.atTop (nhds 1))
    (hS : Filter.Tendsto S Filter.atTop (nhds 0)) (hρpos : ∀ N, 0 < ρ N)
    (hup : ∀ N, Q N ≤ S0 - S N) (hlo : ∀ N, S0 - S N ≤ ρ N * Q N) :
    Filter.Tendsto Q Filter.atTop (nhds S0) := by
  have hlow : Filter.Tendsto (fun N => (S0 - S N) / ρ N) Filter.atTop (nhds S0) := by
    have h1 : Filter.Tendsto (fun N => S0 - S N) Filter.atTop (nhds (S0 - 0)) :=
      tendsto_const_nhds.sub hS
    have := Filter.Tendsto.div h1 hρ (by norm_num)
    rw [sub_zero, div_one] at this
    exact this
  have hup' : Filter.Tendsto (fun N => S0 - S N) Filter.atTop (nhds S0) := by
    simpa using (tendsto_const_nhds (x := S0)).sub hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup' (fun N => ?_) hup
  rw [div_le_iff₀ (hρpos N)]; linarith [hlo N]


/-! ## Part A: the Gaussian filter step (market maker's price = posterior mean) -/

section Filter

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Gaussian primitives: `z 0 = v − p₀ ~ N(0,Σ₀)`, `z (i+1) = u_i ~ N(0,s_i)`, all independent
(`iIndepFun`), each with a Gaussian law. -/
structure GModel (P : Measure Ω) where
  z : ℕ → Ω → ℝ
  p0 : ℝ
  S0 : ℝ
  s : ℕ → ℝ
  meas : ∀ j, Measurable (z j)
  ind : iIndepFun z P
  gauss : ∀ j, HasGaussianLaw (z j) P
  mean : ∀ j, ∫ ω, z j ω ∂P = 0
  var0 : ∫ ω, z 0 ω ^ 2 ∂P = S0
  var : ∀ i, ∫ ω, z (i+1) ω ^ 2 ∂P = s i

namespace GModel
variable (G : GModel P)

lemma memLp (j : ℕ) : MemLp (G.z j) 2 P := (G.gauss j).memLp_two

lemma int_mul_ne {j k : ℕ} (h : j ≠ k) : ∫ ω, G.z j ω * G.z k ω ∂P = 0 := by
  have := (G.ind.indepFun h).integral_mul_eq_mul_integral (G.memLp j).aestronglyMeasurable
    (G.memLp k).aestronglyMeasurable
  simpa [Pi.mul_apply, G.mean j] using this

/-- `W` is a linear combination of `z 0 .. z m`. -/
def Lin (m : ℕ) (W : Ω → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, ∀ ω, W ω = ∑ k ∈ Finset.range (m+1), c k * G.z k ω

variable {G}

lemma Lin.add {m : ℕ} {A B : Ω → ℝ} (hA : G.Lin m A) (hB : G.Lin m B) :
    G.Lin m (fun ω => A ω + B ω) := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  refine ⟨fun k => a k + b k, fun ω => ?_⟩
  dsimp only; rw [ha, hb, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

lemma Lin.smul {m : ℕ} {A : Ω → ℝ} (c : ℝ) (hA : G.Lin m A) : G.Lin m (fun ω => c * A ω) := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨fun k => c * a k, fun ω => ?_⟩
  dsimp only; rw [ha, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma Lin.mono {m m' : ℕ} (hm : m ≤ m') {A : Ω → ℝ} (hA : G.Lin m A) : G.Lin m' A := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨fun k => if k ≤ m then a k else 0, fun ω => ?_⟩
  rw [ha]
  have : ∑ k ∈ Finset.range (m'+1), (if k ≤ m then a k else 0) * G.z k ω
      = ∑ k ∈ Finset.range (m+1), (if k ≤ m then a k else 0) * G.z k ω := by
    symm
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k _ hk; simp at hk; simp [show ¬ k ≤ m by omega]
  rw [this]
  exact Finset.sum_congr rfl fun k hk => by
    have : k ≤ m := by simp at hk; omega
    simp [this]

lemma lin_z {m k : ℕ} (hk : k ≤ m) : G.Lin m (G.z k) := by
  refine ⟨fun j => if j = k then 1 else 0, fun ω => ?_⟩
  simp [Finset.sum_ite_eq', Finset.mem_range]; omega

lemma Lin.memLp {m : ℕ} {A : Ω → ℝ} (hA : G.Lin m A) : MemLp A 2 P := by
  obtain ⟨a, ha⟩ := hA
  have : A = fun ω => ∑ k ∈ Finset.range (m+1), a k * G.z k ω := funext ha
  rw [this]
  exact memLp_finsetSum _ fun k _ => (G.memLp k).const_mul _

lemma Lin.int_mul_z {m k : ℕ} {A : Ω → ℝ} (hA : G.Lin m A) (hk : m < k) :
    ∫ ω, A ω * G.z k ω ∂P = 0 := by
  obtain ⟨a, ha⟩ := hA
  have : (fun ω => A ω * G.z k ω) = fun ω => ∑ j ∈ Finset.range (m+1), a j * (G.z j ω * G.z k ω) := by
    funext ω; rw [ha, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, integral_finsetSum]
  · exact Finset.sum_eq_zero fun j hj => by
      rw [integral_const_mul, G.int_mul_ne (by simp at hj; omega), mul_zero]
  · intro j _
    exact (int_mul (G.memLp j) (G.memLp k)).const_mul _

lemma Lin.int_zero {m : ℕ} {A : Ω → ℝ} (hA : G.Lin m A) : ∫ ω, A ω ∂P = 0 := by
  obtain ⟨a, ha⟩ := hA
  have : A = fun ω => ∑ k ∈ Finset.range (m+1), a k * G.z k ω := funext ha
  rw [this, integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, G.mean j, mul_zero]
  · intro j _; exact ((G.memLp j).const_mul _).integrable (by norm_num)

variable (G)

/-- the market maker's pricing error `e_i = v − p_i` under `x_i = β_i e_i`, `p_{i+1}=p_i+λ_i y_i`. -/
noncomputable def err (bet lam : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0 => G.z 0
  | i+1 => fun ω => err bet lam i ω - lam i * (bet i * err bet lam i ω + G.z (i+1) ω)

/-- the order flow `y_i = x_i + u_i`. -/
noncomputable def ob (bet lam : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ := bet i * G.err bet lam i ω + G.z (i+1) ω

variable {G}
variable {bet lam : ℕ → ℝ}

lemma err_lin (i : ℕ) : G.Lin i (G.err bet lam i) := by
  induction i with
  | zero => exact lin_z le_rfl
  | succ i ih =>
    have h1 : G.Lin (i+1) (G.err bet lam i) := ih.mono (Nat.le_succ i)
    have h2 : G.Lin (i+1) (fun ω => bet i * G.err bet lam i ω + G.z (i+1) ω) :=
      (h1.smul _).add (lin_z le_rfl)
    have := h1.add (h2.smul (-lam i))
    have e : G.err bet lam (i+1) = fun ω => G.err bet lam i ω +
        (-lam i) * (bet i * G.err bet lam i ω + G.z (i+1) ω) := by
      funext ω; show G.err bet lam i ω - lam i * _ = _; ring
    rw [e]; exact this


lemma ob_lin (i : ℕ) : G.Lin (i+1) (G.ob bet lam i) :=
  (((err_lin (G := G) (bet := bet) (lam := lam) i).mono (Nat.le_succ i)).smul (bet i)).add
    (lin_z le_rfl)

lemma err_memLp (i : ℕ) : MemLp (G.err bet lam i) 2 P := (err_lin i).memLp
lemma ob_memLp (i : ℕ) : MemLp (G.ob bet lam i) 2 P := (ob_lin i).memLp

omit [IsProbabilityMeasure P] in
lemma err_succ (i : ℕ) (ω : Ω) :
    G.err bet lam (i+1) ω = G.err bet lam i ω - lam i * G.ob bet lam i ω := rfl

/-- `∫ (a A + b B) C = a ∫ A C + b ∫ B C` for `L²` functions. -/
lemma ip_lin2 {A B C : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P)
    (a b : ℝ) :
    ∫ ω, (a * A ω + b * B ω) * C ω ∂P = a * ∫ ω, A ω * C ω ∂P + b * ∫ ω, B ω * C ω ∂P := by
  have h1 : Integrable (fun ω => a * (A ω * C ω)) P := (int_mul hA hC).const_mul a
  have h2 : Integrable (fun ω => b * (B ω * C ω)) P := (int_mul hB hC).const_mul b
  have : (fun ω => (a * A ω + b * B ω) * C ω) = fun ω => a * (A ω * C ω) + b * (B ω * C ω) := by
    funext ω; ring
  rw [this, integral_add h1 h2, integral_const_mul, integral_const_mul]

lemma ip_comm (A C : Ω → ℝ) : ∫ ω, C ω * A ω ∂P = ∫ ω, A ω * C ω ∂P := by
  congr 1; funext ω; ring

/-- Orthogonality/variance invariant: `E e_i² = Σ_i`, `E e_i y_j = 0` for `j < i`. -/
theorem inv (sig : ℕ → ℝ) (N : ℕ) (h0 : sig 0 = G.S0)
    (hfilt : ∀ i < N, lam i * (bet i ^ 2 * sig i + G.s i) = bet i * sig i)
    (hvar : ∀ i < N, sig (i+1) = sig i - lam i * bet i * sig i) :
    ∀ i ≤ N, ∫ ω, G.err bet lam i ω ^ 2 ∂P = sig i ∧
      ∀ j < i, ∫ ω, G.err bet lam i ω * G.ob bet lam j ω ∂P = 0 := by
  intro i
  induction i with
  | zero => intro _; refine ⟨by simpa [GModel.err, h0] using G.var0, fun j hj => absurd hj (by omega)⟩
  | succ i ih =>
    intro hi
    obtain ⟨ihv, iho⟩ := ih (by omega)
    have he := err_memLp (G := G) (bet := bet) (lam := lam) i
    have hy := ob_memLp (G := G) (bet := bet) (lam := lam) i
    have hz := G.memLp (i+1)
    have hLe := err_lin (G := G) (bet := bet) (lam := lam) i
    have e_u : ∫ ω, G.err bet lam i ω * G.z (i+1) ω ∂P = 0 := hLe.int_mul_z (by omega)
    have e_u' : ∫ ω, G.z (i+1) ω * G.err bet lam i ω ∂P = 0 := by rw [ip_comm]; exact e_u
    have ob_left : ∀ {C : Ω → ℝ}, MemLp C 2 P → ∫ ω, G.ob bet lam i ω * C ω ∂P =
        bet i * ∫ ω, G.err bet lam i ω * C ω ∂P + ∫ ω, G.z (i+1) ω * C ω ∂P := by
      intro C hC
      have := ip_lin2 he hz hC (bet i) 1
      simp only [one_mul] at this
      exact this
    have succ_left : ∀ {C : Ω → ℝ}, MemLp C 2 P → ∫ ω, G.err bet lam (i+1) ω * C ω ∂P =
        ∫ ω, G.err bet lam i ω * C ω ∂P - lam i * ∫ ω, G.ob bet lam i ω * C ω ∂P := by
      intro C hC
      have := ip_lin2 he hy hC 1 (-lam i)
      simp only [one_mul] at this
      have e : (fun ω => G.err bet lam (i+1) ω * C ω) =
          fun ω => (G.err bet lam i ω + -lam i * G.ob bet lam i ω) * C ω := by
        funext ω; rw [err_succ]; ring
      rw [e, this]; ring
    have hA : ∫ ω, G.err bet lam i ω * G.err bet lam i ω ∂P = sig i := by
      rw [← ihv]; congr 1; funext ω; ring
    have hB : ∫ ω, G.err bet lam i ω * G.ob bet lam i ω ∂P = bet i * sig i := by
      have := ob_left he
      rw [ip_comm] at this
      rw [this, hA, e_u']; ring
    have hzz : ∫ ω, G.z (i+1) ω * G.z (i+1) ω ∂P = G.s i := by
      rw [← G.var i]; congr 1; funext ω; ring
    have hyz : ∫ ω, G.ob bet lam i ω * G.z (i+1) ω ∂P = G.s i := by
      rw [ob_left hz, e_u, hzz]; ring
    have hC : ∫ ω, G.ob bet lam i ω * G.ob bet lam i ω ∂P = bet i ^ 2 * sig i + G.s i := by
      rw [ob_left hy, hB, ip_comm, hyz]; ring
    have hlam := hfilt i (by omega)
    have hv := hvar i (by omega)
    have hAe : ∫ ω, G.err bet lam (i+1) ω * G.err bet lam i ω ∂P = sig i - lam i * (bet i * sig i) := by
      rw [succ_left he, hA, ip_comm, hB]
    have hBe : ∫ ω, G.err bet lam (i+1) ω * G.ob bet lam i ω ∂P = 0 := by
      rw [succ_left hy, hB, hC]; linear_combination (-1 : ℝ) * hlam
    refine ⟨?_, ?_⟩
    · have hsq : ∫ ω, G.err bet lam (i+1) ω ^ 2 ∂P =
          ∫ ω, G.err bet lam (i+1) ω * G.err bet lam (i+1) ω ∂P := by
        congr 1; funext ω; ring
      have h2 := succ_left (C := G.err bet lam (i+1)) (err_memLp (i+1))
      rw [hsq, h2, ip_comm, hAe, ip_comm, hBe]
      rw [hv]; ring
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · have hyj := ob_memLp (G := G) (bet := bet) (lam := lam) j
        have h1 : ∫ ω, G.z (i+1) ω * G.ob bet lam j ω ∂P = 0 := by
          rw [ip_comm]
          exact ((ob_lin (G := G) (bet := bet) (lam := lam) j).mono (m' := i) (by omega)).int_mul_z (by omega)
        rw [succ_left hyj, iho j hj, ob_left hyj, iho j hj, h1]; ring
      · subst hj; exact hBe

/-- the vector `(z_0..z_m)` is jointly Gaussian (independent Gaussian components). -/
lemma hasGaussian_z (m : ℕ) : HasGaussianLaw (fun ω (k : Fin (m+1)) => G.z k ω) P :=
  (G.ind.precomp (g := fun k : Fin (m+1) => (k : ℕ)) Fin.val_injective).hasGaussianLaw
    (fun k => G.gauss k)

/-- finitely many linear combinations of `z_0..z_m` form a Gaussian vector. -/
lemma hasGaussian_pair (m : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (hX : ∀ i, G.Lin m (X i)) (hY : ∀ j, G.Lin m (Y j)) :
    HasGaussianLaw (fun ω => ((fun i => X i ω), (fun j => Y j ω))) P := by
  choose cX hcX using hX
  choose cY hcY using hY
  let f : (Fin (m+1) → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) :=
    LinearMap.prod
      (LinearMap.pi fun i => ∑ k : Fin (m+1), cX i k • LinearMap.proj k)
      (LinearMap.pi fun j => ∑ k : Fin (m+1), cY j k • LinearMap.proj k)
  let L : (Fin (m+1) → ℝ) →L[ℝ] (ι → ℝ) × (κ → ℝ) := LinearMap.toContinuousLinearMap f
  have := (hasGaussian_z (G := G) m).map_fun L
  have hfun : (fun ω => ((fun i => X i ω), (fun j => Y j ω))) =
      fun ω => L (fun k : Fin (m+1) => G.z k ω) := by
    funext ω
    have e : ∀ (c : ℕ → ℝ), ∑ k ∈ Finset.range (m+1), c k * G.z k ω =
        ∑ k : Fin (m+1), c k * G.z k ω := fun c =>
      (Fin.sum_univ_eq_sum_range (fun k => c k * G.z k ω) (m+1)).symm
    refine Prod.ext ?_ ?_
    · funext i
      show X i ω = _
      rw [hcX i ω, e]
      simp [L, f, LinearMap.sum_apply, mul_comm]
    · funext j
      show Y j ω = _
      rw [hcY j ω, e]
      simp [L, f, LinearMap.sum_apply, mul_comm]
  rw [hfun]; exact this

/-- the observed order-flow history `(y_0,…,y_{n-1})`. -/
noncomputable def hist (bet lam : ℕ → ℝ) (n : ℕ) : Ω → (Fin n → ℝ) :=
  fun ω j => G.ob bet lam j ω

/-- the market maker's information `σ(y_0,…,y_{n-1})`. -/
noncomputable def info (bet lam : ℕ → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (G.hist bet lam n) inferInstance

lemma err_measurable (i : ℕ) : Measurable (G.err bet lam i) := by
  induction i with
  | zero => exact G.meas 0
  | succ i ih =>
    have : G.err bet lam (i+1) = fun ω => G.err bet lam i ω - lam i * (bet i * G.err bet lam i ω + G.z (i+1) ω) := rfl
    rw [this]
    exact ih.sub ((ih.const_mul _ |>.add (G.meas _)).const_mul _)

lemma ob_measurable (i : ℕ) : Measurable (G.ob bet lam i) :=
  ((err_measurable (G := G) (bet := bet) (lam := lam) i).const_mul _).add (G.meas _)

lemma info_le (n : ℕ) : G.info bet lam n ≤ m0 := by
  apply (MeasurableSpace.comap_le_iff_le_map).2
  have : Measurable (G.hist bet lam n) :=
    measurable_pi_iff.2 fun j => ob_measurable j
  exact this

/-- **Independence step (Gaussian conditioning).**  Under the Kalman/Bayes relations the pricing
error `e_n = v − p_n` is independent of the order-flow history `(y_0,…,y_{n-1})`. -/
theorem indep_err (sig : ℕ → ℝ) (N : ℕ) (h0 : sig 0 = G.S0)
    (hfilt : ∀ i < N, lam i * (bet i ^ 2 * sig i + G.s i) = bet i * sig i)
    (hvar : ∀ i < N, sig (i+1) = sig i - lam i * bet i * sig i) {n : ℕ} (hn : n ≤ N) :
    IndepFun (G.err bet lam n) (G.hist bet lam n) P := by
  have hinv := (inv sig N h0 hfilt hvar n hn).2
  have hG := hasGaussian_pair (G := G) n (ι := Unit) (κ := Fin n)
    (fun _ => G.err bet lam n) (fun j => G.ob bet lam j) (fun _ => err_lin n)
    (fun j => (ob_lin (G := G) (bet := bet) (lam := lam) j).mono (by omega))
  have := HasGaussianLaw.indepFun_of_covariance_eval hG (fun _ j => by
    rw [covariance_eq_sub (err_memLp n) (ob_memLp j.1)]
    have h1 : P[G.err bet lam n * G.ob bet lam j.1] = 0 := hinv j.1 j.2
    rw [h1]
    have h2 : P[G.err bet lam n] = 0 := (err_lin n).int_zero
    rw [h2]; ring)
  exact this.comp (measurable_pi_apply ()) measurable_id

lemma p_eq (n : ℕ) (ω : Ω) :
    G.p0 + G.z 0 ω - G.err bet lam n ω = G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω := by
  induction n with
  | zero => simp [GModel.err]
  | succ n ih =>
    rw [Finset.sum_range_succ, err_succ]; linarith

/-- **Filter step**: the market maker's price `p_n = p₀ + Σ_{j<n} λ_j y_j` is the posterior mean
`E[v | y_0,…,y_{n-1}]` (a.s.), and the posterior variance is `Σ_n`. -/
theorem posterior_mean (sig : ℕ → ℝ) (N : ℕ) (h0 : sig 0 = G.S0)
    (hfilt : ∀ i < N, lam i * (bet i ^ 2 * sig i + G.s i) = bet i * sig i)
    (hvar : ∀ i < N, sig (i+1) = sig i - lam i * bet i * sig i) {n : ℕ} (hn : n ≤ N) :
    P[fun ω => G.p0 + G.z 0 ω | G.info bet lam n]
      =ᵐ[P] fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω := by
  have hI := indep_err sig N h0 hfilt hvar hn
  have hle := info_le (G := G) (bet := bet) (lam := lam) n
  have hle1 : MeasurableSpace.comap (G.err bet lam n) inferInstance ≤ m0 :=
    (err_measurable n).comap_le
  have hmeas : Measurable[G.info bet lam n]
      (fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω) := by
    have hY : Measurable[G.info bet lam n] (G.hist bet lam n) := comap_measurable _
    have : (fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω) =
        fun ω => G.p0 + ∑ j : Fin n, lam j * G.hist bet lam n ω j := by
      funext ω
      rw [← Fin.sum_univ_eq_sum_range (fun j => lam j * G.ob bet lam j ω) n]
      rfl
    rw [this]
    have hφ : Measurable (fun y : Fin n → ℝ => G.p0 + ∑ j : Fin n, lam j * y j) := by fun_prop
    exact hφ.comp hY
  have hpi : Integrable (fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω) P := by
    have hs : Integrable (fun ω => ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω) P :=
      integrable_finsetSum (Finset.range n) (f := fun j ω => lam j * G.ob bet lam j ω)
        fun j _ => ((ob_memLp j).const_mul _).integrable (by norm_num)
    exact (integrable_const _).add hs
  have hei : Integrable (G.err bet lam n) P := (err_memLp n).integrable (by norm_num)
  have hv : (fun ω => G.p0 + G.z 0 ω) = (fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω)
      + G.err bet lam n := by
    funext ω; simp only [Pi.add_apply]; rw [← p_eq n ω]; ring
  rw [hv]
  have h1 := condExp_add hpi hei (G.info bet lam n)
  have h2 : P[G.err bet lam n | G.info bet lam n] =ᵐ[P] fun _ => P[G.err bet lam n] :=
    condExp_indep_eq hle1 hle (comap_measurable _ |>.stronglyMeasurable) hI
  have h3 : P[fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω | G.info bet lam n]
      = fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob bet lam j ω :=
    condExp_of_stronglyMeasurable hle hmeas.stronglyMeasurable hpi
  filter_upwards [h1, h2] with ω a b
  rw [a]; simp only [Pi.add_apply]; rw [b, h3, (err_lin n).int_zero]; simp

/-- the natural filtration of the primitives -/
noncomputable def fil (G : GModel P) : Filtration ℕ m0 :=
  Filtration.natural G.z (fun j => (G.meas j).stronglyMeasurable)

lemma comap_le_fil (j i : ℕ) (h : j ≤ i) :
    MeasurableSpace.comap (G.z j) inferInstance ≤ G.fil i := by
  show _ ≤ ⨆ k ≤ i, MeasurableSpace.comap (G.z k) inferInstance
  exact le_iSup₂_of_le j h le_rfl

/-- the AF-model (`BackOptimality.Model`) built from the Gaussian primitives: `v = p₀ + z₀`,
`u_i = z_{i+1}`. -/
noncomputable def toModel (G : GModel P) : Model P G.fil where
  v := fun ω => G.p0 + G.z 0 ω
  p0 := fun _ => G.p0
  u := fun i => G.z (i+1)
  s := G.s
  hv := (memLp_const _).add (G.memLp 0)
  hv_m := measurable_const.add ((comap_measurable (G.z 0)).mono (comap_le_fil 0 0 le_rfl) le_rfl)
  hp0 := memLp_const _
  hp0_m := measurable_const
  hu := fun i => G.memLp (i+1)
  hu_m := fun i => (comap_measurable (G.z (i+1))).mono (comap_le_fil (i+1) (i+1) le_rfl) le_rfl
  hu_ind := fun i => by
    have h1 : ∀ j, MeasurableSpace.comap (G.z j) inferInstance ≤ m0 := fun j => (G.meas j).comap_le
    have hd : Disjoint ({i+1} : Set ℕ) {j | j ≤ i} := by
      rw [Set.disjoint_left]; intro a ha hb; simp at ha hb; omega
    have := indep_iSup_of_disjoint h1 G.ind hd
    simpa [iSup_singleton, Set.mem_setOf_eq, fil, Filtration.natural] using this
  hu_mean := fun i => G.mean (i+1)
  hu_var := fun i => G.var i

lemma linPrice_eq (lam α : ℕ → ℝ) (i : ℕ) (ω : Ω) :
    linPrice G.toModel lam α i ω =
      G.p0 + G.z 0 ω - G.err (Fama.ThmJ.BackOptimality.bet lam α) lam i ω := by
  induction i with
  | zero => simp [linPrice, GModel.err, toModel]
  | succ i ih =>
    have e : linPrice G.toModel lam α (i+1) ω = linPrice G.toModel lam α i ω +
        lam i * (Fama.ThmJ.BackOptimality.bet lam α i *
          (G.toModel.v ω - linPrice G.toModel lam α i ω) + G.toModel.u i ω) := rfl
    rw [e, ih, err_succ]
    simp only [toModel, GModel.ob]
    ring

end GModel

/-- the two halves of a Kyle equilibrium, stated for given equilibrium coefficients. -/
def KyleEqm (G : GModel P) (lam sig α δ : ℕ → ℝ) (N : ℕ) : Prop :=
    (∀ n ≤ N,
      P[G.toModel.v | G.info (bet lam α) lam n] =ᵐ[P] linPrice G.toModel lam α n ∧
      ∫ ω, (G.toModel.v ω - linPrice G.toModel lam α n ω) ^ 2 ∂P = sig n ∧
      IndepFun (fun ω => G.toModel.v ω - linPrice G.toModel lam α n ω)
        (G.hist (bet lam α) lam n) P) ∧
    (∀ x, Adm G.toModel x →
      ∫ ω, profit G.toModel lam x N ω ∂P ≤ α 0 * G.S0 + δ 0) ∧
    ∫ ω, profit G.toModel lam (linStrat G.toModel lam α) N ω ∂P = α 0 * G.S0 + δ 0 ∧
    (∀ x, Adm G.toModel x →
      (∫ ω, profit G.toModel lam x N ω ∂P = α 0 * G.S0 + δ 0 ↔
        ∀ i < N, x i =ᵐ[P] fun ω => bet lam α i *
          (G.toModel.v ω - price G.toModel lam x i ω)))

/-- **The `N`-step Kyle equilibrium (both halves).**  Let `Equil` hold (the algebraic Kyle system:
insider best response `β_i = bet λ α`, backward chain `Coeff`, Kalman gain `λ_i(β_i²Σ_i+s_i)=β_iΣ_i`,
posterior variance `Σ_{i+1}=Σ_i−λ_iβ_iΣ_i`) with `Σ_0` the prior variance of `v`.  Then
(A) *pricing = posterior mean*: for the insider's linear strategy `x_i = β_i(v−p_i)`, the price
`p_n` is a.s. `E[v | y_0,…,y_{n−1}]`, the pricing error `v − p_n` is independent of the order-flow
history and has variance `Σ_n` (market-maker efficiency / zero expected profit conditional on
public information); (B) *strategy optimal*: against this pricing rule the linear strategy maximises
the insider's expected profit over all admissible strategies (value `V₀ = α₀Σ₀+δ₀`), uniquely. -/
theorem kyle_equilibrium (G : GModel P) {lam sig α δ : ℕ → ℝ} {N : ℕ}
    (hE : Equil lam sig α δ G.s N) (h0 : sig 0 = G.S0) : KyleEqm G lam sig α δ N := by
  have hS : ∫ ω, (G.toModel.v ω - G.toModel.p0 ω) ^ 2 ∂P = G.S0 := by
    have : (fun ω => (G.toModel.v ω - G.toModel.p0 ω) ^ 2) = fun ω => G.z 0 ω ^ 2 := by
      funext ω; simp [GModel.toModel]
    rw [this]; exact G.var0
  have hcoeff : Coeff lam α δ G.toModel.s N := hE.coeff
  have herr : ∀ n ω, G.toModel.v ω - linPrice G.toModel lam α n ω =
      G.err (bet lam α) lam n ω := by
    intro n ω
    rw [GModel.linPrice_eq]; simp [GModel.toModel]
  unfold KyleEqm
  refine ⟨fun n hn => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · have hm := GModel.posterior_mean (G := G) (bet := bet lam α) (lam := lam) sig N h0
      hE.filt hE.var hn
    have hlin : linPrice G.toModel lam α n =
        fun ω => G.p0 + ∑ j ∈ Finset.range n, lam j * G.ob (bet lam α) lam j ω := by
      funext ω; rw [GModel.linPrice_eq, GModel.p_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlin]; exact hm
    · have : (fun ω => (G.toModel.v ω - linPrice G.toModel lam α n ω) ^ 2) =
          fun ω => G.err (bet lam α) lam n ω ^ 2 := by funext ω; rw [herr]
      rw [this]; exact (GModel.inv sig N h0 hE.filt hE.var n hn).1
    · have : (fun ω => G.toModel.v ω - linPrice G.toModel lam α n ω) = G.err (bet lam α) lam n := by
        funext ω; exact herr n ω
      rw [this]; exact GModel.indep_err sig N h0 hE.filt hE.var hn
  · have := profit_le G.toModel hcoeff hx
    rwa [hS] at this
  · have := linear_optimal G.toModel hcoeff
    rwa [hS] at this
  · have := optimal_iff_linear G.toModel hcoeff hx
    rwa [hS] at this

/-- **Existence of the Kyle equilibrium** for the Gaussian `N`-step model with arbitrary positive
step variances: both halves hold for the constructed coefficients (no symmetry assumption). -/
theorem exists_kyle_equilibrium (G : GModel P) (N : ℕ) (hs : ∀ i < N, 0 < G.s i)
    (hS0 : 0 < G.S0) :
    ∃ lam sig α δ : ℕ → ℝ, sig 0 = G.S0 ∧ Equil lam sig α δ G.s N ∧ KyleEqm G lam sig α δ N := by
  obtain ⟨lam, sig, α, δ, h0, hE⟩ := exists_equil N G.s hs G.S0 hS0
  exact ⟨lam, sig, α, δ, h0, hE, kyle_equilibrium G hE h0⟩

end Filter

/-! ## Closed forms and the equal-step case -/

section Closed
variable {lam sig α δ s : ℕ → ℝ} {N : ℕ}

/-- the Kalman gain is derived, not assumed: `λ_i = β_iΣ_i/(β_i²Σ_i+s_i)`. -/
lemma lam_eq_gain (h : Equil lam sig α δ s N) {i : ℕ} (hi : i < N) :
    lam i = bet lam α i * sig i / (bet lam α i ^ 2 * sig i + s i) := by
  have hp : 0 < bet lam α i ^ 2 * sig i + s i := by
    have := h.hsig i hi.le; have := h.hs i hi; positivity
  rw [eq_div_iff hp.ne']
  linear_combination h.filt i hi

/-- one trading round (Kyle 1985, `N = 1`): `λ² = Σ₀/(4s)`, `Σ₁ = Σ₀/2`, `α₀ = 1/(4λ)`,
hence the insider's value is `α₀Σ₀ = Σ₀/(4λ) = ½ √(Σ₀ s)`. -/
lemma one_step (h : Equil lam sig α δ s 1) :
    4 * lam 0 ^ 2 * s 0 = sig 0 ∧ sig 1 = sig 0 / 2 ∧ α 0 = 1 / (4 * lam 0) := by
  have h0 : (0:ℕ) < 1 := Nat.one_pos
  have hl := h.coeff.hlam 0 h0
  have hN : α 1 = 0 := h.coeff.hN
  have hb : bet lam α 0 = 1 / (2 * lam 0) := by unfold bet cc; rw [hN]; field_simp; ring
  have hls := lam_s h h0
  have ls := last_step h (n := 0) rfl
  have hs1 : sig 1 = sig 0 / 2 := by linarith
  refine ⟨?_, hs1, ?_⟩
  · rw [hb, hs1] at hls
    field_simp at hls
    linarith
  · have := h.coeff.hα 0 h0
    rw [hN] at this
    rw [this]; field_simp; ring

/-- Equal steps `s_i = τ`: the realised price quadratic variation per unit of `τ`:
`(Σ₀−Σ_N)/(2τ) ≤ Σ_i λ_i² ≤ (Σ₀−Σ_N)/τ`. -/
lemma equal_step_qv (h : Equil lam sig α δ s N) {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) :
    (sig 0 - sig N) / (2 * τ) ≤ ∑ i ∈ Finset.range N, lam i ^ 2 ∧
      ∑ i ∈ Finset.range N, lam i ^ 2 ≤ (sig 0 - sig N) / τ := by
  have hq := qv_bounds h
  have : ∑ i ∈ Finset.range N, lam i ^ 2 * s i = τ * ∑ i ∈ Finset.range N, lam i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hs i (Finset.mem_range.1 hi)]; ring
  rw [this] at hq
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [hq.2]
  · rw [le_div_iff₀ hτ]; nlinarith [hq.1]

end Closed

end Fama.ThmJ.KyleEquilibrium
