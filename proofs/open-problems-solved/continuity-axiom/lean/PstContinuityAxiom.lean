import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The continuity axiom of Pomatto, Strack and Tamuz is not needed

Theorem 1 of the paper proof: on the class of experiments with all moments of the log-likelihood
ratios finite, for any finite number `n + 1` of states, a cost with values in `[0,∞)` that is
invariant under Blackwell equivalence, additive over independent experiments and linear in
dilution is a log-likelihood-ratio cost with nonnegative weights. The converse is included.

What to hold against the paper (all near the end, Part E):
* `PST.Experiment`     the class of experiments: signal space, one probability for each state,
                       mutual absolute continuity, all moments finite;
* `Experiment.law`     the law of the log-likelihood ratios under state 0. Blackwell equivalence is
                       expressed as equality of these laws, the standard characterisation;
* `Experiment.prod`, `Experiment.dil`   independent product and dilution;
* `PST.CostAxioms`     the axioms, without continuity;
* `PST.llrCost`        the sum over `i ≠ j` of `β i j * D(μ_i ‖ μ_j)`;
* `PST.continuity_axiom_redundant`      the theorem.

Order of the proof. A: affine in mixtures (Step 1). B: extension to all masses without Riesz's
theorem. B2: the values on atoms, by the Chinese remainder theorem in a group algebra instead of
smoothing (Step 4). C: the measures as a commutative semiring. D: bounded, then all experiments
(Steps 3 and 5). E: the printed form.
-/

open scoped NNReal
namespace PST

/-! ## Part A. Step 1 in an abstract commutative semiring -/
section StepOne
variable {A Θ : Type*} [CommSemiring A] [Algebra ℝ≥0 A] [IsCancelAdd A]

/-- An element all of whose total masses are one. -/
def IsExp (χ : Θ → A →ₐ[ℝ≥0] ℝ≥0) (m : A) : Prop := ∀ i, χ i m = 1

/-- The axioms of a cost, on the elements of total mass one. -/
structure IsCost (χ : Θ → A →ₐ[ℝ≥0] ℝ≥0) (C : A → ℝ) : Prop where
  nonneg : ∀ m, IsExp χ m → 0 ≤ C m
  mul : ∀ m m', IsExp χ m → IsExp χ m' → C (m * m') = C m + C m'
  dil : ∀ (α : ℝ≥0) m, α ≤ 1 → IsExp χ m →
    C (algebraMap ℝ≥0 A (1 - α) + algebraMap ℝ≥0 A α * m) = α * C m

/-- `a` is a part of `b`. -/
def Part (a b : A) : Prop := ∃ y, b = a + y

omit [Algebra ℝ≥0 A] [IsCancelAdd A] in
lemma Part.trans {a b c : A} (h : Part a b) (h' : Part b c) : Part a c := by
  obtain ⟨y, rfl⟩ := h; obtain ⟨z, rfl⟩ := h'; exact ⟨y + z, by ring⟩
omit [Algebra ℝ≥0 A] [IsCancelAdd A] in
lemma Part.mul {a b : A} (h : Part a b) (c : A) : Part (c * a) (c * b) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨c * y, by ring⟩
omit [IsCancelAdd A] in
lemma Part.scal {a b : ℝ≥0} (h : a ≤ b) (c : A) :
    Part (algebraMap ℝ≥0 A a * c) (algebraMap ℝ≥0 A b * c) := by
  obtain ⟨y, rfl⟩ := exists_add_of_le h
  exact ⟨algebraMap ℝ≥0 A y * c, by rw [map_add]; ring⟩

omit [IsCancelAdd A] in
lemma chi_alg (χ : Θ → A →ₐ[ℝ≥0] ℝ≥0) (i : Θ) (c : ℝ≥0) : χ i (algebraMap ℝ≥0 A c) = c := by
  simp

variable {χ : Θ → A →ₐ[ℝ≥0] ℝ≥0} {C : A → ℝ}

omit [IsCancelAdd A] in
lemma IsCost.odds (hC : IsCost χ C) (x : ℝ≥0) {m : A} (hm : IsExp χ m) :
    C (algebraMap ℝ≥0 A (1 + x)⁻¹ * (1 + algebraMap ℝ≥0 A x * m)) = x / (1 + x) * C m := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have hle : x * (1 + x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (by simp) (by positivity)
  have h2 : 1 - x * (1 + x)⁻¹ = (1 + x)⁻¹ := by
    rw [tsub_eq_iff_eq_add_of_le hle]; field_simp
  have := hC.dil (x * (1 + x)⁻¹) m hle hm
  rw [h2, map_mul] at this
  rw [show algebraMap ℝ≥0 A (1 + x)⁻¹ * (1 + algebraMap ℝ≥0 A x * m) =
    algebraMap ℝ≥0 A (1 + x)⁻¹ + algebraMap ℝ≥0 A x * algebraMap ℝ≥0 A (1 + x)⁻¹ * m by ring, this]
  push_cast; ring

omit [IsCancelAdd A] in
lemma isExp_odds (x : ℝ≥0) {m : A} (hm : IsExp χ m) :
    IsExp χ (algebraMap ℝ≥0 A (1 + x)⁻¹ * (1 + algebraMap ℝ≥0 A x * m)) := by
  intro i
  have h1 : (1 + x) ≠ 0 := by positivity
  rw [map_mul, map_add, map_mul, hm i, chi_alg, chi_alg, map_one, mul_one, inv_mul_cancel₀ h1]

/-- The key factorisation, unnormalised. -/
lemma key_factor {μ ν G ρ : A} {s t x : ℝ≥0} (hx : x ≤ 1 / 4)
    (κ : A) (hκ : κ = algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν)
    (hG : G = 1 + algebraMap ℝ≥0 A (x ^ 2) * (κ ^ 2 * G))
    (hρ : ρ = 1 + algebraMap ℝ≥0 A (1 / 2) * (κ * ρ)) :
    ∃ Y, (1 + algebraMap ℝ≥0 A x * κ) * Y =
      ((1 + algebraMap ℝ≥0 A (s * x) * μ) * (1 + algebraMap ℝ≥0 A (t * x) * ν)) *
        (1 + algebraMap ℝ≥0 A (32 * x ^ 3) * ρ) := by
  set a := algebraMap ℝ≥0 A with ha
  have h2 : a 2 * a (1 / 2) = 1 := by rw [← map_mul]; norm_num
  have one_le : Part 1 ρ := ⟨_, hρ⟩
  have kr : Part (κ * ρ) (a 2 * ρ) := by
    refine ⟨a 2, ?_⟩
    calc a 2 * ρ = a 2 * (1 + a (1/2) * (κ * ρ)) := by rw [← hρ]
      _ = a 2 + (a 2 * a (1/2)) * (κ * ρ) := by ring
      _ = _ := by rw [h2]; ring
  have k2r : Part (κ ^ 2 * ρ) (a 4 * ρ) := by
    have h := (kr.mul κ).trans (b := κ * (a 2 * ρ)) (c := a 4 * ρ) (by
      have := kr.mul (a 2)
      have e : a 4 = a 2 * a 2 := by rw [← map_mul]; norm_num
      rw [e]; convert this using 1 <;> ring)
    convert h using 1; ring
  have k3r : Part (κ ^ 3 * ρ) (a 8 * ρ) := by
    have h := (k2r.mul κ).trans (b := κ * (a 4 * ρ)) (c := a 8 * ρ) (by
      have := kr.mul (a 4)
      have e : a 8 = a 4 * a 2 := by rw [← map_mul]; norm_num
      rw [e]; convert this using 1 <;> ring)
    convert h using 1; ring
  -- G ρ ≤ 2 ρ
  have Gr : Part (G * ρ) (a 2 * ρ) := by
    have h1 : Part (a (x^2) * (κ ^ 2 * ρ)) (a (1/2) * ρ) := by
      refine (k2r.mul (a (x^2))).trans ?_
      have : x ^ 2 * 4 ≤ 1 / 2 := by
        have : x ^ 2 ≤ (1/4) ^ 2 := by gcongr
        calc x ^ 2 * 4 ≤ (1/4)^2 * 4 := by gcongr
          _ ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
      have h := Part.scal (A := A) this ρ
      rw [map_mul] at h
      convert h using 1; simp only [ha]; ring
    obtain ⟨y, hy⟩ := h1.mul G
    have e1 : G * ρ = ρ + a (x^2) * (κ ^ 2 * G) * ρ := by
      conv_lhs => rw [hG]
      ring
    have half : ∀ z : A, z = a (1/2) * z + a (1/2) * z := by
      intro z
      have : a (1/2) + a (1/2) = 1 := by rw [← map_add]; norm_num
      calc z = (a (1/2) + a (1/2)) * z := by rw [this, one_mul]
        _ = _ := by ring
    have e2 : a (1/2) * (G * ρ) + (a (1/2) * (G * ρ) + y) = a (1/2) * (G * ρ) + ρ := by
      calc _ = (a (1/2) * (G * ρ) + a (1/2) * (G * ρ)) + y := by ring
        _ = G * ρ + y := by rw [← half]
        _ = ρ + (G * (a (x^2) * (κ ^ 2 * ρ)) + y) := by rw [e1]; ring
        _ = ρ + G * (a (1/2) * ρ) := by rw [hy]
        _ = _ := by ring
    have e3 := add_left_cancel e2
    refine ⟨a 2 * y, ?_⟩
    calc a 2 * ρ = a 2 * (a (1/2) * (G * ρ) + y) := by rw [e3]
      _ = (a 2 * a (1/2)) * (G * ρ) + a 2 * y := by ring
      _ = _ := by rw [h2, one_mul]
  set w := 32 * x ^ 3 with hw
  have hw1 : w ≤ 1 := by
    calc w ≤ 32 * (1/4) ^ 3 := by rw [hw]; gcongr
      _ ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  set R := 1 + a w * ρ with hR
  have Rr : Part R (a 2 * ρ) := by
    obtain ⟨y, hy⟩ := one_le
    obtain ⟨z, hz⟩ := Part.scal (A := A) hw1 ρ
    refine ⟨y + z, ?_⟩
    have e : a 2 = 1 + 1 := by rw [← map_one a, ← map_add]; norm_num
    rw [map_one, one_mul] at hz
    calc a 2 * ρ = ρ + ρ := by rw [e]; ring
      _ = (1 + y) + (a w * ρ + z) := by rw [← hy, ← hz]
      _ = _ := by rw [hR]; ring
  have mn : Part (a (s * t) * (μ * ν)) (κ ^ 2) := by
    refine ⟨(a s * μ)^2 + a (s*t) * (μ * ν) + (a t * ν)^2, ?_⟩
    rw [hκ, map_mul]; ring
  -- the negative part is at most `w ρ`
  have hB : Part (a (x^3) * (κ * G * R) * (a (s * t) * (μ * ν))) (a w * ρ) := by
    refine (mn.mul _).trans ?_
    have h1 := Rr.mul (a (x^3) * κ^3 * G)
    have h3 := Gr.mul (a (x^3) * κ^3 * a 2)
    have h4 := k3r.mul (a (x^3) * a 2 * a 2)
    have e : a w = a (x^3) * a 2 * a 2 * a 8 := by
      rw [← map_mul, ← map_mul, ← map_mul, hw]; congr 1; ring
    have h1' : Part (a (x^3) * (κ * G * R) * κ^2) (a (x^3) * κ^3 * a 2 * (G * ρ)) := by
      convert h1 using 1 <;> ring
    have h3' : Part (a (x^3) * κ^3 * a 2 * (G * ρ)) (a (x^3) * a 2 * a 2 * (κ^3 * ρ)) := by
      convert h3 using 1; ring
    refine h1'.trans (h3'.trans ?_)
    rw [e]; convert h4 using 1; ring
  obtain ⟨y, hy⟩ := hB
  set B := a (x^3) * (κ * G * R) * (a (s * t) * (μ * ν)) with hBdef
  refine ⟨1 + y + a (x^2) * (a (s*t) * (μ * ν)) * (G * R), ?_⟩
  have hRB : R = B + (1 + y) := by rw [hR, hy]; ring
  have hp : (1 + a (s * x) * μ) * (1 + a (t * x) * ν) =
      1 + a x * κ + a (x^2) * (a (s*t) * (μ * ν)) := by
    rw [hκ]; simp only [map_mul, map_pow]; ring
  rw [hp]
  have GG : G * R = R + a (x^2) * (κ^2 * G) * R := by
    conv_lhs => rw [hG]
    ring
  apply add_left_cancel (a := (1 + a x * κ) * B)
  calc (1 + a x * κ) * B + (1 + a x * κ) * (1 + y + a (x^2) * (a (s*t) * (μ * ν)) * (G * R))
      = (1 + a x * κ) * (B + (1 + y)) + (1 + a x * κ) * (a (x^2) * (a (s*t) * (μ * ν)) * (G * R)) := by
        ring
    _ = (1 + a x * κ) * R + a (x^2) * (a (s*t) * (μ * ν)) * (G * R)
          + a x * κ * (a (x^2) * (a (s*t) * (μ * ν)) * (G * R)) := by rw [← hRB]; ring
    _ = (1 + a x * κ) * R + a (x^2) * (a (s*t) * (μ * ν)) * (R + a (x^2) * (κ^2 * G) * R)
          + a x * κ * (a (x^2) * (a (s*t) * (μ * ν)) * (G * R)) := by rw [← GG]
    _ = _ := by rw [hBdef]; simp only [map_pow]; ring

/-- Geometric series exist: a geometric random number of repetitions is an experiment. -/
def HasGeom (χ : Θ → A →ₐ[ℝ≥0] ℝ≥0) : Prop :=
  ∀ κ, IsExp χ κ → ∀ c : ℝ≥0, c < 1 → ∃ g, g = 1 + algebraMap ℝ≥0 A c * (κ * g)

omit [IsCancelAdd A] in
lemma isExp_mix {μ ν : A} (hμ : IsExp χ μ) (hν : IsExp χ ν) {s t : ℝ≥0} (hst : s + t = 1) :
    IsExp χ (algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν) := by
  intro i; rw [map_add, map_mul, map_mul, hμ i, hν i, chi_alg, chi_alg, mul_one, mul_one, hst]

omit [IsCancelAdd A] in
lemma IsExp.mul {μ ν : A} (hμ : IsExp χ μ) (hν : IsExp χ ν) : IsExp χ (μ * ν) := by
  intro i; rw [map_mul, hμ i, hν i, mul_one]

lemma cost_convex (hC : IsCost χ C) (hg : HasGeom χ) {μ ν : A} (hμ : IsExp χ μ) (hν : IsExp χ ν)
    {s t : ℝ≥0} (hst : s + t = 1) :
    C (algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν) ≤ s * C μ + t * C ν := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν := ⟨_, rfl⟩
  have eκ : IsExp χ κ := hκ ▸ isExp_mix hμ hν hst
  rw [← hκ]
  obtain ⟨ρ, hρ⟩ := hg κ eκ (1/2) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  have mρ : ∀ i, χ i ρ = 2 := by
    intro i
    have h := congrArg (χ i) hρ
    rw [map_add, map_mul, map_mul, eκ i, chi_alg, map_one, one_mul] at h
    have h' := congrArg NNReal.toReal h
    push_cast at h'
    apply NNReal.coe_injective; push_cast; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = algebraMap ℝ≥0 A (1/2) * ρ := ⟨_, rfl⟩
  have er : IsExp χ r := by intro i; rw [hr, map_mul, mρ, chi_alg]; norm_num
  have hρr : ρ = algebraMap ℝ≥0 A 2 * r := by
    rw [hr, ← mul_assoc, ← map_mul]; norm_num
  have main : ∀ x : ℝ≥0, 0 < x → x ≤ 1/4 →
      C κ ≤ (1 + x) * (s * C μ + t * C ν + 64 * x ^ 2 * C r) := by
    intro x hx0 hx
    have hx2 : x ^ 2 < 1 := by
      calc x ^ 2 ≤ (1/4)^2 := by gcongr
        _ < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    obtain ⟨G, hG⟩ := hg (κ^2) (by rw [pow_two]; exact eκ.mul eκ) _ hx2
    obtain ⟨Y, hY⟩ := key_factor hx κ hκ hG hρ
    set a := algebraMap ℝ≥0 A with ha
    set M := a (1 + x)⁻¹ * (1 + a x * κ) with hM
    set P1 := a (1 + s * x)⁻¹ * (1 + a (s * x) * μ) with hP1
    set P2 := a (1 + t * x)⁻¹ * (1 + a (t * x) * ν) with hP2
    set Q := a (1 + 64 * x^3)⁻¹ * (1 + a (64 * x^3) * r) with hQ
    set Y' := a ((1+x) * (1 + s * x)⁻¹ * (1 + t * x)⁻¹ * (1 + 64 * x^3)⁻¹) * Y with hY'
    have eM : IsExp χ M := isExp_odds x eκ
    have e1 : IsExp χ P1 := isExp_odds _ hμ
    have e2 : IsExp χ P2 := isExp_odds _ hν
    have eQ : IsExp χ Q := isExp_odds _ er
    have id : M * Y' = P1 * P2 * Q := by
      have c1 : a (1 + x)⁻¹ * a (1 + x) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      have c2 : a (32 * x^3) * ρ = a (64 * x^3) * r := by
        rw [hρr, ← mul_assoc, ← map_mul]; congr 2; ring
      rw [c2] at hY
      calc M * Y' = (a (1 + x)⁻¹ * a (1 + x)) *
            (a (1 + s * x)⁻¹ * a (1 + t * x)⁻¹ * a (1 + 64 * x^3)⁻¹) * ((1 + a x * κ) * Y) := by
              rw [hM, hY']; simp only [map_mul]; ring
        _ = _ := by rw [c1, hY, hP1, hP2, hQ]; ring
    have eY : IsExp χ Y' := by
      intro i
      have := congrArg (χ i) id
      rw [map_mul, eM i, one_mul, (e1.mul e2).mul eQ i] at this
      exact this
    have hc := congrArg C id
    rw [hC.mul _ _ eM eY, hC.mul _ _ (e1.mul e2) eQ, hC.mul _ _ e1 e2, hC.odds x eκ,
      hC.odds _ hμ, hC.odds _ hν, hC.odds _ er] at hc
    push_cast at hc
    have y0 := hC.nonneg _ eY
    have m0 := hC.nonneg _ hμ
    have n0 := hC.nonneg _ hν
    have r0 := hC.nonneg _ er
    have xp : (0:ℝ) < x := by exact_mod_cast hx0
    have bd : ∀ u c : ℝ, 0 ≤ u → 0 ≤ c → u / (1 + u) * c ≤ u * c := by
      intro u c hu hc
      apply mul_le_mul_of_nonneg_right _ hc
      exact div_le_self hu (by linarith)
    have b1 := bd (s * x) (C μ) (by positivity) m0
    have b2 := bd (t * x) (C ν) (by positivity) n0
    have b3 := bd (64 * x^3) (C r) (by positivity) r0
    have : x / (1 + x) * C κ ≤ x * (s * C μ + t * C ν + 64 * x^2 * C r) := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at this
    have h5 : (x:ℝ) * C κ ≤ x * ((1 + x) * (s * C μ + t * C ν + 64 * x^2 * C r)) := by
      linarith
    exact le_of_mul_le_mul_left h5 xp
  -- let x tend to zero
  have lim : Filter.Tendsto (fun x : ℝ => (1 + x) * (s * C μ + t * C ν + 64 * x ^ 2 * C r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (s * C μ + t * C ν)) := by
    have : Continuous (fun x : ℝ => (1 + x) * (s * C μ + t * C ν + 64 * x ^ 2 * C r)) := by
      fun_prop
    have h := this.tendsto 0
    simp only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with x hx
  lift x to ℝ≥0 using hx.1.le
  exact main x (by exact_mod_cast hx.1) (by
    rw [← NNReal.coe_le_coe]; push_cast; exact hx.2.le)

/-- Step 1: the cost is affine in mixtures. -/
theorem cost_affine (hC : IsCost χ C) (hg : HasGeom χ) {μ ν : A} (hμ : IsExp χ μ)
    (hν : IsExp χ ν) {s t : ℝ≥0} (hst : s + t = 1) :
    C (algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν) = s * C μ + t * C ν := by
  refine le_antisymm (cost_convex hC hg hμ hν hst) ?_
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν := ⟨_, rfl⟩
  have eκ : IsExp χ κ := hκ ▸ isExp_mix hμ hν hst
  rw [← hκ]
  have main : ∀ x : ℝ≥0, 0 < x → s * C μ + t * C ν ≤ C κ + x * (s * t * C (μ * ν)) := by
    intro x hx0
    set a := algebraMap ℝ≥0 A with ha
    set D := (1 + s * x) * (1 + t * x) with hD
    have hD0 : D ≠ 0 := by rw [hD]; positivity
    set M := a (1 + x)⁻¹ * (1 + a x * κ) with hM
    set P1 := a (1 + s * x)⁻¹ * (1 + a (s * x) * μ) with hP1
    set P2 := a (1 + t * x)⁻¹ * (1 + a (t * x) * ν) with hP2
    have eM : IsExp χ M := isExp_odds x eκ
    have e1 : IsExp χ P1 := isExp_odds _ hμ
    have e2 : IsExp χ P2 := isExp_odds _ hν
    have hDe : D = 1 + x + s * t * x^2 := by
      calc D = 1 + (s + t) * x + s * t * x^2 := by rw [hD]; ring
        _ = _ := by rw [hst]; ring
    have w1 : (1 + x) * D⁻¹ + s * t * x^2 * D⁻¹ = 1 := by
      rw [← add_mul, ← hDe, mul_inv_cancel₀ hD0]
    have id : P1 * P2 = a ((1 + x) * D⁻¹) * M + a (s * t * x^2 * D⁻¹) * (μ * ν) := by
      have c1 : a (1 + x)⁻¹ * a (1 + x) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      calc P1 * P2 = a D⁻¹ * ((1 + a (s*x) * μ) * (1 + a (t*x) * ν)) := by
            have : a D⁻¹ = a (1 + s * x)⁻¹ * a (1 + t * x)⁻¹ := by rw [hD, mul_inv, map_mul]
            rw [hP1, hP2, this]; ring
        _ = a D⁻¹ * (1 + a x * κ + a (s*t*x^2) * (μ*ν)) := by
            congr 1; rw [hκ]; simp only [map_mul, map_pow]; ring
        _ = (a (1 + x)⁻¹ * a (1 + x)) * (a D⁻¹ * (1 + a x * κ)) + a D⁻¹ * (a (s*t*x^2) * (μ*ν)) := by
            rw [c1]; ring
        _ = _ := by rw [hM]; simp only [map_mul]; ring
    have hc := cost_convex hC hg eM (hμ.mul hν) w1
    rw [← ha, ← id, hC.mul _ _ e1 e2, hC.odds _ hμ, hC.odds _ hν, hC.odds _ eκ] at hc
    have m0 := hC.nonneg _ hμ
    have n0 := hC.nonneg _ hν
    have xp : (0:ℝ) < x := by exact_mod_cast hx0
    have sp : (0:ℝ) ≤ s := s.2
    have tp : (0:ℝ) ≤ t := t.2
    have hDr : (D:ℝ) = (1 + s * x) * (1 + t * x) := by rw [hD]; push_cast; ring
    have Dp : (0:ℝ) < D := by rw [hDr]; positivity
    push_cast at hc
    have h1 : (s * x / (1 + s * x) * C μ + t * x / (1 + t * x) * C ν) * D =
        x * (s * (1 + t * x) * C μ + t * (1 + s * x) * C ν) := by
      rw [hDr]; have : (1 + (s:ℝ) * x) ≠ 0 := by positivity
      have : (1 + (t:ℝ) * x) ≠ 0 := by positivity
      field_simp
    have h2 : ((1 + x) * (D:ℝ)⁻¹ * (x / (1 + x) * C κ) + s * t * x ^ 2 * (D:ℝ)⁻¹ * C (μ * ν)) * D
        = x * (C κ + x * (s * t * C (μ * ν))) := by
      have : (1 + (x:ℝ)) ≠ 0 := by positivity
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hc Dp.le
    rw [h1, h2] at h3
    have h4 := le_of_mul_le_mul_left h3 xp
    have : 0 ≤ s * (t * x) * C μ + t * (s * x) * C ν := by positivity
    linarith
  have lim : Filter.Tendsto (fun x : ℝ => C κ + x * (s * t * C (μ * ν)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C κ)) := by
    have : Continuous (fun x : ℝ => C κ + x * (s * t * C (μ * ν))) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact main ⟨x, (Set.mem_Ioi.1 hx).le⟩ (NNReal.coe_lt_coe.1 hx)

end StepOne

/-! ## Part B. Extension of the cost to all masses, and its values on atoms -/
section Extension
variable {A Θ : Type*} [CommSemiring A] [Algebra ℝ≥0 A] [Fintype Θ] [DecidableEq Θ]
  {χ : Θ → A →ₐ[ℝ≥0] ℝ≥0} {C : A → ℝ}

/-- What the extended cost `Ch` satisfies. -/
structure IsExt (χ : Θ → A →ₐ[ℝ≥0] ℝ≥0) (C Ch : A → ℝ) (k : ℝ) : Prop where
  add : ∀ z z', Ch (z + z') = Ch z + Ch z'
  smul : ∀ (c : ℝ≥0) z, Ch (algebraMap ℝ≥0 A c * z) = c * Ch z
  nonneg : ∀ z, 0 ≤ Ch z
  exp : ∀ m, IsExp χ m → Ch m = C m + k
  chain : ∀ z z' ν, (∀ i, χ i z = χ i z') → IsExp χ ν → Ch (z * ν) - Ch z = Ch (z' * ν) - Ch z'
  compl : ∀ z, ∃ w, ∃ r : ℝ≥0, r ≠ 0 ∧ ∀ i, χ i (z + w) = r

/-- The cost of `r` copies of the normalisation of `y`. -/
noncomputable def cone (C : A → ℝ) (r : ℝ≥0) (y : A) : ℝ := r * C (algebraMap ℝ≥0 A r⁻¹ * y)

omit [Fintype Θ] [DecidableEq Θ] in
lemma isExp_norm {r : ℝ≥0} (hr : r ≠ 0) {y : A} (hy : ∀ i, χ i y = r) :
    IsExp χ (algebraMap ℝ≥0 A r⁻¹ * y) := by
  intro i; rw [map_mul, chi_alg, hy, inv_mul_cancel₀ hr]

omit [Fintype Θ] [DecidableEq Θ] in
lemma cone_add (haff : ∀ μ ν, IsExp χ μ → IsExp χ ν → ∀ s t : ℝ≥0, s + t = 1 →
      C (algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν) = s * C μ + t * C ν)
    (hz : ∀ y, (∀ i, χ i y = 0) → y = 0) {r r' : ℝ≥0} {y y' : A}
    (hy : ∀ i, χ i y = r) (hy' : ∀ i, χ i y' = r') :
    cone C (r + r') (y + y') = cone C r y + cone C r' y' := by
  by_cases h : r = 0
  · subst h; rw [hz y hy]; simp [cone]
  by_cases h' : r' = 0
  · subst h'; rw [hz y' hy']; simp [cone]
  have hs : r + r' ≠ 0 := by positivity
  have := haff _ _ (isExp_norm h hy) (isExp_norm h' hy') (r * (r + r')⁻¹) (r' * (r + r')⁻¹)
    (by rw [← add_mul, mul_inv_cancel₀ hs])
  have e : algebraMap ℝ≥0 A (r + r')⁻¹ * (y + y') =
      algebraMap ℝ≥0 A (r * (r + r')⁻¹) * (algebraMap ℝ≥0 A r⁻¹ * y) +
      algebraMap ℝ≥0 A (r' * (r + r')⁻¹) * (algebraMap ℝ≥0 A r'⁻¹ * y') := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_right_comm, mul_inv_cancel₀ h,
      mul_right_comm, mul_inv_cancel₀ h', one_mul, mul_add]
  unfold cone
  rw [e, this]
  have : ((r:ℝ) + r') ≠ 0 := by exact_mod_cast hs
  push_cast; field_simp

lemma cone_smul (c r : ℝ≥0) (y : A) :
    cone C (c * r) (algebraMap ℝ≥0 A c * y) = c * cone C r y := by
  by_cases h : c = 0
  · subst h; simp [cone]
  unfold cone
  rw [← mul_assoc, ← map_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ h, one_mul]
  push_cast; ring

/-- Extension without Riesz's theorem: complete `z` by fixed elements with weights that are linear in
the masses of `z`. -/
theorem exists_ext [Nonempty Θ] (hC : IsCost χ C)
    (haff : ∀ μ ν, IsExp χ μ → IsExp χ ν → ∀ s t : ℝ≥0, s + t = 1 →
      C (algebraMap ℝ≥0 A s * μ + algebraMap ℝ≥0 A t * ν) = s * C μ + t * C ν)
    (hz : ∀ y, (∀ i, χ i y = 0) → y = 0)
    (hatom : ∀ k : Θ, ∃ a : A, ∀ i, χ i a = 1 + if i = k then 1 else 0) :
    ∃ Ch k, IsExt χ C Ch k := by
  choose a ha using hatom
  let d : Θ → A → ℝ≥0 := fun k z => ∑ j ∈ Finset.univ.erase k, χ j z
  let K : A → A := fun z => ∑ k, algebraMap ℝ≥0 A (d k z) * a k
  let r : A → ℝ≥0 := fun z => ∑ j, χ j z + ∑ k, d k z
  have d_add : ∀ k z z', d k (z + z') = d k z + d k z' := by
    intro k z z'; simp only [d, map_add, Finset.sum_add_distrib]
  have K_add : ∀ z z', K (z + z') = K z + K z' := by
    intro z z'; simp only [K, d_add, map_add, add_mul, Finset.sum_add_distrib]
  have r_add : ∀ z z', r (z + z') = r z + r z' := by
    intro z z'; simp only [r, d_add, map_add, Finset.sum_add_distrib]; ring
  have d_smul : ∀ k (c : ℝ≥0) z, d k (algebraMap ℝ≥0 A c * z) = c * d k z := by
    intro k c z; simp only [d, map_mul, chi_alg, Finset.mul_sum]
  have K_smul : ∀ (c : ℝ≥0) z, K (algebraMap ℝ≥0 A c * z) = algebraMap ℝ≥0 A c * K z := by
    intro c z; simp only [K, d_smul, map_mul, Finset.mul_sum, mul_assoc]
  have r_smul : ∀ (c : ℝ≥0) z, r (algebraMap ℝ≥0 A c * z) = c * r z := by
    intro c z; simp only [r, d_smul, map_mul, chi_alg, ← Finset.mul_sum, mul_add]
  have bal : ∀ z i, χ i (z + K z) = r z := by
    intro z i
    have h1 : χ i z + d i z = ∑ j, χ j z := by
      simp only [d]; exact Finset.add_sum_erase _ (fun j => χ j z) (Finset.mem_univ i)
    simp only [map_add, K, map_sum, map_mul, chi_alg, ha, mul_add, mul_one, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, r]
    rw [← h1]; ring
  have K_congr : ∀ z z', (∀ i, χ i z = χ i z') → K z = K z' := by
    intro z z' h; simp only [K, d, h]
  have r_congr : ∀ z z', (∀ i, χ i z = χ i z') → r z = r z' := by
    intro z z' h; simp only [r, d, h]
  let Ch : A → ℝ := fun z => cone C (r z) (z + K z)
  have Ch_add : ∀ z z', Ch (z + z') = Ch z + Ch z' := by
    intro z z'
    simp only [Ch]
    rw [← cone_add haff hz (bal z) (bal z'), r_add, K_add]
    congr 1; ring
  have Ch_smul : ∀ (c : ℝ≥0) z, Ch (algebraMap ℝ≥0 A c * z) = c * Ch z := by
    intro c z; simp only [Ch]; rw [K_smul, r_smul, ← mul_add, cone_smul]
  have hK : ∃ q : ℝ≥0, (∀ i, χ i (K 1) = q) ∧ r 1 = 1 + q := by
    obtain ⟨i₀⟩ := ‹Nonempty Θ›
    have h : ∀ i, 1 + χ i (K 1) = r 1 := by
      intro i; have := bal 1 i; rwa [map_add, map_one] at this
    exact ⟨χ i₀ (K 1), fun i => add_left_cancel ((h i).trans (h i₀).symm), (h i₀).symm⟩
  obtain ⟨q, hq, hr1⟩ := hK
  have Ch_exp : ∀ m, IsExp χ m → Ch m = C m + cone C q (K 1) := by
    intro m hm
    have h1 : ∀ i, χ i m = χ i 1 := by intro i; rw [hm i, map_one]
    simp only [Ch]
    rw [K_congr m 1 h1, r_congr m 1 h1, hr1, cone_add haff hz hm hq]
    simp [cone]
  have Ch_bal : ∀ (y : A) (s : ℝ≥0) ν, (∀ i, χ i y = s) → IsExp χ ν →
      Ch (y * ν) - Ch y = s * C ν := by
    intro y s ν hy hν
    by_cases hs : s = 0
    · subst hs
      have h0 : Ch 0 = 0 := by have := Ch_smul 0 0; simpa using this
      rw [hz y hy, zero_mul, h0]; simp
    · have e : y = algebraMap ℝ≥0 A s * (algebraMap ℝ≥0 A s⁻¹ * y) := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
      have hη := isExp_norm hs hy
      conv_lhs => rw [e]
      rw [mul_assoc, Ch_smul, Ch_smul, Ch_exp _ (hη.mul hν), Ch_exp _ hη, hC.mul _ _ hη hν]
      ring
  refine ⟨Ch, cone C q (K 1), Ch_add, Ch_smul, ?_, Ch_exp, ?_, ?_⟩
  · intro z
    by_cases hs : r z = 0
    · simp [Ch, cone, hs]
    · exact mul_nonneg (r z).2 (hC.nonneg _ (isExp_norm hs (bal z)))
  · intro z z' ν h hν
    have h1 := Ch_bal _ _ ν (bal z) hν
    have h2 := Ch_bal _ _ ν (bal z') hν
    rw [K_congr z z' h, r_congr z z' h, add_mul, Ch_add, Ch_add] at h1
    rw [add_mul, Ch_add, Ch_add] at h2
    linarith
  · intro z
    refine ⟨K z + 1, r z + 1, by positivity, fun i => ?_⟩
    rw [← add_assoc, map_add, bal, map_one]
end Extension

/-! ## Part B2. On atoms the extended cost is a sum of exponentials times affine functions -/
section Atoms
open AddMonoidAlgebra
variable {A Θ E : Type*} [CommSemiring A] [Algebra ℝ≥0 A] [Fintype Θ] [DecidableEq Θ]
  [AddCommGroup E] {χ : Θ → A →ₐ[ℝ≥0] ℝ≥0} {C Ch : A → ℝ} {k : ℝ}

omit [Fintype Θ] [DecidableEq Θ] in
/-- Differences of masses of equal size multiply to something without cost. -/
lemma IsExt.quad (h : IsExt χ C Ch k) {a b a' b' : A} (hab : ∀ i, χ i a = χ i b)
    (hab' : ∀ i, χ i a' = χ i b') :
    Ch (a * a') + Ch (b * b') = Ch (a * b') + Ch (b * a') := by
  obtain ⟨w, r, hr, hw⟩ := h.compl a'
  have hw' : ∀ i, χ i (b' + w) = r := by intro i; rw [map_add, ← hab', ← map_add, hw]
  have key : ∀ y, (∀ i, χ i y = r) → Ch (a * y) - Ch (b * y) = r * (Ch a - Ch b) := by
    intro y hy
    have e : y = algebraMap ℝ≥0 A r * (algebraMap ℝ≥0 A r⁻¹ * y) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul]
    have hc := h.chain a b _ hab (isExp_norm hr hy)
    rw [e, mul_left_comm a, mul_left_comm b, h.smul, h.smul]
    linear_combination (r:ℝ) * hc
  have h1 := key _ hw
  have h2 := key _ hw'
  rw [mul_add, mul_add, h.add, h.add] at h1 h2
  linarith

theorem exp_poly (h : IsExt χ C Ch k) (δ : E → A) (h0 : δ 0 = 1)
    (hadd : ∀ p q, δ (p + q) = δ p * δ q) (l : Θ → E →+ ℝ) (hl : Function.Injective l)
    (hδ : ∀ i p, (χ i (δ p) : ℝ) = Real.exp (l i p)) :
    ∃ (S : Θ → Finset E) (u : Θ → E → ℝ) (c : Θ → ℝ) (g : Θ → E →+ ℝ),
      (∀ p, Ch (δ p) = ∑ i, Real.exp (l i p) * (c i + g i p)) ∧
      ∀ i p, Real.exp (l i p) * (c i + g i p) = ∑ q ∈ S i, u i q * Ch (δ (q + p)) := by
  classical
  let H : ℝ[E] →+ ℝ := liftNC (AddMonoidHom.id ℝ) (fun p => Ch (δ p.toAdd))
  have H_single : ∀ p b, H (single p b) = b * Ch (δ p) := by
    intro p b; simp [H]
  let φ : ℝ≥0[E] →ₐ[ℝ≥0] A := lift ℝ≥0 A E
    { toFun := fun p => δ p.toAdd, map_one' := h0, map_mul' := fun p q => hadd _ _ }
  let ψ : ℝ≥0[E] →+* ℝ[E] := mapRingHom E NNReal.toRealHom
  let X : Θ → ℝ[E] →ₐ[ℝ] ℝ := fun i => lift ℝ ℝ E
    { toFun := fun p => Real.exp (l i p.toAdd), map_one' := by simp,
      map_mul' := fun p q => by simp [Real.exp_add] }
  have X_single : ∀ i p b, X i (single p b) = b * Real.exp (l i p) := by
    intro i p b; simp [X, lift_single]
  have φ_single : ∀ p b, φ (single p b) = algebraMap ℝ≥0 A b * δ p := by
    intro p b; simp [φ, lift_single, Algebra.smul_def]
  have ψ_single : ∀ p b, ψ (single p b) = single p (b:ℝ) := by
    intro p b; simp [ψ]
  have Ch0 : Ch 0 = 0 := by have := h.smul 0 0; simpa using this
  have Hψ : ∀ a, H (ψ a) = Ch (φ a) := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp [Ch0]
    | add x y hx hy => rw [map_add, map_add, map_add, h.add, hx, hy]
    | single p b => rw [ψ_single, H_single, φ_single, h.smul]
  have Xψ : ∀ i a, X i (ψ a) = χ i (φ a) := by
    intro i a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]; push_cast; rfl
    | single p b => rw [ψ_single, X_single, φ_single, map_mul, chi_alg]; push_cast; rw [hδ]
  have dec : ∀ ω : ℝ[E], ∃ a b, ω = ψ a - ψ b := by
    intro ω
    induction ω using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx; obtain ⟨a', b', rfl⟩ := hy
      exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
    | single p b =>
      refine ⟨single p b.toNNReal, single p (-b).toNNReal, ?_⟩
      rw [ψ_single, ψ_single, ← single_sub]
      congr 1
      simp only [Real.coe_toNNReal']
      rcases le_total 0 b with hb | hb
      · rw [max_eq_left hb, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hb, max_eq_left (by linarith)]; ring
  have quad : ∀ ω ω' : ℝ[E], (∀ i, X i ω = 0) → (∀ i, X i ω' = 0) → H (ω * ω') = 0 := by
    intro ω ω' h1 h2
    obtain ⟨a, b, rfl⟩ := dec ω
    obtain ⟨a', b', rfl⟩ := dec ω'
    have h1' : ∀ i, χ i (φ a) = χ i (φ b) := by
      intro i; have := h1 i; rw [map_sub, Xψ, Xψ, sub_eq_zero] at this; exact_mod_cast this
    have h2' : ∀ i, χ i (φ a') = χ i (φ b') := by
      intro i; have := h2 i; rw [map_sub, Xψ, Xψ, sub_eq_zero] at this; exact_mod_cast this
    have e : (ψ a - ψ b) * (ψ a' - ψ b') =
        ψ (a * a') + ψ (b * b') - (ψ (a * b') + ψ (b * a')) := by
      simp only [map_mul]; ring
    rw [e, map_sub, map_add, map_add, Hψ, Hψ, Hψ, Hψ]
    simp only [map_mul]
    rw [h.quad h1' h2', sub_self]
  -- ideals
  let m : Θ → Ideal ℝ[E] := fun i => RingHom.ker (X i)
  have cop : Pairwise (Function.onFun IsCoprime m) := by
    intro i j hij
    have : ∃ p, l i p ≠ l j p := by
      by_contra hcon; push Not at hcon; exact hij (hl (AddMonoidHom.ext hcon))
    obtain ⟨p, hp⟩ := this
    have hne : Real.exp (l j p) - Real.exp (l i p) ≠ 0 := by
      intro h0; exact hp (Real.exp_injective (sub_eq_zero.1 h0)).symm
    set d := Real.exp (l j p) - Real.exp (l i p) with hd
    refine Ideal.isCoprime_iff_exists.2 ⟨algebraMap ℝ _ d⁻¹ * (single p 1 - algebraMap ℝ _ (Real.exp (l i p))), ?_,
      algebraMap ℝ _ (-d⁻¹) * (single p 1 - algebraMap ℝ _ (Real.exp (l j p))), ?_, ?_⟩
    · simp only [m, RingHom.mem_ker, map_mul, map_sub, X_single, AlgHom.commutes]; simp
    · simp only [m, RingHom.mem_ker, map_mul, map_sub, X_single, AlgHom.commutes]; simp
    · have : algebraMap ℝ ℝ[E] (d⁻¹) * algebraMap ℝ ℝ[E] d = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      rw [hd, map_sub, ← hd] at this
      rw [map_neg]
      linear_combination this
  have cop2 : Pairwise (Function.onFun IsCoprime (fun i => m i ^ 2)) := by
    intro i j hij; exact (cop hij).pow
  have kill : ∀ ω, (∀ i, ω ∈ m i ^ 2) → H ω = 0 := by
    intro ω hω
    have h1 : ω ∈ (⨅ i, m i) ^ 2 := by
      have e1 : ∏ i, m i ^ 2 = ⨅ i ∈ (Finset.univ : Finset Θ), m i ^ 2 :=
        Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij => cop2 hij)
      have e2 : ∏ i, m i = ⨅ i ∈ (Finset.univ : Finset Θ), m i :=
        Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij => cop hij)
      have : ω ∈ ∏ i, m i ^ 2 := by rw [e1]; simp [hω]
      rw [Finset.prod_pow, e2] at this
      simpa using this
    rw [pow_two] at h1
    refine Submodule.mul_induction_on h1 ?_ ?_
    · intro a ha b hb
      have ha' : ∀ i, X i a = 0 := fun i => (Ideal.mem_iInf.1 ha i)
      have hb' : ∀ i, X i b = 0 := fun i => (Ideal.mem_iInf.1 hb i)
      exact quad a b ha' hb'
    · intro a b ha hb; rw [map_add, ha, hb, add_zero]
  have exu : ∀ i, ∃ u : ℝ[E], ∀ j, u - (if j = i then 1 else 0) ∈ m j ^ 2 :=
    fun i => Ideal.exists_forall_sub_mem_ideal cop2 _
  choose u hu using exu
  have Hrep : ∀ (v : ℝ[E]) p, H (v * single p 1) = v.coeff.sum fun q b => b * Ch (δ (q + p)) := by
    intro v p
    induction v using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, map_add, hx, hy, coeff_add, Finsupp.sum_add_index'] <;> intros <;> ring
    | single q b => rw [single_mul_single, H_single, coeff_single, Finsupp.sum_single_index] <;> simp
  let F : Θ → E → ℝ := fun i p => H (u i * single p 1)
  have F_quad : ∀ i p q, F i (p + q) - Real.exp (l i p) * F i q - Real.exp (l i q) * F i p
      + Real.exp (l i p) * Real.exp (l i q) * F i 0 = 0 := by
    intro i p q
    have hcoef : ∀ (r : ℝ) (v : ℝ[E]), H (algebraMap ℝ ℝ[E] r * v) = r * H v := by
      intro r v
      induction v using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]; ring
      | single q b =>
        rw [← Algebra.smul_def, smul_single, H_single, H_single, smul_eq_mul]; ring
    have hk := kill (u i * ((single p 1 - algebraMap ℝ _ (Real.exp (l i p))) *
        (single q 1 - algebraMap ℝ _ (Real.exp (l i q))))) (by
      intro j
      by_cases hj : j = i
      · subst hj
        apply Ideal.mul_mem_left
        rw [pow_two]
        apply Ideal.mul_mem_mul
        · simp only [m, RingHom.mem_ker, map_sub, X_single, AlgHom.commutes]; simp
        · simp only [m, RingHom.mem_ker, map_sub, X_single, AlgHom.commutes]; simp
      · apply Ideal.mul_mem_right
        have := hu i j
        rwa [ite_eq_right_iff.2 (fun h => absurd h hj), sub_zero] at this)
    have e : u i * ((single p 1 - algebraMap ℝ ℝ[E] (Real.exp (l i p))) *
        (single q 1 - algebraMap ℝ ℝ[E] (Real.exp (l i q)))) =
        u i * single (p + q) 1 - algebraMap ℝ ℝ[E] (Real.exp (l i p)) * (u i * single q 1)
        - algebraMap ℝ ℝ[E] (Real.exp (l i q)) * (u i * single p 1)
        + algebraMap ℝ ℝ[E] (Real.exp (l i p) * Real.exp (l i q)) * (u i * single 0 1) := by
      have e1 : (single (p + q) (1:ℝ) : ℝ[E]) = single p 1 * single q 1 := by
        rw [single_mul_single, one_mul]
      have e2 : (single 0 (1:ℝ) : ℝ[E]) = 1 := rfl
      rw [e1, e2, map_mul]; ring
    rw [e, map_add, map_sub, map_sub, hcoef, hcoef, hcoef] at hk
    exact hk
  have Eadd : ∀ i p q, Real.exp (l i (p + q)) = Real.exp (l i p) * Real.exp (l i q) := by
    intro i p q; rw [map_add, Real.exp_add]
  let g : Θ → E →+ ℝ := fun i =>
    { toFun := fun p => F i p / Real.exp (l i p) - F i 0
      map_zero' := by simp
      map_add' := by
        intro p q
        have := F_quad i p q
        have h1 := (Real.exp_pos (l i p)).ne'
        have h2 := (Real.exp_pos (l i q)).ne'
        rw [Eadd]
        field_simp
        linear_combination this }
  have gF : ∀ i p, Real.exp (l i p) * (F i 0 + g i p) = F i p := by
    intro i p
    change Real.exp (l i p) * (F i 0 + (F i p / Real.exp (l i p) - F i 0)) = F i p
    have h1 := (Real.exp_pos (l i p)).ne'
    field_simp; ring
  refine ⟨fun i => (u i).coeff.support, fun i q => (u i).coeff q, fun i => F i 0, g, ?_, ?_⟩
  · intro p
    simp only [gF]
    have hk := kill ((1 - ∑ i, u i) * single p 1) (by
      intro j
      apply Ideal.mul_mem_right
      have e : 1 - ∑ i, u i = - ∑ i, (u i - if j = i then 1 else 0) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [e]
      exact neg_mem (sum_mem fun i _ => hu i j))
    rw [sub_mul, one_mul, map_sub, H_single, one_mul, Finset.sum_mul, map_sum] at hk
    linarith
  · intro i p
    rw [gF]; exact Hrep _ _
end Atoms

/-! ## Part C. The concrete semiring: finite measures on `Fin n → ℝ` with all moments,
under addition and convolution -/
section Concrete
open MeasureTheory Measure ENNReal
variable {n : ℕ}

lemma tsum_shift (f : ℕ → ℝ≥0∞) : ∑' k, f k = f 0 + ∑' k, f (k + 1) :=
  _root_.tsum_eq_zero_add' CompleteLattice.summable

/-- The coordinates `0, x_1, ..., x_n` of a point: the log-likelihood ratios `log (dμ_i/dμ_0)`. -/
noncomputable def co (i : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i

@[simp] lemma co_zero (x : Fin n → ℝ) : co 0 x = 0 := rfl
@[simp] lemma co_succ (j : Fin n) (x : Fin n → ℝ) : co j.succ x = x j := rfl

lemma co_le (i : Fin (n + 1)) (x : Fin n → ℝ) : |co i x| ≤ ‖x‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact norm_le_pi_norm x j

/-- The weight `(1 + a‖x‖)^r e^{x_i}`. -/
noncomputable def wt (i : Fin (n + 1)) (a : ℝ) (r : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + a * ‖x‖) ^ r * Real.exp (co i x))

@[fun_prop] lemma wt_meas (i : Fin (n + 1)) (a : ℝ) (r : ℕ) : Measurable (wt i a r) := by
  unfold wt; fun_prop

lemma wt_sub (i : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (x y : Fin n → ℝ) :
    wt i a r (x + y) ≤ wt i a r x * wt i a r y := by
  unfold wt
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [map_add, Real.exp_add]
  have h : 1 + a * ‖x + y‖ ≤ (1 + a * ‖x‖) * (1 + a * ‖y‖) := by
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le x y) ha
    have h2 : 0 ≤ (a * ‖x‖) * (a * ‖y‖) := by positivity
    nlinarith
  calc (1 + a * ‖x + y‖) ^ r * (Real.exp (co i x) * Real.exp (co i y))
      ≤ ((1 + a * ‖x‖) * (1 + a * ‖y‖)) ^ r * (Real.exp (co i x) * Real.exp (co i y)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma wt_exp (i : Fin (n + 1)) (a : ℝ) (x : Fin n → ℝ) :
    wt i a 0 x = ENNReal.ofReal (Real.exp (co i x)) := by simp [wt]

/-- All moments of the log-likelihood ratios are finite, under every state. -/
def Good (z : Measure (Fin n → ℝ)) : Prop := ∀ i r, ∫⁻ x, wt i 1 r x ∂z ≠ ∞

lemma Good.fin {z : Measure (Fin n → ℝ)} (h : Good z) : IsFiniteMeasure z := by
  refine ⟨?_⟩
  have := h 0 0
  simp only [wt_exp, co_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] at this
  exact this.lt_top

lemma conv_wt (i : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (z z' : Measure (Fin n → ℝ)) [SFinite z'] :
    ∫⁻ x, wt i a r x ∂(z ∗ z') ≤ (∫⁻ x, wt i a r x ∂z) * ∫⁻ x, wt i a r x ∂z' := by
  rw [lintegral_conv (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  apply lintegral_mono; intro x
  dsimp only
  rw [← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_mono fun y => wt_sub i ha r x y

/-- Finite measures with all moments. -/
def Mass (n : ℕ) : Type := {z : Measure (Fin n → ℝ) // Good z}

namespace Mass
instance (z : Mass n) : IsFiniteMeasure z.1 := z.2.fin
@[ext] lemma ext {a b : Mass n} (h : a.1 = b.1) : a = b := Subtype.ext h

lemma good_dirac (p : Fin n → ℝ) : Good (dirac p) := by
  intro i r; rw [lintegral_dirac' _ (by fun_prop)]; exact ENNReal.ofReal_ne_top
lemma good_smul (c : ℝ≥0) {z : Measure (Fin n → ℝ)} (h : Good z) : Good (c • z) := by
  intro i r
  rw [lintegral_smul_measure]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (h i r)

noncomputable instance : Zero (Mass n) := ⟨⟨0, by intro i r; simp⟩⟩
noncomputable instance : One (Mass n) := ⟨⟨dirac 0, good_dirac 0⟩⟩
noncomputable instance : Add (Mass n) := ⟨fun a b => ⟨a.1 + b.1, by
  intro i r; rw [lintegral_add_measure]; exact ENNReal.add_ne_top.2 ⟨a.2 i r, b.2 i r⟩⟩⟩
noncomputable instance : Mul (Mass n) := ⟨fun a b => ⟨a.1 ∗ b.1, by
  intro i r
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (a.2 i r) (b.2 i r)) (conv_wt i zero_le_one r _ _)⟩⟩

@[simp] lemma val_zero : (0 : Mass n).1 = 0 := rfl
@[simp] lemma val_one : (1 : Mass n).1 = dirac 0 := rfl
@[simp] lemma val_add (a b : Mass n) : (a + b).1 = a.1 + b.1 := rfl
@[simp] lemma val_mul (a b : Mass n) : (a * b).1 = a.1 ∗ b.1 := rfl

noncomputable instance : CommSemiring (Mass n) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  add_comm a b := ext (add_comm _ _)
  nsmul := nsmulRec
  mul_assoc a b c := ext (conv_assoc _ _ _)
  one_mul a := ext (dirac_zero_conv _)
  mul_one a := ext (conv_dirac_zero _)
  zero_mul a := ext (zero_conv _)
  mul_zero a := ext (conv_zero _)
  left_distrib a b c := ext (conv_add _ _ _)
  right_distrib a b c := ext (add_conv _ _ _)
  mul_comm a b := ext (conv_comm _ _)

instance : IsCancelAdd (Mass n) where
  add_left_cancel a b c h := by
    apply ext
    have := congrArg Subtype.val h
    exact (Measure.add_right_inj _ _ _).1 this
  add_right_cancel a b c h := by
    apply ext
    have := congrArg Subtype.val h
    exact (Measure.add_left_inj _ _ _).1 this

/-- The scalar `c` is `c` times the uninformative experiment. -/
noncomputable def scal : ℝ≥0 →+* Mass n where
  toFun c := ⟨c • dirac 0, good_smul c (good_dirac 0)⟩
  map_zero' := ext (zero_smul _ _)
  map_one' := ext (one_smul _ _)
  map_add' a b := ext (add_smul _ _ _)
  map_mul' a b := by
    apply ext
    change (a * b) • dirac 0 = (a • dirac 0) ∗ (b • dirac 0)
    have h1 := conv_smul_left (dirac (0 : Fin n → ℝ)) (b • dirac 0) (a : ℝ≥0∞)
    have h2 := conv_smul_right (dirac (0 : Fin n → ℝ)) (dirac 0) (b : ℝ≥0∞)
    have e : ∀ (c : ℝ≥0) (m : Measure (Fin n → ℝ)), (c : ℝ≥0∞) • m = c • m := fun c m => rfl
    rw [e] at h1 h2
    rw [h1, e, h2, dirac_zero_conv, e, mul_smul]

noncomputable instance : Algebra ℝ≥0 (Mass n) := scal.toAlgebra

lemma val_scal (c : ℝ≥0) (z : Mass n) : (algebraMap ℝ≥0 (Mass n) c * z).1 = c • z.1 := by
  change (c • dirac 0) ∗ z.1 = _
  have h1 := conv_smul_left (dirac (0 : Fin n → ℝ)) z.1 (c : ℝ≥0∞)
  have e : ∀ (c : ℝ≥0) (m : Measure (Fin n → ℝ)), (c : ℝ≥0∞) • m = c • m := fun c m => rfl
  rw [e] at h1
  rw [h1, dirac_zero_conv, e]

/-- The total mass of `z` under state `i`: the integral of `e^{x_i}`. -/
noncomputable def ma (i : Fin (n + 1)) (z : Measure (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (co i x)) ∂z

lemma ma_ne_top (i : Fin (n + 1)) (z : Mass n) : ma i z.1 ≠ ∞ := by
  have := z.2 i 0; simp only [wt_exp] at this; exact this

lemma ma_mul (i : Fin (n + 1)) (a b : Mass n) : ma i (a * b).1 = ma i a.1 * ma i b.1 := by
  unfold ma
  rw [val_mul, lintegral_conv (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [map_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma ma_dirac (i : Fin (n + 1)) (p : Fin n → ℝ) :
    ma i (dirac p) = ENNReal.ofReal (Real.exp (co i p)) := by
  unfold ma; rw [lintegral_dirac' _ (by fun_prop)]

lemma ma_smul (i : Fin (n + 1)) (c : ℝ≥0) (z : Measure (Fin n → ℝ)) : ma i (c • z) = c * ma i z := by
  unfold ma; rw [lintegral_smul_measure]; rfl

/-- Total mass under state `i`, as a homomorphism. -/
noncomputable def ch (i : Fin (n + 1)) : Mass n →ₐ[ℝ≥0] ℝ≥0 where
  toFun z := (ma i z.1).toNNReal
  map_one' := by rw [val_one, ma_dirac]; simp
  map_zero' := by simp [ma]
  map_add' a b := by
    rw [← ENNReal.toNNReal_add (ma_ne_top i a) (ma_ne_top i b)]
    simp only [ma, val_add, lintegral_add_measure]
  map_mul' a b := by rw [ma_mul, ENNReal.toNNReal_mul]
  commutes' c := by
    change (ma i (c • dirac 0)).toNNReal = c
    rw [ma_smul, ma_dirac]; simp

lemma coe_ch (i : Fin (n + 1)) (z : Mass n) : (ch i z : ℝ≥0∞) = ma i z.1 :=
  ENNReal.coe_toNNReal (ma_ne_top i z)

lemma ch_faithful (z : Mass n) (h : ∀ i, ch i z = 0) : z = 0 := by
  apply ext
  have := coe_ch 0 z
  rw [h 0] at this
  have h2 : z.1 Set.univ = 0 := by simpa [ma, eq_comm] using this
  exact Measure.measure_univ_eq_zero.1 h2

/-- A single signal. -/
noncomputable def pt (p : Fin n → ℝ) : Mass n := ⟨dirac p, good_dirac p⟩

lemma pt_zero : pt (0 : Fin n → ℝ) = 1 := rfl
lemma pt_add (p q : Fin n → ℝ) : pt (p + q) = pt p * pt q := ext (dirac_conv_dirac p q).symm
lemma ch_pt (i : Fin (n + 1)) (p : Fin n → ℝ) : (ch i (pt p) : ℝ) = Real.exp (co i p) := by
  change ((ma i (dirac p)).toNNReal : ℝ) = _
  rw [ma_dirac]; exact ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The place of the single signal with masses `x`. -/
noncomputable def loc (x : Fin (n + 1) → ℝ≥0) : Fin n → ℝ := fun j => Real.log (x j.succ / x 0)

lemma exp_loc (x : Fin (n + 1) → ℝ≥0) (hx : ∀ i, x i ≠ 0) (i : Fin (n + 1)) :
    (x 0 : ℝ) * Real.exp (co i (loc x)) = x i := by
  have h : ∀ i, (0:ℝ) < x i := fun i => by exact_mod_cast pos_iff_ne_zero.2 (hx i)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [co_succ, loc, Real.exp_log (div_pos (h _) (h _))]
    field_simp [(h 0).ne']

lemma exists_atom (x : Fin (n + 1) → ℝ≥0) (hx : ∀ i, x i ≠ 0) (i : Fin (n + 1)) :
    ch i (algebraMap ℝ≥0 _ (x 0) * pt (loc x)) = x i := by
  apply NNReal.coe_injective
  rw [map_mul, chi_alg, NNReal.coe_mul, ch_pt, exp_loc x hx]

/-- A countable sum of measures with summable moments. -/
noncomputable def tot (z : ℕ → Mass n) (h : ∀ i r, ∑' k, ∫⁻ x, wt i 1 r x ∂(z k).1 ≠ ∞) : Mass n :=
  ⟨Measure.sum fun k => (z k).1, by intro i r; rw [lintegral_sum_measure]; exact h i r⟩

lemma pow_wt (i : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (κ : Mass n) (k : ℕ) :
    ∫⁻ x, wt i a r x ∂(κ ^ k).1 ≤ (∫⁻ x, wt i a r x ∂κ.1) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, val_one, lintegral_dirac' _ (by fun_prop)]; simp [wt]
  | succ k ih =>
    rw [pow_succ, pow_succ, val_mul]
    exact (conv_wt i ha r _ _).trans (by gcongr)

theorem hasGeom : HasGeom (ch (n := n)) := by
  intro κ hκ c hc
  have fin : ∀ i r, ∑' k : ℕ, ∫⁻ x, wt i 1 r x ∂(algebraMap ℝ≥0 (Mass n) (c ^ k) * κ ^ k).1 ≠ ∞ := by
    intro i r
    have lim : Filter.Tendsto (fun N : ℕ => ∫⁻ x, wt i (1 / ((N:ℝ) + 1)) r x ∂κ.1) Filter.atTop
        (nhds (∫⁻ x, ENNReal.ofReal (Real.exp (co i x)) ∂κ.1)) := by
      apply tendsto_lintegral_of_dominated_convergence (wt i 1 r)
      · intro N; fun_prop
      · intro N; refine Filter.Eventually.of_forall fun x => ?_
        unfold wt
        apply ENNReal.ofReal_le_ofReal
        have : 1 / ((N:ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
        gcongr
      · exact κ.2 i r
      · refine Filter.Eventually.of_forall fun x => ?_
        unfold wt
        apply ENNReal.tendsto_ofReal
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖x‖
        have h2 := ((h1.const_add 1).pow r).mul_const (Real.exp (co i x))
        simpa using h2
    have hone : ∫⁻ x, ENNReal.ofReal (Real.exp (co i x)) ∂κ.1 = 1 := by
      have := coe_ch i κ; rw [hκ i] at this; simpa [ma] using this.symm
    rw [hone] at lim
    have lim2 := ENNReal.Tendsto.const_mul (a := (c:ℝ≥0∞)) lim (Or.inr ENNReal.coe_ne_top)
    rw [mul_one] at lim2
    obtain ⟨N, hN⟩ := (lim2.eventually_lt_const (show (c:ℝ≥0∞) < 1 by exact_mod_cast hc)).exists
    set a : ℝ := 1 / ((N:ℝ) + 1) with ha
    have ha0 : 0 ≤ a := by positivity
    set b := ∫⁻ x, wt i a r x ∂κ.1 with hb
    have hbd : ∀ x : Fin n → ℝ, wt i 1 r x ≤ ENNReal.ofReal (((N:ℝ) + 1) ^ r) * wt i a r x := by
      intro x
      unfold wt
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc, ← mul_pow]
      have : 1 + 1 * ‖x‖ ≤ ((N:ℝ) + 1) * (1 + a * ‖x‖) := by
        have e : ((N:ℝ) + 1) * (1 + a * ‖x‖) = N + 1 + ‖x‖ := by rw [ha]; field_simp
        rw [e]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      gcongr
    have hle : ∀ k : ℕ, ∫⁻ x, wt i 1 r x ∂(algebraMap ℝ≥0 (Mass n) (c ^ k) * κ ^ k).1 ≤
        ENNReal.ofReal (((N:ℝ) + 1) ^ r) * (c * b) ^ k := by
      intro k
      rw [val_scal, lintegral_smul_measure]
      calc _ ≤ ((c ^ k : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (((N:ℝ) + 1) ^ r) * wt i a r x ∂(κ ^ k).1 := by
            change ((c ^ k : ℝ≥0) : ℝ≥0∞) * _ ≤ _
            gcongr with x; exact hbd x
        _ = ((c ^ k : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (((N:ℝ) + 1) ^ r) * ∫⁻ x, wt i a r x ∂(κ ^ k).1) := by
            rw [lintegral_const_mul _ (by fun_prop)]
        _ ≤ ((c ^ k : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (((N:ℝ) + 1) ^ r) * b ^ k) := by
            gcongr; exact pow_wt i ha0 r κ k
        _ = _ := by rw [mul_pow]; push_cast; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt hN).ne'
  refine ⟨tot (fun k => algebraMap ℝ≥0 (Mass n) (c ^ k) * κ ^ k) fin, ?_⟩
  set g := tot (fun k => algebraMap ℝ≥0 (Mass n) (c ^ k) * κ ^ k) fin with hg
  have hgi : ∀ f : (Fin n → ℝ) → ℝ≥0∞, ∫⁻ x, f x ∂g.1 = ∑' k : ℕ, (c:ℝ≥0∞) ^ k * ∫⁻ x, f x ∂(κ ^ k).1 := by
    intro f
    change ∫⁻ x, f x ∂(Measure.sum _) = _
    rw [lintegral_sum_measure]
    refine tsum_congr fun k => ?_
    rw [val_scal, lintegral_smul_measure, ← ENNReal.coe_pow]; rfl
  apply ext
  refine ext_of_lintegral _ fun f hf => ?_
  have hs : ∫⁻ x, f x ∂(κ * g).1 = ∑' k : ℕ, (c:ℝ≥0∞) ^ k * ∫⁻ x, f x ∂(κ ^ (k+1)).1 := by
    rw [val_mul, lintegral_conv hf]
    simp_rw [hgi]
    rw [lintegral_tsum (fun k => by fun_prop)]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ (by fun_prop), pow_succ', val_mul, lintegral_conv hf]
  rw [val_add, lintegral_add_measure, val_scal, lintegral_smul_measure, hs, hgi,
    tsum_shift]
  congr 1
  · simp
  · change _ = (c:ℝ≥0∞) * _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ']; ring
end Mass
end Concrete

/-! ## Part D. From atoms to all laws -/
section AllLaws
open MeasureTheory Measure ENNReal Mass
variable {n : ℕ} {C Ch : Mass n → ℝ} {k : ℝ}

/-- `z` lives on the ball of radius `R`. -/
def On (z : Measure (Fin n → ℝ)) (R : ℝ) : Prop := ∀ᵐ x ∂z, ‖x‖ ≤ R

lemma on_conv {z z' : Measure (Fin n → ℝ)} [SFinite z'] {R R' : ℝ} (h : On z R) (h' : On z' R') :
    On (z ∗ z') (R + R') := by
  have hm : MeasurableSet {x : Fin n → ℝ | ‖x‖ ≤ R + R'}ᶜ :=
    (measurableSet_le measurable_norm measurable_const).compl
  change (z ∗ z') {x : Fin n → ℝ | ‖x‖ ≤ R + R'}ᶜ = 0
  rw [← lintegral_indicator_one hm, lintegral_conv (measurable_one.indicator hm)]
  rw [lintegral_congr_ae (g := 0), lintegral_zero_fun]
  filter_upwards [h] with x hx
  rw [lintegral_congr_ae (g := 0), lintegral_zero_fun]
  · rfl
  filter_upwards [h'] with y hy
  have : x + y ∉ {x : Fin n → ℝ | ‖x‖ ≤ R + R'}ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  simp [Set.indicator_of_notMem this]

lemma on_dirac (p : Fin n → ℝ) : On (dirac p) ‖p‖ := by
  have hm : MeasurableSet {x : Fin n → ℝ | ‖x‖ ≤ ‖p‖} :=
    measurableSet_le measurable_norm measurable_const
  exact (ae_dirac_iff hm).2 le_rfl

lemma tot_split (z : ℕ → Mass n) (h) (h') : tot z h = z 0 + tot (fun k => z (k + 1)) h' := by
  apply Mass.ext
  refine ext_of_lintegral _ fun f hf => ?_
  change ∫⁻ x, f x ∂(Measure.sum _) = ∫⁻ x, f x ∂((z 0).1 + Measure.sum _)
  rw [lintegral_add_measure, lintegral_sum_measure, lintegral_sum_measure,
    tsum_shift]

/-- A countable sum costs at least each of its partial sums. -/
lemma sum_le_tot (hE : IsExt (ch (n := n)) C Ch k) (J : ℕ) : ∀ (z : ℕ → Mass n) (h),
    ∑ j ∈ Finset.range J, Ch (z j) ≤ Ch (tot z h) := by
  induction J with
  | zero => intro z h; simpa using hE.nonneg _
  | succ J ih =>
    intro z h
    have h' : ∀ i r, ∑' k, ∫⁻ x, wt i 1 r x ∂(z (k + 1)).1 ≠ ∞ := by
      intro i r
      refine ne_top_of_le_ne_top (h i r) ?_
      rw [tsum_shift ( fun k => ∫⁻ x, wt i 1 r x ∂(z k).1)]
      exact le_add_self
    rw [tot_split z h h', hE.add, Finset.sum_range_succ', add_comm]
    exact add_le_add le_rfl (ih _ h')

/-- No countable summable family has all costs at least a fixed positive number. -/
lemma no_family (hE : IsExt (ch (n := n)) C Ch k) (z : ℕ → Mass n)
    (h : ∀ i r, ∑' k, ∫⁻ x, wt i 1 r x ∂(z k).1 ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ j, ε ≤ Ch (z j)) : False := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (Ch (tot z h) / ε)
  have h1 := sum_le_tot hE J z h
  have h2 : ∑ j ∈ Finset.range J, ε ≤ ∑ j ∈ Finset.range J, Ch (z j) :=
    Finset.sum_le_sum fun j _ => hz j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [div_lt_iff₀ hε] at hJ
  linarith

lemma wt_ball {R : ℝ} (i : Fin (n + 1)) (r : ℕ) {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) :
    wt i 1 r x ≤ ENNReal.ofReal ((1 + R) ^ r * Real.exp R) := by
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  have h1 := (le_abs_self _).trans ((co_le i x).trans hx)
  have : 0 ≤ R := (norm_nonneg x).trans hx
  rw [one_mul]; gcongr

/-- The extended cost is bounded on masses at most one living on a ball. -/
lemma ball_bound (hE : IsExt (ch (n := n)) C Ch k) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Mass n, z.1 Set.univ ≤ 1 → On z.1 R → Ch z ≤ B := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j : ℕ, ∃ z : Mass n, z.1 Set.univ ≤ 1 ∧ On z.1 R ∧ (2:ℝ) ^ j < Ch z :=
    fun j => hcon _ (by positivity)
  choose z hz1 hz2 hz3 using h1
  have fin : ∀ i r, ∑' j : ℕ, ∫⁻ x, wt i 1 r x ∂(algebraMap ℝ≥0 (Mass n) ((1/2) ^ j) * z j).1 ≠ ∞ := by
    intro i r
    set M := ENNReal.ofReal ((1 + R) ^ r * Real.exp R)
    have hle : ∀ j : ℕ, ∫⁻ x, wt i 1 r x ∂(algebraMap ℝ≥0 (Mass n) ((1/2) ^ j) * z j).1 ≤
        ((1/2 : ℝ≥0) : ℝ≥0∞) ^ j * M := by
      intro j
      rw [val_scal, lintegral_smul_measure, ← ENNReal.coe_pow]
      change (((1/2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) * _ ≤ _
      gcongr
      calc ∫⁻ x, wt i 1 r x ∂(z j).1 ≤ ∫⁻ x, M ∂(z j).1 := by
            apply lintegral_mono_ae
            filter_upwards [hz2 j] with x hx using wt_ball i r hx
        _ = M * (z j).1 Set.univ := by rw [lintegral_const]
        _ ≤ M * 1 := by gcongr; exact hz1 j
        _ = M := mul_one _
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) ENNReal.ofReal_ne_top
    refine (tsub_pos_of_lt ?_).ne'
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]; push_cast; norm_num
  refine no_family hE _ fin one_pos fun j => ?_
  rw [hE.smul]
  push_cast
  have := (hz3 j).le
  calc (1:ℝ) = (1/2) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    _ ≤ _ := by gcongr

/-- Repetition: an experiment with small log-likelihood ratios changes the cost little. -/
lemma small_change (hE : IsExt (ch (n := n)) C Ch k) {R B : ℝ}
    (hB : ∀ z : Mass n, z.1 Set.univ ≤ 1 → On z.1 (R + 1) → Ch z ≤ B)
    {q : Fin n → ℝ} (hq : ‖q‖ ≤ R) {ν : Mass n} (hν : IsExp ch ν) {N : ℕ} (hN : 0 < N)
    {η : ℝ} (hη : N * η ≤ 1) (hs : On ν.1 η) :
    |Ch (pt q * ν) - Ch (pt q)| ≤ B / N := by
  have hexp : ∀ j : ℕ, IsExp ch (ν ^ j) := by intro j i; rw [map_pow, hν i, one_pow]
  have step : ∀ j : ℕ, Ch (pt q * ν ^ j) = Ch (pt q) + j * (Ch (pt q * ν) - Ch (pt q)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hE.chain (pt q * ν ^ j) (pt q) ν (fun i => by rw [map_mul, hexp j i, mul_one]) hν
      rw [pow_succ, ← mul_assoc]; push_cast; linarith
  have hon : ∀ j : ℕ, On (ν ^ j).1 (j * η) := by
    intro j
    induction j with
    | zero => have := on_dirac (0 : Fin n → ℝ); simpa using this
    | succ j ih =>
      rw [pow_succ, val_mul]
      have := on_conv ih hs
      convert this using 1; push_cast; ring
  have mass1 : ∀ z : Mass n, ch 0 z = 1 → z.1 Set.univ ≤ 1 := by
    intro z hz; have := coe_ch 0 z; rw [hz] at this; simp [ma] at this; exact this.symm.le
  have hpt : ch 0 (pt q) = 1 := by apply NNReal.coe_injective; rw [ch_pt]; simp
  have mono : ∀ {z : Measure (Fin n → ℝ)} {a b : ℝ}, On z a → a ≤ b → On z b :=
    fun h hab => h.mono fun x hx => hx.trans hab
  have b0 := hB (pt q) (mass1 _ hpt) (mono (on_dirac q) (by linarith))
  have b1 := hB (pt q * ν ^ N) (mass1 _ (by rw [map_mul, hpt, hexp N 0, one_mul]))
    (mono (on_conv (on_dirac q) (hon N)) (by linarith))
  have n0 := hE.nonneg (pt q)
  have n1 := hE.nonneg (pt q * ν ^ N)
  rw [step N] at b1 n1
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [abs_le, le_div_iff₀ hNr, ← neg_div, div_le_iff₀ hNr]
  constructor <;> linarith

/-- The masses of something living near `c` are those of a point near `c`. -/
lemma loc_near {z : Mass n} {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ᵐ x ∂z.1, ‖x - c‖ ≤ δ)
    (hz : ∀ i, ch i z ≠ 0) : ‖loc (fun i => ch i z) - c‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  intro j
  have x0 : ch 0 z ≠ 0 := hz 0
  have hpos : ∀ i, (0:ℝ) < ch i z := fun i => by exact_mod_cast pos_iff_ne_zero.2 (hz i)
  have m0 : z.1 Set.univ = ch 0 z := by have := coe_ch 0 z; simpa [ma] using this.symm
  have up : (ch j.succ z : ℝ) ≤ Real.exp (c j + δ) * ch 0 z := by
    have : (ch j.succ z : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c j + δ)) * ch 0 z := by
      rw [coe_ch, ← m0, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      apply ENNReal.ofReal_le_ofReal
      have := (abs_le.1 ((norm_le_pi_norm (x - c) j).trans hx)).2
      rw [co_succ]; gcongr
      simp only [Pi.sub_apply] at this; linarith
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  have lo : Real.exp (c j - δ) * ch 0 z ≤ ch j.succ z := by
    have : ENNReal.ofReal (Real.exp (c j - δ)) * ch 0 z ≤ (ch j.succ z : ℝ≥0∞) := by
      rw [coe_ch j.succ, ← m0, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      apply ENNReal.ofReal_le_ofReal
      have := (abs_le.1 ((norm_le_pi_norm (x - c) j).trans hx)).1
      rw [co_succ]; gcongr
      simp only [Pi.sub_apply] at this; linarith
    have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hq : 0 < (ch j.succ z : ℝ) / ch 0 z := div_pos (hpos _) (hpos _)
  constructor
  · have : c j - δ ≤ loc (fun i => ch i z) j :=
      (Real.le_log_iff_exp_le hq).2 ((le_div_iff₀ (hpos 0)).2 lo)
    linarith
  · have : loc (fun i => ch i z) j ≤ c j + δ :=
      (Real.log_le_iff_le_exp hq).2 ((div_le_iff₀ (hpos 0)).2 up)
    linarith

/-- One small cell. -/
lemma cell (hE : IsExt (ch (n := n)) C Ch k) {R B ε δ : ℝ} {N : ℕ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hδN : N * (2 * δ) ≤ 1) (hB : ∀ z : Mass n, z.1 Set.univ ≤ 1 → On z.1 (R + 1) → Ch z ≤ B)
    {H : (Fin n → ℝ) → ℝ} (hH : ∀ p, Ch (pt p) = H p) (hHc : Continuous H)
    {c : Fin n → ℝ} (hc : ‖c‖ + δ ≤ R)
    (hu : ∀ p q, ‖p - c‖ ≤ δ → ‖q - c‖ ≤ δ → |H p - H q| ≤ ε)
    (z : Mass n) (hz : ∀ᵐ x ∂z.1, ‖x - c‖ ≤ δ) :
    |Ch z - ∫ x, H x ∂z.1| ≤ (B / N + ε) * ch 0 z := by
  by_cases h0 : ch 0 z = 0
  · have : z = 0 := by
      apply Mass.ext
      have := coe_ch 0 z; rw [h0] at this
      have h2 : z.1 Set.univ = 0 := by simpa [ma, eq_comm] using this
      exact Measure.measure_univ_eq_zero.1 h2
    subst this
    have hz0 : Ch 0 = 0 := by have := hE.smul 0 0; simpa using this
    rw [hz0]; simp
  have m0 : z.1 Set.univ = ch 0 z := by have := coe_ch 0 z; simpa [ma] using this.symm
  have hne : ∀ i, ch i z ≠ 0 := by
    intro i hi
    have h1 := coe_ch i z
    rw [hi, ma, ENNReal.coe_zero, eq_comm, lintegral_eq_zero_iff (by fun_prop)] at h1
    have : z.1 Set.univ = 0 := by
      have h2 : ∀ᵐ x ∂z.1, False := by
        filter_upwards [h1] with x hx
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
        exact absurd (Real.exp_pos (co i x)) (not_lt.2 hx)
      simpa [ae_iff] using h2
    rw [m0] at this; exact h0 (by exact_mod_cast this)
  set x := fun i => ch i z with hx
  set q := loc x with hq
  have hqc : ‖q - c‖ ≤ δ := loc_near hδ hz hne
  have hqR : ‖q‖ ≤ R := by
    have := norm_add_le (q - c) c; rw [sub_add_cancel] at this; linarith
  have cancel : pt q * pt (-q) = 1 := by rw [← pt_add, add_neg_cancel, pt_zero]
  have cs : algebraMap ℝ≥0 (Mass n) (x 0) * algebraMap ℝ≥0 (Mass n) (x 0)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (hne 0), map_one]
  set ν := algebraMap ℝ≥0 (Mass n) (x 0)⁻¹ * (pt (-q) * z) with hν
  have ez : z = algebraMap ℝ≥0 (Mass n) (x 0) * (pt q * ν) := by
    calc z = (algebraMap ℝ≥0 (Mass n) (x 0) * algebraMap ℝ≥0 (Mass n) (x 0)⁻¹) *
          ((pt q * pt (-q)) * z) := by rw [cs, cancel, one_mul, one_mul]
      _ = _ := by rw [hν]; ring
  have eν : IsExp ch ν := by
    intro i
    have h1 := congrArg (ch i) ez
    rw [← mul_assoc, map_mul, exists_atom x hne i] at h1
    have h2 : x i * ch i ν = x i * 1 := by rw [mul_one]; exact h1.symm
    exact mul_left_cancel₀ (hne i) h2
  have sν : On ν.1 (2 * δ) := by
    have h1 : ∀ᵐ y ∂(pt (-q) * z).1, ‖y‖ ≤ 2 * δ := by
      rw [val_mul]
      change ∀ᵐ y ∂(dirac (-q) ∗ z.1), _
      rw [dirac_conv]
      have hm : MeasurableSet {y : Fin n → ℝ | ‖y‖ ≤ 2 * δ} :=
        measurableSet_le measurable_norm measurable_const
      rw [ae_map_iff (by fun_prop) hm]
      filter_upwards [hz] with y hy
      have : -q + y = (y - c) - (q - c) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    rw [hν, On, val_scal]
    exact (Measure.ae_smul_measure h1 _)
  have hs := small_change hE hB hqR eν hN hδN sν
  have cz : Ch z = x 0 * Ch (pt q * ν) := by conv_lhs => rw [ez, hE.smul]
  have bi : |∫ y, H y ∂z.1 - x 0 * H q| ≤ ε * x 0 := by
    have hint : Integrable H z.1 := by
      refine Integrable.of_bound hHc.aestronglyMeasurable (|H q| + ε) ?_
      filter_upwards [hz] with y hy
      have h1 := hu y q hy hqc
      have := abs_sub_abs_le_abs_sub (H y) (H q)
      rw [Real.norm_eq_abs]; linarith
    have hreal : z.1.real Set.univ = x 0 := by rw [measureReal_def, m0]; rfl
    have e : ∫ y, H y ∂z.1 - x 0 * H q = ∫ y, (H y - H q) ∂z.1 := by
      rw [integral_sub hint (integrable_const _), integral_const, hreal, smul_eq_mul]
    rw [e, ← hreal, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hz] with y hy using hu y q hy hqc
  rw [hH] at hs
  have x0 : (0:ℝ) ≤ x 0 := (x 0).2
  have h1 : |x 0 * Ch (pt q * ν) - x 0 * H q| ≤ B / N * x 0 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg x0, mul_comm]; gcongr
  rw [cz]
  calc _ = |(x 0 * Ch (pt q * ν) - x 0 * H q) - (∫ y, H y ∂z.1 - x 0 * H q)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ B / N * x 0 + ε * x 0 := add_le_add h1 bi
    _ = _ := by ring
end AllLaws

section AllLaws2
open MeasureTheory Measure ENNReal Mass
variable {n : ℕ} {C Ch : Mass n → ℝ} {k : ℝ}

/-- A part of a mass. -/
noncomputable def part (z : Mass n) (s : Set (Fin n → ℝ)) : Mass n :=
  ⟨z.1.restrict s, fun i r => ne_top_of_le_ne_top (z.2 i r) (setLIntegral_le_lintegral _ _)⟩

lemma part_add (z : Mass n) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    part z s + part z sᶜ = z := Mass.ext (restrict_add_restrict_compl hs)

/-- An additive function that is bounded on the unit ball is continuous. -/
lemma cont_of_bdd (f : (Fin n → ℝ) →+ ℝ) (G : ℝ) (h : ∀ p, ‖p‖ ≤ 1 → |f p| ≤ G) : Continuous f := by
  apply continuous_of_continuousAt_zero
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G / ε)
  have hN1 : (0:ℝ) < N + 1 := by positivity
  refine ⟨1 / (N + 1), by positivity, fun {p} hp => ?_⟩
  rw [dist_zero_right] at hp
  rw [map_zero, dist_zero_right, Real.norm_eq_abs]
  have h1 : ‖(N + 1) • p‖ ≤ 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]
    push_cast
    rw [lt_div_iff₀ hN1] at hp; linarith
  have h2 := h _ h1
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((N + 1 : ℕ) : ℝ))] at h2
  push_cast at h2
  rw [div_lt_iff₀ hε] at hN
  by_contra hcon
  push Not at hcon
  have : (N + 1) * ε ≤ (N + 1) * |f p| := by gcongr
  nlinarith

/-- The value on single signals. -/
lemma atom_form (hE : IsExt (ch (n := n)) C Ch k) :
    ∃ (c : Fin (n + 1) → ℝ) (g : Fin (n + 1) → (Fin n → ℝ) →L[ℝ] ℝ),
      ∀ p, Ch (pt p) = ∑ i, Real.exp (co i p) * (c i + g i p) := by
  have hinj : Function.Injective (fun i : Fin (n + 1) => ((co i : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →+ ℝ)) := by
    intro i j hij
    have h : ∀ x : Fin n → ℝ, co i x = co j x := fun x => DFunLike.congr_fun hij x
    revert h
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h; have := h (Pi.single j 1); simp at this
    · intro h; have := h (Pi.single i 1); simp at this
    · intro h
      have := h (Pi.single i 1)
      by_cases hij : i = j
      · rw [hij]
      · simp [Ne.symm hij] at this
  obtain ⟨S, u, c, g, h1, h2⟩ := exp_poly hE pt pt_zero pt_add _ hinj (fun i p => ch_pt i p)
  have bd : ∀ i, ∃ G : ℝ, ∀ p, ‖p‖ ≤ 1 → |g i p| ≤ G := by
    intro i
    obtain ⟨B, hB0, hB⟩ := ball_bound hE (∑ q ∈ S i, ‖q‖ + 1)
    refine ⟨Real.exp 1 * (∑ q ∈ S i, |u i q| * B) + |c i|, fun p hp => ?_⟩
    have h3 : |∑ q ∈ S i, u i q * Ch (pt (q + p))| ≤ ∑ q ∈ S i, |u i q| * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul, abs_of_nonneg (hE.nonneg _)]
      gcongr
      apply hB
      · change (dirac (q + p)) Set.univ ≤ 1; simp
      · refine (on_dirac (q + p)).mono fun x hx => hx.trans ((norm_add_le _ _).trans ?_)
        have := Finset.single_le_sum (f := fun q : Fin n → ℝ => ‖q‖) (fun q _ => norm_nonneg q) hq
        exact add_le_add this hp
    rw [← h2 i p] at h3
    have h4 : c i + g i p = Real.exp (-(co i p)) * (Real.exp (co i p) * (c i + g i p)) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h5 : Real.exp (-(co i p)) ≤ Real.exp 1 := by
      gcongr; have := (abs_le.1 ((co_le i p).trans hp)).1; linarith
    have h6 : |c i + g i p| ≤ Real.exp 1 * (∑ q ∈ S i, |u i q| * B) := by
      rw [h4, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h5 h3 (abs_nonneg _) (Real.exp_pos _).le
    have h7 : g i p = (c i + g i p) - c i := by ring
    rw [h7]
    exact (abs_sub _ _).trans (add_le_add h6 le_rfl)
  choose G hG using bd
  refine ⟨c, fun i => (g i).toRealLinearMap (cont_of_bdd (g i) (G i) (hG i)), fun p => ?_⟩
  rw [h1]; rfl

/-- On bounded log-likelihood ratios the extended cost is the integral of its values on atoms. -/
lemma bounded_case (hE : IsExt (ch (n := n)) C Ch k) {H : (Fin n → ℝ) → ℝ}
    (hH : ∀ p, Ch (pt p) = H p) (hHc : Continuous H) (R : ℝ) (z : Mass n) (hz : On z.1 R) :
    Ch z = ∫ x, H x ∂z.1 := by
  rcases lt_or_ge R 0 with hR | hR
  · have : z = 0 := by
      apply Mass.ext
      have h2 : z.1 Set.univ = 0 := by
        have h3 : ∀ᵐ x ∂z.1, False := by
          filter_upwards [hz] with x hx; linarith [norm_nonneg x]
        simpa [ae_iff] using h3
      exact Measure.measure_univ_eq_zero.1 h2
    subst this
    have hz0 : Ch 0 = 0 := by have := hE.smul 0 0; simpa using this
    rw [hz0]; simp
  obtain ⟨B, hB0, hB⟩ := ball_bound hE (R + 1 + 1)
  have main : ∀ ε : ℝ, 0 < ε → |Ch z - ∫ x, H x ∂z.1| ≤ (ε + ε) * ch 0 z := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (B / ε) 1)
    have hN1 : (1:ℝ) < N := (le_max_right _ _).trans_lt hN
    have hN0 : 0 < N := by exact_mod_cast (zero_lt_one.trans hN1)
    have hBN : B / N ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      have := (le_max_left _ _).trans_lt hN
      rw [div_lt_iff₀ hε] at this; linarith
    have huc := (isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).uniformContinuousOn_of_continuous
      hHc.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, huc⟩ := huc ε hε
    set δ := min (η / 3) (1 / (2 * N)) with hδ
    have hN' : (0:ℝ) < N := by linarith
    have δ0 : 0 < δ := by rw [hδ]; positivity
    have δN : N * (2 * δ) ≤ 1 := by
      have : δ ≤ 1 / (2 * N) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have δ1 : δ ≤ 1 := by nlinarith
    have hu : ∀ c : Fin n → ℝ, ‖c‖ ≤ R → ∀ p q, ‖p - c‖ ≤ δ → ‖q - c‖ ≤ δ → |H p - H q| ≤ ε := by
      intro c hc p q hp hq
      have inb : ∀ p : Fin n → ℝ, ‖p - c‖ ≤ δ → p ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
        intro p hp
        rw [mem_closedBall_zero_iff]
        have := norm_add_le (p - c) c; rw [sub_add_cancel] at this; linarith
      have hd : dist p q < η := by
        rw [dist_eq_norm]
        have e : p - q = (p - c) - (q - c) := by abel
        rw [e]
        have h3 : δ ≤ η / 3 := min_le_left _ _
        have := norm_sub_le (p - c) (q - c); linarith
      have := huc p (inb p hp) q (inb q hq) hd
      rw [Real.dist_eq] at this; exact this.le
    obtain ⟨t, htR, htc⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).elim_nhds_subcover
      (fun c => Metric.closedBall c δ) (fun c _ => Metric.closedBall_mem_nhds c δ0)
    have intH : ∀ w : Mass n, On w.1 R → Integrable H w.1 := by
      intro w hw
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
        hHc.continuousOn
      refine Integrable.of_bound hHc.aestronglyMeasurable M ?_
      filter_upwards [hw] with x hx using hM x (mem_closedBall_zero_iff.2 hx)
    have ind : ∀ t : Finset (Fin n → ℝ), (∀ c ∈ t, c ∈ Metric.closedBall (0 : Fin n → ℝ) R) →
        ∀ w : Mass n, On w.1 R → (∀ᵐ x ∂w.1, x ∈ ⋃ c ∈ t, Metric.closedBall c δ) →
        |Ch w - ∫ x, H x ∂w.1| ≤ (ε + ε) * ch 0 w := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ w _ hw
        have : w = 0 := by
          apply Mass.ext
          have h2 : w.1 Set.univ = 0 := by simpa [ae_iff] using hw
          exact Measure.measure_univ_eq_zero.1 h2
        subst this
        have hz0 : Ch 0 = 0 := by have := hE.smul 0 0; simpa using this
        rw [hz0]; simp
      | insert c t _ ih =>
        intro ht w hwR hw
        have hms : MeasurableSet (Metric.closedBall c δ) := Metric.isClosed_closedBall.measurableSet
        have e := part_add w hms
        set w1 := part w (Metric.closedBall c δ) with hw1
        set w2 := part w (Metric.closedBall c δ)ᶜ with hw2
        have o1 : On w1.1 R := ae_restrict_of_ae hwR
        have o2 : On w2.1 R := ae_restrict_of_ae hwR
        have b1 : |Ch w1 - ∫ x, H x ∂w1.1| ≤ (B / N + ε) * ch 0 w1 := by
          have hcR := mem_closedBall_zero_iff.1 (ht c (Finset.mem_insert_self _ _))
          refine cell hE (R := R + 1) hN0 δ0.le δN hB hH hHc (c := c) (by linarith) (hu c hcR) w1 ?_
          have : ∀ᵐ x ∂w1.1, x ∈ Metric.closedBall c δ := ae_restrict_mem hms
          filter_upwards [this] with x hx
          rwa [Metric.mem_closedBall, dist_eq_norm] at hx
        have b2 := ih (fun c hc => ht c (Finset.mem_insert_of_mem hc)) w2 o2 (by
          have h1 : ∀ᵐ x ∂w2.1, x ∈ (Metric.closedBall c δ)ᶜ := ae_restrict_mem hms.compl
          have h2 : ∀ᵐ x ∂w2.1, x ∈ ⋃ c' ∈ insert c t, Metric.closedBall c' δ := ae_restrict_of_ae hw
          filter_upwards [h1, h2] with x hx1 hx2
          simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at hx2 ⊢
          obtain ⟨c', hc' | hc', hx3⟩ := hx2
          · subst hc'; exact absurd hx3 hx1
          · exact ⟨c', hc', hx3⟩)
        have eI : ∫ x, H x ∂w.1 = ∫ x, H x ∂w1.1 + ∫ x, H x ∂w2.1 := by
          conv_lhs => rw [← e]
          exact integral_add_measure (intH _ o1) (intH _ o2)
        have eC : Ch w = Ch w1 + Ch w2 := by conv_lhs => rw [← e, hE.add]
        have eM : (ch 0 w : ℝ) = ch 0 w1 + ch 0 w2 := by
          conv_lhs => rw [← e, map_add]
          push_cast; rfl
        rw [eI, eC, eM]
        have n1 : (0:ℝ) ≤ ch 0 w1 := (ch 0 w1).2
        have b1' : (B / N + ε) * (ch 0 w1 : ℝ) ≤ (ε + ε) * ch 0 w1 := by gcongr
        calc _ = |(Ch w1 - ∫ x, H x ∂w1.1) + (Ch w2 - ∫ x, H x ∂w2.1)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ (ε + ε) * ch 0 w1 + (ε + ε) * ch 0 w2 := add_le_add (b1.trans b1') b2
          _ = _ := by ring
    refine ind t htR z hz ?_
    filter_upwards [hz] with x hx using htc (mem_closedBall_zero_iff.2 hx)
  have lim : Filter.Tendsto (fun ε : ℝ => (ε + ε) * (ch 0 z : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous (fun ε : ℝ => (ε + ε) * (ch 0 z : ℝ)) := by fun_prop
    have h := this.tendsto 0
    simp only [add_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have : |Ch z - ∫ x, H x ∂z.1| ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
end AllLaws2

section AllLaws3
open MeasureTheory Measure ENNReal Mass
variable {n : ℕ} {C Ch : Mass n → ℝ} {k : ℝ}

/-- All log-likelihood ratios: unbounded ones cost nothing extra, since a sum of infinitely many
expensive tails would be a mass of infinite cost. -/
lemma general_case (hE : IsExt (ch (n := n)) C Ch k) {H : (Fin n → ℝ) → ℝ}
    (hH : ∀ p, Ch (pt p) = H p) (hHc : Continuous H) (hHi : ∀ z : Mass n, Integrable H z.1)
    (z : Mass n) : Ch z = ∫ x, H x ∂z.1 := by
  let s : ℕ → Set (Fin n → ℝ) := fun j => {x | (j:ℝ) < ‖x‖}
  have hs : ∀ j, MeasurableSet (s j) := fun j => measurableSet_lt measurable_const measurable_norm
  let τ : ℕ → Mass n := fun j => part z (s j)
  have hD : ∀ j, Ch z - ∫ x, H x ∂z.1 = Ch (τ j) - ∫ x, H x ∂(τ j).1 := by
    intro j
    have e := part_add z (hs j)
    have h1 : Ch (part z (s j)ᶜ) = ∫ x, H x ∂(part z (s j)ᶜ).1 := by
      refine bounded_case hE hH hHc j _ ?_
      have : ∀ᵐ x ∂(part z (s j)ᶜ).1, x ∈ (s j)ᶜ := ae_restrict_mem (hs j).compl
      filter_upwards [this] with x hx using not_lt.1 hx
    have eI : ∫ x, H x ∂z.1 = ∫ x, H x ∂(τ j).1 + ∫ x, H x ∂(part z (s j)ᶜ).1 := by
      conv_lhs => rw [← e]
      exact integral_add_measure (hHi _) (hHi _)
    have eC : Ch z = Ch (τ j) + Ch (part z (s j)ᶜ) := by conv_lhs => rw [← e, hE.add]
    rw [eI, eC, h1]; ring
  -- tails of integrable functions vanish
  have tail : ∀ f : (Fin n → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂z.1 ≠ ∞ →
      Filter.Tendsto (fun j => ∫⁻ x, f x ∂(τ j).1) Filter.atTop (nhds 0) := by
    intro f hf hfi
    have h1 : ∀ j, ∫⁻ x, f x ∂(τ j).1 = ∫⁻ x, (s j).indicator f x ∂z.1 :=
      fun j => (lintegral_indicator (hs j) f).symm
    simp_rw [h1]
    rw [show (0:ℝ≥0∞) = ∫⁻ x, (0:ℝ≥0∞) ∂z.1 by simp]
    apply tendsto_lintegral_of_dominated_convergence f
    · intro j; exact hf.indicator (hs j)
    · intro j; exact Filter.Eventually.of_forall fun x => Set.indicator_le_self _ _ x
    · exact hfi
    · refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      have : x ∉ s j := by
        intro hx
        have h2 : (j:ℝ) < ‖x‖ := hx
        have h3 : (J:ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [Set.indicator_of_notMem this]
  have tH : Filter.Tendsto (fun j => ∫ x, H x ∂(τ j).1) Filter.atTop (nhds 0) := by
    have h1 := tail (fun x => ENNReal.ofReal ‖H x‖) (by fun_prop) (by
      have := (hasFiniteIntegral_iff_norm _).1 (hHi z).2; exact this.ne)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h2
    exact norm_integral_le_lintegral_norm _
  set d := Ch z - ∫ x, H x ∂z.1 with hd
  have hd0 : 0 ≤ d := by
    have h1 : Filter.Tendsto (fun j => d + ∫ x, H x ∂(τ j).1) Filter.atTop (nhds (d + 0)) :=
      tH.const_add d
    rw [add_zero] at h1
    refine ge_of_tendsto h1 (Filter.Eventually.of_forall fun j => ?_)
    have := hD j; have h2 := hE.nonneg (τ j); linarith
  rcases hd0.eq_or_lt with h0 | hpos
  · linarith
  exfalso
  have pick : ∀ r : ℕ, ∃ j, (∀ i, ∫⁻ x, wt i 1 r x ∂(τ j).1 ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) ^ r) ∧
      d / 2 ≤ Ch (τ j) := by
    intro r
    have h1 : ∀ i, ∀ᶠ j in Filter.atTop, ∫⁻ x, wt i 1 r x ∂(τ j).1 ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) ^ r := by
      intro i
      refine (tail (wt i 1 r) (by fun_prop) (z.2 i r)).eventually_le_const ?_
      rw [← ENNReal.coe_pow]
      have : (0:ℝ≥0) < (1/2) ^ r := by positivity
      exact_mod_cast this
    have h2 : ∀ᶠ j in Filter.atTop, -(d/2) < ∫ x, H x ∂(τ j).1 :=
      tH.eventually_const_lt (by linarith)
    obtain ⟨j, hj1, hj2⟩ := ((Filter.eventually_all.2 h1).and h2).exists
    exact ⟨j, hj1, by have := hD j; linarith⟩
  choose j hj1 hj2 using pick
  refine no_family hE (fun r => τ (j r)) ?_ (half_pos hpos) hj2
  intro i r
  have hle : ∀ q : ℕ, ∫⁻ x, wt i 1 r x ∂(τ (j q)).1 ≤
      ((1/2 : ℝ≥0) : ℝ≥0∞) ^ q + (if q ∈ Finset.range r then ∫⁻ x, wt i 1 r x ∂z.1 else 0) := by
    intro q
    by_cases hq : q < r
    · rw [ite_eq_left (Finset.mem_range.2 hq)]
      exact (setLIntegral_le_lintegral _ _).trans le_add_self
    · refine le_trans ?_ le_self_add
      refine le_trans (lintegral_mono fun x => ?_) (hj1 q i)
      unfold wt
      apply ENNReal.ofReal_le_ofReal
      have : r ≤ q := not_lt.1 hq
      have h1 : 1 ≤ 1 + 1 * ‖x‖ := by linarith [norm_nonneg x]
      gcongr
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [tsum_add, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 ?_, ?_⟩
  · refine (tsub_pos_of_lt ?_).ne'
    rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]; push_cast; norm_num
  · rw [tsum_eq_sum (s := Finset.range r) (fun q hq => ite_eq_right hq)]
    refine ENNReal.sum_ne_top.2 fun q hq => ?_
    rw [ite_eq_left hq]; exact z.2 i r

/-- The vectors `e_0 = -(1,...,1)` and `e_1, ..., e_n`, which sum to zero. -/
noncomputable def ev (j : Fin (n + 1)) : Fin n → ℝ := Fin.cases (fun _ => -1) (fun j => Pi.single j 1) j

lemma ev_sum : ∑ j : Fin (n + 1), ev j = 0 := by
  rw [Fin.sum_univ_succ]
  ext l
  simp [ev, Finset.sum_apply, Pi.single_apply]

lemma ev_rep (p : Fin n → ℝ) : p = ∑ j, co j p • ev j := by
  rw [Fin.sum_univ_succ]
  ext l
  simp [ev, Finset.sum_apply, Pi.single_apply]

lemma lin_rep (g : (Fin n → ℝ) →L[ℝ] ℝ) (i : Fin (n + 1)) (p : Fin n → ℝ) :
    g p = ∑ j, -(g (ev j)) * (co i p - co j p) := by
  have h1 : ∑ j : Fin (n + 1), g (ev j) = 0 := by rw [← _root_.map_sum, ev_sum, map_zero]
  have h2 : g p = ∑ j, co j p * g (ev j) := by
    conv_lhs => rw [ev_rep p, _root_.map_sum]
    simp
  have h3 : ∑ j, -(g (ev j)) * (co i p - co j p) =
      ∑ j, co j p * g (ev j) - co i p * ∑ j, g (ev j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h1, h2]; ring

/-- A nonnegative function of this form has nonnegative weights off the diagonal. -/
lemma weights_nonneg (c : Fin (n + 1) → ℝ) (β : Fin (n + 1) → Fin (n + 1) → ℝ)
    (h : ∀ p : Fin n → ℝ, 0 ≤ ∑ a, Real.exp (co a p) * (c a + ∑ b, β a b * (co a p - co b p)))
    {i j : Fin (n + 1)} (hij : i ≠ j) : 0 ≤ β i j := by
  have key : ∀ w : Fin (n + 1) → ℝ, w i = 0 → (∀ a, a ≠ i → w a < 0) →
      0 ≤ ∑ b, β i b * (0 - w b) := by
    intro w hi hw
    have h1 : ∀ T : ℝ, 0 < T →
        0 ≤ ∑ a, Real.exp (T * w a) * (c a / T + ∑ b, β a b * (w a - w b)) := by
      intro T hT
      have h2 := h (fun l => T * (w l.succ - w 0))
      have h3 : ∀ a, co a (fun l => T * (w l.succ - w 0)) = T * (w a - w 0) := by
        intro a; refine Fin.cases ?_ (fun l => ?_) a <;> simp
      simp only [h3] at h2
      have h4 : ∑ a, Real.exp (T * w a) * (c a / T + ∑ b, β a b * (w a - w b)) =
          Real.exp (T * w 0) / T * ∑ a, Real.exp (T * (w a - w 0)) *
            (c a + ∑ b, β a b * (T * (w a - w 0) - T * (w b - w 0))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have e1 : ∑ b, β a b * (T * (w a - w 0) - T * (w b - w 0)) = T * ∑ b, β a b * (w a - w b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        have e2 : Real.exp (T * w a) = Real.exp (T * w 0) * Real.exp (T * (w a - w 0)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2]; field_simp
      rw [h4]; positivity
    have lim : Filter.Tendsto (fun T : ℝ => ∑ a, Real.exp (T * w a) * (c a / T + ∑ b, β a b * (w a - w b)))
        Filter.atTop (nhds (∑ a, (if a = i then 1 else 0) * (0 + ∑ b, β a b * (w a - w b)))) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      refine Filter.Tendsto.mul ?_ ((tendsto_const_nhds.div_atTop Filter.tendsto_id).add_const _)
      by_cases ha : a = i
      · subst ha; rw [ite_eq_left rfl]; simp [hi]
      · rw [ite_eq_right ha]
        exact Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg (hw a ha))
    have h5 := ge_of_tendsto lim (by
      filter_upwards [Filter.eventually_gt_atTop 0] with T hT using h1 T hT)
    simpa [hi] using h5
  have key2 : ∀ ε : ℝ, 0 < ε → 0 ≤ β i j + ε * ∑ b ∈ (Finset.univ.erase i).erase j, β i b := by
    intro ε hε
    have h1 := key (fun a => if a = i then 0 else if a = j then -1 else -ε) (by simp) (by
      intro a ha; rw [ite_eq_right ha]; split_ifs <;> linarith)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)] at h1
    have h2 : ∑ b ∈ (Finset.univ.erase i).erase j,
        β i b * (0 - (if b = i then 0 else if b = j then -1 else -ε)) =
        ε * ∑ b ∈ (Finset.univ.erase i).erase j, β i b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_erase] at hb
      rw [ite_eq_right hb.2.1, ite_eq_right hb.1]; ring
    rw [h2] at h1
    simpa [hij.symm] using h1
  have lim : Filter.Tendsto (fun ε : ℝ => β i j + ε * ∑ b ∈ (Finset.univ.erase i).erase j, β i b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (β i j)) := by
    have : Continuous (fun ε : ℝ => β i j + ε * ∑ b ∈ (Finset.univ.erase i).erase j, β i b) := by
      fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key2 ε hε

lemma int_wt (z : Mass n) (i : Fin (n + 1)) (r : ℕ) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x‖) ^ r * Real.exp (co i x)) z.1 := by
  refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
  have := z.2 i r
  simp only [wt, one_mul] at this
  exact this.lt_top

lemma int_lin (z : Mass n) (i : Fin (n + 1)) (c : ℝ) (g : (Fin n → ℝ) →L[ℝ] ℝ) :
    Integrable (fun x => Real.exp (co i x) * (c + g x)) z.1 := by
  refine ((int_wt z i 1).const_mul (|c| + ‖g‖)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]
  have h1 : ‖c + g x‖ ≤ |c| + ‖g‖ * ‖x‖ := (norm_add_le _ _).trans (add_le_add le_rfl (g.le_opNorm x))
  have h2 : |c| + ‖g‖ * ‖x‖ ≤ (|c| + ‖g‖) * (1 + ‖x‖) := by
    nlinarith [abs_nonneg c, norm_nonneg g, norm_nonneg x, mul_nonneg (abs_nonneg c) (norm_nonneg x)]
  calc _ ≤ Real.exp (co i x) * ((|c| + ‖g‖) * (1 + ‖x‖)) := by gcongr; exact h1.trans h2
    _ = _ := by ring

/-- **Theorem 1 on laws.** A nonnegative cost on the laws of log-likelihood ratios with all moments
that is additive for convolution and linear in dilution is a log-likelihood-ratio cost. -/
theorem llr_cost_of_laws (hC : IsCost (ch (n := n)) C) :
    ∃ β : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, 0 ≤ β i j) ∧ ∀ m : Mass n, IsExp ch m →
      C m = ∑ i, ∑ j, β i j * ∫ x, (co i x - co j x) * Real.exp (co i x) ∂m.1 := by
  obtain ⟨Ch, k, hE⟩ := exists_ext hC
    (fun μ ν hμ hν s t hst => cost_affine hC hasGeom hμ hν hst) ch_faithful
    (fun l => ⟨_, fun i => exists_atom (fun i => 1 + if i = l then 1 else 0)
      (fun i => by positivity) i⟩)
  obtain ⟨c, g, hcg⟩ := atom_form hE
  set H : (Fin n → ℝ) → ℝ := fun p => ∑ i, Real.exp (co i p) * (c i + g i p) with hH
  have hHc : Continuous H := by rw [hH]; fun_prop
  have hHi : ∀ z : Mass n, Integrable H z.1 := fun z =>
    integrable_finsetSum _ fun i _ => int_lin z i (c i) (g i)
  have gen := general_case hE hcg hHc hHi
  have one_exp : IsExp (ch (n := n)) 1 := fun i => map_one _
  have C1 : C 1 = 0 := by have := hC.mul 1 1 one_exp one_exp; rw [mul_one] at this; linarith
  have hk : k = ∑ i, c i := by
    have h1 := hE.exp 1 one_exp
    rw [C1, zero_add, ← pt_zero, hcg] at h1
    rw [← h1]; simp
  let β : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => if i = j then 0 else -(g i (ev j))
  have grep : ∀ i p, g i p = ∑ j, β i j * (co i p - co j p) := by
    intro i p
    rw [lin_rep (g i) i p]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [β, hij]
  refine ⟨β, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · simp [β, hij]
    · refine weights_nonneg c β (fun p => ?_) hij
      have h1 := hE.nonneg (pt p)
      rw [hcg] at h1
      simpa only [grep] using h1
  · intro m hm
    have h1 := hE.exp m hm
    rw [gen m, hk] at h1
    have mass : ∀ i, ∫ x, Real.exp (co i x) ∂m.1 = 1 := by
      intro i
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
        (by fun_prop : Continuous _).aestronglyMeasurable]
      have := coe_ch i m; rw [hm i] at this
      change (ma i m.1).toReal = 1
      rw [← this]; simp
    have h2 : ∫ x, H x ∂m.1 = ∑ i, (c i + ∑ j, β i j * ∫ x, (co i x - co j x) * Real.exp (co i x) ∂m.1) := by
      rw [hH, integral_finsetSum _ fun i _ => int_lin m i (c i) (g i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have i0 : Integrable (fun x => Real.exp (co i x)) m.1 := by
        have := int_lin m i 1 0; simpa using this
      have ij : ∀ j, Integrable (fun x => (co i x - co j x) * Real.exp (co i x)) m.1 := by
        intro j
        have := int_lin m i 0 (co i - co j)
        refine this.congr (Filter.Eventually.of_forall fun x => ?_)
        simp; ring
      have e : ∀ x, Real.exp (co i x) * (c i + g i x) =
          c i * Real.exp (co i x) + ∑ j, β i j * ((co i x - co j x) * Real.exp (co i x)) := by
        intro x; rw [grep, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [e]
      rw [integral_add (i0.const_mul _) (integrable_finsetSum _ fun j _ => (ij j).const_mul _),
        integral_const_mul, mass, mul_one, integral_finsetSum _ fun j _ => (ij j).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rw [h2, Finset.sum_add_distrib] at h1
    linarith
end AllLaws3

/-! ## Part E. The printed form: experiments on arbitrary signal spaces -/
section Printed
open MeasureTheory Measure ENNReal Mass InformationTheory

/-- An experiment on the states `0, ..., n`: a measurable signal space `S` with one probability
measure for each state, mutually absolutely continuous, such that for every state `i` all (mixed)
moments of the log-likelihood ratios `(log dμ_i/dμ_j)_j` under `μ_i` are finite. This is the class
`𝓔` of Pomatto, Strack and Tamuz. `llr μ ν` is Mathlib's `log (dμ/dν)`. -/
structure Experiment (n : ℕ) where
  S : Type
  [mS : MeasurableSpace S]
  μ : Fin (n + 1) → Measure S
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  ac : ∀ i j, μ i ≪ μ j
  moments : ∀ (i : Fin (n + 1)) (a : Fin (n + 1) → ℕ),
    Integrable (fun s => ∏ j, |llr (μ i) (μ j) s| ^ a j) (μ i)

attribute [instance] Experiment.mS Experiment.prob

variable {n : ℕ} {S : Type} [MeasurableSpace S]

/-- `F` is a version of the vector of log-likelihood ratios against state 0. -/
def Rep (μ : Fin (n + 1) → Measure S) (F : S → Fin n → ℝ) : Prop :=
  ∀ i, μ i = (μ 0).withDensity (fun s => ENNReal.ofReal (Real.exp (co i (F s))))

variable {μ : Fin (n + 1) → Measure S} [∀ i, IsProbabilityMeasure (μ i)] {F : S → Fin n → ℝ}

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma Rep.rel (h : Rep μ F) (hF : Measurable F) (i j : Fin (n + 1)) :
    μ i = (μ j).withDensity (fun s => ENNReal.ofReal (Real.exp (co i (F s) - co j (F s)))) := by
  rw [h j, ← withDensity_mul _ (by fun_prop) (by fun_prop), h i]
  congr 1
  ext s
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma Rep.ac (h : Rep μ F) (hF : Measurable F) (i j : Fin (n + 1)) : μ i ≪ μ j := by
  rw [h.rel hF i j]; exact withDensity_absolutelyContinuous _ _

lemma Rep.llr (h : Rep μ F) (hF : Measurable F) (i j : Fin (n + 1)) :
    llr (μ i) (μ j) =ᵐ[μ 0] fun s => co i (F s) - co j (F s) := by
  have h1 : (μ i).rnDeriv (μ j) =ᵐ[μ j] fun s => ENNReal.ofReal (Real.exp (co i (F s) - co j (F s))) := by
    have := rnDeriv_withDensity (μ j) (f := fun s => ENNReal.ofReal (Real.exp (co i (F s) - co j (F s))))
      (by fun_prop)
    rwa [← h.rel hF i j] at this
  filter_upwards [(h.ac hF 0 j).ae_le h1] with s hs
  rw [llr_def]; dsimp only
  rw [hs, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma Rep.lint (h : Rep μ F) (hF : Measurable F) (i : Fin (n + 1)) (r : ℕ) :
    ∫⁻ s, ENNReal.ofReal ((1 + ‖F s‖) ^ r) ∂(μ i) = ∫⁻ x, wt i 1 r x ∂(map F (μ 0)) := by
  rw [lintegral_map (by fun_prop) hF, h i,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun s => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, wt, one_mul, mul_comm]

lemma Rep.moments (h : Rep μ F) (hF : Measurable F) (hG : Good (map F (μ 0)))
    (i : Fin (n + 1)) (a : Fin (n + 1) → ℕ) :
    Integrable (fun s => ∏ j, |MeasureTheory.llr (μ i) (μ j) s| ^ a j) (μ i) := by
  have h1 : Integrable (fun s => (1 + ‖F s‖) ^ (∑ j, a j)) (μ i) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity),
      h.lint hF]
    exact (hG i _).lt_top
  refine (h1.const_mul (2 ^ (∑ j, a j))).mono' ?_ ?_
  · refine (Finset.measurable_prod _ fun j _ => ?_).aestronglyMeasurable
    have := measurable_llr (μ i) (μ j)
    exact (continuous_abs.measurable.comp this).pow_const _
  · have h2 : ∀ᵐ s ∂(μ i), ∀ j, MeasureTheory.llr (μ i) (μ j) s = co i (F s) - co j (F s) :=
      ae_all_iff.2 fun j => (h.ac hF i 0).ae_le (h.llr hF i j)
    filter_upwards [h2] with s hs
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have h3 : |MeasureTheory.llr (μ i) (μ j) s| ≤ 2 * (1 + ‖F s‖) := by
      rw [hs j]
      have := (abs_sub (co i (F s)) (co j (F s))).trans (add_le_add (co_le i _) (co_le j _))
      linarith
    gcongr

namespace Experiment

/-- The vector `(log dμ_j/dμ_0)_{j = 1..n}` of log-likelihood ratios. -/
noncomputable def loglik (e : Experiment n) (s : e.S) : Fin n → ℝ :=
  fun j => llr (e.μ j.succ) (e.μ 0) s

lemma loglik_meas (e : Experiment n) : Measurable e.loglik :=
  measurable_pi_iff.2 fun _ => measurable_llr _ _

/-- The law of the vector of log-likelihood ratios under state 0. By the standard characterisation
two experiments are Blackwell equivalent exactly if these laws agree. -/
noncomputable def law (e : Experiment n) : Measure (Fin n → ℝ) := map e.loglik (e.μ 0)

lemma rep (e : Experiment n) : Rep e.μ e.loglik := by
  intro i
  conv_lhs => rw [← withDensity_rnDeriv_eq _ _ (e.ac i 0)]
  refine withDensity_congr_ae ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · filter_upwards [rnDeriv_self (e.μ 0)] with s hs
    rw [hs]; simp
  · filter_upwards [exp_llr_of_ac' _ _ (e.ac 0 j.succ), rnDeriv_lt_top (e.μ j.succ) (e.μ 0)] with s h1 h2
    rw [co_succ, loglik, h1, ENNReal.ofReal_toReal h2.ne]

lemma law_eq (e : Experiment n) {F : e.S → Fin n → ℝ} (h : Rep e.μ F) (hF : Measurable F) :
    e.law = map F (e.μ 0) := by
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ s ∂(e.μ 0), ∀ j : Fin n, llr (e.μ j.succ) (e.μ 0) s = co j.succ (F s) - co 0 (F s) :=
    ae_all_iff.2 fun j => h.llr hF _ _
  filter_upwards [h2] with s hs
  ext j; rw [loglik, hs j]; simp

lemma law_good (e : Experiment n) : Good e.law := by
  intro i r
  rw [law, ← e.rep.lint e.loglik_meas i r]
  have h1 : ∀ j, Integrable (fun s => |llr (e.μ i) (e.μ j) s| ^ r) (e.μ i) := by
    intro j
    have := e.moments i (Pi.single j r)
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  have h2 : Integrable (fun s => 3 ^ r * (1 + ∑ j, |llr (e.μ i) (e.μ j) s| ^ r)) (e.μ i) :=
    ((integrable_const 1).add (integrable_finsetSum _ fun j _ => h1 j)).const_mul _
  have h3 : ∀ᵐ s ∂(e.μ i), ∀ j, llr (e.μ i) (e.μ j) s = co i (e.loglik s) - co j (e.loglik s) :=
    ae_all_iff.2 fun j => (e.ac i 0).ae_le (e.rep.llr e.loglik_meas i j)
  have h4 : Integrable (fun s => (1 + ‖e.loglik s‖) ^ r) (e.μ i) := by
    have := e.loglik_meas
    refine h2.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [h3] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j => |llr (e.μ i) (e.μ j) s|) ⟨0, Finset.mem_univ _⟩
    set t := |llr (e.μ i) (e.μ j₀) s| with ht
    have t0 : 0 ≤ t := abs_nonneg _
    have hn : ‖e.loglik s‖ ≤ 2 * t := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have a1 := hj₀ 0 (Finset.mem_univ _)
      have a2 := hj₀ j.succ (Finset.mem_univ _)
      rw [hs] at a1 a2
      have e1 : e.loglik s j = (co i (e.loglik s) - co 0 (e.loglik s)) -
          (co i (e.loglik s) - co j.succ (e.loglik s)) := by simp
      rw [e1, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    have hsum : t ^ r ≤ ∑ j, |llr (e.μ i) (e.μ j) s| ^ r :=
      Finset.single_le_sum (f := fun j => |llr (e.μ i) (e.μ j) s| ^ r) (fun j _ => by positivity)
        (Finset.mem_univ j₀)
    have hS : 0 ≤ ∑ j, |llr (e.μ i) (e.μ j) s| ^ r := Finset.sum_nonneg fun j _ => by positivity
    rcases le_total t 1 with h | h
    · calc (1 + ‖e.loglik s‖) ^ r ≤ 3 ^ r := by gcongr; linarith
        _ = 3 ^ r * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr; linarith
    · calc (1 + ‖e.loglik s‖) ^ r ≤ (3 * t) ^ r := by gcongr; linarith
        _ = 3 ^ r * t ^ r := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
  have := h4.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)] at this
  exact this.ne

/-- The law as an element of the semiring. -/
noncomputable def lawM (e : Experiment n) : Mass n := ⟨e.law, e.law_good⟩

lemma lawM_exp (e : Experiment n) : IsExp ch e.lawM := by
  intro i
  have h1 : (ch i e.lawM : ℝ≥0∞) = 1 := by
    rw [coe_ch]
    have := e.rep.lint e.loglik_meas i 0
    simp only [pow_zero, ENNReal.ofReal_one, lintegral_one, measure_univ, wt_exp] at this
    exact this.symm
  exact_mod_cast h1

/-- Build an experiment from a version of its log-likelihood ratios. -/
noncomputable def build (S : Type) [MeasurableSpace S] (μ : Fin (n + 1) → Measure S)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (F : S → Fin n → ℝ) (hF : Measurable F) (h : Rep μ F)
    (hG : Good (map F (μ 0))) : Experiment n where
  S := S
  μ := μ
  ac := h.ac hF
  moments := h.moments hF hG

lemma prod_rep (e e' : Experiment n) :
    Rep (fun i => (e.μ i).prod (e'.μ i)) (fun s => e.loglik s.1 + e'.loglik s.2) := by
  intro i
  have h1 := e.loglik_meas
  have h2 := e'.loglik_meas
  dsimp only
  conv_lhs => rw [e.rep i, e'.rep i]
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1; ext s
  rw [map_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma prod_law (e e' : Experiment n) :
    map (fun s : e.S × e'.S => e.loglik s.1 + e'.loglik s.2) ((e.μ 0).prod (e'.μ 0)) =
      e.law ∗ e'.law := by
  rw [law, law, Measure.conv, map_prod_map _ _ e.loglik_meas e'.loglik_meas,
    map_map (by fun_prop) (e.loglik_meas.prodMap e'.loglik_meas)]
  rfl

lemma pair_meas (e e' : Experiment n) :
    Measurable (fun s : e.S × e'.S => e.loglik s.1 + e'.loglik s.2) :=
  (e.loglik_meas.comp measurable_fst).add (e'.loglik_meas.comp measurable_snd)

/-- The product `e ⊗ e'`: observe both signals, independent given the state. -/
noncomputable def prod (e e' : Experiment n) : Experiment n :=
  build (e.S × e'.S) (fun i => (e.μ i).prod (e'.μ i)) (fun _ => inferInstance)
    (fun s => e.loglik s.1 + e'.loglik s.2) (pair_meas e e') (prod_rep e e')
    (by rw [prod_law]; exact (e.lawM * e'.lawM).2)

/-- The measures of the dilution: the signal of `e` with probability `α`, and otherwise the extra
signal `inr ()`, which says nothing. -/
noncomputable def dilμ (e : Experiment n) (α : ℝ≥0) (i : Fin (n + 1)) : Measure (e.S ⊕ Unit) :=
  α • map Sum.inl (e.μ i) + (1 - α) • dirac (Sum.inr ())

lemma dil_lint (e : Experiment n) (α : ℝ≥0) (i : Fin (n + 1)) {f : e.S ⊕ Unit → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂(e.dilμ α i) = α * ∫⁻ s, f (Sum.inl s) ∂(e.μ i) + ((1 - α : ℝ≥0) : ℝ≥0∞) * f (Sum.inr ()) := by
  rw [dilμ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf measurable_inl, lintegral_dirac' _ hf]
  rfl

lemma dil_meas (e : Experiment n) :
    Measurable (Sum.elim e.loglik (fun _ : Unit => (0 : Fin n → ℝ))) :=
  e.loglik_meas.sumElim measurable_const

lemma dil_rep (e : Experiment n) (α : ℝ≥0) :
    Rep (e.dilμ α) (Sum.elim e.loglik (fun _ : Unit => (0 : Fin n → ℝ))) := by
  intro i
  have h1 := e.dil_meas
  have h2 := e.loglik_meas
  refine ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun s => f (Sum.inl s) := hf.comp measurable_inl
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, e.dil_lint α i hf,
    e.dil_lint α 0 (by fun_prop)]
  congr 1
  · congr 1
    conv_lhs => rw [e.rep i]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf']
    rfl
  · simp

lemma dil_law (e : Experiment n) (α : ℝ≥0) :
    map (Sum.elim e.loglik (fun _ : Unit => (0 : Fin n → ℝ))) (e.dilμ α 0) =
      (algebraMap ℝ≥0 (Mass n) (1 - α) + algebraMap ℝ≥0 (Mass n) α * e.lawM).1 := by
  refine ext_of_lintegral _ fun f hf => ?_
  have e1 : (algebraMap ℝ≥0 (Mass n) (1 - α)).1 = (1 - α) • dirac 0 := rfl
  have e2 := e.dil_lint α 0 (hf.comp e.dil_meas)
  simp only [Function.comp_apply] at e2
  rw [lintegral_map hf e.dil_meas, e2, val_add, val_scal, e1,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    add_comm]
  congr 1
  change _ = (α : ℝ≥0∞) * ∫⁻ x, f x ∂(map e.loglik (e.μ 0))
  rw [lintegral_map hf e.loglik_meas]; rfl

/-- The dilution `α · e`: `e` with probability `α`, and otherwise an uninformative signal. -/
noncomputable def dil (e : Experiment n) (α : ℝ≥0) (hα : α ≤ 1) : Experiment n :=
  build (e.S ⊕ Unit) (e.dilμ α) (fun i => ⟨by
      have := e.dil_lint α i (f := fun _ => 1) measurable_const
      simp only [lintegral_one, measure_univ, mul_one] at this
      rw [this, ← ENNReal.coe_add, add_tsub_cancel_of_le hα, ENNReal.coe_one]⟩)
    (Sum.elim e.loglik (fun _ => 0)) e.dil_meas (e.dil_rep α)
    (by rw [dil_law]; exact Subtype.property _)

lemma lawM_prod (e e' : Experiment n) : (e.prod e').lawM = e.lawM * e'.lawM := by
  apply Mass.ext
  change (e.prod e').law = e.law ∗ e'.law
  rw [← prod_law]
  exact (e.prod e').law_eq (prod_rep e e') (pair_meas e e')

lemma lawM_dil (e : Experiment n) (α : ℝ≥0) (hα : α ≤ 1) : (e.dil α hα).lawM =
    algebraMap ℝ≥0 (Mass n) (1 - α) + algebraMap ℝ≥0 (Mass n) α * e.lawM := by
  apply Mass.ext
  rw [← dil_law]
  exact (e.dil α hα).law_eq (e.dil_rep α) e.dil_meas

/-- The experiment whose signal is the vector of log-likelihood ratios itself. -/
noncomputable def ofLaw (m : Mass n) (hm : IsExp ch m) : Experiment n :=
  have h0 : m.1.withDensity (fun x => ENNReal.ofReal (Real.exp (co 0 x))) = m.1 := by simp
  build (Fin n → ℝ) (fun i => m.1.withDensity fun x => ENNReal.ofReal (Real.exp (co i x)))
    (fun i => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have := coe_ch i m; rw [hm i] at this; exact this.symm⟩)
    id measurable_id (fun i => by dsimp only; rw [h0]; rfl)
    (by rw [h0, Measure.map_id]; exact m.2)

lemma lawM_ofLaw (m : Mass n) (hm : IsExp ch m) : (ofLaw m hm).lawM = m := by
  have h0 : m.1.withDensity (fun x => ENNReal.ofReal (Real.exp (co 0 x))) = m.1 := by simp
  apply Mass.ext
  have h1 := (ofLaw m hm).law_eq (F := id) (fun i => by
    change m.1.withDensity _ = (m.1.withDensity _).withDensity _
    rw [h0]; rfl) measurable_id
  exact h1.trans (Measure.map_id.trans h0)

/-- Kullback-Leibler divergences of an experiment, read off its law. -/
lemma kl_eq (e : Experiment n) (i j : Fin (n + 1)) :
    (klDiv (e.μ i) (e.μ j)).toReal = ∫ x, (co i x - co j x) * Real.exp (co i x) ∂e.lawM.1 := by
  have hm := e.loglik_meas
  rw [toReal_klDiv_of_measure_eq (e.ac i j) (by simp),
    integral_congr_ae ((e.ac i 0).ae_le (e.rep.llr hm i j))]
  change _ = ∫ x, _ ∂(map e.loglik (e.μ 0))
  rw [integral_map hm.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  conv_lhs => rw [e.rep i]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- All divergences of an experiment in the class are finite. -/
lemma kl_ne_top (e : Experiment n) (i j : Fin (n + 1)) : klDiv (e.μ i) (e.μ j) ≠ ∞ := by
  refine klDiv_ne_top (e.ac i j) ?_
  have := e.moments i (Pi.single j 1)
  refine (integrable_norm_iff (measurable_llr _ _).aestronglyMeasurable).1
    (this.congr (Filter.Eventually.of_forall fun s => ?_))
  dsimp only
  rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, pow_one, Real.norm_eq_abs]

end Experiment

/-- The axioms of Pomatto, Strack and Tamuz without continuity, for a cost with values in `[0,∞)`:
invariance under Blackwell equivalence (equal laws of the log-likelihood ratios), additivity over
independent experiments, and linearity in dilution. -/
structure CostAxioms (C : Experiment n → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ C e
  blackwell : ∀ e e', e.law = e'.law → C e = C e'
  additive : ∀ e e', C (e.prod e') = C e + C e'
  dilution : ∀ e (α : ℝ≥0) (hα : α ≤ 1), C (e.dil α hα) = α * C e

/-- The log-likelihood-ratio cost with weights `β`. -/
noncomputable def llrCost (β : Fin (n + 1) → Fin (n + 1) → ℝ) (e : Experiment n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * (klDiv (e.μ i) (e.μ j)).toReal

/-- **The continuity axiom is not needed.** A cost that satisfies the axioms is a
log-likelihood-ratio cost with nonnegative weights. -/
theorem llr_cost_of_axioms {C : Experiment n → ℝ} (hC : CostAxioms C) :
    ∃ β : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, 0 ≤ β i j) ∧ ∀ e, C e = llrCost β e := by
  classical
  let C' : Mass n → ℝ := fun m => if h : IsExp ch m then C (Experiment.ofLaw m h) else 0
  have hC' : ∀ e : Experiment n, C' e.lawM = C e := by
    intro e
    simp only [C', dite_eq_left e.lawM_exp]
    exact hC.blackwell _ _ (congrArg Subtype.val (Experiment.lawM_ofLaw _ e.lawM_exp))
  have ax : IsCost (ch (n := n)) C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      simp only [C', dite_eq_left hm]; exact hC.nonneg _
    · intro m m' hm hm'
      have h1 := Experiment.lawM_ofLaw m hm
      have h2 := Experiment.lawM_ofLaw m' hm'
      rw [← h1, ← h2, ← Experiment.lawM_prod, hC', hC', hC', hC.additive]
    · intro α m hα hm
      have h1 := Experiment.lawM_ofLaw m hm
      rw [← h1, ← Experiment.lawM_dil _ α hα, hC', hC', hC.dilution]
  obtain ⟨β, hβ, h⟩ := llr_cost_of_laws ax
  refine ⟨β, hβ, fun e => ?_⟩
  rw [← hC' e, h _ e.lawM_exp, llrCost]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, zero_mul, integral_zero, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [e.kl_eq]

lemma int_div (z : Mass n) (i j : Fin (n + 1)) :
    Integrable (fun x : Fin n → ℝ => (co i x - co j x) * Real.exp (co i x)) z.1 := by
  refine (int_lin z i 0 (co i - co j)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp; ring

lemma int_mass (m : Mass n) (hm : IsExp ch m) (i : Fin (n + 1)) :
    ∫ x, Real.exp (co i x) ∂m.1 = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    (by fun_prop : Continuous _).aestronglyMeasurable]
  have := coe_ch i m; rw [hm i] at this
  change (ma i m.1).toReal = 1
  rw [← this]; simp

/-- Divergences add over independent experiments. -/
lemma kl_prod (e e' : Experiment n) (i j : Fin (n + 1)) :
    (klDiv ((e.prod e').μ i) ((e.prod e').μ j)).toReal =
      (klDiv (e.μ i) (e.μ j)).toReal + (klDiv (e'.μ i) (e'.μ j)).toReal := by
  rw [Experiment.kl_eq, Experiment.kl_eq, Experiment.kl_eq, Experiment.lawM_prod]
  have hi := int_div (e.lawM * e'.lawM) i j
  rw [val_mul] at hi ⊢
  rw [integral_conv hi]
  have i0 : ∀ z : Mass n, Integrable (fun x => Real.exp (co i x)) z.1 := by
    intro z; have := int_lin z i 1 0; simpa using this
  have inner : ∀ x, ∫ y, (co i (x + y) - co j (x + y)) * Real.exp (co i (x + y)) ∂e'.lawM.1 =
      (co i x - co j x) * Real.exp (co i x) + Real.exp (co i x) *
        ∫ y, (co i y - co j y) * Real.exp (co i y) ∂e'.lawM.1 := by
    intro x
    have e1 : ∀ y, (co i (x + y) - co j (x + y)) * Real.exp (co i (x + y)) =
        ((co i x - co j x) * Real.exp (co i x)) * Real.exp (co i y) +
        Real.exp (co i x) * ((co i y - co j y) * Real.exp (co i y)) := by
      intro y; rw [map_add, map_add, Real.exp_add]; ring
    simp_rw [e1]
    rw [integral_add ((i0 _).const_mul _) ((int_div _ i j).const_mul _), integral_const_mul,
      integral_const_mul, int_mass _ e'.lawM_exp, mul_one]
  simp_rw [inner]
  rw [integral_add (int_div _ i j) ((i0 _).mul_const _), integral_mul_const,
    int_mass _ e.lawM_exp, one_mul]

/-- Divergences are linear in dilution. -/
lemma kl_dil (e : Experiment n) (α : ℝ≥0) (hα : α ≤ 1) (i j : Fin (n + 1)) :
    (klDiv ((e.dil α hα).μ i) ((e.dil α hα).μ j)).toReal = α * (klDiv (e.μ i) (e.μ j)).toReal := by
  rw [Experiment.kl_eq, Experiment.kl_eq, Experiment.lawM_dil]
  have e1 : (algebraMap ℝ≥0 (Mass n) (1 - α)).1 = (1 - α) • dirac 0 := rfl
  have h1 := int_div (algebraMap ℝ≥0 (Mass n) (1 - α)) i j
  have h2 := int_div (algebraMap ℝ≥0 (Mass n) α * e.lawM) i j
  rw [val_add, integral_add_measure h1 h2, val_scal, e1, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac]
  simp [NNReal.smul_def]

/-- The converse: a log-likelihood-ratio cost with nonnegative weights satisfies the axioms. -/
theorem axioms_of_llrCost (β : Fin (n + 1) → Fin (n + 1) → ℝ) (hβ : ∀ i j, 0 ≤ β i j) :
    CostAxioms (llrCost (n := n) β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hβ i j) ENNReal.toReal_nonneg
  · intro e e' h
    have h' : e.lawM = e'.lawM := Mass.ext h
    simp only [llrCost, Experiment.kl_eq, h']
  · intro e e'
    simp only [llrCost, kl_prod, mul_add, Finset.sum_add_distrib]
  · intro e α hα
    simp only [llrCost, kl_dil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 1.** On the class of experiments with all moments finite, for any finite number of
states, a cost with values in `[0,∞)` is invariant under Blackwell equivalence, additive over
independent experiments and linear in dilution if and only if it is a log-likelihood-ratio cost
with nonnegative weights. No continuity is assumed. -/
theorem continuity_axiom_redundant (C : Experiment n → ℝ) :
    CostAxioms C ↔ ∃ β : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, 0 ≤ β i j) ∧ ∀ e, C e = llrCost β e := by
  refine ⟨llr_cost_of_axioms, fun ⟨β, hβ, h⟩ => ?_⟩
  have : C = llrCost β := funext h
  rw [this]; exact axioms_of_llrCost β hβ

end Printed

end PST

#print axioms PST.llr_cost_of_laws
#print axioms PST.continuity_axiom_redundant
