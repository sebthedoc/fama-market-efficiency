import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Admati and Pfleiderer (1986), p. 430: no feasible allocation earns more than personalized signals

Normal variables with mean zero are vectors of a real inner product space `H`; covariance is the inner product.
Traders are the points of a probability space `Ω` in which a single trader has no weight (the paper: [0,1]).
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace AP86

attribute [-simp] real_inner_self_eq_norm_sq inner_self_eq_norm_sq_to_K

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The primitives: payoff `F` (variance 1), the seller's error `θ` (variance `s`), supply `Z` (variance `σ`), independent. -/
structure Market (F θ Z : H) (s σ : ℝ) : Prop where
  hF : ⟪F, F⟫ = 1
  hθ : ⟪θ, θ⟫ = s
  hZ : ⟪Z, Z⟫ = σ
  hFθ : ⟪F, θ⟫ = 0
  hFZ : ⟪F, Z⟫ = 0
  hθZ : ⟪θ, Z⟫ = 0

/-- The signal of a trader: the seller's information `F + θ` plus the added noise. -/
def Y (F θ : H) (ε : Ω → H) (v : Ω) : H := F + θ + ε v

/-- Forecast error of trader `v`, who uses the coefficient `β v` on the signal and `γ v` on the price. -/
def res (F θ : H) (ε : Ω → H) (P : H) (β γ : Ω → ℝ) (v : Ω) : H := F - β v • Y F θ ε v - γ v • P

/-- Order of a trader with exponential utility and risk tolerance `ρ`: `ρ (forecast - price) / residual variance`. -/
noncomputable def order (F θ : H) (ε : Ω → H) (P : H) (β γ : Ω → ℝ) (ρ : ℝ) (v : Ω) : H :=
  (ρ / ‖res F θ ε P β γ v‖ ^ 2) • (β v • Y F θ ε v + γ v • P - P)

/-- A feasible allocation with its rational expectations equilibrium. `I` is the set of informed traders; `ε` are the
added noises, independent of `F, θ, Z`, with any covariances among them. Forecasts are the best linear ones given signal
and price (given the price alone for the uninformed), and orders add up to the supply. -/
structure IsEquilibrium (μ : Measure Ω) (F θ Z : H) (ρ : ℝ) (I : Set Ω) (ε : Ω → H) (P : H) (β γ : Ω → ℝ) : Prop where
  noiseF : ∀ v, ⟪ε v, F⟫ = 0
  noiseθ : ∀ v, ⟪ε v, θ⟫ = 0
  noiseZ : ∀ v, ⟪ε v, Z⟫ = 0
  fcPrice : ∀ v, ⟪res F θ ε P β γ v, P⟫ = 0
  fcSignal : ∀ v ∈ I, ⟪res F θ ε P β γ v, Y F θ ε v⟫ = 0
  uninformed : ∀ v ∉ I, β v = 0
  resPos : ∀ v, res F θ ε P β γ v ≠ 0
  int₁ : Integrable (fun v => β v / ‖res F θ ε P β γ v‖ ^ 2) μ
  int₂ : Integrable (fun v => (1 - γ v) / ‖res F θ ε P β γ v‖ ^ 2) μ
  clearInt : ∀ y : H, Integrable (fun v => ⟪order F θ ε P β γ ρ v, y⟫) μ
  clear : ∀ y : H, ∫ v, ⟪order F θ ε P β γ ρ v, y⟫ ∂μ = ⟪Z, y⟫

/-- What the seller earns: `(ρ/2) log (Var(F | P) / Var(F | signal, P))`, summed over traders. `g` is the coefficient of
the forecast from the price alone. -/
noncomputable def profit (μ : Measure Ω) (F θ : H) (ρ : ℝ) (ε : Ω → H) (P : H) (β γ : Ω → ℝ) (g : ℝ) : ℝ :=
  ∫ v, ρ / 2 * Real.log (‖F - g • P‖ ^ 2 / ‖res F θ ε P β γ v‖ ^ 2) ∂μ

/-- Gain from the signals when the total weight on signals is `A` and noises average out. -/
noncomputable def φ (s k A : ℝ) : ℝ := k * A / (A ^ 2 * (1 + s) + k)

/-- `A₀` maximizes `φ` over the reachable range `0 < A`, `s A ≤ 1`. -/
def IsBest (s k A₀ : ℝ) : Prop :=
  0 < A₀ ∧ s * A₀ ≤ 1 ∧ ((1 + s) * A₀ ^ 2 = k ∨ (s * A₀ = 1 ∧ (1 + s) * A₀ ^ 2 ≤ k))

lemma exists_isBest {s k : ℝ} (hs : 0 ≤ s) (hk : 0 < k) : ∃ A₀, IsBest s k A₀ := by
  have hq : 0 < k / (1 + s) := by positivity
  have hsq : Real.sqrt (k / (1 + s)) ^ 2 = k / (1 + s) := Real.sq_sqrt hq.le
  by_cases h : s * Real.sqrt (k / (1 + s)) ≤ 1
  · refine ⟨_, Real.sqrt_pos.2 hq, h, Or.inl ?_⟩
    rw [hsq]; field_simp
  · push Not at h
    have hs0 : 0 < s := by
      rcases hs.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; norm_num at h
    refine ⟨1 / s, by positivity, by field_simp; exact le_rfl, Or.inr ⟨by field_simp, ?_⟩⟩
    have h1 : 1 / s ≤ Real.sqrt (k / (1 + s)) := by
      rw [div_le_iff₀ hs0]; linarith
    have h2 : (1 / s) ^ 2 ≤ k / (1 + s) := by
      rw [← hsq]; exact pow_le_pow_left₀ (by positivity) h1 2
    calc (1 + s) * (1 / s) ^ 2 ≤ (1 + s) * (k / (1 + s)) := by gcongr
      _ = k := by field_simp

lemma φ_le {s k A A₀ : ℝ} (hs : 0 ≤ s) (hk : 0 < k) (_hA : 0 ≤ A) (hsA : s * A ≤ 1) (h : IsBest s k A₀) :
    φ s k A ≤ φ s k A₀ := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold φ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ (A₀ - A) * (k - (1 + s) * (A * A₀)) := by
    rcases h2 with h2 | ⟨h2, h3⟩
    · have : (A₀ - A) * (k - (1 + s) * (A * A₀)) = (1 + s) * A₀ * (A₀ - A) ^ 2 := by rw [← h2]; ring
      rw [this]; positivity
    · have hs0 : 0 < s := by
        rcases hs.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at h2; norm_num at h2
      have hle : A ≤ A₀ := by
        have : s * A ≤ s * A₀ := by linarith
        exact le_of_mul_le_mul_left this hs0
      have : (1 + s) * (A * A₀) ≤ (1 + s) * A₀ ^ 2 := by
        have : A * A₀ ≤ A₀ ^ 2 := by nlinarith
        gcongr
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hk.le key]

/-- Algebra of one trader's regression. `a = β/τ`, `B` the noise variance of the price signal, `c` the covariance of the
trader's noise with the average noise, `e` the variance of the trader's noise. -/
lemma regression {s k e c Q A β g τ : ℝ} (hτ : 0 < τ) (hk : 0 < k) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (h1 : 1 - β * (1 + s + e) - g * (A * (1 + s) + c) = 0 ∨ β = 0)
    (h2 : A - β * (A * (1 + s) + c) - g * (A ^ 2 * (1 + s) + Q + k) = 0)
    (h3 : τ = 1 - β - g * A) :
    (β / τ) ^ 2 * ((s + e) * (A ^ 2 * s + Q + k) - (A * s + c) ^ 2) = β / τ * (Q + k - A * c) ∧
    (1 - A ^ 2 / (A ^ 2 * (1 + s) + Q + k)) / τ
      = 1 + β / τ * (Q + k - A * c) / (A ^ 2 * (1 + s) + Q + k) := by
  have hV : 0 < A ^ 2 * (1 + s) + Q + k := by positivity
  have hτ' := hτ.ne'
  constructor
  · rcases h1 with h1 | h1
    · have e1 : τ = β * (s + e) + g * (A * s + c) := by rw [h3]; linarith
      have e2 : A * τ = β * (A * s + c) + g * (A ^ 2 * s + Q + k) := by rw [h3]; linarith
      have e3 : β * ((s + e) * (A ^ 2 * s + Q + k) - (A * s + c) ^ 2) = τ * (Q + k - A * c) := by
        linear_combination (-(A ^ 2 * s + Q + k)) * e1 + (A * s + c) * e2
      field_simp
      linear_combination β * e3
    · simp [h1]
  · field_simp
    rw [h3]
    linear_combination (-(A)) * h2

section bound

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F θ Z : H} {s σ ρ : ℝ} {I : Set Ω} {ε : Ω → H} {P : H}
  {β γ : Ω → ℝ} {g : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Upper bound.** Whatever the covariances of the added noises and whoever is informed, the seller earns at most
`(ρ/2) log (1 + φ(A₀))`. -/
theorem profit_le (hm : Market F θ Z s σ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h : IsEquilibrium μ F θ Z ρ I ε P β γ) (hg : ⟪F - g • P, P⟫ = 0) {A₀ : ℝ} (hA₀ : IsBest s (σ / ρ ^ 2) A₀) :
    profit μ F θ ρ ε P β γ g ≤ ρ / 2 * Real.log (1 + φ s (σ / ρ ^ 2) A₀) := by
  have hs : 0 ≤ s := by rw [← hm.hθ]; exact real_inner_self_nonneg
  set k := σ / ρ ^ 2 with hkdef
  have hk : 0 < k := by positivity
  set τ : Ω → ℝ := fun v => ‖res F θ ε P β γ v‖ ^ 2 with hτdef
  have hτ : ∀ v, 0 < τ v := fun v => by
    have := norm_pos_iff.2 (h.resPos v); positivity
  set a : Ω → ℝ := fun v => β v / τ v with ha
  set d : Ω → ℝ := fun v => (1 - γ v) / τ v with hd
  have hia : Integrable a μ := h.int₁
  have hid : Integrable d μ := h.int₂
  set A := ∫ v, a v ∂μ with hAdef
  set c₀ := ∫ v, d v ∂μ with hc₀
  -- the weighted sum of signals
  set X : H := c₀ • P + (1 / ρ) • Z with hX
  have hord : ∀ v y, a v * ⟪Y F θ ε v, y⟫ = (1 / ρ) * ⟪order F θ ε P β γ ρ v, y⟫ + d v * ⟪P, y⟫ := by
    intro v y
    have := (hτ v).ne'
    simp only [order, inner_smul_left, inner_sub_left, inner_add_left, ha, hd, RCLike.conj_to_real]
    change _ = 1 / ρ * (ρ / τ v * _) + _
    field_simp
    ring
  have hXint : ∀ y, Integrable (fun v => a v * ⟪Y F θ ε v, y⟫) μ := by
    intro y
    simp_rw [hord]
    exact ((h.clearInt y).const_mul _).add (hid.mul_const _)
  have hXeq : ∀ y, ∫ v, a v * ⟪Y F θ ε v, y⟫ ∂μ = ⟪X, y⟫ := by
    intro y
    simp_rw [hord]
    rw [integral_add ((h.clearInt y).const_mul _) (hid.mul_const _), integral_const_mul, integral_mul_const, h.clear y]
    simp only [hX, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hθF : ⟪θ, F⟫ = 0 := by rw [real_inner_comm]; exact hm.hFθ
  have hZF : ⟪Z, F⟫ = 0 := by rw [real_inner_comm]; exact hm.hFZ
  have hZθ : ⟪Z, θ⟫ = 0 := by rw [real_inner_comm]; exact hm.hθZ
  have YF : ∀ v, ⟪Y F θ ε v, F⟫ = 1 := fun v => by
    simp [Y, inner_add_left, h.noiseF v, hθF, hm.hF]
  have Yθ : ∀ v, ⟪Y F θ ε v, θ⟫ = s := fun v => by
    simp [Y, inner_add_left, h.noiseθ v, hm.hFθ, hm.hθ]
  have YZ : ∀ v, ⟪Y F θ ε v, Z⟫ = 0 := fun v => by
    simp [Y, inner_add_left, h.noiseZ v, hm.hFZ, hm.hθZ]
  have XF : ⟪X, F⟫ = A := by rw [← hXeq]; simp_rw [YF, mul_one]; rfl
  have Xθ : ⟪X, θ⟫ = A * s := by rw [← hXeq]; simp_rw [Yθ]; rw [integral_mul_const]
  have XZ : ⟪X, Z⟫ = 0 := by rw [← hXeq]; simp_rw [YZ, mul_zero]; simp
  have hc0 : c₀ ≠ 0 := by
    intro h0
    rw [hX, h0, zero_smul, zero_add, inner_smul_left, hm.hZ] at XZ
    simp only [RCLike.conj_to_real] at XZ
    have : 0 < 1 / ρ * σ := by positivity
    linarith
  -- the average noise
  set η : H := X - A • (F + θ) with hη
  set Q := ⟪η, η⟫ with hQdef
  have hQ : 0 ≤ Q := real_inner_self_nonneg
  have ηF : ⟪η, F⟫ = 0 := by
    simp [hη, inner_sub_left, inner_add_left, inner_smul_left, XF, hm.hF, hθF]
  have ηθ : ⟪η, θ⟫ = 0 := by
    simp [hη, inner_sub_left, inner_add_left, inner_smul_left, Xθ, hm.hFθ, hm.hθ]
  have ηZ : ⟪η, Z⟫ = 0 := by
    simp [hη, inner_sub_left, inner_add_left, inner_smul_left, XZ, hm.hFZ, hm.hθZ]
  set c : Ω → ℝ := fun v => ⟪ε v, η⟫ with hc
  have Yη : ∀ v, ⟪Y F θ ε v, η⟫ = c v := fun v => by
    simp [Y, inner_add_left, hc, real_inner_comm η F, real_inner_comm η θ, ηF, ηθ]
  have hac : Integrable (fun v => a v * c v) μ := by
    have := hXint η; simp_rw [Yη] at this; exact this
  have hacQ : ∫ v, a v * c v ∂μ = Q := by
    have h1 := hXeq η
    simp_rw [Yη] at h1
    rw [h1]
    have : X = η + A • (F + θ) := by rw [hη]; abel
    rw [this, inner_add_left, inner_smul_left, inner_add_left, real_inner_comm η F, real_inner_comm η θ, ηF, ηθ]
    simp [hQdef]
  -- the price signal
  have hprice : c₀ • P = A • (F + θ) + η - (1 / ρ) • Z := by rw [hη, hX]; abel
  have hP : P = (1 / c₀) • (A • (F + θ) + η - (1 / ρ) • Z) := by
    rw [← hprice, smul_smul]; field_simp; simp
  set W : H := A • (F + θ) + η - (1 / ρ) • Z with hW
  have WF : ⟪F, W⟫ = A := by
    simp [hW, inner_sub_right, inner_add_right, inner_smul_right, hm.hF, hm.hFθ, hm.hFZ, real_inner_comm η F, ηF]
  have hkσ : (1 / ρ) * ((1 / ρ) * σ) = k := by rw [hkdef]; field_simp
  have WW : ⟪W, W⟫ = A ^ 2 * (1 + s) + Q + k := by
    simp only [hW, inner_sub_right, inner_add_right, inner_smul_right, inner_sub_left, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hm.hF, hm.hFθ, hm.hFZ, hm.hθ, hm.hθZ, hm.hZ, hθF, hZF, hZθ, ηF, ηθ, ηZ,
      real_inner_comm η F, real_inner_comm η θ, real_inner_comm η Z, ← hQdef]
    rw [← hkσ]; ring
  have YW : ∀ v, ⟪Y F θ ε v, W⟫ = A * (1 + s) + c v := fun v => by
    simp only [hW, inner_sub_right, inner_add_right, inner_smul_right, YF, Yθ, YZ, Yη]; ring
  have FY : ∀ v, ⟪F, Y F θ ε v⟫ = 1 := fun v => by rw [real_inner_comm]; exact YF v
  have WY : ∀ v, ⟪W, Y F θ ε v⟫ = A * (1 + s) + c v := fun v => by rw [real_inner_comm]; exact YW v
  set e : Ω → ℝ := fun v => ⟪ε v, ε v⟫ with he
  have YY : ∀ v, ⟪Y F θ ε v, Y F θ ε v⟫ = 1 + s + e v := fun v => by
    simp only [Y, inner_add_left, inner_add_right, hm.hF, hm.hFθ, hm.hθ, hθF, h.noiseF v, h.noiseθ v,
      real_inner_comm (ε v) F, real_inner_comm (ε v) θ, he]; ring
  have hresW : ∀ v, res F θ ε P β γ v = F - β v • Y F θ ε v - (γ v / c₀) • W := fun v => by
    unfold res; rw [hP, smul_smul]; congr 2; field_simp
  have hPW : ∀ x : H, ⟪x, P⟫ = 0 → ⟪x, W⟫ = 0 := fun x hx => by
    rw [← hprice, inner_smul_right, hx, mul_zero]
  have n2 : ∀ v, A - β v * (A * (1 + s) + c v) - γ v / c₀ * (A ^ 2 * (1 + s) + Q + k) = 0 := fun v => by
    have := hPW _ (h.fcPrice v)
    rw [hresW] at this
    simpa [inner_sub_left, inner_smul_left, WF, YW, WW] using this
  have n1 : ∀ v, 1 - β v * (1 + s + e v) - γ v / c₀ * (A * (1 + s) + c v) = 0 ∨ β v = 0 := fun v => by
    by_cases hv : v ∈ I
    · left
      have := h.fcSignal v hv
      rw [hresW] at this
      simpa [inner_sub_left, inner_smul_left, FY, YY, WY] using this
    · right; exact h.uninformed v hv
  have n3 : ∀ v, τ v = 1 - β v - γ v / c₀ * A := fun v => by
    have hrF : τ v = ⟪res F θ ε P β γ v, F⟫ := by
      have hrr : τ v = ⟪res F θ ε P β γ v, res F θ ε P β γ v⟫ := (real_inner_self_eq_norm_sq _).symm
      have hsig : β v * ⟪res F θ ε P β γ v, Y F θ ε v⟫ = 0 := by
        by_cases hv : v ∈ I
        · rw [h.fcSignal v hv, mul_zero]
        · rw [h.uninformed v hv, zero_mul]
      rw [hrr]
      conv_lhs => rw [show res F θ ε P β γ v = F - β v • Y F θ ε v - γ v • P from rfl, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_right]
      change ⟪res F θ ε P β γ v, F⟫ - β v * ⟪res F θ ε P β γ v, Y F θ ε v⟫ - γ v * ⟪res F θ ε P β γ v, P⟫ = _
      rw [hsig, h.fcPrice v]; ring
    rw [hrF, hresW]
    simp [inner_sub_left, inner_smul_left, hm.hF, YF, real_inner_comm F W, WF]
  have hV : 0 < A ^ 2 * (1 + s) + Q + k := by positivity
  have reg := fun v => regression (hτ v) hk hs hQ (n1 v) (n2 v) (n3 v)
  -- what the price alone tells
  have hVP : ‖F - g • P‖ ^ 2 = 1 - A ^ 2 / (A ^ 2 * (1 + s) + Q + k) := by
    have hgP : g • P = (g / c₀) • W := by rw [hP, smul_smul]; congr 1; field_simp
    have h1 : ⟪F - (g / c₀) • W, W⟫ = 0 := by rw [← hgP]; exact hPW _ hg
    have h2 : A - g / c₀ * (A ^ 2 * (1 + s) + Q + k) = 0 := by
      simpa [inner_sub_left, inner_smul_left, WF, WW] using h1
    rw [hgP, ← real_inner_self_eq_norm_sq, inner_sub_right, inner_smul_right, h1, inner_sub_left, inner_smul_left, hm.hF,
      real_inner_comm F W, WF]
    simp only [RCLike.conj_to_real]
    have h3 : g / c₀ = A / (A ^ 2 * (1 + s) + Q + k) := by rw [eq_div_iff hV.ne']; linarith
    rw [h3]; field_simp; ring
  set x : Ω → ℝ := fun v => ((Q + k) * a v - A * (a v * c v)) / (A ^ 2 * (1 + s) + Q + k) with hx
  have hxi : Integrable x μ := ((hia.const_mul _).sub (hac.const_mul _)).div_const _
  have hratio : ∀ v, ‖F - g • P‖ ^ 2 / ‖res F θ ε P β γ v‖ ^ 2 = 1 + x v := fun v => by
    rw [hVP]
    have := (reg v).2
    change _ / τ v = _
    rw [this, hx, ha]; ring
  have hpos : ∀ v, 0 < 1 + x v := fun v => by
    rw [← hratio v, hVP]
    have : 0 < 1 - A ^ 2 / (A ^ 2 * (1 + s) + Q + k) := by
      rw [sub_pos, div_lt_one hV]; nlinarith [mul_nonneg (sq_nonneg A) hs]
    exact div_pos this (hτ v)
  have hmean : ∫ v, x v ∂μ = k * A / (A ^ 2 * (1 + s) + Q + k) := by
    simp only [hx]
    rw [integral_div, integral_sub (hia.const_mul _) (hac.const_mul _), integral_const_mul, integral_const_mul, hacQ,
      ← hAdef]
    ring
  -- the range of the total weight
  have hrange : k * (s * A ^ 2 + Q) ≤ k * A := by
    have hpt : ∀ v, k * (s * (2 * A * a v - A ^ 2) + (2 * (a v * c v) - Q)) ≤ (Q + k) * a v - A * (a v * c v) := by
      intro v
      have h1 := (reg v).1
      have hgram : (A * s + c v) ^ 2 ≤ (s + e v) * (A ^ 2 * s + Q) := by
        have hcs := real_inner_mul_inner_self_le (θ + ε v) (A • θ + η)
        have i1 : ⟪θ + ε v, A • θ + η⟫ = A * s + c v := by
          simp only [inner_add_left, inner_add_right, inner_smul_right, hm.hθ, h.noiseθ v, real_inner_comm η θ, ηθ, hc]
          ring
        have i2 : ⟪θ + ε v, θ + ε v⟫ = s + e v := by
          simp only [inner_add_left, inner_add_right, hm.hθ, h.noiseθ v, real_inner_comm (ε v) θ, he]; ring
        have i3 : ⟪A • θ + η, A • θ + η⟫ = A ^ 2 * s + Q := by
          simp only [inner_add_left, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real, hm.hθ,
            real_inner_comm η θ, ηθ, ← hQdef]
          ring
        rw [i1, i2, i3] at hcs
        nlinarith [hcs]
      have hsq : 2 * (a v * c v) - Q ≤ a v ^ 2 * e v := by
        have h0 : 0 ≤ ⟪a v • ε v - η, a v • ε v - η⟫ := real_inner_self_nonneg
        have : ⟪a v • ε v - η, a v • ε v - η⟫ = a v ^ 2 * e v - 2 * (a v * c v) + Q := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
            real_inner_comm (ε v) η, hc, he, ← hQdef]
          ring
        linarith
      have h2 : a v ^ 2 * (k * (s + e v)) ≤ a v * (Q + k - A * c v) := by
        rw [show a v * (Q + k - A * c v) = β v / τ v * (Q + k - A * c v) from rfl, ← h1]
        change a v ^ 2 * _ ≤ a v ^ 2 * _
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [hgram]
      have h3 : s * (2 * A * a v - A ^ 2) ≤ s * a v ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hs; nlinarith [sq_nonneg (a v - A)]
      have h4 : k * (s * (2 * A * a v - A ^ 2) + (2 * (a v * c v) - Q)) ≤ k * (s * a v ^ 2 + a v ^ 2 * e v) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 hsq) hk.le
      nlinarith [h2, h4]
    have iL : Integrable (fun v => k * (s * (2 * A * a v - A ^ 2) + (2 * (a v * c v) - Q))) μ :=
      ((((hia.const_mul (2 * A)).sub (integrable_const _)).const_mul s).add
        ((hac.const_mul 2).sub (integrable_const _))).const_mul k
    have iR : Integrable (fun v => (Q + k) * a v - A * (a v * c v)) μ := (hia.const_mul _).sub (hac.const_mul _)
    have hint := integral_mono iL iR hpt
    have eL : ∫ v, k * (s * (2 * A * a v - A ^ 2) + (2 * (a v * c v) - Q)) ∂μ = k * (s * A ^ 2 + Q) := by
      have j1 : Integrable (fun v => s * (2 * A * a v - A ^ 2)) μ :=
        ((hia.const_mul (2 * A)).sub (integrable_const _)).const_mul s
      have j2 : Integrable (fun v => 2 * (a v * c v) - Q) μ := (hac.const_mul 2).sub (integrable_const _)
      rw [integral_const_mul, integral_add j1 j2, integral_const_mul,
        integral_sub (hia.const_mul (2 * A)) (integrable_const _), integral_sub (hac.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const_mul, hacQ, ← hAdef]
      simp; left; ring
    have eR : ∫ v, (Q + k) * a v - A * (a v * c v) ∂μ = k * A := by
      rw [integral_sub (hia.const_mul _) (hac.const_mul _), integral_const_mul, integral_const_mul, hacQ, ← hAdef]; ring
    rw [eL, eR] at hint
    exact hint
  have hrange' : s * A ^ 2 + Q ≤ A := le_of_mul_le_mul_left hrange hk
  have hA : 0 ≤ A := by nlinarith [mul_nonneg hs (sq_nonneg A)]
  have hsA : s * A ≤ 1 := by
    rcases hA.lt_or_eq with h' | h'
    · have : (s * A) * A ≤ 1 * A := by nlinarith
      exact le_of_mul_le_mul_right this h'
    · rw [← h']; simp
  set m := k * A / (A ^ 2 * (1 + s) + Q + k) with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hmφ : m ≤ φ s k A₀ := by
    refine le_trans ?_ (φ_le hs hk hA hsA hA₀)
    unfold φ
    rw [hmdef]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- concavity of the logarithm
  have hlog : ∀ v, Real.log (1 + x v) ≤ Real.log (1 + m) + (x v - m) / (1 + m) := fun v => by
    have h1m : 0 < 1 + m := by linarith
    have := Real.log_le_sub_one_of_pos (div_pos (hpos v) h1m)
    rw [Real.log_div (hpos v).ne' h1m.ne'] at this
    have e1 : (1 + x v) / (1 + m) - 1 = (x v - m) / (1 + m) := by field_simp; ring
    linarith
  have hle : profit μ F θ ρ ε P β γ g ≤ ρ / 2 * Real.log (1 + m) := by
    unfold profit
    simp_rw [hratio]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have iR : Integrable (fun v => Real.log (1 + m) + (x v - m) / (1 + m)) μ :=
      (integrable_const _).add ((hxi.sub (integrable_const _)).div_const _)
    have eR : ∫ v, Real.log (1 + m) + (x v - m) / (1 + m) ∂μ = Real.log (1 + m) := by
      have j1 : Integrable (fun v => (x v - m) / (1 + m)) μ := (hxi.sub (integrable_const _)).div_const _
      rw [integral_add (integrable_const _) j1, integral_div,
        integral_sub hxi (integrable_const _), hmean]
      simp
    by_cases hL : Integrable (fun v => Real.log (1 + x v)) μ
    · calc _ ≤ _ := integral_mono hL iR hlog
        _ = _ := eR
    · rw [integral_undef hL]; exact Real.log_nonneg (by linarith)
  refine hle.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity))

end bound

section attained

/-- If the noises have the common variance `k (1 - A s) / (A (A² s + k))` and average out, there is an equilibrium with total
weight `A` on the signals, and the seller earns `(ρ/2) log (1 + φ(A))`. -/
theorem averaged_noise_attains {μ : Measure Ω} [IsProbabilityMeasure μ] {F θ Z : H} {s σ ρ A : ℝ} {ε : Ω → H}
    (hm : Market F θ Z s σ) (hσ : 0 < σ) (hρ : 0 < ρ) (hA : 0 < A) (hsA : s * A ≤ 1)
    (hεF : ∀ v, ⟪ε v, F⟫ = 0) (hεθ : ∀ v, ⟪ε v, θ⟫ = 0) (hεZ : ∀ v, ⟪ε v, Z⟫ = 0)
    (hεε : ∀ v, ⟪ε v, ε v⟫ = σ / ρ ^ 2 * (1 - s * A) / (A * (A ^ 2 * s + σ / ρ ^ 2)))
    (hi : ∀ y, Integrable (fun v => ⟪ε v, y⟫) μ) (h0 : ∀ y, ∫ v, ⟪ε v, y⟫ ∂μ = 0) :
    ∃ (P : H) (β γ : Ω → ℝ) (g : ℝ), IsEquilibrium μ F θ Z ρ Set.univ ε P β γ ∧ ⟪F - g • P, P⟫ = 0 ∧
      profit μ F θ ρ ε P β γ g = ρ / 2 * Real.log (1 + φ s (σ / ρ ^ 2) A) := by
  have hs : 0 ≤ s := by rw [← hm.hθ]; exact real_inner_self_nonneg
  have hkσ : (1 / ρ) * ((1 / ρ) * σ) = σ / ρ ^ 2 := by field_simp
  have hk : 0 < σ / ρ ^ 2 := by positivity
  generalize σ / ρ ^ 2 = k at *
  have hB : 0 < A ^ 2 * s + k := by positivity
  have hsA' : 0 ≤ 1 - s * A := by linarith
  obtain ⟨g₁, hg₁⟩ : ∃ x, x = A * (1 - s * A) / (A ^ 2 * s + k) := ⟨_, rfl⟩
  have hg₁0 : 0 ≤ g₁ := by rw [hg₁]; positivity
  obtain ⟨τ, hτ⟩ : ∃ x, x = 1 / (1 + A + g₁ * A) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ * (1 + A + g₁ * A) = 1 := by rw [hτ]; field_simp
  have hg₁B : g₁ * (A ^ 2 * s + k) = A * (1 - s * A) := by rw [hg₁]; field_simp
  obtain ⟨e, he⟩ : ∃ x, x = k * (1 - s * A) / (A * (A ^ 2 * s + k)) := ⟨_, rfl⟩
  have heq : A * e + s * A + g₁ * (A * s) = 1 := by
    rw [he, hg₁]; field_simp; ring
  have hθF : ⟪θ, F⟫ = 0 := by rw [real_inner_comm]; exact hm.hFθ
  have hZF : ⟪Z, F⟫ = 0 := by rw [real_inner_comm]; exact hm.hFZ
  have hZθ : ⟪Z, θ⟫ = 0 := by rw [real_inner_comm]; exact hm.hθZ
  have hFε : ∀ v, ⟪F, ε v⟫ = 0 := fun v => by rw [real_inner_comm]; exact hεF v
  have hθε : ∀ v, ⟪θ, ε v⟫ = 0 := fun v => by rw [real_inner_comm]; exact hεθ v
  have hZε : ∀ v, ⟪Z, ε v⟫ = 0 := fun v => by rw [real_inner_comm]; exact hεZ v
  obtain ⟨W, hW⟩ : ∃ x : H, x = A • (F + θ) - (1 / ρ) • Z := ⟨_, rfl⟩
  have WF : ⟪F, W⟫ = A := by
    simp [hW, inner_sub_right, inner_add_right, inner_smul_right, hm.hF, hm.hFθ, hm.hFZ]
  have WF' : ⟪W, F⟫ = A := by rw [real_inner_comm]; exact WF
  have WW : ⟪W, W⟫ = A ^ 2 * (1 + s) + k := by
    simp only [hW, inner_sub_right, inner_add_right, inner_smul_right, inner_sub_left, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hm.hF, hm.hFθ, hm.hFZ, hm.hθ, hm.hθZ, hm.hZ, hθF, hZF, hZθ]
    rw [← hkσ]; ring
  have YW : ∀ v, ⟪Y F θ ε v, W⟫ = A * (1 + s) := fun v => by
    simp only [Y, hW, inner_sub_right, inner_add_right, inner_smul_right, inner_add_left, hm.hF, hm.hFθ, hm.hFZ, hm.hθ,
      hm.hθZ, hθF, hεF, hεθ, hεZ]; ring
  have WY : ∀ v, ⟪W, Y F θ ε v⟫ = A * (1 + s) := fun v => by rw [real_inner_comm]; exact YW v
  have YF : ∀ v, ⟪Y F θ ε v, F⟫ = 1 := fun v => by simp [Y, inner_add_left, hεF, hθF, hm.hF]
  have FY : ∀ v, ⟪F, Y F θ ε v⟫ = 1 := fun v => by rw [real_inner_comm]; exact YF v
  have YY : ∀ v, ⟪Y F θ ε v, Y F θ ε v⟫ = 1 + s + e := fun v => by
    simp only [Y, inner_add_left, inner_add_right, hm.hF, hm.hFθ, hm.hθ, hθF, hεF, hεθ, hFε, hθε, hεε, ← he]; ring
  obtain ⟨q, hq⟩ : ∃ x, x = τ + g₁ * τ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hres : ∀ v, res F θ ε (q • W) (fun _ => A * τ) (fun _ => g₁ * τ / q) v
      = F - (A * τ) • Y F θ ε v - (g₁ * τ) • W := fun v => by
    unfold res; rw [smul_smul]; congr 2; field_simp
  have rW : ∀ v, ⟪F - (A * τ) • Y F θ ε v - (g₁ * τ) • W, W⟫ = 0 := fun v => by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, WF, YW, WW]
    linear_combination (-A) * hτ1 - τ * hg₁B
  have rY : ∀ v, ⟪F - (A * τ) • Y F θ ε v - (g₁ * τ) • W, Y F θ ε v⟫ = 0 := fun v => by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, FY, YY, WY]
    linear_combination (-1) * hτ1 - τ * heq
  have rr : ∀ v, ‖F - (A * τ) • Y F θ ε v - (g₁ * τ) • W‖ ^ 2 = τ := fun v => by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, rY v, rW v]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hm.hF, YF, WF']
    linear_combination (-1) * hτ1
  have hord : ∀ v, order F θ ε (q • W) (fun _ => A * τ) (fun _ => g₁ * τ / q) ρ v = (ρ * A) • ε v + Z := fun v => by
    unfold order
    rw [hres, rr, smul_smul, div_mul_cancel₀ _ hq0.ne']
    have h1 : (A * τ) • Y F θ ε v + (g₁ * τ) • W - q • W = τ • (A • ε v + (1 / ρ) • Z) := by
      rw [hq, hW]; unfold Y; module
    rw [h1, smul_smul, div_mul_cancel₀ _ hτ0.ne', smul_add, smul_smul, smul_smul]
    congr 1
    rw [mul_one_div_cancel hρ.ne', one_smul]
  have hV : 0 < A ^ 2 * (1 + s) + k := by positivity
  refine ⟨q • W, fun _ => A * τ, fun _ => g₁ * τ / q, A / (A ^ 2 * (1 + s) + k) / q, ?_, ?_, ?_⟩
  · refine ⟨hεF, hεθ, hεZ, fun v => ?_, fun v _ => ?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_, ?_, ?_,
      fun y => ?_, fun y => ?_⟩
    · rw [hres, inner_smul_right, rW, mul_zero]
    · rw [hres]; exact rY v
    · rw [hres]; intro h
      have := rr v; rw [h] at this; simp at this; exact hτ0.ne this
    · simp_rw [hres, rr]; exact integrable_const _
    · simp_rw [hres, rr]; exact integrable_const _
    · simp_rw [hord, inner_add_left, inner_smul_left]; exact ((hi y).const_mul _).add (integrable_const _)
    · simp_rw [hord, inner_add_left, inner_smul_left]
      rw [integral_add ((hi y).const_mul _) (integrable_const _), integral_const_mul, h0 y]; simp
  · rw [smul_smul, div_mul_cancel₀ _ hq0.ne', inner_smul_right, inner_sub_left, inner_smul_left, WF, WW]
    simp only [RCLike.conj_to_real]; field_simp; ring
  · unfold profit
    simp_rw [hres, rr]
    have h1 : ‖F - (A / (A ^ 2 * (1 + s) + k) / q) • q • W‖ ^ 2 = 1 - A / (A ^ 2 * (1 + s) + k) * A := by
      rw [smul_smul, div_mul_cancel₀ _ hq0.ne', ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hm.hF, WF, WF',
        WW]
      field_simp; ring
    rw [h1]
    have h2 : (1 - A / (A ^ 2 * (1 + s) + k) * A) / τ = 1 + φ s k A := by
      rw [hτ]; unfold φ; field_simp
      linear_combination A * hg₁B
    rw [h2]; simp

/-- In `ℓ²`, when single traders have no weight, orthogonal noises of one variance average out. -/
lemma single_average {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ] {J : Type*} [DecidableEq (J ⊕ Ω)]
    (t : ℝ) (y : lp (fun _ : J ⊕ Ω => ℝ) 2) :
    ∀ᵐ v ∂μ, ⟪(lp.single 2 (Sum.inr v) t : lp (fun _ : J ⊕ Ω => ℝ) 2), y⟫ = 0 := by
  have hsum : Summable fun i => ‖y i‖ ^ (2 : ENNReal).toReal := (lp.memℓp y).summable (by norm_num)
  have hc : (Function.support fun i => ‖y i‖ ^ (2 : ENNReal).toReal).Countable := hsum.countable_support
  have hc' : {v : Ω | y (Sum.inr v) ≠ 0}.Countable := by
    refine (hc.preimage (Sum.inr_injective : Function.Injective (Sum.inr : Ω → J ⊕ Ω))).mono ?_
    intro v hv
    simpa using hv
  have : ∀ᵐ v ∂μ, v ∉ {v : Ω | y (Sum.inr v) ≠ 0} := measure_eq_zero_iff_ae_notMem.1 (hc'.measure_zero μ)
  filter_upwards [this] with v hv
  rw [lp.inner_single_left]
  simp only [Set.mem_setOf_eq, not_not] at hv
  rw [hv]; simp

end attained

/-- **Admati and Pfleiderer (1986), first conjecture of p. 430.** For every quality of the seller's information `s ≥ 0`,
supply variance `σ > 0` and risk tolerance `ρ > 0` there is a personalized allocation (everybody informed, noises of one
variance, uncorrelated between any two traders) with an equilibrium, such that no feasible allocation, in any space of normal
variables, with any set of informed traders and any covariances of the noises, earns more. -/
theorem personalized_is_optimal (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] (s σ ρ : ℝ) (hs : 0 ≤ s) (hσ : 0 < σ)
    (hρ : 0 < ρ) :
    ∃ (F θ Z : lp (fun _ : Fin 3 ⊕ Ω => ℝ) 2) (ε : Ω → lp (fun _ : Fin 3 ⊕ Ω => ℝ) 2) (P : lp (fun _ : Fin 3 ⊕ Ω => ℝ) 2)
      (β γ : Ω → ℝ) (g e : ℝ),
      Market F θ Z s σ ∧ IsEquilibrium μ F θ Z ρ Set.univ ε P β γ ∧ ⟪F - g • P, P⟫ = 0 ∧
      (∀ v, ⟪ε v, ε v⟫ = e) ∧ (∀ v w, v ≠ w → ⟪ε v, ε w⟫ = 0) ∧
      ∀ (H' : Type*) [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (F' θ' Z' : H') (I : Set Ω) (ε' : Ω → H') (P' : H')
        (β' γ' : Ω → ℝ) (g' : ℝ), Market F' θ' Z' s σ → IsEquilibrium μ F' θ' Z' ρ I ε' P' β' γ' →
        ⟪F' - g' • P', P'⟫ = 0 → profit μ F' θ' ρ ε' P' β' γ' g' ≤ profit μ F θ ρ ε P β γ g := by
  classical
  have hk : 0 < σ / ρ ^ 2 := by positivity
  obtain ⟨A₀, hA₀⟩ := exists_isBest hs hk
  have hsA : s * A₀ ≤ 1 := hA₀.2.1
  obtain ⟨e, he⟩ : ∃ x, x = σ / ρ ^ 2 * (1 - s * A₀) / (A₀ * (A₀ ^ 2 * s + σ / ρ ^ 2)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    have := hA₀.1
    have h1 : 0 ≤ 1 - s * A₀ := by linarith
    rw [he]; positivity
  let b : (Fin 3 ⊕ Ω) → ℝ → lp (fun _ : Fin 3 ⊕ Ω => ℝ) 2 := fun i t => lp.single 2 i t
  have hb : ∀ i j t r, ⟪b i t, b j r⟫ = if i = j then t * r else 0 := by
    intro i j t r
    simp only [b]
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  have hm : Market (b (Sum.inl 0) 1) (b (Sum.inl 1) √s) (b (Sum.inl 2) √σ) s σ := by
    constructor <;> simp [hb, Real.mul_self_sqrt, hs, hσ.le]
  have hav : ∀ y, ∀ᵐ v ∂μ, ⟪b (Sum.inr v) √e, y⟫ = 0 := fun y => single_average _ y
  obtain ⟨P, β, γ, g, h1, h2, h3⟩ := averaged_noise_attains (μ := μ) (ε := fun v => b (Sum.inr v) √e) hm hσ hρ hA₀.1 hsA
    (fun v => by simp [hb]) (fun v => by simp [hb]) (fun v => by simp [hb])
    (fun v => by rw [hb, if_pos rfl, Real.mul_self_sqrt he0, he])
    (fun y => (integrable_congr (hav y)).2 (integrable_zero _ _ _))
    (fun y => by rw [integral_congr_ae (hav y)]; simp)
  refine ⟨_, _, _, _, P, β, γ, g, e, hm, h1, h2, fun v => by simp [hb, Real.mul_self_sqrt he0], fun v w hvw => by simp [hb, hvw],
    ?_⟩
  intro H' _ _ F' θ' Z' I ε' P' β' γ' g' hm' h' hg'
  rw [h3]
  exact profit_le hm' hσ hρ h' hg' hA₀

end AP86

/-- The case of the paper, traders on `[0,1]` with Lebesgue measure, meets the assumptions on `μ`. -/
example : IsProbabilityMeasure (volume : Measure unitInterval) := inferInstance
example : NullSingletonClass (volume : Measure unitInterval) := inferInstance

#print axioms AP86.personalized_is_optimal
