import Mathlib

/-!
# Gromb and Vayanos (2002), uncertainty case: a competitive equilibrium exists for all laws with bounded support

Source: D. Gromb and D. Vayanos, "Equilibrium and welfare in markets with financially constrained
arbitrageurs", JFE 66 (2002) 361-407, end of Section 3.2: "In the uncertainty case, we have not
shown existence or uniqueness of the equilibrium."

Every horizon `T = n + 1`, any law of the news with bounded support that is symmetric around zero, any law
of the supply shock with compact support in the positive numbers; continuous laws and finite ones alike.
`ExistenceGeneral.lean` is the case of finitely many values. The equilibrium is the paper's Definition 1:
the A-investors, the B-investors and the arbitrageurs each choose an optimal plan among all plans
contingent on the information of each period, the arbitrageurs under the financial constraint with
separate margin accounts, and markets clear. Neither optimality nor a fixed point theorem is assumed.

How expected utility is written. Investors minimise `E exp(-α w_T)`, a number in `[0,∞]`. For the
arbitrageurs every plan has utility bounded above (this is proved, field `bounded`), and with a common
bound `B` two plans are compared by `E (B - U(w_T))` in `[0,∞]`. So a plan whose expected utility is `-∞`
is compared too, and no integrability is assumed.

Steps: a fixed point theorem for the plane (`fixed_point_plane`), the continuation from period 1
described by the last position (`X`, `Φ_ratio`, `F_mono`), the equations of a symmetric equilibrium
(`reduced_exists`), and optimality by induction on the remaining periods (`investor_later_le`, `arb_later`).
Main statements: `exists_equilibrium_on_supports`, `exists_symmetric_equilibrium`; an example with uniform
laws is `example_market`.
-/

open Real Set MeasureTheory

namespace GrombVayanosLaws

/-! ## A fixed point theorem for a rectangle -/

/-- where the sine of a continuous function stays positive, the function stays between two multiples of `π` -/
lemma sin_pos_band {τ : ℝ → ℝ} (hτ : Continuous τ) {N : ℝ} (hN : 0 < N)
    (h : ∀ t ∈ Icc (-N) N, 0 < sin (τ t)) :
    ∃ k : ℤ, ∀ t ∈ Icc (-N) N, 2 * π * k < τ t ∧ τ t < 2 * π * k + π := by
  have hm : (-N) ∈ Icc (-N) N := ⟨le_rfl, by linarith⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * π * k < τ (-N) ∧ τ (-N) < 2 * π * k + π := by
    refine ⟨⌊τ (-N) / (2 * π)⌋, ?_⟩
    set k := ⌊τ (-N) / (2 * π)⌋
    have h2 : (0:ℝ) < 2 * π := by positivity
    have a1 : (k:ℝ) * (2 * π) ≤ τ (-N) := (le_div_iff₀ h2).mp (Int.floor_le _)
    have a2 : τ (-N) < ((k:ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one _)
    have hs := h _ hm
    have e : sin (τ (-N)) = sin (τ (-N) - k * (2 * π)) := (sin_sub_int_mul_two_pi _ k).symm
    rw [e] at hs
    constructor
    · rcases a1.eq_or_lt with h0 | h0
      · rw [← h0] at hs; simp at hs
      · linarith
    · by_contra hc
      have : sin (τ (-N) - k * (2 * π)) = -sin (τ (-N) - k * (2 * π) - π) := by
        rw [sin_sub_pi]; ring
      have h3 : 0 ≤ sin (τ (-N) - k * (2 * π) - π) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
  have key : ∀ c : ℤ, ∀ t ∈ Icc (-N) N, τ t ≠ c * π := fun c t ht he => by
    have := h t ht; rw [he, sin_int_mul_pi] at this; exact lt_irrefl _ this
  refine ⟨k, fun t ht => ?_⟩
  have hsub : Icc (-N) t ⊆ Icc (-N) N := Icc_subset_Icc le_rfl ht.2
  constructor
  · by_contra hc
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' ht.1 hτ.continuousOn
      (show 2 * π * k ∈ Icc (τ t) (τ (-N)) from ⟨not_lt.mp hc, hk.1.le⟩)
    exact key (2 * k) r (hsub hr) (by rw [hr']; push_cast; ring)
  · by_contra hc
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc ht.1 hτ.continuousOn
      (show 2 * π * k + π ∈ Icc (τ (-N)) (τ t) from ⟨hk.2.le, not_lt.mp hc⟩)
    exact key (2 * k + 1) r (hsub hr) (by rw [hr']; push_cast; ring)

lemma int_eq_of_near {a b : ℤ} (h1 : (a:ℝ) < b + 1) (h2 : (b:ℝ) < a + 1) : a = b := by
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

/-- a continuous map of the plane into a bounded square has a fixed point -/
theorem fixed_point_plane {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) {N : ℝ}
    (hN : 0 < N) (b₁ : ∀ p, |g₁ p| < N) (b₂ : ∀ p, |g₂ p| < N) :
    ∃ p : ℝ × ℝ, g₁ p = p.1 ∧ g₂ p = p.2 := by
  by_contra hno
  push Not at hno
  let H : ℝ × ℝ → ℂ := fun p => ⟨p.1 - g₁ p, p.2 - g₂ p⟩
  have hH : Continuous H := by
    have : H = fun p => ((p.1 - g₁ p : ℝ) : ℂ) + ((p.2 - g₂ p : ℝ) : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [H]
    rw [this]; fun_prop
  have hne : ∀ p, H p ≠ 0 := fun p h0 => by
    have a := congrArg Complex.re h0
    have b := congrArg Complex.im h0
    simp only [H, Complex.zero_re, Complex.zero_im] at a b
    exact hno p (by linarith) (by linarith)
  have hsc : IsSimplyConnected (univ : Set (ℝ × ℝ)) :=
    haveI : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hH.continuousOn
    (by rintro ⟨p, -, hp⟩; exact hne p hp)
  have hLc : Continuous L := continuousOn_univ.mp hL
  let θ : ℝ × ℝ → ℝ := fun p => (L p).im
  have hθ : Continuous θ := Complex.continuous_im.comp hLc
  have hre : ∀ p, p.1 - g₁ p = exp (L p).re * cos (θ p) := fun p => by
    have := congrArg Complex.re (hLe (mem_univ p))
    simpa [Complex.exp_re, H] using this.symm
  have him : ∀ p, p.2 - g₂ p = exp (L p).re * sin (θ p) := fun p => by
    have := congrArg Complex.im (hLe (mem_univ p))
    simpa [Complex.exp_im, H] using this.symm
  have pos : ∀ {a b : ℝ}, 0 < a → 0 < a * b → 0 < b := fun ha hab => (mul_pos_iff_of_pos_left ha).mp hab
  have B1 := fun p => abs_lt.mp (b₁ p)
  have B2 := fun p => abs_lt.mp (b₂ p)
  obtain ⟨kt, ht⟩ := sin_pos_band (τ := fun t => θ (t, N)) (by fun_prop) hN (fun t _ => by
    have h := him (t, N); have := B2 (t, N)
    exact pos (exp_pos (L (t, N)).re) (by rw [← h]; linarith))
  obtain ⟨kb, hb⟩ := sin_pos_band (τ := fun t => θ (t, -N) - π) (by fun_prop) hN (fun t _ => by
    have h := him (t, -N); have := B2 (t, -N)
    refine pos (exp_pos (L (t, -N)).re) ?_
    rw [sin_sub_pi, mul_neg, ← h]; linarith)
  obtain ⟨kr, hr⟩ := sin_pos_band (τ := fun t => θ (N, t) + π / 2) (by fun_prop) hN (fun t _ => by
    have h := hre (N, t); have := B1 (N, t)
    refine pos (exp_pos (L (N, t)).re) ?_
    rw [sin_add_pi_div_two, ← h]; linarith)
  obtain ⟨kl, hl⟩ := sin_pos_band (τ := fun t => θ (-N, t) - π / 2) (by fun_prop) hN (fun t _ => by
    have h := hre (-N, t); have := B1 (-N, t)
    refine pos (exp_pos (L (-N, t)).re) ?_
    rw [sin_sub_pi_div_two, mul_neg, ← h]; linarith)
  have mp : N ∈ Icc (-N) N := ⟨by linarith, le_rfl⟩
  have mm : -N ∈ Icc (-N) N := ⟨le_rfl, by linarith⟩
  have pi0 := pi_pos
  have e1 : kr = kt := by
    have a := hr N mp; have b := ht N mp
    exact int_eq_of_near (by nlinarith) (by nlinarith)
  have e2 : kt = kl := by
    have a := hl N mp; have b := ht (-N) mm
    exact int_eq_of_near (by nlinarith) (by nlinarith)
  have e3 : kl = kb := by
    have a := hl (-N) mm; have b := hb (-N) mm
    exact int_eq_of_near (by nlinarith) (by nlinarith)
  have e4 : kr = kb + 1 := by
    have a := hr (-N) mm; have b := hb N mp
    exact int_eq_of_near (by push_cast; nlinarith) (by push_cast; nlinarith)
  omega

/-! ## The root of an increasing function moves continuously -/

lemma exists_continuous_root {E : Type*} [TopologicalSpace E] {F : ℝ → E → ℝ}
    (hc : Continuous fun q : ℝ × E => F q.1 q.2) (hm : ∀ p, StrictMono fun z => F z p)
    (hl : ∀ p, ∃ z, F z p ≤ 0) (hu : ∀ p, ∃ z, 0 ≤ F z p) :
    ∃ r : E → ℝ, Continuous r ∧ ∀ p, F (r p) p = 0 := by
  have hz : ∀ p, ∃ z, F z p = 0 := fun p => by
    obtain ⟨a, ha⟩ := hl p
    obtain ⟨b, hb⟩ := hu p
    have hab : a ≤ b := (hm p).le_iff_le.mp (ha.trans hb)
    have hcp : Continuous fun z => F z p := hc.comp (by fun_prop : Continuous fun z : ℝ => (z, p))
    obtain ⟨z, -, h⟩ := intermediate_value_Icc hab hcp.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨ha, hb⟩)
    exact ⟨z, h⟩
  choose r hr using hz
  refine ⟨r, continuous_iff_continuousAt.mpr fun p => ?_, hr⟩
  have hcz : ∀ z, Continuous fun q => F z q := fun z => hc.comp (by fun_prop : Continuous fun q : E => (z, q))
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have : F a p < 0 := by rw [← hr p]; exact hm p ha
    filter_upwards [(hcz a).continuousAt.eventually_lt continuousAt_const this] with q hq
    exact (hm q).lt_iff_lt.mp (by rw [hr q]; exact hq)
  · intro a ha
    have : 0 < F a p := by rw [← hr p]; exact hm p ha
    filter_upwards [continuousAt_const.eventually_lt (hcz a).continuousAt this] with q hq
    exact (hm q).lt_iff_lt.mp (by rw [hr q]; exact hq)

/-! ## Integrals of continuous functions over compact spaces -/

section Compact
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ]

lemma intg {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma pint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → Y → ℝ} (hf : Continuous fun q : X × Y => f q.1 q.2) : Continuous fun x => ∫ y, f x y ∂μ := by
  have := continuous_parametric_integral_of_continuous (μ := μ) (f := f) hf (isCompact_univ (X := Y))
  simpa only [Measure.restrict_univ] using this

lemma int_pos {f : Y → ℝ} (hf : Continuous f) (h : ∀ y, 0 < f y) : 0 < ∫ y, f y ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (h y).le) (intg hf)]
  have : Function.support f = univ := eq_univ_of_forall fun y => (h y).ne'
  rw [this, measure_univ]; exact one_pos

lemma ofReal_int_le {f : Y → ℝ} (hf : Continuous f) :
    ENNReal.ofReal (∫ y, f y ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
  have hg : Continuous fun y => max (f y) 0 := hf.max continuous_const
  have h1 : ∫ y, f y ∂μ ≤ ∫ y, max (f y) 0 ∂μ := integral_mono (intg hf) (intg hg) fun y => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (intg hg) (Filter.Eventually.of_forall fun y => le_max_right _ _)]
  refine lintegral_congr fun y => ?_
  rcases le_total (f y) 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
  · simp [max_eq_left h]

lemma ofReal_int_eq {f : Y → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂μ = ENNReal.ofReal (∫ y, f y ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (intg hf) (Filter.Eventually.of_forall h0)).symm

end Compact

/-! ## The market -/

/-- `+1` for asset A and A-investors (`true`), `-1` for B (`false`) -/
def σ (i : Bool) : ℝ := if i then 1 else -1

lemma σσ (i : Bool) : σ i * σ i = 1 := by cases i <;> simp [σ]

/-- The model with `T = n + 1`. The supply shock of periods `1, ..., T-1` is `u1 s` for a random `s` in a
compact space `S`, and the news of a period is `v d` for a random `d` in a compact space `D`. In the
paper `S` and `D` are the supports of the two laws and `u1` and `v` the identity; see
`exists_equilibrium_on_supports`. -/
structure Market (S D : Type) [MeasurableSpace S] [MeasurableSpace D] where
  α : ℝ
  /-- measure of the arbitrageurs -/
  μ : ℝ
  /-- wealth of each arbitrageur -/
  w0 : ℝ
  u0 : ℝ
  /-- the news of period 0, a known constant -/
  δ0 : ℝ
  /-- the bound of the news -/
  δb : ℝ
  /-- the last period is `T = n + 1` -/
  n : ℕ
  /-- values and law of the supply shock -/
  u1 : S → ℝ
  P : ProbabilityMeasure S
  /-- values and law of the news of each period -/
  v : D → ℝ
  pr : ProbabilityMeasure D
  /-- initial wealth of the A-investors (`true`) and of the B-investors (`false`) -/
  wI : Bool → ℝ
  /-- wealth levels at which the arbitrageurs' utility is finite: `(0,∞)` or `[0,∞)` -/
  dom : Set ℝ
  U : ℝ → ℝ
  U' : ℝ → ℝ

variable {S D : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

structure Market.Admissible (m : Market S D) : Prop where
  α_pos : 0 < m.α
  μ_pos : 0 < m.μ
  w0_pos : 0 < m.w0
  u0_pos : 0 < m.u0
  u1_pos : ∀ s, 0 < m.u1 s
  u1_cont : Continuous m.u1
  v_cont : Continuous m.v
  /-- the law of the news is symmetric around zero -/
  symm : ∃ e : D ≃ₜ D, MeasurePreserving e (m.pr : Measure D) m.pr ∧ ∀ d, m.v (e d) = -m.v d
  δb_pos : 0 < m.δb
  v_le : ∀ d, m.v d ≤ m.δb
  /-- the bound is the largest value -/
  v_top : ∃ d, m.v d = m.δb
  dom_pos : Ioi 0 ⊆ m.dom
  dom_nonneg : m.dom ⊆ Ici 0
  U_deriv : ∀ w, 0 < w → HasDerivAt m.U (m.U' w) w
  U'_cont : ContinuousOn m.U' (Ioi 0)
  U'_nonneg : ∀ w, 0 < w → 0 ≤ m.U' w
  U_concave : ConcaveOn ℝ m.dom m.U

variable {m : Market S D}

lemma Market.Admissible.v_bot (hm : m.Admissible) : ∃ d, m.v d = -m.δb := by
  obtain ⟨e, -, he⟩ := hm.symm
  obtain ⟨d, hd⟩ := hm.v_top
  exact ⟨e d, by rw [he d, hd]⟩

lemma Market.Admissible.v_ge (hm : m.Admissible) (d : D) : -m.δb ≤ m.v d := by
  obtain ⟨e, -, he⟩ := hm.symm
  have := hm.v_le (e d); rw [he d] at this; linarith

lemma ne_S (m : Market S D) : Nonempty S := nonempty_of_isProbabilityMeasure (m.P : Measure S)

/-! ## The derivative of the inventory cost -/

/-- `E exp(-k δ)` -/
noncomputable def K (m : Market S D) (k : ℝ) : ℝ := ∫ d, exp (-(k * m.v d)) ∂(m.pr : Measure D)
/-- `E δ exp(-k δ)` -/
noncomputable def N (m : Market S D) (k : ℝ) : ℝ := ∫ d, m.v d * exp (-(k * m.v d)) ∂(m.pr : Measure D)
/-- `f'(y) = ψ(α y)` for the inventory cost `f` with `E exp(-α y δ) = exp (α f(y))` -/
noncomputable def ψ (m : Market S D) (k : ℝ) : ℝ := -N m k / K m k

lemma ec (hm : m.Admissible) (k : ℝ) : Continuous fun d => exp (-(k * m.v d)) :=
  Real.continuous_exp.comp (continuous_const.mul hm.v_cont).neg

lemma K_pos (hm : m.Admissible) (k : ℝ) : 0 < K m k := int_pos (ec hm k) fun _ => exp_pos _

lemma sum_affine (hm : m.Admissible) (a b k : ℝ) :
    ∫ d, exp (-(k * m.v d)) * (a + b * m.v d) ∂(m.pr : Measure D) = a * K m k + b * N m k := by
  have e : ∀ d, exp (-(k * m.v d)) * (a + b * m.v d) =
      a * exp (-(k * m.v d)) + b * (m.v d * exp (-(k * m.v d))) := fun d => by ring
  simp only [e]
  have i1 : Integrable (fun d => a * exp (-(k * m.v d))) (m.pr : Measure D) :=
    intg (continuous_const.mul (ec hm k))
  have i2 : Integrable (fun d => b * (m.v d * exp (-(k * m.v d)))) (m.pr : Measure D) :=
    intg (continuous_const.mul (hm.v_cont.mul (ec hm k)))
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, K, N]

lemma K_neg (hm : m.Admissible) (k : ℝ) : K m (-k) = K m k := by
  obtain ⟨e, h1, he⟩ := hm.symm
  unfold K
  rw [← h1.integral_comp e.measurableEmbedding]
  simp only [he]; ring_nf

lemma N_neg (hm : m.Admissible) (k : ℝ) : N m (-k) = -N m k := by
  obtain ⟨e, h1, he⟩ := hm.symm
  unfold N
  rw [← h1.integral_comp e.measurableEmbedding, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
  show m.v (e d) * exp (-(-k * m.v (e d))) = -(m.v d * exp (-(k * m.v d)))
  rw [he d, show -(-k * -m.v d) = -(k * m.v d) by ring]; ring

lemma ψ_neg (hm : m.Admissible) (k : ℝ) : ψ m (-k) = -ψ m k := by
  unfold ψ; rw [K_neg hm, N_neg hm]; ring

lemma ψ_zero (hm : m.Admissible) : ψ m 0 = 0 := by
  have := ψ_neg hm 0; rw [neg_zero] at this; linarith

lemma mean_affine (hm : m.Admissible) (a b : ℝ) : ∫ d, (a + b * m.v d) ∂(m.pr : Measure D) = a := by
  have h := N_neg hm 0
  rw [neg_zero] at h
  have h0 : N m 0 = 0 := by linarith
  have h1 : K m 0 = 1 := by simp [K]
  have := sum_affine hm a b 0
  simpa [h0, h1] using this

lemma ψK (hm : m.Admissible) (k : ℝ) : ψ m k * K m k = -N m k := div_mul_cancel₀ _ (K_pos hm k).ne'

lemma K_cont (hm : m.Admissible) : Continuous (K m) := by
  have := hm.v_cont
  exact pint (f := fun k d => exp (-(k * m.v d))) (by fun_prop)
lemma N_cont (hm : m.Admissible) : Continuous (N m) := by
  have := hm.v_cont
  exact pint (f := fun k d => m.v d * exp (-(k * m.v d))) (by fun_prop)
lemma ψ_cont (hm : m.Admissible) : Continuous (ψ m) :=
  (N_cont hm).neg.div (K_cont hm) fun k => (K_pos hm k).ne'

lemma ψ_lt (hm : m.Admissible) (k : ℝ) : ψ m k < m.δb := by
  rw [ψ, div_lt_iff₀ (K_pos hm k), ← sub_pos]
  have e : m.δb * K m k - -N m k = ∫ d, exp (-(k * m.v d)) * (m.δb + 1 * m.v d) ∂(m.pr : Measure D) := by
    rw [sum_affine hm]; ring
  rw [e]
  have hc : Continuous fun d => exp (-(k * m.v d)) * (m.δb + 1 * m.v d) :=
    (ec hm k).mul (continuous_const.add (continuous_const.mul hm.v_cont))
  have hn : ∀ d, 0 ≤ exp (-(k * m.v d)) * (m.δb + 1 * m.v d) := fun d =>
    mul_nonneg (exp_pos _).le (by linarith [hm.v_ge d])
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have z := (integral_eq_zero_iff_of_nonneg hn (intg hc)).mp h.symm
  have z' : (fun d => m.δb + 1 * m.v d) =ᵐ[(m.pr : Measure D)] fun _ => (0 : ℝ) := by
    filter_upwards [z] with d hd
    exact (mul_eq_zero.mp hd).resolve_left (exp_pos _).ne'
  have := integral_congr_ae z'
  rw [mean_affine hm, integral_zero] at this
  exact hm.δb_pos.ne' this

lemma lt_ψ (hm : m.Admissible) (k : ℝ) : -m.δb < ψ m k := by
  have := ψ_lt hm (-k); rw [ψ_neg hm] at this; linarith

/-- convexity of the inventory cost -/
lemma K_tangent (hm : m.Admissible) (k k' : ℝ) : K m k ≤ exp (-((k' - k) * ψ m k)) * K m k' := by
  have e1 : K m k = ∫ d, exp (-(k * m.v d)) * ((1 - (k' - k) * ψ m k) + (-(k' - k)) * m.v d)
      ∂(m.pr : Measure D) := by
    rw [sum_affine hm]; linear_combination (k' - k) * ψK hm k
  have e2 : exp (-((k' - k) * ψ m k)) * K m k' =
      ∫ d, exp (-((k' - k) * ψ m k)) * exp (-(k' * m.v d)) ∂(m.pr : Measure D) := by
    rw [integral_const_mul, K]
  rw [e2]
  nth_rewrite 1 [e1]
  refine integral_mono (intg ((ec hm k).mul (continuous_const.add (continuous_const.mul hm.v_cont))))
    (intg (continuous_const.mul (ec hm k'))) fun d => ?_
  have h := add_one_le_exp (-((k' - k) * (ψ m k + m.v d)))
  have e3 : exp (-((k' - k) * ψ m k)) * exp (-(k' * m.v d)) =
      exp (-(k * m.v d)) * exp (-((k' - k) * (ψ m k + m.v d))) := by
    rw [← exp_add, ← exp_add]; ring_nf
  show _ ≤ exp (-((k' - k) * ψ m k)) * exp (-(k' * m.v d))
  rw [e3]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

lemma ψ_mono (hm : m.Admissible) : Monotone (ψ m) := by
  intro a b hab
  rcases hab.eq_or_lt with h | h
  · rw [h]
  have h1 := K_tangent hm a b
  have h2 := K_tangent hm b a
  have h3 : K m a ≤ exp (-((b - a) * ψ m a)) * (exp (-((a - b) * ψ m b)) * K m a) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
  rw [← mul_assoc, ← exp_add] at h3
  have h4 : 1 ≤ exp (-((b - a) * ψ m a) + -((a - b) * ψ m b)) := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc (K_pos hm a); linarith
  have h5 := one_le_exp_iff.mp h4
  have h6 : 0 ≤ (b - a) * (ψ m b - ψ m a) := by linarith
  have := nonneg_of_mul_nonneg_right h6 (sub_pos.mpr h)
  linarith

/-! ## The continuation from period 1, described by the last position -/

/-- fall of the premium over a period in which arbitrageurs could hold `x` -/
noncomputable def dr (m : Market S D) (s : S) (x : ℝ) : ℝ := max 0 (ψ m (m.α * (m.u1 s - m.μ * x)))

lemma dr_nonneg (s : S) (x : ℝ) : 0 ≤ dr m s x := le_max_left _ _
lemma dr_lt (hm : m.Admissible) (s : S) (x : ℝ) : dr m s x < m.δb := max_lt hm.δb_pos (ψ_lt hm _)
lemma dr_cont (hm : m.Admissible) : Continuous fun q : S × ℝ => dr m q.1 q.2 := by
  have := hm.u1_cont
  unfold dr; exact continuous_const.max ((ψ_cont hm).comp (by fun_prop))
lemma dr_anti (hm : m.Admissible) (s : S) : Antitone (dr m s) := fun x y hxy =>
  max_le_max le_rfl (ψ_mono hm (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_le_mul_of_nonneg_left hxy hm.μ_pos.le]) hm.α_pos.le))
lemma dr_zero (hm : m.Admissible) (s : S) {x : ℝ} (hx : m.u1 s / m.μ ≤ x) : dr m s x = 0 := by
  have : m.u1 s ≤ m.μ * x := by rwa [div_le_iff₀' hm.μ_pos] at hx
  exact max_eq_left ((ψ_mono hm (mul_nonpos_of_nonneg_of_nonpos hm.α_pos.le (by linarith))).trans
    (ψ_zero hm).le)

/-- the position arbitrageurs really take: never more than what closes the gap -/
noncomputable def ps (m : Market S D) (s : S) (x : ℝ) : ℝ := min x (m.u1 s / m.μ)

lemma ps_eq (hm : m.Admissible) (s : S) (x : ℝ) :
    dr m s x = ψ m (m.α * (m.u1 s - m.μ * ps m s x)) ∧ ps m s x * dr m s x = x * dr m s x := by
  rcases le_total x (m.u1 s / m.μ) with h | h
  · have e : ps m s x = x := min_eq_left h
    rw [e]
    refine ⟨max_eq_right ?_, rfl⟩
    rw [← ψ_zero hm]
    have : m.μ * x ≤ m.u1 s := by rwa [le_div_iff₀' hm.μ_pos] at h
    exact ψ_mono hm (mul_nonneg hm.α_pos.le (by linarith))
  · have e : ps m s x = m.u1 s / m.μ := min_eq_right h
    rw [e, dr_zero hm s h, mul_div_cancel₀ _ hm.μ_pos.ne', sub_self, mul_zero, ψ_zero hm]
    simp

/-- `X j y`: the possible position `j` periods before the last one, if that is `y` -/
noncomputable def X (m : Market S D) (s : S) : ℕ → ℝ → ℝ
  | 0, y => y
  | j + 1, y => X m s j y * (1 - dr m s (X m s j y) / m.δb)

/-- the premium with `r` trading periods left -/
noncomputable def Φ (m : Market S D) (s : S) (r : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range r, dr m s (X m s j y)

/-- the arbitrageurs' return over the last `r` trading periods -/
noncomputable def R (m : Market S D) (s : S) (r : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ Finset.range r, (1 - dr m s (X m s j y) / m.δb)⁻¹

/-- the investors' expected `exp(-α ·)` of the gains over the last `r` trading periods -/
noncomputable def C (m : Market S D) (s : S) (r : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ Finset.range r, (exp (m.α * m.μ * (ps m s (X m s j y) * dr m s (X m s j y)))
    * K m (m.α * (m.u1 s - m.μ * ps m s (X m s j y))))

lemma fac_pos (hm : m.Admissible) (s : S) (x : ℝ) : 0 < 1 - dr m s x / m.δb := by
  rw [sub_pos, div_lt_one hm.δb_pos]; exact dr_lt hm s x
lemma fac_le (hm : m.Admissible) (s : S) (x : ℝ) : 1 - dr m s x / m.δb ≤ 1 := by
  have := div_nonneg (dr_nonneg (m := m) s x) hm.δb_pos.le; linarith

lemma X_cont (hm : m.Admissible) (j : ℕ) : Continuous fun q : S × ℝ => X m q.1 j q.2 := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    have := (dr_cont hm).comp (continuous_fst.prodMk ih)
    simp only [Function.comp_def] at this
    exact ih.mul (continuous_const.sub (this.div_const _))
lemma drX_cont (hm : m.Admissible) (j : ℕ) : Continuous fun q : S × ℝ => dr m q.1 (X m q.1 j q.2) :=
  by
  have h := (dr_cont hm).comp (continuous_fst.prodMk (X_cont hm j))
  simp only [Function.comp_def] at h
  exact h
lemma Φ_cont (hm : m.Admissible) (r : ℕ) : Continuous fun q : S × ℝ => Φ m q.1 r q.2 :=
  continuous_finsetSum _ fun j _ => drX_cont hm j
lemma R_cont (hm : m.Admissible) (r : ℕ) : Continuous fun q : S × ℝ => R m q.1 r q.2 :=
  continuous_finsetProd _ fun j _ => (continuous_const.sub
    ((drX_cont hm j).div_const _)).inv₀ fun q => (fac_pos hm q.1 _).ne'
lemma R_pos (hm : m.Admissible) (s : S) (r : ℕ) (y : ℝ) : 0 < R m s r y :=
  Finset.prod_pos fun j _ => inv_pos.mpr (fac_pos hm s _)
lemma C_cont (hm : m.Admissible) (r : ℕ) : Continuous fun q : S × ℝ => C m q.1 r q.2 :=
  continuous_finsetProd _ fun j _ => by
    have u : Continuous fun q : S × ℝ => m.u1 q.1 := hm.u1_cont.comp continuous_fst
    have b : Continuous fun q : S × ℝ => ps m q.1 (X m q.1 j q.2) := (X_cont hm j).min (u.div_const _)
    have h1 := Real.continuous_exp.comp ((continuous_const (y := m.α * m.μ)).mul (b.mul (drX_cont hm j)))
    have h2 := (K_cont hm).comp ((continuous_const (y := m.α)).mul (u.sub ((continuous_const (y := m.μ)).mul b)))
    simp only [Function.comp_def] at h1 h2
    exact h1.mul h2
lemma C_pos (hm : m.Admissible) (s : S) (r : ℕ) (y : ℝ) : 0 < C m s r y :=
  Finset.prod_pos fun j _ => mul_pos (exp_pos _) (K_pos hm _)

lemma X_nonneg (hm : m.Admissible) (s : S) (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ X m s j y := by
  induction j with
  | zero => exact hy
  | succ j ih => exact mul_nonneg ih (fac_pos hm s _).le
lemma X_pos (hm : m.Admissible) (s : S) (j : ℕ) {y : ℝ} (hy : 0 < y) : 0 < X m s j y := by
  induction j with
  | zero => exact hy
  | succ j ih => exact mul_pos ih (fac_pos hm s _)
lemma X_lt (hm : m.Admissible) (s : S) (j : ℕ) {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') :
    X m s j y < X m s j y' := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have a := X_nonneg hm s j hy
    have b : 1 - dr m s (X m s j y) / m.δb ≤ 1 - dr m s (X m s j y') / m.δb := by
      have := div_le_div_of_nonneg_right (dr_anti hm s ih.le) hm.δb_pos.le; linarith
    calc X m s j y * (1 - dr m s (X m s j y) / m.δb)
        ≤ X m s j y * (1 - dr m s (X m s j y') / m.δb) := mul_le_mul_of_nonneg_left b a
      _ < _ := mul_lt_mul_of_pos_right ih (fac_pos hm s _)
lemma X_big (hm : m.Admissible) (s : S) (j : ℕ) {y : ℝ} (hy : m.u1 s / m.μ ≤ y) : X m s j y = y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [X, ih, dr_zero hm s hy]; simp
lemma X_R (hm : m.Admissible) (s : S) (r : ℕ) (y : ℝ) : X m s r y * R m s r y = y := by
  induction r with
  | zero => simp [X, R]
  | succ r ih =>
    have := (fac_pos hm s (X m s r y)).ne'
    rw [R, Finset.prod_range_succ, ← R, X]
    calc _ = X m s r y * R m s r y * ((1 - dr m s (X m s r y) / m.δb) * (1 - dr m s (X m s r y) / m.δb)⁻¹) := by ring
      _ = y := by rw [mul_inv_cancel₀ this, ih, mul_one]

lemma Φ_nonneg (s : S) (r : ℕ) (y : ℝ) : 0 ≤ Φ m s r y := Finset.sum_nonneg fun _ _ => dr_nonneg _ _
lemma Φ_le (hm : m.Admissible) (s : S) (r : ℕ) (y : ℝ) : Φ m s r y ≤ r * m.δb := by
  have := Finset.sum_le_card_nsmul (Finset.range r) (fun j => dr m s (X m s j y)) m.δb
    fun j _ => (dr_lt hm s _).le
  rw [Finset.card_range, nsmul_eq_mul] at this
  exact this
lemma Φ_anti (hm : m.Admissible) (s : S) (r : ℕ) {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') :
    Φ m s r y' ≤ Φ m s r y :=
  Finset.sum_le_sum fun j _ => dr_anti hm s (X_lt hm s j hy h).le
lemma Φ_big (hm : m.Admissible) (s : S) (r : ℕ) {y : ℝ} (hy : m.u1 s / m.μ ≤ y) : Φ m s r y = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [X_big hm s j hy, dr_zero hm s hy]

/-- the premium falls by less than the relative gain in wealth -/
lemma Φ_ratio (hm : m.Admissible) (s : S) (r : ℕ) {y y' : ℝ} (hy : 0 < y) (h : y < y') :
    Φ m s r y - Φ m s r y' ≤ m.δb * (X m s r y' / X m s r y - y' / y) := by
  induction r with
  | zero => simp [Φ, X]
  | succ r ih =>
    simp only [Φ, Finset.sum_range_succ] at ih ⊢
    set x := X m s r y with hx
    set x' := X m s r y' with hx'
    have x0 : 0 < x := X_pos hm s r hy
    have xx : x < x' := X_lt hm s r hy.le h
    have f0 := fac_pos hm s x
    have f1 := fac_le hm s x
    have f0' := fac_pos hm s x'
    have fd := dr_anti hm s xx.le
    have hb := hm.δb_pos
    simp only [X, ← hx, ← hx']
    set g := 1 - dr m s x / m.δb with hg
    set g' := 1 - dr m s x' / m.δb with hg'
    have e1 : dr m s x - dr m s x' = m.δb * (g' - g) := by rw [hg, hg']; field_simp; ring
    have gg : g ≤ g' := by
      have := div_le_div_of_nonneg_right fd hb.le; rw [hg, hg']; linarith
    have e2 : g' - g ≤ x' * g' / (x * g) - x' / x := by
      have : x' * g' / (x * g) - x' / x = (x' / x) * ((g' - g) / g) := by field_simp
      rw [this]
      have a1 : 1 ≤ x' / x := (one_le_div x0).mpr xx.le
      have a2 : g' - g ≤ (g' - g) / g := by
        rw [le_div_iff₀ f0]; nlinarith
      have a3 : 0 ≤ (g' - g) / g := div_nonneg (by linarith) f0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left e2 hb.le
    linarith

/-- purchasing power needed for the continuation `y`, the left side of the budget equation -/
noncomputable def F (m : Market S D) (s : S) (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  m.δb * X m s m.n (max y 0) + min p.1 (X m s m.n (max y 0)) * Φ m s m.n (max y 0) + min y 0
    - (m.w0 / 2 + p.1 * p.2)

lemma F_cont (hm : m.Admissible) : Continuous fun q : ℝ × (S × (ℝ × ℝ)) => F m q.2.1 q.1 q.2.2 := by
  have a : Continuous fun q : ℝ × (S × (ℝ × ℝ)) => (q.2.1, max q.1 0) := by fun_prop
  have b := (X_cont hm m.n).comp a
  have c := (Φ_cont hm m.n).comp a
  simp only [Function.comp_def] at b c
  unfold F
  fun_prop

lemma F_mono (hm : m.Admissible) (s : S) (p : ℝ × ℝ) : StrictMono fun y => F m s y p := by
  have key : ∀ y y' : ℝ, 0 ≤ y → y < y' →
      m.δb * X m s m.n y + min p.1 (X m s m.n y) * Φ m s m.n y <
      m.δb * X m s m.n y' + min p.1 (X m s m.n y') * Φ m s m.n y' := by
    intro y y' hy h
    set x := X m s m.n y with hx
    set x' := X m s m.n y' with hx'
    have xx : x < x' := X_lt hm s _ hy h
    have x0 : 0 ≤ x := X_nonneg hm s _ hy
    have φφ := Φ_anti hm s m.n hy h
    have φ0' := Φ_nonneg (m := m) s m.n y'
    have hb := mul_lt_mul_of_pos_left xx hm.δb_pos
    rcases le_total p.1 0 with hp | hp
    · rw [min_eq_left (hp.trans x0), min_eq_left (hp.trans (x0.trans xx.le))]
      nlinarith [mul_nonneg (neg_nonneg.mpr hp) (sub_nonneg.mpr φφ)]
    · have c1 : min p.1 x ≤ min p.1 x' := min_le_min le_rfl xx.le
      have c2 : min p.1 x ≤ x := min_le_right _ _
      have c3 := mul_le_mul_of_nonneg_right c1 φ0'
      have c4 := mul_le_mul_of_nonneg_right c2 (sub_nonneg.mpr φφ)
      have c5 : x * (Φ m s m.n y - Φ m s m.n y') < m.δb * (x' - x) := by
        rcases hy.eq_or_lt with h0 | h0
        · have : x = 0 := by
            rw [hx, ← h0]
            have : ∀ j, X m s j 0 = 0 := fun j => by
              induction j with
              | zero => rfl
              | succ j ih => rw [X, ih, zero_mul]
            exact this _
          rw [this] at hb ⊢; linarith
        · have xp : 0 < x := X_pos hm s _ h0
          have a := mul_le_mul_of_nonneg_left (Φ_ratio hm s m.n h0 h) x0
          have b : x * (m.δb * (x' / x - y' / y)) = m.δb * (x' - x * (y' / y)) := by
            field_simp
          have c : 1 < y' / y := (one_lt_div h0).mpr h
          rw [← hx, ← hx', b] at a
          have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left c xp) hm.δb_pos
          linarith
      nlinarith
  intro y y' h
  simp only [F]
  have m1 : min y 0 ≤ min y' 0 := min_le_min h.le le_rfl
  rcases lt_or_ge y 0 with h0 | h0
  · have m2 : min y 0 < min y' 0 := by rw [min_eq_left h0.le]; exact lt_min h h0
    rcases le_or_gt y' 0 with h1 | h1
    · rw [max_eq_right h0.le, max_eq_right h1]; linarith
    · have := key 0 y' le_rfl h1
      rw [max_eq_right h0.le, max_eq_left h1.le]; linarith
  · have := key y y' h0 h
    rw [max_eq_left h0, max_eq_left (h0.trans h.le)]; linarith

lemma F_low (s : S) (p : ℝ × ℝ) : ∃ y, F m s y p ≤ 0 := by
  set c := m.δb * X m s m.n 0 + min p.1 (X m s m.n 0) * Φ m s m.n 0 - (m.w0 / 2 + p.1 * p.2) with hc
  refine ⟨-|c|, ?_⟩
  have a := abs_nonneg c
  simp only [F, max_eq_right (neg_nonpos.mpr a), min_eq_left (neg_nonpos.mpr a)]
  linarith [le_abs_self c]

lemma F_high (hm : m.Admissible) (s : S) (p : ℝ × ℝ) : ∃ y, 0 ≤ F m s y p := by
  set A := m.w0 / 2 + p.1 * p.2 with hA
  refine ⟨max (m.u1 s / m.μ) (A / m.δb), ?_⟩
  set y := max (m.u1 s / m.μ) (A / m.δb) with hy
  have y1 : m.u1 s / m.μ ≤ y := le_max_left _ _
  have y0 : 0 ≤ y := (div_pos (hm.u1_pos s) hm.μ_pos).le.trans y1
  have y2 : A ≤ m.δb * y := by
    have : A / m.δb ≤ y := le_max_right _ _
    rwa [div_le_iff₀' hm.δb_pos] at this
  simp only [F, ← hA, max_eq_left y0, min_eq_right y0, X_big hm s _ y1, Φ_big hm s _ y1]
  linarith

/-- value of a clamped variable at which a slope points out of the interval -/
lemma clamp_opt {lo hi x D : ℝ} (hl : lo ≤ hi) (hx : x = max lo (min hi (x + D))) {y : ℝ}
    (h1 : lo ≤ y) (h2 : y ≤ hi) : D * (y - x) ≤ 0 := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · have : x = lo := by
      rcases le_total lo (min hi (x + D)) with q | q
      · rw [max_eq_right q] at hx
        have := min_le_right hi (x + D); linarith
      · rwa [max_eq_left q] at hx
    subst this; nlinarith
  · subst hD; simp
  · have : x = hi := by
      rcases le_total hi (x + D) with q | q
      · rwa [min_eq_left q, max_eq_right hl] at hx
      · rw [min_eq_right q] at hx
        have := le_max_right lo (x + D); linarith
    subst this; nlinarith


/-! ## The equations of a symmetric equilibrium have a solution -/

/-- `x0` is the arbitrageurs' position in asset A in period 0, `φ0` its risk premium, `y s` describes
the continuation after the supply shock `s`. -/
structure Reduced (m : Market S D) (x0 φ0 : ℝ) (y : S → ℝ) : Prop where
  wealth : ∀ s, m.w0 + 2 * x0 * (φ0 - Φ m s m.n (y s)) = 2 * m.δb * X m s m.n (y s)
  y_cont : Continuous y
  y_pos : ∀ s, 0 < y s
  investors : ∫ s, exp (-(m.α * m.μ * x0 * Φ m s m.n (y s))) * C m s m.n (y s)
    * (φ0 - Φ m s m.n (y s) - ψ m (m.α * (m.u0 - m.μ * x0))) ∂(m.P : Measure S) = 0
  constr0 : ∀ s, 2 * x0 * (m.δb - φ0 + Φ m s m.n (y s)) ≤ m.w0 ∧
    -(2 * x0) * (m.δb + φ0 - Φ m s m.n (y s)) ≤ m.w0
  arb : ∀ x, (∀ s, 2 * x * (m.δb - φ0 + Φ m s m.n (y s)) ≤ m.w0 ∧
      -(2 * x) * (m.δb + φ0 - Φ m s m.n (y s)) ≤ m.w0) →
    (∫ s, m.U' ((m.w0 + 2 * x0 * (φ0 - Φ m s m.n (y s))) * R m s m.n (y s)) * R m s m.n (y s)
      * (φ0 - Φ m s m.n (y s)) ∂(m.P : Measure S)) * (x - x0) ≤ 0

set_option maxHeartbeats 1000000 in
theorem reduced_exists (hm : m.Admissible) : ∃ x0 φ0 y, Reduced m x0 φ0 y := by
  have hα := hm.α_pos
  have hμ := hm.μ_pos
  have hw := hm.w0_pos
  have hb := hm.δb_pos
  haveI := ne_S m
  obtain ⟨r, rc, rz'⟩ := exists_continuous_root (E := S × (ℝ × ℝ)) (F := fun z q => F m q.1 z q.2)
    (F_cont hm) (fun q => F_mono hm q.1 q.2) (fun q => F_low q.1 q.2) (fun q => F_high hm q.1 q.2)
  have rz : ∀ s p, F m s (r (s, p)) p = 0 := fun s p => rz' (s, p)
  obtain ⟨Y, Yd⟩ : ∃ Y : S → ℝ × ℝ → ℝ, ∀ s p, Y s p = max (r (s, p)) 0 := ⟨_, fun _ _ => rfl⟩
  have Yc : Continuous fun q : S × (ℝ × ℝ) => Y q.1 q.2 := by
    simp only [Yd]; exact rc.max continuous_const
  have sYc : Continuous fun q : S × (ℝ × ℝ) => (q.1, Y q.1 q.2) := continuous_fst.prodMk Yc
  have Y0 : ∀ s p, 0 ≤ Y s p := fun s p => by rw [Yd]; exact le_max_right _ _
  obtain ⟨φ, φd⟩ : ∃ φ : S → ℝ × ℝ → ℝ, ∀ s p, φ s p = Φ m s m.n (Y s p) := ⟨_, fun _ _ => rfl⟩
  have φc : Continuous fun q : S × (ℝ × ℝ) => φ q.1 q.2 := by
    simp only [φd]; have h := (Φ_cont hm m.n).comp sYc
    simp only [Function.comp_def] at h; exact h
  obtain ⟨ρ, ρd⟩ : ∃ ρ : S → ℝ × ℝ → ℝ, ∀ s p, ρ s p = R m s m.n (Y s p) := ⟨_, fun _ _ => rfl⟩
  have ρc : Continuous fun q : S × (ℝ × ℝ) => ρ q.1 q.2 := by
    simp only [ρd]; have h := (R_cont hm m.n).comp sYc
    simp only [Function.comp_def] at h; exact h
  have ρp : ∀ s p, 0 < ρ s p := fun s p => by rw [ρd]; exact R_pos hm _ _ _
  obtain ⟨M, Md⟩ : ∃ M : S → ℝ × ℝ → ℝ, ∀ s p, M s p =
      exp (-(m.α * m.μ * p.1 * φ s p)) * C m s m.n (Y s p) := ⟨_, fun _ _ => rfl⟩
  have Mc : Continuous fun q : S × (ℝ × ℝ) => M q.1 q.2 := by
    simp only [Md]
    have h := (C_cont hm m.n).comp sYc
    simp only [Function.comp_def] at h
    have h' : Continuous fun q : S × (ℝ × ℝ) => exp (-(m.α * m.μ * q.2.1 * φ q.1 q.2)) := by fun_prop
    exact h'.mul h
  have Mp : ∀ s p, 0 < M s p := fun s p => by
    rw [Md]; exact mul_pos (exp_pos _) (C_pos hm _ _ _)
  have sl : ∀ p : ℝ × ℝ, Continuous fun s : S => (s, p) := fun p => by fun_prop
  have sw : Continuous fun q : (ℝ × ℝ) × S => (q.2, q.1) := by fun_prop
  have φs : ∀ p, Continuous fun s => φ s p := fun p => φc.comp (sl p)
  have Ms : ∀ p, Continuous fun s => M s p := fun p => Mc.comp (sl p)
  have φ0' : ∀ s p, 0 ≤ φ s p := fun s p => by rw [φd]; exact Φ_nonneg _ _ _
  have φ1' : ∀ s p, φ s p ≤ m.n * m.δb := fun s p => by rw [φd]; exact Φ_le hm _ _ _
  obtain ⟨mx, mxd⟩ : ∃ mx : ℝ × ℝ → ℝ, ∀ p, mx p = sSup ((fun s => φ s p) '' univ) := ⟨_, fun _ => rfl⟩
  obtain ⟨mn, mnd⟩ : ∃ mn : ℝ × ℝ → ℝ, ∀ p, mn p = sInf ((fun s => φ s p) '' univ) := ⟨_, fun _ => rfl⟩
  obtain ⟨T, Td⟩ : ∃ T : ℝ × ℝ → ℝ, ∀ p, T p = ∫ s, M s p ∂(m.P : Measure S) := ⟨_, fun _ => rfl⟩
  obtain ⟨av, avd⟩ : ∃ av : ℝ × ℝ → ℝ, ∀ p, av p = (∫ s, M s p * φ s p ∂(m.P : Measure S)) / T p :=
    ⟨_, fun _ => rfl⟩
  have S0 : ∀ p, 0 < T p := fun p => by rw [Td]; exact int_pos (Ms p) fun s => Mp s p
  have cp : ∀ p, IsCompact ((fun s => φ s p) '' univ) := fun p => isCompact_univ.image (φs p)
  have mxs : ∀ s p, φ s p ≤ mx p := fun s p => by
    rw [mxd]; exact le_csSup (cp p).bddAbove ⟨s, mem_univ s, rfl⟩
  have mns : ∀ s p, mn p ≤ φ s p := fun s p => by
    rw [mnd]; exact csInf_le (cp p).bddBelow ⟨s, mem_univ s, rfl⟩
  have mxa : ∀ p, ∃ s, mx p = φ s p := fun p => by
    obtain ⟨s, -, hs⟩ := isCompact_univ.exists_sSup_image_eq univ_nonempty (φs p).continuousOn
    exact ⟨s, by rw [mxd, hs]⟩
  have mna : ∀ p, ∃ s, mn p = φ s p := fun p => by
    obtain ⟨s, -, hs⟩ := isCompact_univ.exists_sInf_image_eq univ_nonempty (φs p).continuousOn
    exact ⟨s, by rw [mnd, hs]⟩
  have av1 : ∀ p, av p ≤ mx p := fun p => by
    rw [avd, div_le_iff₀ (S0 p), Td, ← integral_const_mul]
    refine integral_mono (intg ((Ms p).mul (φs p))) (intg (continuous_const.mul (Ms p))) fun s => ?_
    show M s p * φ s p ≤ mx p * M s p
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mxs s p) (Mp s p).le
  have av2 : ∀ p, mn p ≤ av p := fun p => by
    rw [avd, le_div_iff₀ (S0 p), Td, ← integral_const_mul]
    refine integral_mono (intg (continuous_const.mul (Ms p))) (intg ((Ms p).mul (φs p))) fun s => ?_
    show mn p * M s p ≤ M s p * φ s p
    rw [mul_comm (M s p)]; exact mul_le_mul_of_nonneg_right (mns s p) (Mp s p).le
  have mx1 : ∀ p, mx p ≤ m.n * m.δb := fun p => by obtain ⟨s, hs⟩ := mxa p; rw [hs]; exact φ1' s p
  have mn0 : ∀ p, 0 ≤ mn p := fun p => by obtain ⟨s, hs⟩ := mna p; rw [hs]; exact φ0' s p
  obtain ⟨G, Gd⟩ : ∃ G : ℝ × ℝ → ℝ, ∀ p, G p = ψ m (m.α * (m.u0 - m.μ * p.1)) + av p := ⟨_, fun _ => rfl⟩
  have Tc : Continuous T := by
    rw [funext Td]; exact pint (f := fun p s => M s p) (Mc.comp sw)
  have Gc : Continuous G := by
    rw [funext Gd]
    refine ((ψ_cont hm).comp (by fun_prop)).add ?_
    rw [funext avd]
    have n : Continuous fun p => ∫ s, M s p * φ s p ∂(m.P : Measure S) :=
      pint (f := fun p s => M s p * φ s p) ((Mc.mul φc).comp sw)
    exact n.div Tc fun p => (S0 p).ne'
  have T1 : ∀ p : ℝ × ℝ, ψ m (m.α * (m.u0 - m.μ * p.1)) < m.δb := fun p => ψ_lt hm _
  have T2 : ∀ p : ℝ × ℝ, -m.δb < ψ m (m.α * (m.u0 - m.μ * p.1)) := fun p => lt_ψ hm _
  have hiD : ∀ p, 0 < m.δb - G p + mx p := fun p => by
    have := av1 p; have := T1 p; rw [Gd]; linarith
  have loD : ∀ p, 0 < m.δb + G p - mn p := fun p => by
    have := av2 p; have := T2 p; rw [Gd]; linarith
  obtain ⟨hi, hid⟩ : ∃ hi : ℝ × ℝ → ℝ, ∀ p, hi p = m.w0 / (2 * (m.δb - G p + mx p)) := ⟨_, fun _ => rfl⟩
  obtain ⟨lo, lod⟩ : ∃ lo : ℝ × ℝ → ℝ, ∀ p, lo p = -(m.w0 / (2 * (m.δb + G p - mn p))) := ⟨_, fun _ => rfl⟩
  have mxc : Continuous mx := by
    rw [funext mxd]; exact isCompact_univ.continuous_sSup (f := fun p s => φ s p) (φc.comp sw)
  have mnc : Continuous mn := by
    rw [funext mnd]; exact isCompact_univ.continuous_sInf (f := fun p s => φ s p) (φc.comp sw)
  have hiD2 : ∀ p, 0 < 2 * (m.δb - G p + mx p) := fun p => mul_pos two_pos (hiD p)
  have loD2 : ∀ p, 0 < 2 * (m.δb + G p - mn p) := fun p => mul_pos two_pos (loD p)
  have hic : Continuous hi := by
    rw [funext hid]
    have e : Continuous fun p => 2 * (m.δb - G p + mx p) := by fun_prop
    exact continuous_const.div e fun p => (hiD2 p).ne'
  have loc : Continuous lo := by
    rw [funext lod]
    have e : Continuous fun p => 2 * (m.δb + G p - mn p) := by fun_prop
    exact (continuous_const.div e fun p => (loD2 p).ne').neg
  have hi0 : ∀ p, 0 < hi p := fun p => by rw [hid]; exact div_pos hw (hiD2 p)
  have lo0 : ∀ p, lo p < 0 := fun p => by rw [lod]; exact neg_lt_zero.mpr (div_pos hw (loD2 p))
  -- the interval `[lo, hi]` is the constraint
  have inC : ∀ p c, lo p ≤ c → c ≤ hi p → ∀ s,
      2 * c * (m.δb - G p + φ s p) ≤ m.w0 ∧ -(2 * c) * (m.δb + G p - φ s p) ≤ m.w0 := by
    intro p c h1 h2 s
    rw [hid] at h2; rw [lod] at h1
    have a1 : 2 * c * (m.δb - G p + mx p) ≤ m.w0 := by
      have := (le_div_iff₀ (hiD2 p)).mp h2
      linarith
    have a2 : -(2 * c) * (m.δb + G p - mn p) ≤ m.w0 := by
      have h1' : -c ≤ m.w0 / (2 * (m.δb + G p - mn p)) := by linarith
      have := (le_div_iff₀ (loD2 p)).mp h1'
      linarith
    have b1 := mxs s p; have b2 := mns s p
    rcases le_total 0 c with hc | hc
    · have c1 := mul_nonneg hc (sub_nonneg.mpr b1)
      have c2 := mul_nonneg hc hb.le
      exact ⟨by linarith, by linarith⟩
    · have c1 := mul_nonneg (neg_nonneg.mpr hc) (sub_nonneg.mpr b2)
      have c2 := mul_nonneg (neg_nonneg.mpr hc) hb.le
      exact ⟨by linarith, by linarith⟩
  have ofC : ∀ p c, (∀ s, 2 * c * (m.δb - G p + φ s p) ≤ m.w0 ∧
      -(2 * c) * (m.δb + G p - φ s p) ≤ m.w0) → lo p ≤ c ∧ c ≤ hi p := by
    intro p c H
    constructor
    · obtain ⟨s, hs⟩ := mna p
      have h := (H s).2
      rw [← hs] at h
      have := (le_div_iff₀ (loD2 p)).mpr (show -c * (2 * (m.δb + G p - mn p)) ≤ m.w0 by linarith)
      rw [lod]; linarith
    · obtain ⟨s, hs⟩ := mxa p
      have h := (H s).1
      rw [← hs] at h
      rw [hid]
      exact (le_div_iff₀ (hiD2 p)).mpr (by linarith)
  have wpos : ∀ p c, lo p ≤ c → c ≤ hi p → ∀ s, 2 * m.δb * |c| ≤ m.w0 + 2 * c * (G p - φ s p) ∧
      0 < m.w0 + 2 * c * (G p - φ s p) := by
    intro p c h1 h2 s
    obtain ⟨a, b⟩ := inC p c h1 h2 s
    have k : 2 * m.δb * |c| ≤ m.w0 + 2 * c * (G p - φ s p) := by
      rcases abs_cases c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    refine ⟨k, ?_⟩
    rcases eq_or_ne c 0 with e | e
    · rw [e]; simpa using hw
    · have := mul_pos (mul_pos two_pos hb) (abs_pos.mpr e); linarith
  let cl : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun a p => max (lo p) (min (hi p) (a p))
  have clc : ∀ a, Continuous a → Continuous (cl a) := fun a ha => loc.max (hic.min ha)
  have cl1 : ∀ a p, lo p ≤ cl a p := fun a p => le_max_left _ _
  have cl2 : ∀ a p, cl a p ≤ hi p := fun a p =>
    max_le ((lo0 p).le.trans (hi0 p).le) (min_le_left _ _)
  let c : ℝ × ℝ → ℝ := cl Prod.fst
  have cc : Continuous c := clc _ continuous_fst
  obtain ⟨Q, Qd⟩ : ∃ Q : ℝ × ℝ → ℝ, ∀ p, Q p = ∫ s,
      m.U' ((m.w0 + 2 * c p * (G p - φ s p)) * ρ s p) * ρ s p * (G p - φ s p) ∂(m.P : Measure S) :=
    ⟨_, fun _ => rfl⟩
  have Qc : Continuous Q := by
    rw [funext Qd]
    refine pint (f := fun p s => m.U' ((m.w0 + 2 * c p * (G p - φ s p)) * ρ s p) * ρ s p * (G p - φ s p)) ?_
    have a := φc.comp sw
    have e1 := ρc.comp sw
    have c1 := cc.comp (continuous_fst (X := ℝ × ℝ) (Y := S))
    have G1 := Gc.comp (continuous_fst (X := ℝ × ℝ) (Y := S))
    simp only [Function.comp_def] at a e1 c1 G1
    have e2 : Continuous fun q : (ℝ × ℝ) × S => G q.1 - φ q.2 q.1 := G1.sub a
    have e3 : Continuous fun q : (ℝ × ℝ) × S => m.w0 + 2 * c q.1 * (G q.1 - φ q.2 q.1) :=
      continuous_const.add ((continuous_const.mul c1).mul e2)
    refine ((hm.U'_cont.comp_continuous (e3.mul e1) fun q => ?_).mul e1).mul e2
    exact mul_pos (wpos q.1 (c q.1) (cl1 _ q.1) (cl2 _ q.1) q.2).2 (ρp q.2 q.1)
  let g : ℝ × ℝ → ℝ := cl fun p => c p + Q p
  have gc : Continuous g := clc _ (cc.add Qc)
  have t1 : 0 < m.δb - ψ m (m.α * m.u0) := by linarith [ψ_lt hm (m.α * m.u0)]
  let L : ℝ := max (m.w0 / (2 * (m.δb - ψ m (m.α * m.u0)))) (m.w0 / (2 * m.δb)) + 1
  have L1 : m.w0 / (2 * (m.δb - ψ m (m.α * m.u0))) < L := (le_max_left _ _).trans_lt (lt_add_one _)
  have L2 : m.w0 / (2 * m.δb) < L := (le_max_right _ _).trans_lt (lt_add_one _)
  have L0 : 0 < L := lt_trans (by positivity) L2
  let g' : ℝ × ℝ → ℝ := fun p => max (-L) (min L (g p))
  have g'c : Continuous g' := continuous_const.max (continuous_const.min gc)
  have nb : 0 ≤ (m.n : ℝ) * m.δb := by positivity
  obtain ⟨p, e1, e2⟩ := fixed_point_plane (N := L + (m.n * m.δb + m.δb)) g'c Gc (by linarith)
    (fun p => by
      have a : -L ≤ g' p := le_max_left _ _
      have b : g' p ≤ L := max_le (by linarith) (min_le_left _ _)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    (fun p => by
      have a1 := av1 p; have a2 := av2 p; have a3 := T1 p; have a4 := T2 p
      have a5 := mx1 p; have a6 := mn0 p
      refine abs_lt.mpr ⟨?_, ?_⟩ <;> rw [Gd] <;> linarith)
  -- the cut at `L` does not bind
  have gl : lo p ≤ g p := cl1 (fun p => c p + Q p) p
  have gh : g p ≤ hi p := cl2 (fun p => c p + Q p) p
  have hiL : 0 < p.1 → hi p < L := fun hp => by
    refine lt_of_le_of_lt ?_ L1
    rw [hid]
    have : ψ m (m.α * (m.u0 - m.μ * p.1)) ≤ ψ m (m.α * m.u0) :=
      ψ_mono hm (by nlinarith [mul_pos hα (mul_pos hμ hp)])
    have a := av1 p
    refine div_le_div_of_nonneg_left hw.le (by positivity) ?_
    rw [Gd]; linarith
  have loL : p.1 < 0 → -L < lo p := fun hp => by
    have : 0 ≤ ψ m (m.α * (m.u0 - m.μ * p.1)) := by
      rw [← ψ_zero hm]
      exact ψ_mono hm (mul_nonneg hα.le (by nlinarith [mul_pos hμ (neg_pos.mpr hp), hm.u0_pos]))
    have a := av2 p
    have : m.w0 / (2 * (m.δb + G p - mn p)) ≤ m.w0 / (2 * m.δb) :=
      div_le_div_of_nonneg_left hw.le (by positivity) (by rw [Gd]; linarith)
    rw [lod]; linarith
  have x0g : g p = p.1 := by
    have e : max (-L) (min L (g p)) = p.1 := e1
    rcases le_total (g p) L with q1 | q1
    · rw [min_eq_right q1] at e
      rcases le_total (-L) (g p) with q2 | q2
      · rwa [max_eq_right q2] at e
      · rw [max_eq_left q2] at e
        have := loL (by linarith); linarith
    · rw [min_eq_left q1, max_eq_right (by linarith)] at e
      have := hiL (by linarith); linarith
  have x0l : lo p ≤ p.1 := x0g ▸ gl
  have x0h : p.1 ≤ hi p := x0g ▸ gh
  have c0 : c p = p.1 := by
    show max (lo p) (min (hi p) p.1) = p.1
    rw [min_eq_right x0h, max_eq_right x0l]
  have W := wpos p p.1 x0l x0h
  -- the continuation is the one of the model
  have hY : ∀ s, m.w0 + 2 * p.1 * (G p - φ s p) = 2 * m.δb * X m s m.n (Y s p) := by
    intro s
    have hF := rz s p
    simp only [F] at hF
    rw [← Yd s p, ← φd s p, show p.2 = G p from e2.symm] at hF
    obtain ⟨w, w'⟩ := W s
    have f0 := φ0' s p
    have x0 := X_nonneg hm s m.n (Y0 s p)
    have hp := mul_le_mul_of_nonneg_left (le_abs_self p.1) hb.le
    rcases le_total p.1 (X m s m.n (Y s p)) with q | q
    · rw [min_eq_left q] at hF
      rcases le_or_gt 0 (r (s, p)) with q' | q'
      · rw [min_eq_right q'] at hF; linarith
      · exfalso
        have z : Y s p = 0 := by rw [Yd]; exact max_eq_right q'.le
        have z' : ∀ j, X m s j 0 = 0 := fun j => by
          induction j with
          | zero => rfl
          | succ j ih => rw [X, ih, zero_mul]
        rw [min_eq_left q'.le, z, z'] at hF
        linarith
    · rw [min_eq_right q] at hF
      have k := mul_nonneg (sub_nonneg.mpr q) f0
      have q2 := mul_le_mul_of_nonneg_left q hb.le
      rcases le_or_gt 0 (r (s, p)) with q' | q'
      · rw [min_eq_right q'] at hF
        have : p.1 = X m s m.n (Y s p) := by
          refine le_antisymm ?_ q
          refine le_of_mul_le_mul_left ?_ hb
          linarith
        rw [← this] at hF ⊢; linarith
      · exfalso
        rw [min_eq_left q'.le] at hF
        linarith
  refine ⟨p.1, G p, fun s => Y s p, ?_⟩
  refine
    { wealth := fun s => by have := hY s; rwa [φd] at this
      y_cont := Yc.comp (sl p)
      y_pos := fun s => ?_
      investors := ?_
      constr0 := fun s => by have := inC p p.1 x0l x0h s; rwa [φd] at this
      arb := fun x hx => ?_ }
  · refine lt_of_le_of_ne (Y0 s p) fun h => ?_
    have a := (W s).2
    have z' : ∀ j, X m s j 0 = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [X, ih, zero_mul]
    rw [hY s, ← h, z'] at a
    simp at a
  · have e : T p * av p = ∫ s, M s p * φ s p ∂(m.P : Measure S) := by
      rw [avd]; exact mul_div_cancel₀ _ (S0 p).ne'
    have : ∀ s, exp (-(m.α * m.μ * p.1 * Φ m s m.n (Y s p))) * C m s m.n (Y s p)
        * (G p - Φ m s m.n (Y s p) - ψ m (m.α * (m.u0 - m.μ * p.1))) = M s p * av p - M s p * φ s p := by
      intro s; rw [Md, Gd, φd]; ring
    simp only [this]
    have i1 : Integrable (fun s => M s p * av p) (m.P : Measure S) := intg ((Ms p).mul continuous_const)
    have i2 : Integrable (fun s => M s p * φ s p) (m.P : Measure S) := intg ((Ms p).mul (φs p))
    rw [integral_sub i1 i2, integral_mul_const, ← Td, e, sub_self]
  · simp only [← φd] at hx
    obtain ⟨y1, y2⟩ := ofC p x hx
    have e : p.1 = max (lo p) (min (hi p) (p.1 + Q p)) := by
      have : g p = max (lo p) (min (hi p) (c p + Q p)) := rfl
      rw [x0g, c0] at this; exact this
    have := clamp_opt ((lo0 p).le.trans (hi0 p).le) e y1 y2
    simpa only [Qd, c0, φd, ρd] using this


/-! ## Definition 1 of the paper -/

/-- Prices of the assets `i` (`true` = A, `false` = B): in period 0, and in period `t ≥ 1` contingent on
the shock `s` and the news so far, the list `[δ₁, ..., δ_t]`. -/
structure Prices (S D : Type) where
  p0 : Bool → ℝ
  p1 : Bool → S → List D → ℝ

/-- A plan for holdings of one asset: in period 0, and in period `t ≥ 1` contingent on the shock and
the news `[δ₁, ..., δ_t]`. -/
structure Holding (S D : Type) where
  y0 : ℝ
  y1 : S → List D → ℝ

/-- expectation, for values in `[0,∞]`, over `k` further independent news, listed in the order of time -/
noncomputable def En (m : Market S D) : ℕ → (List D → ENNReal) → ENNReal
  | 0, g => g []
  | k + 1, g => ∫⁻ d, En m k (fun l => g (d :: l)) ∂(m.pr : Measure D)

/-- expectation over the supply shock `s`, the news `d` of period 1 and the news `l` of the other
periods `2, ..., T` -/
noncomputable def E (m : Market S D) (g : S → D → List D → ENNReal) : ENNReal :=
  ∫⁻ s, ∫⁻ d, En m m.n (g s d) ∂(m.pr : Measure D) ∂(m.P : Measure S)

/-- the budget constraint (1) of the `i`-investors from period 1 on: wealth after the further news `l`,
from wealth `w` at the news `h`; the supply shocks are `u_A = u`, `u_B = -u` -/
def investorW (m : Market S D) (q : Prices S D) (i : Bool) (y : Holding S D) (s : S) :
    ℝ → List D → List D → ℝ
  | w, _, [] => w
  | w, h, d :: l => investorW m q i y s
      (w + y.y1 s h * (q.p1 i s (h ++ [d]) - q.p1 i s h) + σ i * m.u1 s * m.v d) (h ++ [d]) l

/-- final wealth of the `i`-investors -/
def investorWealth (m : Market S D) (q : Prices S D) (i : Bool) (y : Holding S D) (s : S) (d : D)
    (l : List D) : ℝ :=
  investorW m q i y s (m.wI i + y.y0 * (q.p1 i s [d] - q.p0 i) + σ i * m.u0 * m.v d) [d] l

/-- problem `P_i` is to maximise `-E exp(-α w_T)`; this is `E exp(-α w_T)`, to be minimised -/
noncomputable def investorLoss (m : Market S D) (q : Prices S D) (i : Bool) (y : Holding S D) : ENNReal :=
  E m fun s d l => ENNReal.ofReal (exp (-m.α * investorWealth m q i y s d l))

/-- the arbitrageurs' budget constraint from period 1 on -/
def arbW (q : Prices S D) (x : Bool → Holding S D) (s : S) : ℝ → List D → List D → ℝ
  | w, _, [] => w
  | w, h, d :: l => arbW q x s
      (w + ∑ i, (x i).y1 s h * (q.p1 i s (h ++ [d]) - q.p1 i s h)) (h ++ [d]) l

/-- an arbitrageur's wealth at the shock `s` and the news `d :: l` -/
def arbWealth (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) (s : S) (d : D) (l : List D) : ℝ :=
  arbW q x s (m.w0 + ∑ i, (x i).y0 * (q.p1 i s [d] - q.p0 i)) [d] l

/-- the financial constraint in every period `0, ..., T-1`: wealth covers a loss in the A-account at one
outcome of the next period plus a loss in the B-account at any other outcome, that is, the sum of the
largest possible losses of the two margin accounts -/
structure Feasible (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) : Prop where
  period0 : ∀ a b : S × D, (x true).y0 * (q.p0 true - q.p1 true a.1 [a.2])
    + (x false).y0 * (q.p0 false - q.p1 false b.1 [b.2]) ≤ m.w0
  later : ∀ s d l, l.length < m.n → ∀ a b : D,
    (x true).y1 s (d :: l) * (q.p1 true s (d :: l) - q.p1 true s (d :: l ++ [a]))
    + (x false).y1 s (d :: l) * (q.p1 false s (d :: l) - q.p1 false s (d :: l ++ [b])) ≤ arbWealth m q x s d l

/-- a plan that arbitrageurs can choose: it obeys the constraint, and utility is finite -/
structure Allowed (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) : Prop where
  feasible : Feasible m q x
  finite : ∀ s d l, l.length = m.n → arbWealth m q x s d l ∈ m.dom

/-- the utility of final wealth is at most `B` in all states -/
def UtilityLe (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) (B : ℝ) : Prop :=
  ∀ s d l, l.length = m.n → m.U (arbWealth m q x s d l) ≤ B

/-- `E (B - U(w_T))` in `[0,∞]`. For `UtilityLe m q x B` this is `B - E U(w_T)`, also when the
expected utility is `-∞`; so a plan has the higher expected utility if this is smaller. -/
noncomputable def shortfall (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) (B : ℝ) : ENNReal :=
  E m fun s d l => ENNReal.ofReal (B - m.U (arbWealth m q x s d l))

/-- a plan depends measurably on the information -/
def MeasurablePlan (f : S → List D → ℝ) : Prop :=
  ∀ k, Measurable fun e : S × (Fin k → D) => f e.1 (List.ofFn e.2)

/-- Definition 1: in period `T = n + 1` prices equal the payoffs, every agent's plan is optimal among all
plans contingent on the information of each period, and markets clear in every period `0, ..., T-1`.
Prices and equilibrium plans are measurable. The plans they are compared with are all functions of the
information; for the measurable ones among them `E` is the usual expectation. -/
structure IsCompetitiveEquilibrium (m : Market S D) (q : Prices S D) (y x : Bool → Holding S D) : Prop where
  payoff : ∀ i s h, h.length = m.n + 1 → q.p1 i s h = m.δ0 + (h.map m.v).sum
  measurable : ∀ i, MeasurablePlan (q.p1 i) ∧ MeasurablePlan (y i).y1 ∧ MeasurablePlan (x i).y1
  investors : ∀ i (y' : Holding S D), investorLoss m q i (y i) ≤ investorLoss m q i y'
  allowed : Allowed m q x
  /-- the utility of every plan is bounded above -/
  bounded : ∀ x', Allowed m q x' → ∃ B, UtilityLe m q x' B
  arbitrageurs : ∀ x', Allowed m q x' → ∀ B, UtilityLe m q x' B → UtilityLe m q x B →
    shortfall m q x B ≤ shortfall m q x' B
  clear0 : ∀ i, (y i).y0 + m.μ * (x i).y0 = 0
  clear1 : ∀ i s h, 1 ≤ h.length → h.length ≤ m.n → (y i).y1 s h + m.μ * (x i).y1 s h = 0

/-- symmetric in the paper's sense: the risk premia of the two assets are opposites, and so are the
arbitrageurs' positions -/
structure IsSymmetric (m : Market S D) (q : Prices S D) (x : Bool → Holding S D) : Prop where
  premium0 : m.δ0 - q.p0 false = -(m.δ0 - q.p0 true)
  premium : ∀ s h, m.δ0 + (h.map m.v).sum - q.p1 false s h = -(m.δ0 + (h.map m.v).sum - q.p1 true s h)
  position0 : (x false).y0 = -(x true).y0
  position : ∀ s h, (x false).y1 s h = -(x true).y1 s h

/-! ## The reduced equations give an equilibrium -/

/-- risk premia `±φ` of the two assets -/
noncomputable def symPrices (m : Market S D) (φ0 : ℝ) (y : S → ℝ) : Prices S D where
  p0 i := m.δ0 - σ i * φ0
  p1 i s h := m.δ0 + (h.map m.v).sum - σ i * Φ m s (m.n + 1 - h.length) (y s)

/-- opposite positions in the two assets, `c` times those of the arbitrageurs -/
noncomputable def symHold (m : Market S D) (c x0 : ℝ) (y : S → ℝ) (i : Bool) : Holding S D where
  y0 := c * (σ i * x0)
  y1 s h := c * (σ i * ps m s (X m s (m.n - h.length) (y s)))

lemma price_step (φ0 : ℝ) (y : S → ℝ) (i : Bool) (s : S) {h : List D} {r : ℕ}
    (hr : h.length + (r + 1) = m.n + 1) (d : D) :
    (symPrices m φ0 y).p1 i s (h ++ [d]) - (symPrices m φ0 y).p1 i s h =
      m.v d + σ i * dr m s (X m s r (y s)) := by
  have e1 : m.n + 1 - (h ++ [d]).length = r := by simp; omega
  have e2 : m.n + 1 - h.length = r + 1 := by omega
  simp only [symPrices, e1, e2, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Φ, Finset.sum_range_succ]
  ring

lemma ψσ (hm : m.Admissible) (i : Bool) (k : ℝ) : ψ m (σ i * k) = σ i * ψ m k ∧ K m (σ i * k) = K m k := by
  cases i
  · simp only [σ, Bool.false_eq_true, if_false, neg_one_mul, ψ_neg hm, K_neg hm]; exact ⟨trivial, trivial⟩
  · simp only [σ, if_true, one_mul]; exact ⟨trivial, trivial⟩

/-- the investors' first-order condition gives a minimum -/
lemma min_step (hm : m.Admissible) (i : Bool) (u p Y : ℝ) :
    exp (m.α * m.μ * (p * ψ m (m.α * (u - m.μ * p)))) * K m (m.α * (u - m.μ * p)) ≤
      exp (-m.α * Y * (σ i * ψ m (m.α * (u - m.μ * p)))) * K m (m.α * (Y + σ i * u)) := by
  set κ := m.α * (u - m.μ * p) with hκ
  obtain ⟨a, b⟩ := ψσ hm i κ
  have t := K_tangent hm (σ i * κ) (m.α * (Y + σ i * u))
  rw [a, b] at t
  have hs := σσ i
  have e : exp (m.α * m.μ * (p * ψ m κ)) * exp (-((m.α * (Y + σ i * u) - σ i * κ) * (σ i * ψ m κ))) =
      exp (-m.α * Y * (σ i * ψ m κ)) := by
    rw [← exp_add]; congr 1
    rw [hκ]
    linear_combination (-(m.α * m.μ * p * ψ m (m.α * (u - m.μ * p)))) * hs
  calc _ ≤ exp (m.α * m.μ * (p * ψ m κ)) * (exp (-((m.α * (Y + σ i * u) - σ i * κ) * (σ i * ψ m κ))) *
        K m (m.α * (Y + σ i * u))) := mul_le_mul_of_nonneg_left t (exp_pos _).le
    _ = _ := by rw [← mul_assoc, e]

/-- one period of the investors' problem -/
lemma lint_exp (hm : m.Admissible) (w Y e c c' : ℝ) (hc : 0 ≤ c') :
    ∫⁻ d, ENNReal.ofReal (exp (-m.α * (w + Y * (m.v d + e) + c * m.v d)) * c') ∂(m.pr : Measure D) =
      ENNReal.ofReal (exp (-m.α * w) * (exp (-m.α * Y * e) * K m (m.α * (Y + c))) * c') := by
  have e1 : ∀ d, exp (-m.α * (w + Y * (m.v d + e) + c * m.v d)) * c' =
      (exp (-m.α * w) * exp (-m.α * Y * e) * c') * exp (-(m.α * (Y + c) * m.v d)) := by
    intro d
    have : exp (-m.α * (w + Y * (m.v d + e) + c * m.v d)) =
        exp (-m.α * w) * exp (-m.α * Y * e) * exp (-(m.α * (Y + c) * m.v d)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this]; ring
  simp only [e1]
  have h : ∫⁻ d, ENNReal.ofReal ((exp (-m.α * w) * exp (-m.α * Y * e) * c') * exp (-(m.α * (Y + c) * m.v d)))
      ∂(m.pr : Measure D) = ENNReal.ofReal (∫ d, (exp (-m.α * w) * exp (-m.α * Y * e) * c') *
        exp (-(m.α * (Y + c) * m.v d)) ∂(m.pr : Measure D)) :=
    ofReal_int_eq (continuous_const.mul (ec hm _)) fun d => by positivity
  rw [h, integral_const_mul]
  congr 1
  rw [K]; ring

lemma C_succ (s : S) (r : ℕ) (y : ℝ) : C m s (r + 1) y = C m s r y *
    (exp (m.α * m.μ * (ps m s (X m s r y) * dr m s (X m s r y)))
      * K m (m.α * (m.u1 s - m.μ * ps m s (X m s r y)))) := by
  rw [C, Finset.prod_range_succ, ← C]

lemma investor_later_le (hm : m.Admissible) (φ0 : ℝ) (y : S → ℝ) (i : Bool) (s : S) (y' : Holding S D)
    (r : ℕ) : ∀ (w : ℝ) (h : List D), h.length + r = m.n + 1 →
    ENNReal.ofReal (exp (-m.α * w) * C m s r (y s)) ≤
      En m r (fun l => ENNReal.ofReal (exp (-m.α * investorW m (symPrices m φ0 y) i y' s w h l))) := by
  induction r with
  | zero => intro w h _; simp [En, investorW, C]
  | succ r ih =>
    intro w h hr
    have hr' : ∀ d, (h ++ [d]).length + r = m.n + 1 := fun d => by simp; omega
    simp only [En, investorW, price_step φ0 y i s hr]
    refine le_trans ?_ (lintegral_mono fun d => ih _ _ (hr' d))
    rw [lint_exp hm _ _ _ _ _ (C_pos hm _ _ _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨d1, -⟩ := ps_eq hm s (X m s r (y s))
    have k := min_step hm i (m.u1 s) (ps m s (X m s r (y s))) (y'.y1 s h)
    rw [← d1] at k
    have c := (C_pos hm s r (y s)).le
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k c) (exp_pos (-m.α * w)).le
    rw [C_succ]
    calc _ = _ := by ring
      _ ≤ _ := this
      _ = _ := by ring

lemma investor_later_eq (hm : m.Admissible) (φ0 x0 : ℝ) (y : S → ℝ) (i : Bool) (s : S)
    (r : ℕ) : ∀ (w : ℝ) (h : List D), h.length + r = m.n + 1 →
    En m r (fun l => ENNReal.ofReal (exp (-m.α *
      investorW m (symPrices m φ0 y) i (symHold m (-m.μ) x0 y i) s w h l))) =
    ENNReal.ofReal (exp (-m.α * w) * C m s r (y s)) := by
  induction r with
  | zero => intro w h _; simp [En, investorW, C]
  | succ r ih =>
    intro w h hr
    have hr' : ∀ d, (h ++ [d]).length + r = m.n + 1 := fun d => by simp; omega
    have hj : m.n - h.length = r := by omega
    simp only [En, investorW, price_step φ0 y i s hr, ih _ _ (hr' _)]
    rw [lint_exp hm _ _ _ _ _ (C_pos hm _ _ _).le, C_succ]
    congr 1
    set x := X m s r (y s) with hx
    have yy : (symHold m (-m.μ) x0 y i).y1 s h = -m.μ * (σ i * ps m s x) := by
      simp only [symHold, hj, hx]
    have hs := σσ i
    have e1 : m.α * ((symHold m (-m.μ) x0 y i).y1 s h + σ i * m.u1 s) =
        σ i * (m.α * (m.u1 s - m.μ * ps m s x)) := by rw [yy]; ring
    have e2 : -m.α * (symHold m (-m.μ) x0 y i).y1 s h * (σ i * dr m s x) =
        m.α * m.μ * (ps m s x * dr m s x) := by
      rw [yy]; linear_combination (m.α * m.μ * ps m s x * dr m s x) * hs
    rw [e1, e2, (ψσ hm i _).2]
    ring

lemma prem0 (φ0 : ℝ) (y : S → ℝ) (i : Bool) (s : S) (d : D) :
    (symPrices m φ0 y).p1 i s [d] - (symPrices m φ0 y).p0 i = m.v d + σ i * (φ0 - Φ m s m.n (y s)) := by
  simp [symPrices]; ring

lemma investor_opt (hm : m.Admissible) {x0 φ0 : ℝ} {y : S → ℝ} (H : Reduced m x0 φ0 y)
    (i : Bool) (y' : Holding S D) : investorLoss m (symPrices m φ0 y) i (symHold m (-m.μ) x0 y i) ≤
      investorLoss m (symPrices m φ0 y) i y' := by
  have hs := σσ i
  have cy : Continuous fun s => (s, y s) := continuous_id.prodMk H.y_cont
  have cC : Continuous fun s => C m s m.n (y s) := by
    have h := (C_cont hm m.n).comp cy; simp only [Function.comp_def] at h; exact h
  have cΦ : Continuous fun s => Φ m s m.n (y s) := by
    have h := (Φ_cont hm m.n).comp cy; simp only [Function.comp_def] at h; exact h
  obtain ⟨A, Ad⟩ : ∃ A : ℝ → S → ℝ, ∀ Y s, A Y s = exp (-m.α * m.wI i) *
      (exp (-m.α * Y * (σ i * (φ0 - Φ m s m.n (y s)))) * K m (m.α * (Y + σ i * m.u0))) * C m s m.n (y s) :=
    ⟨_, fun _ _ => rfl⟩
  have Ac : ∀ Y, Continuous (A Y) := fun Y => by
    rw [funext (Ad Y)]
    have h' : Continuous fun s => exp (-m.α * Y * (σ i * (φ0 - Φ m s m.n (y s)))) := by fun_prop
    exact (continuous_const.mul (h'.mul continuous_const)).mul cC
  have A0 : ∀ Y s, 0 ≤ A Y s := fun Y s => by
    rw [Ad]; exact mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (K_pos hm _).le))
      (C_pos hm _ _ _).le
  have lin : ∀ Y s, ENNReal.ofReal (A Y s) = ∫⁻ d, ENNReal.ofReal (exp (-m.α * (m.wI i
      + Y * (m.v d + σ i * (φ0 - Φ m s m.n (y s))) + σ i * m.u0 * m.v d)) * C m s m.n (y s))
      ∂(m.pr : Measure D) := fun Y s => by
    rw [lint_exp hm _ _ _ _ _ (C_pos hm _ _ _).le, Ad]
  set z0 := -m.μ * (σ i * x0) with hz0
  have lossz : investorLoss m (symPrices m φ0 y) i (symHold m (-m.μ) x0 y i) =
      ENNReal.ofReal (∫ s, A z0 s ∂(m.P : Measure S)) := by
    rw [← ofReal_int_eq (Ac z0) (A0 z0)]
    refine lintegral_congr fun s => ?_
    rw [lin]
    refine lintegral_congr fun d => ?_
    have := investor_later_eq hm φ0 x0 y i s m.n (m.wI i
      + z0 * (m.v d + σ i * (φ0 - Φ m s m.n (y s))) + σ i * m.u0 * m.v d) [d] (by simp; omega)
    simp only [investorWealth, prem0]
    exact this
  have lossy : ENNReal.ofReal (∫ s, A y'.y0 s ∂(m.P : Measure S)) ≤
      investorLoss m (symPrices m φ0 y) i y' := by
    rw [← ofReal_int_eq (Ac y'.y0) (A0 y'.y0)]
    refine lintegral_mono fun s => ?_
    show ENNReal.ofReal (A y'.y0 s) ≤ _
    rw [lin]
    refine lintegral_mono fun d => ?_
    have := investor_later_le hm φ0 y i s y' m.n (m.wI i
      + y'.y0 * (m.v d + σ i * (φ0 - Φ m s m.n (y s))) + σ i * m.u0 * m.v d) [d] (by simp; omega)
    simp only [investorWealth, prem0]
    exact this
  rw [lossz]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) lossy
  -- period 0
  set k0 := m.α * (m.u0 - m.μ * x0) with hk0
  obtain ⟨p1, p2⟩ := ψσ hm i k0
  set β := m.α * (y'.y0 - z0) with hβ
  have kz : m.α * (z0 + σ i * m.u0) = σ i * k0 := by rw [hz0, hk0]; ring
  have t := K_tangent hm (σ i * k0) (m.α * (y'.y0 + σ i * m.u0))
  rw [show m.α * (y'.y0 + σ i * m.u0) - σ i * k0 = β by rw [← kz, hβ]; ring, p1, p2] at t
  obtain ⟨I, Id⟩ : ∃ I : S → ℝ, ∀ s, I s = exp (-(m.α * m.μ * x0 * Φ m s m.n (y s))) * C m s m.n (y s)
    * (φ0 - Φ m s m.n (y s) - ψ m k0) := ⟨_, fun _ => rfl⟩
  have Ic : Continuous I := by
    rw [funext Id]
    have h' : Continuous fun s => exp (-(m.α * m.μ * x0 * Φ m s m.n (y s))) := by fun_prop
    exact (h'.mul cC).mul (by fun_prop)
  have I0 : ∫ s, I s ∂(m.P : Measure S) = 0 := by simp only [Id]; exact H.investors
  obtain ⟨c, cd⟩ : ∃ c : ℝ, c = exp (-m.α * m.wI i) * exp (m.α * m.μ * x0 * φ0) * K m k0 * (-(β * σ i)) :=
    ⟨_, rfl⟩
  have key : ∀ s, A z0 s + c * I s ≤ A y'.y0 s := by
    intro s
    set g := φ0 - Φ m s m.n (y s) with hg
    have ez : exp (-m.α * z0 * (σ i * g)) =
        exp (m.α * m.μ * x0 * φ0) * exp (-(m.α * m.μ * x0 * Φ m s m.n (y s))) := by
      rw [← exp_add]; congr 1; rw [hz0, hg]
      linear_combination (m.α * m.μ * x0 * (φ0 - Φ m s m.n (y s))) * hs
    have ey : exp (-m.α * y'.y0 * (σ i * g)) = exp (-m.α * z0 * (σ i * g)) * exp (-(β * (σ i * g))) := by
      rw [← exp_add]; congr 1; rw [hβ]; ring
    have t' : K m k0 * (1 + β * σ i * (ψ m k0 - g)) ≤
        exp (-(β * (σ i * g))) * K m (m.α * (y'.y0 + σ i * m.u0)) := by
      have h1 : K m k0 * exp (β * (σ i * ψ m k0)) ≤ K m (m.α * (y'.y0 + σ i * m.u0)) := by
        have := mul_le_mul_of_nonneg_right t (exp_pos (β * (σ i * ψ m k0))).le
        have e : exp (-(β * (σ i * ψ m k0))) * exp (β * (σ i * ψ m k0)) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        calc K m k0 * exp (β * (σ i * ψ m k0)) ≤ exp (-(β * (σ i * ψ m k0))) *
              K m (m.α * (y'.y0 + σ i * m.u0)) * exp (β * (σ i * ψ m k0)) := this
          _ = (exp (-(β * (σ i * ψ m k0))) * exp (β * (σ i * ψ m k0))) *
              K m (m.α * (y'.y0 + σ i * m.u0)) := by ring
          _ = K m (m.α * (y'.y0 + σ i * m.u0)) := by rw [e, one_mul]
      have h2 := add_one_le_exp (β * σ i * (ψ m k0 - g))
      have h3 : exp (β * σ i * (ψ m k0 - g)) = exp (-(β * (σ i * g))) * exp (β * (σ i * ψ m k0)) := by
        rw [← exp_add]; congr 1; ring
      calc K m k0 * (1 + β * σ i * (ψ m k0 - g))
          ≤ K m k0 * exp (β * σ i * (ψ m k0 - g)) :=
            mul_le_mul_of_nonneg_left (by linarith) (K_pos hm _).le
        _ = exp (-(β * (σ i * g))) * (K m k0 * exp (β * (σ i * ψ m k0))) := by rw [h3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    have w0 : 0 ≤ exp (-m.α * m.wI i) * exp (-m.α * z0 * (σ i * g)) * C m s m.n (y s) :=
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (C_pos hm _ _ _).le
    have fin := mul_le_mul_of_nonneg_left t' w0
    rw [Ad, Ad, Id, ← hg, ey, kz, p2, cd]
    calc _ = exp (-m.α * m.wI i) * exp (-m.α * z0 * (σ i * g)) * C m s m.n (y s) *
          (K m k0 * (1 + β * σ i * (ψ m k0 - g))) := by rw [ez]; ring
      _ ≤ _ := fin
      _ = _ := by ring
  calc ∫ s, A z0 s ∂(m.P : Measure S) = ∫ s, (A z0 s + c * I s) ∂(m.P : Measure S) := by
        rw [integral_add (intg (Ac z0)) ((intg Ic).const_mul c), integral_const_mul, I0]; ring
    _ ≤ _ := integral_mono ((intg (Ac z0)).add ((intg Ic).const_mul c)) (intg (Ac _)) key

/-- the constraint of one period bounds the positions and what they can earn in expectation -/
lemma one_period (hm : m.Admissible) (φ0 : ℝ) (y : S → ℝ) (s : S) (x : Bool → Holding S D) {r : ℕ}
    {w : ℝ} {h : List D} (hr : h.length + (r + 1) = m.n + 1)
    (now : ∀ a b : D, (x true).y1 s h * ((symPrices m φ0 y).p1 true s h - (symPrices m φ0 y).p1 true s (h ++ [a]))
      + (x false).y1 s h * ((symPrices m φ0 y).p1 false s h - (symPrices m φ0 y).p1 false s (h ++ [b])) ≤ w) :
    ((x true).y1 s h - (x false).y1 s h) * (m.δb - dr m s (X m s r (y s))) ≤ w ∧
    (|(x true).y1 s h| + |(x false).y1 s h|) * (m.δb - dr m s (X m s r (y s))) ≤ w ∧
    ∀ d, w + ∑ i, (x i).y1 s h * ((symPrices m φ0 y).p1 i s (h ++ [d]) - (symPrices m φ0 y).p1 i s h) =
      (w + ((x true).y1 s h - (x false).y1 s h) * dr m s (X m s r (y s)))
        + ((x true).y1 s h + (x false).y1 s h) * m.v d := by
  obtain ⟨dt, hdt⟩ := hm.v_top
  obtain ⟨db, hdb⟩ := hm.v_bot
  have st := fun i d => price_step (m := m) φ0 y i s hr d
  set e := dr m s (X m s r (y s)) with he
  have e0 : 0 ≤ e := dr_nonneg _ _
  have e1 : e < m.δb := dr_lt hm _ _
  have now' : ∀ a b : D, (x true).y1 s h * (-(m.v a) - e) + (x false).y1 s h * (-(m.v b) + e) ≤ w := by
    intro a b
    have h1 := st true a
    have h2 := st false b
    simp only [σ, if_true, Bool.false_eq_true, if_false] at h1 h2
    have := now a b
    rw [show (symPrices m φ0 y).p1 true s h - (symPrices m φ0 y).p1 true s (h ++ [a]) = -(m.v a) - e by linarith,
      show (symPrices m φ0 y).p1 false s h - (symPrices m φ0 y).p1 false s (h ++ [b]) = -(m.v b) + e by linarith]
      at this
    exact this
  have n1 := now' db dt; have n2 := now' dt dt; have n3 := now' db db; have n4 := now' dt db
  rw [hdb, hdt] at n1; rw [hdt] at n2; rw [hdb] at n3; rw [hdt, hdb] at n4
  refine ⟨by linarith, ?_, fun d => ?_⟩
  · rcases abs_cases ((x true).y1 s h) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases abs_cases ((x false).y1 s h) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a1, b1]
    · nlinarith [mul_nonneg b2 e0]
    · linarith
    · nlinarith [mul_nonneg b2 e0, mul_nonneg (neg_nonneg.mpr a2.le) e0]
    · nlinarith [mul_nonneg (neg_nonneg.mpr a2.le) e0]
  · simp only [st, Fintype.sum_bool, σ, if_true, Bool.false_eq_true, if_false]; ring

/-- a unit of wealth with `r` trading periods left earns at most `R` in expectation, stated for the
expected shortfall below a linear function -/
lemma arb_later (hm : m.Admissible) (φ0 : ℝ) (y : S → ℝ) (s : S) (x : Bool → Holding S D)
    {b : ℝ} (hb0 : 0 ≤ b) (a : ℝ) (r : ℕ) :
    ∀ (w : ℝ) (h : List D), h.length + r = m.n + 1 →
    (∀ l, l.length < r → ∀ a b : D,
      (x true).y1 s (h ++ l) * ((symPrices m φ0 y).p1 true s (h ++ l) - (symPrices m φ0 y).p1 true s (h ++ l ++ [a]))
      + (x false).y1 s (h ++ l) * ((symPrices m φ0 y).p1 false s (h ++ l)
        - (symPrices m φ0 y).p1 false s (h ++ l ++ [b])) ≤ arbW (symPrices m φ0 y) x s w h l) →
    ENNReal.ofReal (a - b * (w * R m s r (y s))) ≤
      En m r (fun l => ENNReal.ofReal (a - b * arbW (symPrices m φ0 y) x s w h l)) := by
  induction r with
  | zero => intro w h _ _; simp [En, arbW, R]
  | succ r ih =>
    intro w h hr hf
    have hr' : ∀ d, (h ++ [d]).length + r = m.n + 1 := fun d => by simp; omega
    have now := hf [] (by simp)
    simp only [List.append_nil, arbW] at now
    obtain ⟨c1, -, next⟩ := one_period hm φ0 y s x hr now
    set e := dr m s (X m s r (y s)) with he
    set c := (x true).y1 s h - (x false).y1 s h with hc
    set c' := (x true).y1 s h + (x false).y1 s h with hc'
    have Rp := R_pos hm s r (y s)
    have fp := fac_pos hm s (X m s r (y s))
    have hb := hm.δb_pos
    have gain : (w + c * e) * R m s r (y s) ≤ w * R m s (r + 1) (y s) := by
      have : R m s (r + 1) (y s) = R m s r (y s) * (1 - e / m.δb)⁻¹ := by
        rw [R, Finset.prod_range_succ, ← R]
      rw [this, show w * (R m s r (y s) * (1 - e / m.δb)⁻¹) = (w * (1 - e / m.δb)⁻¹) * R m s r (y s) by ring]
      refine mul_le_mul_of_nonneg_right ?_ Rp.le
      rw [← div_eq_mul_inv, le_div_iff₀ fp]
      have k := mul_le_mul_of_nonneg_right c1 (div_nonneg (dr_nonneg (m := m) s (X m s r (y s))) hb.le)
      have e' : c * (m.δb - e) * (e / m.δb) = c * e * (1 - e / m.δb) := by field_simp
      rw [← he, e'] at k
      linarith
    have ex : ∀ d, a - b * (((w + c * e) + c' * m.v d) * R m s r (y s)) =
        (a - b * ((w + c * e) * R m s r (y s))) + (-(b * c' * R m s r (y s))) * m.v d := fun d => by ring
    calc ENNReal.ofReal (a - b * (w * R m s (r + 1) (y s)))
        ≤ ENNReal.ofReal (a - b * ((w + c * e) * R m s r (y s))) :=
          ENNReal.ofReal_le_ofReal (by have := mul_le_mul_of_nonneg_left gain hb0; linarith)
      _ = ENNReal.ofReal (∫ d, (a - b * ((w + c * e) * R m s r (y s)))
            + (-(b * c' * R m s r (y s))) * m.v d ∂(m.pr : Measure D)) := by rw [mean_affine hm]
      _ ≤ ∫⁻ d, ENNReal.ofReal ((a - b * ((w + c * e) * R m s r (y s)))
            + (-(b * c' * R m s r (y s))) * m.v d) ∂(m.pr : Measure D) :=
          ofReal_int_le (continuous_const.add (continuous_const.mul hm.v_cont))
      _ ≤ _ := by
          refine lintegral_mono fun d => ?_
          have := ih (w + ∑ i, (x i).y1 s h * ((symPrices m φ0 y).p1 i s (h ++ [d])
            - (symPrices m φ0 y).p1 i s h)) (h ++ [d]) (hr' d) (fun l hl => by
              have := hf (d :: l) (by simp; omega)
              rw [show h ++ [d] ++ l = h ++ (d :: l) by simp]
              exact this)
          rw [next d, ex d] at this
          simp only [arbW, next d]
          exact this

/-- wealth of a feasible plan is bounded -/
lemma arb_bound (hm : m.Admissible) (φ0 : ℝ) (y : S → ℝ) (s : S) (x : Bool → Holding S D) (r : ℕ) :
    ∀ (w : ℝ) (h : List D), h.length + r = m.n + 1 →
    (∀ l, l.length < r → ∀ a b : D,
      (x true).y1 s (h ++ l) * ((symPrices m φ0 y).p1 true s (h ++ l) - (symPrices m φ0 y).p1 true s (h ++ l ++ [a]))
      + (x false).y1 s (h ++ l) * ((symPrices m φ0 y).p1 false s (h ++ l)
        - (symPrices m φ0 y).p1 false s (h ++ l ++ [b])) ≤ arbW (symPrices m φ0 y) x s w h l) →
    ∀ l, l.length = r → arbW (symPrices m φ0 y) x s w h l ≤ w * (2 ^ r * R m s r (y s)) := by
  induction r with
  | zero =>
    intro w h _ _ l hl
    rw [List.length_eq_zero_iff.mp hl]; simp [arbW, R]
  | succ r ih =>
    intro w h hr hf l hl
    obtain ⟨d, l, rfl⟩ : ∃ d l', l = d :: l' := by
      cases l with
      | nil => simp at hl
      | cons d l => exact ⟨d, l, rfl⟩
    have now := hf [] (by simp)
    simp only [List.append_nil, arbW] at now
    obtain ⟨-, c2, next⟩ := one_period hm φ0 y s x hr now
    set e := dr m s (X m s r (y s)) with he
    have hb := hm.δb_pos
    have e0 : 0 ≤ e := dr_nonneg _ _
    have e1 : e < m.δb := dr_lt hm _ _
    have fp := fac_pos hm s (X m s r (y s))
    have Rp := R_pos hm s r (y s)
    have step : w + ∑ i, (x i).y1 s h * ((symPrices m φ0 y).p1 i s (h ++ [d]) - (symPrices m φ0 y).p1 i s h)
        ≤ w * (2 * (1 - e / m.δb)⁻¹) := by
      rw [next d]
      set p := (x true).y1 s h
      set q := (x false).y1 s h
      have v1 := hm.v_le d; have v2 := hm.v_ge d
      have g1 : p * (m.v d + e) ≤ |p| * (m.δb + e) := by
        calc p * (m.v d + e) ≤ |p * (m.v d + e)| := le_abs_self _
          _ = |p| * |m.v d + e| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      have g2 : q * (m.v d - e) ≤ |q| * (m.δb + e) := by
        calc q * (m.v d - e) ≤ |q * (m.v d - e)| := le_abs_self _
          _ = |q| * |m.v d - e| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      have g3 : (|p| + |q|) ≤ w / (m.δb - e) := by rwa [le_div_iff₀ (by linarith)]
      have g4 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ m.δb + e by linarith)
      have g5 : w * (2 * (1 - e / m.δb)⁻¹) = w + w / (m.δb - e) * (m.δb + e) := by
        have h1 : m.δb - e ≠ 0 := by linarith
        have h2 : 1 - e / m.δb = (m.δb - e) / m.δb := by field_simp
        rw [h2, inv_div]; field_simp; ring
      rw [g5]; linarith
    have := ih _ (h ++ [d]) (by simp; omega) (fun l hl => by
      have := hf (d :: l) (by simp; omega)
      rw [show h ++ [d] ++ l = h ++ (d :: l) by simp]
      exact this) l (by simpa using hl)
    rw [arbW]
    refine this.trans ?_
    have R1 : R m s (r + 1) (y s) = R m s r (y s) * (1 - e / m.δb)⁻¹ := by
      rw [R, Finset.prod_range_succ, ← R]
    calc _ ≤ w * (2 * (1 - e / m.δb)⁻¹) * (2 ^ r * R m s r (y s)) :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = _ := by rw [R1, pow_succ]; ring

/-- wealth along the equilibrium plan does not depend on the news -/
lemma arb_path (hm : m.Admissible) (φ0 x0 : ℝ) (y : S → ℝ) (s : S) (l : List D) :
    ∀ (h : List D) (r : ℕ), h.length + r = m.n + 1 → l.length ≤ r →
    arbW (symPrices m φ0 y) (symHold m 1 x0 y) s (2 * m.δb * X m s r (y s)) h l =
      2 * m.δb * X m s (r - l.length) (y s) := by
  induction l with
  | nil => intro h r _ _; simp [arbW]
  | cons d l ih =>
    intro h r hr hl
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hl; omega⟩
    have hj : m.n - h.length = r := by omega
    have e : 2 * m.δb * X m s (r + 1) (y s) + ∑ i, (symHold m 1 x0 y i).y1 s h *
        ((symPrices m φ0 y).p1 i s (h ++ [d]) - (symPrices m φ0 y).p1 i s h) =
        2 * m.δb * X m s r (y s) := by
      have := (ps_eq hm s (X m s r (y s))).2
      have hb := hm.δb_pos.ne'
      simp only [price_step φ0 y _ s hr, Fintype.sum_bool, σ, if_true, Bool.false_eq_true, if_false,
        symHold, hj, X]
      field_simp
      linear_combination 2 * this
    rw [arbW, e, ih (h ++ [d]) r (by simp; omega) (by simpa using hl)]
    simp

lemma arb_allowed (hm : m.Admissible) {x0 φ0 : ℝ} {y : S → ℝ} (H : Reduced m x0 φ0 y) :
    Allowed m (symPrices m φ0 y) (symHold m 1 x0 y) ∧ ∀ s d l, l.length = m.n →
      arbWealth m (symPrices m φ0 y) (symHold m 1 x0 y) s d l = 2 * m.δb * y s := by
  have hb := hm.δb_pos
  have vlo := hm.v_ge
  set q := symPrices m φ0 y with hq
  have p01 : ∀ i s d, q.p1 i s [d] - q.p0 i = m.v d + σ i * (φ0 - Φ m s m.n (y s)) := prem0 φ0 y
  have p01' : ∀ i s d, q.p0 i - q.p1 i s [d] = -(m.v d + σ i * (φ0 - Φ m s m.n (y s))) := by
    intro i s d; rw [← p01]; ring
  have path : ∀ s d l, l.length ≤ m.n →
      arbWealth m q (symHold m 1 x0 y) s d l = 2 * m.δb * X m s (m.n - l.length) (y s) := by
    intro s d l hl
    have e : m.w0 + ∑ i, (symHold m 1 x0 y i).y0 * (q.p1 i s [d] - q.p0 i) =
        2 * m.δb * X m s m.n (y s) := by
      rw [← H.wealth s]
      simp only [p01, Fintype.sum_bool, σ, if_true, Bool.false_eq_true, if_false, symHold]; ring
    rw [arbWealth, e]
    exact arb_path hm φ0 x0 y s l [d] m.n (by simp; omega) hl
  have last : ∀ s d l, l.length = m.n → arbWealth m q (symHold m 1 x0 y) s d l = 2 * m.δb * y s := by
    intro s d l hl; rw [path s d l hl.le, hl, Nat.sub_self]; rfl
  have wp : ∀ s, 0 < 2 * m.δb * y s := fun s => mul_pos (mul_pos two_pos hb) (H.y_pos s)
  refine ⟨⟨⟨?_, ?_⟩, fun s d l hl => ?_⟩, last⟩
  · rintro ⟨s, d⟩ ⟨s', d'⟩
    have key : ∀ s, ∀ t, -m.δb ≤ t → t ≤ m.δb → 2 * x0 * (t - (φ0 - Φ m s m.n (y s))) ≤ m.w0 := by
      intro s t t1 t2
      obtain ⟨a, b⟩ := H.constr0 s
      rcases le_total 0 x0 with h | h
      · have := mul_le_mul_of_nonneg_left t2 h; linarith
      · have := mul_le_mul_of_nonneg_left t1 (neg_nonneg.mpr h); linarith
    have k1 := key s (-m.v d) (by linarith [hm.v_le d]) (by linarith [vlo d])
    have k2 := key s' (m.v d') (vlo d') (hm.v_le d')
    simp only [p01', symHold, σ, if_true, Bool.false_eq_true, if_false]
    linarith
  · intro s d l hl a b
    rw [path s d l hl.le]
    obtain ⟨r, hr⟩ : ∃ r, m.n - l.length = r + 1 := ⟨m.n - l.length - 1, by omega⟩
    have hr' : (d :: l).length + (r + 1) = m.n + 1 := by simp; omega
    have hj : m.n - (d :: l).length = r := by simp; omega
    have eA := price_step φ0 y true s hr' a
    have eB := price_step φ0 y false s hr' b
    rw [← hq] at eA eB
    set x := X m s r (y s) with hx
    have eA' : q.p1 true s (d :: l) - q.p1 true s (d :: l ++ [a]) = -(m.v a + σ true * dr m s x) := by linarith
    have eB' : q.p1 false s (d :: l) - q.p1 false s (d :: l ++ [b]) = -(m.v b + σ false * dr m s x) := by linarith
    rw [eA', eB', hr]
    simp only [symHold, hj, X, σ, if_true, Bool.false_eq_true, if_false, ← hx]
    have x0' : 0 ≤ x := X_nonneg hm s r (H.y_pos s).le
    have ps0 : 0 ≤ ps m s x := le_min x0' (div_pos (hm.u1_pos s) hm.μ_pos).le
    have ps1 : ps m s x ≤ x := min_le_left _ _
    have d0 := dr_lt hm s x
    have k1 := mul_le_mul_of_nonneg_right ps1 (sub_nonneg.mpr d0.le)
    have k2 := mul_le_mul_of_nonneg_left (vlo a) ps0
    have k3 := mul_le_mul_of_nonneg_left (hm.v_le b) ps0
    have e : 2 * m.δb * (x * (1 - dr m s x / m.δb)) = 2 * (x * (m.δb - dr m s x)) := by field_simp
    rw [e]
    linarith
  · rw [last s d l hl]; exact hm.dom_pos (wp s)

/-- tangent of the concave utility -/
lemma U_tangent (hm : m.Admissible) {v w : ℝ} (hv : 0 < v) (hw : w ∈ m.dom) :
    m.U w ≤ m.U v + m.U' v * (w - v) := by
  have hv' : v ∈ m.dom := hm.dom_pos hv
  have hd := hm.U_deriv v hv
  rcases lt_trichotomy w v with h | h | h
  · have := hm.U_concave.le_slope_of_hasDerivAt hw hv' h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h]; simp
  · have := hm.U_concave.slope_le_of_hasDerivAt hv' hw h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

lemma w1_eq (φ0 : ℝ) (y : S → ℝ) (x : Bool → Holding S D) (s : S) (d : D) :
    m.w0 + ∑ i, (x i).y0 * ((symPrices m φ0 y).p1 i s [d] - (symPrices m φ0 y).p0 i) =
      (m.w0 + ((x true).y0 - (x false).y0) * (φ0 - Φ m s m.n (y s)))
        + ((x true).y0 + (x false).y0) * m.v d := by
  simp only [prem0, Fintype.sum_bool, σ, if_true, Bool.false_eq_true, if_false]; ring

lemma arb_bounded (hm : m.Admissible) {φ0 : ℝ} {y : S → ℝ} (hy : Continuous y)
    {x : Bool → Holding S D} (hx : Allowed m (symPrices m φ0 y) x) :
    ∃ B, UtilityLe m (symPrices m φ0 y) x B := by
  have cy : Continuous fun e : S × D => (e.1, y e.1) := continuous_fst.prodMk (hy.comp continuous_fst)
  have cR := (R_cont hm m.n).comp cy
  have cΦ := (Φ_cont hm m.n).comp cy
  have cv : Continuous fun e : S × D => m.v e.2 := hm.v_cont.comp continuous_snd
  simp only [Function.comp_def] at cR cΦ
  have cf : Continuous fun e : S × D => ((m.w0 + ((x true).y0 - (x false).y0) * (φ0 - Φ m e.1 m.n (y e.1)))
      + ((x true).y0 + (x false).y0) * m.v e.2) * (2 ^ m.n * R m e.1 m.n (y e.1)) := by fun_prop
  obtain ⟨b, hb⟩ := (isCompact_range cf).bddAbove
  refine ⟨m.U 1 + m.U' 1 * (b - 1), fun s d l hl => ?_⟩
  refine (U_tangent hm one_pos (hx.finite s d l hl)).trans ?_
  have h1 := arb_bound hm φ0 y s x m.n (m.w0 + ∑ i, (x i).y0 *
    ((symPrices m φ0 y).p1 i s [d] - (symPrices m φ0 y).p0 i)) [d] (by simp; omega)
    (fun l hl a b => hx.feasible.later s d l hl a b) l hl
  have h2 := hb ⟨(s, d), rfl⟩
  rw [w1_eq] at h1
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hm.U'_nonneg 1 one_pos)
  rw [← w1_eq] at h3
  have h4 : m.U' 1 * arbWealth m (symPrices m φ0 y) x s d l ≤ m.U' 1 * b := h3
  linarith

lemma En_congr (k : ℕ) : ∀ {g g' : List D → ENNReal}, (∀ l, l.length = k → g l = g' l) → En m k g = En m k g' := by
  induction k with
  | zero => intro g g' h; exact h [] rfl
  | succ k ih => intro g g' h; exact lintegral_congr fun d => ih fun l hl => h (d :: l) (by simp [hl])

lemma En_mono (k : ℕ) : ∀ {g g' : List D → ENNReal}, (∀ l, l.length = k → g l ≤ g' l) → En m k g ≤ En m k g' := by
  induction k with
  | zero => intro g g' h; exact h [] rfl
  | succ k ih => intro g g' h; exact lintegral_mono fun d => ih fun l hl => h (d :: l) (by simp [hl])

lemma En_const (k : ℕ) (c : ENNReal) : En m k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [En, ih, lintegral_const, measure_univ, mul_one]

lemma arb_opt (hm : m.Admissible) {x0 φ0 : ℝ} {y : S → ℝ} (H : Reduced m x0 φ0 y)
    {x' : Bool → Holding S D} (hx' : Allowed m (symPrices m φ0 y) x') {B : ℝ}
    (hB : UtilityLe m (symPrices m φ0 y) (symHold m 1 x0 y) B) :
    shortfall m (symPrices m φ0 y) (symHold m 1 x0 y) B ≤ shortfall m (symPrices m φ0 y) x' B := by
  obtain ⟨dt, hdt⟩ := hm.v_top
  obtain ⟨db, hdb⟩ := hm.v_bot
  have hb := hm.δb_pos
  obtain ⟨-, last⟩ := arb_allowed hm H
  have wp : ∀ s, 0 < 2 * m.δb * y s := fun s => mul_pos (mul_pos two_pos hb) (H.y_pos s)
  have cy : Continuous fun s => (s, y s) := continuous_id.prodMk H.y_cont
  have cR := (R_cont hm m.n).comp cy
  have cΦ := (Φ_cont hm m.n).comp cy
  simp only [Function.comp_def] at cR cΦ
  have cv : Continuous fun s => 2 * m.δb * y s := continuous_const.mul H.y_cont
  have cU' : Continuous fun s => m.U' (2 * m.δb * y s) := hm.U'_cont.comp_continuous cv wp
  have cU : Continuous fun s => m.U (2 * m.δb * y s) := by
    have : ContinuousOn m.U (Ioi 0) := fun w hw => (hm.U_deriv w hw).continuousAt.continuousWithinAt
    exact this.comp_continuous cv wp
  set Z := (x' true).y0 - (x' false).y0 with hZ
  have cZ : ∀ s, 2 * (Z / 2) * (m.δb - φ0 + Φ m s m.n (y s)) ≤ m.w0 ∧
      -(2 * (Z / 2)) * (m.δb + φ0 - Φ m s m.n (y s)) ≤ m.w0 := by
    intro s
    have G := hx'.feasible.period0
    have p01' : ∀ i s d, (symPrices m φ0 y).p0 i - (symPrices m φ0 y).p1 i s [d] =
        -(m.v d + σ i * (φ0 - Φ m s m.n (y s))) := by
      intro i s d; rw [← prem0]; ring
    constructor
    · refine le_trans (le_of_eq ?_) (G (s, db) (s, dt))
      simp only [p01', hdt, hdb, σ, if_true, Bool.false_eq_true, if_false, hZ]; ring
    · refine le_trans (le_of_eq ?_) (G (s, dt) (s, db))
      simp only [p01', hdt, hdb, σ, if_true, Bool.false_eq_true, if_false, hZ]; ring
  have wR : ∀ s, (m.w0 + 2 * x0 * (φ0 - Φ m s m.n (y s))) * R m s m.n (y s) = 2 * m.δb * y s := by
    intro s; rw [H.wealth s, mul_assoc, X_R hm]
  have opt := H.arb (Z / 2) cZ
  simp only [wR] at opt
  -- expected shortfall of the other plan, given `s`
  obtain ⟨L, Ld⟩ : ∃ L : S → ℝ, ∀ s, L s = (B - m.U (2 * m.δb * y s) + m.U' (2 * m.δb * y s) * (2 * m.δb * y s))
      - m.U' (2 * m.δb * y s) * ((m.w0 + Z * (φ0 - Φ m s m.n (y s))) * R m s m.n (y s)) := ⟨_, fun _ => rfl⟩
  have Lc : Continuous L := by rw [funext Ld]; fun_prop
  have per : ∀ s, ENNReal.ofReal (L s) ≤ ∫⁻ d, En m m.n (fun l =>
      ENNReal.ofReal (B - m.U (arbWealth m (symPrices m φ0 y) x' s d l))) ∂(m.pr : Measure D) := by
    intro s
    set v := 2 * m.δb * y s with hv
    have U0 := hm.U'_nonneg v (wp s)
    set a := B - m.U v + m.U' v * v with ha
    set Y := (x' true).y0 + (x' false).y0 with hY
    have ex : ∀ d, a - m.U' v * (((m.w0 + Z * (φ0 - Φ m s m.n (y s))) + Y * m.v d) * R m s m.n (y s)) =
        L s + (-(m.U' v * Y * R m s m.n (y s))) * m.v d := fun d => by rw [Ld, ← hv]; ring
    calc ENNReal.ofReal (L s)
        = ENNReal.ofReal (∫ d, L s + (-(m.U' v * Y * R m s m.n (y s))) * m.v d ∂(m.pr : Measure D)) := by
          rw [mean_affine hm]
      _ ≤ ∫⁻ d, ENNReal.ofReal (L s + (-(m.U' v * Y * R m s m.n (y s))) * m.v d) ∂(m.pr : Measure D) :=
          ofReal_int_le (continuous_const.add (continuous_const.mul hm.v_cont))
      _ ≤ _ := by
          refine lintegral_mono fun d => ?_
          have h1 := arb_later hm φ0 y s x' U0 a m.n (m.w0 + ∑ i, (x' i).y0 *
            ((symPrices m φ0 y).p1 i s [d] - (symPrices m φ0 y).p0 i)) [d] (by simp; omega)
            (fun l hl a b => hx'.feasible.later s d l hl a b)
          rw [w1_eq φ0 y x' s d, ← hZ, ← hY, ex d] at h1
          refine h1.trans (En_mono _ fun l hl => ENNReal.ofReal_le_ofReal ?_)
          have h2 := U_tangent hm (wp s) (hx'.finite s d l hl)
          rw [arbWealth, w1_eq φ0 y x' s d, ← hZ, ← hY, ← hv] at h2
          rw [arbWealth, w1_eq φ0 y x' s d, ← hZ, ← hY, ha]
          linarith
  -- the equilibrium plan
  have own : shortfall m (symPrices m φ0 y) (symHold m 1 x0 y) B =
      ENNReal.ofReal (∫ s, (B - m.U (2 * m.δb * y s)) ∂(m.P : Measure S)) := by
    have h : ∫⁻ s, ENNReal.ofReal (B - m.U (2 * m.δb * y s)) ∂(m.P : Measure S) =
        ENNReal.ofReal (∫ s, (B - m.U (2 * m.δb * y s)) ∂(m.P : Measure S)) :=
      ofReal_int_eq (continuous_const.sub cU) fun s => by
        have h1 := hB s dt (List.replicate m.n dt) (by simp)
        rw [last s dt _ (by simp)] at h1
        exact sub_nonneg.mpr h1
    rw [← h]
    refine lintegral_congr fun s => ?_
    have : ∀ d, En m m.n (fun l => ENNReal.ofReal (B - m.U (arbWealth m (symPrices m φ0 y)
        (symHold m 1 x0 y) s d l))) = ENNReal.ofReal (B - m.U (2 * m.δb * y s)) := fun d =>
      (En_congr m.n fun l hl => by rw [last s d l hl]).trans (En_const m.n _)
    simp only [this, lintegral_const, measure_univ, mul_one]
  rw [own]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((ofReal_int_le Lc).trans (lintegral_mono per))
  have e : ∀ s, L s = (B - m.U (2 * m.δb * y s)) + (-(2 * (Z / 2 - x0))) * (m.U' (2 * m.δb * y s)
      * R m s m.n (y s) * (φ0 - Φ m s m.n (y s))) := by
    intro s
    rw [Ld]
    linear_combination (-(m.U' (2 * m.δb * y s))) * wR s
  have i1 : Integrable (fun s => B - m.U (2 * m.δb * y s)) (m.P : Measure S) := intg (continuous_const.sub cU)
  have i2 : Integrable (fun s => (-(2 * (Z / 2 - x0))) * (m.U' (2 * m.δb * y s)
      * R m s m.n (y s) * (φ0 - Φ m s m.n (y s)))) (m.P : Measure S) := intg (by fun_prop)
  simp only [e]
  rw [integral_add i1 i2, integral_const_mul]
  linarith

lemma measurable_all (hm : m.Admissible) (φ0 c x0 : ℝ) {y : S → ℝ} (hy : Continuous y) (i : Bool) :
    MeasurablePlan ((symPrices m φ0 y).p1 i) ∧ MeasurablePlan (symHold m c x0 y i).y1 := by
  have cy : Continuous fun s => (s, y s) := continuous_id.prodMk hy
  constructor
  · intro k
    have a : Measurable fun s => Φ m s (m.n + 1 - k) (y s) := by
      have h := (Φ_cont hm (m.n + 1 - k)).comp cy
      simp only [Function.comp_def] at h; exact h.measurable
    have b : Measurable fun f : Fin k → D => ∑ j, m.v (f j) :=
      Finset.measurable_fun_sum _ fun j _ => hm.v_cont.measurable.comp (measurable_pi_apply j)
    simp only [symPrices, List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact (measurable_const.add (b.comp measurable_snd)).sub (measurable_const.mul (a.comp measurable_fst))
  · intro k
    have a : Measurable fun s => ps m s (X m s (m.n - k) (y s)) := by
      have h := (X_cont hm (m.n - k)).comp cy
      simp only [Function.comp_def] at h
      exact (h.min (hm.u1_cont.div_const _)).measurable
    simp only [symHold, List.length_ofFn]
    exact measurable_const.mul (measurable_const.mul (a.comp measurable_fst))

/-- **Gromb and Vayanos (2002), uncertainty case.** For every horizon `T = n + 1`, every symmetric law of
the news with bounded support, every law of the supply shock with bounded positive support, every risk
aversion, measure and wealth of the arbitrageurs, and every increasing concave `C¹` utility, a competitive
equilibrium (Definition 1) exists, and it can be taken symmetric. -/
theorem exists_symmetric_equilibrium (m : Market S D) (hm : m.Admissible) :
    ∃ q y x, IsCompetitiveEquilibrium m q y x ∧ IsSymmetric m q x := by
  obtain ⟨x0, φ0, y, H⟩ := reduced_exists hm
  refine ⟨symPrices m φ0 y, symHold m (-m.μ) x0 y, symHold m 1 x0 y, ?_, ?_⟩
  swap
  · constructor <;> intros <;> simp only [symPrices, symHold, σ, if_true, Bool.false_eq_true, if_false] <;> ring
  exact
    { payoff := fun i s h hh => by simp [symPrices, hh, Φ]
      measurable := fun i => ⟨(measurable_all hm φ0 1 x0 H.y_cont i).1,
        (measurable_all hm φ0 (-m.μ) x0 H.y_cont i).2, (measurable_all hm φ0 1 x0 H.y_cont i).2⟩
      investors := investor_opt hm H
      allowed := (arb_allowed hm H).1
      bounded := fun x' hx' => arb_bounded hm H.y_cont hx'
      arbitrageurs := fun x' hx' B _ hB => arb_opt hm H hx' hB
      clear0 := fun i => by simp only [symHold]; ring
      clear1 := fun i s h _ _ => by simp only [symHold]; ring }

/-- A competitive equilibrium (Definition 1) exists. -/
theorem exists_competitive_equilibrium (m : Market S D) (hm : m.Admissible) :
    ∃ q y x, IsCompetitiveEquilibrium m q y x := by
  obtain ⟨q, y, x, h, -⟩ := exists_symmetric_equilibrium m hm
  exact ⟨q, y, x, h⟩

/-! ## Laws on the real line, and an example -/

/-- reflection of a set of numbers that is symmetric around zero -/
def refl (J : Set ℝ) (hJ : ∀ x ∈ J, -x ∈ J) : J ≃ₜ J where
  toFun x := ⟨-x, hJ x x.2⟩
  invFun x := ⟨-x, hJ x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The model as printed.** `J` is the support of the news: any compact set of numbers that is symmetric
around zero, with largest element `δ > 0`, and `ν` is any law on it that is symmetric around zero. `A` is
the support of the supply shock `u_1`: any compact set of positive numbers, and `P` is any law on it. No
density and no finiteness is assumed. (`A = [a, b]`, `J = [-δ, δ]` and finite sets are special cases.) -/
theorem exists_equilibrium_on_supports {A J : Set ℝ} (hA : IsCompact A) (hA0 : ∀ u ∈ A, 0 < u)
    (hJ : IsCompact J) (hJs : ∀ x ∈ J, -x ∈ J) {δ : ℝ} (hδ : 0 < δ) (hδJ : δ ∈ J) (hJδ : ∀ x ∈ J, x ≤ δ)
    (P : ProbabilityMeasure A) (ν : ProbabilityMeasure J)
    (hν : MeasurePreserving (refl J hJs) (ν : Measure J) (ν : Measure J))
    {α μ w0 u0 : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hw : 0 < w0) (hu : 0 < u0) (δ0 : ℝ) (n : ℕ)
    (wI : Bool → ℝ) {dom : Set ℝ} {U U' : ℝ → ℝ} (h1 : Ioi 0 ⊆ dom) (h2 : dom ⊆ Ici 0)
    (h3 : ∀ w, 0 < w → HasDerivAt U (U' w) w) (h4 : ContinuousOn U' (Ioi 0)) (h5 : ∀ w, 0 < w → 0 ≤ U' w)
    (h6 : ConcaveOn ℝ dom U) :
    ∃ q y x, IsCompetitiveEquilibrium
      ({ α := α, μ := μ, w0 := w0, u0 := u0, δ0 := δ0, δb := δ, n := n, u1 := Subtype.val, P := P,
         v := Subtype.val, pr := ν, wI := wI, dom := dom, U := U, U' := U' } : Market A J) q y x := by
  haveI := isCompact_iff_compactSpace.mp hA
  haveI := isCompact_iff_compactSpace.mp hJ
  exact exists_competitive_equilibrium _
    { α_pos := hα
      μ_pos := hμ
      w0_pos := hw
      u0_pos := hu
      u1_pos := fun s => hA0 s s.2
      u1_cont := continuous_subtype_val
      v_cont := continuous_subtype_val
      symm := ⟨refl J hJs, hν, fun _ => rfl⟩
      δb_pos := hδ
      v_le := fun d => hJδ d d.2
      v_top := ⟨⟨δ, hδJ⟩, rfl⟩
      dom_pos := h1
      dom_nonneg := h2
      U_deriv := h3
      U'_cont := h4
      U'_nonneg := h5
      U_concave := h6 }

/-- an example with continuous laws: `u_1` uniform on `[1,2]`, news uniform on `[-1,1]`, logarithmic
utility, four periods -/
noncomputable def example_market : Market unitInterval unitInterval where
  α := 1
  μ := 1
  w0 := 1
  u0 := 1
  δ0 := 10
  δb := 1
  n := 3
  u1 s := 1 + s
  P := ⟨volume, inferInstance⟩
  v d := 2 * d - 1
  pr := ⟨volume, inferInstance⟩
  wI _ := 0
  dom := Ioi 0
  U := log
  U' w := w⁻¹

/-- the assumptions can be met by laws without atoms -/
lemma example_admissible : example_market.Admissible where
  α_pos := one_pos
  μ_pos := one_pos
  w0_pos := one_pos
  u0_pos := one_pos
  u1_pos s := by have := s.2.1; simp only [example_market]; linarith
  u1_cont := by simp only [example_market]; fun_prop
  v_cont := by simp only [example_market]; fun_prop
  symm := ⟨unitInterval.symmHomeomorph, unitInterval.measurePreserving_symm, fun d => by
    simp [example_market, unitInterval.symmHomeomorph]; ring⟩
  δb_pos := one_pos
  v_le d := by have := d.2.2; simp only [example_market]; linarith
  v_top := ⟨1, by simp only [example_market, Icc.coe_one]; norm_num⟩
  dom_pos := subset_rfl
  dom_nonneg := Ioi_subset_Ici_self
  U_deriv w hw := hasDerivAt_log hw.ne'
  U'_cont := continuousOn_inv₀.mono fun w hw => ne_of_gt hw
  U'_nonneg w hw := (inv_pos.mpr hw).le
  U_concave := strictConcaveOn_log_Ioi.concaveOn

end GrombVayanosLaws
#print axioms GrombVayanosLaws.exists_equilibrium_on_supports
#print axioms GrombVayanosLaws.exists_symmetric_equilibrium
#print axioms GrombVayanosLaws.exists_competitive_equilibrium
#print axioms GrombVayanosLaws.example_admissible
