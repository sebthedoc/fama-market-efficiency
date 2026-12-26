import Mathlib
/-!
Inostroza and Pavan, "Adversarial coordination and public information design",
Theoretical Economics 20 (2025), p. 788, footnote 29: does Theorem 2* (a pass/fail test
does as well as any policy with the perfect-coordination property) extend to private signals
that are not conditionally independent given the fundamental `θ`, when the policymaker has a
sufficient statistic of the agents' information?

Here: `θ` uniform on `[-1,2]`, a fair coin `y` independent of `θ`, seen by the policymaker and by
no agent; given `(θ,y)` the signals are i.i.d. with the density `p`. The regime survives iff
the mass of investors is larger than `1-θ` (the baseline of the paper).
-/
open MeasureTheory Set Real ProbabilityTheory
namespace IP
set_option linter.deprecated false

/-- Weight of the higher of the two normal laws given `(θ,y)`; `e = 0`: signals say nothing on `θ`. -/
noncomputable def q (e θ : ℝ) (y : Bool) : ℝ := (if y then 2/3 else 1/3) + e*θ
/-- The normal density with mean `m` and variance one. -/
noncomputable def g (m x : ℝ) : ℝ := gaussianPDFReal m 1 x
/-- Density of a private signal `x` given `(θ,y)`: a mixture of the normal densities with means
`10` and `-10`; smooth, strictly positive and bounded on `ℝ`. -/
noncomputable def p (e x θ : ℝ) (y : Bool) : ℝ := q e θ y * g 10 x + (1 - q e θ y) * g (-10) x
/-- Mass of investors at `(θ,y)` when the agents with signals in `I` invest. -/
noncomputable def A (e : ℝ) (I : Set ℝ) (θ : ℝ) (y : Bool) : ℝ := ∫ x in I, p e x θ y
/-- Payoff of investing: `1-c` if the regime survives, `-c` if not, `c = 51/100`. -/
noncomputable def u (θ a : ℝ) : ℝ := if 1 - θ < a then 49/100 else -(51/100)
/-- Expected payoff of investing for signal `x`, times the probability of the news, when the
message was sent with probability `w θ y` and the agents in `I` invest. -/
noncomputable def U (e : ℝ) (w : ℝ → Bool → ℝ) (I : Set ℝ) (x : ℝ) : ℝ :=
  ∑ y, 1/6 * ∫ θ in Icc (-1:ℝ) 2, u θ (A e I θ y) * p e x θ y * w θ y
/-- Rounds of deletion: who must invest when at least the agents of the round before do. -/
noncomputable def inv (e : ℝ) (w : ℝ → Bool → ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | n+1 => {x | 0 < U e w (inv e w n) x}
/-- The most aggressive rationalizable profile (MARP): the investors in it. -/
noncomputable def marp (e : ℝ) (w : ℝ → Bool → ℝ) : Set ℝ := ⋃ n, inv e w n

/-- A disclosure policy with messages in `S`; it may depend on `θ` and on `y`. -/
structure Policy (S : Type) [Fintype S] where
  msg : S → ℝ → Bool → ℝ
  nonneg : ∀ s θ y, 0 ≤ msg s θ y
  sum_one : ∀ θ y, ∑ s, msg s θ y = 1
  meas : ∀ s y, Measurable fun θ => msg s θ y

/-- Perfect coordination: after every message all agents invest or none does. -/
def PCP {S : Type} [Fintype S] (e : ℝ) (Γ : Policy S) : Prop :=
  ∀ s, marp e (Γ.msg s) = univ ∨ marp e (Γ.msg s) = ∅
/-- Probability of default at `θ`. -/
noncomputable def dflt {S : Type} [Fintype S] (e : ℝ) (Γ : Policy S) (θ : ℝ) : ℝ :=
  ∑ y, 1/2 * ∑ s, Γ.msg s θ y * if 1 - θ < A e (marp e (Γ.msg s)) θ y then 0 else 1

/-! ### Mass of investors -/
lemma g_eq (m x : ℝ) : g m x = (√(2*π))⁻¹ * exp (-(x-m)^2/2) := by
  simp [g, gaussianPDFReal]
lemma g_pos (m x : ℝ) : 0 < g m x := gaussianPDFReal_pos _ _ _ one_ne_zero
lemma g_int (m : ℝ) : Integrable (g m) := integrable_gaussianPDFReal _ _
/-- `P(I)` for the normal law with mean `m`. -/
noncomputable def S (m : ℝ) (I : Set ℝ) : ℝ := ∫ x in I, g m x
lemma S_nonneg (m I) : 0 ≤ S m I := integral_nonneg fun x => (g_pos m x).le
lemma S_univ (m) : S m univ = 1 := by
  simp only [S, Measure.restrict_univ]; exact integral_gaussianPDFReal_eq_one m one_ne_zero
lemma S_mono (m) {I I' : Set ℝ} (h : I ⊆ I') : S m I ≤ S m I' :=
  setIntegral_mono_set (g_int m).integrableOn (.of_forall fun x => (g_pos m x).le)
    (Filter.Eventually.of_forall fun _ hx => h hx)
lemma S_compl (m) {I : Set ℝ} (h : MeasurableSet I) : S m I + S m Iᶜ = 1 := by
  rw [← S_univ m]; simp only [S, Measure.restrict_univ]
  exact integral_add_compl h (g_int m)
lemma S_tail (m) {I : Set ℝ} (h : ∀ x ∈ I, 9 ≤ |x - m|) : S m I ≤ 1/81 := by
  have c := meas_ge_le_variance_div_sq (μ := gaussianReal m 1) (X := id) (memLp_id_gaussianReal 2)
    (c := 9) (by norm_num)
  rw [variance_id_gaussianReal] at c
  have e1 : ∫ x, id x ∂(gaussianReal m 1) = m := by simp
  rw [e1] at c
  have d := (measure_mono (μ := gaussianReal m 1) (show
    I ⊆ {x | 9 ≤ |id x - m|} from fun x hx => h x hx)).trans c
  rw [gaussianReal_apply_eq_integral m one_ne_zero I] at d
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 d
  unfold S g; refine this.trans (by norm_num)
lemma S_hi {I : Set ℝ} (h : Ici 1 ⊆ I) : 80/81 ≤ S 10 I := by
  have a := S_compl 10 (measurableSet_Ici (a := (1:ℝ)))
  have b := S_tail 10 (I := (Ici (1:ℝ))ᶜ) (fun x hx => by
    have : x < 1 := by simpa using hx
    rw [abs_of_neg (by linarith)]; linarith)
  linarith [S_mono 10 h]
lemma S_lo {I : Set ℝ} (h : Iic (-1) ⊆ I) : 80/81 ≤ S (-10) I := by
  have a := S_compl (-10) (measurableSet_Iic (a := (-1:ℝ)))
  have b := S_tail (-10) (I := (Iic (-1:ℝ))ᶜ) (fun x hx => by
    have : -1 < x := by simpa using hx
    rw [abs_of_pos (by linarith)]; linarith)
  linarith [S_mono (-10) h]

lemma p_int (e θ y) : Integrable (fun x => p e x θ y) :=
  ((g_int 10).const_mul _).add ((g_int (-10)).const_mul _)
lemma A_eq (e I θ y) : A e I θ y = q e θ y * S 10 I + (1 - q e θ y) * S (-10) I := by
  unfold A p S
  rw [integral_add ((g_int 10).const_mul _).integrableOn ((g_int (-10)).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul]
lemma A_empty (e θ y) : A e ∅ θ y = 0 := by simp [A]
/-- The density integrates to one. -/
lemma A_univ (e θ y) : A e univ θ y = 1 := by rw [A_eq, S_univ, S_univ]; ring
/-- The density is smooth in the signal. -/
theorem p_smooth (e θ y) : ContDiff ℝ ⊤ fun x => p e x θ y := by
  unfold p; simp only [g_eq]; fun_prop
/-- The density is smooth in the fundamental. -/
theorem p_smooth' (e x y) : ContDiff ℝ ⊤ fun θ => p e x θ y := by
  unfold p q; fun_prop
/-- The density is bounded. -/
lemma g_le (m x : ℝ) : g m x ≤ 1 := by
  rw [g_eq]
  have a : 1 ≤ √(2*π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have b : exp (-(x-m)^2/2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x-m)])
  exact mul_le_one₀ (inv_le_one_of_one_le₀ a) (exp_pos _).le b

/-- Monotone likelihood ratio of the two normal laws. -/
lemma g_mlr {x x' : ℝ} (h : x ≤ x') : g 10 x * g (-10) x' ≤ g 10 x' * g (-10) x := by
  simp only [g_eq]
  have : exp (-(x-10)^2/2) * exp (-(x'-(-10))^2/2) ≤
      exp (-(x'-10)^2/2) * exp (-(x-(-10))^2/2) := by
    rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have c : 0 ≤ (√(2*π))⁻¹ * (√(2*π))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this c]
lemma g_rat {x : ℝ} (h : 1 ≤ x) : 2 * g (-10) x ≤ g 10 x := by
  simp only [g_eq]
  have : 2 * exp (-(x-(-10))^2/2) ≤ exp (-(x-10)^2/2) := by
    have e1 : exp (-(x-10)^2/2) = exp (20*x) * exp (-(x-(-10))^2/2) := by
      rw [← exp_add]; congr 1; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (20*x)]) (exp_pos _).le
  have c : 0 ≤ (√(2*π))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this c]
lemma g_sym (x : ℝ) : g (-10) x = g 10 (-x) := by
  simp only [g_eq]; congr 2; ring
lemma g_rat' {x : ℝ} (h : x ≤ -1) : 2 * g 10 x ≤ g (-10) x := by
  have := g_rat (x := -x) (by linarith)
  rw [g_sym, neg_neg] at this; rwa [g_sym x]

/-! ### Piecewise affine integrals -/
noncomputable def G (a0 b0 a1 b1 a2 b2 a3 b3 θ : ℝ) : ℝ :=
  if θ ≤ 0 then a0 + b0*θ else if θ ≤ 7/10 then a1 + b1*θ else if θ ≤ 1 then a2 + b2*θ
  else a3 + b3*θ
lemma aff (a b l r : ℝ) (h : l ≤ r) : ∫ θ in Ioc l r, (a + b*θ) = a*(r-l) + b*(r^2-l^2)/2 := by
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_add (f := fun _ => a)
    (g := fun θ => b*θ) (by simp) ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id]
  simp; ring
lemma aff_on (a b l r : ℝ) : IntegrableOn (fun θ => a + b*θ) (Ioc l r) :=
  ((continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self
lemma G_int (a0 b0 a1 b1 a2 b2 a3 b3 : ℝ) :
    IntegrableOn (G a0 b0 a1 b1 a2 b2 a3 b3) (Icc (-1) 2) ∧
    ∫ θ in Icc (-1:ℝ) 2, G a0 b0 a1 b1 a2 b2 a3 b3 θ =
      a0 - b0/2 + 7/10*a1 + 49/200*b1 + 3/10*a2 + 51/200*b2 + a3 + 3/2*b3 := by
  set g := G a0 b0 a1 b1 a2 b2 a3 b3
  have e0 : EqOn g (fun θ => a0 + b0*θ) (Ioc (-1) 0) := fun θ h => by
    simp only [g, G, if_pos h.2]
  have e1 : EqOn g (fun θ => a1 + b1*θ) (Ioc 0 (7/10)) := fun θ h => by
    simp only [g, G, if_neg (not_le.2 h.1), if_pos h.2]
  have e2 : EqOn g (fun θ => a2 + b2*θ) (Ioc (7/10) 1) := fun θ h => by
    simp only [g, G, if_neg (not_le.2 h.1), if_pos h.2,
      if_neg (not_le.2 (lt_trans (by norm_num : (0:ℝ) < 7/10) h.1))]
  have e3 : EqOn g (fun θ => a3 + b3*θ) (Ioc 1 2) := fun θ h => by
    simp only [g, G, if_neg (not_le.2 h.1),
      if_neg (not_le.2 (lt_trans (by norm_num : (0:ℝ) < 1) h.1)),
      if_neg (not_le.2 (lt_trans (by norm_num : (7/10:ℝ) < 1) h.1))]
  have i0 := (integrableOn_congr_fun e0 measurableSet_Ioc).2 (aff_on a0 b0 _ _)
  have i1 := (integrableOn_congr_fun e1 measurableSet_Ioc).2 (aff_on a1 b1 _ _)
  have i2 := (integrableOn_congr_fun e2 measurableSet_Ioc).2 (aff_on a2 b2 _ _)
  have i3 := (integrableOn_congr_fun e3 measurableSet_Ioc).2 (aff_on a3 b3 _ _)
  have u1 : Ioc (-1:ℝ) 0 ∪ Ioc 0 (7/10) = Ioc (-1) (7/10) :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have u2 : Ioc (-1:ℝ) (7/10) ∪ Ioc (7/10) 1 = Ioc (-1) 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have u3 : Ioc (-1:ℝ) 1 ∪ Ioc 1 2 = Ioc (-1) 2 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have j1 := i0.union i1; rw [u1] at j1
  have j2 := j1.union i2; rw [u2] at j2
  have j3 := j2.union i3; rw [u3] at j3
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 j3, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← u3,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc j2 i3, ← u2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc j1 i2, ← u1,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i0 i1,
    setIntegral_congr_fun measurableSet_Ioc e0, setIntegral_congr_fun measurableSet_Ioc e1,
    setIntegral_congr_fun measurableSet_Ioc e2, setIntegral_congr_fun measurableSet_Ioc e3,
    aff _ _ _ _ (by norm_num), aff _ _ _ _ (by norm_num), aff _ _ _ _ (by norm_num),
    aff _ _ _ _ (by norm_num)]
  ring

/-! ### The two types of agents -/
/-- Conditional probability of the type (`true`: positive signal). -/
noncomputable def k (e : ℝ) (t : Bool) (θ : ℝ) (y : Bool) : ℝ :=
  if t then q e θ y else 1 - q e θ y
noncomputable def J (e : ℝ) (w : ℝ → Bool → ℝ) (I : Set ℝ) (t : Bool) : ℝ :=
  ∑ y, ∫ θ in Icc (-1:ℝ) 2, u θ (A e I θ y) * k e t θ y * w θ y
/-! ### The policy with three messages -/
/-- `0`: fail. `1`: pass, and `y` tells whether `θ > 1`. `2`: pass, and `y` tells the reverse. -/
noncomputable def pol (s : Fin 3) (θ : ℝ) (y : Bool) : ℝ :=
  if θ ≤ 0 then (if s = 0 then 1 else 0)
  else if s = (if (decide (1 < θ)) = y then 1 else 2) then 1 else 0
noncomputable def Γ₀ : Policy (Fin 3) where
  msg := pol
  nonneg s θ y := by unfold pol; split_ifs <;> norm_num
  sum_one θ y := by unfold pol; by_cases h : θ ≤ 0 <;> simp [h]
  meas s y := by
    unfold pol
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    have : (fun θ : ℝ => if s = (if (decide (1 < θ)) = y then (1 : Fin 3) else 2) then (1:ℝ)
        else 0) = fun θ => if 1 < θ then (if s = (if true = y then (1 : Fin 3) else 2) then 1
        else 0) else (if s = (if false = y then (1 : Fin 3) else 2) then 1 else 0) := by
      funext θ; by_cases h : 1 < θ <;> simp [h]
    rw [this]
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-! ### Bounds for the payoffs -/
section
variable {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/100)

noncomputable def F (e : ℝ) (w : ℝ → Bool → ℝ) (I : Set ℝ) (t y : Bool) (θ : ℝ) : ℝ :=
  u θ (A e I θ y) * k e t θ y * w θ y
lemma J_def (w I t) : J e w I t = (∫ θ in Icc (-1:ℝ) 2, F e w I t true θ) +
    ∫ θ in Icc (-1:ℝ) 2, F e w I t false θ := by simp [J, F]

lemma q_meas (y) : Measurable fun θ => q e θ y := by unfold q; fun_prop
include h0 h1 in
lemma k_bd (t y) {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 2) : 0 ≤ k e t θ y ∧ k e t θ y ≤ 1 := by
  have a1 : e*θ ≤ 2/100 := by nlinarith [hθ.1, hθ.2]
  have a2 : -(1/100) ≤ e*θ := by nlinarith [hθ.1, hθ.2]
  cases t <;> cases y <;> simp only [k, q] <;> norm_num <;> constructor <;> linarith
include h0 h1 in
lemma F_int {w : ℝ → Bool → ℝ} {I : Set ℝ} (t y) (hA : Measurable fun θ => A e I θ y)
    (hw : Measurable fun θ => w θ y) (hb : ∀ θ, 0 ≤ w θ y ∧ w θ y ≤ 1) :
    IntegrableOn (F e w I t y) (Icc (-1) 2) := by
  have hu : Measurable fun θ => u θ (A e I θ y) := by
    unfold u
    exact Measurable.ite (measurableSet_lt (by fun_prop) hA) measurable_const measurable_const
  have hk : Measurable fun θ => k e t θ y := by
    have := q_meas (e := e) y
    unfold k; cases t <;> simp <;> fun_prop
  have hm : Measurable (F e w I t y) := (hu.mul hk).mul hw
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun θ hθ => ?_)
  have hk := k_bd h0 h1 t y hθ
  have hu : |u θ (A e I θ y)| ≤ 1 := by unfold u; split_ifs <;> norm_num [abs_le]
  rw [Real.norm_eq_abs, F, abs_mul, abs_mul, abs_of_nonneg hk.1, abs_of_nonneg (hb θ).1]
  have := mul_le_one₀ hu hk.1 hk.2
  exact mul_le_one₀ this (hb θ).1 (hb θ).2

lemma A_meas (I y) : Measurable fun θ => A e I θ y := by
  have := q_meas (e := e) y
  simp only [A_eq]; fun_prop

/-- `w` is the probability of a message. -/
def Pr (w : ℝ → Bool → ℝ) : Prop :=
  (∀ y, Measurable fun θ => w θ y) ∧ ∀ θ y, 0 ≤ w θ y ∧ w θ y ≤ 1
include h0 h1 in
/-- The payoff of every agent is a positive combination of the payoffs of the two types. -/
lemma U_eq {w} (hw : Pr w) (I x) :
    U e w I x = 1/6 * (g 10 x * J e w I true + g (-10) x * J e w I false) := by
  have i := fun t y => F_int h0 h1 (w := w) (I := I) t y (A_meas I y) (hw.1 y) (fun θ => hw.2 θ y)
  have s : ∀ y, ∫ θ in Icc (-1:ℝ) 2, u θ (A e I θ y) * p e x θ y * w θ y =
      g 10 x * (∫ θ in Icc (-1:ℝ) 2, F e w I true y θ) +
      g (-10) x * ∫ θ in Icc (-1:ℝ) 2, F e w I false y θ := fun y => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i true y).const_mul _) ((i false y).const_mul _)]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp [F, p, k]; ring
  unfold U
  rw [Fintype.sum_bool, s, s, J_def, J_def]; ring

include h0 h1 in
lemma marp_empty {w} (hw : Pr w) (h : ∀ t, J e w ∅ t ≤ 0) : marp e w = ∅ := by
  have : ∀ n, inv e w n = ∅ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      ext x; simp only [inv, ih, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [U_eq h0 h1 hw]
      nlinarith [mul_nonneg (g_pos 10 x).le (neg_nonneg.2 (h true)),
        mul_nonneg (g_pos (-10) x).le (neg_nonneg.2 (h false))]
  simp [marp, this]
include h0 h1 in
lemma marp_ne {w} (hw : Pr w) (h : marp e w = univ) : ∃ t, 0 < J e w ∅ t := by
  by_contra hc
  push Not at hc
  rw [marp_empty h0 h1 hw hc] at h
  exact empty_ne_univ h
include h0 h1 in
/-- If the first round takes in enough agents for both types to gain, everybody invests. -/
lemma marp_univ {w} (hw : Pr w) (h : ∀ t, 0 < J e w (inv e w 1) t) : marp e w = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨2, ?_⟩
  show 0 < U e w (inv e w 1) x
  rw [U_eq h0 h1 hw]
  have a := mul_pos (g_pos 10 x) (h true); have b := mul_pos (g_pos (-10) x) (h false)
  linarith
include h0 h1 in
lemma first_hi {w} (hw : Pr w) (a : 0 < J e w ∅ true) (b : 0 < 2 * J e w ∅ true + J e w ∅ false) :
    Ici 1 ⊆ inv e w 1 := fun x hx => by
  show 0 < U e w ∅ x
  rw [U_eq h0 h1 hw]
  nlinarith [mul_nonneg (sub_nonneg.2 (g_rat (mem_Ici.1 hx))) a.le, mul_pos (g_pos (-10) x) b]
include h0 h1 in
lemma first_lo {w} (hw : Pr w) (a : 0 < J e w ∅ false) (b : 0 < 2 * J e w ∅ false + J e w ∅ true) :
    Iic (-1) ⊆ inv e w 1 := fun x hx => by
  show 0 < U e w ∅ x
  rw [U_eq h0 h1 hw]
  nlinarith [mul_nonneg (sub_nonneg.2 (g_rat' (mem_Iic.1 hx))) a.le, mul_pos (g_pos 10 x) b]

lemma int_ge {f g' : ℝ → ℝ} {v : ℝ} (hg : IntegrableOn g' (Icc (-1) 2) ∧
    ∫ θ in Icc (-1:ℝ) 2, g' θ = v) (hf : IntegrableOn f (Icc (-1) 2))
    (h : ∀ θ ∈ Icc (-1:ℝ) 2, g' θ ≤ f θ) : v ≤ ∫ θ in Icc (-1:ℝ) 2, f θ := by
  rw [← hg.2]; exact setIntegral_mono_on hg.1 hf measurableSet_Icc h
lemma int_le {f g : ℝ → ℝ} {v : ℝ} (hg : IntegrableOn g (Icc (-1) 2) ∧
    ∫ θ in Icc (-1:ℝ) 2, g θ = v) (hf : IntegrableOn f (Icc (-1) 2))
    (h : ∀ᵐ θ, θ ∈ Icc (-1:ℝ) 2 → f θ ≤ g θ) : ∫ θ in Icc (-1:ℝ) 2, f θ ≤ v := by
  rw [← hg.2]; exact setIntegral_mono_on_ae hf hg.1 measurableSet_Icc h

lemma u0 {θ : ℝ} (h : θ ≤ 1) : u θ 0 = -(51/100) := by
  unfold u; rw [if_neg (by linarith)]
lemma u1 {θ : ℝ} (h : 1 < θ) : u θ 0 = 49/100 := by
  unfold u; rw [if_pos (by linarith)]
lemma pol_bd (s θ y) : 0 ≤ pol s θ y ∧ pol s θ y ≤ 1 := by
  unfold pol; split_ifs <;> norm_num
lemma pol_meas (s y) : Measurable fun θ => pol s θ y := Γ₀.meas s y

/-- The four values of a passing message at `(θ,y)`. -/
lemma pol_neg {s : Fin 3} (hs : s ≠ 0) {θ y} (h : θ ≤ 0) : pol s θ y = 0 := by simp [pol, h, hs]
lemma pol_mid {s : Fin 3} {θ y} (h : 0 < θ) (h' : θ ≤ 1) :
    pol s θ y = if s = (if false = y then 1 else 2) then 1 else 0 := by
  simp [pol, not_le.2 h, not_lt.2 h']
lemma pol_top {s : Fin 3} {θ y} (h' : 1 < θ) :
    pol s θ y = if s = (if true = y then 1 else 2) then 1 else 0 := by
  simp [pol, not_le.2 (lt_trans one_pos h'), h']

/-- First round, exact value of the integrand for the messages 1 and 2. -/
lemma F_first (s : Fin 3) (hs : s ≠ 0) (t y : Bool) (θ : ℝ) :
    F e (pol s) ∅ t y θ = (if θ ≤ 0 then 0 else if θ ≤ 1 then
      -(51/100) * k e t θ y * (if s = (if false = y then 1 else 2) then 1 else 0)
      else 49/100 * k e t θ y * (if s = (if true = y then 1 else 2) then 1 else 0)) := by
  unfold F; rw [A_empty]
  by_cases a : θ ≤ 0
  · rw [pol_neg hs a, if_pos a, mul_zero]
  · by_cases b : θ ≤ 1
    · rw [if_neg a, if_pos b, u0 b, pol_mid (not_le.1 a) b]
    · rw [if_neg a, if_neg b, u1 (not_le.1 b), pol_top (not_le.1 b)]

/-- Integral of a function that vanishes for `θ ≤ 0` and is affine on `(0,1]` and `(1,2]`. -/
lemma two_step {f : ℝ → ℝ} (a b a' b' : ℝ) (h : ∀ θ, f θ = if θ ≤ 0 then 0 else
    if θ ≤ 1 then a + b*θ else a' + b'*θ) :
    ∫ θ in Icc (-1:ℝ) 2, f θ = a + b/2 + a' + 3/2*b' := by
  have : f = G 0 0 a b a b a' b' := by
    funext θ; rw [h]; unfold G
    by_cases h0 : θ ≤ 0
    · simp [h0]
    · by_cases h7 : θ ≤ 7/10
      · have : θ ≤ 1 := by linarith
        simp [h0, h7, this]
      · simp [h0, h7]
  rw [this, (G_int 0 0 a b a b a' b').2]; ring

lemma J1t : J e (pol 1) ∅ true = -(51/100)*(1/3 + e/2) + 49/100*(2/3 + 3/2*e) := by
  rw [J_def, two_step 0 0 (49/100*(2/3)) (49/100*e), two_step (-(51/100)*(1/3)) (-(51/100)*e) 0 0]
  · ring
  all_goals intro θ; rw [F_first 1 (by decide)]; simp [k, q] <;> split_ifs <;> ring
lemma J1f : J e (pol 1) ∅ false = -(51/100)*(2/3 - e/2) + 49/100*(1/3 - 3/2*e) := by
  rw [J_def, two_step 0 0 (49/100*(1/3)) (-(49/100)*e), two_step (-(51/100)*(2/3)) (51/100*e) 0 0]
  · ring
  all_goals intro θ; rw [F_first 1 (by decide)]; simp [k, q] <;> split_ifs <;> ring
lemma J2t : J e (pol 2) ∅ true = -(51/100)*(2/3 + e/2) + 49/100*(1/3 + 3/2*e) := by
  rw [J_def, two_step (-(51/100)*(2/3)) (-(51/100)*e) 0 0, two_step 0 0 (49/100*(1/3)) (49/100*e)]
  · ring
  all_goals intro θ; rw [F_first 2 (by decide)]; simp [k, q] <;> split_ifs <;> ring
lemma J2f : J e (pol 2) ∅ false = -(51/100)*(1/3 - e/2) + 49/100*(2/3 - 3/2*e) := by
  rw [J_def, two_step (-(51/100)*(1/3)) (51/100*e) 0 0, two_step 0 0 (49/100*(2/3)) (-(49/100)*e)]
  · ring
  all_goals intro θ; rw [F_first 2 (by decide)]; simp [k, q] <;> split_ifs <;> ring

lemma u_ge (θ a : ℝ) : -(51/100) ≤ u θ a := by unfold u; split_ifs <;> norm_num
lemma u_hi {θ a : ℝ} (h : 1 - θ < a) : u θ a = 49/100 := by unfold u; rw [if_pos h]

lemma pol_pr (s) : Pr (pol s) := ⟨pol_meas s, fun θ y => pol_bd s θ y⟩
lemma k_val (t y) {θ : ℝ} : k e t θ y =
    (if t = y then 2/3 else 1/3) + (if t then e else -e)*θ := by
  cases t <;> cases y <;> simp [k, q] <;> ring
include h0 h1 in
lemma A_nonneg (I y) {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 2) : 0 ≤ A e I θ y := by
  have a := k_bd h0 h1 true y hθ; have b := k_bd h0 h1 false y hθ
  simp only [k, if_true, Bool.false_eq_true, if_false] at a b
  rw [A_eq]
  exact add_nonneg (mul_nonneg a.1 (S_nonneg _ _)) (mul_nonneg b.1 (S_nonneg _ _))

include h0 h1 in
/-- Second round: `yt` is the value of `y` that goes with `θ > 1`. If the investors `I` carry the
regime for `θ > 7/10`, both types gain. -/
lemma second (s : Fin 3) (hs : s ≠ 0) (yt : Bool) (I : Set ℝ)
    (hyt : ∀ y, (s = if false = y then 1 else 2) ↔ y ≠ yt)
    (hyt' : ∀ y, (s = if true = y then 1 else 2) ↔ y = yt)
    (hA : ∀ θ, 7/10 < θ → θ ≤ 1 → 3/10 < A e I θ (!yt)) (t : Bool) : 0 < J e (pol s) I t := by
  have i := fun y => F_int h0 h1 (w := pol s) (I := I) t y (A_meas _ _) (pol_meas _ _)
    (fun θ => pol_bd _ _ _)
  set d := (if t then e else -e) with hd
  have a := int_ge (G_int 0 0 0 0 0 0 (49/100*(if t = yt then 2/3 else 1/3)) (49/100*d)) (i yt)
    (fun θ hθ => by
    unfold G F
    split_ifs with a b c <;> try rw [pol_neg hs a, mul_zero]; simp
    all_goals first
      | (rw [pol_mid (not_le.1 a) (by linarith), if_neg (by rw [hyt]; simp)]; simp; done)
      | (rw [pol_top (not_le.1 c), if_pos ((hyt' _).2 rfl),
          u_hi (lt_of_lt_of_le (by linarith [not_le.1 c]) (A_nonneg h0 h1 I yt hθ)), k_val, ← hd]
         refine le_of_eq ?_
         split_ifs <;> first | ring | contradiction))
  have b := int_ge (G_int 0 0 (-(51/100)*(if t = !yt then 2/3 else 1/3)) (-(51/100)*d)
    (49/100*(if t = !yt then 2/3 else 1/3)) (49/100*d) 0 0) (i (!yt)) (fun θ hθ => by
    have hk := k_bd h0 h1 t (!yt) hθ
    have kv := k_val (e := e) t (!yt) (θ := θ)
    rw [← hd] at kv
    set c := (if t = !yt then 2/3 else 1/3 : ℝ)
    unfold G F
    by_cases a : θ ≤ 0
    · rw [if_pos a, pol_neg hs a]; simp
    by_cases b : θ ≤ 7/10
    · rw [if_neg a, if_pos b, pol_mid (not_le.1 a) (by linarith), if_pos ((hyt _).2 (by simp))]
      have := mul_le_mul_of_nonneg_right (u_ge θ (A e I θ (!yt))) hk.1
      rw [kv] at this ⊢; linarith
    by_cases c' : θ ≤ 1
    · rw [if_neg a, if_neg b, if_pos c', pol_mid (not_le.1 a) c', if_pos ((hyt _).2 (by simp)),
        u_hi (by linarith [hA θ (not_le.1 b) c', not_le.1 b]), kv]; linarith
    · rw [if_neg a, if_neg b, if_neg c', pol_top (not_le.1 c'),
        if_neg (by rw [hyt']; simp)]; simp)
  have sum : J e (pol s) I t = (∫ θ in Icc (-1:ℝ) 2, F e (pol s) I t yt θ) +
      ∫ θ in Icc (-1:ℝ) 2, F e (pol s) I t (!yt) θ := by
    rw [J_def]; cases yt
    · exact add_comm _ _
    · rfl
  rw [sum]
  cases t <;> cases yt <;> simp [hd] at a b ⊢ <;> linarith

include h0 h1 in
lemma marp1 : marp e (pol 1) = univ := by
  refine marp_univ h0 h1 (pol_pr 1) (second h0 h1 1 (by decide) true _ (by decide) (by decide) ?_)
  intro θ a b
  have hS := S_hi (first_hi h0 h1 (pol_pr 1) (by rw [J1t]; linarith) (by rw [J1t, J1f]; linarith))
  set T := inv e (pol 1) 1
  have hq : (1/3:ℝ) ≤ q e θ false := by simp [q]; nlinarith
  have hq' : q e θ false ≤ 1 := by simp [q]; nlinarith
  rw [Bool.not_true, A_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hq') (S_nonneg (-10) T),
    mul_nonneg (sub_nonneg.2 hq) (S_nonneg 10 T)]
include h0 h1 in
lemma marp2 : marp e (pol 2) = univ := by
  refine marp_univ h0 h1 (pol_pr 2) (second h0 h1 2 (by decide) false _ (by decide) (by decide) ?_)
  intro θ a b
  have hS := S_lo (first_lo h0 h1 (pol_pr 2) (by rw [J2f]; linarith) (by rw [J2t, J2f]; linarith))
  set T := inv e (pol 2) 1
  have hq : (32/100:ℝ) ≤ 1 - q e θ true := by simp [q]; nlinarith
  have hq' : 0 ≤ q e θ true := by simp [q]; nlinarith
  rw [Bool.not_false, A_eq]
  nlinarith [mul_nonneg hq' (S_nonneg 10 T), mul_nonneg (sub_nonneg.2 hq) (S_nonneg (-10) T)]
include h0 h1 in
lemma marp0 : marp e (pol 0) = ∅ := by
  refine marp_empty h0 h1 (pol_pr 0) fun t => ?_
  rw [J_def]
  have : ∀ y, ∫ θ in Icc (-1:ℝ) 2, F e (pol 0) ∅ t y θ ≤ 0 := fun y => by
    refine setIntegral_nonpos measurableSet_Icc fun θ hθ => ?_
    have hk := (k_bd h0 h1 t y hθ).1
    unfold F; rw [A_empty]
    by_cases a : θ ≤ 0
    · rw [u0 (by linarith)]; simp [pol, a]; linarith
    · have : pol 0 θ y = 0 := by
        unfold pol; rw [if_neg a, if_neg]; split_ifs <;> decide
      rw [this, mul_zero]
  linarith [this true, this false]

include h0 h1 in
/-- The three-message policy has the perfect-coordination property. -/
theorem Γ₀_pcp : PCP e Γ₀ := by
  intro s; fin_cases s
  · exact .inr (marp0 h0 h1)
  · exact .inl (marp1 h0 h1)
  · exact .inl (marp2 h0 h1)
include h0 h1 in
/-- It avoids default at every `θ > 0`; at `θ ≤ 0` nothing can. -/
theorem Γ₀_dflt (θ : ℝ) : dflt e Γ₀ θ = if 0 < θ then 0 else 1 := by
  have m0 : marp e (Γ₀.msg 0) = ∅ := marp0 h0 h1
  have m1 : marp e (Γ₀.msg 1) = univ := marp1 h0 h1
  have m2 : marp e (Γ₀.msg 2) = univ := marp2 h0 h1
  unfold dflt
  simp only [Fin.sum_univ_three, m0, m1, m2, A_univ, A_empty, Fintype.sum_bool]
  by_cases h : 0 < θ
  · have : ∀ y, Γ₀.msg 0 θ y = 0 := fun y => by
      show pol 0 θ y = 0
      unfold pol; rw [if_neg (not_le.2 h), if_neg]; split_ifs <;> decide
    simp [this, h]
  · have h' := not_lt.1 h
    have : ∀ y, Γ₀.msg 0 θ y = 1 := fun y => by show pol 0 θ y = 1; simp [pol, h']
    have n1 : ∀ y, Γ₀.msg 1 θ y = 0 := fun y => pol_neg (by decide) h'
    have n2 : ∀ y, Γ₀.msg 2 θ y = 0 := fun y => pol_neg (by decide) h'
    simp only [this, n1, n2, if_neg h, if_neg (show ¬ (1 - θ < 0) by linarith)]; norm_num

/-! ### No pass/fail policy does it -/
include h0 h1 in
/-- Any message that is sent whenever `0 < θ < 1` convinces nobody in the first round. -/
lemma J_all {w : ℝ → Bool → ℝ} (hm : ∀ y, Measurable fun θ => w θ y)
    (hb : ∀ θ y, 0 ≤ w θ y ∧ w θ y ≤ 1)
    (hs : ∀ y, ∀ᵐ θ, θ ∈ Ioo (0:ℝ) 1 → w θ y = 1) (t : Bool) : J e w ∅ t < 0 := by
  have key : ∀ y, ∫ θ in Icc (-1:ℝ) 2, F e w ∅ t y θ ≤
      -(51/100)*((if t = y then 2/3 else 1/3) + (if t then e else -e)/2)
        + 49/100*((if t = y then 2/3 else 1/3) + 3/2*(if t then e else -e)) := by
    intro y
    set c := (if t = y then 2/3 else 1/3 : ℝ) with hc
    set d := (if t then e else -e) with hd
    have hk' : ∀ θ, k e t θ y = c + d*θ := fun θ => by
      rw [k_val, hc, hd]
    refine (int_le (G_int 0 0 (-(51/100)*c) (-(51/100)*d) (-(51/100)*c) (-(51/100)*d)
      (49/100*c) (49/100*d)) (F_int h0 h1 t y (A_meas _ _) (hm y) (fun θ => hb θ y)) ?_).trans
      (le_of_eq (by ring))
    filter_upwards [hs y, Measure.ae_ne volume (1:ℝ)] with θ hθ hne hθI
    have hk := (k_bd h0 h1 t y hθI).1
    have hw := hb θ y
    unfold G F; rw [A_empty]
    rw [hk'] at hk ⊢
    split_ifs with a b c'
    · rw [u0 (by linarith)]; nlinarith [mul_nonneg hk hw.1]
    · rw [u0 (by linarith), hθ ⟨not_le.1 a, by linarith⟩]; linarith
    · rw [u0 c', hθ ⟨not_le.1 a, lt_of_le_of_ne c' hne⟩]; linarith
    · rw [u1 (not_le.1 c')]; nlinarith [mul_nonneg hk (sub_nonneg.2 hw.2)]
  have a := key true; have b := key false
  rw [J_def]
  cases t <;> simp at a b ⊢ <;> linarith

include h0 h1 in
/-- Two messages sent with probabilities `w` and `1-w` in all states cannot each convince
somebody in the first round. -/
lemma J_split {w : ℝ → Bool → ℝ} (hm : ∀ y, Measurable fun θ => w θ y)
    (hb : ∀ θ y, 0 ≤ w θ y ∧ w θ y ≤ 1) (t t' : Bool) :
    J e w ∅ t + J e (fun θ y => 1 - w θ y) ∅ t' < 0 := by
  have hm' : ∀ y, Measurable fun θ => 1 - w θ y := fun y => measurable_const.sub (hm y)
  have hb' : ∀ θ y, 0 ≤ 1 - w θ y ∧ 1 - w θ y ≤ 1 := fun θ y =>
    ⟨by linarith [(hb θ y).2], by linarith [(hb θ y).1]⟩
  have i := fun y => F_int h0 h1 (I := ∅) t y (A_meas _ _) (hm y) (fun θ => hb θ y)
  have i' := fun y => F_int h0 h1 (w := fun θ y => 1 - w θ y) (I := ∅) t' y (A_meas _ _) (hm' y) (fun θ => hb' θ y)
  have sum : J e w ∅ t + J e (fun θ y => 1 - w θ y) ∅ t' =
      (∫ θ in Icc (-1:ℝ) 2, (F e w ∅ t true θ + F e (fun θ y => 1 - w θ y) ∅ t' true θ)) +
      ∫ θ in Icc (-1:ℝ) 2, (F e w ∅ t false θ + F e (fun θ y => 1 - w θ y) ∅ t' false θ) := by
    rw [integral_add (i true) (i' true), integral_add (i false) (i' false), J_def, J_def]; ring
  rw [sum]
  have eθ : ∀ θ ∈ Icc (-1:ℝ) 2, -(1/100) ≤ e*θ ∧ e*θ ≤ 2/100 := fun θ hθ =>
    ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  -- bounds of a mixture of the two type probabilities
  by_cases ht : t = t'
  · subst ht
    have key : ∀ y, ∫ θ in Icc (-1:ℝ) 2,
        (F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t y θ) ≤
        -(51/100)*((if t = y then 2/3 else 1/3) + (if t then e else -e)/2)
        + 49/100*((if t = y then 2/3 else 1/3) + 3/2*(if t then e else -e)) := by
      intro y
      set c := (if t = y then 2/3 else 1/3 : ℝ) with hc
      set d := (if t then e else -e) with hd
      have hk' : ∀ θ, k e t θ y = c + d*θ := fun θ => by
        rw [k_val, hc, hd]
      refine (int_le (G_int 0 0 (-(51/100)*c) (-(51/100)*d) (-(51/100)*c) (-(51/100)*d)
        (49/100*c) (49/100*d)) ((i y).add (i' y)) (.of_forall fun θ hθI => ?_)).trans
        (le_of_eq (by ring))
      have hk := (k_bd h0 h1 t y hθI).1
      show F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t y θ ≤ _
      have e1 : F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t y θ = u θ 0 * k e t θ y := by
        unfold F; rw [A_empty]; ring
      rw [e1]; unfold G
      rw [hk'] at hk ⊢
      split_ifs with a b c'
      · rw [u0 (by linarith)]; linarith
      · rw [u0 (by linarith)]; linarith
      · rw [u0 c']; linarith
      · rw [u1 (not_le.1 c')]; linarith
    have a := key true; have b := key false
    cases t <;> simp at a b ⊢ <;> linarith
  · -- lower and upper bound of the mixture at `(θ,y)`
    have mix : ∀ y, ∀ θ ∈ Icc (-1:ℝ) 2,
        1/3 + (if y then -(e*θ) else e*θ) ≤ k e t θ y * w θ y + k e t' θ y * (1 - w θ y) ∧
        k e t θ y * w θ y + k e t' θ y * (1 - w θ y) ≤ 2/3 + (if y then e*θ else -(e*θ)) := by
      intro y θ hθ
      have h := eθ θ hθ; have hw := hb θ y
      have p1 : 0 ≤ (1/3 + 2*(e*θ)) * w θ y := mul_nonneg (by linarith) hw.1
      have p2 : 0 ≤ (1/3 + 2*(e*θ)) * (1 - w θ y) := mul_nonneg (by linarith) (by linarith [hw.2])
      have p3 : 0 ≤ (1/3 - 2*(e*θ)) * w θ y := mul_nonneg (by linarith) hw.1
      have p4 : 0 ≤ (1/3 - 2*(e*θ)) * (1 - w θ y) := mul_nonneg (by linarith) (by linarith [hw.2])
      rw [k_val, k_val]
      cases t <;> cases t' <;> cases y <;> simp at ht ⊢ <;> constructor <;> linarith
    have key : ∀ y, ∫ θ in Icc (-1:ℝ) 2,
        (F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t' y θ) ≤
        2*(-(51/100)*(1/3)) + 49/100*(2/3) + 49/100*(3/2)*(if y then e else -e) := by
      intro y
      set d := (if y then e else -e) with hd
      have d1 : ∀ θ, (if y then -(e*θ) else e*θ) = -(d*θ) := fun θ => by
        rw [hd]; cases y <;> simp
      have d2 : ∀ θ, (if y then e*θ else -(e*θ)) = d*θ := fun θ => by
        rw [hd]; cases y <;> simp
      refine (int_le (G_int (-(51/100)*(1/3)) (51/100*d) (-(51/100)*(1/3)) (51/100*d)
        (-(51/100)*(1/3)) (51/100*d) (49/100*(2/3)) (49/100*d)) ((i y).add (i' y))
        (.of_forall fun θ hθI => ?_)).trans (le_of_eq (by ring))
      have m := mix y θ hθI
      rw [d1, d2] at m
      show F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t' y θ ≤ _
      have e1 : F e w ∅ t y θ + F e (fun θ y => 1 - w θ y) ∅ t' y θ =
          u θ 0 * (k e t θ y * w θ y + k e t' θ y * (1 - w θ y)) := by
        unfold F; rw [A_empty]; ring
      rw [e1]; unfold G
      split_ifs with a b c'
      · rw [u0 (by linarith)]; linarith [m.1]
      · rw [u0 (by linarith)]; linarith [m.1]
      · rw [u0 c']; linarith [m.1]
      · rw [u1 (not_le.1 c')]; linarith [m.2]
    have a := key true; have b := key false
    simp at a b; linarith

include h0 h1 in
/-- No pass/fail policy with the perfect-coordination property avoids default at almost every
`θ` in `(0,1)`. -/
theorem no_binary (B : Policy Bool) (hP : PCP e B)
    (hd : ∀ᵐ θ, θ ∈ Ioo (0:ℝ) 1 → dflt e B θ = 0) : False := by
  have bd : ∀ s θ y, 0 ≤ B.msg s θ y ∧ B.msg s θ y ≤ 1 := fun s θ y => by
    have h := B.sum_one θ y
    simp only [Fintype.sum_bool] at h
    have a := B.nonneg true θ y; have b := B.nonneg false θ y
    cases s <;> constructor <;> linarith
  have zero : ∀ s, marp e (B.msg s) = ∅ → ∀ y, ∀ᵐ θ, θ ∈ Ioo (0:ℝ) 1 → B.msg s θ y = 0 := by
    intro s hs y
    filter_upwards [hd] with θ h hθ
    have h := h hθ
    unfold dflt at h
    have nn : ∀ y ∈ Finset.univ, 0 ≤ 1/2 * ∑ s, B.msg s θ y *
        (if 1 - θ < A e (marp e (B.msg s)) θ y then (0:ℝ) else 1) := fun y _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
        mul_nonneg (B.nonneg _ _ _) (by split_ifs <;> norm_num))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 h y (Finset.mem_univ _)
    have h3 : ∑ s, B.msg s θ y *
        (if 1 - θ < A e (marp e (B.msg s)) θ y then (0:ℝ) else 1) = 0 := by linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
        mul_nonneg (B.nonneg _ _ _) (by split_ifs <;> norm_num))).1 h3 s (Finset.mem_univ _)
    rw [hs, A_empty, if_neg (by linarith [hθ.2]), mul_one] at h4
    exact h4
  have one : ∀ s, marp e (B.msg (!s)) = ∅ → marp e (B.msg s) = ∅ := by
    intro s hs
    refine marp_empty h0 h1 ⟨B.meas s, bd s⟩ fun t => (J_all h0 h1 (B.meas s) (bd s) (fun y => ?_) t).le
    filter_upwards [zero _ hs y] with θ h hθ
    have h := h hθ
    have := B.sum_one θ y
    simp only [Fintype.sum_bool] at this
    cases s <;> simp at h <;> linarith
  have both : marp e (B.msg true) = ∅ → marp e (B.msg false) = ∅ → False := by
    intro a b
    have : ∀ᵐ θ, θ ∉ Ioo (0:ℝ) 1 := by
      filter_upwards [zero _ a true, zero _ b true] with θ h h' hθ
      have := B.sum_one θ true
      simp only [Fintype.sum_bool, h hθ, h' hθ] at this
      norm_num at this
    have hz : volume (Ioo (0:ℝ) 1) = 0 := by
      have := ae_iff.1 this
      simp only [not_not] at this
      exact this
    rw [Real.volume_Ioo] at hz
    norm_num at hz
  rcases hP true with a | a
  · rcases hP false with b | b
    · obtain ⟨t, ht⟩ := marp_ne h0 h1 ⟨B.meas true, bd true⟩ a
      obtain ⟨t', ht'⟩ := marp_ne h0 h1 ⟨B.meas false, bd false⟩ b
      have e1 : B.msg false = fun θ y => 1 - B.msg true θ y := by
        funext θ y
        have := B.sum_one θ y
        simp only [Fintype.sum_bool] at this; linarith
      rw [e1] at ht'
      linarith [J_split h0 h1 (B.meas true) (bd true) t t']
    · exact both (one true b) b
  · exact both a (one false a)

/-! ### The conditions of Theorem 2* hold -/
include h0 h1 in
lemma q_in (y) {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 2) : 0 < q e θ y ∧ q e θ y < 1 := by
  have a1 : e*θ ≤ 2/100 := by nlinarith [hθ.1, hθ.2]
  have a2 : -(1/100) ≤ e*θ := by nlinarith [hθ.1, hθ.2]
  cases y <;> simp only [q] <;> norm_num <;> constructor <;> linarith
include h0 in
lemma q_mono {θ θ' : ℝ} {y y' : Bool} (h : θ ≤ θ') (hy : y ≤ y') : q e θ y ≤ q e θ' y' := by
  have := mul_le_mul_of_nonneg_left h h0
  cases y <;> cases y' <;> simp only [q]
  · simpa using this
  · norm_num; linarith
  · exact absurd hy (by decide)
  · simpa using this
include h0 h1 in
/-- The density is strictly positive; by `A_univ` it integrates to one. -/
theorem p_pos (x y) {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 2) : 0 < p e x θ y := by
  have := q_in h0 h1 y hθ
  exact add_pos (mul_pos this.1 (g_pos _ _)) (mul_pos (by linarith) (g_pos _ _))

/-- Density of a signal given `θ` alone. -/
noncomputable def pm (e x θ : ℝ) : ℝ := ∑ y, 1/2 * p e x θ y

lemma lsm_aux {q q' x x' : ℝ} (hq : q ≤ q') (hx : x ≤ x') :
    (q' * g 10 x + (1-q') * g (-10) x) * (q * g 10 x' + (1-q) * g (-10) x') ≤
    (q * g 10 x + (1-q) * g (-10) x) * (q' * g 10 x' + (1-q') * g (-10) x') := by
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 (g_mlr hx))]
include h0 in
/-- `p(x|θ,y)` is log-supermodular in `(x,(θ,y))`. -/
theorem p_lsm {x x' θ θ' : ℝ} {y y' : Bool} (hx : x ≤ x') (h : θ ≤ θ') (hy : y ≤ y') :
    p e x θ' y' * p e x' θ y ≤ p e x θ y * p e x' θ' y' := lsm_aux (q_mono h0 h hy) hx
include h0 in
/-- `p(x|θ)` is log-supermodular: the hypothesis printed in Theorem 2*. -/
theorem pm_lsm {x x' θ θ' : ℝ} (hx : x ≤ x') (h : θ ≤ θ') :
    pm e x θ' * pm e x' θ ≤ pm e x θ * pm e x' θ' := by
  have e1 : ∀ x θ, pm e x θ = (1/2 + e*θ) * g 10 x + (1 - (1/2 + e*θ)) * g (-10) x :=
    fun x θ => by simp [pm, p, q]; ring
  simp only [e1]
  exact lsm_aux (by have := mul_le_mul_of_nonneg_left h h0; linarith) hx

include h0 in
/-- Under a cutoff strategy investment rises with `θ`. -/
theorem A_cut_mono (c : ℝ) {θ θ' : ℝ} (h : θ ≤ θ') (y) : A e (Ioi c) θ y ≤ A e (Ioi c) θ' y := by
  have hq := q_mono (y := y) h0 h le_rfl
  have r : ∀ x, 0 ≤ x → g (-10) x ≤ g 10 x := fun x hx => by
    simp only [g_eq]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
  have hS : S (-10) (Ioi c) ≤ S 10 (Ioi c) := by
    rcases le_total 0 c with hc | hc
    · exact setIntegral_mono_on (g_int _).integrableOn (g_int _).integrableOn
        measurableSet_Ioi fun x hx => r x (hc.trans (le_of_lt hx))
    · have a := S_compl 10 (measurableSet_Ioi (a := c))
      have b := S_compl (-10) (measurableSet_Ioi (a := c))
      rw [compl_Ioi] at a b
      have : S 10 (Iic c) ≤ S (-10) (Iic c) :=
        setIntegral_mono_on (g_int _).integrableOn (g_int _).integrableOn
          measurableSet_Iic fun x hx => by
            have := r (-x) (by linarith [mem_Iic.1 hx])
            rwa [g_sym, neg_neg, ← g_sym] at this
      linarith
  rw [A_eq, A_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hS)]
include h0 in
/-- Condition FB, for each `y`: the payoff crosses zero once, from below. -/
theorem FB (c : ℝ) {θ θ' : ℝ} (h : θ < θ') (y) (hu : 0 ≤ u θ (A e (Ioi c) θ y)) :
    0 < u θ' (A e (Ioi c) θ' y) := by
  have m := A_cut_mono h0 c h.le y
  have a : 1 - θ < A e (Ioi c) θ y := by
    by_contra a
    unfold u at hu; rw [if_neg a] at hu; norm_num at hu
  rw [u_hi (by linarith)]; norm_num

include h0 h1 in
/-- **The conjecture of footnote 29 fails for Theorem 2***: a policy with perfect coordination
exists whose probability of default no pass/fail policy with perfect coordination matches. -/
theorem footnote29_false : ∃ Γ : Policy (Fin 3), PCP e Γ ∧
    (∀ θ, dflt e Γ θ = if 0 < θ then 0 else 1) ∧
    ¬ ∃ B : Policy Bool, PCP e B ∧
      ∀ᵐ θ, θ ∈ Icc (-1:ℝ) 2 → dflt e B θ = dflt e Γ θ := by
  refine ⟨Γ₀, Γ₀_pcp h0 h1, Γ₀_dflt h0 h1, ?_⟩
  rintro ⟨B, hP, hd⟩
  refine no_binary h0 h1 B hP ?_
  filter_upwards [hd] with θ h hθ
  rw [h ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, Γ₀_dflt h0 h1, if_pos hθ.1]

/-! ### Theorem 3* -/
/-- Ex ante payoff of the policymaker: `W(θ) = e^θ` without default, `L = 0` with default. -/
noncomputable def V {S : Type} [Fintype S] (e : ℝ) (Γ : Policy S) : ℝ :=
  1/3 * ∫ θ in Icc (-1:ℝ) 2, exp θ * (1 - dflt e Γ θ)

lemma dflt_meas {S : Type} [Fintype S] (Γ : Policy S) : Measurable (dflt e Γ) := by
  unfold dflt
  refine Finset.measurable_sum _ fun y _ => measurable_const.mul
    (Finset.measurable_sum _ fun s _ => (Γ.meas s y).mul ?_)
  exact Measurable.ite (measurableSet_lt (by fun_prop) (A_meas _ y)) measurable_const
    measurable_const
lemma dflt_in {S : Type} [Fintype S] (Γ : Policy S) (θ) : 0 ≤ dflt e Γ θ ∧ dflt e Γ θ ≤ 1 := by
  have a : ∀ y, 0 ≤ ∑ s, Γ.msg s θ y * (if 1 - θ < A e (marp e (Γ.msg s)) θ y then (0:ℝ) else 1) :=
    fun y => Finset.sum_nonneg fun s _ => mul_nonneg (Γ.nonneg _ _ _) (by split_ifs <;> norm_num)
  have b : ∀ y, ∑ s, Γ.msg s θ y * (if 1 - θ < A e (marp e (Γ.msg s)) θ y then (0:ℝ) else 1) ≤ 1 :=
    fun y => by
      refine le_trans ?_ (Γ.sum_one θ y).le
      exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (Γ.nonneg _ _ _)
        (by split_ifs <;> norm_num)
  simp only [dflt, Fintype.sum_bool]
  constructor <;> linarith [a true, a false, b true, b false]
lemma V_int {S : Type} [Fintype S] (Γ : Policy S) :
    IntegrableOn (fun θ => exp θ * (1 - dflt e Γ θ)) (Icc (-1:ℝ) 2) := by
  refine Measure.integrableOn_of_bounded (M := exp 2) (by simp)
    (measurable_exp.mul (measurable_const.sub (dflt_meas Γ))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun θ hθ => ?_)
  have d := dflt_in (e := e) Γ θ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith))]
  exact (mul_le_of_le_one_right (exp_pos _).le (by linarith)).trans (exp_le_exp.2 hθ.2)

/-- Without default at `θ ≤ 0`: impossible for any policy with perfect coordination. -/
lemma dflt_low {S : Type} [Fintype S] (Γ : Policy S) (hP : PCP e Γ) {θ : ℝ} (h : θ ≤ 0) :
    dflt e Γ θ = 1 := by
  have : ∀ y s, (if 1 - θ < A e (marp e (Γ.msg s)) θ y then (0:ℝ) else 1) = 1 := fun y s => by
    rw [if_neg]
    rcases hP s with a | a <;> rw [a]
    · rw [A_univ]; linarith
    · rw [A_empty]; linarith
  simp only [dflt, this, mul_one, Γ.sum_one, Fintype.sum_bool]; norm_num

include h0 h1 in
/-- **The conclusion of Theorem 3* fails as well**: the three-message policy gives the policymaker
strictly more than every pass/fail policy with perfect coordination, monotone or not. -/
theorem footnote29_false' : ∃ Γ : Policy (Fin 3), PCP e Γ ∧
    ∀ B : Policy Bool, PCP e B → V e B < V e Γ := by
  refine ⟨Γ₀, Γ₀_pcp h0 h1, fun B hP => ?_⟩
  have le : ∀ θ, dflt e Γ₀ θ ≤ dflt e B θ := fun θ => by
    rw [Γ₀_dflt h0 h1]; split_ifs with h
    · exact (dflt_in B θ).1
    · rw [dflt_low B hP (not_lt.1 h)]
  have nn : ∀ θ, 0 ≤ exp θ * (1 - dflt e Γ₀ θ) - exp θ * (1 - dflt e B θ) := fun θ => by
    nlinarith [mul_nonneg (exp_pos θ).le (sub_nonneg.2 (le θ))]
  have sub := integral_sub (V_int (e := e) Γ₀) (V_int (e := e) B)
  have ge : 0 ≤ ∫ θ in Icc (-1:ℝ) 2,
      (exp θ * (1 - dflt e Γ₀ θ) - exp θ * (1 - dflt e B θ)) := integral_nonneg nn
  rcases ge.lt_or_eq with g0 | g0
  · unfold V; rw [sub] at g0; linarith
  · exfalso
    have z := (integral_eq_zero_iff_of_nonneg nn ((V_int Γ₀).sub (V_int B))).1 g0.symm
    refine no_binary h0 h1 B hP ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 z] with θ h hθ
    have h : exp θ * (1 - dflt e Γ₀ θ) - exp θ * (1 - dflt e B θ) = 0 :=
      h ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [Γ₀_dflt h0 h1, if_pos hθ.1] at h
    have : exp θ * dflt e B θ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (exp_pos θ).ne'

lemma ii_aux {q d x : ℝ} (hd : 0 < d) (h0 : 0 ≤ e) (h1 : e ≤ 1/100) (hq : 1/50 ≤ q)
    (hq1 : q ≤ 1) : (q + e*d) * g 10 x + (1 - (q + e*d)) * g (-10) x <
      exp d * (q * g 10 x + (1-q) * g (-10) x) := by
  have a := g_pos 10 x; have b := g_pos (-10) x
  have P : 0 < q * g 10 x + (1-q) * g (-10) x :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) a) (mul_nonneg (by linarith) b.le)
  have E := mul_le_mul_of_nonneg_right (add_one_le_exp d) P.le
  have l : e*d*g 10 x < d*(q * g 10 x + (1-q) * g (-10) x) := by
    have : e * g 10 x < q * g 10 x + (1-q) * g (-10) x := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1-q) b.le, mul_pos (by linarith : 0 < q-e) a]
    nlinarith [mul_lt_mul_of_pos_left this hd]
  nlinarith [mul_nonneg (mul_nonneg h0 hd.le) b.le]
include h0 h1 in
/-- Condition M*(ii*), for each `y`: the policymaker's gain grows faster in `θ` than the density.
(Where the regime falls the agents' loss is the constant `51/100` and cancels.) -/
theorem Mii {θ₀ θ₁ : ℝ} (a : 0 ≤ θ₀) (h : θ₀ < θ₁) (b : θ₁ ≤ 1) (x y) :
    p e x θ₁ y / p e x θ₀ y < exp θ₁ / exp θ₀ := by
  have m : θ₀ ∈ Icc (-1:ℝ) 2 := ⟨by linarith, by linarith⟩
  have q0 : 1/50 ≤ q e θ₀ y := by
    have := mul_nonneg h0 a
    cases y <;> simp [q] <;> linarith
  have := ii_aux (e := e) (x := x) (sub_pos.2 h) h0 h1 q0 (q_in h0 h1 y m).2.le
  rw [div_lt_iff₀ (p_pos h0 h1 x y m), ← exp_sub]
  have e1 : q e θ₁ y = q e θ₀ y + e*(θ₁-θ₀) := by unfold q; ring
  unfold p; rw [e1]; exact this
include h0 h1 in
/-- Condition M*(ii*) with the density of the signal given `θ` alone. -/
theorem Mii' {θ₀ θ₁ : ℝ} (a : 0 ≤ θ₀) (h : θ₀ < θ₁) (b : θ₁ ≤ 1) (x) :
    pm e x θ₁ < exp (θ₁ - θ₀) * pm e x θ₀ := by
  have e1 : ∀ θ, pm e x θ = (1/2 + e*θ) * g 10 x + (1 - (1/2 + e*θ)) * g (-10) x :=
    fun θ => by simp [pm, p, q]; ring
  have := ii_aux (e := e) (x := x) (q := 1/2 + e*θ₀) (sub_pos.2 h) h0 h1
    (by nlinarith [mul_nonneg h0 a]) (by nlinarith)
  rw [e1, e1, show 1/2 + e*θ₁ = 1/2 + e*θ₀ + e*(θ₁-θ₀) by ring]; exact this
end
end IP
#print axioms IP.footnote29_false
#print axioms IP.p_lsm
#print axioms IP.pm_lsm
#print axioms IP.FB
#print axioms IP.p_pos
#print axioms IP.A_univ
#print axioms IP.footnote29_false'
#print axioms IP.Mii
#print axioms IP.Mii'
#print axioms IP.p_smooth
