import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A pure Nash equilibrium that is not strict can be the limit of play by exponential weights

M. D'Andrea, F. Gensbittel, J. Renault, "Games played by Exponential Weights Algorithms" (arXiv 2407.06676v2),
ask in Section 7, question 1: are all limits of exponential weights processes equilibria with equalizing
payoffs that have maximal support, and "in particular, can a pure, but not strict, Nash equilibrium be a limit
of a EW process?" The theorem `nonstrict_limit` at the end answers with one game of four players with two
actions each: yes, a pure equilibrium that is not strict can be a limit, and its support need not be maximal.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

set_option linter.unusedSectionVars false

noncomputable section
namespace EWLimits

/-! ### Games and the exponential weights process -/

section general
variable {N : Type} [Fintype N] [DecidableEq N] {A : N → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The weight of the action `a` of player `i` after the history `h` of `t` stages: the starting weight times
`exp (η i · payoff that a would have earned against the actions played by the others)`. -/
def weight (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ) {t : ℕ}
    (h : Fin t → ∀ i, A i) (i : N) (a : A i) : ℝ :=
  w0 i a * Real.exp (∑ s, η i * u i (Function.update (h s) i a))

/-- The mixed action of player `i` at the next stage: weights divided by their sum. -/
def mixed (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ) {t : ℕ}
    (h : Fin t → ∀ i, A i) (i : N) (a : A i) : ℝ :=
  weight u η w0 h i a / ∑ b, weight u η w0 h i b

/-- `X 0, X 1, ...` are the action profiles played when every player uses exponential weights: given the
history, the players draw their actions independently from their mixed actions. -/
def IsEW (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ∀ i, A i) : Prop :=
  (∀ t b, MeasurableSet {ω | X t ω = b}) ∧
  ∀ (t : ℕ) (h : Fin t → ∀ i, A i) (b : ∀ i, A i),
    μ {ω | (∀ s : Fin t, X s ω = h s) ∧ X t ω = b}
      = ENNReal.ofReal (∏ i, mixed u η w0 h i (b i)) * μ {ω | ∀ s : Fin t, X s ω = h s}

/-- The mixed action profile of stage `t`. -/
def play (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ) {Ω : Type}
    (X : ℕ → Ω → ∀ i, A i) (t : ℕ) (ω : Ω) (i : N) (a : A i) : ℝ :=
  mixed u η w0 (fun s : Fin t => X s ω) i a

/-- A profile of mixed actions. -/
def IsMixed (q : ∀ i, A i → ℝ) : Prop := (∀ i a, 0 ≤ q i a) ∧ ∀ i, ∑ a, q i a = 1

/-- Expected payoff of player `i` when the players mix independently. -/
def EU (u : N → (∀ i, A i) → ℝ) (i : N) (q : ∀ i, A i → ℝ) : ℝ :=
  ∑ b : ∀ i, A i, (∏ l, q l (b l)) * u i b

/-- The mixed action that puts all weight on `a`. -/
def pureAct {i : N} (a : A i) : A i → ℝ := fun b => if b = a then 1 else 0

/-- Nash equilibrium: no player gains by going over to a pure action. -/
def IsNash (u : N → (∀ i, A i) → ℝ) (q : ∀ i, A i → ℝ) : Prop :=
  IsMixed q ∧ ∀ i (a : A i), EU u i (Function.update q i (pureAct a)) ≤ EU u i q

/-- Nash equilibrium with equalizing payoffs (NEEP): against every profile of the others that has positive
probability, all actions that a player uses with positive probability earn the same. -/
def IsNEEP (u : N → (∀ i, A i) → ℝ) (q : ∀ i, A i → ℝ) : Prop :=
  IsNash u q ∧ ∀ i (a a' : A i) (b : ∀ i, A i), 0 < q i a → 0 < q i a' → (∀ l, l ≠ i → 0 < q l (b l)) →
    u i (Function.update b i a) = u i (Function.update b i a')

/-- A strict equilibrium in pure actions: every change of one player's action costs that player something. -/
def IsStrict (u : N → (∀ i, A i) → ℝ) (x : ∀ i, A i) : Prop :=
  ∀ i (a : A i), a ≠ x i → u i (Function.update x i a) < u i x

lemma mixed_nonneg (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ)
    (hw : ∀ i a, 0 < w0 i a) {t : ℕ} (h : Fin t → ∀ i, A i) (i : N) (a : A i) :
    0 ≤ mixed u η w0 h i a :=
  div_nonneg (mul_pos (hw i a) (Real.exp_pos _)).le
    (Finset.sum_nonneg fun b _ => (mul_pos (hw i b) (Real.exp_pos _)).le)

lemma mixed_sum (u : N → (∀ i, A i) → ℝ) (η : N → ℝ) (w0 : ∀ i, A i → ℝ)
    (hw : ∀ i a, 0 < w0 i a) {t : ℕ} (h : Fin t → ∀ i, A i) (i : N) [Nonempty (A i)] :
    ∑ a, mixed u η w0 h i a = 1 := by
  unfold mixed
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun b _ => mul_pos (hw i b) (Real.exp_pos _))
    Finset.univ_nonempty).ne'

end general

/-! ### Processes with finitely many values and their history -/

section process
variable {P : Type} [Fintype P] [DecidableEq P] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → P}

/-- The history of the first `t` stages. -/
def hist (X : ℕ → Ω → P) (t : ℕ) (ω : Ω) : Fin t → P := fun s => X s ω

lemma meas_fin {E : Type} [Fintype E] {Y : Ω → E} (hY : ∀ e, MeasurableSet {ω | Y ω = e}) :
    @Measurable Ω E mΩ ⊤ Y := by
  intro B _
  have : Y ⁻¹' B = ⋃ e ∈ B, {ω | Y ω = e} := by ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable B) fun e _ => hY e

lemma meas_hist (hX : ∀ t b, MeasurableSet {ω | X t ω = b}) (t : ℕ) (h : Fin t → P) :
    MeasurableSet {ω | hist X t ω = h} := by
  have : {ω | hist X t ω = h} = ⋂ s : Fin t, {ω | X s ω = h s} := by
    ext ω; simp [hist, funext_iff]
  rw [this]; exact MeasurableSet.iInter fun s => hX s (h s)

/-- What is known before stage `t`. -/
def filt (hX : ∀ t b, MeasurableSet {ω | X t ω = b}) : Filtration ℕ mΩ where
  seq t := MeasurableSpace.comap (hist X t) ⊤
  mono' := by
    intro s t hst A hA
    obtain ⟨B, -, rfl⟩ := hA
    refine ⟨{h | (fun k : Fin s => h (Fin.castLE hst k)) ∈ B}, trivial, ?_⟩
    ext ω; rfl
  le' := by
    intro t A hA
    obtain ⟨B, -, rfl⟩ := hA
    exact meas_fin (meas_hist hX t) (by trivial)

lemma integral_fin {E : Type} [Fintype E] [DecidableEq E] {Y : Ω → E}
    (hY : ∀ e, MeasurableSet {ω | Y ω = e}) (φ : E → ℝ) :
    Integrable (fun ω => φ (Y ω)) μ ∧ ∫ ω, φ (Y ω) ∂μ = ∑ e, φ e * μ.real {ω | Y ω = e} := by
  have e : (fun ω => φ (Y ω)) = fun ω => ∑ e, {ω | Y ω = e}.indicator (fun _ => φ e) ω := by
    funext ω
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro b _ hb; exact Set.indicator_of_notMem (fun h => hb (Eq.symm h)) _
    · simp
  have hi : ∀ e ∈ (Finset.univ : Finset E), Integrable ({ω | Y ω = e}.indicator fun _ => φ e) μ :=
    fun e _ => (integrable_const _).indicator (hY e)
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_indicator_const _ (hY e), smul_eq_mul, mul_comm]

/-- The conditional mean of a function of the history and of the next profile. -/
lemma condExp_next (hX : ∀ t b, MeasurableSet {ω | X t ω = b}) {t : ℕ} {π : (Fin t → P) → P → ℝ}
    (hπ : ∀ h b, 0 ≤ π h b)
    (hlaw : ∀ h b, μ {ω | hist X t ω = h ∧ X t ω = b}
      = ENNReal.ofReal (π h b) * μ {ω | hist X t ω = h}) (g : (Fin t → P) → P → ℝ) :
    μ[fun ω => g (hist X t ω) (X t ω) | filt hX t] =ᵐ[μ]
      fun ω => ∑ b, π (hist X t ω) b * g (hist X t ω) b := by
  have hYm : ∀ e : (Fin t → P) × P, MeasurableSet {ω | (hist X t ω, X t ω) = e} := by
    intro e
    have : {ω | (hist X t ω, X t ω) = e} = {ω | hist X t ω = e.1} ∩ {ω | X t ω = e.2} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]; exact (meas_hist hX t _).inter (hX t _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((filt hX).le t)
    (integral_fin (μ := μ) hYm (fun e => g e.1 e.2)).1 ?_ ?_ ?_
  · intro s _ _
    exact (integral_fin (μ := μ) (meas_hist hX t) (fun h => ∑ b, π h b * g h b)).1.integrableOn
  · intro s hs _
    obtain ⟨B, -, rfl⟩ := hs
    classical
    have hB : MeasurableSet (hist X t ⁻¹' B) := meas_fin (meas_hist hX t) (by trivial)
    rw [← integral_indicator hB, ← integral_indicator hB]
    have e1 : (hist X t ⁻¹' B).indicator (fun ω => ∑ b, π (hist X t ω) b * g (hist X t ω) b)
        = fun ω => (fun h => if h ∈ B then ∑ b, π h b * g h b else 0) (hist X t ω) := by
      funext ω; by_cases h : hist X t ω ∈ B <;> simp [Set.indicator, h]
    have e2 : (hist X t ⁻¹' B).indicator (fun ω => g (hist X t ω) (X t ω))
        = fun ω => (fun e : (Fin t → P) × P => if e.1 ∈ B then g e.1 e.2 else 0)
          (hist X t ω, X t ω) := by
      funext ω; by_cases h : hist X t ω ∈ B <;> simp [Set.indicator, h]
    rw [e1, e2, (integral_fin (meas_hist hX t) _).2, (integral_fin hYm _).2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h ∈ B
    · simp only [hh, ite_true]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : μ.real {ω | (hist X t ω, X t ω) = (h, b)} = π h b * μ.real {ω | hist X t ω = h} := by
        simp only [Prod.mk.injEq, Measure.real, hlaw h b]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ h b)]
      rw [this]; ring
    · simp [hh]
  · refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    intro C _
    exact ⟨{h | (∑ b, π h b * g h b) ∈ C}, trivial, rfl⟩

end process

/-! ### The game -/

/-- `G i l`: what the action `true` of player `l` adds to the payoff of the action `true` of player `i`.
Players 0, 1, 2 stand in a ring: each one's `true` helps the next (+1/2) and hurts the one before (-2).
Player 3 is hurt by the `true` of each of them and affects nobody. -/
def G : Fin 4 → Fin 4 → ℝ :=
  ![![0, -2, 1/2, 0], ![1/2, 0, -2, 0], ![-2, 1/2, 0, 0], ![-2, -2, -2, 0]]

/-- Every player has two actions, `false` and `true`. -/
abbrev Act : Fin 4 → Type := fun _ => Bool

/-- The payoffs: `false` always earns 0; `true` earns the sum of the effects of the players who play `true`. -/
def pay (i : Fin 4) (b : ∀ i, Act i) : ℝ := if b i = true then ∑ l, (if b l = true then G i l else 0) else 0

/-- Starting weights: 24 for `false` and 1 for `true`. -/
def start (i : Fin 4) (a : Act i) : ℝ := if a = true then 1 else 24

/-- All learning rates are 1. -/
def rate : Fin 4 → ℝ := fun _ => 1

lemma start_pos : ∀ i a, 0 < start i a := by intro i a; unfold start; split_ifs <;> norm_num

lemma G_diag (i : Fin 4) : G i i = 0 := by fin_cases i <;> rfl

/-- The weight of `true` over the weight of `false`. -/
def R {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) : ℝ :=
  Real.exp (∑ s, ∑ l, if h s l = true then G i l else 0) / 24

lemma R_pos {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) : 0 < R h i := by unfold R; positivity

lemma w_false {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) :
    weight pay rate start h i false = 24 := by simp [weight, start, pay]

lemma w_true {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) :
    weight pay rate start h i true = 24 * R h i := by
  have : ∀ s, pay i (Function.update (h s) i true) = ∑ l, if h s l = true then G i l else 0 := by
    intro s
    unfold pay
    rw [ite_eq_left (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst hl; simp [G_diag]
    · rw [Function.update_of_ne hl]
  simp only [weight, start, rate, this, R, ite_true, one_mul]
  ring

lemma m_true {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) :
    mixed pay rate start h i true = R h i / (1 + R h i) := by
  have := R_pos h i
  unfold mixed
  rw [Fintype.sum_bool, w_false, w_true]; field_simp; ring

lemma m_false {t : ℕ} (h : Fin t → ∀ i, Act i) (i : Fin 4) :
    mixed pay rate start h i false = 1 / (1 + R h i) := by
  have := R_pos h i
  unfold mixed
  rw [Fintype.sum_bool, w_false, w_true]; field_simp; ring

/-- The factor by which the profile `b` changes the ratio of player `i`. -/
def fac (i : Fin 4) (b : ∀ i, Act i) : ℝ := ∏ l, if b l = true then Real.exp (G i l) else 1

lemma R_step {t : ℕ} (h : Fin (t + 1) → ∀ i, Act i) (i : Fin 4) :
    R h i = R (fun s : Fin t => h s.castSucc) i * fac i (h (Fin.last t)) := by
  have : fac i (h (Fin.last t)) = Real.exp (∑ l, if h (Fin.last t) l = true then G i l else 0) := by
    rw [Real.exp_sum]; unfold fac
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  unfold R
  rw [Fin.sum_univ_castSucc, Real.exp_add, this]; ring

/-- Independent draws: the mean of a product is the product of the means. -/
lemma sum_prod (p f : ∀ l : Fin 4, Act l → ℝ) :
    ∑ b : ∀ i, Act i, (∏ l, p l (b l)) * ∏ l, f l (b l)
      = ∏ l, (p l false * f l false + p l true * f l true) := by
  simp_rw [← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun l : Fin 4 => (Finset.univ : Finset (Act l)))
    (fun l a => p l a * f l a)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl fun l _ => by rw [Fintype.sum_bool]; ring

lemma a_bound : Real.exp (1/2) ≤ 1.6488 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1/2)]

lemma b_bound : Real.exp (-2) ≤ 0.1354 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : (7.389 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith [Real.exp_pos (-2)]

/-- The sum of the three ratios falls on average as long as it is at most 1/4. -/
lemma drift {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z ≤ 1/4)
    (ha1 : 1 ≤ a) (ha : a ≤ 1.6488) (hb : b ≤ 0.1354) (_hb0 : 0 < b) :
    x * ((1 / (1 + z) + z / (1 + z) * a) * (1 / (1 + y) + y / (1 + y) * b))
      + y * ((1 / (1 + x) + x / (1 + x) * a) * (1 / (1 + z) + z / (1 + z) * b))
      + z * ((1 / (1 + y) + y / (1 + y) * a) * (1 / (1 + x) + x / (1 + x) * b))
      + 1/25 * (x * y + y * z + z * x) ≤ x + y + z := by
  have key : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u + v + w ≤ 1/4 →
      u * ((1 / (1 + w) + w / (1 + w) * a) * (1 / (1 + v) + v / (1 + v) * b))
        ≤ u + 0.6488 * (u * w) - 0.69168 * (u * v) := by
    intro u v w hu hv hw hs
    have e1 : 1 / (1 + w) + w / (1 + w) * a = 1 + w / (1 + w) * (a - 1) := by field_simp; ring
    have e2 : 1 / (1 + v) + v / (1 + v) * b = 1 - v / (1 + v) * (1 - b) := by field_simp; ring
    have h1 : w / (1 + w) ≤ w := div_le_self hw.le (by linarith)
    have h2 : 0.8 * v ≤ v / (1 + v) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have h3 : 0 ≤ w / (1 + w) := by positivity
    have h4 : 0 ≤ v / (1 + v) := by positivity
    rw [e1, e2]
    generalize w / (1 + w) = p at *
    generalize v / (1 + v) = q at *
    have h5 : p * (a - 1) ≤ 0.6488 * w := by nlinarith
    have h6 : 0.69168 * v ≤ q * (1 - b) := by nlinarith
    have h7 : 0 ≤ p * (a - 1) := mul_nonneg h3 (by linarith)
    have h8 : (1 + p * (a - 1)) * (1 - q * (1 - b)) ≤ 1 + 0.6488 * w - 0.69168 * v := by nlinarith
    calc _ ≤ u * (1 + 0.6488 * w - 0.69168 * v) := mul_le_mul_of_nonneg_left h8 hu.le
      _ = _ := by ring
  have k1 := key x y z hx hy hz hs
  have k2 := key y z x hy hz hx (by linarith)
  have k3 := key z x y hz hx hy (by linarith)
  nlinarith [mul_pos hx hy, mul_pos hy hz, mul_pos hz hx]

/-- The sum of the three ratios of the ring. -/
def S {t : ℕ} (h : Fin t → ∀ i, Act i) : ℝ := R h 0 + R h 1 + R h 2

/-- The sum of the products of two ratios of the ring. -/
def Q {t : ℕ} (h : Fin t → ∀ i, Act i) : ℝ := R h 0 * R h 1 + R h 1 * R h 2 + R h 2 * R h 0

/-- The sum, stopped when it first exceeds 1/4, and the products added up until then. -/
def Zc : (t : ℕ) → (Fin t → ∀ i, Act i) → ℝ × ℝ
  | 0, h => (S h, 0)
  | t + 1, h => if (Zc t fun s => h s.castSucc).1 ≤ 1/4 then
      (S h, (Zc t fun s => h s.castSucc).2 + 1/25 * Q fun s : Fin t => h s.castSucc)
      else Zc t fun s => h s.castSucc

lemma Zc_succ (t : ℕ) (h : Fin (t + 1) → ∀ i, Act i) : Zc (t + 1) h =
    if (Zc t fun s => h s.castSucc).1 ≤ 1/4 then
      (S h, (Zc t fun s => h s.castSucc).2 + 1/25 * Q fun s : Fin t => h s.castSucc)
      else Zc t fun s => h s.castSucc := rfl

lemma S_pos {t : ℕ} (h : Fin t → ∀ i, Act i) : 0 < S h := by
  have := R_pos h; unfold S; linarith [this 0, this 1, this 2]

lemma Q_pos {t : ℕ} (h : Fin t → ∀ i, Act i) : 0 < Q h := by
  have := R_pos h
  unfold Q
  linarith [mul_pos (this 0) (this 1), mul_pos (this 1) (this 2), mul_pos (this 2) (this 0)]

lemma Zc_nonneg : ∀ (t : ℕ) (h : Fin t → ∀ i, Act i), 0 < (Zc t h).1 ∧ 0 ≤ (Zc t h).2
  | 0, h => ⟨S_pos h, le_rfl⟩
  | t + 1, h => by
    have ih := Zc_nonneg t fun s => h s.castSucc
    unfold Zc
    split_ifs
    · exact ⟨S_pos h, by have := Q_pos fun s : Fin t => h s.castSucc; simp only; linarith [ih.2]⟩
    · exact ih

lemma Zc_eq : ∀ (t : ℕ) (h : Fin t → ∀ i, Act i), (Zc t h).1 ≤ 1/4 → (Zc t h).1 = S h
  | 0, h => fun _ => rfl
  | t + 1, h => by
    intro hz
    unfold Zc at hz ⊢
    split_ifs with h1
    · rfl
    · rw [ite_eq_right h1] at hz; exact absurd hz h1

/-- One step of the supermartingale. -/
lemma step_le {t : ℕ} (h : Fin t → ∀ i, Act i) :
    ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) *
      ((Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).1
        + (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).2) ≤ (Zc t h).1 + (Zc t h).2 := by
  have hinit : ∀ b : ∀ i, Act i, (fun s : Fin t => (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i) s.castSucc) = h := by
    intro b; funext s; simp
  have h1 : ∑ b : ∀ i, Act i, ∏ l, mixed pay rate start h l (b l) = 1 := by
    have := sum_prod (fun l => mixed pay rate start h l) (fun _ _ => 1)
    simp only [Finset.prod_const_one, mul_one] at this
    rw [this]
    refine Finset.prod_eq_one fun l _ => ?_
    have := R_pos h l
    rw [m_true, m_false]; field_simp
  by_cases hz : (Zc t h).1 ≤ 1/4
  · have e : ∀ b : ∀ i, Act i, (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).1
        + (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).2
        = (R h 0 * fac 0 b + R h 1 * fac 1 b + R h 2 * fac 2 b) + ((Zc t h).2 + 1/25 * Q h) := by
      intro b
      rw [Zc_succ, hinit b, ite_eq_left hz]
      simp only [S, R_step (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i), hinit b, Fin.snoc_last]
    have hf : ∀ i, ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) * fac i b
        = ∏ l, (1 / (1 + R h l) + R h l / (1 + R h l) * Real.exp (G i l)) := by
      intro i
      have := sum_prod (fun l => mixed pay rate start h l)
        (fun l a => if a = true then Real.exp (G i l) else 1)
      unfold fac; rw [this]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [m_true, m_false]; simp
    have e2 : ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) *
        ((R h 0 * fac 0 b + R h 1 * fac 1 b + R h 2 * fac 2 b) + ((Zc t h).2 + 1/25 * Q h))
        = R h 0 * ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) * fac 0 b
        + R h 1 * ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) * fac 1 b
        + R h 2 * ∑ b : ∀ i, Act i, (∏ l, mixed pay rate start h l (b l)) * fac 2 b
        + ((Zc t h).2 + 1/25 * Q h) * ∑ b : ∀ i, Act i, ∏ l, mixed pay rate start h l (b l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hS := Zc_eq t h hz
    simp_rw [e]
    rw [e2, h1, hf, hf, hf, hS]
    rw [hS] at hz
    have one : ∀ l, 1 / (1 + R h l) + R h l / (1 + R h l) = 1 := fun l => by
      have := R_pos h l; field_simp
    have hd := drift (R_pos h 0) (R_pos h 1) (R_pos h 2) hz (Real.one_le_exp (by norm_num))
      a_bound b_bound (Real.exp_pos _)
    simp only [Fin.prod_univ_four, G, Matrix.cons_val, Real.exp_zero, mul_one, one]
    unfold S Q
    nlinarith [hd]
  · have e : ∀ b : ∀ i, Act i, (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)) = Zc t h := by
      intro b
      rw [Zc_succ, hinit b, ite_eq_right hz]
    simp_rw [e]
    rw [← Finset.sum_mul, h1, one_mul]

/-! ### One path -/

/-- In the ring: if one ratio stays away from zero and its products with the two others can be summed, there
is a contradiction, because the action `true` of this player then lets the next ratio grow for ever. -/
lemma ring_step {x y z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hy : ∀ t, 0 < y t) (hz : ∀ t, 0 < z t)
    (hx : ∀ᶠ t in atTop, δ ≤ x t)
    (hxy : Summable fun t => x t * y t) (hzx : Summable fun t => z t * x t)
    (hstep : Summable z → ∀ᶠ t in atTop, y t ≤ y (t + 1)) : False := by
  have sm : ∀ w : ℕ → ℝ, (∀ t, 0 < w t) → Summable (fun t => x t * w t) → Summable w := by
    intro w hw hs
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left δ⁻¹) ?_
    filter_upwards [hx] with t ht
    rw [Real.norm_of_nonneg (hw t).le, ← mul_assoc]
    have : 1 ≤ δ⁻¹ * x t := by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    nlinarith [hw t]
  have sy := sm y hy hxy
  have sz := sm z hz (by simpa only [mul_comm] using hzx)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hstep sz)
  have hge : ∀ n, y T ≤ y (T + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hT (T + n) (by omega))
  have h0 := sy.tendsto_atTop_zero
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (hy T)))
  have := hT' (T + T') (by omega)
  linarith [hge T']

/-- If the sum of three positive sequences has a positive limit, their products go to zero and no step
enlarges one of them more than twofold, then one of them stays away from zero. -/
lemma one_stays {r : Fin 3 → ℕ → ℝ} (hr : ∀ i t, 0 < r i t) {s : ℝ} (hs : 0 < s)
    (hS : Tendsto (fun t => r 0 t + r 1 t + r 2 t) atTop (𝓝 s))
    (hQ : Tendsto (fun t => r 0 t * r 1 t + r 1 t * r 2 t + r 2 t * r 0 t) atTop (𝓝 0))
    (h2 : ∀ i t, r i (t + 1) ≤ 2 * r i t) : ∃ i, ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ r i t := by
  by_contra hcon
  push Not at hcon
  have hδ : 0 < s / 10 := by positivity
  set δ := s / 10 with hδd
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hS.eventually (lt_mem_nhds (show 9 * δ < s by linarith))).and
    (hQ.eventually (gt_mem_nhds (show 0 < 7 * δ ^ 2 by positivity))))
  have keep : ∀ i t, T ≤ t → r i t < δ → r i (t + 1) < δ := by
    intro i t ht hlt
    by_contra hge
    push Not at hge
    obtain ⟨h1, h3⟩ := hT (t + 1) (by omega)
    have h4 := h2 i t
    have p0 := hr 0 (t + 1); have p1 := hr 1 (t + 1); have p2 := hr 2 (t + 1)
    fin_cases i
    · simp only [Fin.zero_eta] at *
      nlinarith [mul_pos p1 p2]
    · simp only [Fin.mk_one] at *
      nlinarith [mul_pos p2 p0]
    · simp only [Fin.reduceFinMk] at *
      nlinarith [mul_pos p0 p1]
  have small : ∀ i, ∀ᶠ t in atTop, r i t < δ := by
    intro i
    obtain ⟨t, ht, hlt⟩ := frequently_atTop.1 (hcon i δ hδ) T
    refine eventually_atTop.2 ⟨t, fun t' ht' => ?_⟩
    induction t', ht' using Nat.le_induction with
    | base => exact hlt
    | succ n hn ih => exact keep i n (ht.trans hn) ih
  obtain ⟨t, ⟨⟨h0, h1⟩, h3⟩, h4⟩ := (((small 0).and (small 1)).and (small 2) |>.and
    (eventually_ge_atTop T)).exists
  have := (hT t h4).1
  linarith

/-! ### The play of the game -/

section play
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ∀ i, Act i}

lemma law_hist (hX : IsEW pay rate start μ X) (t : ℕ) (h : Fin t → ∀ i, Act i) (b : ∀ i, Act i) :
    μ {ω | hist X t ω = h ∧ X t ω = b}
      = ENNReal.ofReal (∏ i, mixed pay rate start h i (b i)) * μ {ω | hist X t ω = h} := by
  have := hX.2 t h b
  simpa only [hist, funext_iff] using this

/-- The supermartingale along the play. -/
def M (X : ℕ → Ω → ∀ i, Act i) (t : ℕ) (ω : Ω) : ℝ := (Zc t (hist X t ω)).1 + (Zc t (hist X t ω)).2

lemma hist_snoc (t : ℕ) (ω : Ω) :
    hist X (t + 1) ω = (Fin.snoc (hist X t ω) (X t ω) : Fin (t + 1) → ∀ i, Act i) := by
  funext s
  refine Fin.lastCases ?_ (fun s => ?_) s
  · simp [hist]
  · simp [hist]

lemma M_super (hX : IsEW pay rate start μ X) : Supermartingale (M X) (filt hX.1) μ := by
  refine supermartingale_nat ?_ ?_ ?_
  · intro t
    refine Measurable.stronglyMeasurable ?_
    intro C _
    exact ⟨{h | (Zc t h).1 + (Zc t h).2 ∈ C}, trivial, rfl⟩
  · intro t
    exact (integral_fin (μ := μ) (meas_hist hX.1 t) (fun h => (Zc t h).1 + (Zc t h).2)).1
  · intro t
    have k := condExp_next hX.1 (t := t) (π := fun h b => ∏ i, mixed pay rate start h i (b i))
      (fun h b => Finset.prod_nonneg fun i _ => mixed_nonneg pay rate start start_pos h i (b i))
      (law_hist hX t) (fun h b => (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).1
        + (Zc (t + 1) (Fin.snoc h b : Fin (t + 1) → ∀ i, Act i)).2)
    have e : M X (t + 1) = fun ω => (Zc (t + 1) (Fin.snoc (hist X t ω) (X t ω) : Fin (t + 1) → ∀ i, Act i)).1
        + (Zc (t + 1) (Fin.snoc (hist X t ω) (X t ω) : Fin (t + 1) → ∀ i, Act i)).2 := by
      funext ω; unfold M; rw [hist_snoc]
    rw [e]
    filter_upwards [k] with ω hω
    rw [hω]
    exact step_le (hist X t ω)

lemma M_nonneg (t : ℕ) (ω : Ω) : 0 ≤ M X t ω := by
  have := Zc_nonneg t (hist X t ω); unfold M; linarith [this.1, this.2]

lemma M_int (hX : IsEW pay rate start μ X) (t : ℕ) : ∫ ω, M X t ω ∂μ ≤ 1/8 := by
  have h := (M_super hX).setIntegral_le (Nat.zero_le t) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  refine h.trans (le_of_eq ?_)
  have : M X 0 = fun _ => 1/8 := by
    funext ω; simp only [M, Zc, S, R]; norm_num
  rw [this]; simp

lemma M_conv (hX : IsEW pay rate start μ X) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun t => M X t ω) atTop (𝓝 c) := by
  have h := (M_super hX).neg
  have hb : ⨆ n, eLpNorm ((-(M X)) n) 1 μ < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun t => ?_ : _ ≤ ENNReal.ofReal (1/8)) ENNReal.ofReal_lt_top
    have e : eLpNorm ((-(M X)) t) 1 μ = eLpNorm (M X t) 1 μ := by
      rw [Pi.neg_apply, eLpNorm_neg]
    rw [e, eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((M_super hX).integrable t)]
    · refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [Real.norm_of_nonneg (M_nonneg _ _)]
      exact M_int hX t
    · exact ((M_super hX).integrable t).aestronglyMeasurable
  filter_upwards [h.exists_ae_tendsto_of_bdd hb] with ω ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  have := hc.neg
  simpa using this

/-- With probability at least 1/2 the sum of the ratios never exceeds 1/4. -/
lemma bad_le (hX : IsEW pay rate start μ X) :
    μ {ω | ∃ t, 1/4 < (Zc t (hist X t ω)).1} ≤ ENNReal.ofReal (1/2) := by
  have hmono : Monotone fun t => {ω | 1/4 < (Zc t (hist X t ω)).1} := by
    refine monotone_nat_of_le_succ fun t ω hω => ?_
    simp only [Set.mem_ofPred_eq] at *
    have e : (fun s : Fin t => hist X (t + 1) ω s.castSucc) = hist X t ω := rfl
    rw [Zc_succ, e, ite_eq_right (not_le.2 hω)]; exact hω
  have hU : {ω | ∃ t, 1/4 < (Zc t (hist X t ω)).1} = ⋃ t, {ω | 1/4 < (Zc t (hist X t ω)).1} := by
    ext ω; simp
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun t => ?_
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := M X t)
    (Eventually.of_forall fun ω => M_nonneg t ω) ((M_super hX).integrable t) (1/4)
  have h2 := M_int hX t
  calc μ {ω | 1/4 < (Zc t (hist X t ω)).1} ≤ μ {ω | 1/4 ≤ M X t ω} := by
        refine measure_mono fun ω hω => ?_
        have := (Zc_nonneg t (hist X t ω)).2
        simp only [Set.mem_ofPred_eq, M] at *; linarith
    _ = ENNReal.ofReal (μ.real {ω | 1/4 ≤ M X t ω}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- If the ratio of a player can be summed over time, the player plays `true` only finitely often. -/
lemma finitely_often (hX : IsEW pay rate start μ X) (j : Fin 4) :
    ∀ᵐ ω ∂μ, (Summable fun t => R (hist X t ω) j) → ∀ᶠ t in atTop, X t ω j = false := by
  let s : ℕ → Set Ω := fun n => match n with
    | 0 => ∅
    | n + 1 => {ω | X n ω j = true}
  have hs : ∀ n, MeasurableSet[filt hX.1 n] (s n) := by
    intro n
    cases n with
    | zero => exact ⟨∅, trivial, rfl⟩
    | succ n =>
      exact ⟨{h | h (Fin.last n) j = true}, trivial, rfl⟩
  have hc : ∀ k, (μ[(s (k + 1)).indicator (1 : Ω → ℝ) | filt hX.1 k]) =ᵐ[μ]
      fun ω => R (hist X k ω) j / (1 + R (hist X k ω) j) := by
    intro k
    have k1 := condExp_next hX.1 (t := k) (π := fun h b => ∏ i, mixed pay rate start h i (b i))
      (fun h b => Finset.prod_nonneg fun i _ => mixed_nonneg pay rate start start_pos h i (b i))
      (law_hist hX k) (fun _ b => if b j = true then (1 : ℝ) else 0)
    have e : (s (k + 1)).indicator (1 : Ω → ℝ) = fun ω => if X k ω j = true then (1 : ℝ) else 0 := by
      funext ω; by_cases h : X k ω j = true <;> simp [s, Set.indicator, h]
    rw [e]
    refine k1.trans ?_
    refine Eventually.of_forall fun ω => ?_
    have e2 : ∀ b : ∀ i, Act i, (if b j = true then (1 : ℝ) else 0)
        = ∏ l, (if l = j then (if b l = true then (1 : ℝ) else 0) else 1) := by
      intro b; rw [Finset.prod_ite_eq' Finset.univ j]; simp
    simp only [e2]
    rw [sum_prod (fun l => mixed pay rate start (hist X k ω) l)
      (fun l a => if l = j then (if a = true then (1 : ℝ) else 0) else 1),
      Finset.prod_eq_single j]
    · rw [m_true]; simp
    · intro l _ hl
      have := R_pos (hist X k ω) l
      rw [m_true, m_false]; simp only [hl, ite_false]; field_simp
    · simp
  filter_upwards [ae_mem_limsup_atTop_iff μ hs, ae_all_iff.2 hc] with ω h1 h2 hsum
  by_contra hcon
  replace hcon : ∃ᶠ t in atTop, ¬ X t ω j = false := fun h => hcon (h.mono fun _ => not_not.1)
  have hf : ω ∈ limsup s atTop := by
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro a
    obtain ⟨b, hb, hb2⟩ := frequently_atTop.1 hcon a
    exact ⟨b + 1, by omega, by simpa [s] using hb2⟩
  have ht := h1.1 hf
  simp_rw [h2] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (∑' t, R (hist X t ω) j))).exists
  have : ∑ k ∈ range n, R (hist X k ω) j / (1 + R (hist X k ω) j) ≤ ∑' t, R (hist X t ω) j :=
    (Finset.sum_le_sum fun k _ => by
      have := R_pos (hist X k ω) j
      exact div_le_self this.le (by linarith)).trans
    (hsum.sum_le_tsum _ fun k _ => (R_pos _ _).le)
  linarith

/-- The convergence, path by path. -/
lemma path (ω : Ω) (hgood : ∀ t, (Zc t (hist X t ω)).1 ≤ 1/4)
    (hM : ∃ c, Tendsto (fun t => M X t ω) atTop (𝓝 c))
    (hfin : ∀ j, (Summable fun t => R (hist X t ω) j) → ∀ᶠ t in atTop, X t ω j = false) :
    ∀ i, Tendsto (fun t => R (hist X t ω) i) atTop (𝓝 0) := by
  set r : Fin 4 → ℕ → ℝ := fun i t => R (hist X t ω) i with hr
  have rpos : ∀ i t, 0 < r i t := fun i t => R_pos _ _
  have hstep : ∀ i t, r i (t + 1) = r i t * fac i (X t ω) := fun i t => R_step (hist X (t + 1) ω) i
  have hC : ∀ t, (Zc t (hist X t ω)).2
      = ∑ k ∈ range t, 1/25 * (r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have e : (fun s : Fin t => hist X (t + 1) ω s.castSucc) = hist X t ω := rfl
      rw [Zc_succ, e, ite_eq_left (hgood t), Finset.sum_range_succ, ← ih]; rfl
  obtain ⟨c, hc⟩ := hM
  have hqpos : ∀ k, 0 ≤ 1/25 * (r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k) := fun k => by
    have := mul_pos (rpos 0 k) (rpos 1 k); have := mul_pos (rpos 1 k) (rpos 2 k)
    have := mul_pos (rpos 2 k) (rpos 0 k); positivity
  obtain ⟨B, hB⟩ := hc.bddAbove_range
  have hsumq : Summable fun k => 1/25 * (r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k) := by
    refine summable_of_sum_range_le (c := B) hqpos fun n => ?_
    rw [← hC n]
    have h1 := hB ⟨n, rfl⟩
    have h2 := (Zc_nonneg n (hist X n ω)).1
    simp only [M] at h1; linarith
  have hlim : Tendsto (fun t => r 0 t + r 1 t + r 2 t) atTop
      (𝓝 (c - ∑' k, 1/25 * (r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k))) := by
    refine (hc.sub hsumq.hasSum.tendsto_sum_nat).congr fun t => ?_
    rw [← hC t, M, add_sub_cancel_right, Zc_eq t _ (hgood t)]; rfl
  have sub : ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) →
      (∀ k, f k ≤ r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k) → Summable f := by
    intro f h0 h1
    refine Summable.of_nonneg_of_le h0 (fun k => ?_) (hsumq.mul_left 25)
    linarith [h1 k]
  have q01 : Summable fun k => r 0 k * r 1 k := sub _ (fun k => (mul_pos (rpos 0 k) (rpos 1 k)).le)
    fun k => by linarith [mul_pos (rpos 1 k) (rpos 2 k), mul_pos (rpos 2 k) (rpos 0 k)]
  have q12 : Summable fun k => r 1 k * r 2 k := sub _ (fun k => (mul_pos (rpos 1 k) (rpos 2 k)).le)
    fun k => by linarith [mul_pos (rpos 0 k) (rpos 1 k), mul_pos (rpos 2 k) (rpos 0 k)]
  have q20 : Summable fun k => r 2 k * r 0 k := sub _ (fun k => (mul_pos (rpos 2 k) (rpos 0 k)).le)
    fun k => by linarith [mul_pos (rpos 0 k) (rpos 1 k), mul_pos (rpos 1 k) (rpos 2 k)]
  have ha1 : 1 ≤ Real.exp (1/2) := Real.one_le_exp (by norm_num)
  have ha2 := a_bound
  have hb1 := b_bound
  have hb0 := Real.exp_pos (-2)
  have f0 : ∀ b : ∀ i, Act i, fac 0 b = (if b 1 = true then Real.exp (-2) else 1)
      * (if b 2 = true then Real.exp (1/2) else 1) := by
    intro b; simp [fac, Fin.prod_univ_four, G]
  have f1 : ∀ b : ∀ i, Act i, fac 1 b = (if b 0 = true then Real.exp (1/2) else 1)
      * (if b 2 = true then Real.exp (-2) else 1) := by
    intro b; simp [fac, Fin.prod_univ_four, G]
  have f2 : ∀ b : ∀ i, Act i, fac 2 b = (if b 0 = true then Real.exp (-2) else 1)
      * (if b 1 = true then Real.exp (1/2) else 1) := by
    intro b; simp [fac, Fin.prod_univ_four, G]
  have f3 : ∀ b : ∀ i, Act i, fac 3 b = (if b 0 = true then Real.exp (-2) else 1)
      * (if b 1 = true then Real.exp (-2) else 1) * (if b 2 = true then Real.exp (-2) else 1) := by
    intro b; simp [fac, Fin.prod_univ_four, G]
  have le2 : ∀ i : Fin 3, ∀ b, fac (Fin.castSucc i) b ≤ 2 := by
    intro i b
    fin_cases i
    · change fac 0 b ≤ 2; rw [f0]; split_ifs <;> nlinarith
    · change fac 1 b ≤ 2; rw [f1]; split_ifs <;> nlinarith
    · change fac 2 b ≤ 2; rw [f2]; split_ifs <;> nlinarith
  have hs0 : c - ∑' k, 1/25 * (r 0 k * r 1 k + r 1 k * r 2 k + r 2 k * r 0 k) = 0 := by
    by_contra hne
    have hnn := ge_of_tendsto' hlim fun t => (add_pos (add_pos (rpos 0 t) (rpos 1 t)) (rpos 2 t)).le
    have hpos := lt_of_le_of_ne hnn (Ne.symm hne)
    have hq0 := (hsumq.mul_left 25).tendsto_atTop_zero
    obtain ⟨i, δ, hδ, hi⟩ := one_stays (r := fun i : Fin 3 => r i.castSucc) (fun i t => rpos _ t)
      hpos hlim (hq0.congr fun t => by simp only [Fin.castSucc]; ring_nf; rfl) (fun i t => by
        rw [hstep]; nlinarith [le2 i (X t ω), rpos i.castSucc t])
    fin_cases i
    · refine ring_step hδ (rpos 1) (rpos 2) hi q01 q20 fun hz => ?_
      filter_upwards [hfin 2 hz] with t ht
      rw [hstep, f1, ht]
      have := rpos 1 t
      split_ifs <;> first | nlinarith | simp_all
    · refine ring_step hδ (rpos 2) (rpos 0) hi q12 q01 fun hz => ?_
      filter_upwards [hfin 0 hz] with t ht
      rw [hstep, f2, ht]
      have := rpos 2 t
      split_ifs <;> first | nlinarith | simp_all
    · refine ring_step hδ (rpos 0) (rpos 1) hi q20 q12 fun hz => ?_
      filter_upwards [hfin 1 hz] with t ht
      rw [hstep, f0, ht]
      have := rpos 0 t
      split_ifs <;> first | nlinarith | simp_all
  rw [hs0] at hlim
  have l0 : Tendsto (r 0) atTop (𝓝 0) := squeeze_zero (fun t => (rpos 0 t).le)
    (fun t => by linarith [rpos 1 t, rpos 2 t]) hlim
  have l1 : Tendsto (r 1) atTop (𝓝 0) := squeeze_zero (fun t => (rpos 1 t).le)
    (fun t => by linarith [rpos 0 t, rpos 2 t]) hlim
  have l2 : Tendsto (r 2) atTop (𝓝 0) := squeeze_zero (fun t => (rpos 2 t).le)
    (fun t => by linarith [rpos 0 t, rpos 1 t]) hlim
  -- somebody in the ring plays `true` again and again
  have often : ∃ᶠ t in atTop, ¬ (X t ω 1 = false ∧ X t ω 2 = false) := by
    intro hev
    simp only [not_not] at hev
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    have hge : ∀ n, r 0 T ≤ r 0 (T + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hT (T + n) (by omega)
        rw [← add_assoc, hstep, f0, this.1, this.2]; simpa using ih
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (l0.eventually (gt_mem_nhds (rpos 0 T)))
    have := hT' (T + T') (by omega)
    linarith [hge T']
  have f3le : ∀ b : ∀ i, Act i, fac 3 b ≤ 1 ∧ 0 < fac 3 b := by
    intro b; rw [f3]
    have h : ∀ b : Bool, 0 < (if b = true then Real.exp (-2) else 1) ∧
        (if b = true then Real.exp (-2) else 1) ≤ 1 := by
      intro b; cases b
      · simp
      · simp only [ite_true]; exact ⟨hb0, by linarith⟩
    refine ⟨mul_le_one₀ (mul_le_one₀ (h _).2 (h _).1.le (h _).2) (h _).1.le (h _).2, ?_⟩
    exact mul_pos (mul_pos (h _).1 (h _).1) (h _).1
  have anti : Antitone (r 3) := antitone_nat_of_succ_le fun t => by
    rw [hstep]; nlinarith [(f3le (X t ω)).1, rpos 3 t]
  have f3small : ∀ b : ∀ i, Act i, ¬ (b 1 = false ∧ b 2 = false) → fac 3 b ≤ 1/2 := by
    intro b hb; rw [f3]
    have e0 : (if b 0 = true then Real.exp (-2) else 1) ≤ 1 := by split_ifs <;> linarith
    have e0' : 0 < (if b 0 = true then Real.exp (-2) else 1) := by split_ifs <;> linarith
    generalize (if b 0 = true then Real.exp (-2) else 1) = w at *
    cases h1 : b 1 <;> cases h2 : b 2 <;> simp_all <;> nlinarith [mul_pos e0' hb0]
  have l3 : Tendsto (r 3) atTop (𝓝 0) := by
    have hl := tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨t, rfl⟩; exact (rpos 3 t).le⟩
    set L := ⨅ t, r 3 t
    have hLe : ∀ t, L ≤ r 3 t := fun t => anti.le_of_tendsto hl t
    have hL0 : 0 ≤ L := ge_of_tendsto' hl fun t => (rpos 3 t).le
    have : L = 0 := by
      by_contra hne
      have hLp := lt_of_le_of_ne hL0 (Ne.symm hne)
      obtain ⟨t, h1, h2⟩ := (often.and_eventually
        (hl.eventually (gt_mem_nhds (show L < 2 * L by linarith)))).exists
      have h3 := hLe (t + 1)
      rw [hstep] at h3
      nlinarith [f3small _ h1, rpos 3 t]
    rwa [this] at hl
  intro i
  fin_cases i
  · exact l0
  · exact l1
  · exact l2
  · exact l3

end play

/-! ### The process exists -/

/-- Exponential weights processes exist, for every finite game, all learning rates and all positive starting
weights. -/
theorem exists_EW {N : Type} [Fintype N] [DecidableEq N] {A : N → Type} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : N → (∀ i, A i) → ℝ) (η : N → ℝ)
    (w0 : ∀ i, A i → ℝ) (hw : ∀ i a, 0 < w0 i a) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ∀ i, A i),
      IsProbabilityMeasure μ ∧ IsEW u η w0 μ X := by
  classical
  let P : Type := ∀ i, A i
  let _ : MeasurableSpace P := ⊤
  have : DiscreteMeasurableSpace P := ⟨fun _ => trivial⟩
  have : Fintype P := inferInstanceAs (Fintype (∀ i, A i))
  let hh : (t : ℕ) → (Iic t → P) → Fin t → P := fun t x s =>
    x ⟨s + 1, Finset.mem_Iic.2 s.2⟩
  let m : (t : ℕ) → (Iic t → P) → Measure P := fun t x =>
    ∑ b : P, ENNReal.ofReal (∏ i, mixed u η w0 (hh t x) i (b i)) • Measure.dirac b
  have hm : ∀ t x, IsProbabilityMeasure (m t x) := by
    intro t x; constructor
    simp only [m, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun b _ => Finset.prod_nonneg fun i _ => mixed_nonneg u η w0 hw _ i (b i))]
    have := Finset.prod_univ_sum (fun i : N => (Finset.univ : Finset (A i)))
      (fun i a => mixed u η w0 (hh t x) i a)
    rw [Fintype.piFinset_univ] at this
    have h1 : ∑ b : P, ∏ i, mixed u η w0 (hh t x) i (b i) = 1 := by
      refine Eq.trans ?_ (this.symm.trans (Finset.prod_eq_one fun i _ => mixed_sum u η w0 hw _ i))
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    rw [h1, ENNReal.ofReal_one]
  let κ : (t : ℕ) → Kernel (Iic t → P) P := fun t => ⟨m t, measurable_of_countable _⟩
  have hκ : ∀ t, IsMarkovKernel (κ t) := fun t => ⟨fun x => hm t x⟩
  let d : P := fun i => Classical.arbitrary (A i)
  let μ : Measure (ℕ → P) := Kernel.trajMeasure (X := fun _ => P) (Measure.dirac d) κ
  refine ⟨ℕ → P, inferInstance, μ, fun t ω => ω (t + 1), inferInstance, ?_, ?_⟩
  · intro t b
    exact (measurable_pi_apply (X := fun _ : ℕ => P) (t + 1)) (measurableSet_singleton (b : P))
  · intro t h b
    have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => P) (μ₀ := Measure.dirac d) (κ := κ) (a := t)
    let B : Set (Iic t → P) := {x | hh t x = h}
    have hB : MeasurableSet B := (Set.to_countable B).measurableSet
    have hfr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => P) t) :=
      Preorder.measurable_frestrictLe t
    have hpair : Measurable fun x : ℕ → P => (Preorder.frestrictLe (π := fun _ => P) t x, x (t + 1)) :=
      hfr.prodMk (measurable_pi_apply _)
    have e1 : {ω : ℕ → P | (∀ s : Fin t, ω (s + 1) = h s) ∧ ω (t + 1) = b}
        = (fun x : ℕ → P => (Preorder.frestrictLe (π := fun _ => P) t x, x (t + 1))) ⁻¹' (B ×ˢ {b}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, B, funext_iff]
      rfl
    have e2 : {ω : ℕ → P | ∀ s : Fin t, ω (s + 1) = h s}
        = (Preorder.frestrictLe (π := fun _ : ℕ => P) t) ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, funext_iff]
      rfl
    change μ _ = _ * μ _
    rw [e1, e2, ← Measure.map_apply hpair (hB.prod (measurableSet_singleton b)),
      ← Measure.map_apply hfr hB, ← key, Measure.compProd_apply_prod hB (measurableSet_singleton b)]
    have e3 : ∀ x ∈ B, κ t x {b} = ENNReal.ofReal (∏ i, mixed u η w0 h i (b i)) := by
      intro x hx
      have hx' : hh t x = h := hx
      change m t x {b} = _
      simp only [m, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hx']
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        rw [Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_of_notMem (by simpa using hb'),
          mul_zero]
      · intro hb; exact absurd (by simp) hb
    rw [setLIntegral_congr_fun hB e3, setLIntegral_const]

/-! ### The equilibria -/

/-- The profile in which everybody plays `false`. -/
def rest : ∀ i, Act i := fun _ => false

/-- The same as a profile of mixed actions. -/
def restMixed : ∀ i, Act i → ℝ := fun _ => pureAct false

/-- Players 0, 1, 2 play `false`, player 3 plays each action with probability 1/2. -/
def larger : ∀ i, Act i → ℝ := fun i => if i = 3 then fun _ => 1/2 else pureAct false

lemma pay_zero (i : Fin 4) (b : ∀ i, Act i) (h : ∀ l, l ≠ i → l ≠ 3 → b l = false) : pay i b = 0 := by
  unfold pay
  split_ifs
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : l = i
    · subst h1; simp [G_diag]
    · by_cases h2 : l = 3
      · subst h2; fin_cases i <;> simp [G]
      · simp [h l h1 h2]
  · rfl

/-- When 0, 1, 2 play `false`, nobody earns anything, whatever one player changes. -/
lemma EU_zero (q : ∀ i, Act i → ℝ) (i : Fin 4) (hq : ∀ l, l ≠ i → l ≠ 3 → q l true = 0) :
    EU pay i q = 0 := by
  unfold EU
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : ∀ l, l ≠ i → l ≠ 3 → b l = false
  · rw [pay_zero i b h, mul_zero]
  · push Not at h
    obtain ⟨l, h1, h2, h3⟩ := h
    have h3' : b l = true := by simpa using h3
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h3']; exact hq l h1 h2), zero_mul]

lemma neep_of {q : ∀ i, Act i → ℝ} (hm : IsMixed q) (hq : ∀ l, l ≠ 3 → q l true = 0) :
    IsNEEP pay q := by
  refine ⟨⟨hm, fun i a => ?_⟩, ?_⟩
  · rw [EU_zero q i fun l _ h => hq l h, EU_zero _ i fun l h1 h2 => by
      rw [Function.update_of_ne h1]; exact hq l h2]
  · intro i a a' b _ _ hb
    have : ∀ c : Act i, pay i (Function.update b i c) = 0 := fun c => by
      refine pay_zero i _ fun l h1 h2 => ?_
      rw [Function.update_of_ne h1]
      cases h : b l
      · rfl
      · have := hb l h1; rw [h, hq l h2] at this; exact absurd this (lt_irrefl _)
    rw [this, this]

/-! ### The theorem -/

/-- **A pure Nash equilibrium that is not strict can be the limit of an exponential weights process, and so
can an equilibrium with equalizing payoffs that does not have maximal support.**

There is a finite game (four players with two actions each), learning rates (all 1) and positive starting
weights, and a pure action profile `x`, such that
* `x` is a Nash equilibrium with equalizing payoffs and is not strict;
* the support of `x` is strictly contained in the support of another Nash equilibrium with equalizing payoffs;
* in every exponential weights process with these data the mixed actions converge to `x` with positive
  probability; and such a process exists. -/
theorem nonstrict_limit :
    ∃ (u : Fin 4 → (∀ i, Act i) → ℝ) (η : Fin 4 → ℝ) (w0 : ∀ i, Act i → ℝ) (x : ∀ i, Act i),
      (∀ i, 0 < η i) ∧ (∀ i a, 0 < w0 i a) ∧
      IsNEEP u (fun i => pureAct (x i)) ∧ ¬ IsStrict u x ∧
      (∃ q, IsNEEP u q ∧ (∀ i, 0 < q i (x i)) ∧ ∃ i a, a ≠ x i ∧ 0 < q i a) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ∀ i, Act i),
        IsEW u η w0 μ X →
        0 < μ {ω | ∀ i a, Tendsto (fun t => play u η w0 X t ω i a) atTop
          (𝓝 (pureAct (i := i) (x i) a))}) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ∀ i, Act i),
        IsProbabilityMeasure μ ∧ IsEW u η w0 μ X := by
  refine ⟨pay, rate, start, rest, fun _ => one_pos, start_pos, ?_, ?_, ⟨larger, ?_, ?_, 3, true, ?_, ?_⟩,
    ?_, exists_EW pay rate start start_pos⟩
  · refine neep_of ⟨fun i a => ?_, fun i => ?_⟩ fun l _ => ?_
    · change (0 : ℝ) ≤ if a = rest i then 1 else 0
      split_ifs <;> norm_num
    · simp [pureAct, rest]
    · simp [pureAct, rest]
  · intro h
    have := h 0 true (by simp [rest])
    rw [pay_zero, pay_zero] at this
    · exact lt_irrefl _ this
    · intro l _ _; rfl
    · intro l h1 _; rw [Function.update_of_ne h1]; rfl
  · refine neep_of ⟨fun i a => ?_, fun i => ?_⟩ fun l hl => ?_
    · by_cases h : i = 3
      · simp [larger, h]
      · cases a <;> simp [larger, h, pureAct]
    · unfold larger; split_ifs
      · rw [Fintype.sum_bool]; norm_num
      · simp [pureAct]
    · simp [larger, hl, pureAct]
  · intro i; unfold larger; split_ifs
    · norm_num
    · simp [pureAct, rest]
  · simp [rest]
  · simp [larger]
  · intro Ω _ μ _ X hX
    by_contra h0
    have h0' := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have hae : ∀ᵐ ω ∂μ, ¬ ∀ i a, Tendsto (fun t => play pay rate start X t ω i a) atTop
        (𝓝 (pureAct (i := i) (rest i) a)) := by
      rw [ae_iff]; simpa using h0'
    have hbad : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ t, 1/4 < (Zc t (hist X t ω)).1} := by
      filter_upwards [hae, M_conv hX, ae_all_iff.2 fun j => finitely_often hX j] with ω h1 h2 h3
      by_contra hg
      simp only [not_exists, not_lt] at hg
      refine h1 fun i a => ?_
      have hr := path ω hg h2 h3 i
      have hpos : ∀ t, 0 < R (hist X t ω) i := fun t => R_pos _ _
      have hden : Tendsto (fun t => 1 + R (hist X t ω) i) atTop (𝓝 1) := by simpa using hr.const_add 1
      cases a
      · have e : ∀ t, play pay rate start X t ω i false = 1 / (1 + R (hist X t ω) i) :=
          fun t => m_false _ _
        simp only [e]
        have h5 : Tendsto (fun t => 1 / (1 + R (hist X t ω) i)) atTop (𝓝 (1 / 1)) :=
          tendsto_const_nhds.div hden one_ne_zero
        have h6 : pureAct (i := i) (rest i) false = 1 / 1 := by simp [pureAct, rest]
        rw [h6]; exact h5
      · have e : ∀ t, play pay rate start X t ω i true = R (hist X t ω) i / (1 + R (hist X t ω) i) :=
          fun t => m_true _ _
        simp only [e]
        have h5 : Tendsto (fun t => R (hist X t ω) i / (1 + R (hist X t ω) i)) atTop (𝓝 (0 / 1)) :=
          hr.div hden one_ne_zero
        have h6 : pureAct (i := i) (rest i) true = 0 / 1 := by simp [pureAct, rest]
        rw [h6]; exact h5
    have h1 : μ {ω | ∃ t, 1/4 < (Zc t (hist X t ω)).1} = 1 := by
      rw [← measure_univ (μ := μ)]; exact measure_congr (eventuallyEqSet_univ.2 hbad)
    have h2 := bad_le hX
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    norm_num at h2

end EWLimits

#print axioms EWLimits.nonstrict_limit
