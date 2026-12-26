import Mathlib

/-!
# Gromb and Vayanos (2002), uncertainty case: the equilibrium is not always unique

Source: D. Gromb and D. Vayanos, "Equilibrium and welfare in markets with financially constrained
arbitrageurs", JFE 66 (2002) 361-407, end of Section 3.2: "In the uncertainty case, we have not
shown existence or uniqueness of the equilibrium. In our numerical solutions, however, we have
always been able to find an equilibrium, and this equilibrium seems to be unique."

"The equilibrium is characterized by Eqs. (6), (11), (13), (14), and (16)-(19)." We write these
equations for T = 2, measure of arbitrageurs 1, news δ = ±1 with probability 1/2 (so δ̄ = 1), and a
supply shock u₁ with two values, and give one market with two equilibria.
-/

open Real

namespace GrombVayanos

noncomputable section

/-- `E exp(-α y δ)` for `δ = ±1` with probability 1/2. -/
def Eexp (α y : ℝ) : ℝ := (exp (-α * y * 1) + exp (-α * y * (-1))) / 2
/-- the inventory cost `f`, defined in the paper by `E exp(-α y δ) = exp (α f(y))` -/
def f (α y : ℝ) : ℝ := log (cosh (α * y)) / α
/-- its derivative -/
def f' (α y : ℝ) : ℝ := tanh (α * y)

lemma f_spec {α : ℝ} (hα : 0 < α) (y : ℝ) : Eexp α y = exp (α * f α y) := by
  have : α * f α y = log (cosh (α * y)) := by unfold f; field_simp
  rw [this, exp_log (cosh_pos _), cosh_eq, Eexp]; ring_nf

lemma f_deriv {α : ℝ} (hα : 0 < α) (y : ℝ) : HasDerivAt (f α) (f' α y) y := by
  have h1 : HasDerivAt (fun y => α * y) α y := by simpa using (hasDerivAt_id y).const_mul α
  have h2 := ((Real.hasDerivAt_cosh (α * y)).comp y h1).log (cosh_pos _).ne'
  have h3 := h2.div_const α
  refine h3.congr_deriv ?_
  simp only [f', tanh_eq_sinh_div_cosh, Function.comp]
  field_simp

/-- A market. State `true` / `false` are the two values of `u₁`, with probabilities `P`. -/
structure Market where
  α : ℝ
  w0 : ℝ
  u0 : ℝ
  u1 : Bool → ℝ
  P : Bool → ℝ
  /-- initial wealth of the A-investors -/
  wA : ℝ
  U : ℝ → ℝ
  U' : ℝ → ℝ

structure Market.Admissible (m : Market) : Prop where
  α_pos : 0 < m.α
  w0_pos : 0 < m.w0
  u0_pos : 0 < m.u0
  u1_pos : ∀ s, 0 < m.u1 s
  P_pos : ∀ s, 0 < m.P s
  P_sum : m.P true + m.P false = 1
  U_deriv : ∀ w, HasDerivAt m.U (m.U' w) w
  U'_pos : ∀ w, 0 < m.U' w
  U_concave : StrictConcaveOn ℝ Set.univ m.U

/-- risk premia and arbitrageurs' positions in periods 0 and 1 (`φ₂ = 0`) -/
structure Plan where
  φ0 : ℝ
  x0 : ℝ
  φ1 : Bool → ℝ
  x1 : Bool → ℝ

variable (m : Market) (e : Plan)

/-- (14) -/
def w1 (s : Bool) : ℝ := m.w0 + 2 * e.x0 * (e.φ0 - e.φ1 s)
/-- (10): return on period 1 wealth -/
def R1 (s : Bool) : ℝ := 1 / (1 - e.φ1 s)
/-- (13): marginal utility of the A-investors given `u₁`, with `y_t = -x_t` by (6) -/
def MA (s : Bool) : ℝ :=
  m.α * exp (-m.α * (m.wA + (-e.x0) * (e.φ0 - e.φ1 s) + (-e.x1 s) * e.φ1 s
    - f m.α (-e.x0 + m.u0) - f m.α (-e.x1 s + m.u1 s)))
/-- derivative of the arbitrageurs' expected utility in `x₀` -/
def dEU : ℝ := ∑ s, m.P s * (2 * (e.φ0 - e.φ1 s) * R1 e s * m.U' (w1 m e s * R1 e s))
/-- loss on the position `x₀` in state `s` with news `d` -/
def loss (s : Bool) (d : ℝ) : ℝ := 2 * (e.x0 * (-e.φ0 + e.φ1 s - d))

/-- The equilibrium equations of Section 3.2 for `T = 2`. -/
structure IsEquilibrium : Prop where
  /-- (11), by (2), (6): the period 1 risk premium -/
  period1_price : ∀ s, e.φ1 s = f' m.α (-e.x1 s + m.u1 s)
  /-- (11), by (4), (5): the arbitrageurs' period 1 position -/
  period1_position : ∀ s, (0 < e.φ1 s ∧ e.x1 s = w1 m e s / (2 * (1 - e.φ1 s))) ∨
    (e.φ1 s = 0 ∧ e.x1 s ≤ w1 m e s / (2 * (1 - e.φ1 s)))
  /-- (13) -/
  investors : ∑ s, m.P s * ((e.φ0 - e.φ1 s - f' m.α (-e.x0 + m.u0)) * MA m e s) = 0
  /-- (16) -/
  feasible : ∀ s, ∀ d ∈ ({1, -1} : Set ℝ), loss e s d ≤ m.w0
  /-- (17), (18), (19) -/
  arbitrageurs :
    (0 < dEU m e ∧ 0 < e.x0 ∧ ∃ s, ∃ d ∈ ({1, -1} : Set ℝ), loss e s d = m.w0) ∨
    (dEU m e = 0 ∧ ∀ s, ∀ d ∈ ({1, -1} : Set ℝ), loss e s d < m.w0) ∨
    (dEU m e < 0 ∧ e.x0 < 0 ∧ ∃ s, ∃ d ∈ ({1, -1} : Set ℝ), loss e s d = m.w0)

/-! ## A utility function with four prescribed marginal utilities -/

/-- falls from 1 (left of `a`) to 0 (right of `b`) -/
def ramp (a b w : ℝ) : ℝ := max 0 (min 1 ((b - w) / (b - a)))

lemma ramp_cont (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop
lemma ramp_anti {a b : ℝ} (h : a < b) : Antitone (ramp a b) := by
  intro x y hxy
  unfold ramp
  have : (b - y) / (b - a) ≤ (b - x) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact max_le_max le_rfl (min_le_min le_rfl this)
lemma ramp_nonneg (a b w : ℝ) : 0 ≤ ramp a b w := le_max_left _ _
lemma ramp_left {a b w : ℝ} (h : a < b) (hw : w ≤ a) : ramp a b w = 1 := by
  have : 1 ≤ (b - w) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp [ramp, min_eq_left this]
lemma ramp_right {a b w : ℝ} (h : a < b) (hw : b ≤ w) : ramp a b w = 0 := by
  have : (b - w) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans this)

theorem exists_utility {a b c d A B C D : ℝ} (h0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hAB : B < A) (hBC : C < B) (hCD : D < C) (hD : 0 < D) :
    ∃ U U' : ℝ → ℝ, (∀ w, HasDerivAt U (U' w) w) ∧ (∀ w, 0 < U' w) ∧
      StrictConcaveOn ℝ Set.univ U ∧ U' a = A ∧ U' b = B ∧ U' c = C ∧ U' d = D := by
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ A - B ∧ ε ≤ B - C ∧ ε ≤ C - D ∧ ε ≤ D :=
    ⟨min (min (A - B) (B - C)) (min (C - D) D),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hD),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have ex : ∀ w : ℝ, 0 < w → 0 < ε * exp (-w) ∧ ε * exp (-w) ≤ ε := fun w hw =>
    ⟨by positivity, mul_le_of_le_one_right hε.le (exp_le_one_iff.mpr (by linarith))⟩
  obtain ⟨a1, a2⟩ := ex a h0
  obtain ⟨b1, b2⟩ := ex b (by linarith)
  obtain ⟨c1, c2⟩ := ex c (by linarith)
  obtain ⟨d1, d2⟩ := ex d (by linarith)
  set kD := D - ε * exp (-d) with hkD
  set kC := C - ε * exp (-c) - kD with hkC
  set kB := B - ε * exp (-b) - (C - ε * exp (-c)) with hkB
  set kA := A - ε * exp (-a) - (B - ε * exp (-b)) with hkA
  have pD : 0 ≤ kD := by linarith
  have pC : 0 ≤ kC := by linarith
  have pB : 0 ≤ kB := by linarith
  have pA : 0 ≤ kA := by linarith
  set u : ℝ → ℝ := fun w => ε * exp (-w) + kD + kC * ramp c d w + kB * ramp b c w
    + kA * ramp a b w with hu
  have hc : Continuous u := by
    have := ramp_cont c d; have := ramp_cont b c; have := ramp_cont a b
    simp only [hu]; fun_prop
  have hpos : ∀ w, 0 < u w := fun w => by
    have e1 : 0 < ε * exp (-w) := by positivity
    have := mul_nonneg pC (ramp_nonneg c d w)
    have := mul_nonneg pB (ramp_nonneg b c w)
    have := mul_nonneg pA (ramp_nonneg a b w)
    simp only [hu]; linarith
  have hanti : StrictAnti u := by
    intro x y hxy
    have e1 : ε * exp (-y) < ε * exp (-x) :=
      mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) hε
    have := mul_le_mul_of_nonneg_left (ramp_anti hcd hxy.le) pC
    have := mul_le_mul_of_nonneg_left (ramp_anti hbc hxy.le) pB
    have := mul_le_mul_of_nonneg_left (ramp_anti hab hxy.le) pA
    simp only [hu]; linarith
  have hder : ∀ w, HasDerivAt (fun w => ∫ t in (0 : ℝ)..w, u t) (u w) w := fun w =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨fun w => ∫ t in (0 : ℝ)..w, u t, u, hder, hpos, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : deriv (fun w => ∫ t in (0 : ℝ)..w, u t) = u := funext fun w => (hder w).deriv
    exact StrictAnti.strictConcaveOn_univ_of_deriv
      (continuous_iff_continuousAt.mpr fun w => (hder w).continuousAt) (by rw [hd]; exact hanti)
  · simp only [hu]
    rw [ramp_left hcd (by linarith), ramp_left hbc hab.le, ramp_left hab le_rfl]; linarith
  · simp only [hu]
    rw [ramp_left hcd hbc.le, ramp_left hbc le_rfl, ramp_right hab le_rfl]; linarith
  · simp only [hu]
    rw [ramp_left hcd le_rfl, ramp_right hbc le_rfl, ramp_right hab hbc.le]; linarith
  · simp only [hu]
    rw [ramp_right hcd le_rfl, ramp_right hbc hcd.le, ramp_right hab (by linarith)]; linarith

/-! ## The numbers -/

/-- risk aversion, `e^{2α} = 4/3` -/
def al : ℝ := log (4 / 3) / 2

lemma al_lo : 1 / 8 ≤ al := by
  have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  unfold al; norm_num at this ⊢; linarith
lemma al_hi : al ≤ 1 / 6 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  unfold al; norm_num at this ⊢; linarith
lemma al_sq : exp al ^ 2 = 4 / 3 := by
  rw [← exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * al = log (4 / 3) := by unfold al; push_cast; ring
  rw [this, exp_log (by norm_num)]

lemma exp_mul_nat (n : ℕ) : exp (al * n) = exp al ^ n := by rw [mul_comm, exp_nat_mul]

lemma tanh_formula (z : ℝ) : tanh z = (exp z ^ 2 - 1) / (exp z ^ 2 + 1) := by
  have h := exp_pos z
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  field_simp

lemma tanh_nat (n : ℕ) : tanh (al * n) = ((4 / 3) ^ n - 1) / ((4 / 3) ^ n + 1) := by
  rw [tanh_formula, exp_mul_nat, ← pow_mul, mul_comm n 2, pow_mul, al_sq]

lemma tanh3 : tanh (al * 3) = 37 / 91 := by
  have := tanh_nat 3; norm_num at this; exact this
lemma tanh4 : tanh (al * 4) = 175 / 337 := by
  have := tanh_nat 4; norm_num at this; exact this
lemma tanhm1 : tanh (al * (-1)) = -1 / 7 := by
  have := tanh_nat 1; norm_num at this
  rw [mul_neg, mul_one, tanh_neg, this]; norm_num
lemma tanhm3 : tanh (al * (-3)) = -37 / 91 := by
  rw [mul_neg, tanh_neg, tanh3]; norm_num

/-- weights of the high-shock state in the investors' condition, relative to the low one -/
def ea : ℝ := exp (al * 10 * (37 / 91)) * cosh (al * 3)
def eb : ℝ := exp (al * 7 * (175 / 337)) * cosh (al * 4)

lemma ea_pos : 0 < ea := mul_pos (exp_pos _) (cosh_pos _)
lemma eb_pos : 0 < eb := mul_pos (exp_pos _) (cosh_pos _)

/-- `ea / eb = (273/337) e^{c α}` with `c = 1 + 370/91 - 1225/337` -/
lemma ea_eb : ea = eb * (273 / 337 * exp (al * (1 + 370 / 91 - 1225 / 337))) := by
  have hE := exp_pos al
  have h2 := al_sq
  have c3 : cosh (al * 3) = (exp al ^ 3 + (exp al ^ 3)⁻¹) / 2 := by
    rw [cosh_eq, exp_neg]; have := exp_mul_nat 3; norm_num at this; rw [this]
  have c4 : cosh (al * 4) = (exp al ^ 4 + (exp al ^ 4)⁻¹) / 2 := by
    rw [cosh_eq, exp_neg]; have := exp_mul_nat 4; norm_num at this; rw [this]
  have key : cosh (al * 3) = cosh (al * 4) * (273 / 337 * exp al) := by
    have e3 : exp al ^ 3 = 4 / 3 * exp al := by rw [pow_succ, h2]
    have e4 : exp al ^ 4 = 16 / 9 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
    rw [c3, c4, e3, e4]
    field_simp
    nlinarith [h2]
  have split : exp (al * 10 * (37 / 91)) * exp al
      = exp (al * 7 * (175 / 337)) * exp (al * (1 + 370 / 91 - 1225 / 337)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  unfold ea eb
  rw [key]
  linear_combination cosh (al * 4) * (273 / 337) * split

lemma ratio_bounds : 9 / 10 * eb ≤ ea ∧ ea ≤ 11 / 10 * eb := by
  have hb := eb_pos
  set z := al * (1 + 370 / 91 - 1225 / 337) with hz
  have z1 : 17 / 100 ≤ z := by have := al_lo; rw [hz]; nlinarith
  have z2 : z ≤ 24 / 100 := by have := al_hi; rw [hz]; nlinarith
  have l : 1 + z ≤ exp z := by have := add_one_le_exp z; linarith
  have u : exp z ≤ 1 / (1 - z) := by
    have h1 : 1 - z ≤ exp (-z) := by have := add_one_le_exp (-z); linarith
    rw [le_div_iff₀ (by linarith)]
    calc exp z * (1 - z) ≤ exp z * exp (-z) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have u' : exp z ≤ 100 / 76 := u.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [ea_eb, ← hz]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 + 17 / 100 ≤ exp z by linarith) hb.le]
  · nlinarith [mul_le_mul_of_nonneg_left u' hb.le]

lemma ea_le : ea ≤ 3 := by
  have h1 : exp (al * 10 * (37 / 91)) ≤ exp (7 / 10) :=
    exp_le_exp.mpr (by have := al_hi; linarith)
  have h2 : exp (7 / 10 : ℝ) ≤ 1 / (1 - 7 / 20) ^ 2 := by
    have h1 : 1 - 7 / 20 ≤ exp (-(7 / 20) : ℝ) := by have := add_one_le_exp (-(7 / 20) : ℝ); linarith
    have h3 : exp (7 / 10 : ℝ) * exp (-(7 / 20) : ℝ) ^ 2 = 1 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    rw [le_div_iff₀ (by norm_num)]
    calc exp (7 / 10 : ℝ) * (1 - 7 / 20) ^ 2 ≤ exp (7 / 10 : ℝ) * exp (-(7 / 20) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 2) (exp_pos _).le
      _ = 1 := h3
  have h3 : cosh (al * 3) ≤ 5 / 4 := by
    have hE := exp_pos al
    have e3 : exp (al * 3) ^ 2 = 64 / 27 := by
      have := exp_mul_nat 3; norm_num at this
      rw [this, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, al_sq]; norm_num
    have hp := exp_pos (al * 3)
    have c : cosh (al * 3) ^ 2 = 8281 / 6912 := by
      rw [cosh_eq, exp_neg]; field_simp
      have e6 : exp (al * 3) ^ 4 = (64 / 27) ^ 2 := by rw [← e3]; ring
      nlinarith [e3, e6]
    have := cosh_pos (al * 3)
    nlinarith
  have := cosh_pos (al * 3)
  unfold ea
  calc _ ≤ (1 / (1 - 7 / 20) ^ 2) * (5 / 4) :=
        mul_le_mul (h1.trans h2) h3 this.le (by norm_num)
    _ ≤ 3 := by norm_num

/-- period 0 risk premia in the two equilibria, as functions of `w₀` -/
def pa (w : ℝ) : ℝ := (28 - 20 * (37 / 91) - w) / 8
def pb (w : ℝ) : ℝ := (26 - 14 * (175 / 337) - w) / 12

/-- the starting wealth for which one probability serves both equilibria -/
lemma exists_w : ∃ w : ℝ, 18 ≤ w ∧ w ≤ 183 / 10 ∧
    (pa w + 1 / 7) * (175 / 337 - 37 / 91 - pb w) * eb
      = ea * ((pb w + 37 / 91) * (37 / 91 - 1 / 7 - pa w)) := by
  obtain ⟨r1, r2⟩ := ratio_bounds
  have hb := eb_pos
  let g : ℝ → ℝ := fun w => (pa w + 1 / 7) * (175 / 337 - 37 / 91 - pb w) * eb
      - ea * ((pb w + 37 / 91) * (37 / 91 - 1 / 7 - pa w))
  have hg : ContinuousOn g (Set.Icc 18 (183 / 10)) := by
    apply Continuous.continuousOn; simp only [g, pa, pb]; fun_prop
  have g1 : 0 ≤ g 18 := by simp only [g, pa, pb]; norm_num; nlinarith
  have g2 : g (183 / 10) ≤ 0 := by simp only [g, pa, pb]; norm_num; nlinarith
  obtain ⟨w, hw, h⟩ := intermediate_value_Icc' (by norm_num) hg ⟨g2, g1⟩
  exact ⟨w, hw.1, hw.2, by simp only [g] at h; linarith⟩

/-! ## One period 0 position is an equilibrium -/

/-- Generic check. In state `true` the premium is `t`, in state `false` it is 0. -/
lemma equilibrium_of (m : Market) (hm : m.Admissible) (φ x t z : ℝ)
    (hα : m.α = al) (hu1 : m.u1 true = 17) (hu2 : m.u1 false = 1)
    (ht0 : 0 < t) (ht1 : t < 1) (htz : tanh (al * (17 - z)) = t)
    (hx : 0 < x) (hz : m.w0 + 2 * x * (φ - t) = 2 * z * (1 - t))
    (hrich : 2 ≤ m.w0 + 2 * x * φ)
    (hφ : 0 < φ) (hφt : φ < t)
    (hslack : 2 * x * (1 + t - φ) < m.w0)
    (hinv : m.P true * ((φ - t - tanh (al * (m.u0 - x))) *
        (exp (al * (z - x) * t) * cosh (al * (17 - z))))
        + m.P false * (φ - tanh (al * (m.u0 - x))) = 0)
    (harb : m.P true * ((t - φ) * (1 / (1 - t)) * m.U' (2 * z))
        = m.P false * (φ * m.U' (m.w0 + 2 * x * φ))) :
    IsEquilibrium m ⟨φ, x, fun s => bif s then t else 0, fun s => bif s then z else 1⟩ := by
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  have hal : 0 < al := lt_of_lt_of_le (by norm_num) al_lo
  refine ⟨?_, ?_, ?_, ?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · intro s; cases s
    · simp [f', hu2]
    · simp only [f', hu1, hα, Bool.cond_true]; rw [← htz]; ring_nf
  · intro s; cases s
    · right; simp only [w1, Bool.cond_false, true_and]; linarith
    · left; simp only [w1, Bool.cond_true]
      refine ⟨ht0, ?_⟩
      rw [hz]; field_simp
  · have E1 : ∀ c : ℝ, al * f al c = log (cosh (al * c)) := fun c => by unfold f; field_simp
    set K := al * exp (-al * (m.wA + -x * φ - f al (-x + m.u0))) with hK
    have M1 : MA m ⟨φ, x, fun s => bif s then t else 0, fun s => bif s then z else 1⟩ true
        = K * (exp (al * (z - x) * t) * cosh (al * (17 - z))) := by
      simp only [MA, hα, hu1, Bool.cond_true, hK]
      rw [show -z + 17 = 17 - z by ring, mul_assoc, ← mul_assoc (exp _), ← exp_add]
      congr 1
      conv_rhs => rw [← exp_log (cosh_pos (al * (17 - z))), ← E1, ← exp_add]
      congr 1; ring
    have M2 : MA m ⟨φ, x, fun s => bif s then t else 0, fun s => bif s then z else 1⟩ false
        = K := by
      have f0 : f al 0 = 0 := by simp [f]
      simp only [MA, hα, hu2, Bool.cond_false, hK]
      rw [show (-1 : ℝ) + 1 = 0 by ring, f0]
      congr 2; ring
    rw [Fintype.sum_bool, M1, M2]
    simp only [Bool.cond_true, Bool.cond_false, f', hα]
    rw [show -x + m.u0 = m.u0 - x by ring]
    linear_combination K * hinv
  all_goals try (
    intro s d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl <;> cases s <;> simp only [loss, Bool.cond_true, Bool.cond_false] <;>
      nlinarith [mul_pos hx hφ, mul_pos hx ht0])
  have hw : (m.w0 + 2 * x * (φ - t)) * (1 / (1 - t)) = 2 * z := by rw [hz]; field_simp
  simp only [dEU, Fintype.sum_bool, R1, w1, Bool.cond_true, Bool.cond_false]
  rw [hw]
  simp only [sub_zero, div_one, mul_one]
  linear_combination (-2) * harb

set_option maxHeartbeats 1000000 in
/-- **Uniqueness fails.** One admissible market has two equilibria, with different period 0
positions of the arbitrageurs. -/
theorem not_unique : ∃ m : Market, m.Admissible ∧
    ∃ e₁ e₂ : Plan, IsEquilibrium m e₁ ∧ IsEquilibrium m e₂ ∧ e₁.x0 = 4 ∧ e₂.x0 = 6 := by
  obtain ⟨w, hw1, hw2, hw⟩ := exists_w
  have hea := ea_pos
  have heb := eb_pos
  have hea3 := ea_le
  obtain ⟨r1, r2⟩ := ratio_bounds
  have hpa : pa w = (28 - 20 * (37 / 91) - w) / 8 := rfl
  have hpb : pb w = (26 - 14 * (175 / 337) - w) / 12 := rfl
  set φa := pa w
  set φb := pb w
  have a1 : 19 / 100 ≤ φa := by rw [hpa]; linarith
  have a2 : φa ≤ 235 / 1000 := by rw [hpa]; linarith
  have b1 : 35 / 1000 ≤ φb := by rw [hpb]; linarith
  have b2 : φb ≤ 61 / 1000 := by rw [hpb]; linarith
  -- odds of the high shock
  set Na := φa + 1 / 7 with hNa
  set Da := 37 / 91 - 1 / 7 - φa with hDa
  set Nb := φb + 37 / 91 with hNb
  set Db := 175 / 337 - 37 / 91 - φb with hDb
  have pNa : 0 < Na := by linarith
  have pDa : 28 / 1000 ≤ Da := by linarith
  have pNb : 0 < Nb := by linarith
  have pDb : 51 / 1000 ≤ Db := by linarith
  set o := Na / (ea * Da) with ho
  have ho0 : 0 < o := by positivity
  have oa : o * (ea * Da) = Na := by rw [ho]; field_simp
  have ob : o * (eb * Db) = Nb := by
    rw [ho]; field_simp; linarith
  -- the two required ratios of marginal utilities
  set ρa := φa * (54 / 91) / (o * (37 / 91 - φa)) with hρa
  set ρb := φb * (162 / 337) / (o * (175 / 337 - φb)) with hρb
  have ta : 0 < 37 / 91 - φa := by linarith
  have tb : 0 < 175 / 337 - φb := by linarith
  have o1 : 332 / 1000 ≤ o * (3 * Da) := by
    have : o * (ea * Da) ≤ o * (3 * Da) := by gcongr
    linarith
  have o2 : 1 ≤ o := by nlinarith
  have ga := mul_pos ho0 ta
  have gb := mul_pos ho0 tb
  have hρa0 : 0 < ρa := div_pos (by linarith) ga
  have hρb0 : 0 < ρb := div_pos (by linarith) gb
  have hρa1 : ρa < 1 := by
    rw [hρa, div_lt_one ga]; nlinarith
  have hρb1 : ρb < 1 := by
    rw [hρb, div_lt_one gb]; nlinarith
  have ha : ρa * (o * (37 / 91 - φa)) = φa * (54 / 91) := by
    rw [hρa]; exact div_mul_cancel₀ _ ga.ne'
  have hb : ρb * (o * (175 / 337 - φb)) = φb * (162 / 337) := by
    rw [hρb]; exact div_mul_cancel₀ _ gb.ne'
  -- a value V with max(1, ρa/ρb) < V < 1/ρb
  obtain ⟨V, hV1, hV2, hV3⟩ : ∃ V : ℝ, 1 < V ∧ ρa < ρb * V ∧ ρb * V < 1 := by
    set μ := max ρa ρb with hμ
    have hμ1 : μ < 1 := max_lt hρa1 hρb1
    refine ⟨(μ + 1) / 2 / ρb, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hρb0]; have := le_max_right ρa ρb; linarith
    · rw [mul_div_cancel₀ _ hρb0.ne']; have := le_max_left ρa ρb; linarith
    · rw [mul_div_cancel₀ _ hρb0.ne']; linarith
  -- final wealths: poor state L, equilibrium 2 < 1; then high state, equilibrium 2 < 1
  have La : w + 2 * 4 * φa = 28 - 20 * (37 / 91) := by rw [hpa]; ring
  have Lb : w + 2 * 6 * φb = 26 - 14 * (175 / 337) := by rw [hpb]; ring
  obtain ⟨U, U', hU, hU0, hUc, u1, u2, u3, u4⟩ :=
    exists_utility (a := 26 - 14 * (175 / 337)) (b := 28 - 20 * (37 / 91)) (c := 26) (d := 28)
      (A := V) (B := 1) (C := ρb * V) (D := ρa)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hV1 hV3 hV2 hρa0
  have hs : 0 < 1 + o := by linarith
  let m : Market :=
    { α := al, w0 := w, u0 := 3, u1 := fun s => bif s then 17 else 1,
      P := fun s => bif s then o / (1 + o) else 1 / (1 + o), wA := 0, U := U, U' := U' }
  have hm : m.Admissible :=
    { α_pos := lt_of_lt_of_le (by norm_num) al_lo
      w0_pos := by show 0 < w; linarith
      u0_pos := by show (0 : ℝ) < 3; norm_num
      u1_pos := by intro s; cases s <;> simp [m]
      P_pos := by intro s; cases s <;> simp only [m, Bool.cond_true, Bool.cond_false] <;> positivity
      P_sum := by simp only [m, Bool.cond_true, Bool.cond_false]; field_simp; ring
      U_deriv := hU
      U'_pos := hU0
      U_concave := hUc }
  refine ⟨m, hm, _, _,
    equilibrium_of m hm φa 4 (37 / 91) 14 rfl rfl rfl (by norm_num) (by norm_num) ?_ (by norm_num)
      ?_ ?_ (by linarith) (by linarith) ?_ ?_ ?_,
    equilibrium_of m hm φb 6 (175 / 337) 13 rfl rfl rfl (by norm_num) (by norm_num) ?_
      (by norm_num) ?_ ?_ (by linarith) (by linarith) ?_ ?_ ?_, rfl, rfl⟩
  · rw [show (17 : ℝ) - 14 = 3 by norm_num, tanh3]
  · show w + 2 * 4 * (φa - 37 / 91) = _; linarith
  · show 2 ≤ w + 2 * 4 * φa; linarith
  · show _ < w; linarith
  · show o / (1 + o) * ((φa - 37 / 91 - tanh (al * (3 - 4))) *
      (exp (al * (14 - 4) * (37 / 91)) * cosh (al * (17 - 14))))
      + 1 / (1 + o) * (φa - tanh (al * (3 - 4))) = 0
    rw [show (3 : ℝ) - 4 = -1 by norm_num, show (17 : ℝ) - 14 = 3 by norm_num,
      show (14 : ℝ) - 4 = 10 by norm_num, tanhm1]
    change o / (1 + o) * ((φa - 37 / 91 - -1 / 7) * ea) + 1 / (1 + o) * (φa - -1 / 7) = 0
    have k : o * ((φa - 37 / 91 - -1 / 7) * ea) + (φa - -1 / 7) = 0 := by
      linear_combination (-1) * oa + o * ea * hDa - hNa
    linear_combination (1 / (1 + o)) * k
  · show o / (1 + o) * ((37 / 91 - φa) * (1 / (1 - 37 / 91)) * U' (2 * 14))
      = 1 / (1 + o) * (φa * U' (w + 2 * 4 * φa))
    rw [La, u2, show (2 : ℝ) * 14 = 28 by norm_num, u4]
    linear_combination (1 / (1 + o)) * (91 / 54) * ha
  · rw [show (17 : ℝ) - 13 = 4 by norm_num, tanh4]
  · show w + 2 * 6 * (φb - 175 / 337) = _; linarith
  · show 2 ≤ w + 2 * 6 * φb; linarith
  · show _ < w; linarith
  · show o / (1 + o) * ((φb - 175 / 337 - tanh (al * (3 - 6))) *
      (exp (al * (13 - 6) * (175 / 337)) * cosh (al * (17 - 13))))
      + 1 / (1 + o) * (φb - tanh (al * (3 - 6))) = 0
    rw [show (3 : ℝ) - 6 = -3 by norm_num, show (17 : ℝ) - 13 = 4 by norm_num,
      show (13 : ℝ) - 6 = 7 by norm_num, tanhm3]
    change o / (1 + o) * ((φb - 175 / 337 - -37 / 91) * eb) + 1 / (1 + o) * (φb - -37 / 91) = 0
    have k : o * ((φb - 175 / 337 - -37 / 91) * eb) + (φb - -37 / 91) = 0 := by
      linear_combination (-1) * ob + o * eb * hDb - hNb
    linear_combination (1 / (1 + o)) * k
  · show o / (1 + o) * ((175 / 337 - φb) * (1 / (1 - 175 / 337)) * U' (2 * 13))
      = 1 / (1 + o) * (φb * U' (w + 2 * 6 * φb))
    rw [Lb, u1, show (2 : ℝ) * 13 = 26 by norm_num, u3]
    linear_combination (1 / (1 + o)) * V * (337 / 162) * hb

end

end GrombVayanos

#print axioms GrombVayanos.not_unique
#print axioms GrombVayanos.f_spec
#print axioms GrombVayanos.f_deriv
