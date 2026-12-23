/-
Algebraic core of the joint budget bound: plain real-algebra statements, no measure theory.
Square roots are carried as variables (for example `r ≥ 0` with `r ^ 2 * G = 2 * k`).
Hypotheses whose names start with an underscore are part of the statement but unused in the proof.
-/
import Mathlib

namespace JointBudget

/-- Two-desk Sedrakyan inequality: pooling two desks never raises the quadratic execution cost. -/
theorem titu_two (m₁ m₂ T₁ T₂ G : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hG : 0 < G) :
    (m₁ + m₂) ^ 2 / (2 * (T₁ + T₂) * G) ≤ m₁ ^ 2 / (2 * T₁ * G) + m₂ ^ 2 / (2 * T₂ * G) := by
  have key : m₁ ^ 2 / (2 * T₁ * G) + m₂ ^ 2 / (2 * T₂ * G)
      - (m₁ + m₂) ^ 2 / (2 * (T₁ + T₂) * G)
      = (m₁ * T₂ - m₂ * T₁) ^ 2 / (2 * G * T₁ * T₂ * (T₁ + T₂)) := by
    have : T₁ + T₂ ≠ 0 := by positivity
    field_simp
    ring
  have : 0 ≤ (m₁ * T₂ - m₂ * T₁) ^ 2 / (2 * G * T₁ * T₂ * (T₁ + T₂)) := by positivity
  linarith

/-- Finite-family Sedrakyan inequality for the quadratic execution cost. -/
theorem titu_sum {ι : Type*} (I : Finset ι) (m T : ι → ℝ) (G : ℝ)
    (hT : ∀ i ∈ I, 0 < T i) (hG : 0 < G) :
    (∑ i ∈ I, m i) ^ 2 / (2 * (∑ i ∈ I, T i) * G) ≤ ∑ i ∈ I, (m i) ^ 2 / (2 * T i * G) := by
  have h := Finset.sq_sum_div_le_sum_sq_div I m hT
  have h2 : 0 ≤ (2 * G)⁻¹ := by positivity
  have h3 := mul_le_mul_of_nonneg_right h h2
  have e1 : (∑ i ∈ I, m i) ^ 2 / (2 * (∑ i ∈ I, T i) * G)
      = (∑ i ∈ I, m i) ^ 2 / (∑ i ∈ I, T i) * (2 * G)⁻¹ := by
    rw [← div_eq_mul_inv, div_div]
    ring_nf
  have e2 : ∑ i ∈ I, (m i) ^ 2 / (2 * T i * G)
      = (∑ i ∈ I, (m i) ^ 2 / T i) * (2 * G)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← div_eq_mul_inv, div_div]
    ring_nf
  rw [e1, e2]
  exact h3

/-- A Cauchy-Schwarz bound `m ^ 2 ≤ X * G` turns into a `G`-free lower bound on the cost. -/
theorem projection_cost (m X G T : ℝ) (_hX : 0 ≤ X) (hG : 0 < G) (h : m ^ 2 ≤ X * G)
    (hT : 0 < T) : m ^ 2 / (2 * T * G) ≤ X / (2 * T) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * T by positivity)
  linarith

/-- Exact slack in the capacity AM-GM step. -/
theorem capacity_slack (m T G r k : ℝ) (hT : 0 < T) (hG : 0 < G) (hrk : r ^ 2 * G = 2 * k) :
    m ^ 2 / (2 * T * G) + k * T - m * r = (m - r * G * T) ^ 2 / (2 * T * G) := by
  have hk : k = r ^ 2 * G / 2 := by linarith
  subst hk
  field_simp
  ring

/-- Net revenue after execution and capacity rent is at most `m * (1 - r)`. -/
theorem capacity_amgm (m T G r k : ℝ) (hT : 0 < T) (hG : 0 < G) (_hr : 0 ≤ r)
    (hrk : r ^ 2 * G = 2 * k) :
    m - m ^ 2 / (2 * T * G) - k * T ≤ m * (1 - r) := by
  have h := capacity_slack m T G r k hT hG hrk
  have : 0 ≤ (m - r * G * T) ^ 2 / (2 * T * G) := by positivity
  linarith

/-- Exact decomposition of the slack in the joint budget bound. -/
theorem budget_identity (c m r T G k F chiR CR Pi S : ℝ) (hT : 0 < T) (hG : 0 < G)
    (hrk : r ^ 2 * G = 2 * k) (hPi : Pi = m - S - k * T - F - CR) :
    c * (1 - r) - (F + chiR)
      = Pi + (CR - chiR) + (c - m) * (1 - r) + (m - r * G * T) ^ 2 / (2 * T * G)
        + (S - m ^ 2 / (2 * T * G)) := by
  have h := capacity_slack m T G r k hT hG hrk
  rw [← h, hPi]
  ring

/-- Joint bound: a solvent entrant forces `r < 1`, `2 * k < G` and `F + chiR ≤ c * (1 - r)`. -/
theorem joint_bound (c m r T G k F chiR CR S : ℝ) (hT : 0 < T) (hG : 0 < G) (_hk : 0 < k)
    (hr : 0 ≤ r) (hrk : r ^ 2 * G = 2 * k) (hm : 0 ≤ m) (hmc : m ≤ c)
    (hS : m ^ 2 / (2 * T * G) ≤ S) (hCR : chiR ≤ CR) (hfix : 0 < F + chiR)
    (hsolv : 0 ≤ m - S - k * T - F - CR) :
    r < 1 ∧ 2 * k < G ∧ F + chiR ≤ c * (1 - r) := by
  have hamgm := capacity_amgm m T G r k hT hG hr hrk
  have hpos : 0 < m * (1 - r) := by linarith
  have hr1 : r < 1 := by
    by_contra hcon
    have : m * (1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm (by linarith [not_lt.mp hcon])
    linarith
  have hG2 : 2 * k < G := by
    have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr hr1 two_ne_zero
    have := mul_lt_mul_of_pos_right hr2 hG
    linarith
  refine ⟨hr1, hG2, ?_⟩
  have hmul : m * (1 - r) ≤ c * (1 - r) := mul_le_mul_of_nonneg_right hmc (by linarith)
  linarith

/-- Capacity-free form: solvency forces `2 * (F + CR + k * T) ≤ T * G`. -/
theorem law_one_form (m T G k F CR S : ℝ) (hT : 0 < T) (hG : 0 < G)
    (hS : m ^ 2 / (2 * T * G) ≤ S) (hsolv : 0 ≤ m - S - k * T - F - CR) :
    2 * (F + CR + k * T) ≤ T * G := by
  have key : T * G / 2 - (m - m ^ 2 / (2 * T * G)) = (m - T * G) ^ 2 / (2 * T * G) := by
    field_simp
    ring
  have : 0 ≤ (m - T * G) ^ 2 / (2 * T * G) := by positivity
  linarith

/-- The positive root of the stationary Riccati equation in rationalised form. -/
theorem riccati_root (a Sigma rho q s : ℝ) (ha : 0 ≤ a) (hS : 0 < Sigma) (hrho : 0 < rho)
    (hq : 0 ≤ q) (hq2 : q ^ 2 = a ^ 2 + rho * Sigma) (hs : s = Sigma / (a + q)) :
    rho * s ^ 2 + 2 * a * s - Sigma = 0 ∧ 0 < s := by
  have haq : 0 < a + q := by
    rcases hq.lt_or_eq with h | h
    · linarith
    · subst h
      have : 0 < rho * Sigma := mul_pos hrho hS
      nlinarith [sq_nonneg a]
  refine ⟨?_, by rw [hs]; exact div_pos hS haq⟩
  have hne : a + q ≠ 0 := haq.ne'
  have hsq : s * (a + q) = Sigma := by rw [hs]; field_simp
  have : (rho * s ^ 2 + 2 * a * s - Sigma) * (a + q) ^ 2 = 0 := by
    have e : (rho * s ^ 2 + 2 * a * s - Sigma) * (a + q) ^ 2
        = rho * (s * (a + q)) ^ 2 + 2 * a * (s * (a + q)) * (a + q) - Sigma * (a + q) ^ 2 := by
      ring
    rw [e, hsq]
    linear_combination (-Sigma) * hq2
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (pow_ne_zero 2 hne)

/-- Substituting the Riccati equation into the stationary gap equation. -/
theorem filter_consistency (a b g s rho sz Sigma : ℝ) (h₁ : rho * s ^ 2 = Sigma - 2 * a * s)
    (h₂ : b ^ 2 * g ^ 2 = sz ^ 2 * (rho * s ^ 2 - 2 * a * g)) :
    b ^ 2 * g ^ 2 = sz ^ 2 * (Sigma - 2 * a * (s + g)) := by
  rw [h₂, h₁]
  ring

/-- The stationary variance balance with filter gain `lam` yields the quadratic gap equation. -/
theorem stationary_gap (a b g s rho sz lam : ℝ) (hsz : sz ≠ 0) (hlam : lam = b * g / sz ^ 2)
    (h : 2 * (a + lam * b) * g = rho * s ^ 2 + lam ^ 2 * sz ^ 2) :
    b ^ 2 * g ^ 2 = sz ^ 2 * (rho * s ^ 2 - 2 * a * g) := by
  subst hlam
  field_simp at h
  linear_combination h

/-- Completion of the square in the HJB verification identity. -/
theorem hjb_square (T lam h d z : ℝ) (hT : 0 < T) (hz : z = T * (1 - 2 * lam * h))
    (hroot : T * (1 - 2 * lam * h) ^ 2 = 4 * h * d) (x w : ℝ) :
    x * w - x ^ 2 / (2 * T) + 2 * h * w * (-d * w - lam * x) = -(x - z * w) ^ 2 / (2 * T) := by
  subst hz
  have hT0 : T ≠ 0 := hT.ne'
  field_simp
  linear_combination (T * w ^ 2) * hroot

/-- The stabilising root of the linear-quadratic problem and its equivalent expressions. -/
theorem lq_root (T lam d q h z : ℝ) (hT : 0 < T) (hlam : 0 < lam) (hd : 0 < d) (hq : 0 ≤ q)
    (hq2 : q ^ 2 = d ^ 2 + 2 * d * T * lam)
    (hh : h = ((T * lam + d) - q) / (2 * T * lam ^ 2)) (hz : z = T * (1 - 2 * lam * h)) :
    T * (1 - 2 * lam * h) ^ 2 = 4 * h * d ∧ z = (q - d) / lam ∧ 0 < z ∧ 0 < h ∧
      lam * z ^ 2 + 2 * d * z - 2 * d * T = 0 ∧ h = z / (2 * (lam * z + 2 * d)) := by
  have hT0 : T ≠ 0 := hT.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hpos : 0 < d * T * lam := by positivity
  have hqd : d < q := by
    refine lt_of_pow_lt_pow_left₀ 2 hq ?_
    linarith
  have hqu : q < T * lam + d := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have : 0 < (T * lam) ^ 2 := by positivity
    nlinarith
  have hzq : z = (q - d) / lam := by
    rw [hz, hh]
    field_simp
    ring
  have hzpos : 0 < z := by rw [hzq]; exact div_pos (by linarith) hlam
  have hhpos : 0 < h := by rw [hh]; exact div_pos (by linarith) (by positivity)
  have hroot : T * (1 - 2 * lam * h) ^ 2 = 4 * h * d := by
    rw [hh]
    field_simp
    linear_combination 2 * hq2
  have hquad : lam * z ^ 2 + 2 * d * z - 2 * d * T = 0 := by
    rw [hzq]
    field_simp
    linear_combination hq2
  have hden : lam * z + 2 * d = q + d := by
    rw [hzq]
    field_simp
    ring
  have hqd0 : q + d ≠ 0 := by
    have : 0 < q + d := by linarith
    exact this.ne'
  refine ⟨hroot, hzq, hzpos, hhpos, hquad, ?_⟩
  rw [hden, hzq, hh, div_div, div_eq_div_iff (by positivity) (mul_ne_zero hlam0 (by positivity))]
  linear_combination (-(2 * lam)) * hq2

/-- The symmetric first-order condition in ratio form. -/
theorem symmetric_foc (a q N r y : ℝ) (ha : 0 < a) (hq : 0 < q) (hN : 1 ≤ N) (hr0 : 0 < r)
    (_hr1 : r < 1) (hy : y = q / N) :
    (a + q - y) * (1 - r) = y * r / 2 ↔ (1 - r) / r = q / (2 * (N * a + (N - 1) * q)) := by
  have hN0 : 0 < N := by linarith
  have hD : 0 < N * a + (N - 1) * q := by
    have h1 : 0 < N * a := mul_pos hN0 ha
    have h2 : 0 ≤ (N - 1) * q := mul_nonneg (by linarith) hq.le
    linarith
  have hNne : N ≠ 0 := hN0.ne'
  rw [div_eq_div_iff hr0.ne' (by positivity), hy]
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

/-- The first-order condition has a unique solution, so equilibria are symmetric. -/
theorem foc_symmetry (a q r y₁ y₂ : ℝ) (_hr0 : 0 < r) (hr1 : r < 1)
    (h₁ : (a + q - y₁) * (1 - r) = y₁ * r / 2) (h₂ : (a + q - y₂) * (1 - r) = y₂ * r / 2) :
    y₁ = y₂ := by
  have h : (y₁ - y₂) * (1 - r / 2) = 0 := by linear_combination h₂ - h₁
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- Closed form: the markup equals `omega / s`. -/
theorem cf_markup (theta phi omega s : ℝ) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) :
    1 - phi - theta / s ^ 2 = omega / s := by
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  linear_combination hroot

/-- Closed form: the point lies on the frontier `markup ^ 2 * g = kappa`. -/
theorem cf_frontier (kappa theta phi omega s g : ℝ) (homega : 0 < omega) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) (hg : g = kappa * s ^ 2 / omega ^ 2) :
    (1 - phi - theta / s ^ 2) ^ 2 * g = kappa := by
  have hs0 : s ≠ 0 := hs.ne'
  have ho : omega ≠ 0 := homega.ne'
  rw [cf_markup theta phi omega s hs hroot, hg]
  field_simp

/-- Closed form: the first-order condition `s ^ 3 * markup ^ 3 = 4 * kappa * theta`. -/
theorem cf_foc (kappa theta phi omega s : ℝ) (h3 : omega ^ 3 = 4 * kappa * theta) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) :
    s ^ 3 * (1 - phi - theta / s ^ 2) ^ 3 = 4 * kappa * theta := by
  have hs0 : s ≠ 0 := hs.ne'
  rw [cf_markup theta phi omega s hs hroot, ← h3]
  field_simp

/-- A positive number exceeds the positive root exactly when the quadratic is positive there. -/
theorem cf_root_order (theta phi omega s : ℝ) (htheta : 0 < theta) (hphi : phi < 1) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) (t : ℝ) (ht : 0 < t) :
    s < t ↔ 0 < (1 - phi) * t ^ 2 - omega * t - theta := by
  have h1 : 0 < (1 - phi) * s - omega := by
    have h : 0 < ((1 - phi) * s - omega) * s := by
      have e : ((1 - phi) * s - omega) * s = theta := by linear_combination hroot
      rw [e]; exact htheta
    exact pos_of_mul_pos_left h hs.le
  have h2 : 0 < (1 - phi) * (t + s) - omega := by
    have : 0 < (1 - phi) * t := mul_pos (by linarith) ht
    linarith
  have e : (1 - phi) * t ^ 2 - omega * t - theta = (t - s) * ((1 - phi) * (t + s) - omega) := by
    linear_combination hroot
  rw [e, mul_pos_iff_of_pos_right h2, sub_pos]

/-- Closed-form regime boundary: `g < s` iff `125 * kappa ^ 2 < 256 * theta * (1 - phi) ^ 3`. -/
theorem cf_regime (kappa theta phi omega s g : ℝ) (hkappa : 0 < kappa) (htheta : 0 < theta)
    (_hphi0 : 0 ≤ phi) (hphi : phi < 1) (homega : 0 < omega)
    (h3 : omega ^ 3 = 4 * kappa * theta) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) (hg : g = kappa * s ^ 2 / omega ^ 2) :
    g < s ↔ 125 * kappa ^ 2 < 256 * theta * (1 - phi) ^ 3 := by
  have hk0 : kappa ≠ 0 := hkappa.ne'
  have ht0 : 0 < omega ^ 2 / kappa := by positivity
  have step1 : g < s ↔ s < omega ^ 2 / kappa := by
    rw [hg, div_lt_iff₀ (by positivity), lt_div_iff₀ hkappa]
    have e : kappa * s ^ 2 = (s * kappa) * s := by ring
    rw [e, mul_comm s (omega ^ 2), mul_lt_mul_iff_left₀ hs]
  have step2 : (1 - phi) * (omega ^ 2 / kappa) ^ 2 - omega * (omega ^ 2 / kappa) - theta
      = theta / kappa * (4 * (1 - phi) * omega - 5 * kappa) := by
    field_simp
    linear_combination ((1 - phi) * omega - kappa) * h3
  have step3 : 5 * kappa < 4 * (1 - phi) * omega
      ↔ 125 * kappa ^ 2 < 256 * theta * (1 - phi) ^ 3 := by
    have hA : 0 ≤ 5 * kappa := by positivity
    have hB : 0 ≤ 4 * (1 - phi) * omega := by
      have : 0 ≤ 1 - phi := by linarith
      positivity
    rw [← pow_lt_pow_iff_left₀ hA hB (n := 3) (by norm_num)]
    have eA : (5 * kappa) ^ 3 = kappa * (125 * kappa ^ 2) := by ring
    have eB : (4 * (1 - phi) * omega) ^ 3 = kappa * (256 * theta * (1 - phi) ^ 3) := by
      linear_combination (64 * (1 - phi) ^ 3) * h3
    rw [eA, eB, mul_lt_mul_iff_right₀ hkappa]
  rw [step1, cf_root_order theta phi omega s htheta hphi hs hroot _ ht0, step2,
    mul_pos_iff_of_pos_left (div_pos htheta hkappa), sub_pos, step3]

/-- Closed form is strictly super-additive over the two single-friction floors. -/
theorem cf_superadd (kappa theta phi omega s g sI : ℝ) (hkappa : 0 < kappa) (htheta : 0 < theta)
    (hphi : phi < 1) (homega : 0 < omega) (hs : 0 < s)
    (hroot : (1 - phi) * s ^ 2 - omega * s - theta = 0) (hg : g = kappa * s ^ 2 / omega ^ 2)
    (_hsI : 0 < sI) (hsI2 : sI ^ 2 * (1 - phi) = theta) :
    sI < s ∧ kappa / (1 - phi) ^ 2 < g ∧ sI + kappa / (1 - phi) ^ 2 < s + g := by
  have hp : 0 < 1 - phi := by linarith
  have hos : 0 < omega * s := mul_pos homega hs
  have h1 : sI < s := by
    refine lt_of_pow_lt_pow_left₀ 2 hs.le ?_
    have : (1 - phi) * sI ^ 2 < (1 - phi) * s ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left this hp.le
  have hw : omega < (1 - phi) * s := by
    refine lt_of_mul_lt_mul_right ?_ hs.le
    have e : (1 - phi) * s * s = omega * s + theta := by linear_combination hroot
    rw [e]; linarith
  have h2 : kappa / (1 - phi) ^ 2 < g := by
    rw [hg, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : omega ^ 2 < ((1 - phi) * s) ^ 2 := pow_lt_pow_left₀ hw homega.le two_ne_zero
    have := mul_lt_mul_of_pos_left hsq hkappa
    linear_combination this
  exact ⟨h1, h2, add_lt_add h1 h2⟩

/-- Value of the monopoly objective at the substitution point `y = t`. -/
theorem monopoly_peak (Sh t A y : ℝ) (_hSh : 0 < Sh) (_ht0 : 0 < t) (_ht1 : t < 1)
    (hA : A = Sh * (1 - t)) (hy : y = t) : A * (1 - y) ^ 2 = Sh * (1 - t) ^ 3 := by
  subst hA hy
  ring

/-- With cube roots `u`, `v` of `A`, `B`, the value is the perfect cube `(u - v) ^ 3`. -/
theorem cubic_form (A B u v t : ℝ) (_hA : 0 < A) (_hB : 0 < B) (hu : 0 < u) (_hv : 0 < v)
    (hu3 : u ^ 3 = A) (_hv3 : v ^ 3 = B) (ht : t = v / u) : A * (1 - t) ^ 3 = (u - v) ^ 3 := by
  have hu0 : u ≠ 0 := hu.ne'
  subst ht hu3
  field_simp

/-- Order helper: separate floors on the two summands add up to a floor on the total. -/
theorem superadditive_floor (s g V VI VIV : ℝ) (hs : VI ≤ s) (hg : VIV ≤ g) (hV : V = s + g) :
    VI + VIV ≤ V := by
  rw [hV]
  exact add_le_add hs hg

end JointBudget

#print axioms JointBudget.titu_two
#print axioms JointBudget.titu_sum
#print axioms JointBudget.projection_cost
#print axioms JointBudget.capacity_slack
#print axioms JointBudget.capacity_amgm
#print axioms JointBudget.budget_identity
#print axioms JointBudget.joint_bound
#print axioms JointBudget.law_one_form
#print axioms JointBudget.riccati_root
#print axioms JointBudget.filter_consistency
#print axioms JointBudget.stationary_gap
#print axioms JointBudget.hjb_square
#print axioms JointBudget.lq_root
#print axioms JointBudget.symmetric_foc
#print axioms JointBudget.foc_symmetry
#print axioms JointBudget.cf_markup
#print axioms JointBudget.cf_frontier
#print axioms JointBudget.cf_foc
#print axioms JointBudget.cf_root_order
#print axioms JointBudget.cf_regime
#print axioms JointBudget.cf_superadd
#print axioms JointBudget.monopoly_peak
#print axioms JointBudget.cubic_form
#print axioms JointBudget.superadditive_floor
