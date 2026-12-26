import Mathlib

/-!
# Explicit Closed-Form Vieta Trigonometric Roots of `EU_c = EU_v`
## Froot, Scharfstein & Stein (1992, *Journal of Finance* 47(4), p. 1476, fn. 13)

Companion file to `Crossing.lean`.

From `Crossing.lean`, the indifference condition `EU_c = EU_v` reduces identically to the
variance-free cubic equation
$$C_{n,\alpha}(x) := a x^3 + b x^2 + c x + d = 0,$$
with
$$a = 4\alpha, \quad b = 2 - 4\alpha(n - 1), \quad c = 2\alpha n^2 - 3n, \quad
  d = 2\alpha n(n + 2) + n^2.$$

Setting $x = t - \frac{b}{3a}$ yields the depressed cubic $t^3 + p t + q = 0$ with
$$p = \frac{3ac - b^2}{3a^2}, \qquad q = \frac{2b^3 - 9abc + 27a^2 d}{27a^3}, \qquad
  \Delta = -4p^3 - 27q^2.$$

Whenever $p < 0$ and $\Delta \ge 0$ (*casus irreducibilis*: which holds whenever there are
two roots in $(n/2, n)$, since a third root is always negative), all three real roots are given
explicitly by **Vieta's trigonometric formula**:
$$x_k = -\frac{b}{3a} + 2\sqrt{-\frac{p}{3}}\,
  \cos\!\left(\frac{1}{3}\arccos\!\left(\frac{3q}{2p}\sqrt{-\frac{3}{p}}\right)
  - \frac{2\pi k}{3}\right), \qquad k \in \{0, 1, 2\},$$
with exact ordering **$x_2 < 0 < x_1 < x_0$** when $\Delta > 0$ and two roots lie in $(n/2, n)$:
- **$x_2 < 0$:** extraneous negative root,
- **$x_1 \in (n/2, n)$:** lower indifference root ($r_1$),
- **$x_0 \in (n/2, n)$:** upper indifference root ($r_2$). Note: $r_2$ is not always stable. By p. 1471 of the article, stability requires each group's utility to fall in its own size, and $EU_v$ can rise in $n_v$ at $r_2$ (e.g. $n = 20, \alpha = 0.004, 0.005$).
-/

namespace FrootScharfsteinStein1992Radicals

/-! ## Cubic Coefficients, Depressed Form, Discriminant, and Vieta Roots -/

def aC (α : ℝ) : ℝ := 4 * α
def bC (n α : ℝ) : ℝ := 2 - 4 * α * (n - 1)
def cC (n α : ℝ) : ℝ := 2 * α * n ^ 2 - 3 * n
def dC (n α : ℝ) : ℝ := 2 * α * n * (n + 2) + n ^ 2

def C (n α x : ℝ) : ℝ := aC α * x ^ 3 + bC n α * x ^ 2 + cC n α * x + dC n α

noncomputable def pD (n α : ℝ) : ℝ :=
  (3 * aC α * cC n α - bC n α ^ 2) / (3 * aC α ^ 2)

noncomputable def qD (n α : ℝ) : ℝ :=
  (2 * bC n α ^ 3 - 9 * aC α * bC n α * cC n α + 27 * aC α ^ 2 * dC n α) / (27 * aC α ^ 3)

noncomputable def discD (n α : ℝ) : ℝ := -4 * pD n α ^ 3 - 27 * qD n α ^ 2

/-- Argument of `arccos` in Vieta's formula: `arg = (3q / (2p)) * √(-3 / p)`. -/
noncomputable def vietaArg (n α : ℝ) : ℝ :=
  (3 * qD n α / (2 * pD n α)) * Real.sqrt (-3 / pD n α)

/-- Angle `θ = (1/3) * arccos(vietaArg) ∈ [0, π/3]`. -/
noncomputable def vietaTheta (n α : ℝ) : ℝ :=
  Real.arccos (vietaArg n α) / 3

/-- The three explicit closed-form Vieta roots `x_k` (`k = 0, 1, 2`). -/
noncomputable def vietaRoot (n α : ℝ) (k : ℕ) : ℝ :=
  -bC n α / (3 * aC α) +
    2 * Real.sqrt (-pD n α / 3) * Real.cos (vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3)

/-- Shifting `x = t - b/(3a)` transforms `C(x)` into the depressed cubic `t^3 + p t + q`. -/
lemma depressed_identity {n α t : ℝ} (hα : α ≠ 0) :
    C n α (t - bC n α / (3 * aC α)) = aC α * (t ^ 3 + pD n α * t + qD n α) := by
  have ha : aC α ≠ 0 := mul_ne_zero (by norm_num) hα
  unfold C pD qD
  field_simp [ha]; ring

/-- Whenever `p < 0` and `Δ = -4p^3 - 27q^2 ≥ 0`, we have `|vietaArg| ≤ 1`. -/
lemma vietaArg_abs_le_one {n α : ℝ} (hp : pD n α < 0) (hΔ : 0 ≤ discD n α) :
    -1 ≤ vietaArg n α ∧ vietaArg n α ≤ 1 := by
  have hsq : vietaArg n α ^ 2 ≤ 1 := by
    unfold vietaArg
    rw [mul_pow, Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hp.le)]
    have hp_ne : pD n α ≠ 0 := hp.ne
    have hden_pos : 0 < -4 * pD n α ^ 3 := by
      have : pD n α ^ 3 < 0 := by nlinarith [sq_pos_of_neg hp]
      linarith
    have heq : (3 * qD n α / (2 * pD n α)) ^ 2 * (-3 / pD n α) =
        27 * qD n α ^ 2 / (-4 * pD n α ^ 3) := by
      field_simp [hp_ne]; ring
    rw [heq, div_le_one hden_pos]
    unfold discD at hΔ; linarith
  exact abs_le.mp (by nlinarith [abs_nonneg (vietaArg n α), sq_abs (vietaArg n α)])

/-- **Main Theorem (`vietaRoot_is_root`):**
    For ALL `n`, ALL `α > 0`, and ALL `k ∈ {0, 1, 2}`, whenever `p < 0` and `Δ ≥ 0`,
    Vieta's explicit trigonometric root `vietaRoot n α k` satisfies `C n α (vietaRoot n α k) = 0`. -/
theorem vietaRoot_is_root {n α : ℝ} (hα : 0 < α) (hp : pD n α < 0) (hΔ : 0 ≤ discD n α)
    (k : ℕ) : C n α (vietaRoot n α k) = 0 := by
  unfold vietaRoot
  rw [show -bC n α / (3 * aC α) +
        2 * Real.sqrt (-pD n α / 3) * Real.cos (vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3) =
        (2 * Real.sqrt (-pD n α / 3) * Real.cos (vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3)) -
          bC n α / (3 * aC α) by ring]
  rw [depressed_identity hα.ne']
  suffices hdep :
      (2 * Real.sqrt (-pD n α / 3) * Real.cos (vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3)) ^ 3 +
      pD n α * (2 * Real.sqrt (-pD n α / 3) * Real.cos (vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3)) +
      qD n α = 0 by rw [hdep, mul_zero]
  set r := Real.sqrt (-pD n α / 3)
  set φ := vietaTheta n α - 2 * Real.pi * (k : ℝ) / 3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))
  have hr_sq : r ^ 2 = -pD n α / 3 := Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
  have hcos3 : Real.cos (3 * φ) = vietaArg n α := by
    have h1 : 3 * φ = Real.arccos (vietaArg n α) - (k : ℝ) * (2 * Real.pi) := by
      dsimp [φ]; unfold vietaTheta; ring
    rw [h1, Real.cos_sub_nat_mul_two_pi]
    have ⟨hlo, hhi⟩ := vietaArg_abs_le_one hp hΔ
    exact Real.cos_arccos hlo hhi
  have htriple : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = vietaArg n α := by
    rw [← Real.cos_three_mul, hcos3]
  have hp_eq : pD n α = -3 * r ^ 2 := by linarith [hr_sq]
  have hq_eq : qD n α = -2 * r ^ 3 * vietaArg n α := by
    unfold vietaArg
    have hsq2 : Real.sqrt (-3 / pD n α) = 1 / r := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hpos : 0 ≤ -3 / pD n α := div_nonneg_of_nonpos (by norm_num) hp.le
      rw [show -3 / pD n α = (1 / r) ^ 2 by rw [hp_eq]; field_simp [hr_ne],
          Real.sqrt_sq (div_nonneg zero_le_one hr_pos.le)]
    rw [hsq2, hp_eq]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]
  rw [hp_eq, hq_eq]
  have : 2 * r ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) = 2 * r ^ 3 * vietaArg n α :=
    congrArg (2 * r ^ 3 * ·) htriple
  linarith

/-- Strict ordering of the three Vieta roots when `p < 0` and `Δ > 0`:
    **`vietaRoot n α 2 < vietaRoot n α 1 < vietaRoot n α 0`**! -/
theorem vietaRoots_ordered {n α : ℝ} (hp : pD n α < 0) (hΔ : 0 < discD n α) :
    vietaRoot n α 2 < vietaRoot n α 1 ∧ vietaRoot n α 1 < vietaRoot n α 0 := by
  have hr_pos : 0 < Real.sqrt (-pD n α / 3) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))
  have hsq_lt1 : vietaArg n α ^ 2 < 1 := by
    unfold vietaArg
    rw [mul_pow, Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hp.le)]
    have hden_pos : 0 < -4 * pD n α ^ 3 := by
      have : pD n α ^ 3 < 0 := by nlinarith [sq_pos_of_neg hp]
      linarith
    have heq : (3 * qD n α / (2 * pD n α)) ^ 2 * (-3 / pD n α) =
        27 * qD n α ^ 2 / (-4 * pD n α ^ 3) := by
      field_simp [hp.ne]; ring
    rw [heq, div_lt_one hden_pos]
    unfold discD at hΔ; linarith
  have hlt1 : vietaArg n α < 1 := by nlinarith
  have hgt_m1 : -1 < vietaArg n α := by nlinarith
  have hθ_pos : 0 < vietaTheta n α := by
    unfold vietaTheta
    have := Real.arccos_pos.mpr hlt1
    linarith
  have hθ_lt : vietaTheta n α < Real.pi / 3 := by
    unfold vietaTheta
    have := Real.arccos_lt_pi.mpr hgt_m1
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := vietaTheta n α
  -- cos(θ - 4π/3) < cos(θ - 2π/3) < cos(θ) for θ ∈ (0, π/3)
  have hcos_2_lt_1 : Real.cos (θ - 2 * Real.pi * 2 / 3) < Real.cos (θ - 2 * Real.pi * 1 / 3) := by
    rw [show θ - 2 * Real.pi * 2 / 3 = -(4 * Real.pi / 3 - θ) by ring,
        show θ - 2 * Real.pi * 1 / 3 = -(2 * Real.pi / 3 - θ) by ring,
        Real.cos_neg, Real.cos_neg,
        show 4 * Real.pi / 3 - θ = 2 * Real.pi - (2 * Real.pi / 3 + θ) by ring,
        Real.cos_two_pi_sub]
    apply Real.strictAntiOn_cos
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  have hcos_1_lt_0 : Real.cos (θ - 2 * Real.pi * 1 / 3) < Real.cos (θ - 2 * Real.pi * 0 / 3) := by
    rw [show θ - 2 * Real.pi * 1 / 3 = -(2 * Real.pi / 3 - θ) by ring,
        show θ - 2 * Real.pi * 0 / 3 = θ by ring,
        Real.cos_neg]
    apply Real.strictAntiOn_cos
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  unfold vietaRoot
  constructor <;> nlinarith

/-! ## Concrete Verified Cases: FSS Figure 4 (`n = 20, α = 1/1000`) & Smallest (`n = 3, α = 1/100`) -/

/-- **FSS 1992 Figure 4 (`n = 20, α = 1/1000`):** Exact closed-form Vieta parameters
    satisfy `p < 0`, `Δ > 0`, and all three `x_k` are strictly ordered roots of `C 20 (1/1000)`. -/
theorem fig4_vieta_exact :
    pD 20 (1 / 1000) < 0 ∧
    0 < discD 20 (1 / 1000) ∧
    vietaRoot 20 (1 / 1000) 2 < vietaRoot 20 (1 / 1000) 1 ∧
    vietaRoot 20 (1 / 1000) 1 < vietaRoot 20 (1 / 1000) 0 ∧
    C 20 (1 / 1000) (vietaRoot 20 (1 / 1000) 0) = 0 ∧
    C 20 (1 / 1000) (vietaRoot 20 (1 / 1000) 1) = 0 ∧
    C 20 (1 / 1000) (vietaRoot 20 (1 / 1000) 2) = 0 := by
  have hp : pD 20 (1 / 1000) < 0 := by unfold pD aC bC cC; norm_num
  have hΔ : 0 < discD 20 (1 / 1000) := by unfold discD pD qD aC bC cC dC; norm_num
  have ⟨h21, h10⟩ := vietaRoots_ordered hp hΔ
  exact ⟨hp, hΔ, h21, h10,
         vietaRoot_is_root (by norm_num) hp hΔ.le 0,
         vietaRoot_is_root (by norm_num) hp hΔ.le 1,
         vietaRoot_is_root (by norm_num) hp hΔ.le 2⟩

/-- **Smallest case (`n = 3, α = 1/100`):** Exact closed-form Vieta roots (`p = -1977/2`,
    `q = 23905/2`, `Δ > 0`), all three strictly ordered and satisfying `C 3 (1/100) (x_k) = 0`. -/
theorem n3_vieta_exact :
    pD 3 (1 / 100) = -1977 / 2 ∧
    qD 3 (1 / 100) = 23905 / 2 ∧
    0 < discD 3 (1 / 100) ∧
    vietaRoot 3 (1 / 100) 2 < vietaRoot 3 (1 / 100) 1 ∧
    vietaRoot 3 (1 / 100) 1 < vietaRoot 3 (1 / 100) 0 ∧
    C 3 (1 / 100) (vietaRoot 3 (1 / 100) 0) = 0 ∧
    C 3 (1 / 100) (vietaRoot 3 (1 / 100) 1) = 0 ∧
    C 3 (1 / 100) (vietaRoot 3 (1 / 100) 2) = 0 := by
  have hp_eq : pD 3 (1 / 100) = -1977 / 2 := by unfold pD aC bC cC; norm_num
  have hq_eq : qD 3 (1 / 100) = 23905 / 2 := by unfold qD aC bC cC dC; norm_num
  have hp : pD 3 (1 / 100) < 0 := by rw [hp_eq]; norm_num
  have hΔ : 0 < discD 3 (1 / 100) := by unfold discD; rw [hp_eq, hq_eq]; norm_num
  have ⟨h21, h10⟩ := vietaRoots_ordered hp hΔ
  exact ⟨hp_eq, hq_eq, hΔ, h21, h10,
         vietaRoot_is_root (by norm_num) hp hΔ.le 0,
         vietaRoot_is_root (by norm_num) hp hΔ.le 1,
         vietaRoot_is_root (by norm_num) hp hΔ.le 2⟩

#print axioms vietaRoot_is_root
#print axioms vietaRoots_ordered
#print axioms fig4_vieta_exact
#print axioms n3_vieta_exact

end FrootScharfsteinStein1992Radicals
