import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Filtration

/-!
Debt and bubble under aggregate uncertainty (Hirano and Toda, arXiv 2508.16002v3, Section 6).

Part A: the exact condition under which safe government debt can replace part of a bubble,
        on any finitely branching event tree with positive one-step state prices.
Part B: an economy of Hirano and Toda (2025b) (log utility, CES with elasticity 2, random labour
        productivity) with a unique, bubbly, efficient equilibrium and NO equilibrium with safe debt.
Part C: conditional Pareto efficiency in the whole 2025b model (any β, filtration, wages, rents).
-/

open Filter Topology

namespace DebtBubble

/-! ## Part A: the pricing criterion on an event tree -/

section Tree
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A history is a list of shocks, the latest first; `[]` is date 0, `i :: h` a successor of `h`. -/
abbrev H (ι : Type) := List ι

/-- A price system: positive one-step state prices `q`, nonnegative land rents `r`, and a
nonnegative land price `P` satisfying the pricing recursion. -/
structure Market (ι : Type) [Fintype ι] where
  q : H ι → ι → ℝ
  r : H ι → ℝ
  P : H ι → ℝ
  q_pos : ∀ h i, 0 < q h i
  r_nonneg : ∀ h, 0 ≤ r h
  P_nonneg : ∀ h, 0 ≤ P h
  P_rec : ∀ h, P h = ∑ i, q h i * (P (i :: h) + r (i :: h))

variable (E : Market ι)

/-- Value of the next `K` rents. -/
noncomputable def VK : ℕ → H ι → ℝ
  | 0, _ => 0
  | K + 1, h => ∑ i, E.q h i * (E.r (i :: h) + VK K (i :: h))

/-- Fundamental value: the value of all future rents. -/
noncomputable def V (h : H ι) : ℝ := ⨆ K, VK E K h

/-- Bubble. -/
noncomputable def B (h : H ι) : ℝ := E.P h - V E h

/-- Gross safe rate between `h` and its successors. -/
noncomputable def R (h : H ι) : ℝ := (∑ i, E.q h i)⁻¹

/-- Compounded safe rate along the history. -/
noncomputable def M : H ι → ℝ
  | [] => 1
  | _ :: h => R E h * M h

lemma sumq_pos (h : H ι) : 0 < ∑ i, E.q h i :=
  Finset.sum_pos (fun i _ => E.q_pos h i) Finset.univ_nonempty

lemma R_pos (h : H ι) : 0 < R E h := inv_pos.2 (sumq_pos E h)

lemma M_pos : ∀ h, 0 < M E h
  | [] => by simp [M]
  | _ :: h => mul_pos (R_pos E h) (M_pos h)

/-- Every nonnegative solution of the pricing recursion is at least the value of `K` rents. -/
lemma VK_le_of_solution (p : H ι → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hrec : ∀ h, p h = ∑ i, E.q h i * (p (i :: h) + E.r (i :: h))) :
    ∀ K h, VK E K h ≤ p h := by
  intro K
  induction K with
  | zero => intro h; exact hp h
  | succ K ih =>
    intro h
    rw [hrec h, VK]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (E.q_pos h i).le
    linarith [ih (i :: h)]

lemma VK_mono : ∀ K h, VK E K h ≤ VK E (K + 1) h := by
  intro K
  induction K with
  | zero =>
    intro h
    exact Finset.sum_nonneg fun i _ => mul_nonneg (E.q_pos h i).le
      (by simpa [VK] using E.r_nonneg (i :: h))
  | succ K ih =>
    intro h
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by linarith [ih (i :: h)]) (E.q_pos h i).le

lemma VK_bdd (h : H ι) : BddAbove (Set.range fun K => VK E K h) :=
  ⟨E.P h, by rintro _ ⟨K, rfl⟩; exact VK_le_of_solution E E.P E.P_nonneg E.P_rec K h⟩

lemma VK_tendsto (h : H ι) : Tendsto (fun K => VK E K h) atTop (𝓝 (V E h)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun K => VK_mono E K h) (VK_bdd E h)

/-- The fundamental value satisfies the pricing recursion. -/
lemma V_rec (h : H ι) : V E h = ∑ i, E.q h i * (V E (i :: h) + E.r (i :: h)) := by
  have h1 : Tendsto (fun K => VK E (K + 1) h) atTop (𝓝 (V E h)) :=
    (VK_tendsto E h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun K => VK E (K + 1) h) atTop
      (𝓝 (∑ i, E.q h i * (E.r (i :: h) + V E (i :: h)))) := by
    simp only [VK]
    exact tendsto_finsetSum _ fun i _ => ((VK_tendsto E (i :: h)).const_add _).const_mul _
  rw [tendsto_nhds_unique h1 h2]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

lemma V_le_P (h : H ι) : V E h ≤ E.P h :=
  ciSup_le fun K => VK_le_of_solution E E.P E.P_nonneg E.P_rec K h

lemma V_nonneg (h : H ι) : 0 ≤ V E h := le_ciSup_of_le (VK_bdd E h) 0 (by simp [VK])

lemma B_rec (h : H ι) : B E h = ∑ i, E.q h i * B E (i :: h) := by
  have e : ∑ i, E.q h i * B E (i :: h)
      = (∑ i, E.q h i * (E.P (i :: h) + E.r (i :: h)))
        - ∑ i, E.q h i * (V E (i :: h) + E.r (i :: h)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold B; ring
  rw [e, ← E.P_rec h, ← V_rec E h]
  rfl

/-- Safe debt is priced by the same state prices. -/
lemma debt_rec (D0 : ℝ) (h : H ι) :
    D0 * M E h = ∑ i, E.q h i * (D0 * M E (i :: h)) := by
  simp only [M]
  rw [← Finset.sum_mul]
  unfold R
  have := (sumq_pos E h).ne'
  field_simp

/-- **Exact condition.** Land priced at `P - D0*M` (what is left of the consolidated price after
safe debt of initial size `D0`) is a nonnegative solution of the land pricing recursion if and only
if the debt never exceeds the bubble, on any history. -/
theorem safe_debt_iff (D0 : ℝ) :
    ((∀ h, 0 ≤ E.P h - D0 * M E h) ∧
      (∀ h, E.P h - D0 * M E h
        = ∑ i, E.q h i * ((E.P (i :: h) - D0 * M E (i :: h)) + E.r (i :: h))))
    ↔ ∀ h, D0 * M E h ≤ B E h := by
  have hrec : ∀ h, E.P h - D0 * M E h
        = ∑ i, E.q h i * ((E.P (i :: h) - D0 * M E (i :: h)) + E.r (i :: h)) := by
    intro h
    have e : ∑ i, E.q h i * ((E.P (i :: h) - D0 * M E (i :: h)) + E.r (i :: h))
        = (∑ i, E.q h i * (E.P (i :: h) + E.r (i :: h)))
          - ∑ i, E.q h i * (D0 * M E (i :: h)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← E.P_rec h, ← debt_rec E D0 h]
  constructor
  · rintro ⟨hn, -⟩ h
    have : V E h ≤ E.P h - D0 * M E h :=
      ciSup_le fun K => VK_le_of_solution E (fun h => E.P h - D0 * M E h) hn hrec K h
    unfold B; linarith
  · intro hle
    refine ⟨fun h => ?_, hrec⟩
    have := hle h; have := V_nonneg E h
    unfold B at *; linarith

/-- **Every issuance up to the initial bubble** can be rolled over only if the bubble is itself
riskless. -/
theorem all_issuances_iff :
    (∀ h, B E [] * M E h ≤ B E h) ↔ ∀ h, B E h = B E [] * M E h := by
  constructor
  swap
  · intro e h; exact (e h).ge
  intro hle h
  induction h with
  | nil => simp [M]
  | cons i h ih =>
    have e1 := B_rec E h
    have e2 := debt_rec E (B E []) h
    rw [← ih, e1] at e2
    have h0 : ∑ j, E.q h j * (B E (j :: h) - B E [] * M E (j :: h)) = 0 := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib]
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (E.q_pos h j).le (sub_nonneg.2 (hle (j :: h))))).1 h0 i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (E.q_pos h i).ne'
    · linarith

end Tree

/-! ## Part B: the economy -/

/-- Growth factor of `s` at date `t` after shock `b` (`true` = high). The shocks die out. -/
noncomputable def g (t : ℕ) (b : Bool) : ℝ := if b then 2 * (t + 2) / (t + 1) else 2

/-- `s²` is labour productivity `A_H` (and `A_X = 1`). -/
noncomputable def s : List Bool → ℝ
  | [] => 4
  | b :: h => s h * g h.length b

/-- Wage. -/
noncomputable def w (h : List Bool) : ℝ := s h * (s h + 1) / 4
/-- Land rent. -/
noncomputable def r (h : List Bool) : ℝ := (s h + 1) / 4

/-- CES production function with elasticity of substitution 2. -/
noncomputable def F (x y : ℝ) : ℝ := ((√x + √y) / 2) ^ 2

lemma two_le_g (t : ℕ) (b : Bool) : 2 ≤ g t b := by
  unfold g; split
  · rw [le_div_iff₀ (by positivity)]; linarith
  · exact le_rfl

lemma s_ge : ∀ h, 4 ≤ s h
  | [] => le_rfl
  | b :: h => by
    have := s_ge h; have := two_le_g h.length b
    simp only [s]; nlinarith

lemma s_pos (h) : 0 < s h := by linarith [s_ge h]
lemma w_pos (h) : 0 < w h := by
  have := s_pos h; unfold w; positivity
lemma r_pos (h) : 0 < r h := by
  have := s_pos h; unfold r; positivity

/-- `w` is the marginal product of labour (times one unit of labour) at `H = X = 1`. -/
theorem wage_is_marginal_product (h : List Bool) :
    HasDerivAt (fun L => F (s h ^ 2 * L) (1 * 1)) (w h) 1 := by
  have hs := s_pos h
  have e : √(s h ^ 2 * 1) = s h := by rw [mul_one, Real.sqrt_sq hs.le]
  have h1 : HasDerivAt (fun L => √(s h ^ 2 * L)) (s h ^ 2 / (2 * s h)) 1 := by
    have h0 : HasDerivAt (fun L : ℝ => s h ^ 2 * L) (s h ^ 2) 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).const_mul (s h ^ 2)
    have := h0.sqrt (by positivity : s h ^ 2 * 1 ≠ 0)
    rwa [e] at this
  have h2 := ((h1.add_const (√(1 * 1))).div_const 2).pow 2
  refine h2.congr_deriv ?_
  rw [e, mul_one, Real.sqrt_one]
  unfold w; field_simp; push_cast; ring

/-- `r` is the marginal product of land at `H = X = 1`. -/
theorem rent_is_marginal_product (h : List Bool) :
    HasDerivAt (fun X => F (s h ^ 2 * 1) (1 * X)) (r h) 1 := by
  have hs := s_pos h
  have e : √(s h ^ 2 * 1) = s h := by rw [mul_one, Real.sqrt_sq hs.le]
  have h1 : HasDerivAt (fun X : ℝ => √(1 * X)) (1 / 2) 1 := by
    simpa using Real.hasDerivAt_sqrt (one_ne_zero)
  have h2 := ((h1.const_add (√(s h ^ 2 * 1))).div_const 2).pow 2
  refine h2.congr_deriv ?_
  rw [e, mul_one, Real.sqrt_one]
  unfold r; push_cast; ring

/-- Euler's theorem: the two factor incomes exhaust output. -/
theorem output_split (h : List Bool) : w h + r h = F (s h ^ 2) 1 := by
  unfold w r F
  rw [Real.sqrt_sq (s_pos h).le, Real.sqrt_one]; ring

/-- Utility of a young agent: `c` when young, `cL`, `cH` when old (each with probability 1/2). -/
noncomputable def U (c cL cH : ℝ) : ℝ :=
  Real.log c / 2 + (Real.log cL / 2 + Real.log cH / 2) / 2

/-- Equilibrium without government debt: land price positive, and holding all the land (`x = 1`)
is optimal for each young cohort among all land positions with positive consumption. -/
def NoDebtEq (P : List Bool → ℝ) : Prop :=
  (∀ h, 0 < P h) ∧
  ∀ h, 0 < w h - P h ∧ ∀ x : ℝ, 0 < w h - P h * x →
    0 < (P (false :: h) + r (false :: h)) * x → 0 < (P (true :: h) + r (true :: h)) * x →
    U (w h - P h * x) ((P (false :: h) + r (false :: h)) * x)
        ((P (true :: h) + r (true :: h)) * x)
      ≤ U (w h - P h) (P (false :: h) + r (false :: h)) (P (true :: h) + r (true :: h))

/-- Equilibrium with government debt: land price `Pe`, safe debt `D` rolled over at the safe rate
`Rf` with zero primary balance; holding all land and all debt is optimal among all positions. -/
def DebtEq (Pe D Rf : List Bool → ℝ) : Prop :=
  (∀ h, 0 < Pe h) ∧ (∀ h b, D (b :: h) = Rf h * D h) ∧
  ∀ h, 0 < w h - Pe h - D h ∧ ∀ x d : ℝ, 0 < w h - Pe h * x - d →
    0 < (Pe (false :: h) + r (false :: h)) * x + Rf h * d →
    0 < (Pe (true :: h) + r (true :: h)) * x + Rf h * d →
    U (w h - Pe h * x - d) ((Pe (false :: h) + r (false :: h)) * x + Rf h * d)
        ((Pe (true :: h) + r (true :: h)) * x + Rf h * d)
      ≤ U (w h - Pe h - D h) (Pe (false :: h) + r (false :: h) + Rf h * D h)
          (Pe (true :: h) + r (true :: h) + Rf h * D h)

/-- Saving out of the wage is one half, whatever the returns. -/
lemma saving (W S cL cH : ℝ) (hW : 0 < W - S) (hS : 0 < S) (hL : 0 < cL) (hH : 0 < cH)
    (opt : ∀ l : ℝ, 0 < l → 0 < W - S * l → U (W - S * l) (cL * l) (cH * l) ≤ U (W - S) cL cH) :
    S = W / 2 := by
  have d0 : HasDerivAt (fun l : ℝ => W - S * l) (-S) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).const_mul S).const_sub W
  have d1 := d0.log (by simpa using hW.ne')
  have d2 := ((hasDerivAt_id (1:ℝ)).const_mul cL).log (by simpa using hL.ne')
  have d3 := ((hasDerivAt_id (1:ℝ)).const_mul cH).log (by simpa using hH.ne')
  have d := (d1.div_const 2).add (((d2.div_const 2).add (d3.div_const 2)).div_const 2)
  have hmax : IsLocalMax (fun l => Real.log (W - S * l) / 2 +
      (Real.log (cL * id l) / 2 + Real.log (cH * id l) / 2) / 2) 1 := by
    have e1 : ∀ᶠ l : ℝ in 𝓝 1, 0 < l := lt_mem_nhds one_pos
    have e2 : ∀ᶠ l : ℝ in 𝓝 1, 0 < W - S * l :=
      d0.continuousAt.eventually (lt_mem_nhds (by simpa using hW))
    filter_upwards [e1, e2] with l h1 h2
    have := opt l h1 h2
    simpa [U] using this
  have z := hmax.hasDerivAt_eq_zero d
  simp only [id, mul_one] at z
  have hL' := hL.ne'
  have hH' := hH.ne'
  have hW' := hW.ne'
  field_simp at z
  linarith

/-- The price `w/2` is an equilibrium without debt. -/
theorem noDebt_exists : NoDebtEq (fun h => w h / 2) := by
  refine ⟨fun h => by have := w_pos h; linarith, fun h => ?_⟩
  have hw := w_pos h
  refine ⟨by linarith, fun x h1 h2 h3 => ?_⟩
  have hcL : 0 < w (false :: h) / 2 + r (false :: h) := by
    have := w_pos (false :: h); have := r_pos (false :: h); linarith
  have hcH : 0 < w (true :: h) / 2 + r (true :: h) := by
    have := w_pos (true :: h); have := r_pos (true :: h); linarith
  have hx : 0 < x := pos_of_mul_pos_right h2 hcL.le
  have h2x : 0 < 2 - x := by
    have : w h - w h / 2 * x = w h / 2 * (2 - x) := by ring
    rw [this] at h1
    exact pos_of_mul_pos_right h1 (by linarith)
  have e1 : w h - w h / 2 * x = w h / 2 * (2 - x) := by ring
  have e2 : w h - w h / 2 = w h / 2 := by ring
  have key : Real.log (2 - x) + Real.log x ≤ 0 := by
    rw [← Real.log_mul h2x.ne' hx.ne']
    exact Real.log_nonpos (mul_pos h2x hx).le (by nlinarith [sq_nonneg (x - 1)])
  unfold U
  rw [e1, e2, Real.log_mul (by linarith : w h / 2 ≠ 0) h2x.ne', Real.log_mul hcL.ne' hx.ne',
    Real.log_mul hcH.ne' hx.ne']
  linarith

/-- It is the only one. -/
theorem noDebt_unique (P : List Bool → ℝ) (hP : NoDebtEq P) : P = fun h => w h / 2 := by
  funext h
  obtain ⟨pos, opt⟩ := hP
  refine saving (w h) (P h) (P (false :: h) + r (false :: h)) (P (true :: h) + r (true :: h))
    (opt h).1 (pos h) (add_pos (pos _) (r_pos _)) (add_pos (pos _) (r_pos _)) fun l hl h1 => ?_
  exact (opt h).2 l h1 (mul_pos (add_pos (pos _) (r_pos _)) hl)
    (mul_pos (add_pos (pos _) (r_pos _)) hl)

/-- One-step state prices of the equilibrium: probability times marginal rate of substitution. -/
noncomputable def q (h : List Bool) (b : Bool) : ℝ :=
  1 / 2 * ((w h / 2) / (w (b :: h) / 2 + r (b :: h)))

lemma den_pos (h : List Bool) : 0 < w h / 2 + r h := by
  have := w_pos h; have := r_pos h; linarith

lemma q_pos (h b) : 0 < q h b := by
  unfold q
  have := w_pos h; have := den_pos (b :: h); positivity

/-- The equilibrium as a market of Part A. -/
noncomputable def econ : Market Bool where
  q := q
  r := r
  P := fun h => w h / 2
  q_pos := q_pos
  r_nonneg h := (r_pos h).le
  P_nonneg h := by have := w_pos h; linarith
  P_rec h := by
    have e : ∀ b, q h b * (w (b :: h) / 2 + r (b :: h)) = w h / 4 := by
      intro b
      unfold q
      have := (den_pos (b :: h)).ne'
      rw [mul_assoc, div_mul_cancel₀ _ this]; ring
    rw [Fintype.sum_bool, e, e]; ring

lemma two_s_le (h : List Bool) (b : Bool) : 2 * s h ≤ s (b :: h) := by
  have := s_pos h; have := two_le_g h.length b
  simp only [s]; nlinarith

lemma VK_bound : ∀ K h, VK econ K h ≤ w h / s h := by
  intro K
  induction K with
  | zero => intro h; have := w_pos h; have := s_pos h; simp only [VK]; positivity
  | succ K ih =>
    intro h
    have step : ∀ b, q h b * (r (b :: h) + VK econ K (b :: h)) ≤ w h / s h / 2 := by
      intro b
      have hw := w_pos h
      have hwc := w_pos (b :: h)
      have hsc := s_pos (b :: h)
      have hs := s_pos h
      have hrw : r (b :: h) = w (b :: h) / s (b :: h) := by
        unfold r w; field_simp
      have h1 : r (b :: h) + VK econ K (b :: h) ≤ 2 * (w (b :: h) / s (b :: h)) := by
        have := ih (b :: h); rw [hrw]; linarith
      have h2 : q h b ≤ 1 / 2 * (w h / w (b :: h)) := by
        unfold q
        have : w h / 2 / (w (b :: h) / 2 + r (b :: h)) ≤ w h / 2 / (w (b :: h) / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [r_pos (b :: h)])
        have e : w h / 2 / (w (b :: h) / 2) = w h / w (b :: h) := by field_simp
        linarith
      calc q h b * (r (b :: h) + VK econ K (b :: h))
          ≤ q h b * (2 * (w (b :: h) / s (b :: h))) :=
            mul_le_mul_of_nonneg_left h1 (q_pos h b).le
        _ ≤ (1 / 2 * (w h / w (b :: h))) * (2 * (w (b :: h) / s (b :: h))) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = w h / s (b :: h) := by field_simp
        _ ≤ w h / (2 * s h) :=
            div_le_div_of_nonneg_left hw.le (by linarith) (two_s_le h b)
        _ = w h / s h / 2 := by field_simp
    have a := step true
    have b := step false
    change ∑ c, q h c * (r (c :: h) + VK econ K (c :: h)) ≤ _
    rw [Fintype.sum_bool]
    linarith

/-- **The land price is bubbly on every history**: the bubble is at least half of the price. -/
theorem bubble (h : List Bool) : w h / 4 ≤ B econ h ∧ 0 < B econ h := by
  have hw := w_pos h
  have hV : V econ h ≤ w h / 4 := ciSup_le fun K => (VK_bound K h).trans
    (div_le_div_of_nonneg_left hw.le (by norm_num) (s_ge h))
  have : w h / 4 ≤ B econ h := by
    change w h / 4 ≤ w h / 2 - V econ h
    linarith
  exact ⟨this, by linarith⟩

/-! ### No equilibrium with safe debt -/

/-- The history `L L … L` of length `t`. -/
def low (t : ℕ) : List Bool := List.replicate t false

lemma low_len (t : ℕ) : (low t).length = t := by simp [low]
lemma low_succ (t : ℕ) : low (t + 1) = false :: low t := rfl

/-- The safe rate exceeds wage growth after a low shock by a factor `1 + 1/(2t+3)`. -/
lemma rate_bound (h : List Bool) (R : ℝ) (hR : 0 < R)
    (euler : 1 / R = 1 / 2 * (w h / 2 / (w (false :: h) / 2 + r (false :: h)))
      + 1 / 2 * (w h / 2 / (w (true :: h) / 2 + r (true :: h)))) :
    w (false :: h) / w h * (1 + 1 / (2 * (h.length : ℝ) + 3)) ≤ R := by
  set t : ℝ := (h.length : ℝ) with ht
  have t0 : 0 ≤ t := by positivity
  have hw := w_pos h
  have hL := w_pos (false :: h)
  have hH := w_pos (true :: h)
  set a := w h / w (false :: h) with ha
  set b := w h / w (true :: h) with hb
  have a0 : 0 < a := div_pos hw hL
  have le : ∀ c, w h / 2 / (w (c :: h) / 2 + r (c :: h)) ≤ w h / w (c :: h) := by
    intro c
    have h1 := w_pos (c :: h)
    have : w h / 2 / (w (c :: h) / 2 + r (c :: h)) ≤ w h / 2 / (w (c :: h) / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [r_pos (c :: h)])
    have e : w h / 2 / (w (c :: h) / 2) = w h / w (c :: h) := by field_simp
    linarith
  have h1 : 1 / R ≤ (a + b) / 2 := by
    rw [euler]; have := le false; have := le true; linarith
  -- b ≤ a (t+1)/(t+2)
  have hs := s_pos h
  have gH : g h.length true = 2 * (t + 2) / (t + 1) := by simp [g, ht]
  have gL : g h.length false = 2 := by simp [g]
  have hg : 2 ≤ g h.length true := two_le_g _ _
  have wle : w (false :: h) * ((t + 2) / (t + 1)) ≤ w (true :: h) := by
    have e1 : s (false :: h) = s h * 2 := by simp [s, gL]
    have e2 : s (true :: h) = s (false :: h) * ((t + 2) / (t + 1)) := by
      rw [e1]; simp only [s, gH]; ring
    have hk : 1 ≤ (t + 2) / (t + 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have sL := s_pos (false :: h)
    unfold w
    rw [e2]
    set k := (t + 2) / (t + 1)
    set x := s (false :: h)
    have : x * (x + 1) * k ≤ x * k * (x * k + 1) := by
      have : x + 1 ≤ x * k + 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg sL.le (by linarith : (0:ℝ) ≤ k))]
    linarith
  have h2 : b ≤ a * ((t + 1) / (t + 2)) := by
    have e : a * ((t + 1) / (t + 2)) = w h / (w (false :: h) * ((t + 2) / (t + 1))) := by
      rw [ha]; field_simp
    rw [e, hb]
    exact div_le_div_of_nonneg_left hw.le (mul_pos hL (div_pos (by linarith) (by linarith))) wle
  have h3 : 1 / R ≤ a * ((2 * t + 3) / (2 * t + 4)) := by
    have e : (a + a * ((t + 1) / (t + 2))) / 2 = a * ((2 * t + 3) / (2 * t + 4)) := by
      have : t + 2 ≠ 0 := by linarith
      have : 2 * t + 4 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have e3 : w (false :: h) / w h * (1 + 1 / (2 * t + 3))
      = 1 / (a * ((2 * t + 3) / (2 * t + 4))) := by
    have : 2 * t + 3 ≠ 0 := by linarith
    have : 2 * t + 4 ≠ 0 := by linarith
    rw [ha]; field_simp; ring
  rw [e3]
  have := one_div_le_one_div_of_le (one_div_pos.2 hR) h3
  rwa [one_div_one_div] at this

/-- **No equilibrium with positive safe debt exists.** -/
theorem no_safe_debt (Pe D Rf : List Bool → ℝ) (E : DebtEq Pe D Rf) (hRf : ∀ h, 0 < Rf h)
    (hD0 : 0 < D []) : False := by
  obtain ⟨pos, roll, opt⟩ := E
  have Dpos : ∀ h, 0 < D h := by
    intro h
    induction h with
    | nil => exact hD0
    | cons b h ih => rw [roll h b]; exact mul_pos (hRf h) ih
  have cpos : ∀ h c, 0 < Pe (c :: h) + r (c :: h) + Rf h * D h := fun h c =>
    add_pos (add_pos (pos _) (r_pos _)) (mul_pos (hRf h) (Dpos h))
  have save : ∀ h, Pe h + D h = w h / 2 := by
    intro h
    refine saving (w h) (Pe h + D h) _ _ (by have := (opt h).1; linarith)
      (add_pos (pos h) (Dpos h)) (cpos h false) (cpos h true) fun l hl h1 => ?_
    have e1 : w h - Pe h * l - D h * l = w h - (Pe h + D h) * l := by ring
    have e2 : ∀ c, (Pe (c :: h) + r (c :: h)) * l + Rf h * (D h * l)
        = (Pe (c :: h) + r (c :: h) + Rf h * D h) * l := fun c => by ring
    have e3 : w h - Pe h - D h = w h - (Pe h + D h) := by ring
    have := (opt h).2 l (D h * l) (by rw [e1]; exact h1)
      (by rw [e2]; exact mul_pos (cpos h false) hl) (by rw [e2]; exact mul_pos (cpos h true) hl)
    rwa [e1, e2, e2, e3] at this
  have old : ∀ h c, Pe (c :: h) + r (c :: h) + Rf h * D h = w (c :: h) / 2 + r (c :: h) := by
    intro h c
    rw [← roll h c]; have := save (c :: h); linarith
  have euler : ∀ h, 1 / Rf h = 1 / 2 * (w h / 2 / (w (false :: h) / 2 + r (false :: h)))
      + 1 / 2 * (w h / 2 / (w (true :: h) / 2 + r (true :: h))) := by
    intro h
    have hw := w_pos h
    set cL := w (false :: h) / 2 + r (false :: h) with hcL
    set cH := w (true :: h) / 2 + r (true :: h) with hcH
    have pL : 0 < cL := den_pos _
    have pH : 0 < cH := den_pos _
    have R0 := hRf h
    have f0 : HasDerivAt (fun e : ℝ => w h / 2 - e) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub (w h / 2)
    have fc : ∀ c : ℝ, HasDerivAt (fun e : ℝ => c + Rf h * e) (Rf h) 0 := fun c => by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (Rf h)).const_add c
    have d1 := f0.log (by simp; exact hw.ne')
    have d2 := (fc cL).log (by simpa using pL.ne')
    have d3 := (fc cH).log (by simpa using pH.ne')
    have d := (d1.div_const 2).add (((d2.div_const 2).add (d3.div_const 2)).div_const 2)
    have hmax : IsLocalMax (fun e => Real.log (w h / 2 - e) / 2 +
        (Real.log (cL + Rf h * e) / 2 + Real.log (cH + Rf h * e) / 2) / 2) 0 := by
      have e1 : ∀ᶠ e : ℝ in 𝓝 0, 0 < w h / 2 - e :=
        f0.continuousAt.eventually (lt_mem_nhds (by simpa using hw))
      have e2 : ∀ᶠ e : ℝ in 𝓝 0, 0 < cL + Rf h * e :=
        (fc cL).continuousAt.eventually (lt_mem_nhds (by simpa using pL))
      have e3 : ∀ᶠ e : ℝ in 𝓝 0, 0 < cH + Rf h * e :=
        (fc cH).continuousAt.eventually (lt_mem_nhds (by simpa using pH))
      filter_upwards [e1, e2, e3] with e h1 h2 h3
      have a1 : w h - Pe h * 1 - (D h + e) = w h / 2 - e := by have := save h; linarith
      have a2 : ∀ c : Bool, (Pe (c :: h) + r (c :: h)) * 1 + Rf h * (D h + e)
          = w (c :: h) / 2 + r (c :: h) + Rf h * e := fun c => by
        have := old h c; linear_combination this
      have a3 : w h - Pe h - D h = w h / 2 := by have := save h; linarith
      have := (opt h).2 1 (D h + e) (by rw [a1]; exact h1)
        (by rw [a2]; exact h2) (by rw [a2]; exact h3)
      rw [a1, a2, a2, a3, old h false, old h true] at this
      simpa [U, hcL, hcH] using this
    have z := hmax.hasDerivAt_eq_zero d
    simp only [mul_zero, add_zero, sub_zero] at z
    have pL' := pL.ne'
    have pH' := pH.ne'
    have hw' := hw.ne'
    have R' := R0.ne'
    have z2 : Rf h * (1 / cL + 1 / cH) / 4 = 1 / w h := by
      have e : -1 / (w h / 2) / 2 + (Rf h / cL / 2 + Rf h / cH / 2) / 2
          = Rf h * (1 / cL + 1 / cH) / 4 - 1 / w h := by field_simp; ring
      linarith
    have s : 1 / cL + 1 / cH = 4 / (w h * Rf h) := by
      rw [eq_div_iff (mul_ne_zero hw' R')]
      have e : Rf h * (1 / cL + 1 / cH) / 4 * (4 * w h) = 1 / w h * (4 * w h) := by rw [z2]
      have e1 : Rf h * (1 / cL + 1 / cH) / 4 * (4 * w h)
          = (1 / cL + 1 / cH) * (w h * Rf h) := by ring
      have e2 : 1 / w h * (4 * w h) = 4 := by rw [one_div_mul_eq_div, mul_div_assoc, div_self hw', mul_one]
      rw [← e1, e, e2]
    have e : 1 / 2 * (w h / 2 / cL) + 1 / 2 * (w h / 2 / cH)
        = w h / 4 * (1 / cL + 1 / cH) := by ring
    rw [e, s]; field_simp
  -- along the low path, debt over wage diverges
  set y : ℕ → ℝ := fun t => D (low t) / w (low t) with hy
  have ypos : ∀ t, 0 < y t := fun t => div_pos (Dpos _) (w_pos _)
  have step : ∀ t : ℕ, y t * (1 + 1 / (2 * (t:ℝ) + 3)) ≤ y (t + 1) := by
    intro t
    have rb := rate_bound (low t) (Rf (low t)) (hRf _) (euler _)
    rw [low_len] at rb
    have hw := w_pos (low t)
    have hw' := w_pos (false :: low t)
    simp only [hy, low_succ]
    rw [roll (low t) false, le_div_iff₀ hw']
    have := mul_le_mul_of_nonneg_right rb (Dpos (low t)).le
    calc D (low t) / w (low t) * (1 + 1 / (2 * (t:ℝ) + 3)) * w (false :: low t)
        = w (false :: low t) / w (low t) * (1 + 1 / (2 * (t:ℝ) + 3)) * D (low t) := by ring
      _ ≤ Rf (low t) * D (low t) := this
  have grow : ∀ t, y 0 * (1 + ∑ k ∈ Finset.range t, 1 / (2 * (k:ℝ) + 3)) ≤ y t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      refine le_trans ?_ (step t)
      have S0 : 0 ≤ ∑ k ∈ Finset.range t, 1 / (2 * (k:ℝ) + 3) :=
        Finset.sum_nonneg fun k _ => by positivity
      have e0 : 0 ≤ 1 / (2 * (t:ℝ) + 3) := by positivity
      rw [Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + 1 / (2 * (t:ℝ) + 3))
      nlinarith [mul_nonneg (mul_nonneg (ypos 0).le S0) e0]
  have bound : ∀ t, y t < 1 / 2 := by
    intro t
    have hw := w_pos (low t)
    have : D (low t) < w (low t) / 2 := by have := save (low t); have := pos (low t); linarith
    simp only [hy]; rw [div_lt_iff₀ hw]; linarith
  have diverge : Tendsto (fun t => ∑ k ∈ Finset.range t, 1 / (2 * (k:ℝ) + 3)) atTop atTop := by
    have base := Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine tendsto_atTop_mono (fun t => ?_) (base.atTop_div_const (by norm_num : (0:ℝ) < 3))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have k0 : (0:ℝ) ≤ k := by positivity
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨t, ht⟩ := (diverge.eventually_gt_atTop (1 / (2 * y 0))).exists
  have y0 := ypos 0
  have : 1 / 2 < y 0 * ∑ k ∈ Finset.range t, 1 / (2 * (k:ℝ) + 3) := by
    have := mul_lt_mul_of_pos_left ht y0
    have e : y 0 * (1 / (2 * y 0)) = 1 / 2 := by field_simp
    linarith
  have := grow t
  have := bound t
  nlinarith

/-! ### The definition with debt is not empty: with no debt issued it is satisfied -/

theorem debtEq_zero_exists :
    ∃ Rf : List Bool → ℝ, (∀ h, 0 < Rf h) ∧ DebtEq (fun h => w h / 2) (fun _ => 0) Rf := by
  set S : List Bool → ℝ := fun h => w h / 4 * (1 / (w (false :: h) / 2 + r (false :: h))
    + 1 / (w (true :: h) / 2 + r (true :: h))) with hS
  have S0 : ∀ h, 0 < S h := by
    intro h
    have := w_pos h; have := den_pos (false :: h); have := den_pos (true :: h)
    simp only [hS]; positivity
  refine ⟨fun h => (S h)⁻¹, fun h => inv_pos.2 (S0 h), fun h => by have := w_pos h; linarith,
    fun h b => by simp, fun h => ?_⟩
  have hw := w_pos h
  refine ⟨by linarith, fun x d h1 h2 h3 => ?_⟩
  have pL := den_pos (false :: h)
  have pH := den_pos (true :: h)
  have tangent : ∀ a a0 : ℝ, 0 < a → 0 < a0 → Real.log a ≤ Real.log a0 + (a / a0 - 1) := by
    intro a a0 ha ha0
    have := Real.log_le_sub_one_of_pos (div_pos ha ha0)
    rw [Real.log_div ha.ne' ha0.ne'] at this
    linarith
  have t1 := tangent _ (w h / 2) h1 (by linarith)
  have t2 := tangent _ _ h2 pL
  have t3 := tangent _ _ h3 pH
  have e0 : w h - w h / 2 - 0 = w h / 2 := by ring
  simp only [mul_zero, add_zero]
  rw [e0]
  unfold U
  have zero : ((w h - w h / 2 * x - d) / (w h / 2) - 1) / 2
      + ((((w (false :: h) / 2 + r (false :: h)) * x + (S h)⁻¹ * d)
            / (w (false :: h) / 2 + r (false :: h)) - 1) / 2
        + (((w (true :: h) / 2 + r (true :: h)) * x + (S h)⁻¹ * d)
            / (w (true :: h) / 2 + r (true :: h)) - 1) / 2) / 2 = 0 := by
    have e : ∀ c : ℝ, 0 < c → (c * x + (S h)⁻¹ * d) / c - 1 = x - 1 + (S h)⁻¹ * d * (1 / c) := by
      intro c hc; have := hc.ne'; field_simp; ring
    have e1 : (w h - w h / 2 * x - d) / (w h / 2) - 1 = 1 - x - 2 * d / w h := by
      have := hw.ne'; field_simp; ring
    have key : (S h)⁻¹ * (1 / (w (false :: h) / 2 + r (false :: h))
        + 1 / (w (true :: h) / 2 + r (true :: h))) = 4 / w h := by
      rw [inv_mul_eq_iff_eq_mul₀ (S0 h).ne']
      simp only [hS]; have := hw.ne'; field_simp
    rw [e _ pL, e _ pH, e1]
    linear_combination (d / 4) * key
  linarith

/-! ### The equilibrium without debt is conditionally Pareto efficient -/

lemma log_quad (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) : y + y ^ 2 / 2 ≤ -Real.log (1 - y) := by
  let f : ℝ → ℝ := fun x => -Real.log (1 - x) - x - x ^ 2 / 2
  have d : ∀ x < 1, HasDerivAt f (x ^ 2 / (1 - x)) x := by
    intro x hx
    have hx' : (1 - x) ≠ 0 := by linarith
    have a := (((hasDerivAt_id x).const_sub 1).log hx').neg
    have b := a.sub (hasDerivAt_id x)
    have c := b.sub (((hasDerivAt_id x).pow 2).div_const 2)
    refine c.congr_deriv ?_
    simp only [id]
    field_simp
    push_cast
    ring
  have mono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (d x hx.2).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ico] at hx
      exact (d x hx.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hx
      rw [(d x hx.2).deriv]
      exact div_nonneg (sq_nonneg x) (by linarith [hx.2])
  have := mono ⟨le_rfl, one_pos⟩ ⟨h0, h1⟩ h0
  simp only [f] at this
  norm_num at this
  linarith

/-- A reallocation moves `τ h` from the young to the old alive at history `h`. If it is feasible,
does not hurt the initial old, and does not lower the expected utility of any generation
(conditional on its birth history), it is zero. -/
theorem efficient (τ : List Bool → ℝ)
    (fy : ∀ h, 0 < w h / 2 - τ h) (fo : ∀ h, 0 < w h / 2 + r h + τ h)
    (old0 : 0 ≤ τ [])
    (gen : ∀ h, U (w h / 2) (w (false :: h) / 2 + r (false :: h))
        (w (true :: h) / 2 + r (true :: h))
      ≤ U (w h / 2 - τ h) (w (false :: h) / 2 + r (false :: h) + τ (false :: h))
          (w (true :: h) / 2 + r (true :: h) + τ (true :: h))) :
    ∀ h, τ h = 0 := by
  set z : List Bool → ℝ := fun h => τ h / (w h / 2 + r h) with hz
  have zlt : ∀ h, z h < 1 := by
    intro h
    have := fy h; have := r_pos h
    simp only [hz]; rw [div_lt_one (den_pos h)]; linarith
  have key : ∀ h, -Real.log (1 - τ h / (w h / 2)) ≤ (z (false :: h) + z (true :: h)) / 2 := by
    intro h
    have hw := w_pos h
    have child : ∀ c, Real.log (w (c :: h) / 2 + r (c :: h) + τ (c :: h))
        ≤ Real.log (w (c :: h) / 2 + r (c :: h)) + z (c :: h) := by
      intro c
      have p := den_pos (c :: h)
      have e : w (c :: h) / 2 + r (c :: h) + τ (c :: h)
          = (w (c :: h) / 2 + r (c :: h)) * (1 + z (c :: h)) := by
        simp only [hz]; rw [mul_add, mul_one, mul_div_cancel₀ _ p.ne']
      have q1 : 0 < 1 + z (c :: h) := by
        have := fo (c :: h); rw [e] at this
        exact pos_of_mul_pos_right this p.le
      rw [e, Real.log_mul p.ne' q1.ne']
      have := Real.log_le_sub_one_of_pos q1
      linarith
    have e0 : w h / 2 - τ h = w h / 2 * (1 - τ h / (w h / 2)) := by
      have := hw.ne'; field_simp
    have q0 : 0 < 1 - τ h / (w h / 2) := by
      have := fy h; rw [e0] at this
      exact pos_of_mul_pos_right this (by linarith)
    have g := gen h
    unfold U at g
    rw [e0, Real.log_mul (by linarith : w h / 2 ≠ 0) q0.ne'] at g
    have := child false
    have := child true
    linarith
  -- a positive transfer would have to grow without bound along some path
  have up : ∀ h, 0 < z h → ∃ c : Bool, z h + z h ^ 2 / 2 ≤ z (c :: h) := by
    intro h hzh
    have hw := w_pos h
    have p := den_pos h
    have τpos : 0 < τ h := by
      have := mul_pos hzh p
      simp only [hz] at this
      rwa [div_mul_cancel₀ _ p.ne'] at this
    set y := τ h / (w h / 2) with hy
    have y0 : 0 ≤ y := (div_pos τpos (by linarith)).le
    have y1 : y < 1 := by
      have := fy h; rw [hy, div_lt_one (by linarith)]; linarith
    have zy : z h ≤ y := div_le_div_of_nonneg_left τpos.le (by linarith) (by linarith [r_pos h])
    have a := log_quad y y0 y1
    have b : -Real.log (1 - y) ≤ (z (false :: h) + z (true :: h)) / 2 := key h
    have c : z h + z h ^ 2 / 2 ≤ y + y ^ 2 / 2 := by nlinarith
    by_contra hc
    push Not at hc
    have := hc false
    have := hc true
    linarith
  have nonpos : ∀ h, z h ≤ 0 := by
    intro h
    by_contra hh
    push Not at hh
    have chain : ∀ n : ℕ, ∃ h', z h + n * (z h ^ 2 / 2) ≤ z h' := by
      intro n
      induction n with
      | zero => exact ⟨h, by simp⟩
      | succ n ih =>
        obtain ⟨h', hn⟩ := ih
        have m : z h ≤ z h' := le_trans (le_add_of_nonneg_right (by positivity)) hn
        obtain ⟨c, hc⟩ := up h' (lt_of_lt_of_le hh m)
        refine ⟨c :: h', ?_⟩
        have : z h ^ 2 ≤ z h' ^ 2 := pow_le_pow_left₀ hh.le m 2
        push_cast
        nlinarith
    have d : 0 < z h ^ 2 / 2 := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - z h) / (z h ^ 2 / 2))
    obtain ⟨h', h1⟩ := chain n
    rw [div_lt_iff₀ d] at hn
    have := zlt h'
    linarith
  have zero : ∀ h, z h = 0 := by
    intro h
    induction h with
    | nil =>
      refine le_antisymm (nonpos []) ?_
      exact div_nonneg old0 (den_pos []).le
    | cons c h ih =>
      have τ0 : τ h = 0 := by
        rcases div_eq_zero_iff.1 ih with a | a
        · exact a
        · exact absurd a (den_pos h).ne'
      have k := key h
      rw [τ0, zero_div, sub_zero, Real.log_one, neg_zero] at k
      have := nonpos (false :: h)
      have := nonpos (true :: h)
      cases c <;> linarith
  intro h
  rcases div_eq_zero_iff.1 (zero h) with a | a
  · exact a
  · exact absurd a (den_pos h).ne'

/-! ### The paper's regularity conditions hold on every history -/

/-- Growth of `s` and of the wage is within `C/(t+1)` of 2 and 4 on every history, and `1/s` is
summable along every path (`s` grows at least like `2^t`). Hence `G = 4 > Gr = 2`. -/
theorem regularity (h : List Bool) (b : Bool) :
    |s (b :: h) / s h - 2| ≤ 2 / (h.length + 1) ∧
    |w (b :: h) / w h - 4| ≤ 16 / (h.length + 1) ∧
    4 * 2 ^ h.length ≤ s h := by
  set t : ℝ := (h.length : ℝ) with ht
  have t0 : 0 ≤ t := by positivity
  have hs := s_pos h
  have s4 := s_ge h
  -- the growth factor is 2 + e with 0 ≤ e ≤ 2/(t+1) ≤ 2
  obtain ⟨e, e0, e1, he⟩ : ∃ e, 0 ≤ e ∧ e ≤ 2 / (t + 1) ∧ s (b :: h) = s h * (2 + e) := by
    cases b
    · exact ⟨0, le_rfl, by positivity, by simp [s, g]⟩
    · refine ⟨2 / (t + 1), by positivity, le_rfl, ?_⟩
      have : t + 1 ≠ 0 := by linarith
      have : g h.length true = 2 + 2 / (t + 1) := by
        simp only [g, if_true, ← ht]; field_simp; ring
      simp [s, this]
  have e2 : e ≤ 2 := e1.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · have : s (b :: h) / s h - 2 = e := by rw [he]; field_simp; ring
    rw [this, abs_of_nonneg e0]; exact e1
  · have hw := w_pos h
    have expr : w (b :: h) / w h - 4
        = (4 * e + e ^ 2) - (2 + e) * (1 + e) / (s h + 1) := by
      have : s h + 1 ≠ 0 := by linarith
      unfold w; rw [he]; field_simp; ring
    have f0 : 0 ≤ (2 + e) * (1 + e) / (s h + 1) := by positivity
    have f1 : (2 + e) * (1 + e) / (s h + 1) ≤ 16 / (t + 1) := by
      -- s grows at least linearly in the date
      have sl : t + 4 ≤ s h := by
        have : ∀ l : List Bool, (l.length : ℝ) + 4 ≤ s l := by
          intro l
          induction l with
          | nil => simp [s]
          | cons c l ih =>
            have := two_le_g l.length c
            have := s_ge l
            simp only [s, List.length_cons]; push_cast; nlinarith
        exact this h
      have n : (2 + e) * (1 + e) ≤ 12 := by nlinarith
      calc (2 + e) * (1 + e) / (s h + 1) ≤ 12 / (t + 1) :=
            div_le_div₀ (by norm_num) n (by linarith) (by linarith)
        _ ≤ 16 / (t + 1) := by gcongr; norm_num
    have a1 : 4 * e + e ^ 2 ≤ 16 / (t + 1) := by
      have : 4 * e + e ^ 2 ≤ 6 * e := by nlinarith
      have : 6 * e ≤ 12 / (t + 1) := by
        have := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 6)
        calc 6 * e ≤ 6 * (2 / (t + 1)) := this
          _ = 12 / (t + 1) := by ring
      have : 12 / (t + 1) ≤ 16 / (t + 1) := by gcongr; norm_num
      linarith
    have a0 : 0 ≤ 4 * e + e ^ 2 := by positivity
    rw [expr, abs_le]; constructor <;> linarith
  · have : ∀ l : List Bool, 4 * 2 ^ l.length ≤ s l := by
      intro l
      induction l with
      | nil => simp [s]
      | cons c l ih =>
        have := two_s_le l c
        rw [List.length_cons, pow_succ]; linarith
    exact this h

/-! ## Part C: efficiency in the whole stochastic model of Hirano and Toda (2025b)

Any `β` in `(0,1)`, any probability space and filtration, any positive wages and nonnegative land
rents adapted to it. -/

section General

/-- The young's choice of land gives the price `P = β w`: the return enters log utility only as an
added constant, so optimality of `x = 1` is optimality in this expression. -/
theorem price_is_saving (β W P : ℝ) (hW : 0 < W - P)
    (opt : ∀ x : ℝ, 0 < x → 0 < W - P * x →
      (1 - β) * Real.log (W - P * x) + β * Real.log x ≤ (1 - β) * Real.log (W - P)) :
    P = β * W := by
  have d0 : HasDerivAt (fun x : ℝ => W - P * x) (-P) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).const_mul P).const_sub W
  have d1 := (d0.log (by simpa using hW.ne')).const_mul (1 - β)
  have d2 := (Real.hasDerivAt_log (one_ne_zero)).const_mul β
  have d := d1.add d2
  have hmax : IsLocalMax (fun x => (1 - β) * Real.log (W - P * x) + β * Real.log x) 1 := by
    have e1 : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := lt_mem_nhds one_pos
    have e2 : ∀ᶠ x : ℝ in 𝓝 1, 0 < W - P * x :=
      d0.continuousAt.eventually (lt_mem_nhds (by simpa using hW))
    filter_upwards [e1, e2] with x h1 h2
    have := opt x h1 h2
    simpa using this
  have z := hmax.hasDerivAt_eq_zero d
  simp only [mul_one, inv_one] at z
  have := hW.ne'
  field_simp at z
  linarith

open MeasureTheory

variable {Ω : Type} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Conditional Pareto efficiency.** `τ t` is moved at date `t` from the young (who consume
`(1-β) w t` in equilibrium) to the old (who consume `β w t + r t`), and is known at date `t`.
`gen` says that generation `t` is not worse off: the change of `(1-β) log c_y + β E_t log c_o` is
not negative. If also the initial old are not worse off, nothing is moved. -/
theorem efficient_general (ℱ : Filtration ℕ m0) (β : ℝ) (β0 : 0 < β) (β1 : β < 1)
    (w r τ : ℕ → Ω → ℝ)
    (hw : ∀ t, StronglyMeasurable[ℱ t] (w t)) (hr : ∀ t, StronglyMeasurable[ℱ t] (r t))
    (hτ : ∀ t, StronglyMeasurable[ℱ t] (τ t))
    (wpos : ∀ t ω, 0 < w t ω) (rnn : ∀ t ω, 0 ≤ r t ω)
    (fy : ∀ t, ∀ᵐ ω ∂μ, τ t ω < (1 - β) * w t ω)
    (fo : ∀ t, ∀ᵐ ω ∂μ, 0 < β * w t ω + r t ω + τ t ω)
    (old0 : ∀ᵐ ω ∂μ, 0 ≤ τ 0 ω)
    (int : ∀ t, Integrable
      (fun ω => Real.log (1 + τ (t + 1) ω / (β * w (t + 1) ω + r (t + 1) ω))) μ)
    (gen : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ (1 - β) * Real.log (1 - τ t ω / ((1 - β) * w t ω))
      + β * (μ[fun ω => Real.log (1 + τ (t + 1) ω / (β * w (t + 1) ω + r (t + 1) ω)) | ℱ t]) ω) :
    ∀ t, ∀ᵐ ω ∂μ, τ t ω = 0 := by
  set z : ℕ → Ω → ℝ := fun t ω => τ t ω / (β * w t ω + r t ω) with hz
  have den : ∀ t ω, 0 < β * w t ω + r t ω := fun t ω => by
    have := mul_pos β0 (wpos t ω); have := rnn t ω; linarith
  have zm : ∀ t, StronglyMeasurable[ℱ t] (z t) := fun t =>
    (((hτ t).measurable).div ((((hw t).measurable).const_mul β).add
      (hr t).measurable)).stronglyMeasurable
  set K := (1 - β) / β with hK
  have K0 : 0 < K := div_pos (by linarith) β0
  have zb : ∀ t, ∀ᵐ ω ∂μ, -1 < z t ω ∧ z t ω < K := by
    intro t
    filter_upwards [fy t, fo t] with ω h1 h2
    have d := den t ω
    constructor
    · simp only [hz]; rw [lt_div_iff₀ d]; linarith
    · simp only [hz]; rw [div_lt_iff₀ d]
      have e : K * (β * w t ω) = (1 - β) * w t ω := by
        rw [hK]; have := β0.ne'; field_simp
      have : K * (β * w t ω) ≤ K * (β * w t ω + r t ω) :=
        mul_le_mul_of_nonneg_left (by linarith [rnn t ω]) K0.le
      linarith
  have zi : ∀ t, Integrable (z t) μ := fun t => by
    refine Integrable.of_bound ((zm t).mono (ℱ.le t)).aestronglyMeasurable (max 1 K) ?_
    filter_upwards [zb t] with ω h
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (1:ℝ) K, h.1], h.2.le.trans (le_max_right _ _)⟩
  have key : ∀ t, ∀ᵐ ω ∂μ, -((1 - β) * Real.log (1 - τ t ω / ((1 - β) * w t ω)))
      ≤ β * (μ[z (t + 1) | ℱ t]) ω := by
    intro t
    have mono : μ[fun ω => Real.log (1 + z (t + 1) ω) | ℱ t] ≤ᵐ[μ] μ[z (t + 1) | ℱ t] := by
      refine condExp_mono (int t) (zi (t + 1)) ?_
      filter_upwards [zb (t + 1)] with ω h
      have := Real.log_le_sub_one_of_pos (by linarith [h.1] : 0 < 1 + z (t + 1) ω)
      linarith
    filter_upwards [mono, gen t] with ω h1 h2
    have := mul_le_mul_of_nonneg_left h1 β0.le
    simp only [hz] at this ⊢
    linarith
  set c := β / (2 * (1 - β)) with hc
  have c0 : 0 < c := div_pos β0 (by linarith)
  -- where the transfer is positive it must grow in conditional expectation
  have up : ∀ t, ∀ᵐ ω ∂μ, 0 < z t ω → z t ω + c * z t ω ^ 2 ≤ (μ[z (t + 1) | ℱ t]) ω := by
    intro t
    filter_upwards [key t, fy t] with ω k f hzp
    have hwt := wpos t ω
    have d := den t ω
    have cy : 0 < (1 - β) * w t ω := mul_pos (by linarith) hwt
    have τpos : 0 < τ t ω := by
      have := mul_pos hzp d
      simp only [hz] at this
      rwa [div_mul_cancel₀ _ d.ne'] at this
    set y := τ t ω / ((1 - β) * w t ω) with hy
    have y0 : 0 ≤ y := (div_pos τpos cy).le
    have y1 : y < 1 := by rw [hy, div_lt_one cy]; exact f
    have zy : β * z t ω ≤ (1 - β) * y := by
      have e : (1 - β) * y = τ t ω / w t ω := by
        rw [hy]; have : 1 - β ≠ 0 := by linarith
        field_simp
      have e2 : β * z t ω = τ t ω / (w t ω + r t ω / β) := by
        simp only [hz]; have := β0.ne'; field_simp
      rw [e, e2]
      exact div_le_div_of_nonneg_left τpos.le hwt
        (le_add_of_nonneg_right (div_nonneg (rnn t ω) β0.le))
    have a := log_quad y y0 y1
    have b : (1 - β) * (y + y ^ 2 / 2) ≤ β * (μ[z (t + 1) | ℱ t]) ω := by
      have := mul_le_mul_of_nonneg_left a (by linarith : (0:ℝ) ≤ 1 - β)
      linarith
    have q : β * (c * z t ω ^ 2) ≤ (1 - β) * (y ^ 2 / 2) := by
      have s : (β * z t ω) ^ 2 ≤ ((1 - β) * y) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg β0.le hzp.le) zy 2
      have n : 1 - β ≠ 0 := by linarith
      have e1 : β * (c * z t ω ^ 2) = (β * z t ω) ^ 2 / (2 * (1 - β)) := by
        rw [hc]; field_simp
      have e2 : (1 - β) * (y ^ 2 / 2) = ((1 - β) * y) ^ 2 / (2 * (1 - β)) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right s (by linarith)
    refine le_of_mul_le_mul_left ?_ β0
    linarith
  have step : ∀ t ε, 0 < ε → μ {ω | ε ≤ z t ω} ≠ 0 → μ {ω | ε + c * ε ^ 2 ≤ z (t + 1) ω} ≠ 0 := by
    intro t ε ε0 hA h0
    set A := {ω | ε ≤ z t ω} with hAdef
    set b := ε + c * ε ^ 2 with hb
    have mA : MeasurableSet[ℱ t] A := measurableSet_le measurable_const (zm t).measurable
    have mA0 : MeasurableSet A := ℱ.le t _ mA
    have low : ∀ᵐ ω ∂μ, z (t + 1) ω < b := by
      rw [ae_iff]; simpa only [not_lt] using h0
    have big : ∀ᵐ ω ∂μ, ω ∈ A → b ≤ (μ[z (t + 1) | ℱ t]) ω := by
      filter_upwards [up t] with ω h hω
      have hω' : ε ≤ z t ω := hω
      refine le_trans ?_ (h (lt_of_lt_of_le ε0 hω'))
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ε0.le hω' 2) c0.le
      linarith
    have int1 : ∫ ω in A, b ∂μ ≤ ∫ ω in A, z (t + 1) ω ∂μ := by
      rw [← setIntegral_condExp (ℱ.le t) (zi (t + 1)) mA]
      exact setIntegral_mono_on_ae (integrable_const b).integrableOn
        integrable_condExp.integrableOn mA0 big
    have gap : 0 < ∫ ω in A, (b - z (t + 1) ω) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine pos_iff_ne_zero.2 fun h => hA ?_
        refine measure_mono_null_ae ?_ h
        filter_upwards [low] with ω l hω
        exact ⟨(sub_pos.2 l).ne', hω⟩
      · exact ae_restrict_of_ae (low.mono fun ω l => (sub_pos.2 l).le)
      · exact ((integrable_const b).sub (zi (t + 1))).integrableOn
    rw [integral_sub (integrable_const b).integrableOn (zi (t + 1)).integrableOn] at gap
    linarith
  have nonpos : ∀ t, ∀ᵐ ω ∂μ, z t ω ≤ 0 := by
    intro t
    have none : ∀ ε, 0 < ε → μ {ω | ε ≤ z t ω} = 0 := by
      intro ε ε0
      by_contra h
      have chain : ∀ n : ℕ, μ {ω | ε + n * (c * ε ^ 2) ≤ z (t + n) ω} ≠ 0 := by
        intro n
        induction n with
        | zero => simpa using h
        | succ n ih =>
          set δ := ε + n * (c * ε ^ 2) with hδ
          have εδ : ε ≤ δ := le_add_of_nonneg_right (by positivity)
          have := step (t + n) δ (lt_of_lt_of_le ε0 εδ) ih
          refine fun h0 => this (measure_mono_null (fun ω hω => ?_) h0)
          have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ε0.le εδ 2) c0.le
          have hω' : δ + c * δ ^ 2 ≤ z (t + n + 1) ω := hω
          change ε + ((n + 1 : ℕ) : ℝ) * (c * ε ^ 2) ≤ z (t + (n + 1)) ω
          rw [← add_assoc t n 1]
          push_cast
          linarith
      have d : 0 < c * ε ^ 2 := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt ((K - ε) / (c * ε ^ 2))
      rw [div_lt_iff₀ d] at hn
      apply chain n
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (zb (t + n)))
      have hω' : ε + n * (c * ε ^ 2) ≤ z (t + n) ω := hω
      change ¬ (-1 < z (t + n) ω ∧ z (t + n) ω < K)
      intro h'
      linarith [h'.2]
    have all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ¬ (1 / ((k:ℝ) + 1) ≤ z t ω) := by
      rw [ae_all_iff]
      intro k
      rw [ae_iff]
      simpa only [not_not] using none _ (by positivity)
    filter_upwards [all] with ω h
    by_contra hh
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (not_le.1 hh)
    exact h k hk.le
  have zero : ∀ t, ∀ᵐ ω ∂μ, z t ω = 0 := by
    intro t
    induction t with
    | zero =>
      filter_upwards [nonpos 0, old0] with ω h1 h2
      exact le_antisymm h1 (div_nonneg h2 (den 0 ω).le)
    | succ t ih =>
      have ge : ∀ᵐ ω ∂μ, 0 ≤ (μ[z (t + 1) | ℱ t]) ω := by
        filter_upwards [key t, ih] with ω k h0
        have τ0 : τ t ω = 0 := by
          rcases div_eq_zero_iff.1 h0 with a | a
          · exact a
          · exact absurd a (den t ω).ne'
        rw [τ0, zero_div, sub_zero, Real.log_one, mul_zero, neg_zero] at k
        exact nonneg_of_mul_nonneg_right k β0
      have i0 : 0 ≤ ∫ ω, z (t + 1) ω ∂μ := by
        rw [← integral_condExp (ℱ.le t) (f := z (t + 1))]
        exact integral_nonneg_of_ae ge
      have nn : 0 ≤ᵐ[μ] fun ω => -z (t + 1) ω :=
        (nonpos (t + 1)).mono fun ω h => neg_nonneg.2 h
      have i1 : ∫ ω, -z (t + 1) ω ∂μ = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae nn)
        rw [integral_neg]; linarith
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn (zi (t + 1)).neg).1 i1] with ω h
      exact neg_eq_zero.1 h
  intro t
  filter_upwards [zero t] with ω h
  rcases div_eq_zero_iff.1 h with a | a
  · exact a
  · exact absurd a (den t ω).ne'

end General

/-! ## Final theorem -/

/-- In this economy of Hirano and Toda's stochastic model: without government debt there is exactly
one equilibrium; its land price is bubbly on every history; and there is no equilibrium at all in
which a positive amount of safe government debt is rolled over. So "positive infinite debt rollover
exists if and only if the economy without debt has a bubbly equilibrium" (Lemma 2.2) is false with
aggregate uncertainty. -/
theorem debt_bubble_equivalence_fails :
    (∃ P, NoDebtEq P ∧ ∀ P', NoDebtEq P' → P' = P) ∧
    (∀ h, econ.P h = w h / 2 ∧ 0 < B econ h) ∧
    ¬ ∃ Pe D Rf : List Bool → ℝ, DebtEq Pe D Rf ∧ (∀ h, 0 < Rf h) ∧ 0 < D [] :=
  ⟨⟨_, noDebt_exists, noDebt_unique⟩, fun h => ⟨rfl, (bubble h).2⟩,
    fun ⟨Pe, D, Rf, E, hR, hD⟩ => no_safe_debt Pe D Rf E hR hD⟩

end DebtBubble

#print axioms DebtBubble.debt_bubble_equivalence_fails
#print axioms DebtBubble.debtEq_zero_exists
#print axioms DebtBubble.safe_debt_iff
#print axioms DebtBubble.all_issuances_iff
#print axioms DebtBubble.efficient
#print axioms DebtBubble.efficient_general
#print axioms DebtBubble.price_is_saving
#print axioms DebtBubble.regularity
#print axioms DebtBubble.wage_is_marginal_product
#print axioms DebtBubble.rent_is_marginal_product
